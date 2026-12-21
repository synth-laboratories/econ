
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Keep the compiler transcript focused on proof diagnostics.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace SocialLearning

/-! Red is `true`. An action law gives the probability of each complete
    action vector conditional on each of the two states. -/

abbrev ActionLaw (V : Type*) := Bool → (V → Bool) → ℝ

variable {V : Type*}

def score (a s : Bool) : ℝ := if a = s then 1 else 0

def unanimous (U : Finset V) (a : V → Bool) (c : Bool) : ℝ :=
  if ∀ i ∈ U, a i = c then 1 else 0

def reverseActions (V : Type*) : (V → Bool) ≃ (V → Bool) where
  toFun a i := !(a i)
  invFun a i := !(a i)
  left_inv a := by
    funext i
    exact Bool.not_not _
  right_inv a := by
    funext i
    exact Bool.not_not _

def ActionSymmetric (μ : ActionLaw V) : Prop :=
  ∀ a, μ false (reverseActions V a) = μ true a

/-- A pointwise counting inequality for small groups. It includes both
    unanimous outcomes and all possible patterns of disagreement. -/
theorem group_count_bound (U : Finset V) (hU : U.Nonempty)
    (a : V → Bool) (p : ℝ) (hsmall : (U.card : ℝ) * (1 - p) ≤ 1) :
    (∑ i ∈ U, score (a i) true) ≤
      (U.card : ℝ) * (p + (1 - p) * unanimous U a true - p * unanimous U a false) := by
  by_cases hr : ∀ i ∈ U, a i = true
  · obtain ⟨j, hj⟩ := hU
    have hb : ¬ (∀ i ∈ U, a i = false) := by
      intro h
      have he := h j hj
      rw [hr j hj] at he
      cases he
    have hsum : (∑ i ∈ U, score (a i) true) = (U.card : ℝ) := by
      calc
        _ = ∑ _i ∈ U, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [score, hr i hi]
        _ = _ := by simp
    rw [hsum]
    simp only [unanimous, ite_eq_left hr, ite_eq_right hb]
    exact le_of_eq (by ring)
  · by_cases hb : ∀ i ∈ U, a i = false
    · have hsum : (∑ i ∈ U, score (a i) true) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [score, hb i hi]
      rw [hsum]
      simp only [unanimous, ite_eq_right hr, ite_eq_left hb]
      exact le_of_eq (by ring)
    · have hmiss : (1 : ℝ) ≤ ∑ i ∈ U, (1 - score (a i) true) := by
        by_contra hn
        apply hr
        intro i hi
        by_contra hai
        apply hn
        have hle := Finset.single_le_sum
          (f := fun j => (1 : ℝ) - score (a j) true)
          (fun j (_ : j ∈ U) => by unfold score; split <;> simp) hi
        simpa [score, hai] using hle
      rw [Finset.sum_sub_distrib] at hmiss
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmiss
      simp only [unanimous, ite_eq_right hr, ite_eq_right hb, mul_zero, add_zero, sub_zero]
      linarith

variable [Fintype V] [DecidableEq V]

def conditionalAccuracy (μ : ActionLaw V) (s : Bool) (i : V) : ℝ :=
  ∑ a, μ s a * score (a i) s

def accuracy (μ : ActionLaw V) (i : V) : ℝ :=
  (conditionalAccuracy μ true i + conditionalAccuracy μ false i) / 2

def agreementMass (μ : ActionLaw V) (U : Finset V) (s c : Bool) : ℝ :=
  ∑ a, μ s a * unanimous U a c

def posteriorRed (μ : ActionLaw V) (U : Finset V) : ℝ :=
  agreementMass μ U true true /
    (agreementMass μ U true true + agreementMass μ U false true)

theorem reverse_expectation {μ : ActionLaw V} (hs : ActionSymmetric μ)
    (f : (V → Bool) → ℝ) :
    (∑ a, μ false a * f a) = ∑ a, μ true a * f (reverseActions V a) := by
  symm
  refine Fintype.sum_equiv (reverseActions V) _ _ ?_
  intro a
  rw [hs a]

theorem accuracy_in_red {μ : ActionLaw V} (hs : ActionSymmetric μ) (i : V) :
    accuracy μ i = conditionalAccuracy μ true i := by
  have he : conditionalAccuracy μ false i = conditionalAccuracy μ true i := by
    unfold conditionalAccuracy
    rw [reverse_expectation hs (fun a => score (a i) false)]
    apply Finset.sum_congr rfl
    intro a _
    have hscore : score (reverseActions V a i) false = score (a i) true := by
      change score (!(a i)) false = score (a i) true
      cases a i <;> rfl
    rw [hscore]
  unfold accuracy
  rw [he]
  ring

theorem reverse_agreement {μ : ActionLaw V} (hs : ActionSymmetric μ)
    (U : Finset V) :
    agreementMass μ U false true = agreementMass μ U true false := by
  unfold agreementMass
  rw [reverse_expectation hs (fun a => unanimous U a true)]
  apply Finset.sum_congr rfl
  intro a _
  have hflip (i : V) : reverseActions V a i = true ↔ a i = false := by
    change (!(a i)) = true ↔ a i = false
    cases a i <;> simp
  by_cases hb : ∀ i ∈ U, a i = false
  · have hr : ∀ i ∈ U, reverseActions V a i = true :=
      fun i hi => (hflip i).2 (hb i hi)
    simp only [unanimous, ite_eq_left hr, ite_eq_left hb]
  · have hr : ¬ (∀ i ∈ U, reverseActions V a i = true) :=
      fun h => hb (fun i hi => (hflip i).1 (h i hi))
    simp only [unanimous, ite_eq_right hr, ite_eq_right hb]

/-- The posterior inequality for groups of size at most `1 / (1-p)`.
    The accuracy premise is the payoff bound supplied by the deviation to
    one's own signal. No independence between actions is needed. -/
theorem small_group_posterior {μ : ActionLaw V} (hs : ActionSymmetric μ)
    (hnonneg : ∀ a, 0 ≤ μ true a) (hnorm : ∑ a, μ true a = 1)
    (U : Finset V) (hU : U.Nonempty) (p : ℝ)
    (hsmall : (U.card : ℝ) * (1 - p) ≤ 1)
    (hpay : ∀ i ∈ U, p ≤ accuracy μ i)
    (hpos : 0 < agreementMass μ U true true + agreementMass μ U false true) :
    p ≤ posteriorRed μ U := by
  have hcard : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  have htotal : (U.card : ℝ) * p ≤
      (U.card : ℝ) * (p + (1 - p) * agreementMass μ U true true -
        p * agreementMass μ U true false) := by
    calc
      (U.card : ℝ) * p = ∑ _i ∈ U, p := by simp
      _ ≤ ∑ i ∈ U, conditionalAccuracy μ true i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← accuracy_in_red hs i]
        exact hpay i hi
      _ = ∑ a, μ true a * (∑ i ∈ U, score (a i) true) := by
        unfold conditionalAccuracy
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ a, μ true a * ((U.card : ℝ) *
          (p + (1 - p) * unanimous U a true - p * unanimous U a false)) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (group_count_bound U hU a p hsmall) (hnonneg a)
      _ = ∑ a, (U.card : ℝ) * (p * μ true a +
          (1 - p) * (μ true a * unanimous U a true) -
          p * (μ true a * unanimous U a false)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        simp only [agreementMass, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, hnorm, mul_one]
  have hbound : p ≤ p + (1 - p) * agreementMass μ U true true -
      p * agreementMass μ U true false := by
    by_contra hn
    exact (not_lt_of_ge htotal) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hcard)
  unfold posteriorRed
  apply (le_div_iff₀ hpos).2
  rw [reverse_agreement hs U]
  linarith

theorem perfect_signal_posterior {μ : ActionLaw V} (hs : ActionSymmetric μ)
    (hnonneg : ∀ a, 0 ≤ μ true a) (hnorm : ∑ a, μ true a = 1)
    (U : Finset V) (hU : U.Nonempty)
    (hpay : ∀ i ∈ U, 1 ≤ accuracy μ i)
    (hpos : 0 < agreementMass μ U true true + agreementMass μ U false true) :
    1 ≤ posteriorRed μ U := by
  exact small_group_posterior hs hnonneg hnorm U hU 1 (by simp) hpay hpos

end SocialLearning



namespace SocialLearning

/-! The finite game. Independent continuous uniform arrivals have no ties
    almost surely. Permuting coordinates preserves their joint distribution
    and acts transitively on the strict order events, so their induced rank
    assignment is uniform and independent of the state and signals. All
    payoffs and observations depend on arrivals only through this assignment.
    Strategies receive just a signal and a partial color map. -/

structure Network (V : Type*) where
  edge : V → V → Bool
  symm : ∀ i j, edge i j = edge j i
  loopless : ∀ i, edge i i = false

abbrev Strategy (V : Type*) :=
  Bool → (V → Option Bool) → {r : ℝ // 0 ≤ r ∧ r ≤ 1}

abbrev Profile (V : Type*) := V → Strategy V

abbrev Rank (V : Type*) [Fintype V] := V → Fin (Fintype.card V)

def orders (V : Type*) [Fintype V] [DecidableEq V] : Finset (Rank V) := by
  classical
  exact Finset.univ.filter (fun t : Rank V => Function.Injective t)

theorem orders_nonempty (V : Type*) [Fintype V] [DecidableEq V] :
    (orders V).Nonempty := by
  classical
  refine ⟨fun i => Fintype.equivFin V i, ?_⟩
  unfold orders
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fintype.equivFin V).injective⟩

def bitMass (p : ℝ) (s b : Bool) : ℝ := if b = s then p else 1 - p

theorem bitMass_sum (p : ℝ) (s : Bool) :
    bitMass p s true + bitMass p s false = 1 := by
  cases s <;> simp [bitMass]

theorem bitMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s b : Bool) :
    0 ≤ bitMass p s b := by
  unfold bitMass
  split
  · exact hp
  · exact sub_nonneg.mpr hp'

variable {V : Type*} [DecidableEq V]

/-- Reversing just one coordinate pairs the complete binary vectors. -/
def reverseAt (i : V) : (V → Bool) ≃ (V → Bool) where
  toFun a j := if j = i then !(a j) else a j
  invFun a j := if j = i then !(a j) else a j
  left_inv a := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv a := by
    funext j
    by_cases h : j = i <;> simp [h]

theorem reverseAt_same (i : V) (a : V → Bool) :
    reverseAt i a i = !(a i) := by
  simp [reverseAt]

theorem reverseAt_other (i : V) (a : V → Bool) {j : V} (hj : j ≠ i) :
    reverseAt i a j = a j := by
  simp [reverseAt, hj]

variable [Fintype V]

theorem sum_from_pairs (i : V) (f g : (V → Bool) → ℝ)
    (h : ∀ a, f a + f (reverseAt i a) = g a + g (reverseAt i a)) :
    (∑ a, f a) = ∑ a, g a := by
  have aux (F : (V → Bool) → ℝ) : (∑ a, F (reverseAt i a)) = ∑ a, F a := by
    refine Fintype.sum_equiv (reverseAt i) _ _ ?_
    intro a
    rfl
  have he : (∑ a, (f a + f (reverseAt i a))) =
      ∑ a, (g a + g (reverseAt i a)) := by
    exact Finset.sum_congr rfl (fun a _ => h a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, aux f, aux g] at he
  linarith

theorem split_factor (i : V) (f : V → ℝ) :
    (∏ j, f j) = f i * ∏ j ∈ Finset.univ.erase i, f j := by
  calc
    _ = ∏ j ∈ insert i (Finset.univ.erase i), f j := by
      rw [Finset.insert_erase (Finset.mem_univ i)]
    _ = _ := Finset.prod_insert (by simp)

theorem sum_products_from_pairs (i : V) (f g : (V → Bool) → V → ℝ)
    (hfix : ∀ a j, j ≠ i → f (reverseAt i a) j = f a j)
    (hsame : ∀ a j, j ≠ i → g a j = f a j)
    (hi : ∀ a, f a i + f (reverseAt i a) i = g a i + g (reverseAt i a) i) :
    (∑ a, ∏ j, f a j) = ∑ a, ∏ j, g a j := by
  apply sum_from_pairs i
  intro a
  have hs (b : V → Bool) : (∏ j ∈ Finset.univ.erase i, g b j) =
      ∏ j ∈ Finset.univ.erase i, f b j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hsame b j (Finset.mem_erase.mp hj).1
  have hf : (∏ j ∈ Finset.univ.erase i, f (reverseAt i a) j) =
      ∏ j ∈ Finset.univ.erase i, f a j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hfix a j (Finset.mem_erase.mp hj).1
  rw [split_factor i (f a), split_factor i (f (reverseAt i a)),
    split_factor i (g a), split_factor i (g (reverseAt i a)),
    hs a, hs (reverseAt i a), hf, ← add_mul, ← add_mul, hi a]

/-- A product of binary transition probabilities depending only on earlier
    coordinates is normalized. Eliminate a latest active factor at each step. -/
theorem normalized_product (t : V → ℕ) (k : V → (V → Bool) → Bool → ℝ)
    (hprob : ∀ i a, k i a true + k i a false = 1)
    (hprev : ∀ i a b, (∀ j, t j < t i → a j = b j) → k i a = k i b) :
    (∑ a, ∏ i, k i a (a i)) = 1 := by
  let w (S : Finset V) (a : V → Bool) (i : V) : ℝ :=
    if i ∈ S then k i a (a i) else score (a i) true
  have aux (S : Finset V) : (∑ a, ∏ i, w S a i) = 1 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S t hS
        have hstep : (∑ a, ∏ j, w S a j) = ∑ a, ∏ j, w (S.erase i) a j := by
          refine sum_products_from_pairs i (w S) (w (S.erase i)) ?_ ?_ ?_
          · intro a j hji
            have ha := reverseAt_other i a hji
            by_cases hj : j ∈ S
            · have hk : k j (reverseAt i a) = k j a := by
                apply hprev
                intro l hl
                apply reverseAt_other
                intro heq
                subst l
                exact (not_lt_of_ge (hmax j hj)) hl
              simp only [w, ha, hk]
            · simp [w, hj, ha]
          · intro a j hji
            simp [w, Finset.mem_erase, hji]
          · intro a
            have hk : k i (reverseAt i a) = k i a := by
              apply hprev
              intro l hl
              apply reverseAt_other
              intro heq
              subst l
              exact lt_irrefl _ hl
            cases ha : a i <;>
              simp [w, hi, hk, reverseAt_same, ha, score] <;>
              linarith [hprob i a]
        exact hstep.trans (ih (S.erase i) (Finset.erase_ssubset hi))
      · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst S
        have hw (a : V → Bool) : (∏ i, w ∅ a i) =
            if a = (fun _ => true) then 1 else 0 := by
          by_cases ha : a = (fun _ => true)
          · subst a
            simp [w, score]
          · rw [ite_eq_right ha]
            have hmiss : ∃ i, a i ≠ true := by
              by_contra hh
              apply ha
              funext i
              by_contra hne
              exact hh ⟨i, hne⟩
            obtain ⟨i, hi⟩ := hmiss
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp [w, score, hi]
        simp [hw]
  simpa [w] using aux Finset.univ

/-- The independent private signals, conditional on the state. -/
def signalMass (p : ℝ) (s : Bool) (x : V → Bool) : ℝ :=
  ∏ i, bitMass p s (x i)

theorem signal_sum (p : ℝ) (s : Bool) :
    (∑ x : V → Bool, signalMass p s x) = 1 := by
  exact normalized_product (fun _ : V => 0) (fun _ _ b => bitMass p s b)
    (fun _ _ => bitMass_sum p s) (fun _ _ _ _ => rfl)

theorem signal_correct (p : ℝ) (s : Bool) (i : V) :
    (∑ x, signalMass p s x * score (x i) s) = p := by
  have hsplit (z : V → Bool) : signalMass p s z =
      bitMass p s (z i) * ∏ j ∈ Finset.univ.erase i, bitMass p s (z j) :=
    split_factor i (fun j => bitMass p s (z j))
  calc
    _ = ∑ x : V → Bool, signalMass p s x * p := by
      apply sum_from_pairs i
      intro x
      have ht : (∏ j ∈ Finset.univ.erase i, bitMass p s (reverseAt i x j)) =
          ∏ j ∈ Finset.univ.erase i, bitMass p s (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [reverseAt_other i x (Finset.mem_erase.mp hj).1]
      rw [hsplit x, hsplit (reverseAt i x), ht, reverseAt_same]
      cases s <;> cases x i <;> simp [score, bitMass] <;> ring
    _ = p := by rw [← Finset.sum_mul, signal_sum, one_mul]

/-- Only the identities and actions of earlier neighbors are revealed. -/
def reports (G : Network V) (t : Rank V) (a : V → Bool) (i : V) : V → Option Bool :=
  fun j => if G.edge i j = true ∧ (t j).val < (t i).val then some (a j) else none

def actionKernel (G : Network V) (σ : Profile V) (t : Rank V) (x : V → Bool)
    (i : V) (a : V → Bool) (b : Bool) : ℝ :=
  bitMass (σ i (x i) (reports G t a i)).val true b

/-- Independent private randomization gives this conditional path probability. -/
def pathMass (G : Network V) (σ : Profile V) (t : Rank V)
    (x a : V → Bool) : ℝ :=
  ∏ i, actionKernel G σ t x i a (a i)

theorem reports_prev (G : Network V) (t : Rank V) (a b : V → Bool) (i : V)
    (hab : ∀ j, (t j).val < (t i).val → a j = b j) :
    reports G t a i = reports G t b i := by
  funext j
  by_cases h : G.edge i j = true ∧ (t j).val < (t i).val
  · simp only [reports, ite_eq_left h, hab j h.2]
  · simp only [reports, ite_eq_right h]

theorem path_sum (G : Network V) (σ : Profile V) (t : Rank V) (x : V → Bool) :
    (∑ a, pathMass G σ t x a) = 1 := by
  apply normalized_product (fun i => (t i).val) (actionKernel G σ t x)
  · intro i a
    exact bitMass_sum _ _
  · intro i a b hab
    unfold actionKernel
    rw [reports_prev G t a b i hab]

/-- Joint signal and action probability conditional on the state, averaged
    over the hidden permutation, independently of all signal draws. -/
def jointMass (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (x a : V → Bool) : ℝ :=
  signalMass p s x * (((orders V).card : ℝ)⁻¹ *
    ∑ t ∈ orders V, pathMass G σ t x a)

def inducedLaw (G : Network V) (p : ℝ) (σ : Profile V) : ActionLaw V :=
  fun s a => ∑ x, jointMass G p σ s x a

theorem joint_signal_marginal (G : Network V) (p : ℝ) (σ : Profile V)
    (s : Bool) (x : V → Bool) :
    (∑ a, jointMass G p σ s x a) = signalMass p s x := by
  have horder : ((orders V).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (orders_nonempty V)))
  unfold jointMass
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp [path_sum, horder]

theorem induced_sum (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool) :
    (∑ a, inducedLaw G p σ s a) = 1 := by
  unfold inducedLaw
  rw [Finset.sum_comm]
  simp only [joint_signal_marginal]
  exact signal_sum p s

theorem induced_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (a : V → Bool) : 0 ≤ inducedLaw G p σ s a := by
  unfold inducedLaw jointMass signalMass pathMass
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro i _
    exact bitMass_nonneg hp hp' _ _
  · apply mul_nonneg
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · apply Finset.sum_nonneg
      intro t _
      apply Finset.prod_nonneg
      intro i _
      exact bitMass_nonneg (σ i (x i) (reports G t a i)).property.1
        (σ i (x i) (reports G t a i)).property.2 _ _

/-- The prior is fair, so joint reversal can be stated using the two
    conditional laws, including the private signal vector. -/
def JointSymmetric (G : Network V) (p : ℝ) (σ : Profile V) : Prop :=
  ∀ x a, jointMass G p σ false (reverseActions V x) (reverseActions V a) =
    jointMass G p σ true x a

theorem induced_symmetric (G : Network V) (p : ℝ) (σ : Profile V)
    (hs : JointSymmetric G p σ) : ActionSymmetric (inducedLaw G p σ) := by
  intro a
  unfold inducedLaw
  symm
  refine Fintype.sum_equiv (reverseActions V) _ _ ?_
  intro x
  exact (hs x a).symm

/-- Each alternative is an arbitrary behavioral strategy at all observations.
    The payoff is correctness averaged over the two equally likely states. -/
def IsEquilibrium (G : Network V) (p : ℝ) (σ : Profile V) : Prop :=
  ∀ (i : V) (alt : Strategy V),
    accuracy (inducedLaw G p (Function.update σ i alt)) i ≤
      accuracy (inducedLaw G p σ) i

def signalPolicy (V : Type*) : Strategy V :=
  fun b _ => ⟨if b = true then 1 else 0, by cases b <;> simp⟩

theorem signal_policy_support (G : Network V) (σ : Profile V) (i : V)
    (t : Rank V) (x a : V → Bool) (h : a i ≠ x i) :
    pathMass G (Function.update σ i (signalPolicy V)) t x a = 0 := by
  unfold pathMass
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hb (u v : Bool) : u ≠ v → bitMass (if v = true then 1 else 0) true u = 0 := by
    cases u <;> cases v <;> simp [bitMass]
  simp only [actionKernel, Function.update_self]
  exact hb (a i) (x i) h

theorem signal_deviation_conditional (G : Network V) (p : ℝ) (σ : Profile V)
    (s : Bool) (i : V) :
    conditionalAccuracy (inducedLaw G p (Function.update σ i (signalPolicy V))) s i = p := by
  let σ' := Function.update σ i (signalPolicy V)
  have hmove (x a : V → Bool) : jointMass G p σ' s x a * score (a i) s =
      jointMass G p σ' s x a * score (x i) s := by
    by_cases h : a i = x i
    · rw [h]
    · have hz : jointMass G p σ' s x a = 0 := by
        have hp (t : Rank V) : pathMass G σ' t x a = 0 :=
          signal_policy_support G σ i t x a h
        simp [jointMass, hp]
      rw [hz, zero_mul, zero_mul]
  change (∑ a, (∑ x, jointMass G p σ' s x a) * score (a i) s) = p
  calc
    _ = ∑ a, ∑ x, jointMass G p σ' s x a * score (x i) s := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun x _ => hmove x a)
    _ = ∑ x, ∑ a, jointMass G p σ' s x a * score (x i) s := by
      rw [Finset.sum_comm]
    _ = ∑ x, signalMass p s x * score (x i) s := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul, joint_signal_marginal]
    _ = p := signal_correct p s i

theorem equilibrium_accuracy (G : Network V) (p : ℝ) (σ : Profile V)
    (he : IsEquilibrium G p σ) (i : V) : p ≤ accuracy (inducedLaw G p σ) i := by
  have h := he i (signalPolicy V)
  have hx : accuracy (inducedLaw G p (Function.update σ i (signalPolicy V))) i = p := by
    unfold accuracy
    rw [signal_deviation_conditional, signal_deviation_conditional]
    ring
  rw [hx] at h
  exact h

/-- The small-group result now follows directly from the economic primitives
    and equilibrium, with no separate assumption about individual accuracy. -/
theorem equilibrium_small_group (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (hs : JointSymmetric G p σ) (U : Finset V) (hU : U.Nonempty)
    (hsmall : (U.card : ℝ) * (1 - p) ≤ 1)
    (hpos : 0 < agreementMass (inducedLaw G p σ) U true true +
      agreementMass (inducedLaw G p σ) U false true) :
    p ≤ posteriorRed (inducedLaw G p σ) U := by
  exact small_group_posterior (induced_symmetric G p σ hs)
    (induced_nonneg G (by linarith) hp' σ true) (induced_sum G p σ true)
    U hU p hsmall (fun i _ => equilibrium_accuracy G p σ he i) hpos

theorem equilibrium_perfect_signal (G : Network V) (σ : Profile V)
    (he : IsEquilibrium G 1 σ) (hs : JointSymmetric G 1 σ)
    (U : Finset V) (hU : U.Nonempty)
    (hpos : 0 < agreementMass (inducedLaw G 1 σ) U true true +
      agreementMass (inducedLaw G 1 σ) U false true) :
    1 ≤ posteriorRed (inducedLaw G 1 σ) U := by
  exact equilibrium_small_group G 1 (by linarith) le_rfl σ he hs U hU (by simp) hpos

/-- The unrestricted pilot question, with the group fixed before play. -/
def PilotClaim : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : Network W)
    (p : ℝ), 1 / 2 < p → p ≤ 1 → ∀ σ : Profile W,
    IsEquilibrium G p σ → JointSymmetric G p σ →
    ∀ U : Finset W, U.Nonempty →
      0 < agreementMass (inducedLaw G p σ) U true true +
        agreementMass (inducedLaw G p σ) U false true →
      p ≤ posteriorRed (inducedLaw G p σ) U

end SocialLearning



namespace SocialLearning

/-! Marginalization of private signals and of actions after a given
    decision. All the sums are finite. In particular the likelihoods
    used below average over orders before comparing the two actions. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A product of binary weights can be summed coordinate by coordinate.
    No positivity or normalization assumption is needed here. -/
theorem sum_prod_bits (w : V → Bool → ℝ) :
    (∑ a : V → Bool, ∏ i, w i (a i)) = ∏ i, (w i true + w i false) := by
  let f (S : Finset V) (a : V → Bool) (i : V) : ℝ :=
    if i ∈ S then w i (a i) else (w i true + w i false) * score (a i) true
  have aux (S : Finset V) :
      (∑ a, ∏ i, f S a i) = ∑ a, ∏ i, f ∅ a i := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i S hi ih =>
      refine Eq.trans ?_ ih
      refine sum_products_from_pairs i (f (insert i S)) (f S) ?_ ?_ ?_
      · intro a j hji
        simp only [f, reverseAt_other i a hji]
      · intro a j hji
        simp [f, hji]
      · intro a
        cases ha : a i <;> simp [f, hi, reverseAt_same, ha, score, add_comm]
  have hn : (∑ a : V → Bool, ∏ i, score (a i) true) = 1 := by
    exact normalized_product (fun _ : V => 0) (fun _ _ b => score b true)
      (fun _ _ => by simp [score]) (fun _ _ _ _ => rfl)
  calc
    _ = ∑ a, ∏ i, f ∅ a i := by
      simpa only [f, Finset.mem_univ, ite_true] using aux Finset.univ
    _ = _ := by
      simp [f, Finset.prod_mul_distrib, ← Finset.mul_sum, hn]

/-- The action probability after integrating just the agent's own signal. -/
def policyMass (p : ℝ) (s : Bool) (π : Strategy V) (o : V → Option Bool)
    (c : Bool) : ℝ :=
  bitMass p s true * bitMass (π true o).val true c +
  bitMass p s false * bitMass (π false o).val true c

theorem policyMass_sum (p : ℝ) (s : Bool) (π : Strategy V) (o : V → Option Bool) :
    policyMass p s π o true + policyMass p s π o false = 1 := by
  cases s <;> simp [policyMass, bitMass] <;> ring

theorem policyMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Bool) (π : Strategy V) (o : V → Option Bool) (c : Bool) :
    0 ≤ policyMass p s π o c := by
  unfold policyMass
  exact add_nonneg
    (mul_nonneg (bitMass_nonneg hp hp' _ _)
      (bitMass_nonneg (π true o).property.1 (π true o).property.2 _ _))
    (mul_nonneg (bitMass_nonneg hp hp' _ _)
      (bitMass_nonneg (π false o).property.1 (π false o).property.2 _ _))

abbrev BinaryKernel (W : Type*) := W → (W → Bool) → Bool → ℝ

def Causal (t : V → ℕ) (k : BinaryKernel V) : Prop :=
  ∀ i a b, (∀ j, t j < t i → a j = b j) → k i a = k i b

def orderKernel (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) : BinaryKernel V :=
  fun i a c => policyMass p s (σ i) (reports G t a i) c

def orderMass (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (a : V → Bool) : ℝ :=
  ∏ i, orderKernel G p σ s t i a (a i)

theorem orderKernel_causal (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) : Causal (fun i => (t i).val) (orderKernel G p σ s t) := by
  intro i a b h
  funext c
  unfold orderKernel
  rw [reports_prev G t a b i h]

theorem orderMass_sum (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) : (∑ a, orderMass G p σ s t a) = 1 := by
  exact normalized_product (fun i => (t i).val) (orderKernel G p σ s t)
    (fun i a => policyMass_sum p s (σ i) (reports G t a i))
    (orderKernel_causal G p σ s t)

theorem orderMass_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (t : Rank V) (a : V → Bool) :
    0 ≤ orderMass G p σ s t a := by
  apply Finset.prod_nonneg
  intro i _
  exact policyMass_nonneg hp hp' s (σ i) (reports G t a i) (a i)

theorem integrate_signals (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (a : V → Bool) :
    (∑ x, signalMass p s x * pathMass G σ t x a) = orderMass G p σ s t a := by
  let f (i : V) (b : Bool) : ℝ :=
    bitMass p s b * bitMass (σ i b (reports G t a i)).val true (a i)
  calc
    _ = ∑ x : V → Bool, ∏ i, f i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold signalMass pathMass
      rw [← Finset.prod_mul_distrib]
      rfl
    _ = _ := sum_prod_bits f

theorem induced_by_order (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (a : V → Bool) :
    inducedLaw G p σ s a = ((orders V).card : ℝ)⁻¹ *
      ∑ t ∈ orders V, orderMass G p σ s t a := by
  unfold inducedLaw jointMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← integrate_signals, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

/-- Elimination of one binary coordinate with an additional payoff factor. -/
theorem weighted_pairs (i : V) (f g : (V → Bool) → V → ℝ)
    (u v : (V → Bool) → ℝ)
    (hfix : ∀ a j, j ≠ i → f (reverseAt i a) j = f a j)
    (hsame : ∀ a j, j ≠ i → g a j = f a j)
    (hi : ∀ a, f a i * u a + f (reverseAt i a) i * u (reverseAt i a) =
      g a i * v a + g (reverseAt i a) i * v (reverseAt i a)) :
    (∑ a, (∏ j, f a j) * u a) = ∑ a, (∏ j, g a j) * v a := by
  apply sum_from_pairs i
  intro a
  have hs (b : V → Bool) : (∏ j ∈ Finset.univ.erase i, g b j) =
      ∏ j ∈ Finset.univ.erase i, f b j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hsame b j (Finset.mem_erase.mp hj).1
  have hf : (∏ j ∈ Finset.univ.erase i, f (reverseAt i a) j) =
      ∏ j ∈ Finset.univ.erase i, f a j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hfix a j (Finset.mem_erase.mp hj).1
  have hm (x y z w r : ℝ) : x * r * y + z * r * w = (x * y + z * w) * r := by
    ring
  rw [split_factor i (f a), split_factor i (f (reverseAt i a)),
    split_factor i (g a), split_factor i (g (reverseAt i a)),
    hs a, hs (reverseAt i a), hf, hm, hm, hi a]

theorem binary_pair {f : Bool → ℝ} (h : f true + f false = 1) (b : Bool) :
    f b + f (!b) = 1 := by
  cases b
  · exact (add_comm _ _).trans h
  · exact h

theorem causal_reverse {t : V → ℕ} {k : BinaryKernel V} (hk : Causal t k)
    {i j : V} (hji : t j ≤ t i) (a : V → Bool) :
    k j (reverseAt i a) = k j a := by
  apply hk
  intro l hl
  apply reverseAt_other
  intro he
  subst l
  exact (not_lt_of_ge hji) hl

/-- Coordinates at or after the cutoff are filled canonically with red.
    Their dummy probabilities sum to one. -/
def pastFactor (t : V → ℕ) (k : BinaryKernel V) (m : ℕ)
    (a : V → Bool) (j : V) : ℝ :=
  if t j < m then k j a (a j) else score (a j) true

/-- An expectation depending only on a prefix is unchanged when the
    remaining action coordinates are replaced by dummy variables. -/
theorem sum_cut (t : V → ℕ) (k : BinaryKernel V)
    (hprob : ∀ i a, k i a true + k i a false = 1) (hk : Causal t k)
    (m : ℕ) (u : (V → Bool) → ℝ)
    (hu : ∀ a b, (∀ j, t j < m → a j = b j) → u a = u b) :
    (∑ a, (∏ j, k j a (a j)) * u a) =
      ∑ a, (∏ j, pastFactor t k m a j) * u a := by
  let w (S : Finset V) (a : V → Bool) (j : V) : ℝ :=
    if t j < m ∨ j ∈ S then k j a (a j) else score (a j) true
  have aux (S : Finset V) (hs : ∀ j ∈ S, m ≤ t j) :
      (∑ a, (∏ j, w S a j) * u a) =
        ∑ a, (∏ j, pastFactor t k m a j) * u a := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S t hS
        have hm := hs i hi
        have hstep : (∑ a, (∏ j, w S a j) * u a) =
            ∑ a, (∏ j, w (S.erase i) a j) * u a := by
          refine weighted_pairs i (w S) (w (S.erase i)) u u ?_ ?_ ?_
          · intro a j hji
            have ha := reverseAt_other i a hji
            by_cases hj : t j < m ∨ j ∈ S
            · have hle : t j ≤ t i := by
                rcases hj with hj | hj
                · exact le_trans (le_of_lt hj) hm
                · exact hmax j hj
              have he := causal_reverse hk hle a
              simp only [w, he, ha]
            · simp only [w, ite_eq_right hj, ha]
          · intro a j hji
            simp [w, Finset.mem_erase, hji]
          · intro a
            have hu' : u (reverseAt i a) = u a := by
              apply hu
              intro l hl
              apply reverseAt_other
              intro he
              subst l
              exact (not_lt_of_ge hm) hl
            have he := causal_reverse hk (i := i) (j := i) le_rfl a
            have hz := binary_pair (hprob i a) (a i)
            have hsc : score (a i) true + score (!(a i)) true = 1 := by
              cases a i <;> simp [score]
            have hni : i ∉ S.erase i := by simp
            simp only [w, hi, hni, not_lt.mpr hm, or_true, or_false, ite_true,
              ite_false, he, reverseAt_same, hu']
            rw [← add_mul, ← add_mul, hz, hsc]
        exact hstep.trans (ih (S.erase i) (Finset.erase_ssubset hi)
          (fun j hj => hs j (Finset.mem_erase.mp hj).2))
      · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst S
        simp [w, pastFactor]
  let T := Finset.univ.filter (fun j => m ≤ t j)
  have hfull (a : V → Bool) (j : V) : w T a j = k j a (a j) := by
    by_cases hj : t j < m
    · simp [w, hj]
    · have hmem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hj⟩
      simp [w, hmem]
  have h := aux T (fun _ hj => (Finset.mem_filter.mp hj).2)
  simpa only [hfull] using h

/-- The conditional expected score of a chosen action can be computed
    from the strict prefix and the local transition probability alone. -/
theorem kernel_payoff (t : V → ℕ) (k : BinaryKernel V)
    (hprob : ∀ i a, k i a true + k i a false = 1) (hk : Causal t k)
    (i : V) (s : Bool) :
    (∑ a, (∏ j, k j a (a j)) * score (a i) s) =
      ∑ a, (∏ j, pastFactor t k (t i) a j) * k i a s := by
  have hcut (m : ℕ) (hm : t i ≤ m) :
      (∑ a, (∏ j, k j a (a j)) * k i a s) =
        ∑ a, (∏ j, pastFactor t k m a j) * k i a s := by
    apply sum_cut t k hprob hk
    intro a b hab
    exact congrFun (hk i a b (fun j hj => hab j (lt_of_lt_of_le hj hm))) s
  calc
    _ = ∑ a, (∏ j, pastFactor t k (t i + 1) a j) * score (a i) s := by
      apply sum_cut t k hprob hk
      intro a b hab
      rw [hab i (Nat.lt_succ_self _)]
    _ = ∑ a, (∏ j, pastFactor t k (t i + 1) a j) * k i a s := by
      refine weighted_pairs i (pastFactor t k (t i + 1)) (pastFactor t k (t i + 1))
        (fun a => score (a i) s) (fun a => k i a s) ?_ ?_ ?_
      · intro a j hji
        by_cases hj : t j < t i + 1
        · have he := causal_reverse hk (Nat.le_of_lt_succ hj) a
          simp only [pastFactor, he, reverseAt_other i a hji]
        · simp only [pastFactor, ite_eq_right hj, reverseAt_other i a hji]
      · intro a j _
        rfl
      · intro a
        have he := causal_reverse hk (i := i) (j := i) le_rfl a
        have hz := binary_pair (hprob i a) (a i)
        simp only [pastFactor, ite_eq_left (Nat.lt_succ_self (t i)), he, reverseAt_same]
        rw [← add_mul, hz, one_mul]
        cases ha : a i <;> cases s <;> simp [score]
    _ = ∑ a, (∏ j, k j a (a j)) * k i a s :=
      (hcut (t i + 1) (Nat.le_succ _)).symm
    _ = _ := hcut (t i) le_rfl

/-- Prefix law at the moment immediately before `i` acts. -/
def priorMass (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (i : V) (a : V → Bool) : ℝ :=
  ∏ j, pastFactor (fun l => (t l).val) (orderKernel G p σ s t) (t i).val a j

theorem priorMass_sum (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (i : V) : (∑ a, priorMass G p σ s t i a) = 1 := by
  have h := sum_cut (fun l => (t l).val) (orderKernel G p σ s t)
    (fun j a => policyMass_sum p s (σ j) (reports G t a j))
    (orderKernel_causal G p σ s t) (t i).val (fun _ => 1)
    (fun _ _ _ => rfl)
  simp only [mul_one] at h
  exact h.symm.trans (orderMass_sum G p σ s t)

theorem priorMass_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (t : Rank V) (i : V) (a : V → Bool) :
    0 ≤ priorMass G p σ s t i a := by
  apply Finset.prod_nonneg
  intro j _
  unfold pastFactor
  split
  · exact policyMass_nonneg hp hp' s (σ j) (reports G t a j) (a j)
  · unfold score
    split <;> simp

/-- One's own policy cannot affect the incoming history. -/
theorem priorMass_update (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (i : V) (a : V → Bool) (π : Strategy V) :
    priorMass G p (Function.update σ i π) s t i a = priorMass G p σ s t i a := by
  unfold priorMass
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : (t j).val < (t i).val
  · have hji : j ≠ i := by
      intro he
      subst j
      exact lt_irrefl _ h
    simp only [pastFactor, ite_eq_left h, orderKernel, Function.update_of_ne hji]
  · simp only [pastFactor, ite_eq_right h]

/-- State-conditional probability of the observed identities and colors.
    The observer does not condition on the order. -/
def reportWeight (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (o : V → Option Bool) : ℝ :=
  ((orders V).card : ℝ)⁻¹ * ∑ t ∈ orders V, ∑ a,
    if reports G t a i = o then priorMass G p σ s t i a else 0

theorem reportWeight_update (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (o : V → Option Bool) (π : Strategy V) :
    reportWeight G p (Function.update σ i π) s i o = reportWeight G p σ s i o := by
  simp only [reportWeight, priorMass_update]

theorem reportWeight_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (i : V) (o : V → Option Bool) :
    0 ≤ reportWeight G p σ s i o := by
  unfold reportWeight
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_nonneg
  intro t _
  apply Finset.sum_nonneg
  intro a _
  split
  · exact priorMass_nonneg G hp hp' σ s t i a
  · exact le_rfl

theorem report_weight_sum (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (u : (V → Option Bool) → ℝ) :
    (∑ o, reportWeight G p σ s i o * u o) =
      ((orders V).card : ℝ)⁻¹ * ∑ t ∈ orders V, ∑ a,
        priorMass G p σ s t i a * u (reports G t a i) := by
  unfold reportWeight
  simp only [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (fun z : ℝ => ((orders V).card : ℝ)⁻¹ * z) ?_
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (reports G t a i)]
  · simp
  · intro o _ ho
    rw [ite_eq_right (Ne.symm ho), zero_mul]
  · simp

theorem reportWeight_sum (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) : (∑ o, reportWeight G p σ s i o) = 1 := by
  have h := report_weight_sum G p σ s i (fun _ => 1)
  have horder : ((orders V).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (orders_nonempty V)))
  simpa [priorMass_sum, horder] using h

theorem conditional_payoff (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) :
    conditionalAccuracy (inducedLaw G p σ) s i =
      ∑ o, reportWeight G p σ s i o * policyMass p s (σ i) o s := by
  rw [report_weight_sum G p σ s i (fun o => policyMass p s (σ i) o s)]
  unfold conditionalAccuracy
  calc
    _ = ((orders V).card : ℝ)⁻¹ * ∑ a, ∑ t ∈ orders V,
        orderMass G p σ s t a * score (a i) s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [induced_by_order, mul_assoc, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine congrArg (fun z : ℝ => ((orders V).card : ℝ)⁻¹ * z) ?_
      apply Finset.sum_congr rfl
      intro t _
      exact kernel_payoff (fun l => (t l).val) (orderKernel G p σ s t)
        (fun j a => policyMass_sum p s (σ j) (reports G t a j))
        (orderKernel_causal G p σ s t) i s

/-- Joint likelihood of an agent's reports and signal in a given state. -/
def informationMass (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (o : V → Option Bool) (b : Bool) : ℝ :=
  reportWeight G p σ s i o * bitMass p s b

/-- Contribution to twice the ex ante payoff at a single observation,
    as a function of the probability `r` of choosing red. -/
def choiceValue (G : Network V) (p : ℝ) (σ : Profile V) (i : V)
    (o : V → Option Bool) (b : Bool) (r : ℝ) : ℝ :=
  informationMass G p σ true i o b * r +
  informationMass G p σ false i o b * (1 - r)

/-- Evaluation of every behavioral deviation using the same incoming law. -/
theorem deviation_value (G : Network V) (p : ℝ) (σ : Profile V) (i : V)
    (π : Strategy V) :
    2 * accuracy (inducedLaw G p (Function.update σ i π)) i =
      ∑ o : V → Option Bool, ∑ b : Bool, choiceValue G p σ i o b (π b o).val := by
  have htwo (x y : ℝ) : 2 * ((x + y) / 2) = x + y := by ring
  unfold accuracy
  rw [htwo, conditional_payoff, conditional_payoff, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  have hb : (Finset.univ : Finset Bool) = {true, false} := by
    ext b
    cases b <;> simp
  rw [hb]
  simp [reportWeight_update, policyMass, bitMass, choiceValue, informationMass] <;> ring

/-- Local optimality is equivalent to the full unilateral-deviation test.
    The comparison also applies when both state likelihoods vanish, in
    which case all probabilities are equally good. -/
theorem equilibrium_iff_pointwise (G : Network V) (p : ℝ) (σ : Profile V) :
    IsEquilibrium G p σ ↔
      ∀ (i : V) (o : V → Option Bool) (b : Bool)
        (r : {r : ℝ // 0 ≤ r ∧ r ≤ 1}),
        choiceValue G p σ i o b r.val ≤ choiceValue G p σ i o b (σ i b o).val := by
  have hbase (i : V) : 2 * accuracy (inducedLaw G p σ) i =
      ∑ o : V → Option Bool, ∑ b : Bool, choiceValue G p σ i o b (σ i b o).val := by
    have hu : Function.update σ i (σ i) = σ := by
      funext j
      by_cases h : j = i <;> simp [h]
    have h := deviation_value G p σ i (σ i)
    rw [hu] at h
    exact h
  constructor
  · intro he i o b r
    let alt : Strategy V := fun b' o' =>
      if b' = b ∧ o' = o then r else σ i b' o'
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hw (o' : V → Option Bool) (b' : Bool) :
        choiceValue G p σ i o' b' (σ i b' o').val ≤
          choiceValue G p σ i o' b' (alt b' o').val := by
      by_cases h : b' = b ∧ o' = o
      · rcases h with ⟨rfl, rfl⟩
        simpa [alt] using le_of_lt hlt
      · simp [alt, h]
    have hbetter :
        (∑ o' : V → Option Bool, ∑ b' : Bool,
          choiceValue G p σ i o' b' (σ i b' o').val) <
        ∑ o' : V → Option Bool, ∑ b' : Bool,
          choiceValue G p σ i o' b' (alt b' o').val := by
      apply Finset.sum_lt_sum
      · intro o' _
        exact Finset.sum_le_sum (fun b' _ => hw o' b')
      · refine ⟨o, Finset.mem_univ _, ?_⟩
        apply Finset.sum_lt_sum (fun b' _ => hw o b')
        refine ⟨b, Finset.mem_univ _, ?_⟩
        simpa [alt] using hlt
    rw [← hbase i, ← deviation_value G p σ i alt] at hbetter
    linarith [he i alt]
  · intro h i alt
    have hval : 2 * accuracy (inducedLaw G p (Function.update σ i alt)) i ≤
        2 * accuracy (inducedLaw G p σ) i := by
      rw [deviation_value, hbase i]
      apply Finset.sum_le_sum
      intro o _
      apply Finset.sum_le_sum
      intro b _
      exact h i o b (alt b o)
    linarith

theorem strict_red (G : Network V) (p : ℝ) (σ : Profile V)
    (he : IsEquilibrium G p σ) (i : V) (o : V → Option Bool) (b : Bool)
    (h : informationMass G p σ false i o b < informationMass G p σ true i o b) :
    (σ i b o).val = 1 := by
  have hopt := (equilibrium_iff_pointwise G p σ).mp he i o b ⟨1, by simp⟩
  refine le_antisymm (σ i b o).property.2 ?_
  by_contra hn
  have ht := mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_not_ge hn))
  dsimp only [choiceValue] at hopt
  linarith

theorem strict_blue (G : Network V) (p : ℝ) (σ : Profile V)
    (he : IsEquilibrium G p σ) (i : V) (o : V → Option Bool) (b : Bool)
    (h : informationMass G p σ true i o b < informationMass G p σ false i o b) :
    (σ i b o).val = 0 := by
  have hopt := (equilibrium_iff_pointwise G p σ).mp he i o b ⟨0, by simp⟩
  refine le_antisymm ?_ (σ i b o).property.1
  by_contra hn
  have ht := mul_pos (sub_pos.mpr h) (lt_of_not_ge hn)
  dsimp only [choiceValue] at hopt
  linarith

/-- Empty reports convey only information about the permutation. -/
theorem reports_empty_iff (G : Network V) (t : Rank V) (a : V → Bool) (i : V) :
    reports G t a i = (fun _ => none) ↔
      ∀ j, ¬ (G.edge i j = true ∧ (t j).val < (t i).val) := by
  constructor
  · intro h j hj
    have he := congrFun h j
    simp only [reports, ite_eq_left hj] at he
    cases he
  · intro h
    funext j
    simp only [reports, ite_eq_right (h j)]

/-- The empty report has the same strictly positive mass in both states.
    Swapping a minimal-rank vertex with `i` supplies a feasible order. -/
theorem empty_report_weight (G : Network V) (p : ℝ) (σ : Profile V) (i : V) :
    reportWeight G p σ true i (fun _ => none) =
      reportWeight G p σ false i (fun _ => none) ∧
    0 < reportWeight G p σ true i (fun _ => none) := by
  let f : Rank V → ℝ := fun t =>
    if ∀ j, ¬ (G.edge i j = true ∧ (t j).val < (t i).val) then 1 else 0
  have he (s : Bool) : reportWeight G p σ s i (fun _ => none) =
      ((orders V).card : ℝ)⁻¹ * ∑ t ∈ orders V, f t := by
    unfold reportWeight
    refine congrArg (fun z : ℝ => ((orders V).card : ℝ)⁻¹ * z) ?_
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : ∀ j, ¬ (G.edge i j = true ∧ (t j).val < (t i).val)
    · have hf : f t = 1 := ite_eq_left h
      rw [hf, ← priorMass_sum G p σ s t i]
      apply Finset.sum_congr rfl
      intro a _
      exact ite_eq_left ((reports_empty_iff G t a i).mpr h)
    · have hf : f t = 0 := ite_eq_right h
      rw [hf]
      apply Finset.sum_eq_zero
      intro a _
      exact ite_eq_right (fun ha => h ((reports_empty_iff G t a i).mp ha))
  refine ⟨(he true).trans (he false).symm, ?_⟩
  rw [he true]
  apply mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (orders_nonempty V))))
  obtain ⟨u, hu⟩ := orders_nonempty V
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun l => (u l).val) ⟨i, Finset.mem_univ _⟩
  let t : Rank V := fun l => u (Equiv.swap i j l)
  have hinj : Function.Injective u := by
    unfold orders at hu
    exact (Finset.mem_filter.mp hu).2
  have ht : t ∈ orders V := by
    unfold orders
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp (Equiv.swap i j).injective⟩
  have hfirst : ∀ l, ¬ (G.edge i l = true ∧ (t l).val < (t i).val) := by
    intro l hl
    have hm : (t i).val ≤ (t l).val := by
      simpa only [t, Equiv.swap_apply_left] using hj (Equiv.swap i j l) (Finset.mem_univ _)
    exact (not_lt_of_ge hm) hl.2
  have hf : f t = 1 := ite_eq_left hfirst
  have hle := Finset.single_le_sum (f := f)
    (fun l (_ : l ∈ orders V) => by unfold f; split <;> simp) ht
  rw [hf] at hle
  exact lt_of_lt_of_le zero_lt_one hle

/-- Every equilibrium follows the signal when no neighbor has yet acted. -/
theorem no_reports_action (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (b : Bool) :
    (σ i b (fun _ => none)).val = score b true := by
  obtain ⟨heq, hpos⟩ := empty_report_weight G p σ i
  cases b
  · change (σ i false (fun _ => none)).val = 0
    apply strict_blue G p σ he
    unfold informationMass
    rw [← heq]
    apply mul_lt_mul_of_pos_left _ hpos
    simp [bitMass] <;> linarith
  · change (σ i true (fun _ => none)).val = 1
    apply strict_red G p σ he
    unfold informationMass
    rw [← heq]
    apply mul_lt_mul_of_pos_left _ hpos
    simp [bitMass] <;> linarith

end SocialLearning


namespace SocialLearning

/-! Marginals on sets closed under earlier neighbors. These statements
    allow outsiders to act at any positions in the permutation. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem order_scale_pos (W : Type*) [DecidableEq W] [Fintype W] :
    0 < ((orders W).card : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (orders_nonempty W)))

def earlierSet (G : Network V) (t : Rank V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => G.edge i j = true ∧ (t j).val < (t i).val)

theorem earlier_mem {G : Network V} {t : Rank V} {i j : V} :
    j ∈ earlierSet G t i ↔ G.edge i j = true ∧ (t j).val < (t i).val := by
  simp [earlierSet]

def displayOn (S : Finset V) (z : V → Bool) : V → Option Bool :=
  fun j => if j ∈ S then some (z j) else none

theorem reports_display (G : Network V) (t : Rank V) (a : V → Bool) (i : V) :
    reports G t a i = displayOn (earlierSet G t i) a := by
  funext j
  simp [reports, displayOn, earlierSet]

theorem displayOn_eq_iff (S T : Finset V) (a z : V → Bool) :
    displayOn S a = displayOn T z ↔ S = T ∧ ∀ j ∈ T, a j = z j := by
  constructor
  · intro h
    have he : S = T := by
      ext j
      have hj := congrFun h j
      by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;>
        simp [displayOn, hs, ht] at hj ⊢
    subst S
    refine ⟨rfl, ?_⟩
    intro j hj
    simpa [displayOn, hj] using congrFun h j
  · intro h
    obtain ⟨he, ha⟩ := h
    subst S
    funext j
    by_cases hj : j ∈ T
    · simp [displayOn, hj, ha j hj]
    · simp [displayOn, hj]

/-- Every actual input to a member of `S` comes from `S`. -/
def EarlierClosed (G : Network V) (t : Rank V) (S : Finset V) : Prop :=
  ∀ i ∈ S, earlierSet G t i ⊆ S

theorem closed_reports (G : Network V) (t : Rank V) (S : Finset V)
    (hcl : EarlierClosed G t S) (a z : V → Bool)
    (ha : ∀ j ∈ S, a j = z j) (i : V) (hi : i ∈ S) :
    reports G t a i = reports G t z i := by
  rw [reports_display, reports_display, displayOn_eq_iff]
  exact ⟨rfl, fun j hj => ha j (hcl i hi hj)⟩

def traceWeight (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (S : Finset V) (z : V → Bool) : ℝ :=
  ∏ i ∈ S, orderKernel G p σ s t i z (z i)

theorem traceWeight_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (t : Rank V) (S : Finset V) (z : V → Bool) :
    0 ≤ traceWeight G p σ s t S z := by
  unfold traceWeight
  apply Finset.prod_nonneg
  intro i _
  exact policyMass_nonneg hp hp' s (σ i) (reports G t z i) (z i)

/-- Fixing actions on an earlier-closed set has exactly the product
    probability on that set. Clamp its coordinates and normalize the
    remaining causal process to sum out all other actions. -/
theorem order_trace (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (S : Finset V) (z : V → Bool) (hcl : EarlierClosed G t S) :
    (∑ a : V → Bool, if ∀ i ∈ S, a i = z i then orderMass G p σ s t a else 0) =
      traceWeight G p σ s t S z := by
  let k : BinaryKernel V := fun i a b =>
    if i ∈ S then score b (z i) else orderKernel G p σ s t i a b
  have hk : (∑ a, ∏ i, k i a (a i)) = 1 := by
    apply normalized_product (fun i => (t i).val) k
    · intro i a
      by_cases hi : i ∈ S
      · cases hz : z i <;> simp [k, hi, hz, score]
      · simp only [k, ite_eq_right hi]
        exact policyMass_sum p s (σ i) (reports G t a i)
    · intro i a b hab
      have he := orderKernel_causal G p σ s t i a b hab
      funext c
      simp only [k, he]
  have hprod : traceWeight G p σ s t S z =
      ∏ i, if i ∈ S then orderKernel G p σ s t i z (z i) else 1 := by
    have hS : Finset.univ.filter (fun i => i ∈ S) = S := by
      ext i
      simp
    unfold traceWeight
    rw [← Finset.prod_filter, hS]
  rw [← mul_one (traceWeight G p σ s t S z), ← hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : ∀ i ∈ S, a i = z i
  · rw [ite_eq_left ha, hprod, ← Finset.prod_mul_distrib]
    unfold orderMass
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · have hr := closed_reports G t S hcl a z ha i hi
      simp [k, hi, orderKernel, hr, ha i hi, score]
    · simp [k, hi]
  · have hbad : ∃ i ∈ S, a i ≠ z i := by
      by_contra hn
      apply ha
      intro i hi
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    obtain ⟨i, hi, hne⟩ := hbad
    have hz : (∏ j, k j a (a j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [k, hi, score, hne]
    rw [ite_eq_right ha, hz, mul_zero]

theorem ordered_unanimity (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (S : Finset V) (c : Bool) (hcl : EarlierClosed G t S) :
    (∑ a, orderMass G p σ s t a * unanimous S a c) =
      traceWeight G p σ s t S (fun _ => c) := by
  rw [← order_trace G p σ s t S (fun _ => c) hcl]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∀ i ∈ S, a i = c <;> simp [unanimous, h]

theorem closed_union (G : Network V) (t : Rank V) (S T : Finset V)
    (hs : EarlierClosed G t S) (ht : EarlierClosed G t T) :
    EarlierClosed G t (S ∪ T) := by
  intro i hi j hj
  rcases Finset.mem_union.mp hi with hi | hi
  · exact Finset.mem_union.mpr (Or.inl (hs i hi hj))
  · exact Finset.mem_union.mpr (Or.inr (ht i hi hj))

/-- Disjoint closed sets have independent prescribed action events at
    a fixed order and state. -/
theorem order_trace_disjoint (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (S T : Finset V) (z : V → Bool)
    (hs : EarlierClosed G t S) (ht : EarlierClosed G t T) (hd : Disjoint S T) :
    (∑ a : V → Bool, if ∀ i ∈ S ∪ T, a i = z i then orderMass G p σ s t a else 0) =
      traceWeight G p σ s t S z * traceWeight G p σ s t T z := by
  rw [order_trace G p σ s t (S ∪ T) z (closed_union G t S T hs ht)]
  unfold traceWeight
  exact Finset.prod_union hd

theorem traceWeight_erase (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (S : Finset V) (z : V → Bool) (i : V) (hi : i ∈ S) :
    traceWeight G p σ s t S z = traceWeight G p σ s t (S.erase i) z *
      policyMass p s (σ i) (reports G t z i) (z i) := by
  calc
    _ = traceWeight G p σ s t (insert i (S.erase i)) z := by
      rw [Finset.insert_erase hi]
    _ = _ := by
      unfold traceWeight orderKernel
      rw [Finset.prod_insert (by simp), mul_comm]

/-- The observation law can equivalently be computed from full action
    vectors, since the reports ignore all actions at and after the decision. -/
theorem reportWeight_order (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (o : V → Option Bool) :
    reportWeight G p σ s i o = ((orders V).card : ℝ)⁻¹ *
      ∑ t ∈ orders V, ∑ a, if reports G t a i = o then orderMass G p σ s t a else 0 := by
  unfold reportWeight
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  apply Finset.sum_congr rfl
  intro t _
  let f : (V → Bool) → ℝ := fun a => if reports G t a i = o then 1 else 0
  have hmul (a : V → Bool) (r : ℝ) :
      r * f a = if reports G t a i = o then r else 0 := by
    by_cases h : reports G t a i = o <;> simp [f, h]
  have hcut := sum_cut (fun j => (t j).val) (orderKernel G p σ s t)
    (fun j a => policyMass_sum p s (σ j) (reports G t a j))
    (orderKernel_causal G p σ s t) (t i).val f (by
      intro a b hab
      unfold f
      rw [reports_prev G t a b i hab])
  simpa only [orderMass, priorMass, hmul] using hcut.symm

def matchingOrders (G : Network V) (i : V) (S : Finset V) : Finset (Rank V) :=
  (orders V).filter (fun t => earlierSet G t i = S)

theorem matching_mem {G : Network V} {i : V} {S : Finset V} {t : Rank V} :
    t ∈ matchingOrders G i S ↔ t ∈ orders V ∧ earlierSet G t i = S := by
  unfold matchingOrders
  exact Finset.mem_filter

/-- The same report is compatible with every order in the filtered sum.
    In particular a single order with a strict likelihood gap can make
    the averaged gap strict when all the other gaps have the same sign. -/
theorem reportWeight_closed (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (S : Finset V) (z : V → Bool)
    (hcl : ∀ t ∈ matchingOrders G i S, EarlierClosed G t S) :
    reportWeight G p σ s i (displayOn S z) = ((orders V).card : ℝ)⁻¹ *
      ∑ t ∈ matchingOrders G i S, traceWeight G p σ s t S z := by
  rw [reportWeight_order, matchingOrders, Finset.sum_filter]
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  apply Finset.sum_congr rfl
  intro t ht
  by_cases he : earlierSet G t i = S
  · have hc := hcl t (matching_mem.mpr ⟨ht, he⟩)
    rw [ite_eq_left he, ← order_trace G p σ s t S z hc]
    apply Finset.sum_congr rfl
    intro a _
    simp [reports_display, displayOn_eq_iff, he]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro a _
    simp [reports_display, displayOn_eq_iff, he]

/-- A positive closed trace gives positive mass to each report it induces. -/
theorem report_ge_trace (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (t : Rank V) (ht : t ∈ orders V)
    (S : Finset V) (hcl : EarlierClosed G t S) (z : V → Bool) (i : V) (hi : i ∈ S) :
    ((orders V).card : ℝ)⁻¹ * traceWeight G p σ s t S z ≤
      reportWeight G p σ s i (reports G t z i) := by
  rw [reportWeight_order]
  apply mul_le_mul_of_nonneg_left _ (order_scale_pos V).le
  let f (u : Rank V) (a : V → Bool) : ℝ :=
    if reports G u a i = reports G t z i then orderMass G p σ s u a else 0
  have hf (u : Rank V) (a : V → Bool) : 0 ≤ f u a := by
    unfold f
    split
    · exact orderMass_nonneg G hp hp' σ s u a
    · exact le_rfl
  calc
    _ = ∑ a : V → Bool, if ∀ j ∈ S, a j = z j then orderMass G p σ s t a else 0 :=
      (order_trace G p σ s t S z hcl).symm
    _ ≤ ∑ a, f t a := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : ∀ j ∈ S, a j = z j
      · have hr := closed_reports G t S hcl a z ha i hi
        simp only [f, ite_eq_left ha, ite_eq_left hr, le_refl]
      · rw [ite_eq_right ha]
        exact hf t a
    _ ≤ ∑ u ∈ orders V, ∑ a, f u a := by
      exact Finset.single_le_sum (f := fun u => ∑ a, f u a)
        (fun u _ => Finset.sum_nonneg fun a _ => hf u a) ht

/-! Bayesian decisions in either color. No symmetry of the strategy
    or of its induced law is imposed in the following lemmas. -/

def replyProb (π : Strategy V) (o : V → Option Bool) (b c : Bool) : ℝ :=
  bitMass (π b o).val true c

theorem replyProb_bounds (π : Strategy V) (o : V → Option Bool) (b c : Bool) :
    0 ≤ replyProb π o b c ∧ replyProb π o b c ≤ 1 := by
  have h0 (d : Bool) : 0 ≤ replyProb π o b d :=
    bitMass_nonneg (π b o).property.1 (π b o).property.2 true d
  have h1 : replyProb π o b c + replyProb π o b (!c) = 1 :=
    binary_pair (bitMass_sum (π b o).val true) c
  exact ⟨h0 c, by linarith [h0 (!c)]⟩

theorem policyMass_color (p : ℝ) (π : Strategy V) (o : V → Option Bool) (c : Bool) :
    policyMass p c π o c = p * replyProb π o c c + (1-p) * replyProb π o (!c) c ∧
    policyMass p (!c) π o c = (1-p) * replyProb π o c c + p * replyProb π o (!c) c := by
  cases c <;> simp [policyMass, replyProb, bitMass, add_comm]

theorem strict_reply (G : Network V) (p : ℝ) (σ : Profile V)
    (he : IsEquilibrium G p σ) (i : V) (o : V → Option Bool) (b c : Bool)
    (h : informationMass G p σ (!c) i o b < informationMass G p σ c i o b) :
    replyProb (σ i) o b c = 1 := by
  cases c
  · have h0 := strict_blue G p σ he i o b h
    simp [replyProb, bitMass, h0]
  · have h1 := strict_red G p σ he i o b h
    simp [replyProb, bitMass, h1]

theorem bitMass_opposite (p : ℝ) (c : Bool) : bitMass p (!c) c = 1-p := by
  cases c <;> simp [bitMass]

theorem bitMass_against (p : ℝ) (c : Bool) : bitMass p c (!c) = 1-p := by
  cases c <;> simp [bitMass]

theorem bitMass_match (p : ℝ) (c : Bool) : bitMass p c c = p := by
  simp [bitMass]

theorem empty_policy_mass (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (s c : Bool) :
    policyMass p s (σ i) (fun _ => none) c = bitMass p s c := by
  unfold policyMass
  rw [no_reports_action G p hp σ he i true, no_reports_action G p hp σ he i false]
  cases s <;> cases c <;> simp [score, bitMass]

/-- At social odds at least as strong as one signal, a matching
    private signal strictly favors the reported color. -/
theorem follow_matching_signal (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i : V) (o : V → Option Bool) (c : Bool)
    (hpos : 0 < reportWeight G p σ (!c) i o)
    (hw : p * reportWeight G p σ (!c) i o ≤ (1-p) * reportWeight G p σ c i o) :
    replyProb (σ i) o c c = 1 := by
  apply strict_reply G p σ he i o c c
  have hn := reportWeight_nonneg G (show 0 ≤ p by linarith) hp' σ c i o
  have hq : 1-p < p := by linarith
  unfold informationMass
  rw [bitMass_opposite, bitMass_match, mul_comm _ (1-p), mul_comm _ p]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hq hpos)
    (hw.trans (mul_le_mul_of_nonneg_right hq.le hn))

/-- Strictly stronger social evidence overrides even the adverse signal. -/
theorem follow_strict_evidence (G : Network V) (p : ℝ) (σ : Profile V)
    (he : IsEquilibrium G p σ) (i : V) (o : V → Option Bool) (c : Bool)
    (hw : p * reportWeight G p σ (!c) i o < (1-p) * reportWeight G p σ c i o) :
    replyProb (σ i) o (!c) c = 1 := by
  apply strict_reply G p σ he i o (!c) c
  unfold informationMass
  rw [bitMass_match, bitMass_against]
  linarith

/-- On every report reached in the opposite state, the probability of
    choosing `c` is weakly larger in state `c` after integrating the signal. -/
theorem policy_color_mono (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i : V) (o : V → Option Bool) (c : Bool)
    (hpos : 0 < reportWeight G p σ (!c) i o) :
    policyMass p (!c) (σ i) o c ≤ policyMass p c (σ i) o c := by
  have hmono : replyProb (σ i) o (!c) c ≤ replyProb (σ i) o c c := by
    rcases le_or_gt (p * reportWeight G p σ (!c) i o)
        ((1-p) * reportWeight G p σ c i o) with hw | hw
    · rw [follow_matching_signal G p hp hp' σ he i o c hpos hw]
      exact (replyProb_bounds (σ i) o (!c) c).2
    · have ha : replyProb (σ i) o (!c) (!c) = 1 := by
        apply strict_reply G p σ he i o (!c) (!c)
        rw [Bool.not_not]
        unfold informationMass
        rw [bitMass_against, bitMass_match]
        linarith
      have hsum : replyProb (σ i) o (!c) c + replyProb (σ i) o (!c) (!c) = 1 :=
        binary_pair (bitMass_sum (σ i (!c) o).val true) c
      linarith [(replyProb_bounds (σ i) o c c).1]
  obtain ⟨hm, ho⟩ := policyMass_color p (σ i) o c
  rw [hm, ho]
  apply sub_nonneg.mp
  calc
    0 ≤ (2*p-1) * (replyProb (σ i) o c c - replyProb (σ i) o (!c) c) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hmono)
    _ = _ := by ring

/-! Unanimity for groups insulated from outside actions. -/

theorem closed_trace_evidence (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (t : Rank V) (ht : t ∈ orders V) (S : Finset V) (hne : S.Nonempty)
    (hcl : EarlierClosed G t S) (c : Bool) :
    p * traceWeight G p σ (!c) t S (fun _ => c) ≤
      (1-p) * traceWeight G p σ c t S (fun _ => c) := by
  let z : V → Bool := fun _ => c
  let f (s : Bool) (j : V) : ℝ := orderKernel G p σ s t j z c
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have hf (s : Bool) (j : V) : 0 ≤ f s j :=
    policyMass_nonneg hp0 hp' s (σ j) (reports G t z j) c
  change p * (∏ j ∈ S, f (!c) j) ≤ (1-p) * ∏ j ∈ S, f c j
  have hb : 0 ≤ ∏ j ∈ S, f (!c) j := Finset.prod_nonneg (fun j _ => hf (!c) j)
  rcases eq_or_lt_of_le hb with hz | hpos
  · rw [← hz, mul_zero]
    exact mul_nonneg hq0 (Finset.prod_nonneg (fun j _ => hf c j))
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S (fun j => (t j).val) hne
  have hempty : reports G t z i = (fun _ => none) := by
    apply (reports_empty_iff G t z i).mpr
    intro j hj
    exact (not_lt_of_ge (hmin j (hcl i hi (earlier_mem.mpr hj)))) hj.2
  have hfirst (s : Bool) : f s i = bitMass p s c := by
    change policyMass p s (σ i) (reports G t z i) c = _
    rw [hempty, empty_policy_mass G p hp σ he i s c]
  have hrest : (∏ j ∈ S.erase i, f (!c) j) ≤ ∏ j ∈ S.erase i, f c j := by
    have hpoint (j : V) (hj : j ∈ S) : f (!c) j ≤ f c j := by
      have hrep := report_ge_trace G hp0 hp' σ (!c) t ht S hcl z j hj
      have hreach : 0 < reportWeight G p σ (!c) j (reports G t z j) :=
        lt_of_lt_of_le (mul_pos (order_scale_pos V) hpos) hrep
      exact policy_color_mono G p hp hp' σ he j (reports G t z j) c hreach
    have hprod (T : Finset V) (hT : T ⊆ S) :
        (∏ j ∈ T, f (!c) j) ≤ ∏ j ∈ T, f c j := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih =>
        have hsub : T ⊆ S := by
          intro k hk
          exact hT (Finset.mem_insert.mpr (Or.inr hk))
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact mul_le_mul (hpoint j (hT (Finset.mem_insert_self j T))) (ih hsub)
          (Finset.prod_nonneg (fun k _ => hf (!c) k)) (hf c j)
    apply hprod
    intro j hj
    exact (Finset.mem_erase.mp hj).2
  have hsplit (s : Bool) : (∏ j ∈ S, f s j) = f s i * ∏ j ∈ S.erase i, f s j := by
    calc
      _ = ∏ j ∈ insert i (S.erase i), f s j := by rw [Finset.insert_erase hi]
      _ = _ := Finset.prod_insert (by simp)
  rw [hsplit (!c), hsplit c, hfirst (!c), hfirst c, bitMass_opposite,
    bitMass_match, ← mul_assoc, ← mul_assoc, mul_comm p (1-p)]
  exact mul_le_mul_of_nonneg_left hrest (mul_nonneg hq0 hp0)

/-- In particular, unanimity of the entire graph satisfies the proposed
    inequality. The same proof covers any union of connected components. -/
theorem equilibrium_closed_group (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (S : Finset V) (hne : S.Nonempty)
    (hisolated : ∀ i ∈ S, ∀ j, G.edge i j = true → j ∈ S)
    (hpos : 0 < agreementMass (inducedLaw G p σ) S true true +
      agreementMass (inducedLaw G p σ) S false true) :
    p ≤ posteriorRed (inducedLaw G p σ) S := by
  have hc (t : Rank V) : EarlierClosed G t S := by
    intro i hi j hj
    exact hisolated i hi j (earlier_mem.mp hj).1
  have hav (s : Bool) : agreementMass (inducedLaw G p σ) S s true =
      ((orders V).card : ℝ)⁻¹ * ∑ t ∈ orders V,
        traceWeight G p σ s t S (fun _ => true) := by
    unfold agreementMass
    simp only [induced_by_order, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
    apply Finset.sum_congr rfl
    intro t _
    exact ordered_unanimity G p σ s t S true (hc t)
  have hbound : p * agreementMass (inducedLaw G p σ) S false true ≤
      (1-p) * agreementMass (inducedLaw G p σ) S true true := by
    rw [hav false, hav true, mul_left_comm p, mul_left_comm (1-p)]
    apply mul_le_mul_of_nonneg_left _ (order_scale_pos V).le
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    exact closed_trace_evidence G p hp hp' σ he t ht S hne (hc t) true
  unfold posteriorRed
  apply (le_div_iff₀ hpos).mpr
  linarith

/-! A clique with identical neighbors outside the clique. In the proposed
    construction its two external neighbors are the hub and its voter. -/

structure TwinClique (G : Network V) (C : Finset V) : Prop where
  adjacent : ∀ i ∈ C, ∀ j ∈ C, j ≠ i → G.edge i j = true
  outside : ∀ i ∈ C, ∀ j ∈ C, ∀ k, k ∉ C → G.edge i k = G.edge j k

theorem TwinClique.matching_closed {G : Network V} {C : Finset V}
    (hc : TwinClique G C) {i : V} (hi : i ∈ C) {S : Finset V} (hsub : S ⊆ C)
    {t : Rank V} (ht : earlierSet G t i = S) : EarlierClosed G t S := by
  intro j hj k hk
  have hji : j ∈ earlierSet G t i := by rw [ht]; exact hj
  obtain ⟨hedge, hlt⟩ := earlier_mem.mp hk
  have hki := lt_trans hlt (earlier_mem.mp hji).2
  have hne : k ≠ i := by
    intro he
    subst k
    exact lt_irrefl _ hki
  rw [← ht]
  apply earlier_mem.mpr
  refine ⟨?_, hki⟩
  by_cases hkC : k ∈ C
  · exact hc.adjacent i hi k hkC hne
  · exact (hc.outside i hi j (hsub hj) k hkC).trans hedge

theorem TwinClique.last_reports {G : Network V} {C : Finset V}
    (hc : TwinClique G C) {S : Finset V} (hsub : S ⊆ C)
    {t : Rank V} (ht : t ∈ orders V) (hcl : EarlierClosed G t S)
    {i : V} (hi : i ∈ S) (hmax : ∀ j ∈ S, (t j).val ≤ (t i).val) :
    earlierSet G t i = S.erase i := by
  have hinj : Function.Injective t := by
    unfold orders at ht
    exact (Finset.mem_filter.mp ht).2
  ext j
  constructor
  · intro hj
    refine Finset.mem_erase.mpr ⟨?_, hcl i hi hj⟩
    intro he
    subst j
    exact lt_irrefl _ (earlier_mem.mp hj).2
  · intro hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    apply earlier_mem.mpr
    refine ⟨hc.adjacent i (hsub hi) j (hsub hmem) hne, ?_⟩
    exact lt_of_le_of_ne (hmax j hmem) (fun he => hne (hinj (Fin.ext he)))

/-- The equality case records that the first member's signal is still
    the only factor below one on this ordered unanimous path. -/
structure CliqueEvidence (p a b : ℝ) : Prop where
  odds : p*b ≤ (1-p)*a
  correct : p*p ≤ a
  incorrect : (1-p)*(1-p) ≤ b
  tight : p*b = (1-p)*a → a = p ∧ b = 1-p

theorem CliqueEvidence.initial {p : ℝ} (hp : 1 / 2 < p) (hp' : p < 1) :
    CliqueEvidence p p (1-p) := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1-p := by linarith
  refine ⟨le_of_eq (mul_comm _ _), ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hp'.le hp0
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1-p ≤ 1 by linarith) hq0

/-- Either the next member copies for sure, or the prefix was tight
    and the new factor makes the odds strict. -/
theorem CliqueEvidence.extend {p a b : ℝ} (h : CliqueEvidence p a b)
    (hp : 1 / 2 < p) (hp' : p < 1) {α : ℝ} (ha : 0 ≤ α ∧ α ≤ 1)
    (hforce : p*b < (1-p)*a → α = 1) :
    CliqueEvidence p (a * (p + (1-p)*α)) (b * (1-p + p*α)) := by
  rcases lt_or_eq_of_le ha.2 with hlt | heq
  · have heq : p*b = (1-p)*a := by
      rcases lt_or_eq_of_le h.odds with hs | hs
      · exact False.elim ((ne_of_lt hlt) (hforce hs))
      · exact hs
    obtain ⟨ha', hb'⟩ := h.tight heq
    rw [ha', hb']
    have hp0 : 0 < p := by linarith
    have hq : 0 < 1-p := by linarith
    have hstrict : p * ((1-p) * (1-p + p*α)) <
        (1-p) * (p * (p + (1-p)*α)) := by
      apply sub_pos.mp
      calc
        0 < (p*(1-p)) * ((2*p-1)*(1-α)) :=
          mul_pos (mul_pos hp0 hq) (mul_pos (by linarith) (sub_pos.mpr hlt))
        _ = _ := by ring
    refine ⟨hstrict.le, ?_, ?_, fun he => False.elim ((ne_of_lt hstrict) he)⟩
    · exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hq.le ha.1)) hp0.le
    · exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hp0.le ha.1)) hq.le
  · rw [heq, show p + (1-p)*1 = 1 by ring, show 1-p + p*1 = 1 by ring,
      mul_one, mul_one]
    exact h

/-- Transfer the prefix induction hypotheses through the hidden-order
    averaging in a member's observation and then extend one specified path. -/
theorem clique_append (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (S : Finset V)
    (z : V → Bool) (c : Bool)
    (hcl : ∀ u ∈ matchingOrders G i S, EarlierClosed G u S)
    (hprev : ∀ u ∈ matchingOrders G i S, CliqueEvidence p
      (traceWeight G p σ c u S z) (traceWeight G p σ (!c) u S z))
    (t : Rank V) (ht : t ∈ matchingOrders G i S) :
    CliqueEvidence p
      (traceWeight G p σ c t S z * policyMass p c (σ i) (displayOn S z) c)
      (traceWeight G p σ (!c) t S z * policyMass p (!c) (σ i) (displayOn S z) c) := by
  let o := displayOn S z
  let U := matchingOrders G i S
  let f (s : Bool) (u : Rank V) := traceWeight G p σ s u S z
  let W (s : Bool) := reportWeight G p σ s i o
  have hav (s : Bool) : W s = ((orders V).card : ℝ)⁻¹ * ∑ u ∈ U, f s u :=
    reportWeight_closed G p σ s i S z hcl
  have hlinear (s : Bool) (x : ℝ) : x * W s =
      ((orders V).card : ℝ)⁻¹ * ∑ u ∈ U, x * f s u := by
    rw [hav s, mul_left_comm, ← Finset.mul_sum]
  have hpath (u : Rank V) (hu : u ∈ U) : CliqueEvidence p (f c u) (f (!c) u) :=
    hprev u hu
  have hpos (u : Rank V) (hu : u ∈ U) : 0 < f (!c) u := by
    have hq : 0 < 1-p := sub_pos.mpr hp'
    exact lt_of_lt_of_le (mul_pos hq hq) (hpath u hu).incorrect
  have hwpos : 0 < W (!c) := by
    rw [hav (!c)]
    apply mul_pos (order_scale_pos V)
    exact lt_of_lt_of_le (hpos t ht) (Finset.single_le_sum (f := f (!c))
      (fun u hu => (hpos u hu).le) (show t ∈ U from ht))
  have hweak : p * W (!c) ≤ (1-p) * W c := by
    rw [hlinear (!c) p, hlinear c (1-p)]
    apply mul_le_mul_of_nonneg_left _ (order_scale_pos V).le
    exact Finset.sum_le_sum (fun u hu => (hpath u hu).odds)
  have hgood : replyProb (σ i) o c c = 1 :=
    follow_matching_signal G p hp hp'.le σ he i o c hwpos hweak
  have hforcing (hstrict : p * f (!c) t < (1-p) * f c t) :
      replyProb (σ i) o (!c) c = 1 := by
    apply follow_strict_evidence G p σ he i o c
    change p * W (!c) < (1-p) * W c
    rw [hlinear (!c) p, hlinear c (1-p)]
    apply mul_lt_mul_of_pos_left _ (order_scale_pos V)
    exact Finset.sum_lt_sum (fun u hu => (hpath u hu).odds) ⟨t, ht, hstrict⟩
  obtain ⟨hm, ho⟩ := policyMass_color p (σ i) o c
  change CliqueEvidence p (f c t * policyMass p c (σ i) o c)
    (f (!c) t * policyMass p (!c) (σ i) o c)
  rw [hm, ho, hgood, mul_one, mul_one]
  exact (hpath t ht).extend hp hp' (replyProb_bounds (σ i) o (!c) c) hforcing

/-- Simultaneous induction over all orders and all nonempty closed
    prefixes of the clique. External neighbors may act after the prefix. -/
theorem clique_trace (G : Network V) (C : Finset V) (hc : TwinClique G C)
    (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (c : Bool) :
    ∀ S : Finset V, S ⊆ C → S.Nonempty → ∀ t ∈ orders V,
      EarlierClosed G t S → CliqueEvidence p
        (traceWeight G p σ c t S (fun _ => c))
        (traceWeight G p σ (!c) t S (fun _ => c)) := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hsub hne t ht hcl
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun j => (t j).val) hne
    have hids := hc.last_reports hsub ht hcl hi hmax
    have hrest (s : Bool) : traceWeight G p σ s t S (fun _ => c) =
        traceWeight G p σ s t (S.erase i) (fun _ => c) *
          policyMass p s (σ i) (displayOn (S.erase i) (fun _ => c)) c := by
      rw [traceWeight_erase G p σ s t S (fun _ => c) i hi, reports_display, hids]
    rw [hrest c, hrest (!c)]
    by_cases hne' : (S.erase i).Nonempty
    · have hsub' : S.erase i ⊆ C := by
        intro j hj
        exact hsub (Finset.mem_erase.mp hj).2
      have hclosed (u : Rank V) (hu : u ∈ matchingOrders G i (S.erase i)) :
          EarlierClosed G u (S.erase i) :=
        hc.matching_closed (hsub hi) hsub' (matching_mem.mp hu).2
      have hmem : t ∈ matchingOrders G i (S.erase i) := matching_mem.mpr ⟨ht, hids⟩
      refine clique_append G p hp hp' σ he i (S.erase i) (fun _ => c) c
        hclosed ?_ t hmem
      intro u hu
      exact ih (S.erase i) (Finset.erase_ssubset hi) hsub' hne' u
        (matching_mem.mp hu).1 (hclosed u hu)
    · have hz : S.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
      have hd : displayOn (∅ : Finset V) (fun _ => c) = (fun _ => none) := by
        funext j
        simp [displayOn]
      rw [hz, hd, empty_policy_mass G p hp σ he i c c,
        empty_policy_mass G p hp σ he i (!c) c, bitMass_match, bitMass_opposite]
      simp only [traceWeight, Finset.prod_empty, one_mul]
      exact CliqueEvidence.initial hp hp'

/-- The candidate's clique estimate expressed in actual probabilities
    under each state, for either unanimous color and arbitrary mixing. -/
theorem clique_prefix_evidence (G : Network V) (C : Finset V) (hc : TwinClique G C)
    (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (c : Bool) (S : Finset V) (hsub : S ⊆ C)
    (hne : S.Nonempty) (t : Rank V) (ht : t ∈ orders V) (hcl : EarlierClosed G t S) :
    CliqueEvidence p
      (∑ a, orderMass G p σ c t a * unanimous S a c)
      (∑ a, orderMass G p σ (!c) t a * unanimous S a c) := by
  rw [ordered_unanimity G p σ c t S c hcl, ordered_unanimity G p σ (!c) t S c hcl]
  exact clique_trace G C hc p hp hp' σ he c S hsub hne t ht hcl

/-- A cutoff before all external neighbors automatically gives a closed
    prefix, regardless of the positions of non-neighbors. -/
theorem closed_before_external (G : Network V) (C : Finset V) (t : Rank V) (m : ℕ)
    (habs : ∀ i ∈ C, ∀ j, j ∉ C → G.edge i j = true → m ≤ (t j).val) :
    EarlierClosed G t (C.filter (fun j => (t j).val < m)) := by
  intro i hi j hj
  obtain ⟨hiC, hlt⟩ := Finset.mem_filter.mp hi
  obtain ⟨hedge, hji⟩ := earlier_mem.mp hj
  have hjm := lt_trans hji hlt
  apply Finset.mem_filter.mpr
  refine ⟨?_, hjm⟩
  by_contra hn
  exact (not_lt_of_ge (habs i hiC j hn hedge)) hjm

/-! Exact Bayesian likelihoods when all the earlier neighbors are private
    leaves. A strict majority of their signals and one's own is decisive. -/

def PrivateLeaves (G : Network V) (i : V) (S : Finset V) : Prop :=
  ∀ j ∈ S, ∀ k, G.edge j k = true ↔ k = i

theorem private_leaf_reports (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (S : Finset V)
    (hl : PrivateLeaves G i S) (z : V → Bool) (s : Bool) :
    reportWeight G p σ s i (displayOn S z) =
      ((orders V).card : ℝ)⁻¹ * ((matchingOrders G i S).card : ℝ) *
        ∏ j ∈ S, bitMass p s (z j) := by
  have hn (t : Rank V) (ht : t ∈ matchingOrders G i S) (j : V) (hj : j ∈ S)
      (k : V) (hk : k ∈ earlierSet G t j) : False := by
    have hji : j ∈ earlierSet G t i := by
      rw [(matching_mem.mp ht).2]
      exact hj
    obtain ⟨hedge, hlt⟩ := earlier_mem.mp hk
    have hki := (hl j hj k).mp hedge
    subst k
    exact (not_lt_of_ge (earlier_mem.mp hji).2.le) hlt
  have hcl (t : Rank V) (ht : t ∈ matchingOrders G i S) : EarlierClosed G t S := by
    intro j hj k hk
    exact False.elim (hn t ht j hj k hk)
  have htr (t : Rank V) (ht : t ∈ matchingOrders G i S) :
      traceWeight G p σ s t S z = ∏ j ∈ S, bitMass p s (z j) := by
    unfold traceWeight
    apply Finset.prod_congr rfl
    intro j hj
    have hempty : reports G t z j = (fun _ => none) := by
      apply (reports_empty_iff G t z j).mpr
      intro k hk
      exact hn t ht j hj k (earlier_mem.mpr hk)
    unfold orderKernel
    rw [hempty, empty_policy_mass G p hp σ he j s (z j)]
  rw [reportWeight_closed G p σ s i S z hcl, mul_assoc]
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  calc
    _ = ∑ _t ∈ matchingOrders G i S, ∏ j ∈ S, bitMass p s (z j) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact htr t ht
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem bit_product_counts (p : ℝ) (s : Bool) (S : Finset V) (z : V → Bool) :
    (∏ j ∈ S, bitMass p s (z j)) =
      p ^ (S.filter (fun j => z j = s)).card *
      (1-p) ^ (S.filter (fun j => z j = !s)).card := by
  calc
    _ = ∏ j ∈ S, (if z j = s then p else 1) * (if z j = !s then 1-p else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      cases s <;> cases z j <;> simp [bitMass]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
        Finset.prod_const, Finset.prod_const]

def countWithOwn (S : Finset V) (z : V → Bool) (b c : Bool) : ℕ :=
  (S.filter (fun j => z j = c)).card + if b = c then 1 else 0

theorem private_leaf_information (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (S : Finset V)
    (hl : PrivateLeaves G i S) (z : V → Bool) (b s : Bool) :
    informationMass G p σ s i (displayOn S z) b =
      ((orders V).card : ℝ)⁻¹ * ((matchingOrders G i S).card : ℝ) *
        (p ^ countWithOwn S z b s * (1-p) ^ countWithOwn S z b (!s)) := by
  rw [informationMass, private_leaf_reports G p hp σ he i S hl z s, bit_product_counts]
  unfold countWithOwn
  cases b <;> cases s <;> simp [bitMass, pow_add, pow_succ] <;> ring

theorem signal_count_gap (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (m n : ℕ) (hmn : m < n) :
    p ^ m * (1-p) ^ n < p ^ n * (1-p) ^ m := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have hqp : 1-p < p := by linarith
  have hpow : (1-p) ^ (n-m) < p ^ (n-m) :=
    pow_lt_pow_left₀ hqp hq.le (ne_of_gt (Nat.sub_pos_of_lt hmn))
  calc
    _ = p ^ m * (1-p) ^ m * (1-p) ^ (n-m) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn.le]
    _ < p ^ m * (1-p) ^ m * p ^ (n-m) :=
      mul_lt_mul_of_pos_left hpow (mul_pos (pow_pos hp0 m) (pow_pos hq m))
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hmn.le]

/-- Only leaves precede the parent. A strict combined majority forces
    the corresponding action. The proposition makes no restriction on ties. -/
theorem private_leaf_majority (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i : V) (S : Finset V) (hl : PrivateLeaves G i S)
    (hmatch : (matchingOrders G i S).Nonempty) (z : V → Bool) (b c : Bool)
    (hmaj : countWithOwn S z b (!c) < countWithOwn S z b c) :
    replyProb (σ i) (displayOn S z) b c = 1 := by
  apply strict_reply G p σ he i (displayOn S z) b c
  rw [private_leaf_information G p hp σ he i S hl z b (!c),
    private_leaf_information G p hp σ he i S hl z b c, Bool.not_not]
  exact mul_lt_mul_of_pos_left (signal_count_gap p hp hp' _ _ hmaj)
    (mul_pos (order_scale_pos V) (Nat.cast_pos.mpr (Finset.card_pos.mpr hmatch)))

end SocialLearning



namespace SocialLearning

/-! Relative ranks under the uniform hidden permutation. The distribution
    of relative position is derived by relabeling the rank assignments. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def rankMean (u : Rank V → ℝ) : ℝ :=
  ((orders V).card : ℝ)⁻¹ * ∑ t ∈ orders V, u t

theorem mem_orders_iff (t : Rank V) :
    t ∈ orders V ↔ Function.Injective t := by
  simp [orders]

theorem rankMean_congr {u v : Rank V → ℝ}
    (h : ∀ t ∈ orders V, u t = v t) : rankMean u = rankMean v := by
  unfold rankMean
  rw [Finset.sum_congr rfl h]

theorem rankMean_const (r : ℝ) : rankMean (V := V) (fun _ => r) = r := by
  have hn : ((orders V).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (orders_nonempty V)))
  unfold rankMean
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem rankMean_relabel (e : V ≃ V) (u : Rank V → ℝ) :
    rankMean (fun t => u (t ∘ e)) = rankMean u := by
  unfold rankMean
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  refine Finset.sum_bij (fun t _ => t ∘ e) ?_ ?_ ?_ ?_
  · intro t ht
    exact (mem_orders_iff _).mpr (((mem_orders_iff t).mp ht).comp e.injective)
  · intro t _ v _ h
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm i)
  · intro t ht
    refine ⟨t ∘ e.symm, (mem_orders_iff _).mpr
      (((mem_orders_iff t).mp ht).comp e.symm.injective), ?_⟩
    funext i
    simp
  · intro t _
    rfl

theorem rankMean_orbit (T : Finset V) (i : V) (F : V → Rank V → ℝ)
    (hs : ∀ j ∈ T, rankMean (F j) = rankMean (F i)) :
    (T.card : ℝ) * rankMean (F i) = rankMean (fun t => ∑ j ∈ T, F j t) := by
  calc
    _ = ∑ _j ∈ T, rankMean (F i) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j ∈ T, rankMean (F j) :=
      Finset.sum_congr rfl (fun j hj => (hs j hj).symm)
    _ = _ := by
      unfold rankMean
      rw [← Finset.mul_sum, Finset.sum_comm]

def rankBefore (T : Finset V) (t : Rank V) (i : V) : Finset V :=
  T.filter (fun j => (t j).val < (t i).val)

theorem swap_member {T : Finset V} {i j : V} (hi : i ∈ T) (hj : j ∈ T) (k : V) :
    Equiv.swap i j k ∈ T ↔ k ∈ T := by
  by_cases hki : k = i
  · subst k
    simp [hi, hj]
  by_cases hkj : k = j
  · subst k
    simp [hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem rankBefore_relabel (T : Finset V) (t : Rank V) (i : V) (e : V ≃ V)
    (he : ∀ j, e j ∈ T ↔ j ∈ T) (k : V) :
    k ∈ rankBefore T (t ∘ e) i ↔ e k ∈ rankBefore T t (e i) := by
  simp [rankBefore, he]

theorem rankBefore_relabel_card (T : Finset V) (t : Rank V) (i : V) (e : V ≃ V)
    (he : ∀ j, e j ∈ T ↔ j ∈ T) :
    (rankBefore T (t ∘ e) i).card = (rankBefore T t (e i)).card := by
  have hm := rankBefore_relabel T t i e he
  refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
  · intro j hj
    exact (hm j).mp hj
  · intro j _ k _ hjk
    exact e.injective hjk
  · intro j hj
    refine ⟨e.symm j, (hm (e.symm j)).mpr ?_, e.apply_symm_apply j⟩
    rw [e.apply_symm_apply]
    exact hj

/-- In any injective order, the relative positions on a subset occur
    exactly once each. Remove its latest vertex in the induction. -/
theorem ranks_on_set (T : Finset V) (t : Rank V) (ht : t ∈ orders V) (f : ℕ → ℝ) :
    (∑ j ∈ T, f (rankBefore T t j).card) = ∑ k ∈ Finset.range T.card, f k := by
  have hinj := (mem_orders_iff t).mp ht
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T (fun j => (t j).val) hne
      have hlast : rankBefore T t i = T.erase i := by
        ext j
        constructor
        · intro hj
          obtain ⟨hjT, hlt⟩ := Finset.mem_filter.mp hj
          refine Finset.mem_erase.mpr ⟨?_, hjT⟩
          intro he
          subst j
          exact lt_irrefl _ hlt
        · intro hj
          obtain ⟨hne', hjT⟩ := Finset.mem_erase.mp hj
          exact Finset.mem_filter.mpr ⟨hjT,
            lt_of_le_of_ne (hmax j hjT) (fun h => hne' (hinj (Fin.ext h)))⟩
      have hkeep (j : V) (hj : j ∈ T.erase i) :
          rankBefore T t j = rankBefore (T.erase i) t j := by
        ext k
        constructor
        · intro hk
          obtain ⟨hkT, hlt⟩ := Finset.mem_filter.mp hk
          have hki : k ≠ i := by
            intro he
            subst k
            exact (not_lt_of_ge (hmax j (Finset.mem_erase.mp hj).2)) hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hki, hkT⟩, hlt⟩
        · intro hk
          obtain ⟨hkT, hlt⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hkT).2, hlt⟩
      have hs : (∑ j ∈ T.erase i, f (rankBefore T t j).card) =
          ∑ k ∈ Finset.range (T.erase i).card, f k := by
        calc
          _ = ∑ j ∈ T.erase i, f (rankBefore (T.erase i) t j).card := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hkeep j hj]
          _ = _ := ih (T.erase i) (Finset.erase_ssubset hi)
      calc
        _ = ∑ j ∈ insert i (T.erase i), f (rankBefore T t j).card := by
          rw [Finset.insert_erase hi]
        _ = _ := by
          rw [Finset.sum_insert (by simp), hs, hlast, ← Finset.card_erase_add_one hi,
            Finset.sum_range_succ, add_comm]
    · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst T
      simp

/-- Every specified member has the uniform relative position in `T`. -/
theorem rankMean_position (T : Finset V) (i : V) (hi : i ∈ T) (f : ℕ → ℝ) :
    (T.card : ℝ) * rankMean (fun t => f (rankBefore T t i).card) =
      ∑ k ∈ Finset.range T.card, f k := by
  let F : V → Rank V → ℝ := fun j t => f (rankBefore T t j).card
  have hs (j : V) (hj : j ∈ T) : rankMean (F j) = rankMean (F i) := by
    let e : V ≃ V := Equiv.swap i j
    have he : e i = j := Equiv.swap_apply_left _ _
    rw [← rankMean_relabel e (F i)]
    apply rankMean_congr
    intro t _
    change f (rankBefore T t j).card = f (rankBefore T (t ∘ e) i).card
    rw [rankBefore_relabel_card T t i e (swap_member hi hj), he]
  calc
    _ = rankMean (fun t => ∑ j ∈ T, F j t) := rankMean_orbit T i F hs
    _ = rankMean (V := V) (fun _ => ∑ k ∈ Finset.range T.card, f k) := by
      apply rankMean_congr
      intro t ht
      exact ranks_on_set T t ht f
    _ = _ := rankMean_const _

/-- The number of members of `T` preceding an outside vertex is uniform
    from zero through `T.card`, even with arbitrary other vertices. -/
theorem rankMean_other (T : Finset V) (i : V) (hi : i ∉ T) (f : ℕ → ℝ) :
    ((T.card : ℝ) + 1) * rankMean (fun t => f (rankBefore T t i).card) =
      ∑ k ∈ Finset.range (T.card + 1), f k := by
  have h (t : Rank V) : rankBefore (insert i T) t i = rankBefore T t i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [rankBefore]
    · simp [rankBefore, hj]
  have hc : (insert i T).card = T.card + 1 := by simp [hi]
  simpa only [h, hc, Nat.cast_add, Nat.cast_one] using
    rankMean_position (insert i T) i (Finset.mem_insert_self i T) f

/-- Probability of seeing exactly one specified member of `T` before `i`,
    in a form that does not require division. -/
theorem rankMean_singleton (T : Finset V) (i : V) (hi : i ∉ T) (x : V) (hx : x ∈ T) :
    (T.card : ℝ) * ((T.card : ℝ) + 1) *
      rankMean (fun t => if rankBefore T t i = {x} then 1 else 0) = 1 := by
  let F : V → Rank V → ℝ := fun y t => if rankBefore T t i = {y} then 1 else 0
  have hs (y : V) (hy : y ∈ T) : rankMean (F y) = rankMean (F x) := by
    let e : V ≃ V := Equiv.swap x y
    have hix : i ≠ x := by
      intro h
      apply hi
      rw [h]
      exact hx
    have hiy : i ≠ y := by
      intro h
      apply hi
      rw [h]
      exact hy
    have hei : e i = i := Equiv.swap_apply_of_ne_of_ne hix hiy
    have hex : e x = y := Equiv.swap_apply_left _ _
    have hxy (v : V) : e v = y ↔ v = x := by
      rw [← hex]
      exact e.injective.eq_iff
    have heq (t : Rank V) : rankBefore T (t ∘ e) i = {x} ↔ rankBefore T t i = {y} := by
      have hm (v : V) : v ∈ rankBefore T (t ∘ e) i ↔ e v ∈ rankBefore T t i := by
        have h := rankBefore_relabel T t i e (swap_member hx hy) v
        rw [hei] at h
        exact h
      constructor
      · intro h
        ext v
        obtain ⟨u, hu⟩ := e.surjective v
        subst v
        rw [← hm u, h, Finset.mem_singleton, Finset.mem_singleton, hxy u]
      · intro h
        ext v
        rw [hm v, h, Finset.mem_singleton, Finset.mem_singleton, hxy v]
    rw [← rankMean_relabel e (F x)]
    apply rankMean_congr
    intro t _
    simp only [F, heq t]
  have hsum (t : Rank V) : (∑ y ∈ T, F y t) =
      if (rankBefore T t i).card = 1 then 1 else 0 := by
    by_cases h : (rankBefore T t i).card = 1
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
      have hym : y ∈ rankBefore T t i := by rw [hy]; simp
      have hyT : y ∈ T := (Finset.mem_filter.mp hym).1
      rw [ite_eq_left h]
      simp [F, hy, hyT]
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right (fun hy => h (Finset.card_eq_one.mpr ⟨y, hy⟩))
  have hm : 1 ∈ Finset.range (T.card + 1) :=
    Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.card_pos.mpr ⟨x, hx⟩))
  have hu := rankMean_other T i hi (fun k => if k = 1 then 1 else 0)
  calc
    _ = ((T.card : ℝ) + 1) * ((T.card : ℝ) * rankMean (F x)) := by
      unfold F
      ring
    _ = ((T.card : ℝ) + 1) * rankMean (fun t => ∑ y ∈ T, F y t) := by
      rw [rankMean_orbit T x F hs]
    _ = ((T.card : ℝ) + 1) *
        rankMean (fun t => if (rankBefore T t i).card = 1 then 1 else 0) := by
      exact congrArg (fun r : ℝ => ((T.card : ℝ) + 1) * r)
        (rankMean_congr (fun t _ => hsum t))
    _ = _ := by
      rw [hu]
      simp [hm]

/-! Observable restrictions on deviations. A weight may depend on the
    earlier identities and colors. It may not use the concealed ranks. -/

def playMean (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (u : Rank V → (V → Bool) → ℝ) : ℝ :=
  rankMean (fun t => ∑ a, orderMass G p σ s t a * u t a)

theorem playMean_mono (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) {u v : Rank V → (V → Bool) → ℝ}
    (h : ∀ t ∈ orders V, ∀ a, u t a ≤ v t a) :
    playMean G p σ s u ≤ playMean G p σ s v := by
  unfold playMean rankMean
  apply mul_le_mul_of_nonneg_left _ (order_scale_pos V).le
  apply Finset.sum_le_sum
  intro t ht
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (h t ht a) (orderMass_nonneg G hp hp' σ s t a)

theorem report_expectation (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (u : (V → Option Bool) → ℝ) :
    (∑ o, reportWeight G p σ s i o * u o) =
      playMean G p σ s (fun t a => u (reports G t a i)) := by
  rw [report_weight_sum]
  unfold playMean rankMean
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  apply Finset.sum_congr rfl
  intro t _
  have hc := sum_cut (fun j => (t j).val) (orderKernel G p σ s t)
    (fun j a => policyMass_sum p s (σ j) (reports G t a j))
    (orderKernel_causal G p σ s t) (t i).val (fun a => u (reports G t a i)) (by
      intro a b hab
      rw [reports_prev G t a b i hab])
  exact hc.symm

theorem binary_weighted_score (f : Bool → ℝ) (hf : f true + f false = 1)
    (x : ℝ) (b c : Bool) :
    f b * (x * score b c) + f (!b) * (x * score (!b) c) =
      f b * (x * f c) + f (!b) * (x * f c) := by
  rw [← add_mul, binary_pair hf b, one_mul]
  cases b <;> cases c <;> simp [score, mul_comm]

/-- Conditional averaging at a vertex remains valid after multiplying
    the payoff by any function of its strict past. -/
theorem weighted_kernel_action (t : V → ℕ) (k : BinaryKernel V)
    (hprob : ∀ i a, k i a true + k i a false = 1) (hk : Causal t k)
    (i : V) (c : Bool) (u : (V → Bool) → ℝ)
    (hu : ∀ a b, (∀ j, t j < t i → a j = b j) → u a = u b) :
    (∑ a, (∏ j, k j a (a j)) * (u a * score (a i) c)) =
      ∑ a, (∏ j, k j a (a j)) * (u a * k i a c) := by
  have hleft (a b : V → Bool) (hab : ∀ j, t j < t i + 1 → a j = b j) :
      u a * score (a i) c = u b * score (b i) c := by
    have he : ∀ j, t j < t i → a j = b j :=
      fun j hj => hab j (lt_trans hj (Nat.lt_succ_self _))
    rw [hu a b he, hab i (Nat.lt_succ_self _)]
  have hright (a b : V → Bool) (hab : ∀ j, t j < t i + 1 → a j = b j) :
      u a * k i a c = u b * k i b c := by
    have he : ∀ j, t j < t i → a j = b j :=
      fun j hj => hab j (lt_trans hj (Nat.lt_succ_self _))
    rw [hu a b he, hk i a b he]
  rw [sum_cut t k hprob hk (t i + 1) (fun a => u a * score (a i) c) hleft,
    sum_cut t k hprob hk (t i + 1) (fun a => u a * k i a c) hright]
  refine weighted_pairs i (pastFactor t k (t i + 1)) (pastFactor t k (t i + 1))
    (fun a => u a * score (a i) c) (fun a => u a * k i a c) ?_ ?_ ?_
  · intro a j hji
    by_cases hj : t j < t i + 1
    · have he := causal_reverse hk (Nat.le_of_lt_succ hj) a
      simp only [pastFactor, he, reverseAt_other i a hji]
    · simp only [pastFactor, ite_eq_right hj, reverseAt_other i a hji]
  · intro a j _
    rfl
  · intro a
    have he := causal_reverse hk (i := i) (j := i) le_rfl a
    have hu' : u (reverseAt i a) = u a := by
      apply hu
      intro j hj
      apply reverseAt_other
      intro h
      subst j
      exact lt_irrefl _ hj
    simp only [pastFactor, ite_eq_left (Nat.lt_succ_self (t i)), he, reverseAt_same, hu']
    exact binary_weighted_score (k i a) (hprob i a) (u a) (a i) c

def errorAt (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool) (i : V)
    (w : (V → Option Bool) → ℝ) : ℝ :=
  playMean G p σ s (fun t a => w (reports G t a i) * score (a i) (!s))

theorem errorAt_reports (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (w : (V → Option Bool) → ℝ) :
    errorAt G p σ s i w =
      ∑ o, reportWeight G p σ s i o * (w o * policyMass p s (σ i) o (!s)) := by
  rw [report_expectation G p σ s i (fun o => w o * policyMass p s (σ i) o (!s))]
  unfold errorAt playMean
  apply rankMean_congr
  intro t _
  exact weighted_kernel_action (fun j => (t j).val) (orderKernel G p σ s t)
    (fun j a => policyMass_sum p s (σ j) (reports G t a j))
    (orderKernel_causal G p σ s t) i (!s) (fun a => w (reports G t a i)) (by
      intro a b hab
      rw [reports_prev G t a b i hab])

theorem errorAt_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (i : V) (w : (V → Option Bool) → ℝ)
    (hw : ∀ o, 0 ≤ w o) : 0 ≤ errorAt G p σ s i w := by
  rw [errorAt_reports]
  apply Finset.sum_nonneg
  intro o _
  exact mul_nonneg (reportWeight_nonneg G hp hp' σ s i o)
    (mul_nonneg (hw o) (policyMass_nonneg hp hp' s (σ i) o (!s)))

theorem errorAt_full (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool) (i : V) :
    errorAt G p σ s i (fun _ => 1) = 1 - conditionalAccuracy (inducedLaw G p σ) s i := by
  rw [errorAt_reports, conditional_payoff]
  simp only [one_mul]
  rw [← reportWeight_sum G p σ s i, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  have hb := binary_pair (policyMass_sum p s (σ i) o) s
  have hcomp : policyMass p s (σ i) o (!s) = 1 - policyMass p s (σ i) o s := by
    linarith
  rw [hcomp, mul_sub, mul_one]

theorem total_error (G : Network V) (p : ℝ) (σ : Profile V) (i : V) :
    errorAt G p σ true i (fun _ => 1) + errorAt G p σ false i (fun _ => 1) =
      2 * (1 - accuracy (inducedLaw G p σ) i) := by
  rw [errorAt_full, errorAt_full, accuracy]
  ring

theorem state_error_le_total (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (i : V) :
    errorAt G p σ s i (fun _ => 1) ≤ 2 * (1 - accuracy (inducedLaw G p σ) i) := by
  rw [← total_error]
  cases s
  · exact le_add_of_nonneg_left (errorAt_nonneg G hp hp' σ true i _ (fun _ => zero_le_one))
  · exact le_add_of_nonneg_right (errorAt_nonneg G hp hp' σ false i _ (fun _ => zero_le_one))

/-- At a report, the equilibrium error summed across states is bounded
    by the error of either constant action. The private signal is still
    available to the actual strategy. -/
theorem observation_error_le (G : Network V) (p : ℝ) (σ : Profile V)
    (he : IsEquilibrium G p σ) (i : V) (o : V → Option Bool) (c : Bool) :
    reportWeight G p σ true i o * policyMass p true (σ i) o false +
      reportWeight G p σ false i o * policyMass p false (σ i) o true ≤
        reportWeight G p σ c i o := by
  have h (b : Bool) := (equilibrium_iff_pointwise G p σ).mp he i o b
  cases c
  · have hr := h true ⟨1, by simp⟩
    have hb := h false ⟨1, by simp⟩
    simp [choiceValue, informationMass, policyMass, bitMass] at hr hb ⊢
    linarith only [hr, hb]
  · have hr := h true ⟨0, by simp⟩
    have hb := h false ⟨0, by simp⟩
    simp [choiceValue, informationMass, policyMass, bitMass] at hr hb ⊢
    linarith only [hr, hb]

/-- A nonnegative cost in each state can bound the error whenever at
    least one of its two values is at least one at each report. This
    includes copying a neighbor and the exponential majority bound. -/
theorem weighted_error_bound (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V)
    (w : (V → Option Bool) → ℝ) (hw : ∀ o, 0 ≤ w o)
    (cost : Bool → (V → Option Bool) → ℝ) (hc : ∀ s o, 0 ≤ cost s o)
    (hlarge : ∀ o, 1 ≤ cost true o ∨ 1 ≤ cost false o) :
    errorAt G p σ true i w + errorAt G p σ false i w ≤
      playMean G p σ true (fun t a => w (reports G t a i) * cost true (reports G t a i)) +
      playMean G p σ false (fun t a => w (reports G t a i) * cost false (reports G t a i)) := by
  rw [errorAt_reports, errorAt_reports,
    ← report_expectation G p σ true i (fun o => w o * cost true o),
    ← report_expectation G p σ false i (fun o => w o * cost false o),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  have hr (s : Bool) := reportWeight_nonneg G hp hp' σ s i o
  have hbig (s : Bool) (h : 1 ≤ cost s o) :
      reportWeight G p σ s i o ≤ reportWeight G p σ s i o * cost s o := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hr s)
  have hlocal : reportWeight G p σ true i o * policyMass p true (σ i) o false +
      reportWeight G p σ false i o * policyMass p false (σ i) o true ≤
      reportWeight G p σ true i o * cost true o + reportWeight G p σ false i o * cost false o := by
    rcases hlarge o with h | h
    · exact (observation_error_le G p σ he i o true).trans ((hbig true h).trans
        (le_add_of_nonneg_right (mul_nonneg (hr false) (hc false o))))
    · exact (observation_error_le G p σ he i o false).trans ((hbig false h).trans
        (le_add_of_nonneg_left (mul_nonneg (hr true) (hc true o))))
  calc
    _ = w o * (reportWeight G p σ true i o * policyMass p true (σ i) o false +
        reportWeight G p σ false i o * policyMass p false (σ i) o true) := by
      simp only [Bool.not_true, Bool.not_false]
      ring
    _ ≤ w o * (reportWeight G p σ true i o * cost true o +
        reportWeight G p σ false i o * cost false o) :=
      mul_le_mul_of_nonneg_left hlocal (hw o)
    _ = _ := by ring

def seenWeight (j : V) (o : V → Option Bool) : ℝ := if o j = none then 0 else 1

def copyCost (j : V) (s : Bool) (o : V → Option Bool) : ℝ :=
  if o j = some s then 0 else 1

/-- The joint error of a vertex on the event that it sees another
    vertex is bounded by the latter's ordinary error. -/
theorem copy_when_seen (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i j : V) :
    errorAt G p σ true i (seenWeight j) + errorAt G p σ false i (seenWeight j) ≤
      2 * (1 - accuracy (inducedLaw G p σ) j) := by
  have hw (o : V → Option Bool) : 0 ≤ seenWeight j o := by
    unfold seenWeight
    split <;> simp
  have hc (s : Bool) (o : V → Option Bool) : 0 ≤ copyCost j s o := by
    unfold copyCost
    split <;> simp
  have hlarge (o : V → Option Bool) : 1 ≤ copyCost j true o ∨ 1 ≤ copyCost j false o := by
    cases h : o j with
    | none => simp [copyCost, h]
    | some b => cases b <;> simp [copyCost, h]
  have h := weighted_error_bound G hp hp' σ he i (seenWeight j) hw (copyCost j) hc hlarge
  have hpath (s : Bool) :
      playMean G p σ s (fun t a => seenWeight j (reports G t a i) *
        copyCost j s (reports G t a i)) ≤ errorAt G p σ s j (fun _ => 1) := by
    unfold errorAt
    apply playMean_mono G hp hp' σ s
    intro t _ a
    by_cases he' : G.edge i j = true ∧ (t j).val < (t i).val
    · have hj : reports G t a i j = some (a j) := by
        simp only [reports, ite_eq_left he']
      cases s <;> cases ha : a j <;> simp [seenWeight, copyCost, hj, score, ha]
    · have hj : reports G t a i j = none := by
        simp only [reports, ite_eq_right he']
      cases s <;> cases ha : a j <;> simp [seenWeight, copyCost, hj, score, ha]
  rw [← total_error]
  exact h.trans (add_le_add (hpath true) (hpath false))

/-! A rational exponential bound for private leaves. A correct report
    contributes `1/(2p)` and an incorrect one contributes `2p`. The
    mean factor is strictly below one for every informative signal. -/

def leafRate (p : ℝ) : ℝ := 1 / 2 + 2*p*(1-p)

def leafTilt (p : ℝ) (s b : Bool) : ℝ := if b = s then (2*p)⁻¹ else 2*p

theorem leafRate_bounds (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1) :
    0 < leafRate p ∧ leafRate p < 1 := by
  have hpos : 0 < 2*p := by linarith
  have hgap : 0 < 2*p-1 := by linarith
  unfold leafRate
  constructor
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hpos.le (sub_nonneg.mpr hp'))
  · linarith [mul_pos hgap hgap]

theorem leafTilt_nonneg (p : ℝ) (hp : 1 / 2 < p) (s b : Bool) :
    0 ≤ leafTilt p s b := by
  have h : 0 ≤ 2*p := by linarith
  unfold leafTilt
  split
  · exact inv_nonneg.mpr h
  · exact h

theorem leafTilt_pair (p : ℝ) (hp : 1 / 2 < p) (b : Bool) :
    leafTilt p true b * leafTilt p false b = 1 := by
  have h : 2*p ≠ 0 := by linarith
  cases b
  · change 2*p * (2*p)⁻¹ = 1
    exact mul_inv_cancel₀ h
  · change (2*p)⁻¹ * (2*p) = 1
    exact inv_mul_cancel₀ h

theorem leafTilt_mean (p : ℝ) (hp : 1 / 2 < p) (s : Bool) :
    bitMass p s true * leafTilt p s true + bitMass p s false * leafTilt p s false =
      leafRate p := by
  have h : 2*p ≠ 0 := by linarith
  have hx : p * (2*p)⁻¹ = 1 / 2 := by
    have h2 := mul_inv_cancel₀ h
    rw [mul_assoc] at h2
    linarith
  cases s
  · change (1-p)*(2*p) + p*(2*p)⁻¹ = _
    rw [hx, leafRate]
    ring
  · change p*(2*p)⁻¹ + (1-p)*(2*p) = _
    rw [hx, leafRate]
    ring

def observedIn (L : Finset V) (o : V → Option Bool) : Finset V :=
  L.filter (fun j => o j ≠ none)

def leafPenalty (p : ℝ) (L : Finset V) (s : Bool) (o : V → Option Bool) : ℝ :=
  ∏ j ∈ observedIn L o, leafTilt p s ((o j).getD false)

theorem leafPenalty_nonneg (p : ℝ) (hp : 1 / 2 < p) (L : Finset V)
    (s : Bool) (o : V → Option Bool) : 0 ≤ leafPenalty p L s o := by
  unfold leafPenalty
  exact Finset.prod_nonneg (fun j _ => leafTilt_nonneg p hp s ((o j).getD false))

theorem leafPenalty_large (p : ℝ) (hp : 1 / 2 < p) (L : Finset V)
    (o : V → Option Bool) : 1 ≤ leafPenalty p L true o ∨ 1 ≤ leafPenalty p L false o := by
  have hpair : leafPenalty p L true o * leafPenalty p L false o = 1 := by
    unfold leafPenalty
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    exact leafTilt_pair p hp _
  rcases le_or_gt 1 (leafPenalty p L true o) with h | h
  · exact Or.inl h
  · right
    have hm := mul_le_mul_of_nonneg_right h.le (leafPenalty_nonneg p hp L false o)
    rw [hpair, one_mul] at hm
    exact hm

theorem privateLeaves_exclude_parent (G : Network V) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) : i ∉ L := by
  intro hi
  have h := (hl i hi i).mpr rfl
  rw [G.loopless i] at h
  cases h

theorem observedIn_private (G : Network V) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) (t : Rank V) (a : V → Bool) :
    observedIn L (reports G t a i) = rankBefore L t i := by
  ext j
  by_cases hj : j ∈ L
  · have he : G.edge i j = true := (G.symm i j).trans ((hl j hj i).mpr rfl)
    by_cases ht : (t j).val < (t i).val <;>
      simp [observedIn, rankBefore, reports, hj, he, ht]
  · simp [observedIn, rankBefore, hj]

theorem private_earlier_empty (G : Network V) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) (t : Rank V) (j : V) (hj : j ∈ rankBefore L t i)
    (a : V → Bool) : reports G t a j = (fun _ => none) := by
  obtain ⟨hjL, hji⟩ := Finset.mem_filter.mp hj
  apply (reports_empty_iff G t a j).mpr
  intro k hk
  have hki := (hl j hjL k).mp hk.1
  subst k
  exact (not_lt_of_ge hji.le) hk.2

theorem leafPenalty_reports (G : Network V) (p : ℝ) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) (s : Bool) (t : Rank V) (a : V → Bool) :
    leafPenalty p L s (reports G t a i) = ∏ j ∈ rankBefore L t i, leafTilt p s (a j) := by
  unfold leafPenalty
  rw [observedIn_private G i L hl t a]
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨hjL, hlt⟩ := Finset.mem_filter.mp hj
  have he : G.edge i j = true := (G.symm i j).trans ((hl j hjL i).mpr rfl)
  simp [reports, he, hlt]

/-- Reweighting the kernels at vertices with empty reports and normalizing
    the new kernels proves the exact exponential moment. Other vertices
    can depend arbitrarily on these early actions. -/
theorem ordered_leaf_moment (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool) (t : Rank V) (T : Finset V)
    (hempty : ∀ j ∈ T, ∀ a, reports G t a j = (fun _ => none)) :
    (∑ a, orderMass G p σ s t a * ∏ j ∈ T, leafTilt p s (a j)) =
      leafRate p ^ T.card := by
  have hd : leafRate p ≠ 0 := ne_of_gt (leafRate_bounds p hp hp').1
  let k : BinaryKernel V := fun j a b =>
    if j ∈ T then bitMass p s b * leafTilt p s b / leafRate p
    else orderKernel G p σ s t j a b
  have hn : (∑ a, ∏ j, k j a (a j)) = 1 := by
    apply normalized_product (fun j => (t j).val) k
    · intro j a
      by_cases hj : j ∈ T
      · simp only [k, ite_eq_left hj]
        rw [← add_div, leafTilt_mean p hp s, div_self hd]
      · simp only [k, ite_eq_right hj]
        exact policyMass_sum p s (σ j) (reports G t a j)
    · intro j a b hab
      have hker := orderKernel_causal G p σ s t j a b hab
      funext d
      simp only [k, hker]
  have hprod (v : V → ℝ) :
      (∏ j ∈ T, v j) = ∏ j : V, if j ∈ T then v j else 1 := by
    have hT : Finset.univ.filter (fun j => j ∈ T) = T := by
      ext j
      simp
    rw [← Finset.prod_filter, hT]
  have hpow : leafRate p ^ T.card = ∏ j : V, if j ∈ T then leafRate p else 1 := by
    simpa only [Finset.prod_const] using hprod (fun _ => leafRate p)
  calc
    _ = ∑ a, (∏ j, k j a (a j)) * leafRate p ^ T.card := by
      apply Finset.sum_congr rfl
      intro a _
      rw [orderMass, hprod (fun j => leafTilt p s (a j)), hpow,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ T
      · have hker : orderKernel G p σ s t j a (a j) = bitMass p s (a j) := by
          unfold orderKernel
          rw [hempty j hj a, empty_policy_mass G p hp σ he j s (a j)]
        simp only [k, ite_eq_left hj, hker]
        exact (div_mul_cancel₀ _ hd).symm
      · simp [k, hj]
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

theorem private_leaf_moment (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) (w : ℕ → ℝ) :
    playMean G p σ s (fun t a => w (observedIn L (reports G t a i)).card *
      leafPenalty p L s (reports G t a i)) =
      rankMean (fun t => w (rankBefore L t i).card * leafRate p ^ (rankBefore L t i).card) := by
  unfold playMean
  apply rankMean_congr
  intro t _
  calc
    _ = w (rankBefore L t i).card *
        ∑ a, orderMass G p σ s t a * ∏ j ∈ rankBefore L t i, leafTilt p s (a j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change orderMass G p σ s t a *
        (w (observedIn L (reports G t a i)).card * leafPenalty p L s (reports G t a i)) = _
      rw [leafPenalty_reports G p i L hl s t a, observedIn_private G i L hl t a,
        mul_left_comm]
    _ = _ := by
      rw [ordered_leaf_moment G p hp hp' σ he s t (rankBefore L t i)
        (private_earlier_empty G i L hl t)]

/-- Weighted error bound for the parent. All weights are functions solely
    of the number of earlier private leaves, which the parent observes. -/
theorem private_leaf_weighted_error (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ((L.card : ℝ) + 1) *
      (errorAt G p σ true i (fun o => w (observedIn L o).card) +
       errorAt G p σ false i (fun o => w (observedIn L o).card)) ≤
       2 * ∑ k ∈ Finset.range (L.card + 1), w k * leafRate p ^ k := by
  have h := weighted_error_bound G (show 0 ≤ p by linarith) hp' σ he i
    (fun o => w (observedIn L o).card) (fun o => hw _) (leafPenalty p L)
    (leafPenalty_nonneg p hp L) (leafPenalty_large p hp L)
  rw [private_leaf_moment G p hp hp' σ he true i L hl w,
    private_leaf_moment G p hp hp' σ he false i L hl w] at h
  have hm := rankMean_other L i (privateLeaves_exclude_parent G i L hl)
    (fun k => w k * leafRate p ^ k)
  have hcard : 0 ≤ (L.card : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  rw [← hm]
  exact (mul_le_mul_of_nonneg_left h hcard).trans (le_of_eq (by ring))

theorem geometric_sum_identity (r : ℝ) (n : ℕ) :
    (1-r) * (∑ k ∈ Finset.range n, r ^ k) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Ordinary ex ante error is of order the reciprocal of the number of
    private leaves. The agent may have any additional neighbors. -/
theorem private_leaf_error (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) :
    1 - accuracy (inducedLaw G p σ) i ≤
      1 / ((1 - leafRate p) * ((L.card : ℝ) + 1)) := by
  have h := private_leaf_weighted_error G p hp hp' σ he i L hl
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at h
  rw [total_error] at h
  obtain ⟨hr, hr'⟩ := leafRate_bounds p hp hp'
  have hd := sub_pos.mpr hr'
  have hcard : 0 < (L.card : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hb := mul_le_mul_of_nonneg_left h hd.le
  have hg := geometric_sum_identity (leafRate p) (L.card + 1)
  have hpow := pow_nonneg hr.le (L.card + 1)
  apply (le_div_iff₀ (mul_pos hd hcard)).mpr
  linarith only [hb, hg, hpow]

def leafGate (L : Finset V) (J : ℕ) (o : V → Option Bool) : ℝ :=
  if J ≤ (observedIn L o).card then 1 else 0

/-- The joint probability of error and at least `J` earlier leaves is
    exponentially small. The sum across the two states is twice the
    ex ante probability under the fair prior. -/
theorem private_leaf_tail (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i : V) (L : Finset V)
    (hl : PrivateLeaves G i L) (J : ℕ) :
    errorAt G p σ true i (leafGate L J) + errorAt G p σ false i (leafGate L J) ≤
      2 * leafRate p ^ J := by
  let w : ℕ → ℝ := fun k => if J ≤ k then 1 else 0
  have hw (k : ℕ) : 0 ≤ w k := by
    unfold w
    split <;> simp
  have h := private_leaf_weighted_error G p hp hp' σ he i L hl w hw
  obtain ⟨hr, hr'⟩ := leafRate_bounds p hp hp'
  have hpowers (n : ℕ) : leafRate p ^ n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_left hr'.le (pow_nonneg hr.le n)).trans
        (by simpa only [mul_one] using ih)
  have hterm (k : ℕ) : w k * leafRate p ^ k ≤ leafRate p ^ J := by
    by_cases hj : J ≤ k
    · simp only [w, ite_eq_left hj, one_mul]
      calc
        _ = leafRate p ^ J * leafRate p ^ (k-J) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        _ ≤ leafRate p ^ J * 1 :=
          mul_le_mul_of_nonneg_left (hpowers (k-J)) (pow_nonneg hr.le J)
        _ = _ := mul_one _
    · simp only [w, ite_eq_right hj, zero_mul]
      exact pow_nonneg hr.le J
  have hsum : (∑ k ∈ Finset.range (L.card + 1), w k * leafRate p ^ k) ≤
      ∑ _k ∈ Finset.range (L.card + 1), leafRate p ^ J :=
    Finset.sum_le_sum (fun k _ => hterm k)
  have hu := h.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_left_comm (2 : ℝ) ((L.card : ℝ) + 1)] at hu
  have hcard : 0 < (L.card : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  by_contra hn
  exact (not_lt_of_ge hu) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hcard)

/-! An application to an observer that sees just one neighbor. The
    identity information is evaluated under the hidden permutation. -/

def neighborSet (G : Network V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => G.edge i j = true)

def identityChance (G : Network V) (i : V) (S : Finset V) : ℝ :=
  rankMean (fun t => if earlierSet G t i = S then 1 else 0)

def onlyReport (j : V) (c : Bool) : V → Option Bool := displayOn {j} (fun _ => c)

theorem singleton_identity_count (G : Network V) (i j : V) (hij : G.edge i j = true) :
    ((neighborSet G i).card : ℝ) * (((neighborSet G i).card : ℝ) + 1) *
      identityChance G i {j} = 1 := by
  have hi : i ∉ neighborSet G i := by simp [neighborSet, G.loopless]
  have hj : j ∈ neighborSet G i := by simp [neighborSet, hij]
  have h (t : Rank V) : earlierSet G t i = rankBefore (neighborSet G i) t i := by
    ext k
    simp [earlierSet, rankBefore, neighborSet]
  unfold identityChance
  simp only [h]
  exact rankMean_singleton (neighborSet G i) i hi j hj

theorem single_report_total (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i j : V) (c : Bool) :
    reportWeight G p σ s i (onlyReport j c) +
      reportWeight G p σ s i (onlyReport j (!c)) = identityChance G i {j} := by
  rw [reportWeight_order, reportWeight_order, ← mul_add, ← Finset.sum_add_distrib]
  unfold identityChance rankMean
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_add_distrib]
  change _ = if earlierSet G t i = {j} then (1 : ℝ) else 0
  by_cases h : earlierSet G t i = {j}
  · rw [ite_eq_left h, ← orderMass_sum G p σ s t]
    apply Finset.sum_congr rfl
    intro a _
    cases c <;> cases ha : a j <;>
      simp [onlyReport, reports_display, displayOn_eq_iff, h, ha]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    simp [onlyReport, reports_display, displayOn_eq_iff, h]

theorem wrong_single_report (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (i j : V) :
    reportWeight G p σ s i (onlyReport j (!s)) ≤
      2 * (1 - accuracy (inducedLaw G p σ) j) := by
  calc
    _ = playMean G p σ s (fun t a =>
        if reports G t a i = onlyReport j (!s) then 1 else 0) := by
      rw [← report_expectation G p σ s i (fun o => if o = onlyReport j (!s) then 1 else 0)]
      simp [mul_ite]
    _ ≤ errorAt G p σ s j (fun _ => 1) := by
      unfold errorAt
      apply playMean_mono G hp hp' σ s
      intro t _ a
      by_cases h : reports G t a i = onlyReport j (!s)
      · rw [ite_eq_left h]
        rw [onlyReport, reports_display, displayOn_eq_iff] at h
        have ha : a j = !s := h.2 j (Finset.mem_singleton_self j)
        simp [ha, score]
      · rw [ite_eq_right h, one_mul]
        unfold score
        split <;> simp
    _ ≤ _ := state_error_le_total G hp hp' σ s j

/-- A sufficiently accurate sole observed neighbor is followed on
    either private signal, including the adverse one. -/
theorem strict_single_copy (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i j : V)
    (herr : 2 * (1 - accuracy (inducedLaw G p σ) j) < (1-p) * identityChance G i {j})
    (b c : Bool) : replyProb (σ i) (onlyReport j c) b c = 1 := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have hbad := wrong_single_report G hp0 hp' σ (!c) i j
  rw [Bool.not_not] at hbad
  have hmiss := wrong_single_report G hp0 hp' σ c i j
  have htotal := single_report_total G p σ c i j c
  have hgap : p * reportWeight G p σ (!c) i (onlyReport j c) <
      (1-p) * reportWeight G p σ c i (onlyReport j c) := by
    have h1 := mul_le_mul_of_nonneg_left hbad hp0
    have h2 := mul_le_mul_of_nonneg_left hmiss hq0
    have h3 := congrArg (fun r : ℝ => (1-p)*r) htotal
    linarith only [h1, h2, h3, herr]
  have hmax : bitMass p (!c) b ≤ p := by
    unfold bitMass
    split <;> linarith
  have hmin : 1-p ≤ bitMass p c b := by
    unfold bitMass
    split <;> linarith
  apply strict_reply G p σ he i (onlyReport j c) b c
  unfold informationMass
  calc
    _ ≤ reportWeight G p σ (!c) i (onlyReport j c) * p :=
      mul_le_mul_of_nonneg_left hmax (reportWeight_nonneg G hp0 hp' σ (!c) i _)
    _ < reportWeight G p σ c i (onlyReport j c) * (1-p) := by
      rw [mul_comm _ p, mul_comm _ (1-p)]
      exact hgap
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (reportWeight_nonneg G hp0 hp' σ c i _)

/-- The candidate's degree-three reporter sees its specified parent
    alone with probability `1/12`. A finite leaf-size condition suffices
    to make copying strict. -/
theorem degree_three_copy (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i j : V) (hij : G.edge i j = true)
    (hdegree : (neighborSet G i).card = 3) (L : Finset V) (hl : PrivateLeaves G j L)
    (hsize : 24 < (1-p) * ((1-leafRate p) * ((L.card : ℝ) + 1))) (b c : Bool) :
    replyProb (σ i) (onlyReport j c) b c = 1 := by
  have hc := singleton_identity_count G i j hij
  rw [hdegree] at hc
  have hthree : ((3 : ℕ) : ℝ) = 3 := by simp
  rw [hthree] at hc
  have ht : identityChance G i {j} = 1 / 12 := by linarith only [hc]
  have hd : 0 < (1-leafRate p) * ((L.card : ℝ) + 1) :=
    mul_pos (sub_pos.mpr (leafRate_bounds p hp hp').2)
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  apply strict_single_copy G p hp hp' σ he i j _ b c
  rw [ht]
  calc
    _ ≤ 2 * (1 / ((1-leafRate p) * ((L.card : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (private_leaf_error G p hp hp' σ he j L hl) (by linarith)
    _ = 2 / ((1-leafRate p) * ((L.card : ℝ) + 1)) := by ring
    _ < _ := by
      apply (div_lt_iff₀ hd).mpr
      linarith only [hsize]

end SocialLearning



namespace SocialLearning

/-! Finite averages restricted to observable identity sets. The weight
    of an exceptional identity set is controlled before any colors or
    private signals have been conditioned on. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem rankMean_mono {u v : Rank V → ℝ}
    (h : ∀ t ∈ orders V, u t ≤ v t) : rankMean u ≤ rankMean v := by
  unfold rankMean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (order_scale_pos V).le

theorem rankMean_add (u v : Rank V → ℝ) :
    rankMean (fun t => u t + v t) = rankMean u + rankMean v := by
  simp only [rankMean, Finset.sum_add_distrib, mul_add]

theorem rankMean_scale (r : ℝ) (u : Rank V → ℝ) :
    rankMean (fun t => r * u t) = r * rankMean u := by
  change ((orders V).card : ℝ)⁻¹ * (∑ t ∈ orders V, r * u t) =
    r * (((orders V).card : ℝ)⁻¹ * ∑ t ∈ orders V, u t)
  rw [← Finset.mul_sum, mul_left_comm]

theorem rankMean_sum {ι : Type*} (S : Finset ι) (u : ι → Rank V → ℝ) :
    (∑ i ∈ S, rankMean (u i)) = rankMean (fun t => ∑ i ∈ S, u i t) := by
  simp only [rankMean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem playMean_add (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (u v : Rank V → (V → Bool) → ℝ) :
    playMean G p σ s (fun t a => u t a + v t a) =
      playMean G p σ s u + playMean G p σ s v := by
  unfold playMean
  rw [← rankMean_add]
  apply rankMean_congr
  intro t _
  simp only [mul_add, Finset.sum_add_distrib]

theorem playMean_ranks (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (w : Rank V → ℝ) :
    playMean G p σ s (fun t _ => w t) = rankMean w := by
  unfold playMean
  apply rankMean_congr
  intro t _
  simp only [← Finset.sum_mul, orderMass_sum, one_mul]

theorem agreement_playMean (G : Network V) (p : ℝ) (σ : Profile V)
    (s : Bool) (U : Finset V) (c : Bool) :
    agreementMass (inducedLaw G p σ) U s c =
      playMean G p σ s (fun _ a => unanimous U a c) := by
  unfold agreementMass playMean rankMean
  simp only [induced_by_order, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]

def rankSlice (G : Network V) (i : V) (S : Finset V) (u : Rank V → ℝ) : ℝ :=
  rankMean (fun t => if earlierSet G t i = S then u t else 0)

theorem rankSlice_nonneg (G : Network V) (i : V) (S : Finset V)
    (u : Rank V → ℝ) (hu : ∀ t ∈ orders V, 0 ≤ u t) :
    0 ≤ rankSlice G i S u := by
  unfold rankSlice rankMean
  apply mul_nonneg (order_scale_pos V).le
  apply Finset.sum_nonneg
  intro t ht
  change 0 ≤ if earlierSet G t i = S then u t else 0
  split
  · exact hu t ht
  · exact le_rfl

theorem rankSlice_mono (G : Network V) (i : V) (S : Finset V)
    {u v : Rank V → ℝ} (huv : ∀ t ∈ orders V, u t ≤ v t) :
    rankSlice G i S u ≤ rankSlice G i S v := by
  unfold rankSlice
  apply rankMean_mono
  intro t ht
  by_cases h : earlierSet G t i = S
  · simpa only [ite_eq_left h] using huv t ht
  · simp only [ite_eq_right h, le_refl]

theorem rankSlice_add (G : Network V) (i : V) (S : Finset V)
    (u v : Rank V → ℝ) :
    rankSlice G i S (fun t => u t + v t) = rankSlice G i S u + rankSlice G i S v := by
  unfold rankSlice
  rw [← rankMean_add]
  apply rankMean_congr
  intro t _
  by_cases h : earlierSet G t i = S <;> simp [h]

/-- Sum the restrictions over the identity sets that actually occur. -/
theorem rankSlice_sum (G : Network V) (i : V) (u : Rank V → ℝ) :
    (∑ S ∈ (orders V).image (fun t => earlierSet G t i), rankSlice G i S u) =
      rankMean u := by
  let A := (orders V).image (fun t => earlierSet G t i)
  let F : Finset V → Rank V → ℝ := fun S t =>
    if earlierSet G t i = S then u t else 0
  change (∑ S ∈ A, rankMean (F S)) = rankMean u
  rw [rankMean_sum A F]
  apply rankMean_congr
  intro t ht
  have hm : earlierSet G t i ∈ A := Finset.mem_image.mpr ⟨t, ht, rfl⟩
  change (∑ S ∈ A, F S t) = u t
  rw [Finset.sum_eq_single (earlierSet G t i)]
  · simp [F]
  · intro S _ h
    exact ite_eq_right (Ne.symm h)
  · intro h
    exact False.elim (h hm)

/-- An identity set is exceptional if its conditional expected cost
    exceeds `η`. The definition uses cross multiplication. -/
def badIdentity (G : Network V) (u : Rank V → ℝ) (η : ℝ) (i : V) (t : Rank V) : ℝ :=
  if rankSlice G i (earlierSet G t i) u ≤ η * identityChance G i (earlierSet G t i)
  then 0 else 1

theorem badIdentity_nonneg (G : Network V) (u : Rank V → ℝ) (η : ℝ)
    (i : V) (t : Rank V) : 0 ≤ badIdentity G u η i t := by
  unfold badIdentity
  split <;> simp

theorem badIdentity_bound (G : Network V) (u : Rank V → ℝ)
    (hu : ∀ t ∈ orders V, 0 ≤ u t) (η : ℝ) (i : V) :
    η * rankMean (badIdentity G u η i) ≤ rankMean u := by
  rw [← rankSlice_sum G i (badIdentity G u η i), ← rankSlice_sum G i u,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : rankSlice G i S u ≤ η * identityChance G i S
  · have hz : rankSlice G i S (badIdentity G u η i) = 0 := by
      calc
        _ = rankMean (V := V) (fun _ => 0) := by
          unfold rankSlice
          apply rankMean_congr
          intro t _
          by_cases ht : earlierSet G t i = S
          · simp [badIdentity, ht, h]
          · simp only [ite_eq_right ht]
        _ = _ := rankMean_const _
    rw [hz, mul_zero]
    exact rankSlice_nonneg G i S u hu
  · have he : rankSlice G i S (badIdentity G u η i) = identityChance G i S := by
      unfold rankSlice identityChance
      apply rankMean_congr
      intro t _
      by_cases ht : earlierSet G t i = S
      · simp [badIdentity, ht, h]
      · simp only [ite_eq_right ht]
    rw [he]
    exact le_of_lt (lt_of_not_ge h)

def anyBadIdentity (G : Network V) (u : Rank V → ℝ) (η : ℝ)
    (A : Finset V) (t : Rank V) : ℝ :=
  if ∀ i ∈ A, rankSlice G i (earlierSet G t i) u ≤
    η * identityChance G i (earlierSet G t i) then 0 else 1

theorem anyBadIdentity_nonneg (G : Network V) (u : Rank V → ℝ) (η : ℝ)
    (A : Finset V) (t : Rank V) : 0 ≤ anyBadIdentity G u η A t := by
  unfold anyBadIdentity
  split <;> simp

/-- Markov's inequality on each identity partition, followed by a union
    bound across agents. No independence of the partitions is needed. -/
theorem anyBadIdentity_bound (G : Network V) (u : Rank V → ℝ)
    (hu : ∀ t ∈ orders V, 0 ≤ u t) (η : ℝ) (hη : 0 ≤ η) (A : Finset V) :
    η * rankMean (anyBadIdentity G u η A) ≤ (A.card : ℝ) * rankMean u := by
  have hpoint (t : Rank V) :
      anyBadIdentity G u η A t ≤ ∑ i ∈ A, badIdentity G u η i t := by
    have hn (i : V) (_ : i ∈ A) := badIdentity_nonneg G u η i t
    by_cases hg : ∀ i ∈ A, rankSlice G i (earlierSet G t i) u ≤
        η * identityChance G i (earlierSet G t i)
    · rw [anyBadIdentity, ite_eq_left hg]
      exact Finset.sum_nonneg hn
    · rw [anyBadIdentity, ite_eq_right hg]
      by_contra h
      apply hg
      intro i hi
      by_contra hb
      apply h
      have he := Finset.single_le_sum (f := fun j => badIdentity G u η j t) hn hi
      have hone : badIdentity G u η i t = 1 := ite_eq_right hb
      rw [hone] at he
      exact he
  calc
    _ ≤ η * rankMean (fun t => ∑ i ∈ A, badIdentity G u η i t) :=
      mul_le_mul_of_nonneg_left (rankMean_mono (fun t _ => hpoint t)) hη
    _ ≤ ∑ _i ∈ A, rankMean u := by
      rw [← rankMean_sum A (badIdentity G u η), Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => badIdentity_bound G u hu η i)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! Interventions used only to evaluate probabilities. `pinProfile`
    forces the action at `h` and forces agents in `B` who observe `h`.
    All other responses are exactly the original ones. In particular
    `B = ∅` changes only the action at the hub. -/

def pinProfile (σ : Profile V) (h : V) (B : Finset V) (c : Bool) : Profile V :=
  fun i b o => if i = h ∨ (i ∈ B ∧ o h ≠ none) then signalPolicy V c o else σ i b o

theorem policyMass_pin (p : ℝ) (σ : Profile V) (h : V) (B : Finset V)
    (c s : Bool) (i : V) (o : V → Option Bool) (d : Bool) :
    policyMass p s (pinProfile σ h B c i) o d =
      if i = h ∨ (i ∈ B ∧ o h ≠ none) then score d c else policyMass p s (σ i) o d := by
  by_cases hm : i = h ∨ (i ∈ B ∧ o h ≠ none)
  · simp only [policyMass, pinProfile, ite_eq_left hm]
    cases s <;> cases c <;> cases d <;> simp [score, signalPolicy, bitMass]
  · simp only [policyMass, pinProfile, ite_eq_right hm]

theorem policyMass_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Bool) (π : Strategy V) (o : V → Option Bool) (c : Bool) :
    policyMass p s π o c ≤ 1 := by
  have he := binary_pair (policyMass_sum p s π o) c
  have hn := policyMass_nonneg hp hp' s π o (!c)
  linarith only [he, hn]

theorem score_bounds (b c : Bool) : 0 ≤ score b c ∧ score b c ≤ 1 := by
  unfold score
  split <;> simp

theorem seenWeight_nonneg (h : V) (o : V → Option Bool) : 0 ≤ seenWeight h o := by
  unfold seenWeight
  split <;> simp

/-- The number of discrepancies with the intervention that announces
    the true state and makes observed announcements decisive. -/
def pinCost (G : Network V) (h : V) (B : Finset V) (s : Bool)
    (t : Rank V) (a : V → Bool) : ℝ :=
  score (a h) (!s) + ∑ i ∈ B, seenWeight h (reports G t a i) * score (a i) (!s)

theorem pinCost_nonneg (G : Network V) (h : V) (B : Finset V) (s : Bool)
    (t : Rank V) (a : V → Bool) : 0 ≤ pinCost G h B s t a := by
  unfold pinCost
  exact add_nonneg (score_bounds _ _).1 (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (seenWeight_nonneg h (reports G t a i)) (score_bounds _ _).1))

theorem pinCost_large (G : Network V) (h : V) (B : Finset V) (s : Bool)
    (t : Rank V) (a : V → Bool) (i : V)
    (hi : i = h ∨ (i ∈ B ∧ reports G t a i h ≠ none)) (hne : a i ≠ s) :
    1 ≤ pinCost G h B s t a := by
  have he : score (a i) (!s) = 1 := by
    cases s <;> cases ha : a i <;> simp [ha, score] at hne ⊢
  have hn (j : V) (_ : j ∈ B) : 0 ≤ seenWeight h (reports G t a j) * score (a j) (!s) :=
    mul_nonneg (seenWeight_nonneg _ _) (score_bounds _ _).1
  unfold pinCost
  rcases hi with hi | ⟨hi, hsee⟩
  · subst i
    rw [he]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  · have hsw : seenWeight h (reports G t a i) = 1 := ite_eq_right hsee
    calc
      1 = seenWeight h (reports G t a i) * score (a i) (!s) := by rw [hsw, he, one_mul]
      _ ≤ ∑ j ∈ B, seenWeight h (reports G t a j) * score (a j) (!s) :=
        Finset.single_le_sum (f := fun j => seenWeight h (reports G t a j) *
          score (a j) (!s)) hn hi
      _ ≤ _ := le_add_of_nonneg_left (score_bounds _ _).1

def pinLoss (G : Network V) (p : ℝ) (σ : Profile V) (h : V) (B : Finset V)
    (s : Bool) (t : Rank V) : ℝ :=
  ∑ a, orderMass G p σ s t a * pinCost G h B s t a

def jointPinLoss (G : Network V) (p : ℝ) (σ : Profile V) (h : V) (B : Finset V) :
    Rank V → ℝ := fun t => pinLoss G p σ h B true t + pinLoss G p σ h B false t

theorem pinLoss_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (B : Finset V) (s : Bool) (t : Rank V) :
    0 ≤ pinLoss G p σ h B s t := by
  unfold pinLoss
  exact Finset.sum_nonneg (fun a _ => mul_nonneg
    (orderMass_nonneg G hp hp' σ s t a) (pinCost_nonneg G h B s t a))

theorem jointPinLoss_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (B : Finset V) (t : Rank V) :
    0 ≤ jointPinLoss G p σ h B t :=
  add_nonneg (pinLoss_nonneg G hp hp' σ h B true t)
    (pinLoss_nonneg G hp hp' σ h B false t)

theorem rankMean_pinLoss (G : Network V) (p : ℝ) (σ : Profile V)
    (h : V) (B : Finset V) (s : Bool) :
    rankMean (pinLoss G p σ h B s) =
      errorAt G p σ s h (fun _ => 1) + ∑ i ∈ B, errorAt G p σ s i (seenWeight h) := by
  let F (i : V) (w : (V → Option Bool) → ℝ) (t : Rank V) : ℝ :=
    ∑ a, orderMass G p σ s t a * (w (reports G t a i) * score (a i) (!s))
  change rankMean (pinLoss G p σ h B s) =
    rankMean (F h (fun _ => 1)) + ∑ i ∈ B, rankMean (F i (seenWeight h))
  rw [rankMean_sum B (fun i => F i (seenWeight h)), ← rankMean_add]
  apply rankMean_congr
  intro t _
  simp only [pinLoss, pinCost, F, mul_add, Finset.sum_add_distrib, Finset.mul_sum, one_mul]
  rw [Finset.sum_comm]

/-- The bound charges the hub once and each selected possible observer
    once. Only the observable deviation of copying a seen hub is used. -/
theorem jointPinLoss_bound (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (h : V) (B : Finset V) :
    rankMean (jointPinLoss G p σ h B) ≤
      ((B.card : ℝ) + 1) * (2 * (1 - accuracy (inducedLaw G p σ) h)) := by
  have hB : (∑ i ∈ B, errorAt G p σ true i (seenWeight h)) +
      (∑ i ∈ B, errorAt G p σ false i (seenWeight h)) ≤
        (B.card : ℝ) * (2 * (1 - accuracy (inducedLaw G p σ) h)) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ B, 2 * (1 - accuracy (inducedLaw G p σ) h) :=
        Finset.sum_le_sum (fun i _ => copy_when_seen G hp hp' σ he i h)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold jointPinLoss
  rw [rankMean_add, rankMean_pinLoss, rankMean_pinLoss]
  linarith only [hB, total_error G p σ h]

theorem pin_exception_bound (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (h : V) (B A L : Finset V)
    (hl : PrivateLeaves G h L) (η : ℝ) (hη : 0 ≤ η) :
    η * rankMean (anyBadIdentity G (jointPinLoss G p σ h B) η A) ≤
      (A.card : ℝ) * (((B.card : ℝ) + 1) *
        (2 * (1 / ((1 - leafRate p) * ((L.card : ℝ) + 1))))) := by
  have hp0 : 0 ≤ p := by linarith
  have h1 := anyBadIdentity_bound G (jointPinLoss G p σ h B)
    (fun t _ => jointPinLoss_nonneg G hp0 hp' σ h B t) η hη A
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (jointPinLoss_bound G hp0 hp' σ he h B).trans ?_
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  exact mul_le_mul_of_nonneg_left (private_leaf_error G p hp hp' σ he h L hl)
    (by linarith)

/-! Comparison of path probabilities. Whenever the cost is zero every
    changed factor on the path is replaced by one. This gives both
    directions of comparison by applying the same argument to complements. -/

theorem prod_le_by_factors (f g : V → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) (S : Finset V) :
    (∏ i ∈ S, f i) ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i) ih (Finset.prod_nonneg (fun j _ => hf j))
      ((hf i).trans (hfg i))

theorem pin_order_zero (G : Network V) (p : ℝ) (σ : Profile V)
    (h : V) (B : Finset V) (c s : Bool) (t : Rank V) (a : V → Bool) (i : V)
    (hi : i = h ∨ (i ∈ B ∧ reports G t a i h ≠ none)) (hne : a i ≠ c) :
    orderMass G p (pinProfile σ h B c) s t a = 0 := by
  unfold orderMass
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold orderKernel
  rw [policyMass_pin, ite_eq_left hi]
  exact ite_eq_right hne

theorem pin_order_dominates (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (B : Finset V) (s : Bool) (t : Rank V) (a : V → Bool)
    (hsmall : pinCost G h B s t a < 1) :
    orderMass G p σ s t a ≤ orderMass G p (pinProfile σ h B s) s t a := by
  unfold orderMass
  refine prod_le_by_factors _ _ ?_ ?_ Finset.univ
  · intro i
    exact policyMass_nonneg hp hp' s (σ i) (reports G t a i) (a i)
  · intro i
    change policyMass p s (σ i) (reports G t a i) (a i) ≤
      policyMass p s (pinProfile σ h B s i) (reports G t a i) (a i)
    rw [policyMass_pin]
    by_cases hi : i = h ∨ (i ∈ B ∧ reports G t a i h ≠ none)
    · have ha : a i = s := by
        by_contra hn
        exact (not_lt_of_ge (pinCost_large G h B s t a i hi hn)) hsmall
      have hsc : score (a i) s = 1 := ite_eq_left ha
      rw [ite_eq_left hi, hsc]
      exact policyMass_le_one hp hp' s (σ i) (reports G t a i) (a i)
    · rw [ite_eq_right hi]

theorem dominated_cost {α : Type*} [Fintype α] (P Q d f : α → ℝ)
    (hp : ∀ a, 0 ≤ P a) (hq : ∀ a, 0 ≤ Q a) (hd : ∀ a, 0 ≤ d a)
    (hdom : ∀ a, d a < 1 → P a ≤ Q a) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    (∑ a, P a * f a) ≤ (∑ a, Q a * f a) + ∑ a, P a * d a := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rcases lt_or_ge (d a) 1 with h | h
  · exact (mul_le_mul_of_nonneg_right (hdom a h) (hf a).1).trans
      (le_add_of_nonneg_right (mul_nonneg (hp a) (hd a)))
  · exact (mul_le_mul_of_nonneg_left ((hf a).2.trans h) (hp a)).trans
      (le_add_of_nonneg_left (mul_nonneg (hq a) (hf a).1))

/-- Total variation on an arbitrary event is bounded by the expected
    number of failures to follow the imposed actions in ordinary play. -/
theorem pin_order_compare (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (B : Finset V) (s : Bool) (t : Rank V)
    (u : (V → Bool) → ℝ) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ 1) :
    (∑ a, orderMass G p σ s t a * u a) ≤
      (∑ a, orderMass G p (pinProfile σ h B s) s t a * u a) + pinLoss G p σ h B s t ∧
    (∑ a, orderMass G p (pinProfile σ h B s) s t a * u a) ≤
      (∑ a, orderMass G p σ s t a * u a) + pinLoss G p σ h B s t := by
  have aux (v : (V → Bool) → ℝ) (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1) :
      (∑ a, orderMass G p σ s t a * v a) ≤
      (∑ a, orderMass G p (pinProfile σ h B s) s t a * v a) + pinLoss G p σ h B s t :=
    dominated_cost (orderMass G p σ s t) (orderMass G p (pinProfile σ h B s) s t)
      (pinCost G h B s t) v (orderMass_nonneg G hp hp' σ s t)
      (orderMass_nonneg G hp hp' (pinProfile σ h B s) s t)
      (pinCost_nonneg G h B s t) (pin_order_dominates G hp hp' σ h B s t) hv
  refine ⟨aux u hu, ?_⟩
  have hc := aux (fun a => 1 - u a)
    (fun a => ⟨sub_nonneg.mpr (hu a).2, sub_le_self _ (hu a).1⟩)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, orderMass_sum] at hc
  linarith only [hc]

def patternWeight (S : Finset V) (z a : V → Bool) : ℝ :=
  if ∀ j ∈ S, a j = z j then 1 else 0

def orderPattern (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (S : Finset V) (z : V → Bool) (t : Rank V) : ℝ :=
  ∑ a, orderMass G p σ s t a * patternWeight S z a

theorem patternWeight_bounds (S : Finset V) (z a : V → Bool) :
    0 ≤ patternWeight S z a ∧ patternWeight S z a ≤ 1 := by
  unfold patternWeight
  split <;> simp

/-- A report probability is the corresponding action pattern restricted
    to precisely the orders giving the indicated earlier identity set. -/
theorem reportWeight_slice (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (i : V) (S : Finset V) (z : V → Bool) :
    reportWeight G p σ s i (displayOn S z) = rankSlice G i S (orderPattern G p σ s S z) := by
  rw [reportWeight_order]
  unfold rankSlice rankMean
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  apply Finset.sum_congr rfl
  intro t _
  change _ = if earlierSet G t i = S then orderPattern G p σ s S z t else 0
  by_cases h : earlierSet G t i = S
  · rw [ite_eq_left h, orderPattern]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : ∀ j ∈ S, a j = z j
    · have hr : reports G t a i = displayOn S z := by
        rw [reports_display, displayOn_eq_iff]
        exact ⟨h, ha⟩
      rw [ite_eq_left hr, patternWeight, ite_eq_left ha, mul_one]
    · have hr : reports G t a i ≠ displayOn S z := by
        intro he
        rw [reports_display, displayOn_eq_iff] at he
        exact ha he.2
      rw [ite_eq_right hr, patternWeight, ite_eq_right ha, mul_zero]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    have hr : reports G t a i ≠ displayOn S z := by
      intro he
      rw [reports_display, displayOn_eq_iff] at he
      exact h he.1
    exact ite_eq_right hr

theorem pin_report_compare (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (B : Finset V) (s : Bool) (i : V)
    (S : Finset V) (z : V → Bool) :
    reportWeight G p σ s i (displayOn S z) ≤
      reportWeight G p (pinProfile σ h B s) s i (displayOn S z) +
        rankSlice G i S (pinLoss G p σ h B s) ∧
    reportWeight G p (pinProfile σ h B s) s i (displayOn S z) ≤
      reportWeight G p σ s i (displayOn S z) + rankSlice G i S (pinLoss G p σ h B s) := by
  have hcmp (t : Rank V) := pin_order_compare G hp hp' σ h B s t
    (patternWeight S z) (patternWeight_bounds S z)
  rw [reportWeight_slice G p σ s i S z,
    reportWeight_slice G p (pinProfile σ h B s) s i S z]
  constructor
  · rw [← rankSlice_add]
    apply rankSlice_mono
    intro t _
    exact (hcmp t).1
  · rw [← rankSlice_add]
    apply rankSlice_mono
    intro t _
    exact (hcmp t).2

theorem comparison_times_unit {x y d w : ℝ} (h : x ≤ y + d) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hw' : w ≤ 1) : x * w ≤ y * w + d := by
  have h1 := mul_le_mul_of_nonneg_right h hw
  have h2 := mul_le_mul_of_nonneg_left hw' hd
  linarith only [h1, h2]

theorem pin_information_compare (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (B : Finset V) (s : Bool) (i : V)
    (S : Finset V) (z : V → Bool) (b : Bool) :
    informationMass G p σ s i (displayOn S z) b ≤
      informationMass G p (pinProfile σ h B s) s i (displayOn S z) b +
        rankSlice G i S (pinLoss G p σ h B s) ∧
    informationMass G p (pinProfile σ h B s) s i (displayOn S z) b ≤
      informationMass G p σ s i (displayOn S z) b + rankSlice G i S (pinLoss G p σ h B s) := by
  obtain ⟨h1, h2⟩ := pin_report_compare G hp hp' σ h B s i S z
  have hd := rankSlice_nonneg G i S (pinLoss G p σ h B s)
    (fun t _ => pinLoss_nonneg G hp hp' σ h B s t)
  have hw := bitMass_nonneg hp hp' s b
  have hw' : bitMass p s b ≤ 1 := by
    unfold bitMass
    split <;> linarith
  exact ⟨comparison_times_unit h1 hd hw hw', comparison_times_unit h2 hd hw hw'⟩

/-- A strict likelihood gap in the two auxiliary state laws certifies
    a strict action in the ordinary equilibrium. The error allowance is
    measured relative to the probability of the exact identity set. -/
theorem strict_reply_from_pin (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (h : V) (B : Finset V) (i : V)
    (S : Finset V) (z : V → Bool) (b c : Bool) (η : ℝ)
    (hgood : rankSlice G i S (jointPinLoss G p σ h B) ≤ η * identityChance G i S)
    (hgap : informationMass G p (pinProfile σ h B (!c)) (!c) i (displayOn S z) b +
      η * identityChance G i S <
        informationMass G p (pinProfile σ h B c) c i (displayOn S z) b) :
    replyProb (σ i) (displayOn S z) b c = 1 := by
  have hu := (pin_information_compare G hp hp' σ h B (!c) i S z b).1
  have hl := (pin_information_compare G hp hp' σ h B c i S z b).2
  have hbudget : rankSlice G i S (pinLoss G p σ h B (!c)) +
      rankSlice G i S (pinLoss G p σ h B c) ≤ η * identityChance G i S := by
    unfold jointPinLoss at hgood
    rw [rankSlice_add] at hgood
    cases c
    · exact hgood
    · exact (le_of_eq (add_comm _ _)).trans hgood
  apply strict_reply G p σ he i (displayOn S z) b c
  linarith only [hu, hl, hbudget, hgap]

/-- A gap large enough to offset an adverse signal works for both
    private signals. -/
theorem strict_copy_from_pin (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (h : V) (B : Finset V) (i : V)
    (S : Finset V) (z : V → Bool) (c : Bool) (η : ℝ)
    (hgood : rankSlice G i S (jointPinLoss G p σ h B) ≤ η * identityChance G i S)
    (hgap : p * reportWeight G p (pinProfile σ h B (!c)) (!c) i (displayOn S z) +
      η * identityChance G i S <
        (1-p) * reportWeight G p (pinProfile σ h B c) c i (displayOn S z)) (b : Bool) :
    replyProb (σ i) (displayOn S z) b c = 1 := by
  have hp0 : 0 ≤ p := by linarith
  have hu : bitMass p (!c) b ≤ p := by unfold bitMass; split <;> linarith
  have hl : 1-p ≤ bitMass p c b := by unfold bitMass; split <;> linarith
  apply strict_reply_from_pin G hp0 hp' σ he h B i S z b c η hgood
  have h1 := mul_le_mul_of_nonneg_right hu
    (reportWeight_nonneg G hp0 hp' (pinProfile σ h B (!c)) (!c) i (displayOn S z))
  have h2 := mul_le_mul_of_nonneg_right hl
    (reportWeight_nonneg G hp0 hp' (pinProfile σ h B c) c i (displayOn S z))
  unfold informationMass
  linarith only [h1, h2, hgap]

end SocialLearning


namespace SocialLearning

/-! Conditioning on a fixed relative position. This permits entirely
    finite evaluations with the hub at a prescribed position within a
    block, as well as the evaluation with the hub first in the graph. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def positionWeight (T : Finset V) (h : V) (k : ℕ) (t : Rank V) : ℝ :=
  (T.card : ℝ) * if (rankBefore T t h).card = k then 1 else 0

theorem positionWeight_bounds (T : Finset V) (h : V) (k : ℕ) (t : Rank V) :
    0 ≤ positionWeight T h k t ∧ positionWeight T h k t ≤ (T.card : ℝ) := by
  unfold positionWeight
  split
  · rw [mul_one]
    exact ⟨Nat.cast_nonneg _, le_rfl⟩
  · rw [mul_zero]
    exact ⟨le_rfl, Nat.cast_nonneg _⟩

theorem positionWeight_mean (T : Finset V) (h : V) (hh : h ∈ T)
    (k : ℕ) (hk : k < T.card) : rankMean (positionWeight T h k) = 1 := by
  let f : ℕ → ℝ := fun j => if j = k then 1 else 0
  have hs : (∑ j ∈ Finset.range T.card, f j) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [f]
    · intro j _ hj
      exact ite_eq_right hj
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr hk))
  change rankMean (fun t => (T.card : ℝ) * f (rankBefore T t h).card) = 1
  rw [rankMean_scale]
  exact (rankMean_position T h hh f).trans hs

theorem positionWeight_swap (T : Finset V) (h : V) (k : ℕ)
    (i j : V) (hi : i ∈ T) (hj : j ∈ T) (hhi : h ≠ i) (hhj : h ≠ j) (t : Rank V) :
    positionWeight T h k (t ∘ Equiv.swap i j) = positionWeight T h k t := by
  unfold positionWeight
  rw [rankBefore_relabel_card T t h (Equiv.swap i j) (swap_member hi hj),
    Equiv.swap_apply_of_ne_of_ne hhi hhj]

/-- Conditioning on a relative position amplifies an arbitrary nonnegative
    order-dependent event by at most the size of the reference set. -/
theorem positionWeight_amplification (T : Finset V) (h : V) (k : ℕ)
    (u : Rank V → ℝ) (hu : ∀ t ∈ orders V, 0 ≤ u t) :
    rankMean (fun t => positionWeight T h k t * u t) ≤ (T.card : ℝ) * rankMean u := by
  rw [← rankMean_scale]
  apply rankMean_mono
  intro t ht
  exact mul_le_mul_of_nonneg_right (positionWeight_bounds T h k t).2 (hu t ht)

theorem pin_exception_at_position (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (B A L T : Finset V) (hl : PrivateLeaves G h L) (k : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    η * rankMean (fun t => positionWeight T h k t *
      anyBadIdentity G (jointPinLoss G p σ h B) η A t) ≤
      (T.card : ℝ) * ((A.card : ℝ) * (((B.card : ℝ) + 1) *
        (2 * (1 / ((1 - leafRate p) * ((L.card : ℝ) + 1)))))) := by
  have h1 := positionWeight_amplification T h k
    (anyBadIdentity G (jointPinLoss G p σ h B) η A)
    (fun t _ => anyBadIdentity_nonneg G _ η A t)
  refine (mul_le_mul_of_nonneg_left h1 hη).trans ?_
  rw [mul_left_comm η (T.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (pin_exception_bound G p hp hp' σ he h B A L hl η hη)
    (Nat.cast_nonneg _)

/-- Relative ranks are still uniform after reweighting orders by a
    function invariant under exchanges of members of the reference set. -/
theorem rankMean_weighted_position (T : Finset V) (i : V) (hi : i ∈ T)
    (w : Rank V → ℝ)
    (hw : ∀ j ∈ T, ∀ t ∈ orders V, w (t ∘ Equiv.swap i j) = w t) (f : ℕ → ℝ) :
    (T.card : ℝ) * rankMean (fun t => w t * f (rankBefore T t i).card) =
      (∑ k ∈ Finset.range T.card, f k) * rankMean w := by
  let F : V → Rank V → ℝ := fun j t => w t * f (rankBefore T t j).card
  have hs (j : V) (hj : j ∈ T) : rankMean (F j) = rankMean (F i) := by
    rw [← rankMean_relabel (Equiv.swap i j) (F i)]
    apply rankMean_congr
    intro t ht
    change w t * f (rankBefore T t j).card =
      w (t ∘ Equiv.swap i j) * f (rankBefore T (t ∘ Equiv.swap i j) i).card
    rw [hw j hj t ht, rankBefore_relabel_card T t i (Equiv.swap i j)
      (swap_member hi hj), Equiv.swap_apply_left]
  calc
    _ = rankMean (fun t => ∑ j ∈ T, F j t) := rankMean_orbit T i F hs
    _ = rankMean (fun t => (∑ k ∈ Finset.range T.card, f k) * w t) := by
      apply rankMean_congr
      intro t ht
      change (∑ j ∈ T, w t * f (rankBefore T t j).card) =
        (∑ k ∈ Finset.range T.card, f k) * w t
      rw [← Finset.mul_sum, ranks_on_set T t ht f, mul_comm]
    _ = _ := rankMean_scale _ _

theorem rankMean_few_before (L : Finset V) (i : V) (hi : i ∉ L) (J : ℕ)
    (w : Rank V → ℝ) (hn : rankMean w = 1)
    (hw : ∀ j ∈ insert i L, ∀ t ∈ orders V, w (t ∘ Equiv.swap i j) = w t) :
    rankMean (fun t => w t * (if (rankBefore L t i).card < J then 1 else 0)) ≤
      (J : ℝ) / ((L.card : ℝ) + 1) := by
  have hb (t : Rank V) : rankBefore (insert i L) t i = rankBefore L t i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [rankBefore]
    · simp [rankBefore, hj]
  have hc : (insert i L).card = L.card + 1 := by simp [hi]
  have h := rankMean_weighted_position (insert i L) i (Finset.mem_insert_self i L)
    w hw (fun k => if k < J then 1 else 0)
  simp only [hb, hc, Nat.cast_add, Nat.cast_one, hn, mul_one] at h
  have hs : (∑ k ∈ Finset.range (L.card + 1), if k < J then (1 : ℝ) else 0) ≤
      (J : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply Nat.cast_le.mpr
    calc
      _ ≤ (Finset.range J).card := by
        apply Finset.card_le_card
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      _ = J := Finset.card_range J
  have hd : 0 < (L.card : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm]
  exact (le_of_eq h).trans hs

/-- The cost of an error when at least `J` private leaves are visible. -/
def tailCost (G : Network V) (s : Bool) (i : V) (L : Finset V) (J : ℕ)
    (t : Rank V) (a : V → Bool) : ℝ :=
  leafGate L J (reports G t a i) * score (a i) (!s)

theorem tailCost_bounds (G : Network V) (s : Bool) (i : V) (L : Finset V) (J : ℕ)
    (t : Rank V) (a : V → Bool) :
    0 ≤ tailCost G s i L J t a ∧ tailCost G s i L J t a ≤ 1 := by
  unfold tailCost leafGate
  split
  · rw [one_mul]
    exact score_bounds _ _
  · simp

theorem ordinary_tail_state (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool) (i : V)
    (L : Finset V) (hl : PrivateLeaves G i L) (J : ℕ) :
    playMean G p σ s (tailCost G s i L J) ≤ 2 * leafRate p ^ J := by
  have hp0 : 0 ≤ p := by linarith
  have hn (c : Bool) : 0 ≤ errorAt G p σ c i (leafGate L J) := by
    apply errorAt_nonneg G hp0 hp' σ c i
    intro o
    unfold leafGate
    split <;> simp
  have ht := private_leaf_tail G p hp hp' σ he i L hl J
  change errorAt G p σ s i (leafGate L J) ≤ _
  cases s
  · exact (le_add_of_nonneg_left (hn true)).trans ht
  · exact (le_add_of_nonneg_right (hn false)).trans ht

/-- The parent may use any profile in this decomposition. The first
    term is a pure timing probability, independent of the actions. -/
theorem parent_position_split (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (i : V) (L : Finset V) (hl : PrivateLeaves G i L)
    (T : Finset V) (h : V) (hh : h ∈ T) (k : ℕ) (hk : k < T.card)
    (hsub : insert i L ⊆ T) (hout : h ∉ insert i L) (J : ℕ) :
    playMean G p σ s (fun t a => positionWeight T h k t * score (a i) (!s)) ≤
      (J : ℝ) / ((L.card : ℝ) + 1) +
        playMean G p σ s (fun t a => positionWeight T h k t * tailCost G s i L J t a) := by
  let w := positionWeight T h k
  let f : Rank V → ℝ := fun t => w t * (if (rankBefore L t i).card < J then 1 else 0)
  let v : Rank V → (V → Bool) → ℝ := fun t a => w t * tailCost G s i L J t a
  have hne (j : V) (hj : j ∈ insert i L) : h ≠ j := by
    intro he
    apply hout
    rw [he]
    exact hj
  have hswap (j : V) (hj : j ∈ insert i L) (t : Rank V) (_ : t ∈ orders V) :
      w (t ∘ Equiv.swap i j) = w t :=
    positionWeight_swap T h k i j (hsub (Finset.mem_insert_self i L)) (hsub hj)
      (hne i (Finset.mem_insert_self i L)) (hne j hj) t
  have hr : rankMean f ≤ (J : ℝ) / ((L.card : ℝ) + 1) :=
    rankMean_few_before L i (privateLeaves_exclude_parent G i L hl) J w
      (positionWeight_mean T h hh k hk) hswap
  calc
    _ ≤ playMean G p σ s (fun t a => f t + v t a) := by
      apply playMean_mono G hp hp' σ s
      intro t _ a
      change w t * score (a i) (!s) ≤
        w t * (if (rankBefore L t i).card < J then (1 : ℝ) else 0) +
          w t * (leafGate L J (reports G t a i) * score (a i) (!s))
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (positionWeight_bounds T h k t).1
      rw [leafGate, observedIn_private G i L hl t a]
      by_cases hj : J ≤ (rankBefore L t i).card
      · simp only [ite_eq_left hj, ite_eq_right (not_lt.mpr hj), one_mul, zero_add, le_refl]
      · simp only [ite_eq_right hj, ite_eq_left (lt_of_not_ge hj), zero_mul, add_zero]
        exact (score_bounds _ _).2
    _ = playMean G p σ s (fun t _ => f t) + playMean G p σ s v :=
      playMean_add G p σ s (fun t _ => f t) v
    _ = rankMean f + playMean G p σ s v := by rw [playMean_ranks]
    _ ≤ _ := add_le_add hr le_rfl

/-- A forced truthful hub at a fixed relative position. Only the ordinary
    hub error is charged when no neighbors are themselves forced. -/
theorem truthful_pin_position_bound (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (h : V) (T : Finset V) (k : ℕ)
    (u : Rank V → (V → Bool) → ℝ) (hu : ∀ t a, 0 ≤ u t a ∧ u t a ≤ 1) :
    playMean G p (pinProfile σ h ∅ s) s (fun t a => positionWeight T h k t * u t a) ≤
      (T.card : ℝ) * (playMean G p σ s u + 2 * (1 - accuracy (inducedLaw G p σ) h)) := by
  have hl : rankMean (pinLoss G p σ h ∅ s) ≤
      2 * (1 - accuracy (inducedLaw G p σ) h) := by
    rw [rankMean_pinLoss, Finset.sum_empty, add_zero]
    exact state_error_le_total G hp hp' σ s h
  calc
    _ ≤ (T.card : ℝ) * (playMean G p σ s u + rankMean (pinLoss G p σ h ∅ s)) := by
      unfold playMean
      rw [← rankMean_add, ← rankMean_scale]
      apply rankMean_mono
      intro t _
      change (∑ a, orderMass G p (pinProfile σ h ∅ s) s t a *
          (positionWeight T h k t * u t a)) ≤
        (T.card : ℝ) * ((∑ a, orderMass G p σ s t a * u t a) + pinLoss G p σ h ∅ s t)
      have hc := (pin_order_compare G hp hp' σ h ∅ s t (u t) (hu t)).2
      have hn : 0 ≤ ∑ a, orderMass G p (pinProfile σ h ∅ s) s t a * u t a :=
        Finset.sum_nonneg (fun a _ => mul_nonneg
          (orderMass_nonneg G hp hp' (pinProfile σ h ∅ s) s t a) (hu t a).1)
      calc
        _ = positionWeight T h k t *
            ∑ a, orderMass G p (pinProfile σ h ∅ s) s t a * u t a := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          exact mul_left_comm _ _ _
        _ ≤ (T.card : ℝ) * ∑ a, orderMass G p (pinProfile σ h ∅ s) s t a * u t a :=
          mul_le_mul_of_nonneg_right (positionWeight_bounds T h k t).2 hn
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (Nat.cast_nonneg _)

/-- A shared parent with many leaves remains accurate even after fixing
    the truthful hub's relative position. Other neighbors may depend on
    both the parent and the hub in the underlying graph. -/
theorem truthful_pin_parent_error (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool)
    (i : V) (L : Finset V) (hl : PrivateLeaves G i L)
    (T : Finset V) (h : V) (hh : h ∈ T) (k : ℕ) (hk : k < T.card)
    (hsub : insert i L ⊆ T) (hout : h ∉ insert i L) (J : ℕ) :
    playMean G p (pinProfile σ h ∅ s) s
      (fun t a => positionWeight T h k t * score (a i) (!s)) ≤
      (J : ℝ) / ((L.card : ℝ) + 1) +
        (T.card : ℝ) * (2 * leafRate p ^ J + 2 * (1 - accuracy (inducedLaw G p σ) h)) := by
  have hp0 : 0 ≤ p := by linarith
  have hsplit := parent_position_split G hp0 hp' (pinProfile σ h ∅ s) s i L hl
    T h hh k hk hsub hout J
  refine hsplit.trans (add_le_add le_rfl ?_)
  have htail := truthful_pin_position_bound G hp0 hp' σ s h T k
    (tailCost G s i L J) (tailCost_bounds G s i L J)
  exact htail.trans (mul_le_mul_of_nonneg_left
    (add_le_add (ordinary_tail_state G p hp hp' σ he s i L hl J) le_rfl)
    (Nat.cast_nonneg _))

/-! A possibly incorrect forced hub. Factor the ordinary action path
    through the hub's actual color, with no independence assumption about
    that color and the other vertices. -/

theorem pin_alone_factor (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (h : V) (c : Bool) (t : Rank V) (a : V → Bool) (hc : a h = c) :
    orderMass G p σ s t a = policyMass p s (σ h) (reports G t a h) c *
      orderMass G p (pinProfile σ h ∅ c) s t a := by
  let u : V → ℝ := fun j => orderKernel G p σ s t j a (a j)
  let v : V → ℝ := fun j => orderKernel G p (pinProfile σ h ∅ c) s t j a (a j)
  have hu : u h = policyMass p s (σ h) (reports G t a h) c := by
    unfold u orderKernel
    rw [hc]
  have hv : v h = 1 := by
    simp [v, orderKernel, policyMass_pin, score, hc]
  have hrest : (∏ j ∈ Finset.univ.erase h, v j) = ∏ j ∈ Finset.univ.erase h, u j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    simp [v, u, orderKernel, policyMass_pin, hne]
  change (∏ j, u j) = policyMass p s (σ h) (reports G t a h) c * ∏ j, v j
  rw [split_factor h u, split_factor h v, hu, hv, hrest, one_mul]

theorem ordinary_le_pins (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (h : V) (t : Rank V) (a : V → Bool) :
    orderMass G p σ s t a ≤ orderMass G p (pinProfile σ h ∅ true) s t a +
      orderMass G p (pinProfile σ h ∅ false) s t a := by
  have hone (c : Bool) (hc : a h = c) :
      orderMass G p σ s t a ≤ orderMass G p (pinProfile σ h ∅ c) s t a := by
    rw [pin_alone_factor G p σ s h c t a hc]
    have hle := mul_le_mul_of_nonneg_right
      (policyMass_le_one hp hp' s (σ h) (reports G t a h) c)
      (orderMass_nonneg G hp hp' (pinProfile σ h ∅ c) s t a)
    simpa only [one_mul] using hle
  cases ha : a h
  · exact (hone false ha).trans (le_add_of_nonneg_left
      (orderMass_nonneg G hp hp' (pinProfile σ h ∅ true) s t a))
  · exact (hone true ha).trans (le_add_of_nonneg_right
      (orderMass_nonneg G hp hp' (pinProfile σ h ∅ false) s t a))

theorem ordinary_mean_le_pins (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (h : V) (u : Rank V → (V → Bool) → ℝ)
    (hu : ∀ t ∈ orders V, ∀ a, 0 ≤ u t a) :
    playMean G p σ s u ≤ playMean G p (pinProfile σ h ∅ true) s u +
      playMean G p (pinProfile σ h ∅ false) s u := by
  unfold playMean
  rw [← rankMean_add]
  apply rankMean_mono
  intro t ht
  change (∑ a, orderMass G p σ s t a * u t a) ≤
    (∑ a, orderMass G p (pinProfile σ h ∅ true) s t a * u t a) +
      ∑ a, orderMass G p (pinProfile σ h ∅ false) s t a * u t a
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (ordinary_le_pins G hp hp' σ s h t a) (hu t ht a)

theorem first_no_reports (G : Network V) (h : V) (t : Rank V)
    (hfirst : (rankBefore Finset.univ t h).card = 0) (a : V → Bool) :
    reports G t a h = (fun _ => none) := by
  apply (reports_empty_iff G t a h).mpr
  intro j hj
  have hm : j ∈ rankBefore Finset.univ t h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
  have hn : 0 < (rankBefore Finset.univ t h).card := Finset.card_pos.mpr ⟨j, hm⟩
  exact (ne_of_gt hn) hfirst

theorem first_pin_path_lower (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (s : Bool) (h : V) (c : Bool) (t : Rank V)
    (hfirst : (rankBefore Finset.univ t h).card = 0) (a : V → Bool) :
    bitMass p s c * orderMass G p (pinProfile σ h ∅ c) s t a ≤ orderMass G p σ s t a := by
  by_cases hc : a h = c
  · rw [pin_alone_factor G p σ s h c t a hc, first_no_reports G h t hfirst a,
      empty_policy_mass G p hp σ he h s c]
  · rw [pin_order_zero G p σ h ∅ c s t a h (Or.inl rfl) hc, mul_zero]
    exact orderMass_nonneg G (by linarith) hp' σ s t a

/-- Evaluation at a hub that is first overall, with its action imposed.
    Its remaining order is the genuine uniform conditional order. -/
def firstPinnedMean (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (h : V) (c : Bool) (u : Rank V → (V → Bool) → ℝ) : ℝ :=
  playMean G p (pinProfile σ h ∅ c) s
    (fun t a => positionWeight Finset.univ h 0 t * u t a)

theorem firstPinnedMean_one (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (h : V) (c : Bool) : firstPinnedMean G p σ s h c (fun _ _ => 1) = 1 := by
  have hk : 0 < (Finset.univ : Finset V).card := Finset.card_pos.mpr ⟨h, Finset.mem_univ _⟩
  simp only [firstPinnedMean, mul_one]
  rw [playMean_ranks]
  exact positionWeight_mean Finset.univ h (Finset.mem_univ _) 0 hk

/-- An event under a forced first announcement gives a lower bound for
    the ordinary probability, with the exact first-position and signal
    factors. This works also for an incorrect announcement. -/
theorem firstPinnedMean_lower (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool) (h : V) (c : Bool)
    (u : Rank V → (V → Bool) → ℝ) (hu : ∀ t ∈ orders V, ∀ a, 0 ≤ u t a) :
    bitMass p s c * firstPinnedMean G p σ s h c u ≤
      (Fintype.card V : ℝ) * playMean G p σ s u := by
  have hp0 : 0 ≤ p := by linarith
  unfold firstPinnedMean playMean
  rw [← rankMean_scale, ← rankMean_scale]
  apply rankMean_mono
  intro t ht
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  change bitMass p s c * (orderMass G p (pinProfile σ h ∅ c) s t a *
    (positionWeight Finset.univ h 0 t * u t a)) ≤
      (Fintype.card V : ℝ) * (orderMass G p σ s t a * u t a)
  by_cases hf : (rankBefore Finset.univ t h).card = 0
  · have hw : positionWeight Finset.univ h 0 t = (Fintype.card V : ℝ) := by
      simp only [positionWeight, ite_eq_left hf, mul_one, Finset.card_univ]
    calc
      _ = (Fintype.card V : ℝ) *
          ((bitMass p s c * orderMass G p (pinProfile σ h ∅ c) s t a) * u t a) := by
        rw [hw]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (first_pin_path_lower G p hp hp' σ he s h c t hf a)
          (hu t ht a)) (Nat.cast_nonneg _)
  · have hw : positionWeight Finset.univ h 0 t = 0 := by
      simp only [positionWeight, ite_eq_right hf, mul_zero]
    rw [hw, zero_mul, mul_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (orderMass_nonneg G hp0 hp' σ s t a) (hu t ht a))

/-- Error of a shared parent under the rare forced-first evaluation.
    The factor involving the entire graph is paid only on the exponential
    tail. The few-leaves term uses the conditional uniform rank law. -/
theorem firstPinned_parent_error (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (s : Bool) (h : V) (c : Bool) (hbit : 0 < bitMass p s c)
    (i : V) (L : Finset V) (hl : PrivateLeaves G i L) (hout : h ∉ insert i L) (J : ℕ) :
    firstPinnedMean G p σ s h c (fun _ a => score (a i) (!s)) ≤
      (J : ℝ) / ((L.card : ℝ) + 1) +
        (Fintype.card V : ℝ) * (2 * leafRate p ^ J) / bitMass p s c := by
  have hp0 : 0 ≤ p := by linarith
  have hk : 0 < (Finset.univ : Finset V).card := Finset.card_pos.mpr ⟨h, Finset.mem_univ _⟩
  have hsub : insert i L ⊆ (Finset.univ : Finset V) := by
    intro j _
    exact Finset.mem_univ _
  have hsplit := parent_position_split G hp0 hp' (pinProfile σ h ∅ c) s i L hl
    Finset.univ h (Finset.mem_univ _) 0 hk hsub hout J
  refine hsplit.trans (add_le_add le_rfl ?_)
  change firstPinnedMean G p σ s h c (tailCost G s i L J) ≤ _
  apply (le_div_iff₀ hbit).mpr
  rw [mul_comm]
  have hlow := firstPinnedMean_lower G p hp hp' σ he s h c (tailCost G s i L J)
    (fun t _ a => (tailCost_bounds G s i L J t a).1)
  exact hlow.trans (mul_le_mul_of_nonneg_left
    (ordinary_tail_state G p hp hp' σ he s i L hl J) (Nat.cast_nonneg _))

end SocialLearning


namespace SocialLearning

/-! Positive probability for a predetermined independent group, and a
    sufficient comparison of the forced laws for a strict posterior bound. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def IndependentGroup (G : Network V) (U : Finset V) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, G.edge i j = false

/-- Minimize the sum of the members' ranks. Swapping a member with an
    earlier outsider would strictly reduce this sum. -/
theorem members_first_order (U : Finset V) :
    ∃ t ∈ orders V, ∀ i ∈ U, ∀ j, j ∉ U → (t i).val ≤ (t j).val := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (orders V)
    (fun t => ∑ i ∈ U, (t i).val) (orders_nonempty V)
  refine ⟨t, ht, ?_⟩
  intro i hi j hj
  by_contra hn
  have hlt : (t j).val < (t i).val := lt_of_not_ge hn
  let v : Rank V := t ∘ Equiv.swap i j
  have hv : v ∈ orders V := (mem_orders_iff v).mpr
    (((mem_orders_iff t).mp ht).comp (Equiv.swap i j).injective)
  have hvi : (v i).val < (t i).val := by
    simpa only [v, Function.comp_apply, Equiv.swap_apply_left] using hlt
  have hsum : (∑ l ∈ U, (v l).val) < ∑ l ∈ U, (t l).val := by
    apply Finset.sum_lt_sum
    · intro l hl
      by_cases hli : l = i
      · subst l
        exact hvi.le
      · have hlj : l ≠ j := by
          intro he
          subst l
          exact hj hl
        simp only [v, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hli hlj, le_refl]
    · exact ⟨i, hi, hvi⟩
  exact (not_lt_of_ge (hmin v hv)) hsum

theorem unanimous_nonneg (U : Finset V) (a : V → Bool) (c : Bool) :
    0 ≤ unanimous U a c := by
  unfold unanimous
  split <;> simp

theorem agreement_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (U : Finset V) (s c : Bool) :
    0 ≤ agreementMass (inducedLaw G p σ) U s c := by
  unfold agreementMass
  exact Finset.sum_nonneg (fun a _ =>
    mul_nonneg (induced_nonneg G hp hp' σ s a) (unanimous_nonneg U a c))

/-- One order suffices for a strictly positive lower bound. In that
    order every member of the independent group acts on its own signal. -/
theorem independent_agreement_lower (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (U : Finset V) (hU : IndependentGroup G U) (s c : Bool) :
    ((orders V).card : ℝ)⁻¹ * bitMass p s c ^ U.card ≤
      agreementMass (inducedLaw G p σ) U s c := by
  obtain ⟨t, ht, hfirst⟩ := members_first_order U
  have hn (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ earlierSet G t i) : False := by
    obtain ⟨hedge, hlt⟩ := earlier_mem.mp hj
    by_cases hjU : j ∈ U
    · rw [hU i hi j hjU] at hedge
      cases hedge
    · exact (not_lt_of_ge (hfirst i hi j hjU)) hlt
  have hcl : EarlierClosed G t U := by
    intro i hi j hj
    exact False.elim (hn i hi j hj)
  have htr : traceWeight G p σ s t U (fun _ => c) = bitMass p s c ^ U.card := by
    calc
      _ = ∏ _i ∈ U, bitMass p s c := by
        unfold traceWeight
        apply Finset.prod_congr rfl
        intro i hi
        have hempty : reports G t (fun _ => c) i = (fun _ => none) := by
          apply (reports_empty_iff G t (fun _ => c) i).mpr
          intro j hj
          exact hn i hi j (earlier_mem.mpr hj)
        change policyMass p s (σ i) (reports G t (fun _ => c) i) c = bitMass p s c
        rw [hempty, empty_policy_mass G p hp σ he i s c]
      _ = _ := Finset.prod_const _
  have hp0 : 0 ≤ p := by linarith
  rw [agreement_playMean]
  unfold playMean rankMean
  apply mul_le_mul_of_nonneg_left _ (order_scale_pos V).le
  calc
    _ = ∑ a, orderMass G p σ s t a * unanimous U a c := by
      rw [ordered_unanimity G p σ s t U c hcl, htr]
    _ ≤ ∑ u ∈ orders V, ∑ a, orderMass G p σ s u a * unanimous U a c := by
      exact Finset.single_le_sum
        (f := fun u => ∑ a, orderMass G p σ s u a * unanimous U a c)
        (fun u _ => Finset.sum_nonneg (fun a _ => mul_nonneg
          (orderMass_nonneg G hp0 hp' σ s u a) (unanimous_nonneg U a c))) ht

theorem independent_agreement_positive (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (U : Finset V) (hU : IndependentGroup G U) (s c : Bool) :
    0 < agreementMass (inducedLaw G p σ) U s c := by
  have hb : 0 < bitMass p s c := by
    unfold bitMass
    split <;> linarith
  exact lt_of_lt_of_le (mul_pos (order_scale_pos V) (pow_pos hb U.card))
    (independent_agreement_lower G p hp hp'.le σ he U hU s c)

/-- Reduce a strict posterior upper bound to a comparison of two
    red-state forced evaluations and one blue-state first-hub evaluation.
    The hypothesis is entirely in terms of the auxiliary play laws. -/
theorem posterior_of_pin_estimates (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V) (U : Finset V)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcontrast : (Fintype.card V : ℝ) * ((1-ε) *
      (agreementMass (inducedLaw G p (pinProfile σ h ∅ true)) U true true +
       agreementMass (inducedLaw G p (pinProfile σ h ∅ false)) U true true)) <
      ε * (bitMass p false true *
        firstPinnedMean G p σ false h true (fun _ a => unanimous U a true))) :
    0 < agreementMass (inducedLaw G p σ) U true true +
      agreementMass (inducedLaw G p σ) U false true ∧
    posteriorRed (inducedLaw G p σ) U < ε := by
  have hp0 : 0 ≤ p := by linarith
  let f : Rank V → (V → Bool) → ℝ := fun _ a => unanimous U a true
  have hf (t : Rank V) (_ : t ∈ orders V) (a : V → Bool) : 0 ≤ f t a :=
    unanimous_nonneg U a true
  have heq (π : Profile V) (s : Bool) :
      playMean G p π s f = agreementMass (inducedLaw G p π) U s true :=
    (agreement_playMean G p π s U true).symm
  have hr := ordinary_mean_le_pins G hp0 hp' σ true h f hf
  have hb := firstPinnedMean_lower G p hp hp' σ he false h true f hf
  simp only [heq] at hr hb
  have hN : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hgap : (1-ε) * agreementMass (inducedLaw G p σ) U true true <
      ε * agreementMass (inducedLaw G p σ) U false true := by
    by_contra hn
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hε')) hN
    have h2 := mul_le_mul_of_nonneg_left hb hε.le
    have h3 := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hN
    unfold f at h2
    linarith only [h1, h2, h3, hcontrast]
  have ha0 := agreement_nonneg G hp0 hp' σ U true true
  have hbpos : 0 < agreementMass (inducedLaw G p σ) U false true := by
    by_contra hn
    have h1 := mul_nonpos_of_nonneg_of_nonpos hε.le (le_of_not_gt hn)
    have h2 := mul_nonneg (sub_nonneg.mpr hε') ha0
    exact (not_lt_of_ge (h1.trans h2)) hgap
  have hpos := add_pos_of_nonneg_of_pos ha0 hbpos
  refine ⟨hpos, ?_⟩
  unfold posteriorRed
  apply (div_lt_iff₀ hpos).mpr
  linarith only [hgap]

end SocialLearning



namespace SocialLearning

/-! Relative orders and conditioning. An event that depends only on the
    relative order inside a set is independent of every weight invariant
    under arbitrary relabelings of that set. All averages below are over
    the original finite space of permutations. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def eventBit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem eventBit_yes {P : Prop} (h : P) : eventBit P = 1 := by
  unfold eventBit
  exact ite_eq_left h

theorem eventBit_no {P : Prop} (h : ¬P) : eventBit P = 0 := by
  unfold eventBit
  exact ite_eq_right h

theorem eventBit_nonneg (P : Prop) : 0 ≤ eventBit P := by
  by_cases h : P
  · rw [eventBit_yes h]
    exact zero_le_one
  · rw [eventBit_no h]

theorem eventBit_congr {P Q : Prop} (h : P ↔ Q) : eventBit P = eventBit Q :=
  congrArg eventBit (propext h)

theorem rankMean_positive (f : Rank V → ℝ) (hn : ∀ t ∈ orders V, 0 ≤ f t)
    (t : Rank V) (ht : t ∈ orders V) (hf : 0 < f t) : 0 < rankMean f := by
  unfold rankMean
  exact mul_pos (order_scale_pos V)
    (lt_of_lt_of_le hf (Finset.single_le_sum (f := f) hn ht))

theorem rankMean_exchange (F : Rank V → Rank V → ℝ) :
    rankMean (fun t => rankMean (F t)) =
      rankMean (fun u => rankMean (fun t => F t u)) := by
  simp only [rankMean, ← Finset.mul_sum]
  rw [Finset.sum_comm]

def FixOutside (T : Finset V) (e : V ≃ V) : Prop :=
  ∀ j, j ∉ T → e j = j

theorem FixOutside.mem_iff {T : Finset V} {e : V ≃ V}
    (he : FixOutside T e) (j : V) : e j ∈ T ↔ j ∈ T := by
  constructor
  · intro hj
    by_contra hn
    rw [he j hn] at hj
    exact hn hj
  · intro hj
    by_contra hn
    have heq : e j = j := e.injective (he (e j) hn)
    rw [heq] at hn
    exact hn hj

theorem swap_fixes_outside {T : Finset V} {i j : V} (hi : i ∈ T) (hj : j ∈ T) :
    FixOutside T (Equiv.swap i j) := by
  intro k hk
  have hki : k ≠ i := by
    intro h
    subst k
    exact hk hi
  have hkj : k ≠ j := by
    intro h
    subst k
    exact hk hj
  exact Equiv.swap_apply_of_ne_of_ne hki hkj

def SameRelative (T : Finset V) (t u : Rank V) : Prop :=
  ∀ j ∈ T, ∀ k ∈ T, (t j).val < (t k).val ↔ (u j).val < (u k).val

def UsesRelativeOrder (T : Finset V) (f : Rank V → ℝ) : Prop :=
  ∀ t ∈ orders V, ∀ u ∈ orders V, SameRelative T t u → f t = f u

def RankInvariant (T : Finset V) (w : Rank V → ℝ) : Prop :=
  ∀ e : V ≃ V, FixOutside T e → ∀ t ∈ orders V, w (t ∘ e) = w t

theorem sameRelative_symm {T : Finset V} {t u : Rank V}
    (h : SameRelative T t u) : SameRelative T u t :=
  fun j hj k hk => (h j hj k hk).symm

/-- Relabel only `T` to reproduce any prescribed internal ordering. -/
theorem realize_relative_order (T : Finset V) (u : Rank V) (hu : u ∈ orders V) :
    ∀ t ∈ orders V, ∃ e : V ≃ V, FixOutside T e ∧ SameRelative T (t ∘ e) u := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro t ht
    by_cases hne : T.Nonempty
    · obtain ⟨i, hi, hui⟩ := Finset.exists_max_image T (fun j => (u j).val) hne
      obtain ⟨j, hj, htj⟩ := Finset.exists_max_image T (fun k => (t k).val) hne
      let d : V ≃ V := Equiv.swap i j
      have hdi : d i = j := Equiv.swap_apply_left _ _
      have hd : FixOutside T d := swap_fixes_outside hi hj
      have htd : t ∘ d ∈ orders V := (mem_orders_iff _).mpr
        (((mem_orders_iff t).mp ht).comp d.injective)
      obtain ⟨e, he, hrec⟩ := ih (T.erase i) (Finset.erase_ssubset hi) (t ∘ d) htd
      let f : V ≃ V := e.trans d
      let v : Rank V := t ∘ f
      have hfix : e i = i := he i (by simp)
      have hef : FixOutside T e := by
        intro k hk
        exact he k (fun hm => hk (Finset.mem_erase.mp hm).2)
      have hf : FixOutside T f := by
        intro k hk
        change d (e k) = k
        rw [hef k hk, hd k hk]
      have hvi (k : V) (hk : k ∈ T) : (v k).val ≤ (v i).val := by
        have hmem : d (e k) ∈ T := (hd.mem_iff (e k)).mpr ((hef.mem_iff k).mpr hk)
        change (t (d (e k))).val ≤ (t (d (e i))).val
        rw [hfix, hdi]
        exact htj _ hmem
      have hv : Function.Injective v := ((mem_orders_iff t).mp ht).comp f.injective
      have hu' := (mem_orders_iff u).mp hu
      refine ⟨f, hf, ?_⟩
      change SameRelative T v u
      intro a ha b hb
      by_cases hai : a = i
      · subst a
        exact iff_of_false (not_lt.mpr (hvi b hb)) (not_lt.mpr (hui b hb))
      by_cases hbi : b = i
      · subst b
        exact iff_of_true
          (lt_of_le_of_ne (hvi a ha) (fun h => hai (hv (Fin.ext h))))
          (lt_of_le_of_ne (hui a ha) (fun h => hai (hu' (Fin.ext h))))
      exact hrec a (Finset.mem_erase.mpr ⟨hai, ha⟩) b (Finset.mem_erase.mpr ⟨hbi, hb⟩)
    · refine ⟨Equiv.refl V, fun _ _ => rfl, ?_⟩
      intro a ha
      exact False.elim (hne ⟨a, ha⟩)

theorem relative_transport (T : Finset V) (t u v : Rank V) (e : V ≃ V)
    (he : FixOutside T e) (ht : SameRelative T (t ∘ e) u) :
    SameRelative T (v ∘ e) u ↔ SameRelative T v t := by
  constructor
  · intro h a ha b hb
    obtain ⟨j, hj⟩ := e.surjective a
    obtain ⟨k, hk⟩ := e.surjective b
    subst a
    subst b
    have hjT := (he.mem_iff j).mp ha
    have hkT := (he.mem_iff k).mp hb
    exact (h j hjT k hkT).trans (ht j hjT k hkT).symm
  · intro h j hj k hk
    exact (h (e j) ((he.mem_iff j).mpr hj) (e k) ((he.mem_iff k).mpr hk)).trans
      (ht j hj k hk)

/-- Each relative order has the same weighted mass for an invariant weight. -/
theorem relative_section_const (T : Finset V) (w : Rank V → ℝ)
    (hw : RankInvariant T w) (t : Rank V) (ht : t ∈ orders V)
    (u : Rank V) (hu : u ∈ orders V) :
    rankMean (fun v => eventBit (SameRelative T v t) * w v) =
      rankMean (fun v => eventBit (SameRelative T v u) * w v) := by
  obtain ⟨e, he, htu⟩ := realize_relative_order T u hu t ht
  rw [← rankMean_relabel e (fun v => eventBit (SameRelative T v u) * w v)]
  apply rankMean_congr
  intro v hv
  rw [hw e he v hv, eventBit_congr (relative_transport T t u v e he htu)]

/-- Independence by averaging twice, with no factorial enumeration. -/
theorem rankMean_relative_independent (T : Finset V) (f w : Rank V → ℝ)
    (hf : UsesRelativeOrder T f) (hw : RankInvariant T w) :
    rankMean (fun t => f t * w t) = rankMean f * rankMean w := by
  obtain ⟨v, hv⟩ := orders_nonempty V
  let A := rankMean (fun t => eventBit (SameRelative T t v))
  let D := rankMean (fun t => eventBit (SameRelative T t v) * w t)
  have hA : 0 < A := by
    have hself : SameRelative T v v := fun _ _ _ _ => Iff.rfl
    exact rankMean_positive (fun t => eventBit (SameRelative T t v))
      (fun t _ => eventBit_nonneg _) v hv (by rw [eventBit_yes hself]; exact zero_lt_one)
  have ha (t : Rank V) (ht : t ∈ orders V) :
      rankMean (fun u => eventBit (SameRelative T u t)) = A := by
    have hconst : RankInvariant T (fun _ => 1) := fun _ _ _ _ => rfl
    simpa only [A, mul_one] using relative_section_const T (fun _ => 1) hconst t ht v hv
  have hd (t : Rank V) (ht : t ∈ orders V) :
      rankMean (fun u => eventBit (SameRelative T u t) * w u) = D :=
    relative_section_const T w hw t ht v hv
  have hid (g : Rank V → ℝ) (hg : UsesRelativeOrder T g) :
      D * rankMean g = A * rankMean (fun t => g t * w t) := by
    calc
      _ = rankMean (fun t => rankMean (fun u =>
          g t * (eventBit (SameRelative T u t) * w u))) := by
        rw [← rankMean_scale]
        apply rankMean_congr
        intro t ht
        rw [rankMean_scale, hd t ht, mul_comm]
      _ = rankMean (fun u => rankMean (fun t =>
          g t * (eventBit (SameRelative T u t) * w u))) :=
        rankMean_exchange (fun t u => g t * (eventBit (SameRelative T u t) * w u))
      _ = _ := by
        rw [← rankMean_scale]
        apply rankMean_congr
        intro u hu
        calc
          _ = rankMean (fun t => (g u * w u) * eventBit (SameRelative T t u)) := by
            apply rankMean_congr
            intro t ht
            have he : eventBit (SameRelative T u t) = eventBit (SameRelative T t u) :=
              eventBit_congr ⟨sameRelative_symm, sameRelative_symm⟩
            rw [he]
            by_cases h : SameRelative T t u
            · rw [hg t ht u hu h]
              ring
            · simp only [eventBit_no h, zero_mul, mul_zero]
          _ = _ := by rw [rankMean_scale, ha u hu, mul_comm]
  have h1 := hid (fun _ => 1) (fun _ _ _ _ _ => rfl)
  simp only [rankMean_const, one_mul, mul_one] at h1
  apply mul_left_cancel₀ (ne_of_gt hA)
  rw [← hid f hf, h1]
  ring

theorem rankBefore_zero_iff (T : Finset V) (t : Rank V) (h : V) :
    (rankBefore T t h).card = 0 ↔ ∀ j ∈ T, (t h).val ≤ (t j).val := by
  constructor
  · intro hz j hj
    by_contra hn
    have hm : j ∈ rankBefore T t h := Finset.mem_filter.mpr ⟨hj, lt_of_not_ge hn⟩
    have hpos : 0 < (rankBefore T t h).card := Finset.card_pos.mpr ⟨j, hm⟩
    exact (ne_of_gt hpos) hz
  · intro hmin
    have hem : rankBefore T t h = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hn
      obtain ⟨j, hj⟩ := hn
      obtain ⟨hjT, hlt⟩ := Finset.mem_filter.mp hj
      exact (not_lt.mpr (hmin j hjT)) hlt
    rw [hem, Finset.card_empty]

theorem position_zero_local (T : Finset V) (h : V) (hh : h ∈ T) :
    UsesRelativeOrder T (positionWeight T h 0) := by
  intro t _ u _ hrel
  have he : rankBefore T t h = rankBefore T u h := by
    ext j
    by_cases hj : j ∈ T
    · simp only [rankBefore, Finset.mem_filter, hrel j hj h hh]
    · simp [rankBefore, hj]
  unfold positionWeight
  rw [he]

def firstInside (T : Finset V) (t : Rank V) : Prop :=
  ∃ j ∈ T, (rankBefore Finset.univ t j).card = 0

theorem firstInside_relabel (T : Finset V) (e : V ≃ V) (he : FixOutside T e)
    (t : Rank V) : firstInside T (t ∘ e) ↔ firstInside T t := by
  have hf (j : V) : (rankBefore Finset.univ (t ∘ e) j).card =
      (rankBefore Finset.univ t (e j)).card :=
    rankBefore_relabel_card Finset.univ t j e (fun _ => by simp)
  constructor
  · intro h
    obtain ⟨j, hj, hz⟩ := h
    exact ⟨e j, (he.mem_iff j).mpr hj, (hf j).symm.trans hz⟩
  · intro h
    obtain ⟨j, hj, hz⟩ := h
    obtain ⟨k, hk⟩ := e.surjective j
    subst j
    exact ⟨k, (he.mem_iff k).mp hj, (hf k).trans hz⟩

/-- For observations supported on `T`, fixing the hub first in the
    entire graph has exactly the same effect as fixing it first in `T`.
    This removes the very large number of hub leaves from the bound. -/
theorem rankMean_first_restrict (T : Finset V) (h : V) (hh : h ∈ T)
    (f : Rank V → ℝ) (hf : UsesRelativeOrder T f) :
    rankMean (fun t => positionWeight Finset.univ h 0 t * f t) =
      rankMean (fun t => positionWeight T h 0 t * f t) := by
  let w : Rank V → ℝ := fun t =>
    ((Fintype.card V : ℝ) / (T.card : ℝ)) * eventBit (firstInside T t)
  have hw : RankInvariant T w := by
    intro e he t _
    unfold w
    rw [eventBit_congr (firstInside_relabel T e he t)]
  have hT : 0 < T.card := Finset.card_pos.mpr ⟨h, hh⟩
  have hn : (T.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hT)
  have hfac (t : Rank V) : positionWeight Finset.univ h 0 t =
      positionWeight T h 0 t * w t := by
    have hbridge : (rankBefore Finset.univ t h).card = 0 ↔
        (rankBefore T t h).card = 0 ∧ firstInside T t := by
      constructor
      · intro hz
        refine ⟨(rankBefore_zero_iff T t h).mpr ?_, ⟨h, hh, hz⟩⟩
        intro j _
        exact (rankBefore_zero_iff Finset.univ t h).mp hz j (Finset.mem_univ _)
      · intro hpair
        obtain ⟨hz, j, hj, hjz⟩ := hpair
        apply (rankBefore_zero_iff Finset.univ t h).mpr
        intro k hk
        exact le_trans ((rankBefore_zero_iff T t h).mp hz j hj)
          ((rankBefore_zero_iff Finset.univ t j).mp hjz k hk)
    by_cases ha : (rankBefore Finset.univ t h).card = 0
    · obtain ⟨hb, hc⟩ := hbridge.mp ha
      simp only [positionWeight, Finset.card_univ, ite_eq_left ha, ite_eq_left hb,
        w, eventBit_yes hc, mul_one]
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hn, mul_one]
    · by_cases hb : (rankBefore T t h).card = 0
      · have hc : ¬ firstInside T t := fun h' => ha (hbridge.mpr ⟨hb, h'⟩)
        simp only [positionWeight, w, ite_eq_right ha, eventBit_no hc, mul_zero]
      · simp only [positionWeight, ite_eq_right ha, ite_eq_right hb, mul_zero, zero_mul]
  have hu : rankMean (positionWeight Finset.univ h 0) = 1 :=
    positionWeight_mean Finset.univ h (Finset.mem_univ _) 0
      (Finset.card_pos.mpr ⟨h, Finset.mem_univ _⟩)
  have ht : rankMean (positionWeight T h 0) = 1 := positionWeight_mean T h hh 0 hT
  have hlocal := position_zero_local T h hh
  have hwone : rankMean w = 1 := by
    have heq : rankMean (positionWeight Finset.univ h 0) =
        rankMean (fun t => positionWeight T h 0 t * w t) :=
      rankMean_congr (fun t _ => hfac t)
    rw [rankMean_relative_independent T _ w hlocal hw, hu, ht, one_mul] at heq
    exact heq.symm
  have hprod : UsesRelativeOrder T (fun t => positionWeight T h 0 t * f t) := by
    intro t hto u huo heq
    change positionWeight T h 0 t * f t = positionWeight T h 0 u * f u
    rw [hlocal t hto u huo heq, hf t hto u huo heq]
  calc
    _ = rankMean (fun t => (positionWeight T h 0 t * f t) * w t) := by
      apply rankMean_congr
      intro t _
      rw [hfac t]
      ring
    _ = _ := by rw [rankMean_relative_independent T _ w hprod hw, hwone, mul_one]

theorem neighbor_mem {G : Network V} {i j : V} :
    j ∈ neighborSet G i ↔ G.edge i j = true := by
  simp [neighborSet]

theorem earlierSet_relative (G : Network V) (i : V) (T : Finset V)
    (hi : i ∈ T) (hN : neighborSet G i ⊆ T) {t u : Rank V}
    (h : SameRelative T t u) : earlierSet G t i = earlierSet G u i := by
  ext j
  rw [earlier_mem, earlier_mem]
  by_cases hj : G.edge i j = true
  · rw [h j (hN (neighbor_mem.mpr hj)) i hi]
  · simp [hj]

theorem identity_relative (G : Network V) (i : V) (S T : Finset V)
    (hi : i ∈ T) (hN : neighborSet G i ⊆ T) :
    UsesRelativeOrder T (fun t => if earlierSet G t i = S then 1 else 0) := by
  intro t _ u _ h
  change (if earlierSet G t i = S then (1 : ℝ) else 0) =
    (if earlierSet G u i = S then (1 : ℝ) else 0)
  rw [earlierSet_relative G i T hi hN h]

theorem anyBadIdentity_relative (G : Network V) (u : Rank V → ℝ)
    (η : ℝ) (A T : Finset V) (hcover : ∀ i ∈ A, i ∈ T ∧ neighborSet G i ⊆ T) :
    UsesRelativeOrder T (anyBadIdentity G u η A) := by
  intro t _ v _ hrel
  have he (i : V) (hi : i ∈ A) : earlierSet G t i = earlierSet G v i :=
    earlierSet_relative G i T (hcover i hi).1 (hcover i hi).2 hrel
  have hiff : (∀ i ∈ A, rankSlice G i (earlierSet G t i) u ≤
      η * identityChance G i (earlierSet G t i)) ↔
      (∀ i ∈ A, rankSlice G i (earlierSet G v i) u ≤
      η * identityChance G i (earlierSet G v i)) := by
    constructor
    · intro h i hi
      rw [← he i hi]
      exact h i hi
    · intro h i hi
      rw [he i hi]
      exact h i hi
  simp only [anyBadIdentity, hiff]

/-- The exceptional identity estimate in the forced-first experiment.
    The factor in front is the size of the relevant subgraph. -/
theorem first_pin_exception_bound (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (B A L T : Finset V) (hl : PrivateLeaves G h L) (hh : h ∈ T)
    (hcover : ∀ i ∈ A, i ∈ T ∧ neighborSet G i ⊆ T) (η : ℝ) (hη : 0 ≤ η) :
    η * rankMean (fun t => positionWeight Finset.univ h 0 t *
      anyBadIdentity G (jointPinLoss G p σ h B) η A t) ≤
      (T.card : ℝ) * ((A.card : ℝ) * (((B.card : ℝ) + 1) *
        (2 * (1 / ((1 - leafRate p) * ((L.card : ℝ) + 1)))))) := by
  rw [rankMean_first_restrict T h hh _
    (anyBadIdentity_relative G (jointPinLoss G p σ h B) η A T hcover)]
  exact pin_exception_at_position G p hp hp' σ he h B A L T hl 0 η hη

end SocialLearning


namespace SocialLearning

/-! Lower bounds for prescribed initial sets conditional on the exact
    earlier neighbors. The vertices outside the reference set can be
    interspersed anywhere. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem rankSlice_le_on (G : Network V) (i : V) (S : Finset V)
    {u v : Rank V → ℝ}
    (h : ∀ t ∈ orders V, earlierSet G t i = S → u t ≤ v t) :
    rankSlice G i S u ≤ rankSlice G i S v := by
  unfold rankSlice
  apply rankMean_mono
  intro t ht
  by_cases hm : earlierSet G t i = S
  · simpa only [ite_eq_left hm] using h t ht hm
  · simp only [ite_eq_right hm, le_refl]

theorem rankSlice_scale (G : Network V) (i : V) (S : Finset V)
    (r : ℝ) (u : Rank V → ℝ) :
    rankSlice G i S (fun t => r * u t) = r * rankSlice G i S u := by
  unfold rankSlice
  rw [← rankMean_scale]
  apply rankMean_congr
  intro t _
  by_cases h : earlierSet G t i = S <;> simp [h]

theorem rankSlice_const (G : Network V) (i : V) (S : Finset V) (r : ℝ) :
    rankSlice G i S (fun _ => r) = r * identityChance G i S := by
  unfold rankSlice identityChance
  rw [← rankMean_scale]
  apply rankMean_congr
  intro t _
  by_cases h : earlierSet G t i = S <;> simp [h]

theorem identityChance_nonneg (G : Network V) (i : V) (S : Finset V) :
    0 ≤ identityChance G i S :=
  rankSlice_nonneg G i S (fun _ => 1) (fun _ _ => zero_le_one)

theorem identityChance_positive (G : Network V) (i : V) (S : Finset V)
    (h : (matchingOrders G i S).Nonempty) : 0 < identityChance G i S := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨hto, hm⟩ := matching_mem.mp ht
  unfold identityChance
  apply rankMean_positive _ _ t hto
  · rw [ite_eq_left hm]
    exact zero_lt_one
  · intro u _
    split <;> simp

def Leads (T A : Finset V) (t : Rank V) : Prop :=
  ∀ j ∈ A, ∀ k ∈ T, k ∉ A → (t j).val < (t k).val

def leadChance (G : Network V) (i : V) (S T A : Finset V) : ℝ :=
  rankSlice G i S (fun t => eventBit (Leads T A t))

theorem leads_singleton_iff (T : Finset V) (h : V) (t : Rank V) (ht : t ∈ orders V) :
    Leads T {h} t ↔ (rankBefore T t h).card = 0 := by
  rw [rankBefore_zero_iff]
  constructor
  · intro hlead j hj
    by_cases hje : j = h
    · subst j
      exact le_rfl
    · exact (hlead h (Finset.mem_singleton_self h) j hj (by simp [hje])).le
  · intro hmin j hj k hk hkn
    have he : j = h := Finset.mem_singleton.mp hj
    subst j
    apply lt_of_le_of_ne (hmin k hk)
    intro heq
    have hhk : h = k := (mem_orders_iff t).mp ht (Fin.ext heq)
    exact hkn (Finset.mem_singleton.mpr hhk.symm)

theorem position_weight_leads (T : Finset V) (h : V) (t : Rank V) (ht : t ∈ orders V) :
    positionWeight T h 0 t = (T.card : ℝ) * eventBit (Leads T {h} t) := by
  rw [eventBit_congr (leads_singleton_iff T h t ht)]
  by_cases hz : (rankBefore T t h).card = 0
  · simp only [positionWeight, ite_eq_left hz, eventBit_yes hz]
  · simp only [positionWeight, ite_eq_right hz, eventBit_no hz]

/-- Swapping two vertices that are both earlier than the observer
    preserves every identity in the observation. -/
theorem earlier_swap_early (G : Network V) (t : Rank V) (i x j : V)
    (hx : (t x).val < (t i).val) (hj : (t j).val < (t i).val) :
    earlierSet G (t ∘ Equiv.swap x j) i = earlierSet G t i := by
  have hix : i ≠ x := by
    intro h
    subst x
    exact lt_irrefl _ hx
  have hij : i ≠ j := by
    intro h
    subst j
    exact lt_irrefl _ hj
  ext k
  rw [earlier_mem, earlier_mem]
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hix hij]
  by_cases hkx : k = x
  · subst k
    simp only [Equiv.swap_apply_left, hx, hj]
  by_cases hkj : k = j
  · subst k
    simp only [Equiv.swap_apply_right, hx, hj]
  rw [Equiv.swap_apply_of_ne_of_ne hkx hkj]

/-- Insert one more earlier neighbor in a prescribed initial set by
    exchanging it with the earliest available member of the reference set. -/
theorem swap_leading_member (G : Network V) (i x : V) (S T A : Finset V)
    (hxS : x ∈ S) (hxT : x ∈ T) (hxA : x ∉ A)
    (t : Rank V) (ht : t ∈ orders V) (hm : earlierSet G t i = S) (ha : Leads T A t) :
    ∃ j ∈ T, earlierSet G (t ∘ Equiv.swap x j) i = S ∧
      Leads T (insert x A) (t ∘ Equiv.swap x j) := by
  let R := T.filter (fun k => k ∉ A)
  have hxm : x ∈ R := Finset.mem_filter.mpr ⟨hxT, hxA⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image R (fun k => (t k).val) ⟨x, hxm⟩
  obtain ⟨hjT, hjA⟩ := Finset.mem_filter.mp hj
  have hxe : x ∈ earlierSet G t i := by rw [hm]; exact hxS
  have hxi := (earlier_mem.mp hxe).2
  have hji := lt_of_le_of_lt (hmin x hxm) hxi
  let e : V ≃ V := Equiv.swap x j
  have hex : e x = j := Equiv.swap_apply_left _ _
  have hej : e j = x := Equiv.swap_apply_right _ _
  refine ⟨j, hjT, (earlier_swap_early G t i x j hxi hji).trans hm, ?_⟩
  change Leads T (insert x A) (t ∘ e)
  intro a ha' b hb hbn
  have hbx : b ≠ x := fun h => hbn (Finset.mem_insert.mpr (Or.inl h))
  have hbA : b ∉ A := fun h => hbn (Finset.mem_insert.mpr (Or.inr h))
  have hebT : e b ∈ T := (swap_member hxT hjT b).mpr hb
  have hebA : e b ∉ A := by
    by_cases hbj : b = j
    · rw [hbj, hej]
      exact hxA
    · have hfix : e b = b := Equiv.swap_apply_of_ne_of_ne hbx hbj
      rw [hfix]
      exact hbA
  change (t (e a)).val < (t (e b)).val
  rcases Finset.mem_insert.mp ha' with hax | haA
  · rw [hax, hex]
    apply lt_of_le_of_ne (hmin (e b) (Finset.mem_filter.mpr ⟨hebT, hebA⟩))
    intro heq
    have hh : j = e b := (mem_orders_iff t).mp ht (Fin.ext heq)
    exact hbx (e.injective (hh.symm.trans hex.symm))
  · have hax : a ≠ x := by
      intro h
      subst a
      exact hxA haA
    have haj : a ≠ j := by
      intro h
      subst a
      exact hjA haA
    have he : e a = a := Equiv.swap_apply_of_ne_of_ne hax haj
    rw [he]
    exact ha a haA (e b) hebT hebA

/-- Each possible exchange is a measure-preserving relabeling. Summing
    over its possible partners costs a factor of at most `T.card`. -/
theorem leadChance_insert (G : Network V) (i x : V) (S T A : Finset V)
    (hxS : x ∈ S) (hxT : x ∈ T) (hxA : x ∉ A) :
    leadChance G i S T A ≤ (T.card : ℝ) * leadChance G i S T (insert x A) := by
  let F : Finset V → Rank V → ℝ := fun D t =>
    if earlierSet G t i = S then eventBit (Leads T D t) else 0
  have hn (D : Finset V) (t : Rank V) : 0 ≤ F D t := by
    unfold F
    split
    · exact eventBit_nonneg _
    · exact le_rfl
  have hsum : rankMean (fun t => ∑ j ∈ T, F (insert x A) (t ∘ Equiv.swap x j)) =
      (T.card : ℝ) * rankMean (F (insert x A)) := by
    rw [← rankMean_sum T (fun j t => F (insert x A) (t ∘ Equiv.swap x j))]
    calc
      _ = ∑ _j ∈ T, rankMean (F (insert x A)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact rankMean_relabel (Equiv.swap x j) (F (insert x A))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  change rankMean (F A) ≤ (T.card : ℝ) * rankMean (F (insert x A))
  rw [← hsum]
  apply rankMean_mono
  intro t ht
  have hs (j : V) (_ : j ∈ T) : 0 ≤ F (insert x A) (t ∘ Equiv.swap x j) := hn _ _
  by_cases h : earlierSet G t i = S ∧ Leads T A t
  · obtain ⟨j, hj, hm, ha⟩ := swap_leading_member G i x S T A hxS hxT hxA t ht h.1 h.2
    have hleft : F A t = 1 := by simp only [F, ite_eq_left h.1, eventBit_yes h.2]
    have hright : F (insert x A) (t ∘ Equiv.swap x j) = 1 := by
      simp only [F, ite_eq_left hm, eventBit_yes ha]
    rw [hleft, ← hright]
    exact Finset.single_le_sum (f := fun k => F (insert x A) (t ∘ Equiv.swap x k)) hs hj
  · have hz : F A t = 0 := by
      by_cases hm : earlierSet G t i = S
      · have hna : ¬ Leads T A t := fun ha => h ⟨hm, ha⟩
        simp only [F, ite_eq_left hm, eventBit_no hna]
      · exact ite_eq_right hm
    rw [hz]
    exact Finset.sum_nonneg hs

/-- The observer and every possible neighbor are in the reference set.
    The hub is either a non-neighbor or one of the observed identities. -/
structure HubView (G : Network V) (i h : V) (S T : Finset V) : Prop where
  observer : i ∈ T
  hub : h ∈ T
  distinct : h ≠ i
  neighbors : neighborSet G i ⊆ T
  feasible : (matchingOrders G i S).Nonempty
  allowed : G.edge i h = true → h ∈ S

theorem HubView.subset {G : Network V} {i h : V} {S T : Finset V}
    (v : HubView G i h S T) : S ⊆ T := by
  obtain ⟨t, ht⟩ := v.feasible
  intro j hj
  rw [← (matching_mem.mp ht).2] at hj
  exact v.neighbors (neighbor_mem.mpr (earlier_mem.mp hj).1)

theorem HubView.positive {G : Network V} {i h : V} {S T : Finset V}
    (v : HubView G i h S T) : 0 < identityChance G i S :=
  identityChance_positive G i S v.feasible

/-- If the hub is outside the neighborhood, its first position is
    independent of the reported identities. Otherwise use the exchange
    argument for an earlier neighbor. -/
theorem HubView.hub_first {G : Network V} {i h : V} {S T : Finset V}
    (v : HubView G i h S T) :
    identityChance G i S ≤ (T.card : ℝ) * leadChance G i S T {h} := by
  by_cases hedge : G.edge i h = true
  · have hs := leadChance_insert G i h S T ∅ (v.allowed hedge) v.hub (by simp)
    have hbase : leadChance G i S T ∅ = identityChance G i S := by
      have he (t : Rank V) : eventBit (Leads T ∅ t) = 1 := by
        apply eventBit_yes
        intro j hj
        simp at hj
      simp only [leadChance, rankSlice, identityChance, he]
    rw [hbase] at hs
    simpa using hs
  · let F : Rank V → ℝ := fun t => if earlierSet G t i = S then 1 else 0
    have hi : i ∈ T.erase h := Finset.mem_erase.mpr ⟨Ne.symm v.distinct, v.observer⟩
    have hN : neighborSet G i ⊆ T.erase h := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, v.neighbors hj⟩
      intro he
      subst j
      exact hedge (neighbor_mem.mp hj)
    have hlocal : UsesRelativeOrder (T.erase h) F := identity_relative G i S _ hi hN
    have hinv : RankInvariant (T.erase h) (positionWeight T h 0) := by
      intro e he t _
      have hfix : e h = h := he h (by simp)
      have hmem (j : V) : e j ∈ T ↔ j ∈ T := by
        by_cases hj : j = h
        · subst j
          rw [hfix]
        · have hej : e j ≠ h := fun heq => hj (e.injective (heq.trans hfix.symm))
          simpa [Finset.mem_erase, hj, hej] using he.mem_iff j
      unfold positionWeight
      rw [rankBefore_relabel_card T t h e hmem, hfix]
    have hone := positionWeight_mean T h v.hub 0 (Finset.card_pos.mpr ⟨h, v.hub⟩)
    change rankMean F ≤ _
    apply le_of_eq
    calc
      _ = rankMean F * rankMean (positionWeight T h 0) := by rw [hone, mul_one]
      _ = rankMean (fun t => F t * positionWeight T h 0 t) :=
        (rankMean_relative_independent (T.erase h) F _ hlocal hinv).symm
      _ = _ := by
        unfold leadChance rankSlice
        rw [← rankMean_scale]
        apply rankMean_congr
        intro t ht
        rw [position_weight_leads T h t ht]
        by_cases hm : earlierSet G t i = S <;> simp [F, hm]

/-- The conditional probability that the hub and the specified set of
    earlier neighbors occupy the initial positions is at least the inverse
    of `T.card ^ (X.card + 1)`. Their internal order is immaterial. -/
theorem HubView.front_bound {G : Network V} {i h : V} {S T : Finset V}
    (v : HubView G i h S T) :
    ∀ X : Finset V, X ⊆ S → h ∉ X →
      identityChance G i S ≤ (T.card : ℝ) ^ (X.card + 1) *
        leadChance G i S T (insert h X) := by
  intro X
  induction X using Finset.induction_on with
  | empty =>
    intro _ _
    simpa using v.hub_first
  | @insert x X hx ih =>
    intro hsub hh
    have hxS := hsub (Finset.mem_insert_self x X)
    have hXS : X ⊆ S := fun j hj => hsub (Finset.mem_insert.mpr (Or.inr hj))
    have hnot : h ∉ X := fun h' => hh (Finset.mem_insert.mpr (Or.inr h'))
    have hxh : x ≠ h := by
      intro he
      subst x
      exact hh (Finset.mem_insert_self h X)
    have hstep := leadChance_insert G i x S T (insert h X) hxS (v.subset hxS)
      (by simp [hxh, hx])
    have hcard : (insert x X).card = X.card + 1 := by simp [hx]
    have heq : insert h (insert x X) = insert x (insert h X) := by
      ext j
      simp only [Finset.mem_insert]
      exact or_left_comm
    rw [hcard, heq, pow_succ, mul_assoc]
    exact (ih hXS hnot).trans (mul_le_mul_of_nonneg_left hstep
      (pow_nonneg (Nat.cast_nonneg _) _))

end SocialLearning


namespace SocialLearning

/-! Support of the intervened laws and likelihoods on the prescribed
    initial sets. These results apply to either state and either color. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem orderPattern_nonneg (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (S : Finset V) (z : V → Bool) (t : Rank V) :
    0 ≤ orderPattern G p σ s S z t := by
  unfold orderPattern
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (orderMass_nonneg G hp hp' σ s t a)
    (patternWeight_bounds S z a).1)

theorem orderPattern_closed (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (S : Finset V) (z : V → Bool) (t : Rank V) (hcl : EarlierClosed G t S) :
    orderPattern G p σ s S z t = traceWeight G p σ s t S z := by
  rw [← order_trace G p σ s t S z hcl]
  unfold orderPattern
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : ∀ j ∈ S, a j = z j <;> simp [patternWeight, ha]

theorem orderPattern_zero (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (S : Finset V) (z : V → Bool) (t : Rank V)
    (hno : ∀ a, orderMass G p σ s t a ≠ 0 → (∀ j ∈ S, a j = z j) → False) :
    orderPattern G p σ s S z t = 0 := by
  unfold orderPattern
  apply Finset.sum_eq_zero
  intro a _
  by_cases hz : orderMass G p σ s t a = 0
  · rw [hz, zero_mul]
  · have hneg : ¬ (∀ j ∈ S, a j = z j) := hno a hz
    rw [patternWeight, ite_eq_right hneg, mul_zero]

theorem orderPattern_mono_support (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (X S : Finset V) (z : V → Bool) (t : Rank V)
    (himp : ∀ a, orderMass G p σ s t a ≠ 0 →
      (∀ j ∈ X, a j = z j) → ∀ j ∈ S, a j = z j) :
    orderPattern G p σ s X z t ≤ orderPattern G p σ s S z t := by
  unfold orderPattern
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : orderMass G p σ s t a = 0
  · simp only [hz, zero_mul, le_refl]
  apply mul_le_mul_of_nonneg_left _ (orderMass_nonneg G hp hp' σ s t a)
  by_cases hx : ∀ j ∈ X, a j = z j
  · have hs := himp a hz hx
    simp only [patternWeight, ite_eq_left hx, ite_eq_left hs, le_refl]
  · rw [patternWeight, ite_eq_right hx]
    exact (patternWeight_bounds S z a).1

theorem pinned_action (G : Network V) (p : ℝ) (σ : Profile V) (h : V)
    (B : Finset V) (c s : Bool) (t : Rank V) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h B c) s t a ≠ 0) (j : V)
    (hj : j = h ∨ (j ∈ B ∧ reports G t a j h ≠ none)) : a j = c := by
  by_contra hn
  exact ha (pin_order_zero G p σ h B c s t a j hj hn)

theorem pinned_pattern_impossible (G : Network V) (p : ℝ) (σ : Profile V) (h : V)
    (B : Finset V) (c s : Bool) (S : Finset V) (z : V → Bool) (t : Rank V)
    (j : V) (hj : j ∈ S) (hne : z j ≠ c)
    (hforce : ∀ a, j = h ∨ (j ∈ B ∧ reports G t a j h ≠ none)) :
    orderPattern G p (pinProfile σ h B c) s S z t = 0 := by
  apply orderPattern_zero
  intro a ha hz
  exact hne ((hz j hj).symm.trans (pinned_action G p σ h B c s t a ha j (hforce a)))

theorem policyMass_sure (p : ℝ) (s : Bool) (π : Strategy V) (o : V → Option Bool)
    (c : Bool) (h : ∀ b, replyProb π o b c = 1) : policyMass p s π o c = 1 := by
  change bitMass p s true * replyProb π o true c +
    bitMass p s false * replyProb π o false c = 1
  rw [h true, h false, mul_one, mul_one, bitMass_sum]

theorem order_support_reply (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (t : Rank V) (a : V → Bool) (ha : orderMass G p σ s t a ≠ 0)
    (j : V) (c : Bool) (hsure : ∀ b, replyProb (σ j) (reports G t a j) b c = 1) :
    a j = c := by
  by_contra hn
  have hnot : a j = !c := by
    cases c <;> cases hj : a j <;> simp [hj] at hn ⊢
  have h1 := policyMass_sure p s (σ j) (reports G t a j) c hsure
  have h2 := binary_pair (policyMass_sum p s (σ j) (reports G t a j)) c
  have hz : policyMass p s (σ j) (reports G t a j) (!c) = 0 := by
    linarith only [h1, h2]
  apply ha
  unfold orderMass
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  change policyMass p s (σ j) (reports G t a j) (a j) = 0
  rw [hnot, hz]

theorem reports_seen (G : Network V) (t : Rank V) (a : V → Bool) (j h : V)
    (he : G.edge j h = true) (hlt : (t h).val < (t j).val) :
    reports G t a j h ≠ none := by
  simp [reports, he, hlt]

/-- A closed set excluding the hub is untouched by the intervention.
    In particular no member of this set can have observed the hub. -/
theorem pin_pattern_untouched (G : Network V) (p : ℝ) (σ : Profile V) (h : V)
    (B : Finset V) (c s : Bool) (S : Finset V) (z : V → Bool) (t : Rank V)
    (hh : h ∉ S) (hcl : EarlierClosed G t S) :
    orderPattern G p (pinProfile σ h B c) s S z t = traceWeight G p σ s t S z := by
  rw [orderPattern_closed G p (pinProfile σ h B c) s S z t hcl]
  unfold traceWeight
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j ≠ h := by
    intro he
    subst j
    exact hh hj
  have hnot : h ∉ earlierSet G t j := fun hm => hh (hcl j hj hm)
  have hnone : reports G t z j h = none := by
    rw [reports_display]
    simp [displayOn, hnot]
  simp [orderKernel, policyMass_pin, hne, hnone]

/-- A prescribed pattern of vertices without earlier neighbors has
    exactly the independent private-signal probability under either pin. -/
theorem pinned_empty_pattern (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (σ : Profile V) (he : IsEquilibrium G p σ) (h : V) (B : Finset V)
    (c s : Bool) (X : Finset V) (z : V → Bool) (t : Rank V) (hh : h ∉ X)
    (hempty : ∀ j ∈ X, ∀ a, reports G t a j = (fun _ => none)) :
    orderPattern G p (pinProfile σ h B c) s X z t = ∏ j ∈ X, bitMass p s (z j) := by
  have hcl : EarlierClosed G t X := by
    intro j hj k hk
    exact False.elim ((reports_empty_iff G t z j).mp (hempty j hj z) k (earlier_mem.mp hk))
  rw [pin_pattern_untouched G p σ h B c s X z t hh hcl]
  unfold traceWeight
  apply Finset.prod_congr rfl
  intro j hj
  unfold orderKernel
  rw [hempty j hj z, empty_policy_mass G p hp σ he j s (z j)]

/-- `X` consists of additional observed parents placed in the initial
    set with the hub. Every other observed vertex is the hub itself or a
    reporter that sees it. The parents have no edges within the initial set. -/
structure FrontPattern (G : Network V) (h : V) (B S T X : Finset V)
    (z : V → Bool) (c : Bool) : Prop where
  chosen : X ⊆ S
  away : h ∉ X
  hubColor : h ∈ S → z h = c
  independent : IndependentGroup G (insert h X)
  covered : ∀ j ∈ X, neighborSet G j ⊆ T
  followers : ∀ j ∈ S, j ≠ h → j ∉ X → j ∈ B ∧ G.edge j h = true ∧ z j = c

theorem FrontPattern.empty_reports {G : Network V} {h : V} {B S T X : Finset V}
    {z : V → Bool} {c : Bool} (d : FrontPattern G h B S T X z c)
    (t : Rank V) (hfront : Leads T (insert h X) t) :
    ∀ j ∈ X, ∀ a, reports G t a j = (fun _ => none) := by
  intro j hj a
  have hjA : j ∈ insert h X := Finset.mem_insert.mpr (Or.inr hj)
  apply (reports_empty_iff G t a j).mpr
  intro k hk
  by_cases hkA : k ∈ insert h X
  · have he := d.independent j hjA k hkA
    rw [hk.1] at he
    cases he
  · have hkT := d.covered j hj (neighbor_mem.mpr hk.1)
    exact (not_lt.mpr (hfront j hjA k hkT hkA).le) hk.2

/-- Under the truthful intervention, the selected parents' specified
    signals suffice for the entire observed pattern on every leading order. -/
theorem front_pattern_point (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h : V) (B S T X : Finset V)
    (z : V → Bool) (c : Bool) (v : HubView G i h S T)
    (d : FrontPattern G h B S T X z c) (t : Rank V) :
    (1-p) ^ X.card * eventBit (Leads T (insert h X) t) ≤
      orderPattern G p (pinProfile σ h B c) c S z t := by
  have hp0 : 0 ≤ p := by linarith
  by_cases hf : Leads T (insert h X) t
  · rw [eventBit_yes hf, mul_one]
    have hsmall : (1-p) ^ X.card ≤ orderPattern G p (pinProfile σ h B c) c X z t := by
      rw [pinned_empty_pattern G p hp σ he h B c c X z t d.away (d.empty_reports t hf)]
      calc
        _ = ∏ _j ∈ X, (1-p) := (Finset.prod_const _).symm
        _ ≤ _ := by
          apply prod_le_by_factors (fun _ => 1-p) (fun j => bitMass p c (z j))
          · intro j
            exact sub_nonneg.mpr hp'
          · intro j
            unfold bitMass
            split <;> linarith
    refine hsmall.trans (orderPattern_mono_support G hp0 hp' (pinProfile σ h B c)
      c X S z t ?_)
    intro a ha hx j hj
    by_cases hjX : j ∈ X
    · exact hx j hjX
    by_cases hjh : j = h
    · subst j
      exact (pinned_action G p σ h B c c t a ha h (Or.inl rfl)).trans (d.hubColor hj).symm
    obtain ⟨hjB, hedge, hz⟩ := d.followers j hj hjh hjX
    have hjA : j ∉ insert h X := by simp [hjh, hjX]
    have hlt := hf h (Finset.mem_insert_self h X) j (v.subset hj) hjA
    have hsee := reports_seen G t a j h hedge hlt
    exact (pinned_action G p σ h B c c t a ha j (Or.inr ⟨hjB, hsee⟩)).trans hz.symm
  · rw [eventBit_no hf, mul_zero]
    exact orderPattern_nonneg G hp0 hp' (pinProfile σ h B c) c S z t

theorem front_report_lower (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h : V) (B S T X : Finset V)
    (z : V → Bool) (c : Bool) (v : HubView G i h S T)
    (d : FrontPattern G h B S T X z c) :
    (1-p) ^ X.card * leadChance G i S T (insert h X) ≤
      reportWeight G p (pinProfile σ h B c) c i (displayOn S z) := by
  rw [reportWeight_slice, leadChance, ← rankSlice_scale]
  apply rankSlice_mono
  intro t _
  exact front_pattern_point G p hp hp' σ he i h B S T X z c v d t

theorem positive_of_covered {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ y*z) :
    0 < z := by
  by_contra hn
  exact (not_lt_of_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hy (le_of_not_gt hn)))) hx

/-- Arithmetic for combining a conditional lower bound with an upper
    bound in the opposite state. No division by a report mass is required. -/
theorem front_gap_arithmetic {p d η C F A x bad good : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hC : 0 < C) (hA : 0 ≤ A) (hfront : C ≤ A*F)
    (hbad : bad ≤ d*C) (hgood : x*F ≤ good)
    (hnum : (p*d+η)*A < (1-p)*x) : p*bad + η*C < (1-p)*good := by
  have hF := positive_of_covered hC hA hfront
  calc
    _ ≤ p*(d*C) + η*C := add_le_add (mul_le_mul_of_nonneg_left hbad hp) le_rfl
    _ = (p*d+η)*C := by ring
    _ ≤ (p*d+η)*(A*F) := mul_le_mul_of_nonneg_left hfront
      (add_nonneg (mul_nonneg hp hd) hη)
    _ = ((p*d+η)*A)*F := (mul_assoc _ _ _).symm
    _ < ((1-p)*x)*F := mul_lt_mul_of_pos_right hnum hF
    _ = (1-p)*(x*F) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hgood (sub_nonneg.mpr hp')

/-- A general sufficient test for choosing the reported color on either
    private signal. The opposite-state likelihood is bounded by `δ` times
    the probability of the specified identities. -/
theorem strict_front_pattern (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h : V) (B S T X : Finset V)
    (z : V → Bool) (c : Bool) (v : HubView G i h S T)
    (d : FrontPattern G h B S T X z c) (η δ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hgood : rankSlice G i S (jointPinLoss G p σ h B) ≤ η * identityChance G i S)
    (hopp : reportWeight G p (pinProfile σ h B (!c)) (!c) i (displayOn S z) ≤
      δ * identityChance G i S)
    (hnum : (p*δ + η) * (T.card : ℝ) ^ (X.card + 1) < (1-p) ^ (X.card + 1))
    (b : Bool) : replyProb (σ i) (displayOn S z) b c = 1 := by
  have hfront := v.front_bound X d.chosen d.away
  have hlower := front_report_lower G p hp hp' σ he i h B S T X z c v d
  have hnum' : (p*δ + η) * (T.card : ℝ) ^ (X.card + 1) < (1-p) * (1-p) ^ X.card := by
    rw [mul_comm (1-p), ← pow_succ]
    exact hnum
  have hgap := front_gap_arithmetic (show 0 ≤ p by linarith) hp' hδ hη v.positive
    (pow_nonneg (Nat.cast_nonneg _) _) hfront hopp hlower hnum'
  exact strict_copy_from_pin G p hp hp' σ he h B i S z c η hgood hgap b

/-- The reporter rule. When the hub is among the reports, the opposite
    truthful intervention cannot produce these reports. This includes a
    clique prefix agreeing with the hub, and an additional parent of
    either color that has no earlier neighbors in the prescribed order. -/
theorem strict_observed_hub (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h : V) (B S T X : Finset V)
    (z : V → Bool) (c : Bool) (v : HubView G i h S T)
    (d : FrontPattern G h B S T X z c) (hh : h ∈ S) (η : ℝ) (hη : 0 ≤ η)
    (hgood : rankSlice G i S (jointPinLoss G p σ h B) ≤ η * identityChance G i S)
    (hnum : η * (T.card : ℝ) ^ (X.card + 1) < (1-p) ^ (X.card + 1))
    (b : Bool) : replyProb (σ i) (displayOn S z) b c = 1 := by
  have hne : z h ≠ !c := by
    rw [d.hubColor hh]
    cases c <;> simp
  have hopp : reportWeight G p (pinProfile σ h B (!c)) (!c) i (displayOn S z) ≤
      0 * identityChance G i S := by
    rw [reportWeight_slice, ← rankSlice_const]
    apply rankSlice_mono
    intro t _
    exact le_of_eq (pinned_pattern_impossible G p σ h B (!c) (!c) S z t h hh hne
      (fun _ => Or.inl rfl))
  apply strict_front_pattern G p hp hp' σ he i h B S T X z c v d η 0 hη le_rfl
    hgood hopp _ b
  simpa only [mul_zero, zero_add] using hnum

end SocialLearning


namespace SocialLearning

/-! The first voter decision. When all the visible neighbors are
    reporters, either the hub precedes a reporter, making the contrary
    color impossible in the intervention, or the reporters form a closed
    set in that order. The latter case uses the earlier equilibrium
    evidence theorem for closed sets. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem reporters_closed_before_hub (G : Network V) (i h : V) (S : Finset V)
    (hcover : ∀ j ∈ S, ∀ k, G.edge j k = true →
      k = i ∨ k = h ∨ G.edge i k = true)
    (t : Rank V) (hm : earlierSet G t i = S)
    (hlate : ¬ ∃ j ∈ S, (t h).val < (t j).val) : EarlierClosed G t S := by
  intro j hj k hk
  obtain ⟨hedge, hkj⟩ := earlier_mem.mp hk
  have hji : j ∈ earlierSet G t i := by rw [hm]; exact hj
  have hki := lt_trans hkj (earlier_mem.mp hji).2
  rcases hcover j hj k hedge with he | he | he
  · subst k
    exact False.elim (lt_irrefl _ hki)
  · subst k
    exact False.elim (hlate ⟨j, hj, hkj⟩)
  · rw [← hm]
    exact earlier_mem.mpr ⟨he, hki⟩

theorem only_reporters_front (G : Network V) (h : V) (B S T : Finset V)
    (c : Bool) (hh : h ∉ S)
    (hrep : ∀ j ∈ S, j ∈ B ∧ G.edge j h = true) :
    FrontPattern G h B S T ∅ (fun _ => c) c := by
  refine ⟨Finset.empty_subset _, by simp, fun hm => False.elim (hh hm), ?_, ?_, ?_⟩
  · intro j hj k hk
    have hjh : j = h := by simpa using hj
    have hkh : k = h := by simpa using hk
    rw [hjh, hkh, G.loopless]
  · intro j hj
    simp at hj
  · intro j hj _ _
    exact ⟨(hrep j hj).1, (hrep j hj).2, rfl⟩

theorem only_reporters_order_gap (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (i h : V)
    (B S T : Finset V) (c : Bool) (v : HubView G i h S T)
    (hne : S.Nonempty) (hh : h ∉ S)
    (hrep : ∀ j ∈ S, j ∈ B ∧ G.edge j h = true)
    (hcover : ∀ j ∈ S, ∀ k, G.edge j k = true →
      k = i ∨ k = h ∨ G.edge i k = true)
    (t : Rank V) (ht : t ∈ orders V) (hm : earlierSet G t i = S) :
    p * orderPattern G p (pinProfile σ h B (!c)) (!c) S (fun _ => c) t +
      (1-p) * eventBit (Leads T {h} t) ≤
      (1-p) * orderPattern G p (pinProfile σ h B c) c S (fun _ => c) t := by
  by_cases hearly : ∃ j ∈ S, (t h).val < (t j).val
  · obtain ⟨j, hj, hlt⟩ := hearly
    have hne' : c ≠ !c := by cases c <;> simp
    have hz := pinned_pattern_impossible G p σ h B (!c) (!c) S (fun _ => c) t j hj hne'
      (fun a => Or.inr ⟨(hrep j hj).1, reports_seen G t a j h (hrep j hj).2 hlt⟩)
    have hd := only_reporters_front G h B S T c hh hrep
    have hl : eventBit (Leads T {h} t) ≤
        orderPattern G p (pinProfile σ h B c) c S (fun _ => c) t := by
      simpa using front_pattern_point G p hp hp' σ he i h B S T ∅ (fun _ => c) c v hd t
    rw [hz, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp')
  · have hcl := reporters_closed_before_hub G i h S hcover t hm hearly
    have hnot : ¬ Leads T {h} t := by
      intro hlead
      obtain ⟨j, hj⟩ := hne
      have hjh : j ∉ ({h} : Finset V) := by
        intro hmem
        have heq := Finset.mem_singleton.mp hmem
        subst j
        exact hh hj
      exact hearly ⟨j, hj, hlead h (Finset.mem_singleton_self h) j (v.subset hj) hjh⟩
    rw [eventBit_no hnot, mul_zero, add_zero,
      pin_pattern_untouched G p σ h B (!c) (!c) S (fun _ => c) t hh hcl,
      pin_pattern_untouched G p σ h B c c S (fun _ => c) t hh hcl]
    exact closed_trace_evidence G p hp hp' σ he t ht S hne hcl c

/-- Both special parents are absent. Any nonempty unanimous set of the
    described reporters is decisive, including for an adverse signal. -/
theorem strict_only_reporters (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (i h : V)
    (B S T : Finset V) (c : Bool) (v : HubView G i h S T)
    (hne : S.Nonempty) (hh : h ∉ S)
    (hrep : ∀ j ∈ S, j ∈ B ∧ G.edge j h = true)
    (hcover : ∀ j ∈ S, ∀ k, G.edge j k = true →
      k = i ∨ k = h ∨ G.edge i k = true)
    (η : ℝ) (hη : 0 ≤ η)
    (hgood : rankSlice G i S (jointPinLoss G p σ h B) ≤ η * identityChance G i S)
    (hnum : η * (T.card : ℝ) < 1-p) (b : Bool) :
    replyProb (σ i) (displayOn S (fun _ => c)) b c = 1 := by
  have hbound : p * reportWeight G p (pinProfile σ h B (!c)) (!c) i
      (displayOn S (fun _ => c)) + (1-p) * leadChance G i S T {h} ≤
      (1-p) * reportWeight G p (pinProfile σ h B c) c i (displayOn S (fun _ => c)) := by
    rw [reportWeight_slice, reportWeight_slice, leadChance,
      ← rankSlice_scale, ← rankSlice_scale, ← rankSlice_scale, ← rankSlice_add]
    apply rankSlice_le_on
    intro t ht hm
    exact only_reporters_order_gap G p hp hp' σ he i h B S T c v hne hh hrep hcover t ht hm
  have hfront := v.hub_first
  have hpos := positive_of_covered v.positive (Nat.cast_nonneg _) hfront
  have h1 := mul_le_mul_of_nonneg_left hfront hη
  have h2 := mul_lt_mul_of_pos_right hnum hpos
  apply strict_copy_from_pin G p hp hp' σ he h B i S (fun _ => c) c η hgood _ b
  exact lt_of_lt_of_le (by linarith only [h1, h2]) hbound

/-! The second voter decision. To obtain a contrary unanimous group of
    degree-three reports, every such reporter must have acted without
    observing anyone. Their independent signals then give an exponential
    upper bound, even when an additional parent is observed. -/

structure ParallelReports (G : Network V) (i h x : V) (B S R : Finset V)
    (z : V → Bool) (c : Bool) : Prop where
  parent : G.edge i x = true
  parentColor : x ∈ S → z x = !c
  contained : R ⊆ S
  selected : R ⊆ B
  away : h ∉ R
  color : ∀ j ∈ R, z j = c
  neighbors : ∀ j ∈ R, ∀ k, G.edge j k = true → k = h ∨ k = i ∨ k = x

/-- In the opposite state, a compatible action vector of nonzero mass
    forces each selected reporter to have an empty observation. -/
theorem contrary_reporters_empty (G : Network V) (p : ℝ) (σ : Profile V)
    (i h x : V) (B S R : Finset V) (z : V → Bool) (c : Bool)
    (d : ParallelReports G i h x B S R z c)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x (!c)) b (!c) = 1)
    (t : Rank V) (hm : earlierSet G t i = S) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h B (!c)) (!c) t a ≠ 0)
    (hz : ∀ j ∈ S, a j = z j) :
    ∀ j ∈ R, ∀ u, reports G t u j = (fun _ => none) := by
  intro j hj
  have hjS := d.contained hj
  have hjearlier : j ∈ earlierSet G t i := by rw [hm]; exact hjS
  have hji := (earlier_mem.mp hjearlier).2
  have hac : a j = c := (hz j hjS).trans (d.color j hj)
  have hne : a j ≠ !c := by rw [hac]; cases c <;> simp
  have hfree : ¬ (j = h ∨ (j ∈ B ∧ reports G t a j h ≠ none)) := by
    intro hforced
    exact hne (pinned_action G p σ h B (!c) (!c) t a ha j hforced)
  have hsub (k : V) (hk : k ∈ earlierSet G t j) : k = x := by
    obtain ⟨hedge, hlt⟩ := earlier_mem.mp hk
    rcases d.neighbors j hj k hedge with he | he | he
    · subst k
      exact False.elim (hfree (Or.inr ⟨d.selected hj, reports_seen G t a j h hedge hlt⟩))
    · subst k
      exact False.elim ((not_lt.mpr hji.le) hlt)
    · exact he
  intro u
  apply (reports_empty_iff G t u j).mpr
  intro k hk
  have hkm : k ∈ earlierSet G t j := earlier_mem.mpr hk
  have hxj : x ∈ earlierSet G t j := by
    rw [← hsub k hkm]
    exact hkm
  have hxS : x ∈ S := by
    rw [← hm]
    exact earlier_mem.mpr ⟨d.parent, lt_trans (earlier_mem.mp hxj).2 hji⟩
  have hxc : a x = !c := (hz x hxS).trans (d.parentColor hxS)
  have hset : earlierSet G t j = {x} := by
    ext l
    rw [Finset.mem_singleton]
    constructor
    · exact hsub l
    · intro h
      rw [h]
      exact hxj
  have hrep : reports G t a j = onlyReport x (!c) := by
    rw [reports_display, onlyReport, displayOn_eq_iff]
    refine ⟨hset, ?_⟩
    intro l hl
    rw [Finset.mem_singleton.mp hl]
    exact hxc
  have hsure (b : Bool) :
      replyProb (pinProfile σ h B (!c) j) (reports G t a j) b (!c) = 1 := by
    unfold replyProb
    simp only [pinProfile, ite_eq_right hfree]
    change replyProb (σ j) (reports G t a j) b (!c) = 1
    rw [hrep]
    exact hcopy j hj b
  exact hne (order_support_reply G p (pinProfile σ h B (!c)) (!c) t a ha j (!c) hsure)

theorem contrary_reporters_order_upper (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i h x : V) (B S R : Finset V) (z : V → Bool) (c : Bool)
    (d : ParallelReports G i h x B S R z c)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x (!c)) b (!c) = 1)
    (t : Rank V) (hm : earlierSet G t i = S) :
    orderPattern G p (pinProfile σ h B (!c)) (!c) S z t ≤ (1-p) ^ R.card := by
  have hp0 : 0 ≤ p := by linarith
  by_cases hs : ∃ a, orderMass G p (pinProfile σ h B (!c)) (!c) t a ≠ 0 ∧
      ∀ j ∈ S, a j = z j
  · obtain ⟨a, ha, hz⟩ := hs
    have hempty := contrary_reporters_empty G p σ i h x B S R z c d hcopy t hm a ha hz
    calc
      _ ≤ orderPattern G p (pinProfile σ h B (!c)) (!c) R z t := by
        apply orderPattern_mono_support G hp0 hp'
        intro u _ hu j hj
        exact hu j (d.contained hj)
      _ = ∏ j ∈ R, bitMass p (!c) (z j) :=
        pinned_empty_pattern G p hp σ he h B (!c) (!c) R z t d.away hempty
      _ = ∏ _j ∈ R, (1-p) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [d.color j hj, bitMass_opposite]
      _ = _ := Finset.prod_const _
  · have hz := orderPattern_zero G p (pinProfile σ h B (!c)) (!c) S z t
      (fun a ha hpat => hs ⟨a, ha, hpat⟩)
    rw [hz]
    exact pow_nonneg (sub_nonneg.mpr hp') _

theorem contrary_reporters_upper (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i h x : V) (B S R : Finset V) (z : V → Bool) (c : Bool)
    (d : ParallelReports G i h x B S R z c)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x (!c)) b (!c) = 1) :
    reportWeight G p (pinProfile σ h B (!c)) (!c) i (displayOn S z) ≤
      (1-p) ^ R.card * identityChance G i S := by
  rw [reportWeight_slice, ← rankSlice_const]
  apply rankSlice_le_on
  intro t _ hm
  exact contrary_reporters_order_upper G p hp hp' σ he i h x B S R z c d hcopy t hm

/-- The exact finite form of the many-reporter decision. The parent `x`
    is either absent or reports the contrary color. The other initial
    parents can have either color. -/
theorem strict_many_reporters (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i h x : V) (B S T X R : Finset V) (z : V → Bool) (c : Bool)
    (v : HubView G i h S T) (f : FrontPattern G h B S T X z c)
    (d : ParallelReports G i h x B S R z c)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x (!c)) b (!c) = 1)
    (η : ℝ) (hη : 0 ≤ η)
    (hgood : rankSlice G i S (jointPinLoss G p σ h B) ≤ η * identityChance G i S)
    (hnum : (p * (1-p) ^ R.card + η) * (T.card : ℝ) ^ (X.card + 1) <
      (1-p) ^ (X.card + 1)) (b : Bool) :
    replyProb (σ i) (displayOn S z) b c = 1 := by
  exact strict_front_pattern G p hp hp' σ he i h B S T X z c v f η
    ((1-p) ^ R.card) hη (pow_nonneg (sub_nonneg.mpr hp') _) hgood
    (contrary_reporters_upper G p hp hp' σ he i h x B S R z c d hcopy) hnum b

/-- The copying premise in the preceding argument follows from the
    degree-three structure and the ordinary equilibrium deviation bound. -/
theorem strict_many_from_private_leaves (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i h x : V) (B S T X R L : Finset V) (z : V → Bool) (c : Bool)
    (v : HubView G i h S T) (f : FrontPattern G h B S T X z c)
    (d : ParallelReports G i h x B S R z c)
    (hdegree : ∀ j ∈ R, G.edge j x = true ∧ (neighborSet G j).card = 3)
    (hl : PrivateLeaves G x L)
    (hsize : 24 < (1-p) * ((1-leafRate p) * ((L.card : ℝ) + 1)))
    (η : ℝ) (hη : 0 ≤ η)
    (hgood : rankSlice G i S (jointPinLoss G p σ h B) ≤ η * identityChance G i S)
    (hnum : (p * (1-p) ^ R.card + η) * (T.card : ℝ) ^ (X.card + 1) <
      (1-p) ^ (X.card + 1)) (b : Bool) :
    replyProb (σ i) (displayOn S z) b c = 1 := by
  have hcopy (j : V) (hj : j ∈ R) (u : Bool) :
      replyProb (σ j) (onlyReport x (!c)) u (!c) = 1 :=
    degree_three_copy G p hp hp' σ he j x (hdegree j hj).1 (hdegree j hj).2
      L hl hsize u (!c)
  exact strict_many_reporters G p hp hp' σ he i h x B S T X R z c v f d
    hcopy η hη hgood hnum b

end SocialLearning


namespace SocialLearning

/-! The private parent in the third voter decision. The conditional
    concentration estimate can be proved by averaging over earlier
    identities, without any integral or additional clock information. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Average over which member of `S` is the particular observed parent.
    The sum of costs over the whole neighborhood is invariant under its
    relabeling and hence independent of the identity observation. -/
theorem rankSlice_early_sum (G : Network V) (i y : V) (S D : Finset V)
    (hi : i ∈ D) (hN : neighborSet G i ⊆ D) (hSD : S ⊆ D) (hy : y ∈ S)
    (f : V → Rank V → ℝ) (hn : ∀ j t, 0 ≤ f j t)
    (hperm : ∀ e : V ≃ V, FixOutside D e → ∀ j ∈ D, ∀ t,
      f j (t ∘ e) = f (e j) t) :
    (S.card : ℝ) * rankSlice G i S (f y) ≤
      identityChance G i S * (∑ j ∈ D, rankMean (f j)) := by
  have hsingle (j : V) (hj : j ∈ S) :
      rankSlice G i S (f y) ≤ rankSlice G i S (f j) := by
    let e : V ≃ V := Equiv.swap y j
    have he : FixOutside D e := swap_fixes_outside (hSD hy) (hSD hj)
    have hej : e j = y := Equiv.swap_apply_right _ _
    unfold rankSlice
    rw [← rankMean_relabel e (fun t => if earlierSet G t i = S then f j t else 0)]
    apply rankMean_mono
    intro t _
    by_cases hm : earlierSet G t i = S
    · have hye : y ∈ earlierSet G t i := by rw [hm]; exact hy
      have hje : j ∈ earlierSet G t i := by rw [hm]; exact hj
      have hm' : earlierSet G (t ∘ e) i = S :=
        (earlier_swap_early G t i y j (earlier_mem.mp hye).2 (earlier_mem.mp hje).2).trans hm
      rw [ite_eq_left hm, ite_eq_left hm', hperm e he j (hSD hj) t, hej]
    · rw [ite_eq_right hm]
      by_cases hm' : earlierSet G (t ∘ e) i = S
      · rw [ite_eq_left hm']
        exact hn _ _
      · rw [ite_eq_right hm']
  let F : Rank V → ℝ := fun t => if earlierSet G t i = S then 1 else 0
  let w : Rank V → ℝ := fun t => ∑ j ∈ D, f j t
  have hlocal : UsesRelativeOrder D F := identity_relative G i S D hi hN
  have hinv : RankInvariant D w := by
    intro e he t _
    unfold w
    refine Finset.sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
    · intro j hj
      exact (he.mem_iff j).mpr hj
    · intro j _ k _ heq
      exact e.injective heq
    · intro j hj
      refine ⟨e.symm j, (he.mem_iff (e.symm j)).mp ?_, e.apply_symm_apply j⟩
      rw [e.apply_symm_apply]
      exact hj
    · intro j hj
      exact hperm e he j hj t
  have hsum : (∑ j ∈ D, rankSlice G i S (f j)) =
      identityChance G i S * (∑ j ∈ D, rankMean (f j)) := by
    calc
      _ = rankMean (fun t => ∑ j ∈ D, if earlierSet G t i = S then f j t else 0) :=
        rankMean_sum D (fun j t => if earlierSet G t i = S then f j t else 0)
      _ = rankMean (fun t => F t * w t) := by
        apply rankMean_congr
        intro t _
        by_cases hm : earlierSet G t i = S <;> simp [F, w, hm]
      _ = rankMean F * rankMean w := rankMean_relative_independent D F w hlocal hinv
      _ = _ := by
        rw [rankMean_sum D f]
        rfl
  calc
    _ = ∑ _j ∈ S, rankSlice G i S (f y) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ S, rankSlice G i S (f j) := Finset.sum_le_sum hsingle
    _ ≤ ∑ j ∈ D, rankSlice G i S (f j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSD
      intro j _ _
      exact rankSlice_nonneg G i S (f j) (fun t _ => hn j t)
    _ = _ := hsum

/-- Conditional exponential moment of the number of leaves preceding
    a specified earlier parent. `D` can be taken to be the observer and
    all its neighbors. Its size divided by `S.card` is the only penalty
    for conditioning on the exact identities. -/
theorem conditional_leaf_discount (G : Network V) (i y : V) (S D L : Finset V)
    (hi : i ∈ D) (hN : neighborSet G i ⊆ D) (hSD : S ⊆ D) (hy : y ∈ S)
    (hdis : ∀ j ∈ D, j ∉ L) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    (S.card : ℝ) * rankSlice G i S (fun t => r ^ (rankBefore L t y).card) ≤
      identityChance G i S * ((D.card : ℝ) *
        (1 / ((1-r) * ((L.card : ℝ) + 1)))) := by
  let f : V → Rank V → ℝ := fun j t => r ^ (rankBefore L t j).card
  have hn (j : V) (t : Rank V) : 0 ≤ f j t := pow_nonneg hr _
  have hperm (e : V ≃ V) (he : FixOutside D e) (j : V) (_ : j ∈ D) (t : Rank V) :
      f j (t ∘ e) = f (e j) t := by
    have hL (k : V) : e k ∈ L ↔ k ∈ L := by
      by_cases hk : k ∈ D
      · exact iff_of_false (hdis (e k) ((he.mem_iff k).mpr hk)) (hdis k hk)
      · rw [he k hk]
    unfold f
    rw [rankBefore_relabel_card L t j e hL]
  have hmean (j : V) (hj : j ∈ D) :
      rankMean (f j) ≤ 1 / ((1-r) * ((L.card : ℝ) + 1)) := by
    have hm := rankMean_other L j (hdis j hj) (fun k => r ^ k)
    have hd : 0 < (1-r) * ((L.card : ℝ) + 1) := mul_pos (sub_pos.mpr hr')
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    apply (le_div_iff₀ hd).mpr
    calc
      _ = (1-r) * (((L.card : ℝ) + 1) * rankMean (f j)) := by ring
      _ = 1 - r ^ (L.card + 1) := by
        unfold f
        rw [hm, geometric_sum_identity]
      _ ≤ 1 := sub_le_self _ (pow_nonneg hr _)
  have hsum : (∑ j ∈ D, rankMean (f j)) ≤
      (D.card : ℝ) * (1 / ((1-r) * ((L.card : ℝ) + 1))) := by
    calc
      _ ≤ ∑ _j ∈ D, 1 / ((1-r) * ((L.card : ℝ) + 1)) := Finset.sum_le_sum hmean
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact (rankSlice_early_sum G i y S D hi hN hSD hy f hn hperm).trans
    (mul_le_mul_of_nonneg_left hsum (identityChance_nonneg G i S))

/-- The exponential score of a signal vector including the agent's own
    signal, expressed using the same counts as the majority decision. -/
theorem leafTilt_product_counts (p : ℝ) (s : Bool) (S : Finset V) (z : V → Bool)
    (b : Bool) :
    (∏ j ∈ S, leafTilt p s (z j)) * leafTilt p s b =
      ((2*p)⁻¹) ^ countWithOwn S z b s * (2*p) ^ countWithOwn S z b (!s) := by
  have hprod : (∏ j ∈ S, leafTilt p s (z j)) =
      ((2*p)⁻¹) ^ (S.filter (fun j => z j = s)).card *
      (2*p) ^ (S.filter (fun j => z j = !s)).card := by
    calc
      _ = ∏ j ∈ S, (if z j = s then (2*p)⁻¹ else 1) *
          (if z j = !s then 2*p else 1) := by
        apply Finset.prod_congr rfl
        intro j _
        cases s <;> cases z j <;> simp [leafTilt]
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
          Finset.prod_const, Finset.prod_const]
  have hcomb (α β : ℝ) (m n : ℕ) :
      (α ^ m * β ^ n) * (if b = s then α else β) =
        α ^ (m + if b = s then 1 else 0) * β ^ (n + if b = !s then 1 else 0) := by
    cases b <;> cases s <;> simp [pow_succ] <;> ring
  rw [hprod]
  exact hcomb (2*p)⁻¹ (2*p) _ _

theorem leafTilt_large_on_minority (p : ℝ) (hp : 1 / 2 < p) (s : Bool)
    (S : Finset V) (z : V → Bool) (b : Bool)
    (hm : countWithOwn S z b s ≤ countWithOwn S z b (!s)) :
    1 ≤ (∏ j ∈ S, leafTilt p s (z j)) * leafTilt p s b := by
  have hbase : 1 ≤ 2*p := by linarith
  have hpos : 0 < 2*p := by linarith
  rw [leafTilt_product_counts]
  calc
    1 = ((2*p)⁻¹) ^ countWithOwn S z b s * (2*p) ^ countWithOwn S z b s := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hpos), one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hm)
      (pow_nonneg (inv_nonneg.mpr hpos.le) _)

/-- The fixed-observation error bound follows from strict majority
    optimality. Ties may use any mixing probability. -/
theorem private_leaf_local_error (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (y : V) (S : Finset V) (hl : PrivateLeaves G y S)
    (hm : (matchingOrders G y S).Nonempty) (z : V → Bool) (s : Bool) :
    policyMass p s (σ y) (displayOn S z) (!s) ≤ ∏ j ∈ S, leafTilt p s (z j) := by
  let P := ∏ j ∈ S, leafTilt p s (z j)
  let o := displayOn S z
  have hp0 : 0 ≤ p := by linarith
  have hn : 0 ≤ P := Finset.prod_nonneg (fun j _ => leafTilt_nonneg p hp s (z j))
  have hreply (b : Bool) : replyProb (σ y) o b (!s) ≤ P * leafTilt p s b := by
    by_cases hmaj : countWithOwn S z b (!s) < countWithOwn S z b s
    · have h1 : replyProb (σ y) o b s = 1 :=
        private_leaf_majority G p hp hp' σ he y S hl hm z b s hmaj
      have hsum : replyProb (σ y) o b s + replyProb (σ y) o b (!s) = 1 :=
        binary_pair (bitMass_sum (σ y b o).val true) s
      have hz : replyProb (σ y) o b (!s) = 0 := by linarith only [h1, hsum]
      rw [hz]
      exact mul_nonneg hn (leafTilt_nonneg p hp s b)
    · exact (replyProb_bounds (σ y) o b (!s)).2.trans
        (leafTilt_large_on_minority p hp s S z b (le_of_not_gt hmaj))
  change bitMass p s true * replyProb (σ y) o true (!s) +
    bitMass p s false * replyProb (σ y) o false (!s) ≤ P
  calc
    _ ≤ bitMass p s true * (P * leafTilt p s true) +
        bitMass p s false * (P * leafTilt p s false) :=
      add_le_add (mul_le_mul_of_nonneg_left (hreply true) (bitMass_nonneg hp0 hp'.le _ _))
        (mul_le_mul_of_nonneg_left (hreply false) (bitMass_nonneg hp0 hp'.le _ _))
    _ = P * leafRate p := by rw [← leafTilt_mean p hp s]; ring
    _ ≤ P := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (leafRate_bounds p hp hp'.le).2.le hn

/-- At a fixed hidden order, a parent who has seen no non-leaf neighbors
    makes an error with probability at most the geometric discount. -/
theorem private_leaf_order_error (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool)
    (y : V) (L : Finset V) (hl : PrivateLeaves G y L) (t : Rank V)
    (ht : t ∈ orders V) (honly : earlierSet G t y ⊆ L) :
    (∑ a, orderMass G p σ s t a * score (a y) (!s)) ≤
      leafRate p ^ (rankBefore L t y).card := by
  let S := rankBefore L t y
  have hearly : earlierSet G t y = S := by
    ext j
    constructor
    · intro hj
      exact Finset.mem_filter.mpr ⟨honly hj, (earlier_mem.mp hj).2⟩
    · intro hj
      obtain ⟨hjL, hlt⟩ := Finset.mem_filter.mp hj
      have hedge : G.edge y j = true := (G.symm y j).trans ((hl j hjL y).mpr rfl)
      exact earlier_mem.mpr ⟨hedge, hlt⟩
  have hleaf : PrivateLeaves G y S := by
    intro j hj k
    exact hl j (Finset.mem_filter.mp hj).1 k
  have hmatch : (matchingOrders G y S).Nonempty :=
    ⟨t, matching_mem.mpr ⟨ht, hearly⟩⟩
  have hkernel := weighted_kernel_action (fun j => (t j).val) (orderKernel G p σ s t)
    (fun j a => policyMass_sum p s (σ j) (reports G t a j))
    (orderKernel_causal G p σ s t) y (!s) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul] at hkernel
  have hmove : (∑ a, orderMass G p σ s t a * score (a y) (!s)) =
      ∑ a, orderMass G p σ s t a * orderKernel G p σ s t y a (!s) := hkernel
  rw [hmove, ← ordered_leaf_moment G p hp hp'.le σ he s t (rankBefore L t y)
    (private_earlier_empty G y L hl t)]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (orderMass_nonneg G (by linarith) hp'.le σ s t a)
  change policyMass p s (σ y) (reports G t a y) (!s) ≤ ∏ j ∈ S, leafTilt p s (a j)
  rw [reports_display, hearly]
  exact private_leaf_local_error G p hp hp' σ he y S hleaf hmatch a s

/-- The private parent `y` is observed by `i` and is adjacent only to
    `i` and its leaves. The bound conditions on the exact earlier identities
    of `i`, while averaging over all their relative positions. -/
theorem early_parent_error_slice (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool)
    (i y : V) (S D L : Finset V) (hi : i ∈ D) (hN : neighborSet G i ⊆ D)
    (hSD : S ⊆ D) (hy : y ∈ S) (hdis : ∀ j ∈ D, j ∉ L)
    (hl : PrivateLeaves G y L) (hparent : ∀ j, G.edge y j = true → j = i ∨ j ∈ L) :
    (S.card : ℝ) * rankSlice G i S
      (fun t => ∑ a, orderMass G p σ s t a * score (a y) (!s)) ≤
      identityChance G i S * ((D.card : ℝ) *
        (1 / ((1-leafRate p) * ((L.card : ℝ) + 1)))) := by
  have hpoint : rankSlice G i S
      (fun t => ∑ a, orderMass G p σ s t a * score (a y) (!s)) ≤
      rankSlice G i S (fun t => leafRate p ^ (rankBefore L t y).card) := by
    apply rankSlice_le_on
    intro t ht hm
    have hye : y ∈ earlierSet G t i := by rw [hm]; exact hy
    have hyi := (earlier_mem.mp hye).2
    have honly : earlierSet G t y ⊆ L := by
      intro j hj
      obtain ⟨hedge, hlt⟩ := earlier_mem.mp hj
      rcases hparent j hedge with heq | hjL
      · subst j
        exact False.elim ((not_lt.mpr hyi.le) hlt)
      · exact hjL
    exact private_leaf_order_error G p hp hp' σ he s y L hl t ht honly
  obtain ⟨hr, hr'⟩ := leafRate_bounds p hp hp'.le
  exact (mul_le_mul_of_nonneg_left hpoint (Nat.cast_nonneg _)).trans
    (conditional_leaf_discount G i y S D L hi hN hSD hy hdis (leafRate p) hr.le hr')

/-- Any detailed voter observation containing a wrong private parent has
    the same upper bound. This includes the red-state likelihood in the
    candidate's third voter decision. -/
theorem wrong_parent_report_bound (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool)
    (i y : V) (S D L : Finset V) (hi : i ∈ D) (hN : neighborSet G i ⊆ D)
    (hSD : S ⊆ D) (hy : y ∈ S) (hdis : ∀ j ∈ D, j ∉ L)
    (hl : PrivateLeaves G y L) (hparent : ∀ j, G.edge y j = true → j = i ∨ j ∈ L)
    (z : V → Bool) (hz : z y = !s) :
    (S.card : ℝ) * reportWeight G p σ s i (displayOn S z) ≤
      identityChance G i S * ((D.card : ℝ) *
        (1 / ((1-leafRate p) * ((L.card : ℝ) + 1)))) := by
  have hp0 : 0 ≤ p := by linarith
  have hpoint : reportWeight G p σ s i (displayOn S z) ≤
      rankSlice G i S (fun t => ∑ a, orderMass G p σ s t a * score (a y) (!s)) := by
    rw [reportWeight_slice]
    apply rankSlice_mono
    intro t _
    unfold orderPattern
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (orderMass_nonneg G hp0 hp'.le σ s t a)
    by_cases ha : ∀ j ∈ S, a j = z j
    · have hay : a y = !s := (ha y hy).trans hz
      simp only [patternWeight, ite_eq_left ha, score, ite_eq_left hay, le_refl]
    · rw [patternWeight, ite_eq_right ha]
      exact (score_bounds _ _).1
  exact (mul_le_mul_of_nonneg_left hpoint (Nat.cast_nonneg _)).trans
    (early_parent_error_slice G p hp hp' σ he s i y S D L hi hN hSD hy hdis hl hparent)

end SocialLearning



namespace SocialLearning

/-! A finite conditional order calculation for the third decision.
    The closed neighborhood includes its center. The hub is outside
    the voter's closed neighborhood. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def starSet (G : Network V) (i : V) : Finset V := insert i (neighborSet G i)

theorem star_self (G : Network V) (i : V) : i ∈ starSet G i :=
  Finset.mem_insert_self _ _

theorem star_neighbors (G : Network V) (i : V) : neighborSet G i ⊆ starSet G i :=
  fun _ hj => Finset.mem_insert.mpr (Or.inr hj)

theorem star_before (G : Network V) (i : V) (t : Rank V) :
    rankBefore (starSet G i) t i = earlierSet G t i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [rankBefore, earlierSet]
  · simp [rankBefore, starSet, neighborSet, earlierSet, h]

theorem matching_subset_star (G : Network V) (i : V) (S : Finset V)
    (hs : (matchingOrders G i S).Nonempty) : S ⊆ starSet G i := by
  obtain ⟨t, ht⟩ := hs
  intro j hj
  rw [← (matching_mem.mp ht).2] at hj
  exact star_neighbors G i (neighbor_mem.mpr (earlier_mem.mp hj).1)

theorem rank_count_compare (D : Finset V) (t : Rank V) (i h : V) (hi : i ∈ D) :
    (t i).val < (t h).val ↔ (rankBefore D t i).card < (rankBefore D t h).card := by
  constructor
  · intro hlt
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨hjD, hji⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjD, lt_trans hji hlt⟩
    · intro hsub
      have hm : i ∈ rankBefore D t h := Finset.mem_filter.mpr ⟨hi, hlt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub hm)).2
  · intro hc
    by_contra hn
    have hsub : rankBefore D t h ⊆ rankBefore D t i := by
      intro j hj
      obtain ⟨hjD, hjh⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjD, lt_of_lt_of_le hjh (le_of_not_gt hn)⟩
    exact (not_lt.mpr (Finset.card_le_card hsub)) hc

theorem late_rank_sum (m n : ℕ) (hm : m ≤ n) :
    (∑ k ∈ Finset.range (n+1), eventBit (m < k)) = (n : ℝ) - (m : ℝ) := by
  have hc : (Finset.range (n+1)).filter (fun k => k < m+1) = Finset.range (m+1) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (Nat.succ_le_succ hm), h⟩⟩
  have he (k : ℕ) : eventBit (m < k) =
      (1 : ℝ) - (if k < m+1 then (1 : ℝ) else 0) := by
    by_cases hk : m < k
    · have hn : ¬ k < m+1 := not_lt.mpr (Nat.succ_le_of_lt hk)
      rw [eventBit_yes hk, ite_eq_right hn, sub_zero]
    · have hl : k < m+1 := Nat.lt_succ_of_le (le_of_not_gt hk)
      rw [eventBit_no hk, ite_eq_left hl, sub_self]
  simp only [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hc]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]
  ring

/-- The exact conditional probability of an outside vertex being later
    than the observer follows by inserting it at a uniform relative rank. -/
theorem rankSlice_late (G : Network V) (i h : V) (S : Finset V)
    (hh : h ∉ starSet G i) (hs : S ⊆ starSet G i) :
    (((starSet G i).card : ℝ) + 1) *
      rankSlice G i S (fun t => eventBit ((t i).val < (t h).val)) =
      (((starSet G i).card : ℝ) - (S.card : ℝ)) * identityChance G i S := by
  let D := starSet G i
  let F : Rank V → ℝ := fun t => if earlierSet G t i = S then 1 else 0
  let w : Rank V → ℝ := fun t => eventBit (S.card < (rankBefore D t h).card)
  have hF : UsesRelativeOrder D F :=
    identity_relative G i S D (star_self G i) (star_neighbors G i)
  have hw : RankInvariant D w := by
    intro e he t _
    have hfix : e h = h := he h hh
    unfold w
    rw [rankBefore_relabel_card D t h e he.mem_iff, hfix]
  have hm : ((D.card : ℝ) + 1) * rankMean w = (D.card : ℝ) - (S.card : ℝ) :=
    (rankMean_other D h hh (fun k => eventBit (S.card < k))).trans
      (late_rank_sum S.card D.card (Finset.card_le_card hs))
  have hfac : rankSlice G i S (fun t => eventBit ((t i).val < (t h).val)) =
      rankMean (fun t => F t * w t) := by
    unfold rankSlice
    apply rankMean_congr
    intro t _
    by_cases ht : earlierSet G t i = S
    · have hb : rankBefore D t i = S := (star_before G i t).trans ht
      have he : (t i).val < (t h).val ↔ S.card < (rankBefore D t h).card := by
        rw [rank_count_compare D t i h (star_self G i), hb]
      simp only [F, w, ite_eq_left ht, one_mul, eventBit_congr he]
    · simp only [F, ite_eq_right ht, zero_mul]
  change ((D.card : ℝ) + 1) *
    rankSlice G i S (fun t => eventBit ((t i).val < (t h).val)) =
      ((D.card : ℝ) - (S.card : ℝ)) * rankMean F
  rw [hfac, rankMean_relative_independent D F w hF hw, mul_left_comm, hm, mul_comm]

/-- A covering by relabelings within a specified observation. Different
    input orders can use different relabelings from the finite family. -/
theorem rankSlice_relabel_cover (G : Network V) (i : V) (S J : Finset V)
    (e : V → V ≃ V) (P Q : Rank V → Prop)
    (h : ∀ t ∈ orders V, earlierSet G t i = S → P t →
      ∃ j ∈ J, earlierSet G (t ∘ e j) i = S ∧ Q (t ∘ e j)) :
    rankSlice G i S (fun t => eventBit (P t)) ≤
      (J.card : ℝ) * rankSlice G i S (fun t => eventBit (Q t)) := by
  let u : Rank V → ℝ := fun t => if earlierSet G t i = S then eventBit (P t) else 0
  let v : Rank V → ℝ := fun t => if earlierSet G t i = S then eventBit (Q t) else 0
  have hn (t : Rank V) : 0 ≤ v t := by
    unfold v
    split
    · exact eventBit_nonneg _
    · exact le_rfl
  have hs : rankMean (fun t => ∑ j ∈ J, v (t ∘ e j)) =
      (J.card : ℝ) * rankMean v := by
    rw [← rankMean_sum J (fun j t => v (t ∘ e j))]
    calc
      _ = ∑ _j ∈ J, rankMean v := by
        apply Finset.sum_congr rfl
        intro j _
        exact rankMean_relabel (e j) v
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  change rankMean u ≤ (J.card : ℝ) * rankMean v
  rw [← hs]
  apply rankMean_mono
  intro t ht
  have hnon (j : V) (_ : j ∈ J) : 0 ≤ v (t ∘ e j) := hn _
  by_cases ha : earlierSet G t i = S ∧ P t
  · obtain ⟨j, hj, hm, hq⟩ := h t ht ha.1 ha.2
    have hu : u t = 1 := by simp only [u, ite_eq_left ha.1, eventBit_yes ha.2]
    have hv : v (t ∘ e j) = 1 := by simp only [v, ite_eq_left hm, eventBit_yes hq]
    rw [hu, ← hv]
    exact Finset.single_le_sum (f := fun k => v (t ∘ e k)) hnon hj
  · have hz : u t = 0 := by
      by_cases hm : earlierSet G t i = S
      · have hp : ¬ P t := fun hp => ha ⟨hm, hp⟩
        simp only [u, ite_eq_left hm, eventBit_no hp]
      · exact ite_eq_right hm
    rw [hz]
    exact Finset.sum_nonneg hnon

/-- The shared parent is first among its own neighbors and the voter
    precedes the hub. This event permits a single shared-parent mistake. -/
def sharedOpening (G : Network V) (i h x : V) (t : Rank V) : Prop :=
  (t i).val < (t h).val ∧ (rankBefore (starSet G x) t x).card = 0

/-- Exchange the observed parent with the earliest vertex in its closed
    neighborhood. Both vertices being exchanged precede the voter.
    Consequently the exact earlier identities and the late hub persist. -/
theorem sharedOpening_bound (G : Network V) (i h x : V) (S : Finset V)
    (hh : h ∉ starSet G i) (hs : S ⊆ starSet G i) (hx : x ∈ S) :
    (((starSet G i).card : ℝ) - (S.card : ℝ)) * identityChance G i S ≤
      (((starSet G i).card : ℝ) + 1) * (((starSet G x).card : ℝ) *
        rankSlice G i S (fun t => eventBit (sharedOpening G i h x t))) := by
  rw [← rankSlice_late G i h S hh hs]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  let X := starSet G x
  refine rankSlice_relabel_cover G i S X (fun j => Equiv.swap x j)
    (fun t => (t i).val < (t h).val) (sharedOpening G i h x) ?_
  intro t _ hm hlate
  have hearly : x ∈ earlierSet G t i := by rw [hm]; exact hx
  have hxi := (earlier_mem.mp hearly).2
  have hxX : x ∈ X := star_self G x
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image X (fun k => (t k).val) ⟨x, hxX⟩
  have hjx := hmin x hxX
  have hji := lt_of_le_of_lt hjx hxi
  let e : V ≃ V := Equiv.swap x j
  have hex : e x = j := Equiv.swap_apply_left _ _
  have hfix (k : V) (hk : (t x).val < (t k).val) : e k = k := by
    have hkx : k ≠ x := by
      intro he
      subst k
      exact lt_irrefl _ hk
    have hkj : k ≠ j := by
      intro he
      subst k
      exact (not_lt.mpr hjx) hk
    exact Equiv.swap_apply_of_ne_of_ne hkx hkj
  refine ⟨j, hj, (earlier_swap_early G t i x j hxi hji).trans hm, ?_⟩
  change sharedOpening G i h x (t ∘ e)
  constructor
  · change (t (e i)).val < (t (e h)).val
    rw [hfix i hxi, hfix h (lt_trans hxi hlate)]
    exact hlate
  · apply (rankBefore_zero_iff X (t ∘ e) x).mpr
    intro k hk
    change (t (e x)).val ≤ (t (e k)).val
    rw [hex]
    exact hmin (e k) ((swap_member hxX hj k).mpr hk)

end SocialLearning


namespace SocialLearning

/-! Local graph hypotheses shared by the three voter decisions. `C` is
    the clique, `R` the parallel reporters, `x` the shared parent and `y`
    the private parent. The hub is not a neighbor of the voter. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

structure VoterSite (G : Network V) (i h x y : V) (C R : Finset V) : Prop where
  distinct : h ≠ i
  different : x ≠ y
  noHub : G.edge i h = false
  voterEdges : ∀ j, G.edge i j = true ↔ j = x ∨ j = y ∨ j ∈ C ∨ j ∈ R
  cliqueEdges : ∀ j ∈ C, ∀ k, G.edge j k = true ↔
    k = i ∨ k = h ∨ (k ∈ C ∧ k ≠ j)
  parallelEdges : ∀ j ∈ R, ∀ k, G.edge j k = true ↔ k = i ∨ k = h ∨ k = x
  independent : IndependentGroup G (insert h ({x,y} : Finset V))

structure PrivateParent (G : Network V) (i y : V) (L : Finset V) : Prop where
  leaves : PrivateLeaves G y L
  detached : ∀ j ∈ starSet G i, j ∉ L
  neighbors : ∀ j, G.edge y j = true → j = i ∨ j ∈ L

namespace VoterSite

variable {G : Network V} {i h x y : V} {C R : Finset V}

theorem xEdge (d : VoterSite G i h x y C R) : G.edge i x = true :=
  (d.voterEdges x).mpr (Or.inl rfl)

theorem yEdge (d : VoterSite G i h x y C R) : G.edge i y = true :=
  (d.voterEdges y).mpr (Or.inr (Or.inl rfl))

theorem hubOutside (d : VoterSite G i h x y C R) : h ∉ starSet G i := by
  simp [starSet, neighborSet, d.distinct, d.noHub]

theorem hubDistinct (d : VoterSite G i h x y C R) {j : V}
    (hj : G.edge i j = true) : h ≠ j := by
  intro he
  subst j
  rw [d.noHub] at hj
  cases hj

theorem parentEdge (d : VoterSite G i h x y C R) {j : V}
    (hj : j ∈ ({x,y} : Finset V)) : G.edge i j = true := by
  rcases Finset.mem_insert.mp hj with hj | hj
  · rw [hj]
    exact d.xEdge
  · rw [Finset.mem_singleton.mp hj]
    exact d.yEdge

theorem reporterEdges (d : VoterSite G i h x y C R) (j : V) (hj : j ∈ C ∪ R) :
    G.edge i j = true ∧ G.edge j h = true := by
  rcases Finset.mem_union.mp hj with hj | hj
  · exact ⟨(d.voterEdges j).mpr (Or.inr (Or.inr (Or.inl hj))),
      (d.cliqueEdges j hj h).mpr (Or.inr (Or.inl rfl))⟩
  · exact ⟨(d.voterEdges j).mpr (Or.inr (Or.inr (Or.inr hj))),
      (d.parallelEdges j hj h).mpr (Or.inr (Or.inl rfl))⟩

theorem voterOutside (d : VoterSite G i h x y C R) : i ∉ C ∪ R := by
  intro hi
  have he := (d.reporterEdges i hi).1
  rw [G.loopless] at he
  cases he

theorem parentOutside (d : VoterSite G i h x y C R) {j : V}
    (hj : j ∈ ({x,y} : Finset V)) : j ∉ C ∪ R := by
  intro hm
  have he := d.independent j (Finset.mem_insert.mpr (Or.inr hj)) h
    (Finset.mem_insert_self h _)
  rw [(d.reporterEdges j hm).2] at he
  cases he

theorem otherReporter (d : VoterSite G i h x y C R) {j : V}
    (he : G.edge i j = true) (hjx : j ≠ x) (hjy : j ≠ y) : j ∈ C ∪ R := by
  rcases (d.voterEdges j).mp he with h | h | h | h
  · exact False.elim (hjx h)
  · exact False.elim (hjy h)
  · exact Finset.mem_union.mpr (Or.inl h)
  · exact Finset.mem_union.mpr (Or.inr h)

theorem reporterCover (d : VoterSite G i h x y C R) (j : V) (hj : j ∈ C ∪ R)
    (k : V) (hk : G.edge j k = true) : k = i ∨ k = h ∨ G.edge i k = true := by
  rcases Finset.mem_union.mp hj with hj | hj
  · rcases (d.cliqueEdges j hj k).mp hk with h | h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (d.reporterEdges k (Finset.mem_union.mpr (Or.inl h))).1)
  · rcases (d.parallelEdges j hj k).mp hk with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · subst k
      exact Or.inr (Or.inr d.xEdge)

theorem twin (d : VoterSite G i h x y C R) : TwinClique G C := by
  constructor
  · intro j hj k hk hne
    exact (d.cliqueEdges j hj k).mpr (Or.inr (Or.inr ⟨hk, hne⟩))
  · intro j hj l hl k hk
    have hf : G.edge j k = true ↔ G.edge l k = true := by
      rw [d.cliqueEdges j hj k, d.cliqueEdges l hl k]
      simp [hk]
    cases he : G.edge j k <;> cases he' : G.edge l k <;> simp [he, he'] at hf ⊢

theorem parallelDegree (d : VoterSite G i h x y C R) (j : V) (hj : j ∈ R) :
    (neighborSet G j).card = 3 := by
  have hset : neighborSet G j = {i,h,x} := by
    ext k
    rw [neighbor_mem, d.parallelEdges j hj k]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hix : i ≠ x := by
    intro he
    have hh := d.xEdge
    rw [he, G.loopless] at hh
    cases hh
  have hih := Ne.symm d.distinct
  have hhx := d.hubDistinct d.xEdge
  rw [hset]
  simp [hih, hix, hhx]

theorem parallelCopy (d : VoterSite G i h x y C R)
    (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (L : Finset V) (hl : PrivateLeaves G x L)
    (hsize : 24 < (1-p) * ((1-leafRate p) * ((L.card : ℝ) + 1)))
    (j : V) (hj : j ∈ R) (b c : Bool) :
    replyProb (σ j) (onlyReport x c) b c = 1 := by
  have hed : G.edge j x = true := (d.parallelEdges j hj x).mpr (Or.inr (Or.inr rfl))
  exact degree_three_copy G p hp hp' σ he j x hed (d.parallelDegree j hj) L hl hsize b c

end VoterSite

/-- The shared parent has no earlier neighbor when it is minimum on
    its closed neighborhood. -/
theorem star_min_empty (G : Network V) (x : V) (t : Rank V)
    (hx : (rankBefore (starSet G x) t x).card = 0) (a : V → Bool) :
    reports G t a x = (fun _ => none) := by
  apply (reports_empty_iff G t a x).mpr
  intro j hj
  have hm := (rankBefore_zero_iff (starSet G x) t x).mp hx j
    (star_neighbors G x (neighbor_mem.mpr hj.1))
  exact (not_lt.mpr hm) hj.2

theorem star_min_before_neighbor (G : Network V) (x j : V) (t : Rank V)
    (ht : t ∈ orders V) (hx : (rankBefore (starSet G x) t x).card = 0)
    (hj : G.edge j x = true) : (t x).val < (t j).val := by
  have he : G.edge x j = true := (G.symm x j).trans hj
  have hm := (rankBefore_zero_iff (starSet G x) t x).mp hx j
    (star_neighbors G x (neighbor_mem.mpr he))
  apply lt_of_le_of_ne hm
  intro heq
  have h : x = j := (mem_orders_iff t).mp ht (Fin.ext heq)
  subst j
  rw [G.loopless] at he
  cases he

/-- On the specified timing event every earlier parallel reporter sees
    precisely the shared parent. -/
theorem opening_only_parent (G : Network V) (i h x y : V) (C R : Finset V)
    (d : VoterSite G i h x y C R) (t : Rank V) (ht : t ∈ orders V)
    (ho : sharedOpening G i h x t) (j : V) (hj : j ∈ R)
    (hji : (t j).val < (t i).val) (a : V → Bool) :
    reports G t a j = onlyReport x (a x) := by
  have hed : G.edge j x = true := (d.parallelEdges j hj x).mpr (Or.inr (Or.inr rfl))
  have hlt := star_min_before_neighbor G x j t ht ho.2 hed
  have hset : earlierSet G t j = {x} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      obtain ⟨he, hkj⟩ := earlier_mem.mp hk
      rcases (d.parallelEdges j hj k).mp he with he | he | he
      · subst k
        exact False.elim ((not_lt.mpr hji.le) hkj)
      · subst k
        exact False.elim ((not_lt.mpr (lt_trans hji ho.1).le) hkj)
      · exact he
    · intro he
      subst k
      exact earlier_mem.mpr ⟨hed, hlt⟩
  rw [reports_display, onlyReport, displayOn_eq_iff]
  refine ⟨hset, ?_⟩
  intro k hk
  rw [Finset.mem_singleton.mp hk]

/-- The clique members occurring in the voter's reports form a closed
    prefix whenever the hub is later than the voter. -/
theorem opening_clique_closed (G : Network V) (i h x y : V) (C R S : Finset V)
    (d : VoterSite G i h x y C R) (t : Rank V) (hm : earlierSet G t i = S)
    (hlate : (t i).val < (t h).val) : EarlierClosed G t (S ∩ C) := by
  intro j hj k hk
  obtain ⟨hjS, hjC⟩ := Finset.mem_inter.mp hj
  have hje : j ∈ earlierSet G t i := by rw [hm]; exact hjS
  obtain ⟨he, hkj⟩ := earlier_mem.mp hk
  have hki := lt_trans hkj (earlier_mem.mp hje).2
  rcases (d.cliqueEdges j hjC k).mp he with he | he | ⟨hkC, _⟩
  · subst k
    exact False.elim (lt_irrefl _ hki)
  · subst k
    exact False.elim ((not_lt.mpr hlate.le) hki)
  · refine Finset.mem_inter.mpr ⟨?_, hkC⟩
    rw [← hm]
    exact earlier_mem.mpr ⟨(d.reporterEdges k (Finset.mem_union.mpr (Or.inl hkC))).1, hki⟩

/-- Allow the empty prefix in the incorrect-state lower bound. -/
theorem clique_trace_wrong_lower (G : Network V) (C : Finset V) (hc : TwinClique G C)
    (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (c : Bool) (S : Finset V) (hsub : S ⊆ C)
    (t : Rank V) (ht : t ∈ orders V) (hcl : EarlierClosed G t S) :
    (1-p)*(1-p) ≤ traceWeight G p σ (!c) t S (fun _ => c) := by
  by_cases hn : S.Nonempty
  · exact (clique_trace G C hc p hp hp' σ he c S hsub hn t ht hcl).incorrect
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hz]
    simp only [traceWeight, Finset.prod_empty]
    have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
    have hq' : 1-p ≤ 1 := by linarith
    simpa only [one_mul] using mul_le_mul hq' hq' hq zero_le_one

/-- The shared parent and the clique prefix are disjoint closed sets.
    Their joint probability of the wrong color is at least `(1-p)^3`. -/
theorem opening_seed_lower (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i h x y : V) (C R S : Finset V) (d : VoterSite G i h x y C R)
    (c : Bool) (t : Rank V) (ht : t ∈ orders V) (hm : earlierSet G t i = S)
    (ho : sharedOpening G i h x t) :
    (1-p)^3 ≤ orderPattern G p σ (!c) ({x} ∪ (S ∩ C)) (fun _ => c) t := by
  let A := S ∩ C
  have hc : EarlierClosed G t A := opening_clique_closed G i h x y C R S d t hm ho.1
  have hx : EarlierClosed G t {x} := by
    intro j hj k hk
    have heq : j = x := Finset.mem_singleton.mp hj
    subst j
    exact False.elim ((reports_empty_iff G t (fun _ => c) x).mp
      (star_min_empty G x t ho.2 (fun _ => c)) k (earlier_mem.mp hk))
  have hdis : Disjoint ({x} : Finset V) A := by
    apply Finset.disjoint_left.mpr
    intro j hj hjA
    have heq : j = x := Finset.mem_singleton.mp hj
    subst j
    have hxC : x ∈ C := (Finset.mem_inter.mp hjA).2
    exact d.parentOutside (j := x) (by simp) (Finset.mem_union.mpr (Or.inl hxC))
  have htr : traceWeight G p σ (!c) t {x} (fun _ => c) = 1-p := by
    unfold traceWeight
    rw [Finset.prod_singleton]
    change policyMass p (!c) (σ x) (reports G t (fun _ => c) x) c = 1-p
    rw [star_min_empty G x t ho.2, empty_policy_mass G p hp σ he x (!c) c,
      bitMass_opposite]
  have hmul : traceWeight G p σ (!c) t ({x} ∪ A) (fun _ => c) =
      traceWeight G p σ (!c) t {x} (fun _ => c) *
      traceWeight G p σ (!c) t A (fun _ => c) := by
    unfold traceWeight
    exact Finset.prod_union hdis
  have hsub : A ⊆ C := fun _ hj => (Finset.mem_inter.mp hj).2
  have hlow := clique_trace_wrong_lower G C d.twin p hp hp' σ he c A hsub t ht hc
  change (1-p)^3 ≤ orderPattern G p σ (!c) ({x} ∪ A) (fun _ => c) t
  rw [orderPattern_closed G p σ (!c) ({x} ∪ A) (fun _ => c) t
    (closed_union G t {x} A hx hc), hmul, htr]
  calc
    _ = (1-p) * ((1-p)*(1-p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hp'.le)

/-- A relaxed pattern may omit the requirement that one parent be
    correct. Restoring it costs at most that parent's error probability. -/
theorem orderPattern_restore (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (t : Rank V) (y : V)
    (U : Finset V) (w : V → Bool) (S : Finset V) (z : V → Bool)
    (himp : ∀ a, orderMass G p σ s t a ≠ 0 → (∀ j ∈ U, a j = w j) →
      a y = s → ∀ j ∈ S, a j = z j) :
    orderPattern G p σ s U w t ≤ orderPattern G p σ s S z t +
      ∑ a, orderMass G p σ s t a * score (a y) (!s) := by
  unfold orderPattern
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : orderMass G p σ s t a = 0
  · simp only [ha, zero_mul, zero_add, le_refl]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (orderMass_nonneg G hp hp' σ s t a)
  by_cases hu : ∀ j ∈ U, a j = w j
  · have hone : patternWeight U w a = 1 := ite_eq_left hu
    rw [hone]
    by_cases hy : a y = s
    · have hs : patternWeight S z a = 1 := ite_eq_left (himp a ha hu hy)
      rw [hs]
      exact le_add_of_nonneg_right (score_bounds _ _).1
    · have he : score (a y) (!s) = 1 := by
        cases s <;> cases h : a y <;> simp [h, score] at hy ⊢
      rw [he]
      exact le_add_of_nonneg_left (patternWeight_bounds S z a).1
  · have hz : patternWeight U w a = 0 := ite_eq_right hu
    rw [hz]
    exact add_nonneg (patternWeight_bounds S z a).1 (score_bounds _ _).1

/-- Lower bound on the likelihood in the state matching the private
    parent. It is proved for the ordinary strategy profile itself. -/
theorem conflict_report_lower (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i h x y : V) (C R S : Finset V) (d : VoterSite G i h x y C R)
    (z : V → Bool) (c : Bool) (hzy : z y = !c)
    (hz : ∀ j ∈ S, j ≠ y → z j = c)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x c) b c = 1) :
    (1-p)^3 * rankSlice G i S (fun t => eventBit (sharedOpening G i h x t)) ≤
      reportWeight G p σ (!c) i (displayOn S z) +
      rankSlice G i S (fun t => ∑ a, orderMass G p σ (!c) t a * score (a y) (!(!c))) := by
  have hp0 : 0 ≤ p := by linarith
  rw [reportWeight_slice, ← rankSlice_scale, ← rankSlice_add]
  apply rankSlice_le_on
  intro t ht hm
  change (1-p)^3 * eventBit (sharedOpening G i h x t) ≤
    orderPattern G p σ (!c) S z t + ∑ a, orderMass G p σ (!c) t a * score (a y) (!(!c))
  by_cases ho : sharedOpening G i h x t
  · rw [eventBit_yes ho, mul_one]
    refine (opening_seed_lower G p hp hp' σ he i h x y C R S d c t ht hm ho).trans ?_
    refine orderPattern_restore G hp0 hp'.le σ (!c) t y ({x} ∪ (S ∩ C))
      (fun _ => c) S z ?_
    intro a ha hseed hay j hj
    by_cases hjy : j = y
    · subst j
      exact hay.trans hzy.symm
    rw [hz j hj hjy]
    have hxc : a x = c := hseed x (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self x)))
    by_cases hjx : j = x
    · subst j
      exact hxc
    by_cases hjC : j ∈ C
    · exact hseed j (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hj, hjC⟩)))
    have hje : j ∈ earlierSet G t i := by rw [hm]; exact hj
    obtain ⟨hed, hji⟩ := earlier_mem.mp hje
    have hjR : j ∈ R := by
      rcases Finset.mem_union.mp (d.otherReporter hed hjx hjy) with hu | hu
      · exact False.elim (hjC hu)
      · exact hu
    have hrep := opening_only_parent G i h x y C R d t ht ho j hjR hji a
    apply order_support_reply G p σ (!c) t a ha j c
    intro b
    rw [hrep, hxc]
    exact hcopy j hjR b
  · rw [eventBit_no ho, mul_zero]
    exact add_nonneg (orderPattern_nonneg G hp0 hp'.le σ (!c) S z t)
      (Finset.sum_nonneg (fun a _ => mul_nonneg (orderMass_nonneg G hp0 hp'.le σ (!c) t a)
        (score_bounds _ _).1))

/-- Cross-multiplied comparison of the two likelihoods. `I` is the
    identity probability, `F` the mass of the favorable orders, `A` the
    observed count, `D` and `X` the two closed-neighborhood sizes. -/
theorem conflict_gap_arithmetic {p A D X I F u v e r : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : 0 ≤ A) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hI : 0 < I) (htime : (D-A)*I ≤ (D+1)*(X*F))
    (hlower : (1-p)^3 * F ≤ v+e) (hu : A*u ≤ I*(D*r)) (he : A*e ≤ I*(D*r))
    (hnum : (D+1)*(X*(D*r)) < (1-p)^4*(A*(D-A))) : p*u < (1-p)*v := by
  have hq := sub_nonneg.mpr hp'
  by_contra hn
  have hbound : (1-p)^4 * (A*F) ≤ I*(D*r) := by
    calc
      _ = ((1-p)*A)*((1-p)^3*F) := by ring
      _ ≤ ((1-p)*A)*(v+e) := mul_le_mul_of_nonneg_left hlower (mul_nonneg hq hA)
      _ = A*((1-p)*v) + (1-p)*(A*e) := by ring
      _ ≤ A*(p*u) + (1-p)*(A*e) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_of_not_gt hn) hA) le_rfl
      _ = p*(A*u) + (1-p)*(A*e) := by ring
      _ ≤ p*(I*(D*r)) + (1-p)*(I*(D*r)) :=
        add_le_add (mul_le_mul_of_nonneg_left hu hp) (mul_le_mul_of_nonneg_left he hq)
      _ = _ := by ring
  apply (not_lt_of_ge ?_) (mul_lt_mul_of_pos_right hnum hI)
  calc
    _ = ((1-p)^4*A)*((D-A)*I) := by ring
    _ ≤ ((1-p)^4*A)*((D+1)*(X*F)) :=
      mul_le_mul_of_nonneg_left htime (mul_nonneg (pow_nonneg hq _) hA)
    _ = ((D+1)*X)*((1-p)^4*(A*F)) := by ring
    _ ≤ ((D+1)*X)*(I*(D*r)) := mul_le_mul_of_nonneg_left hbound
      (mul_nonneg (add_nonneg hD zero_le_one) hX)
    _ = _ := by ring

/-- A strict gap in social odds is sufficient for either private signal. -/
theorem strict_social_reply (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (i : V) (o : V → Option Bool) (c : Bool)
    (hgap : p * reportWeight G p σ (!c) i o < (1-p) * reportWeight G p σ c i o)
    (b : Bool) : replyProb (σ i) o b c = 1 := by
  have hp0 : 0 ≤ p := by linarith
  have hmax : bitMass p (!c) b ≤ p := by unfold bitMass; split <;> linarith
  have hmin : 1-p ≤ bitMass p c b := by unfold bitMass; split <;> linarith
  apply strict_reply G p σ he i o b c
  unfold informationMass
  calc
    _ ≤ reportWeight G p σ (!c) i o * p :=
      mul_le_mul_of_nonneg_left hmax (reportWeight_nonneg G hp0 hp' σ (!c) i o)
    _ < reportWeight G p σ c i o * (1-p) := by
      rw [mul_comm _ p, mul_comm _ (1-p)]
      exact hgap
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (reportWeight_nonneg G hp0 hp' σ c i o)

/-- Third voter decision in exact finite form. The shared parent and
    the reporters choose `c`, the private parent chooses the other color.
    A sufficiently large private family makes the latter decisive even
    when the voter's own signal favors `c`. No good-set assumption is
    necessary for this decision. -/
theorem strict_conflict (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h x y : V) (C R S L : Finset V)
    (d : VoterSite G i h x y C R) (dy : PrivateParent G i y L)
    (hs : (matchingOrders G i S).Nonempty) (hx : x ∈ S) (hy : y ∈ S)
    (z : V → Bool) (c : Bool) (hzy : z y = !c)
    (hz : ∀ j ∈ S, j ≠ y → z j = c)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x c) b c = 1)
    (hnum : (((starSet G i).card : ℝ)+1) * (((starSet G x).card : ℝ) *
      (((starSet G i).card : ℝ) * (1 / ((1-leafRate p) * ((L.card : ℝ)+1))))) <
      (1-p)^4 * ((S.card : ℝ) * (((starSet G i).card : ℝ) - (S.card : ℝ))))
    (b : Bool) : replyProb (σ i) (displayOn S z) b (!c) = 1 := by
  have hp0 : 0 ≤ p := by linarith
  have hsub := matching_subset_star G i S hs
  have ht := sharedOpening_bound G i h x S d.hubOutside hsub hx
  have hl := conflict_report_lower G p hp hp' σ he i h x y C R S d z c hzy hz hcopy
  have hu := wrong_parent_report_bound G p hp hp' σ he c i y S (starSet G i) L
    (star_self G i) (star_neighbors G i) hsub hy dy.detached dy.leaves dy.neighbors z hzy
  have herror := early_parent_error_slice G p hp hp' σ he (!c) i y S (starSet G i) L
    (star_self G i) (star_neighbors G i) hsub hy dy.detached dy.leaves dy.neighbors
  have hgap : p * reportWeight G p σ c i (displayOn S z) <
      (1-p) * reportWeight G p σ (!c) i (displayOn S z) :=
    conflict_gap_arithmetic hp0 hp'.le (Nat.cast_nonneg S.card)
      (Nat.cast_nonneg (starSet G i).card) (Nat.cast_nonneg (starSet G x).card)
      (identityChance_positive G i S hs) ht hl hu herror hnum
  apply strict_social_reply G p hp hp'.le σ he i (displayOn S z) (!c) _ b
  rw [Bool.not_not]
  exact hgap

/-- A convenient uniform size test for observations away from the two
    ends of the voter's rank range. -/
theorem conflict_size_arithmetic {p D A X Y : ℝ}
    (hD : 0 ≤ D) (hA : 0 < A) (hX : 0 ≤ X) (hY : 0 < Y)
    (ha : D ≤ 8*A) (hb : D+1 ≤ 8*(D-A)) (hsize : 64*X < (1-p)^4*Y) :
    (D+1)*(X*(D*(1/Y))) < (1-p)^4*(A*(D-A)) := by
  have hda : 0 < D-A := positive_of_covered
    (add_pos_of_nonneg_of_pos hD zero_lt_one) (show (0 : ℝ) ≤ 8 by linarith) hb
  have hi : 0 ≤ 1/Y := div_nonneg zero_le_one hY.le
  have h1 := mul_le_mul_of_nonneg_right ha hi
  have h2 := mul_le_mul_of_nonneg_left h1 hX
  calc
    _ ≤ (8*(D-A))*(X*((8*A)*(1/Y))) :=
      mul_le_mul hb h2 (mul_nonneg hX (mul_nonneg hD hi))
        (mul_nonneg (by linarith) hda.le)
    _ = (64*X/Y)*(A*(D-A)) := by ring
    _ < _ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hY).mpr hsize) (mul_pos hA hda)

/-- All the strategic premises of the third decision now follow from
    equilibrium, private leaves and the local graph description. -/
theorem strict_conflict_from_leaves (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ) (i h x y : V)
    (C R S L M : Finset V) (d : VoterSite G i h x y C R) (dy : PrivateParent G i y L)
    (dx : PrivateLeaves G x M) (hs : (matchingOrders G i S).Nonempty)
    (hx : x ∈ S) (hy : y ∈ S) (z : V → Bool) (c : Bool) (hzy : z y = !c)
    (hz : ∀ j ∈ S, j ≠ y → z j = c)
    (hshared : 24 < (1-p) * ((1-leafRate p) * ((M.card : ℝ) + 1)))
    (ha : ((starSet G i).card : ℝ) ≤ 8 * (S.card : ℝ))
    (hb : ((starSet G i).card : ℝ) + 1 ≤
      8 * (((starSet G i).card : ℝ) - (S.card : ℝ)))
    (hsize : 64 * ((starSet G x).card : ℝ) <
      (1-p)^4 * ((1-leafRate p) * ((L.card : ℝ) + 1))) (b : Bool) :
    replyProb (σ i) (displayOn S z) b (!c) = 1 := by
  have hcopy (j : V) (hj : j ∈ R) (u : Bool) :
      replyProb (σ j) (onlyReport x c) u c = 1 :=
    d.parallelCopy p hp hp'.le σ he M dx hshared j hj u c
  have hA : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
  have hY : 0 < (1-leafRate p) * ((L.card : ℝ) + 1) :=
    mul_pos (sub_pos.mpr (leafRate_bounds p hp hp'.le).2)
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  exact strict_conflict G p hp hp' σ he i h x y C R S L d dy hs hx hy z c hzy hz hcopy
    (conflict_size_arithmetic (Nat.cast_nonneg _) hA (Nat.cast_nonneg _) hY ha hb hsize) b

end SocialLearning


namespace SocialLearning

/-! Timing costs when the hub goes first. The calculations allow an
    invariant nonnegative or signed rank weight where appropriate. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem rankMean_weighted_other (D : Finset V) (i : V) (hi : i ∉ D)
    (w : Rank V → ℝ) (hw : RankInvariant (insert i D) w) (f : ℕ → ℝ) :
    ((D.card : ℝ)+1) * rankMean (fun t => w t * f (rankBefore D t i).card) =
      (∑ k ∈ Finset.range (D.card+1), f k) * rankMean w := by
  have he (t : Rank V) : rankBefore (insert i D) t i = rankBefore D t i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [rankBefore]
    · simp [rankBefore, hj]
  have hc : (insert i D).card = D.card+1 := by simp [hi]
  have hswap (j : V) (hj : j ∈ insert i D) (t : Rank V) (ht : t ∈ orders V) :
      w (t ∘ Equiv.swap i j) = w t :=
    hw _ (swap_fixes_outside (Finset.mem_insert_self i D) hj) t ht
  simpa only [he, hc, Nat.cast_add, Nat.cast_one] using
    rankMean_weighted_position (insert i D) i (Finset.mem_insert_self i D) w hswap f

/-- Average over the possible identities of one marked earlier neighbor.
    Conditional on seeing `k` members of `D`, each member contributes
    the fraction `k / D.card`. -/
theorem rankMean_weighted_marked (D : Finset V) (i x : V) (hi : i ∉ D) (hx : x ∈ D)
    (w : Rank V → ℝ) (hw : RankInvariant (insert i D) w) (f : ℕ → ℝ) :
    (D.card : ℝ) * ((D.card : ℝ)+1) *
      rankMean (fun t => if (t x).val < (t i).val then
        w t * f (rankBefore D t i).card else 0) =
      (∑ k ∈ Finset.range (D.card+1), (k : ℝ) * f k) * rankMean w := by
  let F : V → Rank V → ℝ := fun j t => if (t j).val < (t i).val then
    w t * f (rankBefore D t i).card else 0
  have hs (j : V) (hj : j ∈ D) : rankMean (F j) = rankMean (F x) := by
    let e : V ≃ V := Equiv.swap x j
    have he : FixOutside D e := swap_fixes_outside hx hj
    have he' : FixOutside (insert i D) e := swap_fixes_outside
      (Finset.mem_insert.mpr (Or.inr hx)) (Finset.mem_insert.mpr (Or.inr hj))
    have hei : e i = i := he i hi
    have hex : e x = j := Equiv.swap_apply_left _ _
    rw [← rankMean_relabel e (F x)]
    apply rankMean_congr
    intro t ht
    have hc := rankBefore_relabel_card D t i e he.mem_iff
    rw [hei] at hc
    simp only [F, Function.comp_apply, hw e he' t ht, hei, hex, hc]
  have hsum (t : Rank V) : (∑ j ∈ D, F j t) =
      w t * (((rankBefore D t i).card : ℝ) * f (rankBefore D t i).card) := by
    unfold F
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_left_comm _ _ _
  change (D.card : ℝ) * ((D.card : ℝ)+1) * rankMean (F x) = _
  rw [mul_comm (D.card : ℝ) ((D.card : ℝ)+1), mul_assoc, rankMean_orbit D x F hs]
  simp only [hsum]
  exact rankMean_weighted_other D i hi w hw (fun k => (k : ℝ) * f k)

theorem twice_truncated_sum (K n : ℕ) :
    2 * (∑ k ∈ Finset.range n, if k ≤ K then (k : ℝ) else 0) ≤
      (K : ℝ) * ((K : ℝ)+1) := by
  have hsum (m : ℕ) : 2 * (∑ k ∈ Finset.range (m+1), (k : ℝ)) =
      (m : ℝ) * ((m : ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  rw [← hsum K, ← Finset.sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  · intro k _ _
    exact Nat.cast_nonneg _

def pairRisk (R : Finset V) (i x : V) (K : ℕ) (t : Rank V) : ℝ :=
  if (t x).val < (t i).val ∧ (rankBefore R t i).card < K then 1 else 0

def pairBudget (g K : ℕ) : ℝ :=
  (K : ℝ) * ((K : ℝ)+1) / (2 * (((g : ℝ)+1) * (((g : ℝ)+1)+1)))

theorem pairRisk_nonneg (R : Finset V) (i x : V) (K : ℕ) (t : Rank V) :
    0 ≤ pairRisk R i x K t := by
  unfold pairRisk
  split <;> simp

/-- The exact triangular count gives the timing bound for an extra
    parent preceding the voter when fewer than `K` reporters do. -/
theorem weighted_pair_risk (R : Finset V) (i x : V) (K : ℕ)
    (hi : i ∉ R) (hx : x ∉ R) (hix : i ≠ x) (w : Rank V → ℝ)
    (hn : rankMean w = 1) (hw : RankInvariant (insert i (insert x R)) w) :
    rankMean (fun t => w t * pairRisk R i x K t) ≤ pairBudget R.card K := by
  let D := insert x R
  let f : ℕ → ℝ := fun k => if k ≤ K then 1 else 0
  have hiD : i ∉ D := by simp [D, hix, hi]
  have hxD : x ∈ D := Finset.mem_insert_self _ _
  have hD : D.card = R.card+1 := by simp [D, hx]
  have he (t : Rank V) :
      (if (t x).val < (t i).val then w t * f (rankBefore D t i).card else 0) =
        w t * pairRisk R i x K t := by
    by_cases hlt : (t x).val < (t i).val
    · have hset : rankBefore D t i = insert x (rankBefore R t i) := by
        ext j
        by_cases hj : j = x
        · subst j
          simp [rankBefore, D] <;> exact hlt
        · simp [rankBefore, D, hj]
      have hnot : x ∉ rankBefore R t i := fun hm => hx (Finset.mem_filter.mp hm).1
      have hc : (rankBefore D t i).card = (rankBefore R t i).card + 1 := by
        rw [hset]
        simp [hnot]
      have hiff : (rankBefore D t i).card ≤ K ↔ (rankBefore R t i).card < K := by
        rw [hc]
        exact ⟨Nat.lt_of_succ_le, Nat.succ_le_of_lt⟩
      simp only [f, pairRisk, hiff, hlt, true_and, ite_true]
    · simp [pairRisk, hlt]
  have hm := rankMean_weighted_marked D i x hiD hxD w hw f
  simp only [he, hD, Nat.cast_add, Nat.cast_one, hn, mul_one] at hm
  have hpos : 0 < (R.card : ℝ)+1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hd : 0 < 2 * (((R.card : ℝ)+1) * (((R.card : ℝ)+1)+1)) :=
    mul_pos (by linarith) (mul_pos hpos (add_pos hpos zero_lt_one))
  unfold pairBudget
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm, mul_assoc (2 : ℝ), hm]
  simpa [f, mul_ite] using twice_truncated_sum K (R.card+1+1)

theorem first_weight_invariant (T : Finset V) (h : V) (hh : h ∉ T) :
    RankInvariant T (positionWeight Finset.univ h 0) := by
  intro e he t _
  have hfix : e h = h := he h hh
  unfold positionWeight
  rw [rankBefore_relabel_card Finset.univ t h e (fun _ => by simp), hfix]

def voterRisk (C R : Finset V) (i x y : V) (K : ℕ) (t : Rank V) : ℝ :=
  (if (rankBefore C t i).card < 1 then 1 else 0) +
    pairRisk R i x K t + pairRisk R i y K t

def voterBudget (b g K : ℕ) : ℝ :=
  1 / ((b : ℝ)+1) + pairBudget g K + pairBudget g K

theorem voterRisk_nonneg (C R : Finset V) (i x y : V) (K : ℕ) (t : Rank V) :
    0 ≤ voterRisk C R i x y K t := by
  have hc : 0 ≤ (if (rankBefore C t i).card < 1 then (1 : ℝ) else 0) := by
    split <;> simp
  exact add_nonneg (add_nonneg hc (pairRisk_nonneg R i x K t)) (pairRisk_nonneg R i y K t)

theorem voterRisk_safe (C R : Finset V) (i x y : V) (K : ℕ) (t : Rank V)
    (hr : voterRisk C R i x y K t < 1) :
    (rankBefore C t i).Nonempty ∧
    ((t x).val < (t i).val ∨ (t y).val < (t i).val → K ≤ (rankBefore R t i).card) := by
  have hx := pairRisk_nonneg R i x K t
  have hy := pairRisk_nonneg R i y K t
  have hc : 0 ≤ (if (rankBefore C t i).card < 1 then (1 : ℝ) else 0) := by
    split <;> simp
  unfold voterRisk at hr
  constructor
  · apply Finset.card_pos.mp
    by_contra hn
    have hl : (rankBefore C t i).card < 1 := Nat.lt_succ_of_le (le_of_not_gt hn)
    rw [ite_eq_left hl] at hr
    linarith only [hr, hx, hy]
  · intro he
    by_contra hn
    have hlt := lt_of_not_ge hn
    rcases he with he | he
    · have h1 : pairRisk R i x K t = 1 := ite_eq_left ⟨he, hlt⟩
      linarith only [hr, h1, hc, hy]
    · have h1 : pairRisk R i y K t = 1 := ite_eq_left ⟨he, hlt⟩
      linarith only [hr, h1, hc, hx]

/-- The timing estimate is unchanged when the unrelated hub is required
    to be first overall. -/
theorem voter_first_risk (G : Network V) (i h x y : V) (C R : Finset V)
    (d : VoterSite G i h x y C R) (K : ℕ) :
    rankMean (fun t => positionWeight Finset.univ h 0 t * voterRisk C R i x y K t) ≤
      voterBudget C.card R.card K := by
  let w := positionWeight (Finset.univ : Finset V) h 0
  have hn : rankMean w = 1 := positionWeight_mean Finset.univ h (Finset.mem_univ _) 0
    (Finset.card_pos.mpr ⟨h, Finset.mem_univ _⟩)
  have hiC : i ∉ C := fun hi => d.voterOutside (Finset.mem_union.mpr (Or.inl hi))
  have hiR : i ∉ R := fun hi => d.voterOutside (Finset.mem_union.mpr (Or.inr hi))
  have hhC : h ∉ C := by
    intro hj
    exact (d.hubDistinct (d.reporterEdges h (Finset.mem_union.mpr (Or.inl hj))).1) rfl
  have hhR : h ∉ R := by
    intro hj
    exact (d.hubDistinct (d.reporterEdges h (Finset.mem_union.mpr (Or.inr hj))).1) rfl
  have hxR : x ∉ R := fun hx => d.parentOutside (j := x) (by simp)
    (Finset.mem_union.mpr (Or.inr hx))
  have hyR : y ∉ R := fun hy => d.parentOutside (j := y) (by simp)
    (Finset.mem_union.mpr (Or.inr hy))
  have hix : i ≠ x := by
    intro he
    have hh := d.xEdge
    rw [he, G.loopless] at hh
    cases hh
  have hiy : i ≠ y := by
    intro he
    have hh := d.yEdge
    rw [he, G.loopless] at hh
    cases hh
  have hci : RankInvariant (insert i C) w := first_weight_invariant _ h
    (by simp [d.distinct, hhC])
  have hxi : RankInvariant (insert i (insert x R)) w := first_weight_invariant _ h
    (by simp [d.distinct, d.hubDistinct d.xEdge, hhR])
  have hyi : RankInvariant (insert i (insert y R)) w := first_weight_invariant _ h
    (by simp [d.distinct, d.hubDistinct d.yEdge, hhR])
  have hc := rankMean_few_before C i hiC 1 w hn (fun j hj t ht =>
    hci _ (swap_fixes_outside (Finset.mem_insert_self i C) hj) t ht)
  rw [Nat.cast_one] at hc
  have hx := weighted_pair_risk R i x K hiR hxR hix w hn hxi
  have hy := weighted_pair_risk R i y K hiR hyR hiy w hn hyi
  change rankMean (fun t => w t * voterRisk C R i x y K t) ≤ _
  simp only [voterRisk, mul_add]
  rw [rankMean_add, rankMean_add]
  exact add_le_add (add_le_add hc hx) hy

end SocialLearning


namespace SocialLearning

/-! From local graph conditions to actions on the support of the
    forced-hub process. These rules are also applicable when the hub
    is not first, provided the initial clique reports have the stated
    color. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

structure SiteCover (G : Network V) (i h : V) (C R B T : Finset V) : Prop where
  hub : h ∈ T
  scope : ∀ j ∈ starSet G i, j ∈ T ∧ neighborSet G j ⊆ T
  selected : C ∪ R ⊆ B

def GoodAt (G : Network V) (p : ℝ) (σ : Profile V) (h : V) (B : Finset V)
    (η : ℝ) (t : Rank V) (j : V) : Prop :=
  rankSlice G j (earlierSet G t j) (jointPinLoss G p σ h B) ≤
    η * identityChance G j (earlierSet G t j)

def DecisionBudget (p η : ℝ) (T : Finset V) (K : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ 2 → (p * (1-p)^K + η) * (T.card : ℝ)^(m+1) < (1-p)^(m+1)

theorem DecisionBudget.basic {p η : ℝ} {T : Finset V} {K : ℕ}
    (d : DecisionBudget p η T K) (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) (hm : m ≤ 2) :
    η * (T.card : ℝ)^(m+1) < (1-p)^(m+1) := by
  have hq := sub_nonneg.mpr hp'
  have hle : η ≤ p * (1-p)^K + η :=
    le_add_of_nonneg_left (mul_nonneg hp (pow_nonneg hq K))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (pow_nonneg (Nat.cast_nonneg _) _))
    (d m hm)

theorem DecisionBudget.many {p η : ℝ} {T : Finset V} {K : ℕ}
    (d : DecisionBudget p η T K) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (m n : ℕ) (hm : m ≤ 2) (hn : K ≤ n) :
    (p * (1-p)^n + η) * (T.card : ℝ)^(m+1) < (1-p)^(m+1) := by
  have hq := sub_nonneg.mpr hp'
  have hq' : 1-p ≤ 1 := sub_le_self _ hp
  have hpow (k : ℕ) : (1-p)^k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_left hq' (pow_nonneg hq k)).trans
        (by simpa only [mul_one] using ih)
  have hmono : (1-p)^n ≤ (1-p)^K := by
    calc
      _ = (1-p)^K * (1-p)^(n-K) := by rw [← pow_add, Nat.add_sub_of_le hn]
      _ ≤ (1-p)^K * 1 := mul_le_mul_of_nonneg_left (hpow _) (pow_nonneg hq _)
      _ = _ := mul_one _
  have hle := add_le_add (mul_le_mul_of_nonneg_left hmono hp) (le_refl η)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (pow_nonneg (Nat.cast_nonneg _) _))
    (d m hm)

def visibleParents (S : Finset V) (x y : V) : Finset V := S ∩ ({x,y} : Finset V)

theorem visibleParents_card (S : Finset V) (x y : V) :
    (visibleParents S x y).card ≤ 2 := by
  have hs : visibleParents S x y ⊆ ({x,y} : Finset V) :=
    fun _ hj => (Finset.mem_inter.mp hj).2
  refine (Finset.card_le_card hs).trans ?_
  by_cases h : x = y <;> simp [h]

theorem SiteCover.view {G : Network V} {i h : V} {C R B T : Finset V}
    (e : SiteCover G i h C R B T) (j : V) (hj : j ∈ starSet G i)
    (hd : h ≠ j) (t : Rank V) (ht : t ∈ orders V)
    (ha : G.edge j h = true → h ∈ earlierSet G t j) :
    HubView G j h (earlierSet G t j) T := by
  exact ⟨(e.scope j hj).1, e.hub, hd, (e.scope j hj).2,
    ⟨t, matching_mem.mpr ⟨ht, rfl⟩⟩, ha⟩

/-- A uniform front-pattern certificate for both reporters and voters.
    Either, both or neither of the two parents can be visible. -/
theorem site_front_pattern (G : Network V) (i h x y : V) (C R B T S : Finset V)
    (d : VoterSite G i h x y C R) (e : SiteCover G i h C R B T)
    (z : V → Bool) (c : Bool) (hh : h ∈ S → z h = c)
    (hrest : ∀ j ∈ S, j ≠ h → j ∉ ({x,y} : Finset V) → j ∈ C ∪ R ∧ z j = c) :
    FrontPattern G h B S T (visibleParents S x y) z c := by
  have hsub : visibleParents S x y ⊆ ({x,y} : Finset V) :=
    fun _ hj => (Finset.mem_inter.mp hj).2
  have hsub' : insert h (visibleParents S x y) ⊆ insert h ({x,y} : Finset V) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hj | hj
    · exact Finset.mem_insert.mpr (Or.inl hj)
    · exact Finset.mem_insert.mpr (Or.inr (hsub hj))
  refine ⟨fun _ hj => (Finset.mem_inter.mp hj).1, ?_, hh, ?_, ?_, ?_⟩
  · intro hm
    have he := d.parentEdge (hsub hm)
    rw [d.noHub] at he
    cases he
  · intro j hj k hk
    exact d.independent j (hsub' hj) k (hsub' hk)
  · intro j hj
    exact (e.scope j (star_neighbors G i (neighbor_mem.mpr (d.parentEdge (hsub hj))))).2
  · intro j hj hjh hjp
    have hno : j ∉ ({x,y} : Finset V) := fun hmem => hjp (Finset.mem_inter.mpr ⟨hj, hmem⟩)
    obtain ⟨hjR, hc⟩ := hrest j hj hjh hno
    exact ⟨e.selected hjR, (d.reporterEdges j hjR).2, hc⟩

/-- With only the hub forced, every other vertex retains its original
    response at every observation. -/
theorem pin_alone_support_reply (G : Network V) (p : ℝ) (σ : Profile V)
    (s : Bool) (h : V) (u : Bool) (t : Rank V) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h ∅ u) s t a ≠ 0)
    (j : V) (hj : h ≠ j) (c : Bool)
    (hsure : ∀ b, replyProb (σ j) (reports G t a j) b c = 1) : a j = c := by
  have hpol : pinProfile σ h ∅ u j = σ j := by
    funext b o
    simp [pinProfile, Ne.symm hj]
  apply order_support_reply G p (pinProfile σ h ∅ u) s t a ha j c
  rw [hpol]
  exact hsure

/-- Propagate unanimous reports from the prefix before the hub to all
    reporters preceding the voter. A first counterexample would itself
    face a strict observed-hub decision. -/
theorem site_propagate (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h x y : V) (C R B T : Finset V)
    (d : VoterSite G i h x y C R) (e : SiteCover G i h C R B T)
    (η : ℝ) (hη : 0 ≤ η) (K : ℕ) (hsize : DecisionBudget p η T K)
    (s u c : Bool) (t : Rank V) (ht : t ∈ orders V) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h ∅ u) s t a ≠ 0)
    (hg : ∀ j ∈ C ∪ R, GoodAt G p σ h B η t j)
    (hhub : (t h).val < (t i).val → a h = c)
    (hseed : ∀ j ∈ C ∪ R, (t j).val < (t i).val → ¬ (t h).val < (t j).val → a j = c) :
    ∀ j ∈ C ∪ R, (t j).val < (t i).val → a j = c := by
  intro w hw hwi
  by_contra hbad
  let A := (C ∪ R).filter (fun j => (t j).val < (t i).val ∧ a j ≠ c)
  have hwA : w ∈ A := Finset.mem_filter.mpr ⟨hw, hwi, hbad⟩
  obtain ⟨j, hjA, hmin⟩ := Finset.exists_min_image A (fun k => (t k).val) ⟨w, hwA⟩
  obtain ⟨hj, hji, hjbad⟩ := Finset.mem_filter.mp hjA
  have hhj : (t h).val < (t j).val := by
    by_contra hn
    exact hjbad (hseed j hj hji hn)
  have hhc := hhub (lt_trans hhj hji)
  let S := earlierSet G t j
  have hhS : h ∈ S := earlier_mem.mpr ⟨(d.reporterEdges j hj).2, hhj⟩
  have hjedge := (d.reporterEdges j hj).1
  have hjh := d.hubDistinct hjedge
  have hv : HubView G j h S T := e.view j
    (star_neighbors G i (neighbor_mem.mpr hjedge)) hjh t ht (fun _ => hhS)
  have hrest (k : V) (hk : k ∈ S) (hkh : k ≠ h) (hkp : k ∉ ({x,y} : Finset V)) :
      k ∈ C ∪ R ∧ a k = c := by
    obtain ⟨hedge, hkj⟩ := earlier_mem.mp hk
    have hki := lt_trans hkj hji
    have hik : G.edge i k = true := by
      rcases d.reporterCover j hj k hedge with h | h | h
      · subst k
        exact False.elim (lt_irrefl _ hki)
      · exact False.elim (hkh h)
      · exact h
    have hkx : k ≠ x := fun h => hkp (Finset.mem_insert.mpr (Or.inl h))
    have hky : k ≠ y := fun h => hkp (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_singleton.mpr h)))
    have hkR := d.otherReporter hik hkx hky
    refine ⟨hkR, ?_⟩
    by_contra hn
    have hkA : k ∈ A := Finset.mem_filter.mpr ⟨hkR, hki, hn⟩
    exact (not_lt.mpr (hmin k hkA)) hkj
  have hf := site_front_pattern G i h x y C R B T S d e a c (fun _ => hhc) hrest
  have hp0 : 0 ≤ p := by linarith
  apply hjbad
  apply pin_alone_support_reply G p σ s h u t a ha j hjh c
  intro b
  rw [reports_display]
  exact strict_observed_hub G p hp hp' σ he j h B S T (visibleParents S x y)
    a c hv hf hhS η hη (hg j hj)
    (hsize.basic hp0 hp' _ (visibleParents_card S x y)) b

/-- Combine the first two voter decisions. The timing condition is
    needed only when a parent has arrived, and the shared parent's color
    matters only when it is visible. -/
theorem site_voter_reply (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h x y : V) (C R B T : Finset V)
    (d : VoterSite G i h x y C R) (e : SiteCover G i h C R B T)
    (η : ℝ) (hη : 0 ≤ η) (K : ℕ) (hsize : DecisionBudget p η T K)
    (c : Bool) (t : Rank V) (ht : t ∈ orders V) (a : V → Bool)
    (hg : GoodAt G p σ h B η t i)
    (hrep : ∀ j ∈ C ∪ R, (t j).val < (t i).val → a j = c)
    (hcl : (rankBefore C t i).Nonempty)
    (htime : (t x).val < (t i).val ∨ (t y).val < (t i).val →
      K ≤ (rankBefore R t i).card)
    (hxc : (t x).val < (t i).val → a x = !c)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x (!c)) b (!c) = 1)
    (b : Bool) : replyProb (σ i) (reports G t a i) b c = 1 := by
  let S := earlierSet G t i
  have hp0 : 0 ≤ p := by linarith
  have hn : h ∉ S := by
    intro hm
    have h := (earlier_mem.mp hm).1
    rw [d.noHub] at h
    cases h
  have hv : HubView G i h S T := e.view i (star_self G i) d.distinct t ht (by
    intro hbad
    rw [d.noHub] at hbad
    cases hbad)
  have hrest (j : V) (hj : j ∈ S) (_ : j ≠ h) (hjp : j ∉ ({x,y} : Finset V)) :
      j ∈ C ∪ R ∧ a j = c := by
    have hjx : j ≠ x := fun h => hjp (Finset.mem_insert.mpr (Or.inl h))
    have hjy : j ≠ y := fun h => hjp (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_singleton.mpr h)))
    obtain ⟨hedge, hlt⟩ := earlier_mem.mp hj
    have hj' := d.otherReporter hedge hjx hjy
    exact ⟨hj', hrep j hj' hlt⟩
  by_cases hpar : (t x).val < (t i).val ∨ (t y).val < (t i).val
  · let Q := rankBefore R t i
    have hsub : Q ⊆ S := by
      intro j hj
      obtain ⟨hjR, hlt⟩ := Finset.mem_filter.mp hj
      exact earlier_mem.mpr ⟨(d.reporterEdges j (Finset.mem_union.mpr (Or.inr hjR))).1, hlt⟩
    have hmem (j : V) (hj : j ∈ Q) : j ∈ C ∪ R :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mp hj).1)
    have hd : ParallelReports G i h x B S Q a c := by
      refine ⟨d.xEdge, ?_, hsub, ?_, ?_, ?_, ?_⟩
      · intro hx
        exact hxc (earlier_mem.mp hx).2
      · intro j hj
        exact e.selected (hmem j hj)
      · exact fun hh => hn (hsub hh)
      · intro j hj
        exact hrep j (hmem j hj) (Finset.mem_filter.mp hj).2
      · intro j hj k hk
        rcases (d.parallelEdges j (Finset.mem_filter.mp hj).1 k).mp hk with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    have hf := site_front_pattern G i h x y C R B T S d e a c
      (fun hm => False.elim (hn hm)) hrest
    have hc (j : V) (hj : j ∈ Q) (u : Bool) := hcopy j (Finset.mem_filter.mp hj).1 u
    rw [reports_display]
    exact strict_many_reporters G p hp hp' σ he i h x B S T (visibleParents S x y) Q
      a c hv hf hd hc η hη hg
      (hsize.many hp0 hp' _ _ (visibleParents_card S x y) (htime hpar)) b
  · have hsub (j : V) (hj : j ∈ S) : j ∈ C ∪ R := by
      obtain ⟨hedge, hlt⟩ := earlier_mem.mp hj
      have hjx : j ≠ x := by
        intro heq
        subst j
        exact hpar (Or.inl hlt)
      have hjy : j ≠ y := by
        intro heq
        subst j
        exact hpar (Or.inr hlt)
      exact d.otherReporter hedge hjx hjy
    have hne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hcl
      obtain ⟨hjC, hji⟩ := Finset.mem_filter.mp hj
      exact ⟨j, earlier_mem.mpr
        ⟨(d.reporterEdges j (Finset.mem_union.mpr (Or.inl hjC))).1, hji⟩⟩
    have hreports : reports G t a i = displayOn S (fun _ => c) := by
      rw [reports_display, displayOn_eq_iff]
      refine ⟨rfl, ?_⟩
      intro j hj
      exact hrep j (hsub j hj) (earlier_mem.mp hj).2
    have hr (j : V) (hj : j ∈ S) : j ∈ B ∧ G.edge j h = true :=
      ⟨e.selected (hsub j hj), (d.reporterEdges j (hsub j hj)).2⟩
    have hcover (j : V) (hj : j ∈ S) (k : V) (hk : G.edge j k = true) :=
      d.reporterCover j (hsub j hj) k hk
    have hnum : η * (T.card : ℝ) < 1-p := by
      simpa using hsize.basic hp0 hp' 0 (by simp)
    rw [hreports]
    exact strict_only_reporters G p hp hp' σ he i h B S T c hv hne hn hr hcover
      η hη hg hnum b

/-- In the wrong-first-hub evaluation, a voter agrees with the hub on
    every supported path outside the three specified exceptional events. -/
theorem wrong_first_voter (G : Network V) (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (i h x y : V) (C R B T : Finset V)
    (d : VoterSite G i h x y C R) (e : SiteCover G i h C R B T)
    (η : ℝ) (hη : 0 ≤ η) (K : ℕ) (hsize : DecisionBudget p η T K)
    (c : Bool) (t : Rank V) (ht : t ∈ orders V)
    (hfirst : (rankBefore Finset.univ t h).card = 0) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h ∅ c) (!c) t a ≠ 0)
    (hg : ∀ j ∈ insert i (C ∪ R), GoodAt G p σ h B η t j)
    (hx : a x = !c) (hrisk : voterRisk C R i x y K t < 1)
    (hcopy : ∀ j ∈ R, ∀ b, replyProb (σ j) (onlyReport x (!c)) b (!c) = 1) :
    a i = c := by
  have hh := pinned_action G p σ h ∅ c (!c) t a ha h (Or.inl rfl)
  have hseed (j : V) (hj : j ∈ C ∪ R) (_ : (t j).val < (t i).val)
      (hn : ¬ (t h).val < (t j).val) : a j = c := by
    have hle := (rankBefore_zero_iff Finset.univ t h).mp hfirst j (Finset.mem_univ _)
    have hjh := d.hubDistinct (d.reporterEdges j hj).1
    have hlt := lt_of_le_of_ne hle (fun heq => hjh ((mem_orders_iff t).mp ht (Fin.ext heq)))
    exact False.elim (hn hlt)
  have hrep := site_propagate G p hp hp' σ he i h x y C R B T d e η hη K hsize
    (!c) c c t ht a ha (fun j hj => hg j (Finset.mem_insert.mpr (Or.inr hj)))
    (fun _ => hh) hseed
  obtain ⟨hcl, htime⟩ := voterRisk_safe C R i x y K t hrisk
  apply pin_alone_support_reply G p σ (!c) h c t a ha i d.distinct c
  exact site_voter_reply G p hp hp' σ he i h x y C R B T d e η hη K hsize c t ht a
    (hg i (Finset.mem_insert_self i _)) hrep hcl htime (fun _ => hx) hcopy

end SocialLearning


namespace SocialLearning

/-! Aggregate the wrong-first-hub evaluation. Shared-parent errors are
    charged once per distinct parent across the entire group. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem firstPinnedMean_add (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (h : V) (c : Bool) (u v : Rank V → (V → Bool) → ℝ) :
    firstPinnedMean G p σ s h c (fun t a => u t a + v t a) =
      firstPinnedMean G p σ s h c u + firstPinnedMean G p σ s h c v := by
  unfold firstPinnedMean
  simp only [mul_add]
  rw [playMean_add]

theorem firstPinnedMean_sum (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (h : V) (c : Bool) (A : Finset V) (f : V → Rank V → (V → Bool) → ℝ) :
    firstPinnedMean G p σ s h c (fun t a => ∑ j ∈ A, f j t a) =
      ∑ j ∈ A, firstPinnedMean G p σ s h c (f j) := by
  induction A using Finset.induction_on with
  | empty => simp [firstPinnedMean, playMean, rankMean]
  | @insert j A hj ih =>
    simp only [Finset.sum_insert hj]
    rw [firstPinnedMean_add, ih]

theorem firstPinnedMean_rank (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (h : V) (c : Bool) (f : Rank V → ℝ) :
    firstPinnedMean G p σ s h c (fun t _ => f t) =
      rankMean (fun t => positionWeight Finset.univ h 0 t * f t) := by
  exact playMean_ranks G p (pinProfile σ h ∅ c) s
    (fun t => positionWeight Finset.univ h 0 t * f t)

theorem firstPinnedMean_mono_support (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (h : V) (c : Bool)
    {u v : Rank V → (V → Bool) → ℝ}
    (huv : ∀ t ∈ orders V, (rankBefore Finset.univ t h).card = 0 → ∀ a,
      orderMass G p (pinProfile σ h ∅ c) s t a ≠ 0 → u t a ≤ v t a) :
    firstPinnedMean G p σ s h c u ≤ firstPinnedMean G p σ s h c v := by
  unfold firstPinnedMean playMean
  apply rankMean_mono
  intro t ht
  apply Finset.sum_le_sum
  intro a _
  by_cases hf : (rankBefore Finset.univ t h).card = 0
  · by_cases ha : orderMass G p (pinProfile σ h ∅ c) s t a = 0
    · simp only [ha, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (huv t ht hf a ha) (positionWeight_bounds _ h 0 t).1)
        (orderMass_nonneg G hp hp' (pinProfile σ h ∅ c) s t a)
  · simp only [positionWeight, ite_eq_right hf, mul_zero, zero_mul, le_refl]

/-- A pathwise union bound. The set `P` contains the distinct shared
    parents and `A` contains all voters and reporters being monitored. -/
theorem wrong_first_group_point (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (U P A B T : Finset V) (x y : V → V) (C R : V → Finset V)
    (ds : ∀ i ∈ U, VoterSite G i h (x i) (y i) (C i) (R i))
    (es : ∀ i ∈ U, SiteCover G i h (C i) (R i) B T)
    (hparents : ∀ i ∈ U, x i ∈ P)
    (hmon : ∀ i ∈ U, insert i (C i ∪ R i) ⊆ A)
    (η : ℝ) (hη : 0 ≤ η) (K : ℕ) (hsize : DecisionBudget p η T K) (c : Bool)
    (hcopy : ∀ i ∈ U, ∀ j ∈ R i, ∀ b,
      replyProb (σ j) (onlyReport (x i) (!c)) b (!c) = 1)
    (t : Rank V) (ht : t ∈ orders V) (hf : (rankBefore Finset.univ t h).card = 0)
    (a : V → Bool) (ha : orderMass G p (pinProfile σ h ∅ c) (!c) t a ≠ 0) :
    1 ≤ unanimous U a c +
      (anyBadIdentity G (jointPinLoss G p σ h B) η A t +
        (∑ j ∈ P, score (a j) c) + ∑ i ∈ U, voterRisk (C i) (R i) i (x i) (y i) K t) := by
  let W := jointPinLoss G p σ h B
  let F : V → ℝ := fun i => voterRisk (C i) (R i) i (x i) (y i) K t
  have hn := anyBadIdentity_nonneg G W η A t
  have hp0 (j : V) (_ : j ∈ P) : 0 ≤ score (a j) c := (score_bounds _ _).1
  have hf0 (i : V) (_ : i ∈ U) : 0 ≤ F i := voterRisk_nonneg _ _ _ _ _ _ _
  have hP := Finset.sum_nonneg hp0
  have hF := Finset.sum_nonneg hf0
  change 1 ≤ unanimous U a c +
    (anyBadIdentity G W η A t + (∑ j ∈ P, score (a j) c) + ∑ i ∈ U, F i)
  by_cases hall : ∀ i ∈ U, a i = c
  · have hu : unanimous U a c = 1 := ite_eq_left hall
    rw [hu]
    exact le_add_of_nonneg_right (add_nonneg (add_nonneg hn hP) hF)
  · have hu : unanimous U a c = 0 := ite_eq_right hall
    rw [hu, zero_add]
    by_contra hsmall
    have hlt := lt_of_not_ge hsmall
    have hgood : ∀ j ∈ A, GoodAt G p σ h B η t j := by
      intro j hj
      by_contra hbad
      have hnot : ¬ (∀ k ∈ A, rankSlice G k (earlierSet G t k) W ≤
          η * identityChance G k (earlierSet G t k)) := fun hh => hbad (hh j hj)
      have hone : anyBadIdentity G W η A t = 1 := ite_eq_right hnot
      linarith only [hone, hlt, hP, hF]
    apply hall
    intro i hi
    have hx : a (x i) = !c := by
      have hs := Finset.single_le_sum (f := fun j => score (a j) c) hp0 (hparents i hi)
      by_contra hne
      have hc : score (a (x i)) c = 1 := by
        cases c <;> cases hb : a (x i) <;> simp [hb, score] at hne ⊢
      linarith only [hc, hs, hn, hlt, hF]
    have hr : F i < 1 := by
      have hs := Finset.single_le_sum (f := F) hf0 hi
      linarith only [hs, hn, hP, hlt]
    exact wrong_first_voter G p hp hp' σ he i h (x i) (y i) (C i) (R i) B T
      (ds i hi) (es i hi) η hη K hsize c t ht hf a ha
      (fun j hj => hgood j (hmon i hi hj)) hx hr (hcopy i hi)

/-- The same union bound averaged under the actual conditional order
    and action law of the wrong-first-hub experiment. -/
theorem wrong_first_group_mean (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (U P A B T : Finset V) (x y : V → V) (C R : V → Finset V)
    (ds : ∀ i ∈ U, VoterSite G i h (x i) (y i) (C i) (R i))
    (es : ∀ i ∈ U, SiteCover G i h (C i) (R i) B T)
    (hparents : ∀ i ∈ U, x i ∈ P)
    (hmon : ∀ i ∈ U, insert i (C i ∪ R i) ⊆ A)
    (η : ℝ) (hη : 0 ≤ η) (K : ℕ) (hsize : DecisionBudget p η T K) (c : Bool)
    (hcopy : ∀ i ∈ U, ∀ j ∈ R i, ∀ b,
      replyProb (σ j) (onlyReport (x i) (!c)) b (!c) = 1) :
    1 ≤ firstPinnedMean G p σ (!c) h c (fun _ a => unanimous U a c) +
      (rankMean (fun t => positionWeight Finset.univ h 0 t *
        anyBadIdentity G (jointPinLoss G p σ h B) η A t) +
      (∑ j ∈ P, firstPinnedMean G p σ (!c) h c (fun _ a => score (a j) c)) +
      ∑ i ∈ U, rankMean (fun t => positionWeight Finset.univ h 0 t *
        voterRisk (C i) (R i) i (x i) (y i) K t)) := by
  let F : Rank V → ℝ := anyBadIdentity G (jointPinLoss G p σ h B) η A
  let H : V → Rank V → (V → Bool) → ℝ := fun j _ a => score (a j) c
  let D : V → Rank V → (V → Bool) → ℝ := fun i t _ =>
    voterRisk (C i) (R i) i (x i) (y i) K t
  calc
    1 = firstPinnedMean G p σ (!c) h c (fun _ _ => 1) :=
      (firstPinnedMean_one G p σ (!c) h c).symm
    _ ≤ firstPinnedMean G p σ (!c) h c (fun t a => unanimous U a c +
        (F t + (∑ j ∈ P, H j t a) + ∑ i ∈ U, D i t a)) := by
      apply firstPinnedMean_mono_support G (show 0 ≤ p by linarith) hp' σ (!c) h c
      intro t ht hf a ha
      exact wrong_first_group_point G p hp hp' σ he h U P A B T x y C R ds es hparents
        hmon η hη K hsize c hcopy t ht hf a ha
    _ = _ := by
      rw [firstPinnedMean_add, firstPinnedMean_add, firstPinnedMean_add,
        firstPinnedMean_rank G p σ (!c) h c F,
        firstPinnedMean_sum G p σ (!c) h c P H,
        firstPinnedMean_sum G p σ (!c) h c U D]
      have hD (i : V) : firstPinnedMean G p σ (!c) h c (D i) =
          rankMean (fun t => positionWeight Finset.univ h 0 t *
            voterRisk (C i) (R i) i (x i) (y i) K t) :=
        firstPinnedMean_rank G p σ (!c) h c (voterRisk (C i) (R i) i (x i) (y i) K)
      simp only [hD]
      rfl

/-- Explicit costs for exceptional observations and for a shared parent
    conditional on the rare wrong-first-hub event. -/
def identityBudget (p η : ℝ) (T A B N : Finset V) : ℝ :=
  ((T.card : ℝ) * ((A.card : ℝ) * (((B.card : ℝ)+1) *
    (2 * (1 / ((1-leafRate p) * ((N.card : ℝ)+1))))))) / η

def firstParentBudget (p : ℝ) (J : ℕ) (L : Finset V) : ℝ :=
  (J : ℝ) / ((L.card : ℝ)+1) +
    (Fintype.card V : ℝ) * (2 * leafRate p ^ J) / (1-p)

/-- Finite wrong-state lower estimate for arbitrary collections of the
    described voter sites. The parent and reporter sets need not all
    have equal sizes. The right side uses only graph sizes and the two
    numerical thresholds. -/
theorem wrong_first_group_bound (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (U P A B T N : Finset V) (x y : V → V) (C R L : V → Finset V)
    (ds : ∀ i ∈ U, VoterSite G i h (x i) (y i) (C i) (R i))
    (es : ∀ i ∈ U, SiteCover G i h (C i) (R i) B T)
    (hparents : ∀ i ∈ U, x i ∈ P)
    (hmon : ∀ i ∈ U, insert i (C i ∪ R i) ⊆ A)
    (hN : PrivateLeaves G h N) (hhT : h ∈ T)
    (hcover : ∀ j ∈ A, j ∈ T ∧ neighborSet G j ⊆ T)
    (hL : ∀ j ∈ P, PrivateLeaves G j (L j))
    (hout : ∀ j ∈ P, h ∉ insert j (L j))
    (hshared : ∀ j ∈ P, 24 < (1-p) * ((1-leafRate p) * (((L j).card : ℝ)+1)))
    (η : ℝ) (hη : 0 < η) (K J : ℕ) (hsize : DecisionBudget p η T K) (c : Bool) :
    1 ≤ firstPinnedMean G p σ (!c) h c (fun _ a => unanimous U a c) +
      (identityBudget p η T A B N + (∑ j ∈ P, firstParentBudget p J (L j)) +
        ∑ i ∈ U, voterBudget (C i).card (R i).card K) := by
  have hcopy (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ R i) (b : Bool) :
      replyProb (σ j) (onlyReport (x i) (!c)) b (!c) = 1 :=
    (ds i hi).parallelCopy p hp hp'.le σ he (L (x i))
      (hL (x i) (hparents i hi)) (hshared (x i) (hparents i hi)) j hj b (!c)
  have hmean := wrong_first_group_mean G p hp hp'.le σ he h U P A B T x y C R
    ds es hparents hmon η hη.le K hsize c hcopy
  have hid : rankMean (fun t => positionWeight Finset.univ h 0 t *
      anyBadIdentity G (jointPinLoss G p σ h B) η A t) ≤ identityBudget p η T A B N := by
    unfold identityBudget
    apply (le_div_iff₀ hη).mpr
    rw [mul_comm]
    exact first_pin_exception_bound G p hp hp'.le σ he h B A N T hN hhT hcover η hη.le
  have hbit : 0 < bitMass p (!c) c := by
    rw [bitMass_opposite]
    exact sub_pos.mpr hp'
  have hparent (j : V) (hj : j ∈ P) :
      firstPinnedMean G p σ (!c) h c (fun _ a => score (a j) c) ≤
        firstParentBudget p J (L j) := by
    have hb := firstPinned_parent_error G p hp hp'.le σ he (!c) h c hbit j
      (L j) (hL j hj) (hout j hj) J
    rw [bitMass_opposite] at hb
    simpa only [Bool.not_not, firstParentBudget] using hb
  have hrisk (i : V) (hi : i ∈ U) :
      rankMean (fun t => positionWeight Finset.univ h 0 t *
        voterRisk (C i) (R i) i (x i) (y i) K t) ≤ voterBudget (C i).card (R i).card K :=
    voter_first_risk G i h (x i) (y i) (C i) (R i) (ds i hi) K
  exact hmean.trans (add_le_add le_rfl
    (add_le_add (add_le_add hid (Finset.sum_le_sum hparent)) (Finset.sum_le_sum hrisk)))

/-- Transfer a finite wrong-first-hub estimate to the ordinary hidden
    permutation model, retaining the exact first-position factor. -/
theorem wrong_agreement_of_first_budget (G : Network V) (p : ℝ) (hp : 1 / 2 < p)
    (hp' : p ≤ 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (U : Finset V) (c : Bool) (d : ℝ)
    (hb : 1 ≤ firstPinnedMean G p σ (!c) h c (fun _ a => unanimous U a c) + d) :
    (1-p) * (1-d) ≤ (Fintype.card V : ℝ) *
      agreementMass (inducedLaw G p σ) U (!c) c := by
  have hu : 1-d ≤ firstPinnedMean G p σ (!c) h c (fun _ a => unanimous U a c) := by
    linarith only [hb]
  have hl := firstPinnedMean_lower G p hp hp' σ he (!c) h c
    (fun _ a => unanimous U a c) (fun _ _ a => unanimous_nonneg U a c)
  rw [bitMass_opposite] at hl
  rw [agreement_playMean]
  exact (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp')).trans hl

end SocialLearning



namespace SocialLearning

/-! Conditional independence for the block construction. Fixing a global
    rank of the hub generally does not make the blocks independent. We
    instead bound a block at every possible relative rank of the hub in
    that block. Relabeling the block then permits its removal from an
    expectation involving all the other blocks. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem eventBit_le_one (P : Prop) : eventBit P ≤ 1 := by
  by_cases h : P
  · rw [eventBit_yes h]
  · rw [eventBit_no h]
    exact zero_le_one

theorem eventBit_and (P Q : Prop) : eventBit (P ∧ Q) = eventBit P * eventBit Q := by
  by_cases hp : P
  · rw [eventBit_yes hp, one_mul]
    exact eventBit_congr ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  · rw [eventBit_no hp, zero_mul]
    exact eventBit_no (fun h => hp h.1)

theorem FixOutside.enlarge {D W : Finset V} {e : V ≃ V}
    (he : FixOutside D e) (hsub : D ⊆ W) : FixOutside W e := by
  intro j hj
  exact he j (fun hm => hj (hsub hm))

theorem RankInvariant.restrict {D W : Finset V} {w : Rank V → ℝ}
    (hw : RankInvariant W w) (hsub : D ⊆ W) : RankInvariant D w := by
  intro e he t ht
  exact hw e (he.enlarge hsub) t ht

theorem RankInvariant.mul {D : Finset V} {u v : Rank V → ℝ}
    (hu : RankInvariant D u) (hv : RankInvariant D v) :
    RankInvariant D (fun t => u t * v t) := by
  intro e he t ht
  change u (t ∘ e) * v (t ∘ e) = u t * v t
  rw [hu e he t ht, hv e he t ht]

theorem rankBefore_insert_self (D : Finset V) (i : V) (t : Rank V) :
    rankBefore (insert i D) t i = rankBefore D t i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [rankBefore]
  · simp [rankBefore, hj]

theorem rankBefore_lt_card (D : Finset V) (i : V) (hi : i ∈ D) (t : Rank V) :
    (rankBefore D t i).card < D.card := by
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro j hj
    exact (Finset.mem_filter.mp hj).1
  · intro h
    exact lt_irrefl _ (Finset.mem_filter.mp (h hi)).2

theorem rankBefore_relative_eq (D : Finset V) (i : V) (hi : i ∈ D)
    {t u : Rank V} (h : SameRelative D t u) :
    rankBefore D t i = rankBefore D u i := by
  ext j
  by_cases hj : j ∈ D
  · simp only [rankBefore, Finset.mem_filter, h j hj i hi]
  · simp [rankBefore, hj]

theorem SameRelative.trans {D : Finset V} {t u v : Rank V}
    (ht : SameRelative D t u) (hu : SameRelative D u v) : SameRelative D t v := by
  intro i hi j hj
  exact (ht i hi j hj).trans (hu i hi j hj)

/-- The internal permutation and the insertion position of the hub
    determine the full relative order in the enlarged set. -/
theorem relative_insert_position (W : Finset V) (h : V) (hh : h ∉ W)
    (t u : Rank V) (ht : t ∈ orders V) (hu : u ∈ orders V)
    (hr : SameRelative W t u)
    (hk : (rankBefore (insert h W) t h).card = (rankBefore (insert h W) u h).card) :
    SameRelative (insert h W) t u := by
  rw [rankBefore_insert_self, rankBefore_insert_self] at hk
  have hleft (j : V) (hj : j ∈ W) :
      (t j).val < (t h).val ↔ (u j).val < (u h).val := by
    rw [rank_count_compare W t j h hj, rank_count_compare W u j h hj,
      rankBefore_relative_eq W j hj hr, hk]
  have hrev (v : Rank V) (hv : v ∈ orders V) (j : V) (hj : j ∈ W) :
      (v h).val < (v j).val ↔ ¬ (v j).val < (v h).val := by
    constructor
    · intro hl
      exact not_lt.mpr hl.le
    · intro hn
      apply lt_of_le_of_ne (le_of_not_gt hn)
      intro heq
      have he : h = j := (mem_orders_iff v).mp hv (Fin.ext heq)
      exact hh (he.symm ▸ hj)
  intro j hj l hl
  rcases Finset.mem_insert.mp hj with hj | hj
  · subst j
    rcases Finset.mem_insert.mp hl with hl | hl
    · subst l
      simp
    · rw [hrev t ht l hl, hrev u hu l hl, hleft l hl]
  · rcases Finset.mem_insert.mp hl with hl | hl
    · subst l
      exact hleft j hj
    · exact hr j hj l hl

/-- A function of the enlarged relative order can be represented by a
    function of the internal order on any one insertion position. -/
theorem relative_section_function (W : Finset V) (h : V) (hh : h ∉ W)
    (k : ℕ) (f : Rank V → ℝ) (hf : UsesRelativeOrder (insert h W) f) :
    ∃ g : Rank V → ℝ, UsesRelativeOrder W g ∧
      ∀ t ∈ orders V, (rankBefore (insert h W) t h).card = k → g t = f t := by
  classical
  let E (t : Rank V) : Set (Rank V) := {u | u ∈ orders V ∧
    (rankBefore (insert h W) u h).card = k ∧ SameRelative W u t}
  let value (A : Set (Rank V)) : ℝ := if ha : A.Nonempty then f ha.choose else 0
  refine ⟨fun t => value (E t), ?_, ?_⟩
  · intro t _ u _ htu
    apply congrArg value
    ext v
    change (v ∈ orders V ∧ (rankBefore (insert h W) v h).card = k ∧ SameRelative W v t) ↔
      (v ∈ orders V ∧ (rankBefore (insert h W) v h).card = k ∧ SameRelative W v u)
    constructor
    · rintro ⟨hv, hk, hvt⟩
      exact ⟨hv, hk, hvt.trans htu⟩
    · rintro ⟨hv, hk, hvu⟩
      exact ⟨hv, hk, hvu.trans (sameRelative_symm htu)⟩
  · intro t ht hk
    have hn : (E t).Nonempty := ⟨t, ht, hk, fun _ _ _ _ => Iff.rfl⟩
    have hs : hn.choose ∈ orders V ∧
        (rankBefore (insert h W) hn.choose h).card = k ∧ SameRelative W hn.choose t :=
      hn.choose_spec
    change value (E t) = f t
    unfold value
    rw [dite_eq_left hn]
    exact hf hn.choose hs.1 t ht (relative_insert_position W h hh hn.choose t
      hs.1 ht hs.2.2 (hs.2.1.trans hk.symm))

/-- The relative position of `h` is invariant under every permutation
    confined to the rest of the block. -/
theorem block_position_invariant (W : Finset V) (h : V) (hh : h ∉ W) (k : ℕ) :
    RankInvariant W (positionWeight (insert h W) h k) := by
  intro e he t _
  have hfix := he h hh
  have he' : FixOutside (insert h W) e := he.enlarge (by
    intro j hj
    exact Finset.mem_insert.mpr (Or.inr hj))
  unfold positionWeight
  rw [rankBefore_relabel_card (insert h W) t h e he'.mem_iff, hfix]

def slotMean (W : Finset V) (h : V) (k : ℕ) (f : Rank V → ℝ) : ℝ :=
  rankMean (fun t => positionWeight (insert h W) h k t * f t)

theorem slotMean_const (W : Finset V) (h : V) (k : ℕ)
    (hk : k < (insert h W).card) (r : ℝ) :
    slotMean W h k (fun _ => r) = r := by
  calc
    _ = rankMean (fun t => r * positionWeight (insert h W) h k t) := by
      apply rankMean_congr
      intro t _
      exact mul_comm _ _
    _ = _ := by
      rw [rankMean_scale, positionWeight_mean (insert h W) h
        (Finset.mem_insert_self h W) k hk, mul_one]

theorem slotMean_congr (W : Finset V) (h : V) (k : ℕ) {f g : Rank V → ℝ}
    (hfg : ∀ t ∈ orders V, f t = g t) : slotMean W h k f = slotMean W h k g := by
  apply rankMean_congr
  intro t ht
  rw [hfg t ht]

theorem slotMean_mono (W : Finset V) (h : V) (k : ℕ) {f g : Rank V → ℝ}
    (hfg : ∀ t ∈ orders V, f t ≤ g t) : slotMean W h k f ≤ slotMean W h k g := by
  apply rankMean_mono
  intro t ht
  exact mul_le_mul_of_nonneg_left (hfg t ht) (positionWeight_bounds _ h k t).1

theorem slotMean_nonneg (W : Finset V) (h : V) (k : ℕ) (f : Rank V → ℝ)
    (hf : ∀ t ∈ orders V, 0 ≤ f t) : 0 ≤ slotMean W h k f := by
  unfold slotMean rankMean
  apply mul_nonneg (order_scale_pos V).le
  exact Finset.sum_nonneg (fun t ht => mul_nonneg
    (positionWeight_bounds _ h k t).1 (hf t ht))

theorem slotMean_add (W : Finset V) (h : V) (k : ℕ) (f g : Rank V → ℝ) :
    slotMean W h k (fun t => f t + g t) = slotMean W h k f + slotMean W h k g := by
  unfold slotMean
  simp only [mul_add]
  exact rankMean_add _ _

theorem slotMean_sub (W : Finset V) (h : V) (k : ℕ) (f g : Rank V → ℝ) :
    slotMean W h k (fun t => f t - g t) = slotMean W h k f - slotMean W h k g := by
  simp only [slotMean, rankMean, mul_sub, Finset.sum_sub_distrib]

theorem slotMean_scale (W : Finset V) (h : V) (k : ℕ) (r : ℝ) (f : Rank V → ℝ) :
    slotMean W h k (fun t => r * f t) = r * slotMean W h k f := by
  unfold slotMean
  rw [← rankMean_scale]
  apply rankMean_congr
  intro t _
  exact mul_left_comm _ _ _

theorem slotMean_sum {ι : Type*} (W : Finset V) (h : V) (k : ℕ)
    (A : Finset ι) (f : ι → Rank V → ℝ) :
    slotMean W h k (fun t => ∑ i ∈ A, f i t) = ∑ i ∈ A, slotMean W h k (f i) := by
  unfold slotMean
  simp only [Finset.mul_sum]
  exact (rankMean_sum A (fun i t => positionWeight (insert h W) h k t * f i t)).symm

/-- Conditional product formula. The second factor need only be
    invariant under changing the labels inside the block. -/
theorem slotMean_factor (W : Finset V) (h : V) (hh : h ∉ W)
    (k : ℕ) (hk : k < (insert h W).card) (f w : Rank V → ℝ)
    (hf : UsesRelativeOrder (insert h W) f) (hw : RankInvariant W w) :
    slotMean W h k (fun t => f t * w t) = slotMean W h k f * slotMean W h k w := by
  obtain ⟨g, hg, hgf⟩ := relative_section_function W h hh k f hf
  have aux (v : Rank V → ℝ) (hv : RankInvariant W v) :
      slotMean W h k (fun t => f t * v t) = rankMean g * slotMean W h k v := by
    calc
      _ = rankMean (fun t => g t * (positionWeight (insert h W) h k t * v t)) := by
        apply rankMean_congr
        intro t ht
        by_cases hn : (rankBefore (insert h W) t h).card = k
        · rw [hgf t ht hn, mul_left_comm]
        · simp only [positionWeight, ite_eq_right hn, mul_zero, zero_mul]
      _ = _ := rankMean_relative_independent W g _ hg
        ((block_position_invariant W h hh k).mul hv)
  have hone := aux (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [mul_one, slotMean_const W h k hk] at hone
  rw [aux w hw, hone]

theorem slotMean_total (W : Finset V) (h : V) (f : Rank V → ℝ) :
    (∑ k ∈ Finset.range (insert h W).card, slotMean W h k f) =
      ((insert h W).card : ℝ) * rankMean f := by
  let D := insert h W
  unfold slotMean
  rw [rankMean_sum (Finset.range (insert h W).card)
    (fun k t => positionWeight (insert h W) h k t * f t), ← rankMean_scale]
  apply rankMean_congr
  intro t _
  have hm : (rankBefore D t h).card ∈ Finset.range D.card :=
    Finset.mem_range.mpr (rankBefore_lt_card D h (Finset.mem_insert_self h W) t)
  change (∑ k ∈ Finset.range D.card, positionWeight D h k t * f t) = (D.card : ℝ) * f t
  rw [Finset.sum_eq_single (rankBefore D t h).card]
  · simp [positionWeight]
  · intro j _ hj
    simp only [positionWeight, ite_eq_right (Ne.symm hj), mul_zero, zero_mul]
  · intro hn
    exact False.elim (hn hm)

/-- A uniform bound in every local position can be multiplied by any
    nonnegative external factor and then averaged over the global order. -/
theorem rankMean_remove_block (W : Finset V) (h : V) (hh : h ∉ W)
    (f w : Rank V → ℝ) (hf : UsesRelativeOrder (insert h W) f)
    (hw : RankInvariant W w) (hn : ∀ t ∈ orders V, 0 ≤ w t)
    (r : ℝ) (hb : ∀ k, k < (insert h W).card → slotMean W h k f ≤ r) :
    rankMean (fun t => f t * w t) ≤ r * rankMean w := by
  have hs : (∑ k ∈ Finset.range (insert h W).card,
      slotMean W h k (fun t => f t * w t)) ≤
      ∑ k ∈ Finset.range (insert h W).card, r * slotMean W h k w := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [slotMean_factor W h hh k hk' f w hf hw]
    exact mul_le_mul_of_nonneg_right (hb k hk') (slotMean_nonneg W h k w hn)
  rw [slotMean_total, ← Finset.mul_sum, slotMean_total, mul_left_comm r] at hs
  have hd : 0 < ((insert h W).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨h, Finset.mem_insert_self h W⟩)
  by_contra hbad
  exact (not_lt_of_ge hs) (mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hd)

end SocialLearning


namespace SocialLearning

/-! Independence of action paths across blocks after imposing the hub's
    action. A measure-preserving exchange of the block coordinates of
    two action vectors gives the required product formula. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def pasteActions (W : Finset V) (a b : V → Bool) : V → Bool :=
  fun j => if j ∈ W then a j else b j

def exchangeBlock (W : Finset V) :
    ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) where
  toFun z := (pasteActions W z.2 z.1, pasteActions W z.1 z.2)
  invFun z := (pasteActions W z.2 z.1, pasteActions W z.1 z.2)
  left_inv z := by
    obtain ⟨a,b⟩ := z
    apply Prod.ext <;> funext j <;> by_cases hj : j ∈ W <;> simp [pasteActions, hj]
  right_inv z := by
    obtain ⟨a,b⟩ := z
    apply Prod.ext <;> funext j <;> by_cases hj : j ∈ W <;> simp [pasteActions, hj]

theorem exchange_expectation (W : Finset V) (P Q u v : (V → Bool) → ℝ)
    (hQ : (∑ b, Q b) = 1)
    (hswap : ∀ a b, P a * Q b = P (pasteActions W b a) * Q (pasteActions W a b))
    (hu : ∀ a b, u (pasteActions W a b) = u a)
    (hv : ∀ a b, v (pasteActions W a b) = v b) :
    (∑ a, P a * (u a * v a)) = (∑ b, Q b * u b) * (∑ a, P a * v a) := by
  calc
    _ = ∑ z : (V → Bool) × (V → Bool), (P z.1 * (u z.1 * v z.1)) * Q z.2 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hQ, mul_one]
    _ = ∑ z : (V → Bool) × (V → Bool), (P z.1 * v z.1) * (Q z.2 * u z.2) := by
      refine Fintype.sum_equiv (exchangeBlock W) _ _ ?_
      rintro ⟨a,b⟩
      change (P a * (u a * v a)) * Q b =
        (P (pasteActions W b a) * v (pasteActions W b a)) *
          (Q (pasteActions W a b) * u (pasteActions W a b))
      rw [hu, hv]
      calc
        _ = (P a * Q b) * (u a * v a) := by ring
        _ = _ := by rw [hswap]; ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_comm _ _

structure HubBlock (G : Network V) (h : V) (W : Finset V) : Prop where
  away : h ∉ W
  closed : ∀ i ∈ W, ∀ j, G.edge i j = true → j = h ∨ j ∈ W

namespace HubBlock

variable {G : Network V} {h : V} {W : Finset V}

theorem complement (d : HubBlock G h W) :
    HubBlock G h (Finset.univ \ insert h W) := by
  constructor
  · simp
  · intro i hi j hij
    obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hi
    by_cases hj : j = h
    · exact Or.inl hj
    · right
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hm
      rcases Finset.mem_insert.mp hm with he | hw
      · exact hj he
      · have hji : G.edge j i = true := (G.symm j i).trans hij
        exact hnot (Finset.mem_insert.mpr (d.closed j hw i hji))

theorem inside_reports (d : HubBlock G h W) (t u : Rank V)
    (hr : SameRelative (insert h W) t u) (a b : V → Bool) (hab : a h = b h)
    (j : V) (hj : j ∈ W) :
    reports G t (pasteActions W a b) j = reports G u a j := by
  funext l
  by_cases hedge : G.edge j l = true
  · have hl := d.closed j hj l hedge
    have hmem : l ∈ insert h W := Finset.mem_insert.mpr hl
    have hj' : j ∈ insert h W := Finset.mem_insert.mpr (Or.inr hj)
    have heq : pasteActions W a b l = a l := by
      rcases hl with he | hm
      · subst l
        simp [pasteActions, d.away, hab]
      · exact ite_eq_left hm
    simp only [reports, hr l hmem j hj', heq]
  · simp [reports, hedge]

theorem outside_reports (d : HubBlock G h W) (t : Rank V) (a b : V → Bool)
    (j : V) (hj : j ∉ W) (hjh : j ≠ h) :
    reports G t (pasteActions W a b) j = reports G t b j := by
  funext l
  by_cases hedge : G.edge j l = true
  · have hl : l ∉ W := by
      intro hm
      have he : G.edge l j = true := (G.symm l j).trans hedge
      exact (d.closed l hm j he).elim hjh hj
    simp only [reports, pasteActions, ite_eq_right hl]
  · simp [reports, hedge]

/-- Exchange a block between two independent copies of the pinned
    process. The orders can differ outside the block and its hub. -/
theorem exchange_mass (d : HubBlock G h W) (p : ℝ) (σ : Profile V)
    (s c : Bool) (t u : Rank V) (hr : SameRelative (insert h W) t u)
    (a b : V → Bool) :
    orderMass G p (pinProfile σ h ∅ c) s t a * orderMass G p (pinProfile σ h ∅ c) s u b =
      orderMass G p (pinProfile σ h ∅ c) s t (pasteActions W b a) *
        orderMass G p (pinProfile σ h ∅ c) s u (pasteActions W a b) := by
  by_cases hab : a h = b h
  · unfold orderMass
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ W
    · have h1 := d.inside_reports t u hr b a hab.symm j hj
      have h2 := d.inside_reports u t (sameRelative_symm hr) a b hab j hj
      have ha : pasteActions W b a j = b j := ite_eq_left hj
      have hb : pasteActions W a b j = a j := ite_eq_left hj
      simp only [orderKernel, h1, h2, ha, hb]
      exact mul_comm _ _
    · by_cases hjh : j = h
      · subst j
        simp [orderKernel, policyMass_pin, pasteActions, d.away]
      · have h1 := d.outside_reports t b a j hj hjh
        have h2 := d.outside_reports u a b j hj hjh
        have ha : pasteActions W b a j = a j := ite_eq_right hj
        have hb : pasteActions W a b j = b j := ite_eq_right hj
        simp only [orderKernel, h1, h2, ha, hb]
  · by_cases ha : a h = c
    · have hb : b h ≠ c := fun he => hab (ha.trans he.symm)
      have hz : pasteActions W a b h ≠ c := by simpa [pasteActions, d.away] using hb
      rw [pin_order_zero G p σ h ∅ c s u b h (Or.inl rfl) hb,
        pin_order_zero G p σ h ∅ c s u (pasteActions W a b) h (Or.inl rfl) hz,
        mul_zero, mul_zero]
    · have hz : pasteActions W b a h ≠ c := by simpa [pasteActions, d.away] using ha
      rw [pin_order_zero G p σ h ∅ c s t a h (Or.inl rfl) ha,
        pin_order_zero G p σ h ∅ c s t (pasteActions W b a) h (Or.inl rfl) hz,
        zero_mul, zero_mul]

end HubBlock

def groupAt (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (U : Finset V) (c : Bool) (t : Rank V) : ℝ :=
  ∑ a, orderMass G p σ s t a * unanimous U a c

theorem groupAt_bounds (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (U : Finset V) (c : Bool) (t : Rank V) :
    0 ≤ groupAt G p σ s U c t ∧ groupAt G p σ s U c t ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (orderMass_nonneg G hp hp' σ s t a)
      (unanimous_nonneg U a c))
  · unfold groupAt
    rw [← orderMass_sum G p σ s t]
    apply Finset.sum_le_sum
    intro a _
    have hu : unanimous U a c ≤ 1 := by unfold unanimous; split <;> simp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (orderMass_nonneg G hp hp' σ s t a)

theorem groupAt_empty (G : Network V) (p : ℝ) (σ : Profile V) (s c : Bool) (t : Rank V) :
    groupAt G p σ s ∅ c t = 1 := by
  simp [groupAt, unanimous, orderMass_sum]

theorem groupAt_subset (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (U S : Finset V) (hs : S ⊆ U) (c : Bool) (t : Rank V) :
    groupAt G p σ s U c t ≤ groupAt G p σ s S c t := by
  unfold groupAt
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (orderMass_nonneg G hp hp' σ s t a)
  by_cases hu : ∀ j ∈ U, a j = c
  · have hv : ∀ j ∈ S, a j = c := fun j hj => hu j (hs hj)
    simp only [unanimous, ite_eq_left hu, ite_eq_left hv, le_refl]
  · rw [unanimous, ite_eq_right hu]
    exact unanimous_nonneg S a c

theorem unanimous_bit (S : Finset V) (a : V → Bool) (c : Bool) :
    unanimous S a c = eventBit (∀ j ∈ S, a j = c) := by
  by_cases h : ∀ j ∈ S, a j = c
  · rw [eventBit_yes h]
    exact ite_eq_left h
  · rw [eventBit_no h]
    exact ite_eq_right h

theorem unanimous_union (S T : Finset V) (a : V → Bool) (c : Bool) :
    unanimous (S ∪ T) a c = unanimous S a c * unanimous T a c := by
  have he : (∀ j ∈ S ∪ T, a j = c) ↔ (∀ j ∈ S, a j = c) ∧ (∀ j ∈ T, a j = c) := by
    constructor
    · intro h
      exact ⟨fun j hj => h j (Finset.mem_union.mpr (Or.inl hj)),
        fun j hj => h j (Finset.mem_union.mpr (Or.inr hj))⟩
    · intro h j hj
      exact (Finset.mem_union.mp hj).elim (h.1 j) (h.2 j)
  rw [unanimous_bit, unanimous_bit, unanimous_bit, eventBit_congr he, eventBit_and]

theorem unanimous_congr_on (S : Finset V) (a b : V → Bool) (c : Bool)
    (hab : ∀ j ∈ S, a j = b j) : unanimous S a c = unanimous S b c := by
  have he : (∀ j ∈ S, a j = c) ↔ ∀ j ∈ S, b j = c := by
    constructor
    · intro ha j hj
      rw [← hab j hj]
      exact ha j hj
    · intro hb j hj
      rw [hab j hj]
      exact hb j hj
  rw [unanimous_bit, unanimous_bit, eventBit_congr he]

/-- Joint unanimity in a block and anywhere outside it factors at a
    fixed order. The block factor may use another order with the same
    relative order on that block and its hub. -/
theorem HubBlock.group_factor {G : Network V} {h : V} {W : Finset V}
    (d : HubBlock G h W) (p : ℝ) (σ : Profile V) (s u c : Bool)
    (S T : Finset V) (hs : S ⊆ W) (ht : Disjoint T W)
    (t v : Rank V) (hr : SameRelative (insert h W) t v) :
    groupAt G p (pinProfile σ h ∅ u) s (S ∪ T) c t =
      groupAt G p (pinProfile σ h ∅ u) s S c v *
        groupAt G p (pinProfile σ h ∅ u) s T c t := by
  unfold groupAt
  simp only [unanimous_union]
  refine exchange_expectation W (orderMass G p (pinProfile σ h ∅ u) s t)
    (orderMass G p (pinProfile σ h ∅ u) s v) (fun a => unanimous S a c)
    (fun a => unanimous T a c) (orderMass_sum G p (pinProfile σ h ∅ u) s v)
    (d.exchange_mass p σ s u t v hr) ?_ ?_
  · intro a b
    apply unanimous_congr_on
    intro j hj
    exact ite_eq_left (hs hj)
  · intro a b
    apply unanimous_congr_on
    intro j hj
    exact ite_eq_right (fun hw => Finset.disjoint_left.mp ht hj hw)

theorem HubBlock.group_local {G : Network V} {h : V} {W : Finset V}
    (d : HubBlock G h W) (p : ℝ) (σ : Profile V) (s u c : Bool)
    (S : Finset V) (hs : S ⊆ W) :
    UsesRelativeOrder (insert h W) (groupAt G p (pinProfile σ h ∅ u) s S c) := by
  intro t _ v _ hr
  have he := d.group_factor p σ s u c S ∅ hs (by simp) t v hr
  simpa only [Finset.union_empty, groupAt_empty, mul_one] using he

theorem HubBlock.group_external {G : Network V} {h : V} {W : Finset V}
    (d : HubBlock G h W) (p : ℝ) (σ : Profile V) (s u c : Bool)
    (T : Finset V) (ht : Disjoint T W) (hhT : h ∉ T) :
    RankInvariant W (groupAt G p (pinProfile σ h ∅ u) s T c) := by
  have hsub : T ⊆ Finset.univ \ insert h W := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hm
    rcases Finset.mem_insert.mp hm with he | hw
    · subst j
      exact hhT hj
    · exact Finset.disjoint_left.mp ht hj hw
  have hloc := d.complement.group_local p σ s u c T hsub
  intro e he t hto
  have hte : t ∘ e ∈ orders V := (mem_orders_iff _).mpr
    (((mem_orders_iff t).mp hto).comp e.injective)
  apply hloc (t ∘ e) hte t hto
  have hfix (j : V) (hj : j ∈ insert h (Finset.univ \ insert h W)) : e j = j := by
    apply he
    rcases Finset.mem_insert.mp hj with hj | hj
    · subst j
      exact d.away
    · exact fun hw => (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert.mpr (Or.inr hw))
  intro j hj l hl
  simp only [Function.comp_apply, hfix j hj, hfix l hl]

/-- Remove one block from a joint unanimity event. The bound is uniform
    over the relative positions at which the hub may enter that block. -/
theorem HubBlock.remove {G : Network V} {h : V} {W : Finset V}
    (d : HubBlock G h W) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s u c : Bool) (S U : Finset V) (hs : S ⊆ W)
    (hsU : S ⊆ U) (hhU : h ∉ U) (r : ℝ)
    (hb : ∀ k, k < (insert h W).card →
      slotMean W h k (groupAt G p (pinProfile σ h ∅ u) s S c) ≤ r) :
    rankMean (groupAt G p (pinProfile σ h ∅ u) s U c) ≤
      r * rankMean (groupAt G p (pinProfile σ h ∅ u) s (U \ W) c) := by
  let T := U \ W
  have hT : Disjoint T W := by
    apply Finset.disjoint_left.mpr
    intro j hj hw
    exact (Finset.mem_sdiff.mp hj).2 hw
  have hhT : h ∉ T := fun hm => hhU (Finset.mem_sdiff.mp hm).1
  have hsub : S ∪ T ⊆ U := by
    intro j hj
    rcases Finset.mem_union.mp hj with hs' | ht'
    · exact hsU hs'
    · exact (Finset.mem_sdiff.mp ht').1
  let f := groupAt G p (pinProfile σ h ∅ u) s S c
  let w := groupAt G p (pinProfile σ h ∅ u) s T c
  calc
    _ ≤ rankMean (fun t => f t * w t) := by
      apply rankMean_mono
      intro t _
      have he := d.group_factor p σ s u c S T hs hT t t (fun _ _ _ _ => Iff.rfl)
      exact (groupAt_subset G hp hp' (pinProfile σ h ∅ u) s U (S ∪ T) hsub c t).trans
        (le_of_eq he)
    _ ≤ _ := rankMean_remove_block W h d.away f w (d.group_local p σ s u c S hs)
      (d.group_external p σ s u c T hT hhT)
      (fun t _ => (groupAt_bounds G hp hp' (pinProfile σ h ∅ u) s T c t).1) r hb

/-- Multiply block bounds without conditioning on the actual action
    chosen by the hub, and without assuming independence at a fixed
    global rank of the hub. `P` indexes disjoint blocks. -/
theorem pinned_blocks_bound (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (s u c : Bool) (W S : V → Finset V)
    (r : ℝ) (hr : 0 ≤ r) :
    ∀ P U : Finset V, h ∉ U →
      (∀ j ∈ P, HubBlock G h (W j) ∧ S j ⊆ W j ∧ S j ⊆ U ∧
        ∀ k, k < (insert h (W j)).card →
          slotMean (W j) h k (groupAt G p (pinProfile σ h ∅ u) s (S j) c) ≤ r) →
      (∀ j ∈ P, ∀ l ∈ P, j ≠ l → Disjoint (W j) (W l)) →
      rankMean (groupAt G p (pinProfile σ h ∅ u) s U c) ≤ r ^ P.card := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro U _ _ _
    rw [Finset.card_empty, pow_zero, ← rankMean_const (V := V) 1]
    apply rankMean_mono
    intro t _
    exact (groupAt_bounds G hp hp' (pinProfile σ h ∅ u) s U c t).2
  | @insert j P hj ih =>
    intro U hhU hsites hdis
    have hj' := Finset.mem_insert_self j P
    obtain ⟨d, hs, hsU, hb⟩ := hsites j hj'
    have hsub (l : V) (hl : l ∈ P) : l ∈ insert j P := Finset.mem_insert.mpr (Or.inr hl)
    have htail : rankMean (groupAt G p (pinProfile σ h ∅ u) s (U \ W j) c) ≤
        r ^ P.card := by
      apply ih
      · intro hm
        exact hhU (Finset.mem_sdiff.mp hm).1
      · intro l hl
        obtain ⟨dl, hsl, hlu, hbl⟩ := hsites l (hsub l hl)
        refine ⟨dl, hsl, ?_, hbl⟩
        intro i hi
        have hlj : l ≠ j := by
          intro heq
          subst l
          exact hj hl
        have hd := hdis l (hsub l hl) j hj' hlj
        exact Finset.mem_sdiff.mpr ⟨hlu hi, fun hw => Finset.disjoint_left.mp hd (hsl hi) hw⟩
      · intro a ha b hb' hab
        exact hdis a (hsub a ha) b (hsub b hb') hab
    rw [Finset.card_insert_of_notMem hj, pow_succ, mul_comm]
    exact (d.remove hp hp' σ s u c (S j) U hs hsU hhU r hb).trans
      (mul_le_mul_of_nonneg_left htail hr)

theorem pinned_agreement_blocks (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (h : V) (s u c : Bool) (W S : V → Finset V)
    (r : ℝ) (hr : 0 ≤ r) (P U : Finset V) (hhU : h ∉ U)
    (hsites : ∀ j ∈ P, HubBlock G h (W j) ∧ S j ⊆ W j ∧ S j ⊆ U ∧
      ∀ k, k < (insert h (W j)).card →
        slotMean (W j) h k (groupAt G p (pinProfile σ h ∅ u) s (S j) c) ≤ r)
    (hdis : ∀ j ∈ P, ∀ l ∈ P, j ≠ l → Disjoint (W j) (W l)) :
    agreementMass (inducedLaw G p (pinProfile σ h ∅ u)) U s c ≤ r ^ P.card := by
  rw [agreement_playMean]
  exact pinned_blocks_bound G hp hp' σ h s u c W S r hr P U hhU hsites hdis

end SocialLearning


namespace SocialLearning

/-! Timing estimates uniform in the local insertion position. In
    particular these estimates do not require a density, a conditional
    distribution on a null event, or an observed clock. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def FirstOn (D : Finset V) (i : V) (t : Rank V) : Prop :=
  (rankBefore D t i).card = 0

theorem firstOn_iff (D : Finset V) (i : V) (t : Rank V) :
    FirstOn D i t ↔ ∀ j ∈ D, (t i).val ≤ (t j).val :=
  rankBefore_zero_iff D t i

theorem firstOn_earlier (D : Finset V) (i : V) (t : Rank V)
    (hn : ¬ FirstOn (insert i D) i t) : ∃ j ∈ D, (t j).val < (t i).val := by
  by_contra h
  apply hn
  apply (firstOn_iff _ _ _).mpr
  intro j hj
  rcases Finset.mem_insert.mp hj with hj | hj
  · subst j
    exact le_rfl
  · exact le_of_not_gt (fun hlt => h ⟨j, hj, hlt⟩)

theorem firstOn_strict (D : Finset V) (i j : V) (t : Rank V) (ht : t ∈ orders V)
    (hf : FirstOn D i t) (hj : j ∈ D) (hne : i ≠ j) : (t i).val < (t j).val := by
  apply lt_of_le_of_ne ((firstOn_iff D i t).mp hf j hj)
  intro heq
  exact hne ((mem_orders_iff t).mp ht (Fin.ext heq))

theorem firstOn_position (D : Finset V) (i : V) (t : Rank V) :
    positionWeight D i 0 t = (D.card : ℝ) * eventBit (FirstOn D i t) := by
  by_cases hf : FirstOn D i t
  · rw [eventBit_yes hf]
    unfold FirstOn at hf
    simp only [positionWeight, ite_eq_left hf]
  · rw [eventBit_no hf]
    unfold FirstOn at hf
    simp only [positionWeight, ite_eq_right hf]

theorem fix_disjoint_card (D F : Finset V) (i : V) (e : V ≃ V) (he : FixOutside F e)
    (hi : i ∉ F) (hd : Disjoint D F) (t : Rank V) :
    (rankBefore D (t ∘ e) i).card = (rankBefore D t i).card := by
  have hmem (j : V) : e j ∈ D ↔ j ∈ D := by
    by_cases hj : j ∈ F
    · have hej := (he.mem_iff j).mpr hj
      exact iff_of_false (fun hm => Finset.disjoint_left.mp hd hm hej)
        (fun hm => Finset.disjoint_left.mp hd hm hj)
    · rw [he j hj]
  rw [rankBefore_relabel_card D t i e hmem, he i hi]

/-- An earliest-label event is independent of any weight invariant
    under permutations of those labels, even after fixing the hub slot. -/
theorem slotMean_first_mul (W : Finset V) (h : V) (hh : h ∉ W) (k : ℕ)
    (D : Finset V) (i : V) (hi : i ∈ D) (hsub : D ⊆ W)
    (v : Rank V → ℝ) (hv : RankInvariant D v) :
    (D.card : ℝ) * slotMean W h k (fun t => eventBit (FirstOn D i t) * v t) =
      slotMean W h k v := by
  let w := positionWeight (insert h W) h k
  have hw : RankInvariant D w := (block_position_invariant W h hh k).restrict hsub
  have hone := positionWeight_mean D i hi 0 (Finset.card_pos.mpr ⟨i, hi⟩)
  calc
    _ = rankMean (fun t => positionWeight D i 0 t * (w t * v t)) := by
      unfold slotMean
      rw [← rankMean_scale]
      apply rankMean_congr
      intro t _
      rw [firstOn_position]
      unfold w
      ring
    _ = rankMean (positionWeight D i 0) * rankMean (fun t => w t * v t) :=
      rankMean_relative_independent D _ _ (position_zero_local D i hi) (hw.mul hv)
    _ = _ := by rw [hone, one_mul]; rfl

theorem slotMean_first (W : Finset V) (h : V) (hh : h ∉ W) (k : ℕ)
    (hk : k < (insert h W).card) (D : Finset V) (i : V) (hi : i ∈ D) (hsub : D ⊆ W) :
    slotMean W h k (fun t => eventBit (FirstOn D i t)) = 1 / (D.card : ℝ) := by
  have hm := slotMean_first_mul W h hh k D i hi hsub (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [mul_one, slotMean_const W h k hk] at hm
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  apply (eq_div_iff (ne_of_gt hd)).mpr
  rw [mul_comm]
  exact hm

/-- A central band of relative positions. Leaving `H` positions free
    at each end is sufficient for the strict conflict decision below. -/
def InBand (D : Finset V) (i : V) (H : ℕ) (t : Rank V) : Prop :=
  H ≤ (rankBefore D t i).card ∧ (rankBefore D t i).card + H ≤ D.card

theorem central_rank_sum (n H : ℕ) (hsize : 6*H ≤ n) :
    2 * (n : ℝ) ≤ 3 * ∑ j ∈ Finset.range n, eventBit (H ≤ j ∧ j+H ≤ n) := by
  let S := (Finset.range (n-2*H)).image (fun j => j+H)
  have hsub : S ⊆ Finset.range n := by
    intro j hj
    obtain ⟨l, hl, hlj⟩ := Finset.mem_image.mp hj
    have hlt := Finset.mem_range.mp hl
    subst j
    exact Finset.mem_range.mpr (by omega)
  have hc : S.card = n-2*H := by
    unfold S
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : ℕ => j+H) from
      fun _ _ he => Nat.add_right_cancel he), Finset.card_range]
  have hs : (∑ j ∈ S, eventBit (H ≤ j ∧ j+H ≤ n)) = ((n-2*H : ℕ) : ℝ) := by
    calc
      _ = ∑ _j ∈ S, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨l, hl, hlj⟩ := Finset.mem_image.mp hj
        have hlt := Finset.mem_range.mp hl
        subst j
        exact eventBit_yes (by omega)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hc]
  have hle : (∑ j ∈ S, eventBit (H ≤ j ∧ j+H ≤ n)) ≤
      ∑ j ∈ Finset.range n, eventBit (H ≤ j ∧ j+H ≤ n) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j _ _
    exact eventBit_nonneg _
  rw [hs] at hle
  have hn : 2*n ≤ 3*(n-2*H) := by omega
  have hr : ((2*n : ℕ) : ℝ) ≤ ((3*(n-2*H) : ℕ) : ℝ) := Nat.cast_le.mpr hn
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hr
  linarith only [hr, hle]

theorem slotMean_band (W : Finset V) (h : V) (hh : h ∉ W) (k : ℕ)
    (hk : k < (insert h W).card) (D : Finset V) (i : V) (hi : i ∈ D)
    (hsub : D ⊆ W) (H : ℕ) (hsize : 6*H ≤ D.card) :
    2/3 ≤ slotMean W h k (fun t => eventBit (InBand D i H t)) := by
  let w := positionWeight (insert h W) h k
  have hw : RankInvariant D w := (block_position_invariant W h hh k).restrict hsub
  have hn : rankMean w = 1 := positionWeight_mean (insert h W) h (Finset.mem_insert_self h W) k hk
  have hs := rankMean_weighted_position D i hi w
    (fun j hj t ht => hw _ (swap_fixes_outside hi hj) t ht)
    (fun l => eventBit (H ≤ l ∧ l+H ≤ D.card))
  rw [hn, mul_one] at hs
  have he : (D.card : ℝ) * slotMean W h k (fun t => eventBit (InBand D i H t)) =
      ∑ l ∈ Finset.range D.card, eventBit (H ≤ l ∧ l+H ≤ D.card) := hs
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  have hb := central_rank_sum D.card H hsize
  by_contra hn'
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn') hd
  linarith only [he, hb, hlt]

/-- A central rank with respect to any subset of the closed
    neighborhood supplies both of the size inequalities used by the
    private-parent likelihood comparison. -/
theorem band_implies_conflict_counts (G : Network V) (i : V) (D : Finset V)
    (hsub : D ⊆ starSet G i) (H : ℕ) (hsize : (starSet G i).card + 1 ≤ 8*H)
    (t : Rank V) (hb : InBand D i H t) :
    ((starSet G i).card : ℝ) ≤ 8 * ((earlierSet G t i).card : ℝ) ∧
    ((starSet G i).card : ℝ) + 1 ≤ 8 * (((starSet G i).card : ℝ) -
      ((earlierSet G t i).card : ℝ)) := by
  let E := starSet G i
  have h1 : rankBefore D t i ⊆ rankBefore E t i := by
    intro j hj
    obtain ⟨hjD, hlt⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hsub hjD, hlt⟩
  have h2 : D \ rankBefore D t i ⊆ E \ rankBefore E t i := by
    intro j hj
    obtain ⟨hjD, hn⟩ := Finset.mem_sdiff.mp hj
    refine Finset.mem_sdiff.mpr ⟨hsub hjD, ?_⟩
    intro hm
    exact hn (Finset.mem_filter.mpr ⟨hjD, (Finset.mem_filter.mp hm).2⟩)
  have hD : rankBefore D t i ⊆ D := fun _ hj => (Finset.mem_filter.mp hj).1
  have hE : rankBefore E t i ⊆ E := fun _ hj => (Finset.mem_filter.mp hj).1
  have h3 := Finset.card_le_card h1
  have h4 := Finset.card_le_card h2
  rw [Finset.card_sdiff_of_subset hD, Finset.card_sdiff_of_subset hE] at h4
  have h5 := Finset.card_le_card hE
  change E.card + 1 ≤ 8*H at hsize
  obtain ⟨hlo, hhi⟩ := hb
  have ha : E.card ≤ 8*(rankBefore E t i).card := by omega
  have hc : E.card + 1 + 8*(rankBefore E t i).card ≤ 8*E.card := by omega
  have ha' : (E.card : ℝ) ≤ ((8*(rankBefore E t i).card : ℕ) : ℝ) := Nat.cast_le.mpr ha
  have hc' : ((E.card + 1 + 8*(rankBefore E t i).card : ℕ) : ℝ) ≤
      ((8*E.card : ℕ) : ℝ) := Nat.cast_le.mpr hc
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at ha' hc'
  have he : rankBefore E t i = earlierSet G t i := star_before G i t
  rw [he] at ha' hc'
  exact ⟨ha', by change (E.card : ℝ) + 1 ≤ 8 * ((E.card : ℝ) -
    ((earlierSet G t i).card : ℝ)); linarith only [hc']⟩

end SocialLearning


namespace SocialLearning

/-! The finite block of voter sites. All assumptions in this structure
    concern graph incidences, membership and disjointness. In particular
    they impose no conditions on the agents' behavior. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

structure LearningBlock (G : Network V) (h : V) (A B T : Finset V) where
  W : Finset V
  U : Finset V
  x : V
  X : Finset V
  y : V → V
  Y : V → Finset V
  C : V → Finset V
  R : V → Finset V
  region : HubBlock G h W
  nonempty : U.Nonempty
  voters : U ⊆ W
  sites : ∀ i ∈ U, VoterSite G i h x (y i) (C i) (R i)
  covers : ∀ i ∈ U, SiteCover G i h (C i) (R i) B T
  monitored : ∀ i ∈ U, insert i (C i ∪ R i) ⊆ A
  sharedLeaves : PrivateLeaves G x X
  sharedInside : insert x X ⊆ W
  privateParents : ∀ i ∈ U, PrivateParent G i (y i) (Y i)
  privateInside : ∀ i ∈ U, insert (y i) (Y i) ⊆ W
  privateDisjoint : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
    Disjoint (insert (y i) (Y i)) (insert (y j) (Y j))

namespace LearningBlock

variable {G : Network V} {h : V} {A B T : Finset V}
variable (d : LearningBlock G h A B T)

def family (i : V) : Finset V := insert (d.y i) (d.Y i)

def window (i : V) : Finset V := insert i (d.C i)

def guard (i : V) : Finset V := insert i (insert d.x (insert (d.y i) (d.R i)))

theorem star_inside (i : V) (hi : i ∈ d.U) : starSet G i ⊆ d.W := by
  intro j hj
  rcases Finset.mem_insert.mp hj with heq | hn
  · subst j
    exact d.voters hi
  · have he := neighbor_mem.mp hn
    rcases d.region.closed i (d.voters hi) j he with heq | hw
    · subst j
      rw [(d.sites i hi).noHub] at he
      cases he
    · exact hw

theorem window_star (i : V) (hi : i ∈ d.U) : d.window i ⊆ starSet G i := by
  intro j hj
  rcases Finset.mem_insert.mp hj with heq | hjC
  · subst j
    exact star_self G i
  · exact star_neighbors G i (neighbor_mem.mpr
      ((d.sites i hi).reporterEdges j (Finset.mem_union.mpr (Or.inl hjC))).1)

theorem guard_star (i : V) (hi : i ∈ d.U) : d.guard i ⊆ starSet G i := by
  intro j hj
  rcases Finset.mem_insert.mp hj with heq | hj
  · subst j
    exact star_self G i
  · apply star_neighbors G i
    apply neighbor_mem.mpr
    rcases Finset.mem_insert.mp hj with heq | hj
    · subst j
      exact (d.sites i hi).xEdge
    rcases Finset.mem_insert.mp hj with heq | hj
    · subst j
      exact (d.sites i hi).yEdge
    · exact ((d.sites i hi).reporterEdges j (Finset.mem_union.mpr (Or.inr hj))).1

theorem guard_inside (i : V) (hi : i ∈ d.U) : d.guard i ⊆ d.W :=
  fun _ hj => d.star_inside i hi (d.guard_star i hi hj)

theorem window_inside (i : V) (hi : i ∈ d.U) : d.window i ⊆ d.W :=
  fun _ hj => d.star_inside i hi (d.window_star i hi hj)

theorem voter_ne_parent (i : V) (hi : i ∈ d.U) : i ≠ d.x ∧ i ≠ d.y i := by
  constructor
  · intro he
    have hx := (d.sites i hi).xEdge
    rw [← he, G.loopless] at hx
    cases hx
  · intro he
    have hy := (d.sites i hi).yEdge
    rw [← he, G.loopless] at hy
    cases hy

theorem star_not_family (i : V) (hi : i ∈ d.U) (j : V)
    (hj : j ∈ starSet G i) (hne : j ≠ d.y i) : j ∉ d.family i := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hl
  · exact hne he
  · exact (d.privateParents i hi).detached j hj hl

theorem voter_not_family (i : V) (hi : i ∈ d.U) : i ∉ d.family i :=
  d.star_not_family i hi i (star_self G i) (d.voter_ne_parent i hi).2

theorem reporter_not_family (i : V) (hi : i ∈ d.U) (j : V)
    (hj : j ∈ d.C i ∪ d.R i) : j ∉ d.family i := by
  have v := d.sites i hi
  have he := (v.reporterEdges j hj).1
  apply d.star_not_family i hi j (star_neighbors G i (neighbor_mem.mpr he))
  intro heq
  subst j
  exact v.parentOutside (j := d.y i) (by simp) hj

theorem window_disjoint (i : V) (hi : i ∈ d.U) : Disjoint (d.window i) (d.family i) := by
  apply Finset.disjoint_left.mpr
  intro j hj
  rcases Finset.mem_insert.mp hj with he | hjC
  · subst j
    exact d.voter_not_family i hi
  · exact d.reporter_not_family i hi j (Finset.mem_union.mpr (Or.inl hjC))

theorem parallel_disjoint (i : V) (hi : i ∈ d.U) : Disjoint (d.R i) (d.family i) := by
  apply Finset.disjoint_left.mpr
  intro j hj
  exact d.reporter_not_family i hi j (Finset.mem_union.mpr (Or.inr hj))

theorem pair_disjoint (i : V) (hi : i ∈ d.U) : Disjoint ({i,d.x} : Finset V) (d.family i) := by
  apply Finset.disjoint_left.mpr
  intro j hj
  rcases Finset.mem_insert.mp hj with he | hx
  · subst j
    exact d.voter_not_family i hi
  · have he := Finset.mem_singleton.mp hx
    subst j
    exact d.star_not_family i hi d.x (star_neighbors G i
      (neighbor_mem.mpr (d.sites i hi).xEdge)) (d.sites i hi).different

theorem pair_inside (i : V) (hi : i ∈ d.U) : ({i,d.x} : Finset V) ⊆ d.W := by
  intro j hj
  rcases Finset.mem_insert.mp hj with he | hx
  · subst j
    exact d.voters hi
  · rw [Finset.mem_singleton.mp hx]
    exact d.sharedInside (Finset.mem_insert_self _ _)

theorem race_inside (i : V) (hi : i ∈ d.U) : insert i (d.family i) ⊆ d.W := by
  intro j hj
  rcases Finset.mem_insert.mp hj with he | hm
  · subst j
    exact d.voters hi
  · exact d.privateInside i hi hm

theorem family_hub_away (i : V) (hi : i ∈ d.U) : h ∉ d.family i :=
  fun hm => d.region.away (d.privateInside i hi hm)

/-- A late hub, or an announcement of the color opposite the state,
    permits a disruption by a voter arriving before both parents and
    all its parallel reporters. -/
def Late (c u : Bool) (i : V) (t : Rank V) : Prop :=
  u = !c ∨ 0 < (rankBefore (d.guard i) t h).card

def LateTime (c u : Bool) (i : V) (t : Rank V) : Prop :=
  FirstOn (d.guard i) i t ∧ d.Late c u i t ∧ (rankBefore (d.C i) t i).Nonempty

theorem late_invariant (c u : Bool) (i : V) (hi : i ∈ d.U) :
    RankInvariant (d.guard i) (fun t => eventBit (d.Late c u i t)) := by
  intro e he t _
  have hh : h ∉ d.guard i := fun hm => d.region.away (d.guard_inside i hi hm)
  change eventBit (d.Late c u i (t ∘ e)) = eventBit (d.Late c u i t)
  unfold Late
  rw [rankBefore_relabel_card (d.guard i) t h e he.mem_iff, he h hh]

theorem lateTime_mass (c u : Bool) (i : V) (hi : i ∈ d.U)
    (k : ℕ) (hk : k < (insert h d.W).card)
    (hl : 1/16 ≤ slotMean d.W h k (fun t => eventBit (d.Late c u i t))) :
    (1/16) / ((d.guard i).card : ℝ) - 1 / ((d.window i).card : ℝ) ≤
      slotMean d.W h k (fun t => eventBit (d.LateTime c u i t)) := by
  have hiG : i ∈ d.guard i := Finset.mem_insert_self _ _
  have hiC : i ∈ d.window i := Finset.mem_insert_self _ _
  have hd : 0 < ((d.guard i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiG⟩)
  let f : Rank V → ℝ := fun t => eventBit (FirstOn (d.guard i) i t) *
    eventBit (d.Late c u i t)
  have he := slotMean_first_mul d.W h d.region.away k (d.guard i) i hiG
    (d.guard_inside i hi) (fun t => eventBit (d.Late c u i t)) (d.late_invariant c u i hi)
  have hlow : (1/16) / ((d.guard i).card : ℝ) ≤ slotMean d.W h k f := by
    apply (div_le_iff₀ hd).mpr
    rw [mul_comm]
    exact hl.trans (le_of_eq he.symm)
  have hpoint (t : Rank V) : f t ≤ eventBit (d.LateTime c u i t) +
      eventBit (FirstOn (d.window i) i t) := by
    unfold f
    rw [← eventBit_and]
    by_cases hf : FirstOn (d.guard i) i t ∧ d.Late c u i t
    · rw [eventBit_yes hf]
      by_cases hc : (rankBefore (d.C i) t i).Nonempty
      · have htime : d.LateTime c u i t := ⟨hf.1, hf.2, hc⟩
        rw [eventBit_yes htime]
        exact le_add_of_nonneg_right (eventBit_nonneg _)
      · have hz := Finset.not_nonempty_iff_eq_empty.mp hc
        have hearly : FirstOn (d.window i) i t := by
          unfold FirstOn window
          rw [rankBefore_insert_self, hz, Finset.card_empty]
        rw [eventBit_yes hearly]
        exact le_add_of_nonneg_left (eventBit_nonneg _)
    · rw [eventBit_no hf]
      exact add_nonneg (eventBit_nonneg _) (eventBit_nonneg _)
  have hmean := slotMean_mono d.W h k (f := f)
    (g := fun t => eventBit (d.LateTime c u i t) + eventBit (FirstOn (d.window i) i t))
    (fun t _ => hpoint t)
  rw [slotMean_add, slotMean_first d.W h d.region.away k hk (d.window i) i hiC
    (d.window_inside i hi)] at hmean
  linarith only [hlow, hmean]

/-- In the other case a private parent can act first in its family.
    Eligibility is determined without distinguishing labels within that
    family. Requiring all the other private parents to lose their own
    races makes the resulting events disjoint across voters. -/
def Eligible (c u : Bool) (H : ℕ) (i : V) (t : Rank V) : Prop :=
  u = c ∧ FirstOn (d.R i) h t ∧
  ¬ FirstOn ({i,d.x} : Finset V) i t ∧
  ¬ FirstOn (insert i (d.family i)) i t ∧ InBand (d.window i) i H t ∧
  ∀ j ∈ d.U, j ≠ i → ¬ FirstOn (d.family j) (d.y j) t

def EarlyTime (c u : Bool) (H : ℕ) (i : V) (t : Rank V) : Prop :=
  FirstOn (d.family i) (d.y i) t ∧ d.Eligible c u H i t

theorem eligible_invariant (c u : Bool) (H : ℕ) (i : V) (hi : i ∈ d.U) :
    RankInvariant (d.family i) (fun t => eventBit (d.Eligible c u H i t)) := by
  intro e he t _
  have hiF := d.voter_not_family i hi
  have hhF := d.family_hub_away i hi
  have hR := fix_disjoint_card (d.R i) (d.family i) h e he hhF (d.parallel_disjoint i hi) t
  have hx := fix_disjoint_card ({i,d.x} : Finset V) (d.family i) i e he hiF
    (d.pair_disjoint i hi) t
  have hC := fix_disjoint_card (d.window i) (d.family i) i e he hiF (d.window_disjoint i hi) t
  have he' : FixOutside (insert i (d.family i)) e := he.enlarge (by
    intro j hj
    exact Finset.mem_insert.mpr (Or.inr hj))
  have hY := rankBefore_relabel_card (insert i (d.family i)) t i e he'.mem_iff
  rw [he i hiF] at hY
  have hother (j : V) (hj : j ∈ d.U) (hne : j ≠ i) :
      FirstOn (d.family j) (d.y j) (t ∘ e) ↔ FirstOn (d.family j) (d.y j) t := by
    have hd : Disjoint (d.family j) (d.family i) := d.privateDisjoint j hj i hi hne
    have hy : d.y j ∉ d.family i := fun hm => Finset.disjoint_left.mp hd
      (Finset.mem_insert_self _ _) hm
    unfold FirstOn
    rw [fix_disjoint_card (d.family j) (d.family i) (d.y j) e he hy hd t]
  have ha : (∀ j ∈ d.U, j ≠ i → ¬ FirstOn (d.family j) (d.y j) (t ∘ e)) ↔
      (∀ j ∈ d.U, j ≠ i → ¬ FirstOn (d.family j) (d.y j) t) := by
    constructor
    · intro h' j hj hne hf
      exact h' j hj hne ((hother j hj hne).mpr hf)
    · intro h' j hj hne hf
      exact h' j hj hne ((hother j hj hne).mp hf)
  apply eventBit_congr
  unfold Eligible
  rw [ha]
  simp only [FirstOn, InBand, hR, hx, hC, hY]

theorem earlyTime_disjoint (c u : Bool) (H : ℕ) (i j : V) (hj : j ∈ d.U)
    (hne : j ≠ i) (t : Rank V) (hiT : d.EarlyTime c u H i t) :
    ¬ d.EarlyTime c u H j t := by
  intro hjT
  obtain ⟨_, _, _, _, _, _, ho⟩ := hiT
  exact ho j hj hne hjT.1

theorem eligibility_point (c u : Bool) (H : ℕ) (i : V) (t : Rank V) :
    eventBit (InBand (d.window i) i H t) ≤
      eventBit (d.Eligible c u H i t) + eventBit (d.Late c u i t) +
      eventBit (FirstOn ({i,d.x} : Finset V) i t) +
      eventBit (FirstOn (insert i (d.family i)) i t) +
      ∑ j ∈ d.U, eventBit (FirstOn (d.family j) (d.y j) t) := by
  let z : V → ℝ := fun j => eventBit (FirstOn (d.family j) (d.y j) t)
  have hn (j : V) (_ : j ∈ d.U) : 0 ≤ z j := eventBit_nonneg _
  have hsum := Finset.sum_nonneg hn
  have he := eventBit_nonneg (d.Eligible c u H i t)
  have hl := eventBit_nonneg (d.Late c u i t)
  have hx := eventBit_nonneg (FirstOn ({i,d.x} : Finset V) i t)
  have hy := eventBit_nonneg (FirstOn (insert i (d.family i)) i t)
  change eventBit (InBand (d.window i) i H t) ≤
    eventBit (d.Eligible c u H i t) + eventBit (d.Late c u i t) +
    eventBit (FirstOn ({i,d.x} : Finset V) i t) +
    eventBit (FirstOn (insert i (d.family i)) i t) + ∑ j ∈ d.U, z j
  by_cases hb : InBand (d.window i) i H t
  · rw [eventBit_yes hb]
    by_contra hbad
    have hlt := lt_of_not_ge hbad
    have hnl : ¬ d.Late c u i t := by
      intro h'
      have hone := eventBit_yes h'
      linarith only [hone, he, hx, hy, hsum, hlt]
    have huc : u = c := by
      by_contra hne
      apply hnl
      left
      cases u <;> cases c <;> simp at hne ⊢
    have hR : FirstOn (d.R i) h t := by
      apply (firstOn_iff _ _ _).mpr
      intro j hj
      by_contra hn'
      have hjG : j ∈ d.guard i := by
        simp [guard, hj]
      have hmem : j ∈ rankBefore (d.guard i) t h :=
        Finset.mem_filter.mpr ⟨hjG, lt_of_not_ge hn'⟩
      exact hnl (Or.inr (Finset.card_pos.mpr ⟨j, hmem⟩))
    have hnx : ¬ FirstOn ({i,d.x} : Finset V) i t := by
      intro h'
      have hone := eventBit_yes h'
      linarith only [hone, he, hl, hy, hsum, hlt]
    have hny : ¬ FirstOn (insert i (d.family i)) i t := by
      intro h'
      have hone := eventBit_yes h'
      linarith only [hone, he, hl, hx, hsum, hlt]
    have hother (j : V) (hj : j ∈ d.U) (_ : j ≠ i) :
        ¬ FirstOn (d.family j) (d.y j) t := by
      intro hf
      have hone : z j = 1 := eventBit_yes hf
      have hsingle := Finset.single_le_sum (f := z) hn hj
      linarith only [hone, hsingle, he, hl, hx, hy, hlt]
    have hyes : d.Eligible c u H i t := ⟨huc, hR, hnx, hny, hb, hother⟩
    have hone := eventBit_yes hyes
    linarith only [hone, hl, hx, hy, hsum, hlt]
  · rw [eventBit_no hb]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg he hl) hx) hy) hsum

/-- Only the two small race probabilities below are charged in addition
    to the uniform central-band and two-way timing probabilities. -/
def RaceBudget (i : V) : ℝ :=
  1 / ((insert i (d.family i)).card : ℝ) +
    ∑ j ∈ d.U, 1 / ((d.family j).card : ℝ)

theorem eligible_mass (c u : Bool) (H : ℕ) (i : V) (hi : i ∈ d.U)
    (k : ℕ) (hk : k < (insert h d.W).card)
    (hl : slotMean d.W h k (fun t => eventBit (d.Late c u i t)) ≤ 1/16)
    (hband : 6*H ≤ (d.window i).card) (hbudget : d.RaceBudget i ≤ 1/24) :
    1/16 ≤ slotMean d.W h k (fun t => eventBit (d.Eligible c u H i t)) := by
  have hpoint := slotMean_mono d.W h k
    (f := fun t => eventBit (InBand (d.window i) i H t))
    (g := fun t => eventBit (d.Eligible c u H i t) + eventBit (d.Late c u i t) +
      eventBit (FirstOn ({i,d.x} : Finset V) i t) +
      eventBit (FirstOn (insert i (d.family i)) i t) +
      ∑ j ∈ d.U, eventBit (FirstOn (d.family j) (d.y j) t))
    (fun t _ => d.eligibility_point c u H i t)
  rw [slotMean_add, slotMean_add, slotMean_add, slotMean_add,
    slotMean_sum d.W h k d.U (fun j t => eventBit (FirstOn (d.family j) (d.y j) t))] at hpoint
  have hcenter := slotMean_band d.W h d.region.away k hk (d.window i) i
    (Finset.mem_insert_self _ _) (d.window_inside i hi) H hband
  have hpair := slotMean_first d.W h d.region.away k hk ({i,d.x} : Finset V) i
    (Finset.mem_insert_self _ _) (d.pair_inside i hi)
  have hcard : ({i,d.x} : Finset V).card = 2 := by simp [(d.voter_ne_parent i hi).1]
  rw [hcard] at hpair
  have htwo : ((2 : ℕ) : ℝ) = 2 := by simp
  rw [htwo] at hpair
  have hrace := slotMean_first d.W h d.region.away k hk (insert i (d.family i)) i
    (Finset.mem_insert_self _ _) (d.race_inside i hi)
  have hsum : (∑ j ∈ d.U, slotMean d.W h k
      (fun t => eventBit (FirstOn (d.family j) (d.y j) t))) =
      ∑ j ∈ d.U, 1 / ((d.family j).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact slotMean_first d.W h d.region.away k hk (d.family j) (d.y j)
      (Finset.mem_insert_self _ _) (d.privateInside j hj)
  unfold RaceBudget at hbudget
  linarith only [hcenter, hpoint, hl, hpair, hrace, hsum, hbudget]

theorem earlyTime_mass (c u : Bool) (H : ℕ) (i : V) (hi : i ∈ d.U)
    (k : ℕ) (hk : k < (insert h d.W).card)
    (hl : slotMean d.W h k (fun t => eventBit (d.Late c u i t)) ≤ 1/16)
    (hband : 6*H ≤ (d.window i).card) (hbudget : d.RaceBudget i ≤ 1/24) :
    (1/16) / ((d.family i).card : ℝ) ≤
      slotMean d.W h k (fun t => eventBit (d.EarlyTime c u H i t)) := by
  have hy : d.y i ∈ d.family i := Finset.mem_insert_self _ _
  have hcard : 0 < ((d.family i).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨d.y i, hy⟩)
  have hf := slotMean_first_mul d.W h d.region.away k (d.family i) (d.y i) hy
    (d.privateInside i hi) (fun t => eventBit (d.Eligible c u H i t))
    (d.eligible_invariant c u H i hi)
  have heq : (fun t => eventBit (d.EarlyTime c u H i t)) =
      (fun t => eventBit (FirstOn (d.family i) (d.y i) t) *
        eventBit (d.Eligible c u H i t)) := by
    funext t
    exact eventBit_and _ _
  rw [heq]
  apply (div_le_iff₀ hcard).mpr
  rw [mul_comm, hf]
  exact d.eligible_mass c u H i hi k hk hl hband hbudget

end LearningBlock

end SocialLearning


namespace SocialLearning

/-! Disruption of correct-state unanimity. The initial clique prefix is
    taken before both external neighbors, so its probability is controlled
    by the equilibrium clique lemma even when the hub is forced. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem clique_trace_any_lower (G : Network V) (C : Finset V) (hc : TwinClique G C)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ)
    (s c : Bool) (S : Finset V) (hsub : S ⊆ C) (t : Rank V) (ht : t ∈ orders V)
    (hcl : EarlierClosed G t S) :
    (1-p)^2 ≤ traceWeight G p σ s t S (fun _ => c) := by
  by_cases hn : S.Nonempty
  · have h := clique_trace G C hc p hp hp' σ he c S hsub hn t ht hcl
    by_cases hsc : s = c
    · subst s
      have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
      have hqp : 1-p ≤ p := by linarith
      rw [pow_two]
      exact (mul_le_mul hqp hqp hq (by linarith)).trans h.correct
    · have hsc' : s = !c := by cases s <;> cases c <;> simp at hsc ⊢
      rw [hsc', pow_two]
      exact h.incorrect
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hz]
    simp only [traceWeight, Finset.prod_empty, pow_two]
    have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
    have hq' : 1-p ≤ 1 := by linarith
    simpa only [one_mul] using mul_le_mul hq' hq' hq zero_le_one

/-- The fixed-order probability of a prescribed pattern can be bounded
    by a failure probability plus any nonnegative exceptional cost that
    covers all successful realizations of that pattern. -/
theorem pattern_disruption (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (s : Bool) (t : Rank V) (U S : Finset V) (c : Bool)
    (z : V → Bool) (f : (V → Bool) → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hdisrupt : ∀ a, orderMass G p σ s t a ≠ 0 → (∀ j ∈ S, a j = z j) →
      f a < 1 → ¬ (∀ j ∈ U, a j = c)) :
    orderPattern G p σ s S z t ≤ 1 - groupAt G p σ s U c t +
      ∑ a, orderMass G p σ s t a * f a := by
  have hsum : orderPattern G p σ s S z t + groupAt G p σ s U c t ≤
      1 + ∑ a, orderMass G p σ s t a * f a := by
    unfold orderPattern groupAt
    rw [← orderMass_sum G p σ s t, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : orderMass G p σ s t a = 0
    · simp [ha]
    have hu : unanimous U a c ≤ 1 := by unfold unanimous; split <;> simp
    have hpt : patternWeight S z a + unanimous U a c ≤ 1 + f a := by
      by_cases hz : ∀ j ∈ S, a j = z j
      · have hone : patternWeight S z a = 1 := ite_eq_left hz
        rw [hone]
        rcases lt_or_ge (f a) 1 with hsmall | hlarge
        · have hno := hdisrupt a ha hz hsmall
          have hzero : unanimous U a c = 0 := ite_eq_right hno
          rw [hzero]
          exact add_le_add le_rfl (hf a)
        · exact add_le_add le_rfl (hu.trans hlarge)
      · have hzero : patternWeight S z a = 0 := ite_eq_right hz
        rw [hzero, zero_add]
        exact hu.trans (le_add_of_nonneg_right (hf a))
    have hmul := mul_le_mul_of_nonneg_left hpt (orderMass_nonneg G hp hp' σ s t a)
    simpa only [mul_add, mul_one] using hmul
  linarith only [hsum]

namespace LearningBlock

variable {G : Network V} {h : V} {A B T : Finset V}
variable (d : LearningBlock G h A B T)

def seed (i : V) (t : Rank V) : Finset V :=
  (d.C i).filter (fun j => (t j).val < min (t i).val (t h).val)

theorem seed_closed (i : V) (hi : i ∈ d.U) (t : Rank V) :
    EarlierClosed G t (d.seed i t) := by
  apply closed_before_external G (d.C i) t (min (t i).val (t h).val)
  intro j hj l hl hedge
  rcases ((d.sites i hi).cliqueEdges j hj l).mp hedge with he | he | hc
  · subst l
    exact min_le_left _ _
  · subst l
    exact min_le_right _ _
  · exact False.elim (hl hc.1)

theorem seed_hub_away (i : V) (hi : i ∈ d.U) (t : Rank V) : h ∉ d.seed i t := by
  intro hm
  have hjC := (Finset.mem_filter.mp hm).1
  have he := ((d.sites i hi).reporterEdges h (Finset.mem_union.mpr (Or.inl hjC))).1
  rw [(d.sites i hi).noHub] at he
  cases he

theorem seed_parent_away (i : V) (hi : i ∈ d.U) (t : Rank V) : d.y i ∉ d.seed i t := by
  intro hm
  have hjC := (Finset.mem_filter.mp hm).1
  exact (d.sites i hi).parentOutside (j := d.y i) (by simp)
    (Finset.mem_union.mpr (Or.inl hjC))

theorem seed_lower (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (s u c : Bool) (i : V) (hi : i ∈ d.U)
    (t : Rank V) (ht : t ∈ orders V) :
    (1-p)^2 ≤ orderPattern G p (pinProfile σ h ∅ u) s (d.seed i t) (fun _ => c) t := by
  rw [pin_pattern_untouched G p σ h ∅ u s (d.seed i t) (fun _ => c) t
    (d.seed_hub_away i hi t) (d.seed_closed i hi t)]
  exact clique_trace_any_lower G (d.C i) (d.sites i hi).twin p hp hp' σ he s c
    (d.seed i t) (fun _ hj => (Finset.mem_filter.mp hj).1) t ht (d.seed_closed i hi t)

def seedColors (i : V) (c : Bool) : V → Bool := fun j => if j = d.y i then !c else c

theorem early_parent_times (c u : Bool) (H : ℕ) (i : V) (t : Rank V)
    (het : d.EarlyTime c u H i t) :
    (t d.x).val < (t i).val ∧ (t (d.y i)).val < (t i).val := by
  obtain ⟨hfirst, _, _, hx, hy, _, _⟩ := het
  obtain ⟨j, hj, hji⟩ := firstOn_earlier {d.x} i t hx
  have hjx := Finset.mem_singleton.mp hj
  subst j
  obtain ⟨l, hl, hli⟩ := firstOn_earlier (d.family i) i t hy
  exact ⟨hji, lt_of_le_of_lt ((firstOn_iff _ _ _).mp hfirst l hl) hli⟩

theorem early_parent_empty (c u : Bool) (H : ℕ) (i : V) (hi : i ∈ d.U)
    (t : Rank V) (het : d.EarlyTime c u H i t) (a : V → Bool) :
    reports G t a (d.y i) = (fun _ => none) := by
  have hyi := (d.early_parent_times c u H i t het).2
  apply (reports_empty_iff G t a (d.y i)).mpr
  intro j hj
  rcases (d.privateParents i hi).neighbors j hj.1 with heq | hjY
  · subst j
    exact (not_lt.mpr hyi.le) hj.2
  · have hjF : j ∈ d.family i := Finset.mem_insert.mpr (Or.inr hjY)
    exact (not_lt.mpr ((firstOn_iff _ _ _).mp het.1 j hjF)) hj.2

/-- Prescribe the wrong private-parent action and the correct clique
    prefix. The rest of the process remains unrestricted. -/
theorem early_seed_lower (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (c u : Bool) (H : ℕ) (i : V) (hi : i ∈ d.U)
    (t : Rank V) (ht : t ∈ orders V) (het : d.EarlyTime c u H i t) :
    (1-p)^3 ≤ orderPattern G p (pinProfile σ h ∅ u) c
      (insert (d.y i) (d.seed i t)) (d.seedColors i c) t := by
  let S := d.seed i t
  let z := d.seedColors i c
  have hyS : d.y i ∉ S := d.seed_parent_away i hi t
  have hcl : EarlierClosed G t S := d.seed_closed i hi t
  have hc : EarlierClosed G t (insert (d.y i) S) := by
    intro j hj l hl
    rcases Finset.mem_insert.mp hj with heq | hjS
    · subst j
      exact False.elim ((reports_empty_iff G t z (d.y i)).mp
        (d.early_parent_empty c u H i hi t het z) l (earlier_mem.mp hl))
    · exact Finset.mem_insert.mpr (Or.inr (hcl j hjS hl))
  have hh : h ∉ insert (d.y i) S := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hjS
    · exact (d.sites i hi).hubDistinct (d.sites i hi).yEdge heq
    · exact d.seed_hub_away i hi t hjS
  have hz (j : V) (hj : j ∈ S) : z j = c := by
    have hne : j ≠ d.y i := by
      intro heq
      subst j
      exact hyS hj
    exact ite_eq_right hne
  have heq : traceWeight G p σ c t S z = traceWeight G p σ c t S (fun _ => c) := by
    unfold traceWeight
    apply Finset.prod_congr rfl
    intro j hj
    have hr := closed_reports G t S hcl z (fun _ => c) hz j hj
    simp only [orderKernel, hr, hz j hj]
  have hl := clique_trace_any_lower G (d.C i) (d.sites i hi).twin p hp hp' σ he c c
    S (fun _ hj => (Finset.mem_filter.mp hj).1) t ht hcl
  have hzy : z (d.y i) = !c := by simp [z, seedColors]
  have hsplit : traceWeight G p σ c t (insert (d.y i) S) z =
      (1-p) * traceWeight G p σ c t S (fun _ => c) := by
    rw [← heq]
    unfold traceWeight
    rw [Finset.prod_insert hyS]
    have hker : orderKernel G p σ c t (d.y i) z (z (d.y i)) = 1-p := by
      unfold orderKernel
      rw [hzy, d.early_parent_empty c u H i hi t het z,
        empty_policy_mass G p hp σ he (d.y i) c (!c), bitMass_against]
    rw [hker]
  change (1-p)^3 ≤ orderPattern G p (pinProfile σ h ∅ u) c (insert (d.y i) S) z t
  rw [pin_pattern_untouched G p σ h ∅ u c (insert (d.y i) S) z t hh hc, hsplit]
  calc
    _ = (1-p)*(1-p)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp'.le)

/-- The two timing cases use the same propagation lemma. Any reporter
    preceding both hub and voter must belong to the initial clique prefix. -/
theorem propagate_seed (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 ≤ η) (K : ℕ)
    (hsize : DecisionBudget p η T K) (s u c : Bool) (i : V) (hi : i ∈ d.U)
    (t : Rank V) (ht : t ∈ orders V) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h ∅ u) s t a ≠ 0)
    (hg : ∀ j ∈ A, GoodAt G p σ h B η t j)
    (hhub : (t h).val < (t i).val → u = c)
    (hR : ∀ j ∈ d.R i, (t j).val < (t i).val → (t j).val < (t h).val → False)
    (hseed : ∀ j ∈ d.seed i t, a j = c) :
    ∀ j ∈ d.C i ∪ d.R i, (t j).val < (t i).val → a j = c := by
  have v := d.sites i hi
  have hhc := pinned_action G p σ h ∅ u s t a ha h (Or.inl rfl)
  refine site_propagate G p hp hp' σ he i h d.x (d.y i) (d.C i) (d.R i) B T
    v (d.covers i hi) η hη K hsize s u c t ht a ha ?_ ?_ ?_
  · intro j hj
    exact hg j (d.monitored i hi (Finset.mem_insert.mpr (Or.inr hj)))
  · intro hlt
    exact hhc.trans (hhub hlt)
  · intro j hj hji hnot
    have hhj := v.hubDistinct (v.reporterEdges j hj).1
    have hjh : (t j).val < (t h).val := by
      apply lt_of_le_of_ne (le_of_not_gt hnot)
      intro heq
      exact hhj ((mem_orders_iff t).mp ht (Fin.ext heq.symm))
    rcases Finset.mem_union.mp hj with hjC | hjR
    · exact hseed j (Finset.mem_filter.mpr ⟨hjC, lt_min hji hjh⟩)
    · exact False.elim (hR j hjR hji hjh)

/-- A late or wrong hub permits the first two voter decisions to be
    applied to a voter seeing only unanimous contrary clique reports. -/
theorem late_disruption (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 ≤ η) (K : ℕ)
    (hsize : DecisionBudget p η T K)
    (hshared : 24 < (1-p) * ((1-leafRate p) * ((d.X.card : ℝ)+1)))
    (c u : Bool) (i : V) (hi : i ∈ d.U) (t : Rank V) (ht : t ∈ orders V)
    (hlt : d.LateTime c u i t) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h ∅ u) c t a ≠ 0)
    (hg : ∀ j ∈ A, GoodAt G p σ h B η t j)
    (hseed : ∀ j ∈ d.seed i t, a j = !c) : a i = !c := by
  obtain ⟨hf, hlate, hcl⟩ := hlt
  have v := d.sites i hi
  have hmin := (firstOn_iff _ _ _).mp hf
  have hx : ¬ (t d.x).val < (t i).val := not_lt.mpr
    (hmin d.x (by simp [guard]))
  have hy : ¬ (t (d.y i)).val < (t i).val := not_lt.mpr
    (hmin (d.y i) (by simp [guard]))
  have hhub (hhi : (t h).val < (t i).val) : u = !c := by
    rcases hlate with hu | hpos
    · exact hu
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      obtain ⟨hjG, hjh⟩ := Finset.mem_filter.mp hj
      exact False.elim ((not_lt.mpr (hmin j hjG)) (lt_trans hjh hhi))
  have hR (j : V) (hj : j ∈ d.R i) (hji : (t j).val < (t i).val)
      (_ : (t j).val < (t h).val) : False :=
    (not_lt.mpr (hmin j (by simp [guard, hj]))) hji
  have hrep := d.propagate_seed p hp hp' σ he η hη K hsize c u (!c) i hi t ht a ha hg
    hhub hR hseed
  apply pin_alone_support_reply G p σ c h u t a ha i v.distinct (!c)
  intro b
  refine site_voter_reply G p hp hp' σ he i h d.x (d.y i) (d.C i) (d.R i) B T
    v (d.covers i hi) η hη K hsize (!c) t ht a
    (hg i (d.monitored i hi (Finset.mem_insert_self _ _))) hrep hcl ?_ ?_ ?_ b
  · intro hpar
    exact False.elim (hpar.elim hx hy)
  · intro hxi
    exact False.elim (hx hxi)
  · intro j hj b'
    exact v.parallelCopy p hp hp' σ he d.X d.sharedLeaves hshared j hj b' (!(!c))

/-- In the early-hub case the private-parent mistake is decisive.
    This conclusion uses the ordinary observation likelihood comparison,
    even though we are testing it on a path with a forced hub. -/
theorem early_disruption (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 ≤ η) (K H : ℕ)
    (hsize : DecisionBudget p η T K)
    (hshared : 24 < (1-p) * ((1-leafRate p) * ((d.X.card : ℝ)+1)))
    (c u : Bool) (i : V) (hi : i ∈ d.U)
    (hwidth : (starSet G i).card + 1 ≤ 8*H)
    (hprivate : 64 * ((starSet G d.x).card : ℝ) <
      (1-p)^4 * ((1-leafRate p) * (((d.Y i).card : ℝ)+1)))
    (t : Rank V) (ht : t ∈ orders V) (het : d.EarlyTime c u H i t) (a : V → Bool)
    (ha : orderMass G p (pinProfile σ h ∅ u) c t a ≠ 0)
    (hg : ∀ j ∈ A, GoodAt G p σ h B η t j) (hx : a d.x = c)
    (hseed : ∀ j ∈ insert (d.y i) (d.seed i t), a j = d.seedColors i c j) :
    a i = !c := by
  have v := d.sites i hi
  obtain ⟨hxi, hyi⟩ := d.early_parent_times c u H i t het
  obtain ⟨_, hu, hRmin, _, _, hband, _⟩ := het
  have hR (j : V) (hj : j ∈ d.R i) (_ : (t j).val < (t i).val)
      (hjh : (t j).val < (t h).val) : False :=
    (not_lt.mpr ((firstOn_iff _ _ _).mp hRmin j hj)) hjh
  have hprefix (j : V) (hj : j ∈ d.seed i t) : a j = c := by
    have hne : j ≠ d.y i := by
      intro heq
      subst j
      exact d.seed_parent_away i hi t hj
    have heq := hseed j (Finset.mem_insert.mpr (Or.inr hj))
    simpa [seedColors, hne] using heq
  have hrep := d.propagate_seed p hp hp'.le σ he η hη K hsize c u c i hi t ht a ha hg
    (fun _ => hu) hR hprefix
  have hy : a (d.y i) = !c := by
    simpa [seedColors] using hseed (d.y i) (Finset.mem_insert_self _ _)
  let S := earlierSet G t i
  have hxs : d.x ∈ S := earlier_mem.mpr ⟨v.xEdge, hxi⟩
  have hys : d.y i ∈ S := earlier_mem.mpr ⟨v.yEdge, hyi⟩
  have hz (j : V) (hj : j ∈ S) (hjy : j ≠ d.y i) : a j = c := by
    by_cases hjx : j = d.x
    · rw [hjx]
      exact hx
    obtain ⟨hedge, hjt⟩ := earlier_mem.mp hj
    exact hrep j (v.otherReporter hedge hjx hjy) hjt
  obtain ⟨ha', hb'⟩ := band_implies_conflict_counts G i (d.window i) (d.window_star i hi)
    H hwidth t hband
  have hm : (matchingOrders G i S).Nonempty := ⟨t, matching_mem.mpr ⟨ht, rfl⟩⟩
  apply pin_alone_support_reply G p σ c h u t a ha i v.distinct (!c)
  intro b
  rw [reports_display]
  exact strict_conflict_from_leaves G p hp hp' σ he i h d.x (d.y i) (d.C i) (d.R i)
    S (d.Y i) d.X v (d.privateParents i hi) d.sharedLeaves hm hxs hys a c hy hz
    hshared ha' hb' hprivate b

end LearningBlock

end SocialLearning


namespace SocialLearning

/-! A finite correct-state block estimate combining the timing and
    decision lemmas. The shared-parent error is charged only once per
    block, independently of the number of its voters. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace LearningBlock

variable {G : Network V} {h : V} {A B T : Finset V}
variable (d : LearningBlock G h A B T)

def truthfulError (p : ℝ) (σ : Profile V) (c : Bool) (t : Rank V) : ℝ :=
  ∑ a, orderMass G p (pinProfile σ h ∅ c) c t a * score (a d.x) (!c)

def loss (p η : ℝ) (σ : Profile V) (c u : Bool) (t : Rank V) : ℝ :=
  1 - groupAt G p (pinProfile σ h ∅ u) c d.U c t +
    (anyBadIdentity G (jointPinLoss G p σ h B) η A t + d.truthfulError p σ c t)

theorem truthfulError_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (c : Bool) (t : Rank V) : 0 ≤ d.truthfulError p σ c t := by
  unfold truthfulError
  exact Finset.sum_nonneg (fun a _ => mul_nonneg
    (orderMass_nonneg G hp hp' (pinProfile σ h ∅ c) c t a) (score_bounds _ _).1)

theorem loss_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (η : ℝ)
    (σ : Profile V) (c u : Bool) (t : Rank V) : 0 ≤ d.loss p η σ c u t := by
  unfold loss
  exact add_nonneg (sub_nonneg.mpr
    (groupAt_bounds G hp hp' (pinProfile σ h ∅ u) c d.U c t).2)
    (add_nonneg (anyBadIdentity_nonneg G _ η A t) (d.truthfulError_nonneg hp hp' σ c t))

/-- Transfer a sufficient seed of disagreement into a lower bound on
    the loss, allowing both exceptional identity sets and parent errors.
    The latter term is needed only if the hub announces the true state. -/
theorem seed_loss {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (η : ℝ)
    (σ : Profile V) (c u : Bool) (t : Rank V) (S : Finset V) (z : V → Bool)
    (i : V) (hi : i ∈ d.U)
    (hseed : ∀ a, orderMass G p (pinProfile σ h ∅ u) c t a ≠ 0 →
      (∀ j ∈ A, GoodAt G p σ h B η t j) → (u = c → a d.x = c) →
      (∀ j ∈ S, a j = z j) → a i = !c) :
    orderPattern G p (pinProfile σ h ∅ u) c S z t ≤ d.loss p η σ c u t := by
  let D := anyBadIdentity G (jointPinLoss G p σ h B) η A t
  let e : (V → Bool) → ℝ := fun a => if u = c then score (a d.x) (!c) else 0
  let P := orderMass G p (pinProfile σ h ∅ u) c t
  have hD : 0 ≤ D := anyBadIdentity_nonneg G _ η A t
  have he (a : V → Bool) : 0 ≤ e a := by
    unfold e
    split
    · exact (score_bounds _ _).1
    · exact le_rfl
  have hcost : (∑ a, P a * (D + e a)) ≤ D + d.truthfulError p σ c t := by
    have hP : (∑ a, P a) = 1 := orderMass_sum G p (pinProfile σ h ∅ u) c t
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hP, one_mul]
    apply add_le_add le_rfl
    by_cases hu : u = c
    · subst u
      simp only [P, e, ite_true, truthfulError, le_refl]
    · simp only [e, ite_eq_right hu, mul_zero, Finset.sum_const_zero]
      exact d.truthfulError_nonneg hp hp' σ c t
  have hpath (a : V → Bool) (ha : P a ≠ 0) (hz : ∀ j ∈ S, a j = z j)
      (hsmall : D + e a < 1) : ¬ (∀ j ∈ d.U, a j = c) := by
    have hg : ∀ j ∈ A, GoodAt G p σ h B η t j := by
      intro j hj
      by_contra hbad
      have hnot : ¬ (∀ l ∈ A, rankSlice G l (earlierSet G t l) (jointPinLoss G p σ h B) ≤
          η * identityChance G l (earlierSet G t l)) := fun hall => hbad (hall j hj)
      have hone : D = 1 := ite_eq_right hnot
      linarith only [hone, hsmall, he a]
    have hx (hu : u = c) : a d.x = c := by
      by_contra hn
      have hsc : score (a d.x) (!c) = 1 := by
        cases c <;> cases hax : a d.x <;> simp [hax, score] at hn ⊢
      have hone : e a = 1 := by simp only [e, ite_eq_left hu, hsc]
      linarith only [hone, hsmall, hD]
    have hwrong := hseed a ha hg hx hz
    intro hall
    have hne : c ≠ !c := by cases c <;> simp
    exact hne ((hall i hi).symm.trans hwrong)
  have hbound := pattern_disruption G hp hp' (pinProfile σ h ∅ u) c t d.U S c z
    (fun a => D + e a) (fun a => add_nonneg hD (he a)) hpath
  exact hbound.trans (add_le_add le_rfl hcost)

/-- Numerical conditions used at the individual sites. -/
structure SizeTests (p η : ℝ) (K H : ℕ) : Prop where
  decision : DecisionBudget p η T K
  shared : 24 < (1-p) * ((1-leafRate p) * ((d.X.card : ℝ)+1))
  band : ∀ i ∈ d.U, 6*H ≤ (d.window i).card
  width : ∀ i ∈ d.U, (starSet G i).card + 1 ≤ 8*H
  privateSize : ∀ i ∈ d.U, 64 * ((starSet G d.x).card : ℝ) <
    (1-p)^4 * ((1-leafRate p) * (((d.Y i).card : ℝ)+1))
  races : ∀ i ∈ d.U, d.RaceBudget i ≤ 1/24

theorem late_loss_point (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 ≤ η) (K H : ℕ)
    (sz : d.SizeTests p η K H) (c u : Bool) (i : V) (hi : i ∈ d.U)
    (t : Rank V) (ht : t ∈ orders V) :
    (1-p)^2 * eventBit (d.LateTime c u i t) ≤ d.loss p η σ c u t := by
  have hp0 : 0 ≤ p := by linarith
  by_cases ht' : d.LateTime c u i t
  · rw [eventBit_yes ht', mul_one]
    refine (d.seed_lower p hp hp' σ he c u (!c) i hi t ht).trans ?_
    apply d.seed_loss hp0 hp'.le η σ c u t (d.seed i t) (fun _ => !c) i hi
    intro a ha hg _ hz
    exact d.late_disruption p hp hp'.le σ he η hη K sz.decision sz.shared
      c u i hi t ht ht' a ha hg hz
  · rw [eventBit_no ht', mul_zero]
    exact d.loss_nonneg hp0 hp'.le η σ c u t

theorem early_loss_point (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 ≤ η) (K H : ℕ)
    (sz : d.SizeTests p η K H) (c u : Bool) (i : V) (hi : i ∈ d.U)
    (t : Rank V) (ht : t ∈ orders V) :
    (1-p)^3 * eventBit (d.EarlyTime c u H i t) ≤ d.loss p η σ c u t := by
  have hp0 : 0 ≤ p := by linarith
  by_cases ht' : d.EarlyTime c u H i t
  · rw [eventBit_yes ht', mul_one]
    refine (d.early_seed_lower p hp hp' σ he c u H i hi t ht ht').trans ?_
    apply d.seed_loss hp0 hp'.le η σ c u t (insert (d.y i) (d.seed i t))
      (d.seedColors i c) i hi
    intro a ha hg hx hz
    have hu : u = c := ht'.2.1
    exact d.early_disruption p hp hp' σ he η hη K H sz.decision sz.shared c u i hi
      (sz.width i hi) (sz.privateSize i hi) t ht ht' a ha hg (hx hu) hz
  · rw [eventBit_no ht', mul_zero]
    exact d.loss_nonneg hp0 hp'.le η σ c u t

/-- Add the probabilities of the disjoint private-parent timing events.
    There is no multiplicity factor on either exceptional cost. -/
theorem early_loss_sum (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 ≤ η) (K H : ℕ)
    (sz : d.SizeTests p η K H) (c u : Bool) (t : Rank V) (ht : t ∈ orders V) :
    (1-p)^3 * (∑ i ∈ d.U, eventBit (d.EarlyTime c u H i t)) ≤ d.loss p η σ c u t := by
  by_cases hsome : ∃ i ∈ d.U, d.EarlyTime c u H i t
  · obtain ⟨i, hi, hit⟩ := hsome
    rw [Finset.sum_eq_single i]
    · exact d.early_loss_point p hp hp' σ he η hη K H sz c u i hi t ht
    · intro j hj hne
      exact eventBit_no (d.earlyTime_disjoint c u H i j hj hne t hit)
    · intro hn
      exact False.elim (hn hi)
  · have hz : (∑ i ∈ d.U, eventBit (d.EarlyTime c u H i t)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact eventBit_no (fun hit => hsome ⟨i, hi, hit⟩)
    rw [hz, mul_zero]
    exact d.loss_nonneg (by linarith) hp'.le η σ c u t

def lateLower (p : ℝ) (i : V) : ℝ :=
  (1-p)^2 * ((1/16) / ((d.guard i).card : ℝ) - 1 / ((d.window i).card : ℝ))

def earlyLower (p : ℝ) : ℝ :=
  (1-p)^3 * ∑ i ∈ d.U, (1/16) / ((d.family i).card : ℝ)

/-- At each relative hub position either one voter has a substantial
    late-hub opportunity, or every voter has an early-hub opportunity.
    The lower estimates depend only on finite graph sizes. -/
theorem slot_loss_lower (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 ≤ η) (K H : ℕ)
    (sz : d.SizeTests p η K H) (c u : Bool) (k : ℕ) (hk : k < (insert h d.W).card)
    (z : ℝ) (hlate : ∀ i ∈ d.U, z ≤ d.lateLower p i) (hearly : z ≤ d.earlyLower p) :
    z ≤ slotMean d.W h k (d.loss p η σ c u) := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
  by_cases hs : ∃ i ∈ d.U, 1/16 ≤ slotMean d.W h k (fun t => eventBit (d.Late c u i t))
  · obtain ⟨i, hi, hl⟩ := hs
    have htim := d.lateTime_mass c u i hi k hk hl
    have hpnt := slotMean_mono d.W h k
      (f := fun t => (1-p)^2 * eventBit (d.LateTime c u i t))
      (g := d.loss p η σ c u)
      (fun t ht => d.late_loss_point p hp hp' σ he η hη K H sz c u i hi t ht)
    rw [slotMean_scale] at hpnt
    exact (hlate i hi).trans ((mul_le_mul_of_nonneg_left htim (pow_nonneg hq 2)).trans hpnt)
  · have htim (i : V) (hi : i ∈ d.U) : (1/16) / ((d.family i).card : ℝ) ≤
        slotMean d.W h k (fun t => eventBit (d.EarlyTime c u H i t)) := by
      have hl : slotMean d.W h k (fun t => eventBit (d.Late c u i t)) ≤ 1/16 := by
        by_contra hn
        exact hs ⟨i, hi, (lt_of_not_ge hn).le⟩
      exact d.earlyTime_mass c u H i hi k hk hl (sz.band i hi) (sz.races i hi)
    have hpnt := slotMean_mono d.W h k
      (f := fun t => (1-p)^3 * ∑ i ∈ d.U, eventBit (d.EarlyTime c u H i t))
      (g := d.loss p η σ c u)
      (fun t ht => d.early_loss_sum p hp hp' σ he η hη K H sz c u t ht)
    rw [slotMean_scale, slotMean_sum d.W h k d.U
      (fun i t => eventBit (d.EarlyTime c u H i t))] at hpnt
    exact hearly.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum htim)
      (pow_nonneg hq 3)).trans hpnt)

/-- Explicit costs for the truthful shared parent at a fixed local
    position, and for the exceptional observations in a block. -/
def parentBudget (p : ℝ) (J : ℕ) (N : Finset V) : ℝ :=
  (J : ℝ) / ((d.X.card : ℝ)+1) + ((insert h d.W).card : ℝ) *
    (2 * leafRate p ^ J + 2 * (1 / ((1-leafRate p) * ((N.card : ℝ)+1))))

def exceptionBudget (p η : ℝ) (J : ℕ) (N : Finset V) : ℝ :=
  identityBudget p η (insert h d.W) A B N + d.parentBudget p J N

theorem slot_parent_error (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (c : Bool) (k : ℕ) (hk : k < (insert h d.W).card)
    (J : ℕ) (N : Finset V) (hN : PrivateLeaves G h N) :
    slotMean d.W h k (d.truthfulError p σ c) ≤ d.parentBudget p J N := by
  have hsub : insert d.x d.X ⊆ insert h d.W := by
    intro j hj
    exact Finset.mem_insert.mpr (Or.inr (d.sharedInside hj))
  have hout : h ∉ insert d.x d.X := fun hm => d.region.away (d.sharedInside hm)
  have hbound := truthful_pin_parent_error G p hp hp' σ he c d.x d.X d.sharedLeaves
    (insert h d.W) h (Finset.mem_insert_self h d.W) k hk hsub hout J
  have heq : slotMean d.W h k (d.truthfulError p σ c) =
      playMean G p (pinProfile σ h ∅ c) c (fun t a =>
        positionWeight (insert h d.W) h k t * score (a d.x) (!c)) := by
    unfold slotMean playMean truthfulError
    apply rankMean_congr
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_left_comm _ _ _
  rw [heq]
  refine hbound.trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (private_leaf_error G p hp hp' σ he h N hN)
    (by linarith)

theorem slot_exceptions (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 < η) (c : Bool)
    (k : ℕ) (hk : k < (insert h d.W).card) (J : ℕ) (N : Finset V)
    (hN : PrivateLeaves G h N) :
    slotMean d.W h k (fun t => anyBadIdentity G (jointPinLoss G p σ h B) η A t +
      d.truthfulError p σ c t) ≤ d.exceptionBudget p η J N := by
  rw [slotMean_add]
  unfold exceptionBudget
  refine add_le_add ?_ (d.slot_parent_error p hp hp' σ he c k hk J N hN)
  unfold identityBudget
  apply (le_div_iff₀ hη).mpr
  rw [mul_comm]
  exact pin_exception_at_position G p hp hp' σ he h B A N (insert h d.W) hN k η hη.le

/-- Correct-state upper estimate in each possible insertion position,
    for either color of the imposed announcement. -/
theorem slot_group_upper (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (σ : Profile V)
    (he : IsEquilibrium G p σ) (η : ℝ) (hη : 0 < η) (K H J : ℕ)
    (sz : d.SizeTests p η K H) (N : Finset V) (hN : PrivateLeaves G h N)
    (c u : Bool) (k : ℕ) (hk : k < (insert h d.W).card)
    (z : ℝ) (hlate : ∀ i ∈ d.U, z ≤ d.lateLower p i) (hearly : z ≤ d.earlyLower p) :
    slotMean d.W h k (groupAt G p (pinProfile σ h ∅ u) c d.U c) ≤
      1 - z + d.exceptionBudget p η J N := by
  have hlo := d.slot_loss_lower p hp hp' σ he η hη.le K H sz c u k hk z hlate hearly
  have hex := d.slot_exceptions p hp hp'.le σ he η hη c k hk J N hN
  unfold loss at hlo
  rw [slotMean_add, slotMean_sub, slotMean_const d.W h k hk] at hlo
  linarith only [hlo, hex]

end LearningBlock

/-- Uniform finite upper bound for correct-color unanimity in all
    blocks, derived from equilibrium and numerical graph-size tests.
    Each indexed block can have different voter and leaf families. -/
theorem correct_pinned_group_bound (G : Network V) (p : ℝ) (hp : 1/2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (A B T N P U : Finset V) (hN : PrivateLeaves G h N) (hhU : h ∉ U)
    (blocks : V → LearningBlock G h A B T)
    (hsub : ∀ j ∈ P, (blocks j).U ⊆ U)
    (hdis : ∀ j ∈ P, ∀ l ∈ P, j ≠ l → Disjoint (blocks j).W (blocks l).W)
    (η : ℝ) (hη : 0 < η) (K H J : ℕ)
    (hsz : ∀ j ∈ P, (blocks j).SizeTests p η K H)
    (z r : ℝ) (hr : 0 ≤ r)
    (hlate : ∀ j ∈ P, ∀ i ∈ (blocks j).U, z ≤ (blocks j).lateLower p i)
    (hearly : ∀ j ∈ P, z ≤ (blocks j).earlyLower p)
    (hbudget : ∀ j ∈ P, 1 - z + (blocks j).exceptionBudget p η J N ≤ r)
    (c u : Bool) :
    agreementMass (inducedLaw G p (pinProfile σ h ∅ u)) U c c ≤ r ^ P.card := by
  have hp0 : 0 ≤ p := by linarith
  refine pinned_agreement_blocks G hp0 hp'.le σ h c u c
    (fun j => (blocks j).W) (fun j => (blocks j).U) r hr P U hhU ?_ hdis
  intro j hj
  refine ⟨(blocks j).region, (blocks j).voters, hsub j hj, ?_⟩
  intro k hk
  exact ((blocks j).slot_group_upper p hp hp' σ he η hη K H J (hsz j hj) N hN c u k hk
    z (hlate j hj) (hearly j hj)).trans (hbudget j hj)

/-- A deterministic numerical comparison of the two finite estimates
    suffices for a strict posterior upper bound. -/
theorem posterior_of_block_budgets (G : Network V) (p : ℝ) (hp : 1/2 < p)
    (hp' : p < 1) (σ : Profile V) (he : IsEquilibrium G p σ) (h : V)
    (U : Finset V) (m : ℕ) (r d ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hred : ∀ u : Bool,
      agreementMass (inducedLaw G p (pinProfile σ h ∅ u)) U true true ≤ r ^ m)
    (hblue : 1 ≤ firstPinnedMean G p σ false h true (fun _ a => unanimous U a true) + d)
    (hnum : (Fintype.card V : ℝ) * ((1-ε) * (2 * r ^ m)) < ε * ((1-p) * (1-d))) :
    0 < agreementMass (inducedLaw G p σ) U true true +
      agreementMass (inducedLaw G p σ) U false true ∧
    posteriorRed (inducedLaw G p σ) U < ε := by
  have h1 := add_le_add (hred true) (hred false)
  have h2 : 1-d ≤ firstPinnedMean G p σ false h true (fun _ a => unanimous U a true) := by
    linarith only [hblue]
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp'.le)
  have h4 := mul_le_mul_of_nonneg_left h3 hε.le
  have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hε')
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _)
  apply posterior_of_pin_estimates G p hp hp'.le σ he h U ε hε hε'
  have hb : bitMass p false true = 1-p := by simp [bitMass]
  rw [hb]
  linarith only [hnum, h4, h6]

end SocialLearning



namespace SocialLearning.Cubical

/-! A finite-dimensional existence argument. We first prove a discrete
    crossing lemma on a cubical grid. Coefficients are taken modulo two,
    so contributions from each pair of distinct directions cancel. The
    proof then takes a convergent subsequence of crossing cells. -/

abbrev Bit := ZMod 2
abbrev Point (ι : Type*) := ι → ℕ
abbrev Form (ι : Type*) := Finset ι → Point ι → Bit

variable {ι : Type*} [DecidableEq ι]

def shift (i : ι) (m : ℕ) (x : Point ι) : Point ι :=
  fun j => x j + if j = i then m else 0

theorem shift_zero (i : ι) (x : Point ι) : shift i 0 x = x := by
  funext j
  simp [shift]

theorem shift_same (i : ι) (m : ℕ) (x : Point ι) :
    shift i m x i = x i + m := by simp [shift]

theorem shift_ne (i : ι) (m : ℕ) (x : Point ι) {j : ι} (h : j ≠ i) :
    shift i m x j = x j := by simp [shift, h]

theorem shift_comm (i : ι) (m : ℕ) (j : ι) (k : ℕ) (x : Point ι) :
    shift i m (shift j k x) = shift j k (shift i m x) := by
  funext l
  unfold shift
  exact add_right_comm _ _ _

theorem shift_succ (i : ι) (m : ℕ) (x : Point ι) :
    shift i 1 (shift i m x) = shift i (m+1) x := by
  funext j
  by_cases h : j = i <;> simp [shift, h, Nat.add_assoc]

/-- A vertex of the unit cell based at `x`, with free directions `R`. -/
def Corner (R : Finset ι) (x y : Point ι) : Prop :=
  ∀ j, x j ≤ y j ∧ y j ≤ x j + 1 ∧ (j ∉ R → y j = x j)

theorem corner_self (R : Finset ι) (x : Point ι) : Corner R x x := by
  intro j
  exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl⟩

theorem corner_step (R : Finset ι) (i : ι) (hi : i ∈ R) (x y : Point ι)
    (hy : Corner (R.erase i) (shift i 1 x) y) : Corner R x y := by
  intro j
  obtain ⟨h1,h2,h3⟩ := hy j
  by_cases hj : j = i
  · subst j
    have he := h3 (by simp)
    rw [shift_same] at he
    rw [he]
    exact ⟨Nat.le_succ _, le_rfl, fun hn => False.elim (hn hi)⟩
  · rw [shift_ne i 1 x hj] at h1 h2 h3
    exact ⟨h1,h2,fun hn => h3 (fun hm => hn (Finset.mem_erase.mp hm).2)⟩

theorem bit_add_self (a : Bit) : a + a = 0 := by
  have h : (1 : Bit) + 1 = 0 := by decide
  calc
    _ = (1+1) * a := by rw [add_mul, one_mul]
    _ = 0 := by rw [h, zero_mul]

theorem exists_active {α : Type*} {S : Finset α} {f : α → Bit}
    (h : (∑ j ∈ S, f j) ≠ 0) : ∃ j ∈ S, f j ≠ 0 := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro j hj
  by_contra hne
  exact hn ⟨j,hj,hne⟩

/-- Cancellation of a symmetric sum away from the diagonal. -/
theorem paired_sum (S : Finset ι) (f : ι → ι → Bit)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hremove (j : ι) (hj : j ∈ S) :
        (∑ l ∈ (insert i S).erase j, f j l) = f i j + ∑ l ∈ S.erase j, f j l := by
      have hij : i ≠ j := by
        intro he
        subst j
        exact hi hj
      have he : (insert i S).erase j = insert i (S.erase j) := by
        ext l
        by_cases hli : l = i
        · subst l
          simp [hij]
        · simp [hli]
      have hn : i ∉ S.erase j := fun hm => hi (Finset.mem_erase.mp hm).2
      rw [he, Finset.sum_insert hn, hs j i]
    have hsum : (∑ j ∈ S, ∑ l ∈ (insert i S).erase j, f j l) =
        ∑ j ∈ S, (f i j + ∑ l ∈ S.erase j, f j l) :=
      Finset.sum_congr rfl hremove
    have her : (insert i S).erase i = S := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
    rw [Finset.sum_insert hi, her, hsum, Finset.sum_add_distrib, ih, add_zero]
    exact bit_add_self _

def delta (i : ι) (f : Point ι → Bit) (x : Point ι) : Bit :=
  f (shift i 1 x) - f x

def exterior (F : Form ι) (R : Finset ι) (x : Point ι) : Bit :=
  ∑ i ∈ R, delta i (F (R.erase i)) x

/-- Every codimension-two face occurs twice. -/
theorem exterior_twice (F : Form ι) (R : Finset ι) (x : Point ι) :
    exterior (exterior F) R x = 0 := by
  let a : ι → ι → Bit := fun i j => delta i (delta j (F ((R.erase i).erase j))) x
  have hs (i j : ι) : a i j = a j i := by
    have he : (R.erase i).erase j = (R.erase j).erase i := by
      ext k
      simp only [Finset.mem_erase, and_left_comm]
    dsimp only [a, delta]
    rw [he, shift_comm j 1 i 1 x]
    ring
  calc
    _ = ∑ i ∈ R, ∑ j ∈ R.erase i, a i j := by
      unfold exterior
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [delta, a]
      rw [← Finset.sum_sub_distrib]
    _ = _ := paired_sum R a hs

/-- Multiplying a closed form by a label and taking its derivative
    detects a change in that label along one edge. -/
theorem exterior_product (F : Form ι) (hf : ∀ R x, exterior F R x = 0)
    (g : Point ι → Bit) (R : Finset ι) (x : Point ι) :
    exterior (fun S y => g y * F S y) R x =
      ∑ i ∈ R, (g (shift i 1 x) - g x) * F (R.erase i) (shift i 1 x) := by
  calc
    _ = (∑ i ∈ R, (g (shift i 1 x) - g x) * F (R.erase i) (shift i 1 x)) +
        g x * exterior F R x := by
      unfold exterior
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold delta
      ring
    _ = _ := by rw [hf R x, mul_zero, add_zero]

/-- Iterated summation over a box. Coordinates not listed in `L` are
    left at their original values. -/
def cellSum (n : ℕ) : List ι → (Point ι → Bit) → Point ι → Bit
  | [], f, x => f x
  | i :: L, f, x => ∑ k ∈ Finset.range n, cellSum n L f (shift i k x)

theorem cellSum_zero (n : ℕ) (L : List ι) (x : Point ι) :
    cellSum n L (fun _ => 0) x = 0 := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih => simp [cellSum, ih]

theorem cellSum_sub (n : ℕ) (L : List ι) (f g : Point ι → Bit) (x : Point ι) :
    cellSum n L (fun y => f y - g y) x = cellSum n L f x - cellSum n L g x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih => simp only [cellSum, ih, Finset.sum_sub_distrib]

theorem cellSum_sum {α : Type*} (n : ℕ) (L : List ι) (S : Finset α)
    (f : α → Point ι → Bit) (x : Point ι) :
    cellSum n L (fun y => ∑ j ∈ S, f j y) x = ∑ j ∈ S, cellSum n L (f j) x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [cellSum, ih]
    rw [Finset.sum_comm]

theorem cellSum_shift (n : ℕ) (L : List ι) (i : ι) (m : ℕ)
    (f : Point ι → Bit) (x : Point ι) :
    cellSum n L (fun y => f (shift i m y)) x = cellSum n L f (shift i m x) := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    simp only [cellSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih, shift_comm i m j k x]

theorem cellSum_face (n : ℕ) (L : List ι) (f g : Point ι → Bit)
    (i : ι) (hi : i ∉ L) (m : ℕ) (hfg : ∀ y, y i = m → f y = g y)
    (x : Point ι) (hx : x i = m) : cellSum n L f x = cellSum n L g x := by
  induction L generalizing x with
  | nil => exact hfg x hx
  | cons j L ih =>
    have hij : i ≠ j := fun he => hi (List.mem_cons.mpr (Or.inl he))
    have hin : i ∉ L := fun hm => hi (List.mem_cons.mpr (Or.inr hm))
    simp only [cellSum]
    apply Finset.sum_congr rfl
    intro k _
    exact ih hin (shift j k x) ((shift_ne j k x hij).trans hx)

theorem bit_telescope (n : ℕ) (f : ℕ → Bit) :
    (∑ k ∈ Finset.range n, (f (k+1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem cellSum_boundary (n : ℕ) (i : ι) (L : List ι)
    (f : Point ι → Bit) (x : Point ι) :
    cellSum n (i :: L) (delta i f) x = cellSum n L f (shift i n x) - cellSum n L f x := by
  rw [cellSum]
  calc
    _ = ∑ k ∈ Finset.range n,
        (cellSum n L f (shift i (k+1) x) - cellSum n L f (shift i k x)) := by
      apply Finset.sum_congr rfl
      intro k _
      change cellSum n L (fun y => f (shift i 1 y) - f y) (shift i k x) = _
      rw [cellSum_sub, cellSum_shift, shift_succ]
    _ = _ := by
      rw [bit_telescope n (fun k => cellSum n L f (shift i k x)), shift_zero]

/-- When a coefficient vanishes on both faces perpendicular to one
    direction, the sum of its difference in that direction vanishes. -/
theorem cellSum_boundary_zero (n : ℕ) (L : List ι) (hd : L.Nodup)
    (i : ι) (hi : i ∈ L) (f : Point ι → Bit)
    (hf : ∀ y, y i = 0 ∨ y i = n → f y = 0) (x : Point ι) (hx : x i = 0) :
    cellSum n L (delta i f) x = 0 := by
  induction L generalizing x with
  | nil => simp at hi
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.mp hd
    by_cases he : j = i
    · subst j
      have hz (y : Point ι) (hy : y i = 0 ∨ y i = n) : cellSum n L f y = 0 := by
        have hface (z : Point ι) (hz : z i = y i) : f z = 0 := by
          apply hf
          rw [hz]
          exact hy
        exact (cellSum_face n L f (fun _ => 0) i hj (y i) hface y rfl).trans
          (cellSum_zero n L y)
      have htop : shift i n x i = n := by rw [shift_same, hx, zero_add]
      rw [cellSum_boundary, hz (shift i n x) (Or.inr htop), hz x (Or.inl hx), sub_self]
    · have hiL := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      rw [cellSum]
      apply Finset.sum_eq_zero
      intro k _
      exact ih hL hiL (shift j k x) ((shift_ne j k x (Ne.symm he)).trans hx)

theorem cellSum_witness (n : ℕ) (L : List ι) (hd : L.Nodup)
    (f : Point ι → Bit) (x : Point ι) (hx : ∀ j ∈ L, x j = 0)
    (hne : cellSum n L f x ≠ 0) :
    ∃ y : Point ι, (∀ j ∈ L, y j < n) ∧ (∀ j, j ∉ L → y j = x j) ∧ f y ≠ 0 := by
  induction L generalizing x with
  | nil => exact ⟨x, by simp, fun _ _ => rfl, hne⟩
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hd
    rw [cellSum] at hne
    obtain ⟨k,hk,ha⟩ := exists_active hne
    have htail (j : ι) (hj : j ∈ L) : shift i k x j = 0 := by
      have hji : j ≠ i := by
        intro he
        subst j
        exact hi hj
      rw [shift_ne i k x hji]
      exact hx j (List.mem_cons.mpr (Or.inr hj))
    obtain ⟨y,hy,hr,hf⟩ := ih hL (shift i k x) htail ha
    refine ⟨y,?_,?_,hf⟩
    · intro j hj
      rcases List.mem_cons.mp hj with he | hm
      · subst j
        rw [hr i hi, shift_same, hx i (List.mem_cons.mpr (Or.inl rfl)), zero_add]
        exact Finset.mem_range.mp hk
      · exact hy j hm
    · intro j hj
      have hji : j ≠ i := fun he => hj (List.mem_cons.mpr (Or.inl he))
      have hjL : j ∉ L := fun hm => hj (List.mem_cons.mpr (Or.inr hm))
      exact (hr j hjL).trans (shift_ne i k x hji)

/-- Build a closed form whose nonzero cells have a change of every
    listed label and whose integral on the corresponding box is one. -/
theorem crossing_form (n : ℕ) (g : ι → Point ι → Bit)
    (h0 : ∀ i x, x i = 0 → g i x = 0)
    (h1 : ∀ i x, x i = n → g i x = 1) (L : List ι) (hd : L.Nodup) :
    ∃ F : Form ι, (∀ R x, exterior F R x = 0) ∧
      (∀ R x, F R x ≠ 0 → ∀ i ∈ L, ∃ y z,
        Corner R x y ∧ Corner R x z ∧ g i y ≠ g i z) ∧
      ∀ x : Point ι, (∀ i ∈ L, x i = 0) → cellSum n L (F L.toFinset) x = 1 := by
  induction L with
  | nil =>
    refine ⟨fun _ _ => 1, ?_, ?_, ?_⟩
    · intro R x
      simp [exterior, delta]
    · intro R x _ i hi
      simp at hi
    · intro x _
      rfl
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hd
    obtain ⟨F, hclosed, hactive, hmass⟩ := ih hL
    let P : Form ι := fun R x => g i x * F R x
    refine ⟨exterior P, exterior_twice P, ?_, ?_⟩
    · intro R x hpos a ha
      have hsum : (∑ j ∈ R, (g i (shift j 1 x) - g i x) *
          F (R.erase j) (shift j 1 x)) ≠ 0 := by
        rw [← exterior_product F hclosed (g i) R x]
        exact hpos
      obtain ⟨j,hj,hneq⟩ := exists_active hsum
      have hchange : g i (shift j 1 x) ≠ g i x := by
        intro he
        apply hneq
        rw [he, sub_self, zero_mul]
      have hF : F (R.erase j) (shift j 1 x) ≠ 0 := by
        intro he
        apply hneq
        rw [he, mul_zero]
      rcases List.mem_cons.mp ha with he | haL
      · subst a
        exact ⟨shift j 1 x, x, corner_step R j hj x _ (corner_self _ _),
          corner_self R x, hchange⟩
      · obtain ⟨y,z,hy,hz,hne⟩ := hactive _ _ hF a haL
        exact ⟨y,z,corner_step R j hj x y hy, corner_step R j hj x z hz, hne⟩
    · intro x hx
      let S := (i :: L).toFinset
      have hiS : i ∈ S := by simp [S]
      have hxi := hx i (List.mem_cons.mpr (Or.inl rfl))
      have her : S.erase i = L.toFinset := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [S, hi]
        · simp [S, hj]
      change cellSum n (i :: L) (fun y => ∑ j ∈ S, delta j (P (S.erase j)) y) x = 1
      refine (cellSum_sum n (i :: L) S (fun j => delta j (P (S.erase j))) x).trans ?_
      rw [Finset.sum_eq_single i]
      · rw [her, cellSum_boundary]
        have hlow : cellSum n L (P L.toFinset) x = 0 := by
          have he (y : Point ι) (hy : y i = 0) : P L.toFinset y = 0 := by
            simp only [P, h0 i y hy, zero_mul]
          exact (cellSum_face n L _ (fun _ => 0) i hi 0 he x hxi).trans
            (cellSum_zero n L x)
        have hhigh : cellSum n L (P L.toFinset) (shift i n x) = 1 := by
          have he (y : Point ι) (hy : y i = n) : P L.toFinset y = F L.toFinset y := by
            simp only [P, h1 i y hy, one_mul]
          have htop : shift i n x i = n := by rw [shift_same, hxi, zero_add]
          rw [cellSum_face n L _ (F L.toFinset) i hi n he (shift i n x) htop]
          apply hmass
          intro j hj
          have hji : j ≠ i := by
            intro heq
            subst j
            exact hi hj
          rw [shift_ne i n x hji]
          exact hx j (List.mem_cons.mpr (Or.inr hj))
        rw [hhigh, hlow, sub_zero]
      · intro j hj hji
        have hjall : j ∈ i :: L := by simpa only [S, List.mem_toFinset] using hj
        have hjL : j ∈ L := (List.mem_cons.mp hjall).resolve_left hji
        have hflat (y : Point ι) (hy : y j = 0 ∨ y j = n) : P (S.erase j) y = 0 := by
          have hz : F (S.erase j) y = 0 := by
            by_contra hn
            obtain ⟨a,b,ha,hb,hne⟩ := hactive _ _ hn j hjL
            have ha' := (ha j).2.2 (by simp)
            have hb' := (hb j).2.2 (by simp)
            rcases hy with hy | hy
            · exact hne ((h0 j a (ha'.trans hy)).trans (h0 j b (hb'.trans hy)).symm)
            · exact hne ((h1 j a (ha'.trans hy)).trans (h1 j b (hb'.trans hy)).symm)
          simp only [P, hz, mul_zero]
        exact cellSum_boundary_zero n (i :: L) hd j hjall (P (S.erase j)) hflat x (hx j hjall)
      · intro hn
        exact False.elim (hn hiS)

variable [Fintype ι]

/-- Each coordinate has two opposite boundary labels. Some unit cell
    contains both labels for every coordinate simultaneously. -/
theorem grid_crossing (n : ℕ) (g : ι → Point ι → Bit)
    (h0 : ∀ i x, x i = 0 → g i x = 0)
    (h1 : ∀ i x, x i = n → g i x = 1) :
    ∃ x : Point ι, (∀ i, x i < n) ∧ ∀ i, ∃ y z,
      Corner Finset.univ x y ∧ Corner Finset.univ x z ∧ g i y ≠ g i z := by
  let L := (Finset.univ : Finset ι).toList
  have hd : L.Nodup := Finset.nodup_toList _
  have hm (i : ι) : i ∈ L := by simp [L]
  have hU : L.toFinset = Finset.univ := by
    ext i
    simp [hm i]
  obtain ⟨F,_,hactive,hvol⟩ := crossing_form n g h0 h1 L hd
  have hne : cellSum n L (F L.toFinset) (fun _ => 0) ≠ 0 := by
    rw [hvol _ (fun _ _ => rfl)]
    exact one_ne_zero
  obtain ⟨x,hx,_,hf⟩ := cellSum_witness n L hd (F L.toFinset) (fun _ => 0)
    (fun _ _ => rfl) hne
  refine ⟨x, fun i => hx i (hm i), ?_⟩
  intro i
  have h := hactive _ _ hf i (hm i)
  rw [hU] at h
  exact h

open Filter Topology

/-- A real vector in the grid of mesh `1/(n+1)`. -/
def mesh (n : ℕ) (x : Point ι) : ι → ℝ := fun i => (x i : ℝ) / ((n : ℝ)+1)

theorem mesh_den (n : ℕ) : 0 < (n : ℝ)+1 :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem mesh_mem (n : ℕ) (x : Point ι) (hx : ∀ i, x i < n+1) :
    mesh n x ∈ Set.Icc (0 : ι → ℝ) 1 := by
  constructor
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) (mesh_den n).le
  · intro i
    change (x i : ℝ) / ((n : ℝ)+1) ≤ 1
    rw [div_le_iff₀ (mesh_den n), one_mul]
    have he : (x i : ℝ) ≤ ((n+1 : ℕ) : ℝ) := Nat.cast_le.mpr (hx i).le
    simpa only [Nat.cast_add, Nat.cast_one] using he

theorem mesh_corner (n : ℕ) (x y : Point ι) (hy : Corner Finset.univ x y) (i : ι) :
    mesh n x i ≤ mesh n y i ∧ mesh n y i ≤ mesh n x i + 1 / ((n : ℝ)+1) := by
  have hlo : (x i : ℝ) ≤ (y i : ℝ) := Nat.cast_le.mpr (hy i).1
  have hhi : (y i : ℝ) ≤ ((x i + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hy i).2.1
  rw [Nat.cast_add, Nat.cast_one] at hhi
  unfold mesh
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right hlo (mesh_den n).le,
    div_le_div_of_nonneg_right hhi (mesh_den n).le⟩

/-- All sequences of corners of a convergent sequence of shrinking
    cells converge to the same limit. -/
theorem corners_tendsto (v y : ℕ → Point ι) (hy : ∀ n, Corner Finset.univ (v n) (y n))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : ι → ℝ)
    (ha : Tendsto (fun k => mesh (φ k) (v (φ k))) atTop (𝓝 a)) :
    Tendsto (fun k => mesh (φ k) (y (φ k))) atTop (𝓝 a) := by
  have hδ : Tendsto (fun k => 1 / ((φ k : ℝ)+1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  apply tendsto_pi_nhds.mpr
  intro i
  have hl := tendsto_pi_nhds.mp ha i
  have hu := hl.add hδ
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun k => (mesh_corner (φ k) _ _ (hy (φ k)) i).1)
    (fun k => (mesh_corner (φ k) _ _ (hy (φ k)) i).2)

/-- For a linear objective with slope `d`, these are precisely the
    endpoint requirements on a maximizing probability. -/
def SignChoice (d r : ℝ) : Prop := (0 < d → r = 1) ∧ (d < 0 → r = 0)

theorem SignChoice.reverse {d r : ℝ} (h : SignChoice d r) : SignChoice (-d) (1-r) := by
  constructor
  · intro hd
    rw [h.2 (by linarith), sub_zero]
  · intro hd
    rw [h.1 (by linarith), sub_self]

def paint (F : (ι → ℝ) → ι → ℝ) (n : ℕ) (i : ι) (v : Point ι) : Bit :=
  if mesh n v i = 0 ∨ (mesh n v i < 1 ∧ 0 < F (mesh n v) i) then 0 else 1

theorem paint_crossing (F : (ι → ℝ) → ι → ℝ) (n : ℕ) :
    ∃ x : Point ι, (∀ i, x i < n+1) ∧ ∀ i, ∃ y z,
      Corner Finset.univ x y ∧ Corner Finset.univ x z ∧ paint F n i y ≠ paint F n i z := by
  apply grid_crossing (n+1) (paint F n)
  · intro i x hx
    have he : mesh n x i = 0 := by simp [mesh, hx]
    exact ite_eq_left (Or.inl he)
  · intro i x hx
    have he : mesh n x i = 1 := by
      unfold mesh
      rw [hx, Nat.cast_add, Nat.cast_one, div_self (ne_of_gt (mesh_den n))]
    unfold paint
    rw [he]
    simp

/-- Finite-dimensional box variational inequality. Each continuous
    payoff slope may depend on every coordinate. At a zero slope the
    conclusion leaves the chosen probability unrestricted. -/
theorem box_choice (F : (ι → ℝ) → ι → ℝ)
    (hc : ∀ i, Continuous (fun x => F x i)) :
    ∃ a ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i, SignChoice (F a i) (a i) := by
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice (paint_crossing F)
  have hmem (n : ℕ) : mesh n (v n) ∈ Set.Icc (0 : ι → ℝ) 1 :=
    mesh_mem n (v n) (hv n).1
  have hcompact : IsCompact (Set.Icc (0 : ι → ℝ) 1) := isCompact_Icc
  obtain ⟨a,ha,φ,hφ,hlim⟩ := hcompact.tendsto_subseq hmem
  have hbase : Tendsto (fun k => mesh (φ k) (v (φ k))) atTop (𝓝 a) := hlim
  refine ⟨a,ha,?_⟩
  intro i
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice (fun n => (hv n).2 i)
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice hy
  have hyc (n : ℕ) : Corner Finset.univ (v n) (y n) := (hz n).1
  have hzc (n : ℕ) : Corner Finset.univ (v n) (z n) := (hz n).2.1
  have hdiff (n : ℕ) : paint F n i (y n) ≠ paint F n i (z n) := (hz n).2.2
  have hlow : 0 ≤ a i := ha.1 i
  have hhigh : a i ≤ 1 := ha.2 i
  constructor
  · intro hpos
    refine le_antisymm hhigh ?_
    by_contra hn
    have hi : a i < 1 := lt_of_not_ge hn
    have hstable (w : ℕ → Point ι) (hw : ∀ n, Corner Finset.univ (v n) (w n)) :
        ∀ᶠ k in atTop, paint F (φ k) i (w (φ k)) = 0 := by
      have ht := corners_tendsto v w hw φ hφ a hbase
      have hx : ∀ᶠ k in atTop, mesh (φ k) (w (φ k)) i < 1 :=
        (tendsto_pi_nhds.mp ht i).eventually (Iio_mem_nhds hi)
      have hd : ∀ᶠ k in atTop, 0 < F (mesh (φ k) (w (φ k))) i :=
        ((hc i).tendsto a |>.comp ht).eventually (Ioi_mem_nhds hpos)
      exact (hx.and hd).mono (fun _ hk => ite_eq_left (Or.inr hk))
    obtain ⟨k,hyk,hzk⟩ := ((hstable y hyc).and (hstable z hzc)).exists
    exact hdiff (φ k) (hyk.trans hzk.symm)
  · intro hneg
    refine le_antisymm ?_ hlow
    by_contra hn
    have hi : 0 < a i := lt_of_not_ge hn
    have hstable (w : ℕ → Point ι) (hw : ∀ n, Corner Finset.univ (v n) (w n)) :
        ∀ᶠ k in atTop, paint F (φ k) i (w (φ k)) = 1 := by
      have ht := corners_tendsto v w hw φ hφ a hbase
      have hx : ∀ᶠ k in atTop, 0 < mesh (φ k) (w (φ k)) i :=
        (tendsto_pi_nhds.mp ht i).eventually (Ioi_mem_nhds hi)
      have hd : ∀ᶠ k in atTop, F (mesh (φ k) (w (φ k))) i < 0 :=
        ((hc i).tendsto a |>.comp ht).eventually (Iio_mem_nhds hneg)
      apply (hx.and hd).mono
      intro k hk
      apply ite_eq_right
      intro he
      rcases he with he | he
      · exact (ne_of_gt hk.1) he
      · exact (not_lt.mpr hk.2.le) he.2
    obtain ⟨k,hyk,hzk⟩ := ((hstable y hyc).and (hstable z hzc)).exists
    exact hdiff (φ k) (hyk.trans hzk.symm)

end SocialLearning.Cubical


namespace SocialLearning

/-! Symmetric equilibrium existence for the actual social-learning game.
    One real coordinate is assigned to each red-signal observation. The
    blue-signal strategy is obtained by simultaneous reversal. -/

variable {V : Type*}

abbrev Chance := {r : ℝ // 0 ≤ r ∧ r ≤ 1}
abbrev ObservationIndex (V : Type*) := V × (V → Option Bool)

def clipChance (r : ℝ) : Chance :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def oppositeChance (r : Chance) : Chance :=
  ⟨1-r.val, sub_nonneg.mpr r.property.2, sub_le_self _ r.property.1⟩

theorem clipChance_id (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (clipChance r).val = r := by
  change max 0 (min 1 r) = r
  rw [min_eq_right hr', max_eq_right hr]

def flipReport (o : V → Option Bool) : V → Option Bool :=
  fun j => (o j).map Bool.not

theorem flipReport_twice (o : V → Option Bool) : flipReport (flipReport o) = o := by
  funext j
  cases h : o j with
  | none => simp [flipReport, h]
  | some b => simp [flipReport, h]

theorem flipReport_injective : Function.Injective (flipReport (V := V)) := by
  intro a b hab
  have he := congrArg flipReport hab
  rw [flipReport_twice, flipReport_twice] at he
  exact he

def mirrorProfile (v : ObservationIndex V → ℝ) : Profile V :=
  fun i b o => if b = true then clipChance (v (i,o))
    else oppositeChance (clipChance (v (i,flipReport o)))

theorem mirrorProfile_flip (v : ObservationIndex V → ℝ) (i : V)
    (b : Bool) (o : V → Option Bool) :
    (mirrorProfile v i (!b) (flipReport o)).val = 1 - (mirrorProfile v i b o).val := by
  cases b <;> simp [mirrorProfile, oppositeChance, flipReport_twice] <;> ring

theorem bitMass_flip_state (p : ℝ) (s b : Bool) :
    bitMass p (!s) (!b) = bitMass p s b := by
  cases s <;> cases b <;> rfl

theorem bitMass_flip_choice (r : ℝ) (b : Bool) :
    bitMass (1-r) true (!b) = bitMass r true b := by
  cases b <;> simp [bitMass]

theorem reverse_at (a : V → Bool) (j : V) : reverseActions V a j = !(a j) := rfl

variable [DecidableEq V] [Fintype V]

theorem reports_flip (G : Network V) (t : Rank V) (a : V → Bool) (i : V) :
    reports G t (reverseActions V a) i = flipReport (reports G t a i) := by
  funext j
  by_cases h : G.edge i j = true ∧ (t j).val < (t i).val <;>
    simp [reports, flipReport, h, reverse_at]

theorem signalMass_flip (p : ℝ) (s : Bool) (x : V → Bool) :
    signalMass p (!s) (reverseActions V x) = signalMass p s x := by
  unfold signalMass
  apply Finset.prod_congr rfl
  intro j _
  rw [reverse_at, bitMass_flip_state]

theorem mirror_path_flip (G : Network V) (v : ObservationIndex V → ℝ)
    (t : Rank V) (x a : V → Bool) :
    pathMass G (mirrorProfile v) t (reverseActions V x) (reverseActions V a) =
      pathMass G (mirrorProfile v) t x a := by
  unfold pathMass
  apply Finset.prod_congr rfl
  intro j _
  unfold actionKernel
  rw [reverse_at, reverse_at, reports_flip, mirrorProfile_flip, bitMass_flip_choice]

theorem mirror_joint_flip (G : Network V) (p : ℝ) (v : ObservationIndex V → ℝ)
    (s : Bool) (x a : V → Bool) :
    jointMass G p (mirrorProfile v) (!s) (reverseActions V x) (reverseActions V a) =
      jointMass G p (mirrorProfile v) s x a := by
  simp only [jointMass, signalMass_flip, mirror_path_flip]

theorem mirror_joint_symmetric (G : Network V) (p : ℝ) (v : ObservationIndex V → ℝ) :
    JointSymmetric G p (mirrorProfile v) := by
  intro x a
  exact mirror_joint_flip G p v true x a

theorem mirror_order_flip (G : Network V) (p : ℝ) (v : ObservationIndex V → ℝ)
    (s : Bool) (t : Rank V) (a : V → Bool) :
    orderMass G p (mirrorProfile v) (!s) t (reverseActions V a) =
      orderMass G p (mirrorProfile v) s t a := by
  rw [← integrate_signals, ← integrate_signals]
  symm
  refine Fintype.sum_equiv (reverseActions V) _ _ ?_
  intro x
  rw [signalMass_flip, mirror_path_flip]

theorem mirror_report_flip (G : Network V) (p : ℝ) (v : ObservationIndex V → ℝ)
    (s : Bool) (i : V) (o : V → Option Bool) :
    reportWeight G p (mirrorProfile v) (!s) i (flipReport o) =
      reportWeight G p (mirrorProfile v) s i o := by
  rw [reportWeight_order, reportWeight_order]
  refine congrArg (fun r : ℝ => ((orders V).card : ℝ)⁻¹ * r) ?_
  apply Finset.sum_congr rfl
  intro t _
  symm
  refine Fintype.sum_equiv (reverseActions V) _ _ ?_
  intro a
  rw [reports_flip, mirror_order_flip]
  by_cases he : reports G t a i = o
  · have he' := congrArg flipReport he
    rw [ite_eq_left he, ite_eq_left he']
  · have he' : flipReport (reports G t a i) ≠ flipReport o :=
      fun h => he (flipReport_injective h)
    rw [ite_eq_right he, ite_eq_right he']

theorem mirror_information_flip (G : Network V) (p : ℝ) (v : ObservationIndex V → ℝ)
    (s : Bool) (i : V) (o : V → Option Bool) (b : Bool) :
    informationMass G p (mirrorProfile v) (!s) i (flipReport o) (!b) =
      informationMass G p (mirrorProfile v) s i o b := by
  unfold informationMass
  rw [mirror_report_flip, bitMass_flip_state]

/-- The slope is evaluated under the fair prior, with the common
    factor of one half removed. -/
def payoffSlope (G : Network V) (p : ℝ) (σ : Profile V) (i : V)
    (o : V → Option Bool) (b : Bool) : ℝ :=
  informationMass G p σ true i o b - informationMass G p σ false i o b

theorem mirror_slope_flip (G : Network V) (p : ℝ) (v : ObservationIndex V → ℝ)
    (i : V) (o : V → Option Bool) :
    payoffSlope G p (mirrorProfile v) i o false =
      -payoffSlope G p (mirrorProfile v) i (flipReport o) true := by
  have h1 := mirror_information_flip G p v false i (flipReport o) true
  have h2 := mirror_information_flip G p v true i (flipReport o) true
  simp only [Bool.not_false, Bool.not_true, flipReport_twice] at h1 h2
  unfold payoffSlope
  rw [h1,h2]
  ring

/-! Continuity of the observation probabilities by finite summation
    and multiplication. All comparisons of actions or identities inside
    the summands are independent of the real strategy coordinates. -/

theorem continuous_sum_real {E α : Type*} [TopologicalSpace E]
    (S : Finset α) (f : E → α → ℝ) (hf : ∀ j, Continuous (fun x => f x j)) :
    Continuous (fun x => ∑ j ∈ S, f x j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j).add ih

theorem continuous_prod_real {E α : Type*} [TopologicalSpace E]
    (S : Finset α) (f : E → α → ℝ) (hf : ∀ j, Continuous (fun x => f x j)) :
    Continuous (fun x => ∏ j ∈ S, f x j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j).mul ih

theorem mirror_coordinate_continuous (i : V) (b : Bool) (o : V → Option Bool) :
    Continuous (fun v : ObservationIndex V → ℝ => (mirrorProfile v i b o).val) := by
  have hclip (z : ObservationIndex V) :
      Continuous (fun v : ObservationIndex V → ℝ => (clipChance (v z)).val) := by
    change Continuous (fun v : ObservationIndex V → ℝ => max 0 (min 1 (v z)))
    exact continuous_const.max (continuous_const.min (continuous_apply z))
  cases b
  · change Continuous (fun v : ObservationIndex V → ℝ =>
      1 - (clipChance (v (i,flipReport o))).val)
    exact continuous_const.sub (hclip _)
  · exact hclip (i,o)

theorem mirror_reply_continuous (i : V) (b : Bool) (o : V → Option Bool) (c : Bool) :
    Continuous (fun v : ObservationIndex V → ℝ =>
      bitMass (mirrorProfile v i b o).val true c) := by
  cases c
  · exact continuous_const.sub (mirror_coordinate_continuous i b o)
  · exact mirror_coordinate_continuous i b o

theorem mirror_policy_continuous (p : ℝ) (s : Bool) (i : V)
    (o : V → Option Bool) (c : Bool) :
    Continuous (fun v : ObservationIndex V → ℝ =>
      policyMass p s (mirrorProfile v i) o c) := by
  unfold policyMass
  exact (continuous_const.mul (mirror_reply_continuous i true o c)).add
    (continuous_const.mul (mirror_reply_continuous i false o c))

theorem mirror_order_continuous (G : Network V) (p : ℝ) (s : Bool)
    (t : Rank V) (a : V → Bool) :
    Continuous (fun v : ObservationIndex V → ℝ => orderMass G p (mirrorProfile v) s t a) := by
  unfold orderMass
  refine continuous_prod_real Finset.univ
    (fun v j => orderKernel G p (mirrorProfile v) s t j a (a j)) ?_
  intro j
  exact mirror_policy_continuous p s j (reports G t a j) (a j)

theorem mirror_report_continuous (G : Network V) (p : ℝ) (s : Bool)
    (i : V) (o : V → Option Bool) :
    Continuous (fun v : ObservationIndex V → ℝ =>
      reportWeight G p (mirrorProfile v) s i o) := by
  simp only [reportWeight_order]
  refine Continuous.mul continuous_const ?_
  refine continuous_sum_real (orders V) (fun v t => ∑ a,
    if reports G t a i = o then orderMass G p (mirrorProfile v) s t a else 0) ?_
  intro t
  refine continuous_sum_real Finset.univ (fun v a =>
    if reports G t a i = o then orderMass G p (mirrorProfile v) s t a else 0) ?_
  intro a
  by_cases he : reports G t a i = o
  · simp only [ite_eq_left he]
    exact mirror_order_continuous G p s t a
  · simp only [ite_eq_right he]
    exact continuous_const

theorem mirror_slope_continuous (G : Network V) (p : ℝ)
    (i : V) (o : V → Option Bool) (b : Bool) :
    Continuous (fun v : ObservationIndex V → ℝ =>
      payoffSlope G p (mirrorProfile v) i o b) := by
  unfold payoffSlope informationMass
  exact ((mirror_report_continuous G p true i o).mul continuous_const).sub
    ((mirror_report_continuous G p false i o).mul continuous_const)

theorem sign_choice_maximizes (R B r w : ℝ)
    (hc : Cubical.SignChoice (R-B) r) (hw : 0 ≤ w ∧ w ≤ 1) :
    R*w + B*(1-w) ≤ R*r + B*(1-r) := by
  rcases lt_trichotomy 0 (R-B) with h | h | h
  · have hm := mul_nonneg h.le (sub_nonneg.mpr hw.2)
    rw [hc.1 h]
    linarith only [hm]
  · have he : R = B := by linarith only [h]
    rw [he]
    exact le_of_eq (by ring)
  · have hm := mul_nonpos_of_nonpos_of_nonneg h.le hw.1
    rw [hc.2 h]
    linarith only [hm]

/-- A box solution on the red-signal coordinates is optimal at every
    observation for both signals, against unrestricted unilateral deviations. -/
theorem mirror_equilibrium (G : Network V) (p : ℝ) (v : ObservationIndex V → ℝ)
    (hv : v ∈ Set.Icc (0 : ObservationIndex V → ℝ) 1)
    (hopt : ∀ i o, Cubical.SignChoice (payoffSlope G p (mirrorProfile v) i o true) (v (i,o))) :
    IsEquilibrium G p (mirrorProfile v) := by
  apply (equilibrium_iff_pointwise G p (mirrorProfile v)).mpr
  intro i o b w
  have hred (z : V → Option Bool) :
      Cubical.SignChoice (payoffSlope G p (mirrorProfile v) i z true)
        (mirrorProfile v i true z).val := by
    have he : (mirrorProfile v i true z).val = v (i,z) :=
      clipChance_id (v (i,z)) (hv.1 (i,z)) (hv.2 (i,z))
    rw [he]
    exact hopt i z
  have hchoice : Cubical.SignChoice (payoffSlope G p (mirrorProfile v) i o b)
      (mirrorProfile v i b o).val := by
    cases b
    · rw [mirror_slope_flip]
      exact (hred (flipReport o)).reverse
    · exact hred o
  exact sign_choice_maximizes (informationMass G p (mirrorProfile v) true i o b)
    (informationMass G p (mirrorProfile v) false i o b) _ _ hchoice w.property

/-- Every finite network admits an equilibrium with the required
    simultaneous color reversal of state, signals and actions. No
    tie-breaking convention or positive-probability restriction is imposed. -/
theorem symmetric_equilibrium_exists (G : Network V) (p : ℝ) :
    ∃ σ : Profile V, IsEquilibrium G p σ ∧ JointSymmetric G p σ := by
  let F : (ObservationIndex V → ℝ) → ObservationIndex V → ℝ :=
    fun v z => payoffSlope G p (mirrorProfile v) z.1 z.2 true
  have hc (z : ObservationIndex V) : Continuous (fun v => F v z) :=
    mirror_slope_continuous G p z.1 z.2 true
  obtain ⟨v,hv,ho⟩ := Cubical.box_choice F hc
  refine ⟨mirrorProfile v, mirror_equilibrium G p v hv ?_, mirror_joint_symmetric G p v⟩
  intro i o
  exact ho (i,o)

end SocialLearning


namespace SocialLearning

/-! A graph-only certificate combining the ordinary equilibrium bounds
    and existence. Its numerical conditions involve cardinalities and
    explicit real expressions. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

structure Arrangement (G : Network V) where
  hub : V
  N : Finset V
  active : Finset V
  P : Finset V
  U : Finset V
  tag : V → V
  blocks : V → LearningBlock G hub active active (insert hub active)
  hubLeaves : PrivateLeaves G hub N
  activeRegion : HubBlock G hub active
  hasParent : P.Nonempty
  part : ∀ j ∈ P, (blocks j).U ⊆ U
  owner : ∀ i ∈ U, tag i ∈ P ∧ i ∈ (blocks (tag i)).U
  centers : ∀ j ∈ P, (blocks j).x = j
  disjoint : ∀ j ∈ P, ∀ l ∈ P, j ≠ l → Disjoint (blocks j).W (blocks l).W
  independent : IndependentGroup G U

namespace Arrangement

variable {G : Network V} (d : Arrangement G)

theorem nonempty : d.U.Nonempty := by
  obtain ⟨j,hj⟩ := d.hasParent
  obtain ⟨i,hi⟩ := (d.blocks j).nonempty
  exact ⟨i,d.part j hj hi⟩

theorem hub_away : d.hub ∉ d.U := by
  intro hm
  have hi := (d.owner d.hub hm).2
  exact (d.blocks (d.tag d.hub)).region.away ((d.blocks (d.tag d.hub)).voters hi)

theorem cover (j : V) (hj : j ∈ d.active) :
    j ∈ insert d.hub d.active ∧ neighborSet G j ⊆ insert d.hub d.active := by
  refine ⟨Finset.mem_insert.mpr (Or.inr hj),?_⟩
  intro l hl
  exact Finset.mem_insert.mpr (d.activeRegion.closed j hj l (neighbor_mem.mp hl))

def wrongBudget (p η : ℝ) (K J : ℕ) : ℝ :=
  identityBudget p η (insert d.hub d.active) d.active d.active d.N +
    (∑ j ∈ d.P, firstParentBudget p J (d.blocks j).X) +
      ∑ i ∈ d.U, voterBudget ((d.blocks (d.tag i)).C i).card
        ((d.blocks (d.tag i)).R i).card K

/-- All tests are independent of the equilibrium chosen. -/
structure Fits (p ε η z r : ℝ) (K H J : ℕ) : Prop where
  tolerance : 0 < η
  factor : 0 ≤ r
  tests : ∀ j ∈ d.P, (d.blocks j).SizeTests p η K H
  late : ∀ j ∈ d.P, ∀ i ∈ (d.blocks j).U, z ≤ (d.blocks j).lateLower p i
  early : ∀ j ∈ d.P, z ≤ (d.blocks j).earlyLower p
  exceptions : ∀ j ∈ d.P, 1-z + (d.blocks j).exceptionBudget p η J d.N ≤ r
  comparison : (Fintype.card V : ℝ) * ((1-ε) * (2 * r ^ d.P.card)) <
    ε * ((1-p) * (1-d.wrongBudget p η K J))

theorem wrong_bound (p : ℝ) (hp : 1/2 < p) (hp' : p < 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (ε η z r : ℝ) (K H J : ℕ)
    (q : d.Fits p ε η z r K H J) (c : Bool) :
    1 ≤ firstPinnedMean G p σ (!c) d.hub c (fun _ a => unanimous d.U a c) +
      d.wrongBudget p η K J := by
  let y : V → V := fun i => (d.blocks (d.tag i)).y i
  let C : V → Finset V := fun i => (d.blocks (d.tag i)).C i
  let R : V → Finset V := fun i => (d.blocks (d.tag i)).R i
  let L : V → Finset V := fun j => (d.blocks j).X
  have hs (i : V) (hi : i ∈ d.U) : VoterSite G i d.hub (d.tag i) (y i) (C i) (R i) := by
    obtain ⟨hj,hm⟩ := d.owner i hi
    have h := (d.blocks (d.tag i)).sites i hm
    rw [d.centers (d.tag i) hj] at h
    exact h
  have hc (i : V) (hi : i ∈ d.U) : SiteCover G i d.hub (C i) (R i)
      d.active (insert d.hub d.active) :=
    (d.blocks (d.tag i)).covers i (d.owner i hi).2
  have hmon (i : V) (hi : i ∈ d.U) : insert i (C i ∪ R i) ⊆ d.active :=
    (d.blocks (d.tag i)).monitored i (d.owner i hi).2
  have hL (j : V) (hj : j ∈ d.P) : PrivateLeaves G j (L j) := by
    have h := (d.blocks j).sharedLeaves
    rw [d.centers j hj] at h
    exact h
  have hout (j : V) (hj : j ∈ d.P) : d.hub ∉ insert j (L j) := by
    have h : d.hub ∉ insert (d.blocks j).x (d.blocks j).X :=
      fun hm => (d.blocks j).region.away ((d.blocks j).sharedInside hm)
    rw [d.centers j hj] at h
    exact h
  have hshared (j : V) (hj : j ∈ d.P) :
      24 < (1-p) * ((1-leafRate p) * (((L j).card : ℝ)+1)) :=
    (q.tests j hj).shared
  obtain ⟨j,hj⟩ := d.hasParent
  exact wrong_first_group_bound G p hp hp' σ he d.hub d.U d.P d.active d.active
    (insert d.hub d.active) d.N d.tag y C R L hs hc (fun i hi => (d.owner i hi).1)
    hmon d.hubLeaves (Finset.mem_insert_self _ _) d.cover hL hout hshared
    η q.tolerance K J (q.tests j hj).decision c

/-- The purely numerical tests imply the strict posterior comparison
    for every equilibrium, even without imposing reversal symmetry here. -/
theorem posterior_bound (p : ℝ) (hp : 1/2 < p) (hp' : p < 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (ε η z r : ℝ) (K H J : ℕ)
    (hε : 0 < ε) (hε' : ε ≤ 1) (q : d.Fits p ε η z r K H J) :
    0 < agreementMass (inducedLaw G p σ) d.U true true +
      agreementMass (inducedLaw G p σ) d.U false true ∧
    posteriorRed (inducedLaw G p σ) d.U < ε := by
  refine posterior_of_block_budgets G p hp hp' σ he d.hub d.U d.P.card r
    (d.wrongBudget p η K J) ε hε hε' ?_ ?_ q.comparison
  · intro u
    exact correct_pinned_group_bound G p hp hp' σ he d.hub d.active d.active
      (insert d.hub d.active) d.N d.P d.U d.hubLeaves d.hub_away d.blocks d.part
      d.disjoint η q.tolerance K H J q.tests z r q.factor q.late q.early q.exceptions true u
  · exact d.wrong_bound p hp hp' σ he ε η z r K H J q true

/-- Existence gives an actual symmetric equilibrium on any arrangement
    passing the graph-size tests. -/
theorem symmetric_witness (p : ℝ) (hp : 1/2 < p) (hp' : p < 1)
    (ε η z r : ℝ) (K H J : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (q : d.Fits p ε η z r K H J) :
    ∃ σ : Profile V, IsEquilibrium G p σ ∧ JointSymmetric G p σ ∧
      0 < agreementMass (inducedLaw G p σ) d.U true true +
        agreementMass (inducedLaw G p σ) d.U false true ∧
      posteriorRed (inducedLaw G p σ) d.U < ε := by
  obtain ⟨σ,he,hs⟩ := symmetric_equilibrium_exists G p
  exact ⟨σ,he,hs,d.posterior_bound p hp hp' σ he ε η z r K H J hε hε' q⟩

end Arrangement

/-- Reduction of the unrestricted pilot question to construction of a
    finite graph with explicit numerical size tests. -/
theorem refute_of_arrangement {W : Type} [Fintype W] [DecidableEq W]
    (G : Network W) (d : Arrangement G) (p : ℝ) (hp : 1/2 < p) (hp' : p < 1)
    (ε η z r : ℝ) (K H J : ℕ) (hε : 0 < ε) (hεp : ε ≤ p)
    (q : d.Fits p ε η z r K H J) : ¬ PilotClaim := by
  obtain ⟨σ,he,hs,hpos,hlt⟩ := d.symmetric_witness p hp hp' ε η z r K H J hε
    (hεp.trans hp'.le) q
  intro hall
  have hle := hall W G p hp hp'.le σ he hs d.U d.nonempty hpos
  exact (not_lt.mpr hle) (lt_of_lt_of_le hlt hεp)

end SocialLearning



namespace SocialLearning.Construction

/-! An explicit finite graph. A block index and a voter index are kept
    separate, so vertices that belong to different families are distinct
    by construction. The two positive sizes ensure there is a voter. -/

structure Sizes where
  L : ℕ
  m : ℕ
  X : ℕ
  Y : ℕ
  g : ℕ
  b : ℕ
  N : ℕ
  lpos : 0 < L
  mpos : 0 < m

inductive Vertex (s : Sizes) where
  | hub
  | spoke (k : Fin s.N)
  | center (a : Fin s.L)
  | xLeaf (a : Fin s.L) (k : Fin s.X)
  | vote (a : Fin s.L) (j : Fin s.m)
  | guide (a : Fin s.L) (j : Fin s.m)
  | yLeaf (a : Fin s.L) (j : Fin s.m) (k : Fin s.Y)
  | relay (a : Fin s.L) (j : Fin s.m) (k : Fin s.g)
  | peer (a : Fin s.L) (j : Fin s.m) (k : Fin s.b)

instance vertexDecidableEq (s : Sizes) : DecidableEq (Vertex s) :=
  Classical.typeDecidableEq _

open Vertex

def address {s : Sizes} : Vertex s → Option (Fin s.L)
  | .hub => none
  | .spoke _ => none
  | .center a => some a
  | .xLeaf a _ => some a
  | .vote a _ => some a
  | .guide a _ => some a
  | .yLeaf a _ _ => some a
  | .relay a _ _ => some a
  | .peer a _ _ => some a

/-- The complete edge relation. In particular the hub is not adjacent
    to a voter or to either of its two parents. -/
def Adj {s : Sizes} : Vertex s → Vertex s → Prop
  | .hub, .spoke _ => True
  | .spoke _, .hub => True
  | .hub, .relay _ _ _ => True
  | .relay _ _ _, .hub => True
  | .hub, .peer _ _ _ => True
  | .peer _ _ _, .hub => True
  | .center a, .xLeaf a' _ => a = a'
  | .xLeaf a _, .center a' => a = a'
  | .center a, .vote a' _ => a = a'
  | .vote a _, .center a' => a = a'
  | .center a, .relay a' _ _ => a = a'
  | .relay a _ _, .center a' => a = a'
  | .vote a j, .guide a' j' => a = a' ∧ j = j'
  | .guide a j, .vote a' j' => a = a' ∧ j = j'
  | .vote a j, .relay a' j' _ => a = a' ∧ j = j'
  | .relay a j _, .vote a' j' => a = a' ∧ j = j'
  | .vote a j, .peer a' j' _ => a = a' ∧ j = j'
  | .peer a j _, .vote a' j' => a = a' ∧ j = j'
  | .guide a j, .yLeaf a' j' _ => a = a' ∧ j = j'
  | .yLeaf a j _, .guide a' j' => a = a' ∧ j = j'
  | .peer a j k, .peer a' j' k' => a = a' ∧ j = j' ∧ k ≠ k'
  | _, _ => False

theorem adj_symm {s : Sizes} (v w : Vertex s) : Adj v w ↔ Adj w v := by
  cases v <;> cases w <;> simp [Adj, eq_comm]

theorem adj_irrefl {s : Sizes} (v : Vertex s) : ¬ Adj v v := by
  cases v <;> simp [Adj]

theorem adj_location {s : Sizes} (v w : Vertex s) :
    Adj v w → v = hub ∨ w = hub ∨ address v = address w := by
  cases v <;> cases w <;> simp [Adj, address, and_imp] <;> intros <;> assumption

def truth (P : Prop) : Bool := by
  classical
  exact if P then true else false

theorem truth_on (P : Prop) : truth P = true ↔ P := by
  by_cases h : P <;> simp [truth, h]

theorem truth_off (P : Prop) : truth P = false ↔ ¬ P := by
  by_cases h : P <;> simp [truth, h]

/-- Finite images and finite unions used to construct the vertex sets. -/
def labels {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → α) : Finset α :=
  Finset.univ.image f

def collect {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → Finset α) : Finset α :=
  Finset.univ.biUnion f

theorem labels_mem {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → α) (v : α) :
    v ∈ labels f ↔ ∃ j, v = f j := by
  simp [labels, eq_comm]

theorem collect_mem {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → Finset α)
    (v : α) : v ∈ collect f ↔ ∃ j, v ∈ f j := by
  simp [collect, Finset.mem_biUnion]

theorem labels_card {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) : (labels f).card = n := by
  unfold labels
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

theorem collect_bound {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → Finset α)
    (m : ℕ) (hf : ∀ j, (f j).card ≤ m) : (collect f).card ≤ n*m := by
  calc
    _ ≤ ∑ j, (f j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum (fun j _ => hf j)
    _ = _ := by simp

theorem insert_bound {α : Type} [DecidableEq α] (v : α) (S : Finset α) :
    (insert v S).card ≤ S.card + 1 := by
  by_cases h : v ∈ S
  · rw [Finset.insert_eq_of_mem h]
    exact Nat.le_succ _
  · rw [Finset.card_insert_of_notMem h]

namespace Sizes

variable (s : Sizes)

def graph : Network (Vertex s) where
  edge v w := truth (Adj v w)
  symm v w := congrArg truth (propext (adj_symm v w))
  loopless v := (truth_off _).mpr (adj_irrefl v)

theorem edge_on (v w : Vertex s) : s.graph.edge v w = true ↔ Adj v w := truth_on _

theorem edge_off (v w : Vertex s) : s.graph.edge v w = false ↔ ¬ Adj v w := truth_off _

def hubLeaves : Finset (Vertex s) := labels (fun k : Fin s.N => spoke k)

def parents : Finset (Vertex s) := labels (fun a : Fin s.L => center a)

def seats (a : Fin s.L) : Finset (Vertex s) := labels (fun j : Fin s.m => vote a j)

def xSet (a : Fin s.L) : Finset (Vertex s) := labels (fun k : Fin s.X => xLeaf a k)

def ySet (a : Fin s.L) (j : Fin s.m) : Finset (Vertex s) :=
  labels (fun k : Fin s.Y => yLeaf a j k)

def peers (a : Fin s.L) (j : Fin s.m) : Finset (Vertex s) :=
  labels (fun k : Fin s.b => peer a j k)

def relays (a : Fin s.L) (j : Fin s.m) : Finset (Vertex s) :=
  labels (fun k : Fin s.g => relay a j k)

def room (a : Fin s.L) (j : Fin s.m) : Finset (Vertex s) :=
  insert (vote a j) (insert (guide a j) ((s.ySet a j ∪ s.peers a j) ∪ s.relays a j))

def region (a : Fin s.L) : Finset (Vertex s) :=
  insert (center a) (s.xSet a ∪ collect (s.room a))

def active : Finset (Vertex s) := collect s.region

def group : Finset (Vertex s) := collect s.seats

theorem in_region (a : Fin s.L) (v : Vertex s) :
    v ∈ s.region a ↔ address v = some a := by
  cases v <;> simp [region, room, xSet, ySet, peers, relays, labels_mem, collect_mem,
    address]

theorem in_active (v : Vertex s) : v ∈ s.active ↔ ∃ a, address v = some a := by
  simp only [active, collect_mem, in_region]

instance vertexFintype (s : Sizes) : Fintype (Vertex s) where
  elems := insert hub (s.active ∪ s.hubLeaves)
  complete := by
    intro v
    cases v <;> simp [in_active, hubLeaves, labels_mem, address]

theorem hubLeaves_card : s.hubLeaves.card = s.N := by
  apply labels_card
  intro i j h
  simpa using h

theorem parents_card : s.parents.card = s.L := by
  apply labels_card
  intro i j h
  simpa using h

theorem seats_card (a : Fin s.L) : (s.seats a).card = s.m := by
  apply labels_card
  intro i j h
  simpa using h

theorem xSet_card (a : Fin s.L) : (s.xSet a).card = s.X := by
  apply labels_card
  intro i j h
  simpa using h

theorem ySet_card (a : Fin s.L) (j : Fin s.m) : (s.ySet a j).card = s.Y := by
  apply labels_card
  intro k l h
  simpa using h

theorem peers_card (a : Fin s.L) (j : Fin s.m) : (s.peers a j).card = s.b := by
  apply labels_card
  intro k l h
  simpa using h

theorem relays_card (a : Fin s.L) (j : Fin s.m) : (s.relays a j).card = s.g := by
  apply labels_card
  intro k l h
  simpa using h

theorem group_card : s.group.card ≤ s.L*s.m :=
  collect_bound s.seats s.m (fun a => (s.seats_card a).le)

theorem room_card (a : Fin s.L) (j : Fin s.m) :
    (s.room a j).card ≤ s.Y + s.b + s.g + 1 + 1 := by
  have h1 := Finset.card_union_le (s.ySet a j) (s.peers a j)
  have h2 := Finset.card_union_le (s.ySet a j ∪ s.peers a j) (s.relays a j)
  rw [s.ySet_card, s.peers_card] at h1
  rw [s.relays_card] at h2
  unfold room
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  exact h2.trans (Nat.add_le_add_right h1 _)

def capacity : ℕ := s.L * (s.X + s.m * (s.Y + s.b + s.g + 1 + 1) + 1)

theorem region_card (a : Fin s.L) :
    (s.region a).card ≤ s.X + s.m * (s.Y + s.b + s.g + 1 + 1) + 1 := by
  have h := collect_bound (s.room a) _ (s.room_card a)
  unfold region
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_union_le _ _).trans ?_
  rw [s.xSet_card]
  exact Nat.add_le_add_left h _

theorem active_bound : s.active.card ≤ s.capacity :=
  collect_bound s.region _ s.region_card

theorem full_bound : Fintype.card (Vertex s) ≤ s.capacity + 1 + s.N := by
  have he : (Finset.univ : Finset (Vertex s)) = insert hub (s.active ∪ s.hubLeaves) := rfl
  rw [← Finset.card_univ, he]
  have h1 := insert_bound (hub : Vertex s) (s.active ∪ s.hubLeaves)
  have h2 := Finset.card_union_le s.active s.hubLeaves
  rw [s.hubLeaves_card] at h2
  have h3 := s.active_bound
  omega

theorem region_subset (a : Fin s.L) : s.region a ⊆ s.active := by
  intro v hv
  exact (collect_mem s.region v).mpr ⟨a,hv⟩

theorem region_block (a : Fin s.L) : HubBlock s.graph hub (s.region a) := by
  constructor
  · simp [in_region, address]
  · intro v hv w he
    have ha := (s.in_region a v).mp hv
    rcases adj_location v w ((s.edge_on v w).mp he) with h | h | h
    · subst v
      simp [address] at ha
    · exact Or.inl h
    · exact Or.inr ((s.in_region a w).mpr (h.symm.trans ha))

theorem active_block : HubBlock s.graph hub s.active := by
  constructor
  · simp [in_active, address]
  · intro v hv w he
    obtain ⟨a,hm⟩ := (collect_mem s.region v).mp hv
    rcases (s.region_block a).closed v hm w he with h | h
    · exact Or.inl h
    · exact Or.inr (s.region_subset a h)

theorem regions_disjoint (a a' : Fin s.L) (hne : a ≠ a') :
    Disjoint (s.region a) (s.region a') := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have he := ((s.in_region a v).mp hv).symm.trans ((s.in_region a' v).mp hw)
  exact hne (Option.some.inj he)

theorem private_hub : PrivateLeaves s.graph hub s.hubLeaves := by
  intro v hv w
  rw [hubLeaves, labels_mem] at hv
  obtain ⟨k,rfl⟩ := hv
  cases w <;> simp [edge_on, Adj]

theorem private_x (a : Fin s.L) : PrivateLeaves s.graph (center a) (s.xSet a) := by
  intro v hv w
  rw [xSet, labels_mem] at hv
  obtain ⟨k,rfl⟩ := hv
  rw [s.edge_on]
  cases w <;> simp [Adj, eq_comm]

theorem private_y (a : Fin s.L) (j : Fin s.m) :
    PrivateParent s.graph (vote a j) (guide a j) (s.ySet a j) := by
  constructor
  · intro v hv w
    rw [ySet, labels_mem] at hv
    obtain ⟨k,rfl⟩ := hv
    rw [s.edge_on]
    cases w <;> simp [Adj, eq_comm]
  · intro v hv hl
    rw [ySet, labels_mem] at hl
    obtain ⟨k,rfl⟩ := hl
    simp [starSet, neighborSet, edge_on, Adj] at hv
  · intro v
    rw [s.edge_on]
    cases v <;> simp [Adj, ySet, labels_mem, eq_comm]

/-- Each voter has exactly the neighborhood used in the three
    observation likelihood arguments. -/
theorem site (a : Fin s.L) (j : Fin s.m) :
    VoterSite s.graph (vote a j) hub (center a) (guide a j) (s.peers a j) (s.relays a j) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · exact (s.edge_off _ _).mpr (by simp [Adj])
  · intro v
    rw [s.edge_on]
    cases v <;> simp [Adj, peers, relays, labels_mem, eq_comm]
  · intro v hv w
    rw [peers, labels_mem] at hv
    obtain ⟨k,rfl⟩ := hv
    rw [s.edge_on]
    cases w <;> simp [Adj, peers, labels_mem, eq_comm] <;> grind
  · intro v hv w
    rw [relays, labels_mem] at hv
    obtain ⟨k,rfl⟩ := hv
    rw [s.edge_on]
    cases w <;> simp [Adj, eq_comm]
  · intro v hv w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      simp [edge_off, Adj]

theorem seat_in_region (a : Fin s.L) (j : Fin s.m) : vote a j ∈ s.region a := by
  simp [in_region, address]

theorem seat_star_active (a : Fin s.L) (j : Fin s.m) :
    starSet s.graph (vote a j) ⊆ s.active := by
  have h := s.region_subset a (s.seat_in_region a j)
  intro v hv
  rcases Finset.mem_insert.mp hv with hv | hv
  · subst v
    exact h
  · have hedge := neighbor_mem.mp hv
    rcases s.active_block.closed _ h v hedge with he | hm
    · subst v
      rw [(s.site a j).noHub] at hedge
      cases hedge
    · exact hm

theorem monitors (a : Fin s.L) (j : Fin s.m) :
    insert (vote a j) (s.peers a j ∪ s.relays a j) ⊆ s.active := by
  intro v hv
  apply s.seat_star_active a j
  rcases Finset.mem_insert.mp hv with he | hm
  · subst v
    exact star_self _ _
  · exact star_neighbors _ _ (neighbor_mem.mpr ((s.site a j).reporterEdges v hm).1)

theorem site_cover (a : Fin s.L) (j : Fin s.m) :
    SiteCover s.graph (vote a j) hub (s.peers a j) (s.relays a j)
      s.active (insert hub s.active) := by
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro v hv
    have ha := s.seat_star_active a j hv
    refine ⟨Finset.mem_insert.mpr (Or.inr ha),?_⟩
    intro w hw
    exact Finset.mem_insert.mpr (s.active_block.closed v ha w (neighbor_mem.mp hw))
  · intro v hv
    exact s.monitors a j (Finset.mem_insert.mpr (Or.inr hv))

theorem parent_region (a : Fin s.L) : insert (center a) (s.xSet a) ⊆ s.region a := by
  intro v hv
  rcases Finset.mem_insert.mp hv with he | hm
  · subst v
    simp [in_region, address]
  · rw [xSet, labels_mem] at hm
    obtain ⟨k,rfl⟩ := hm
    simp [in_region, address]

theorem family_region (a : Fin s.L) (j : Fin s.m) :
    insert (guide a j) (s.ySet a j) ⊆ s.region a := by
  intro v hv
  rcases Finset.mem_insert.mp hv with he | hm
  · subst v
    simp [in_region, address]
  · rw [ySet, labels_mem] at hm
    obtain ⟨k,rfl⟩ := hm
    simp [in_region, address]

theorem families_disjoint (a : Fin s.L) (j k : Fin s.m) (hne : j ≠ k) :
    Disjoint (insert (guide a j) (s.ySet a j)) (insert (guide a k) (s.ySet a k)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases Finset.mem_insert.mp hv with hv | hv
  · subst v
    simp [ySet, labels_mem, hne] at hw
  · rw [ySet, labels_mem] at hv
    obtain ⟨l,rfl⟩ := hv
    simp [ySet, labels_mem, hne] at hw

/-- Total index functions supply harmless defaults off the voter set. -/
def blockIndex (v : Vertex s) : Fin s.L := (address v).getD ⟨0,s.lpos⟩

def voterIndex : Vertex s → Fin s.m
  | .vote _ j => j
  | _ => ⟨0,s.mpos⟩

def block (a : Fin s.L) :
    LearningBlock s.graph hub s.active s.active (insert hub s.active) where
  W := s.region a
  U := s.seats a
  x := center a
  X := s.xSet a
  y v := guide a (s.voterIndex v)
  Y v := s.ySet a (s.voterIndex v)
  C v := s.peers a (s.voterIndex v)
  R v := s.relays a (s.voterIndex v)
  region := s.region_block a
  nonempty := Finset.card_pos.mp (by rw [s.seats_card]; exact s.mpos)
  voters := by
    intro v hv
    rw [seats, labels_mem] at hv
    obtain ⟨j,rfl⟩ := hv
    exact s.seat_in_region a j
  sites := by
    intro v hv
    rw [seats, labels_mem] at hv
    obtain ⟨j,rfl⟩ := hv
    exact s.site a j
  covers := by
    intro v hv
    rw [seats, labels_mem] at hv
    obtain ⟨j,rfl⟩ := hv
    exact s.site_cover a j
  monitored := by
    intro v hv
    rw [seats, labels_mem] at hv
    obtain ⟨j,rfl⟩ := hv
    exact s.monitors a j
  sharedLeaves := s.private_x a
  sharedInside := s.parent_region a
  privateParents := by
    intro v hv
    rw [seats, labels_mem] at hv
    obtain ⟨j,rfl⟩ := hv
    exact s.private_y a j
  privateInside := by
    intro v _
    exact s.family_region a (s.voterIndex v)
  privateDisjoint := by
    intro v hv w hw hne
    rw [seats, labels_mem] at hv hw
    obtain ⟨j,rfl⟩ := hv
    obtain ⟨k,rfl⟩ := hw
    exact s.families_disjoint a j k (fun he => hne (by rw [he]))

theorem independent_group : IndependentGroup s.graph s.group := by
  intro v hv w hw
  rw [group, collect_mem] at hv hw
  obtain ⟨a,ha⟩ := hv
  obtain ⟨a',ha'⟩ := hw
  rw [seats, labels_mem] at ha ha'
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨j',rfl⟩ := ha'
  exact (s.edge_off _ _).mpr (by simp [Adj])

/-- All voters in all blocks are selected before any random draw. -/
def plan : Arrangement s.graph where
  hub := hub
  N := s.hubLeaves
  active := s.active
  P := s.parents
  U := s.group
  tag v := center (s.blockIndex v)
  blocks v := s.block (s.blockIndex v)
  hubLeaves := s.private_hub
  activeRegion := s.active_block
  hasParent := Finset.card_pos.mp (by rw [s.parents_card]; exact s.lpos)
  part := by
    intro v hv w hw
    rw [parents, labels_mem] at hv
    obtain ⟨a,rfl⟩ := hv
    exact (collect_mem s.seats w).mpr ⟨a,hw⟩
  owner := by
    intro v hv
    rw [group, collect_mem] at hv
    obtain ⟨a,ha⟩ := hv
    rw [seats, labels_mem] at ha
    obtain ⟨j,rfl⟩ := ha
    constructor
    · change center a ∈ s.parents
      rw [parents, labels_mem]
      exact ⟨a,rfl⟩
    · change vote a j ∈ s.seats a
      rw [seats, labels_mem]
      exact ⟨j,rfl⟩
  centers := by
    intro v hv
    rw [parents, labels_mem] at hv
    obtain ⟨a,rfl⟩ := hv
    rfl
  disjoint := by
    intro v hv w hw hne
    rw [parents, labels_mem] at hv hw
    obtain ⟨a,rfl⟩ := hv
    obtain ⟨a',rfl⟩ := hw
    exact s.regions_disjoint a a' (fun he => hne (by rw [he]))
  independent := s.independent_group

/-! Neighborhood sizes. The upper bounds avoid any cardinality
    calculation on the space of action profiles or permutations. -/

def centerCap : ℕ := s.X + s.m*(s.g+1) + 1

theorem center_neighbors (a : Fin s.L) :
    neighborSet s.graph (center a) = s.xSet a ∪
      collect (fun j : Fin s.m => insert (vote a j) (s.relays a j)) := by
  ext v
  rw [neighbor_mem, s.edge_on]
  cases v <;> simp [Adj, xSet, relays, labels_mem, collect_mem, eq_comm]

theorem center_bound (a : Fin s.L) : (starSet s.graph (center a)).card ≤ s.centerCap := by
  have h (j : Fin s.m) : (insert (vote a j) (s.relays a j)).card ≤ s.g+1 := by
    have hb := insert_bound (vote a j) (s.relays a j)
    rw [s.relays_card] at hb
    exact hb
  have hc := collect_bound (fun j : Fin s.m => insert (vote a j) (s.relays a j)) (s.g+1) h
  unfold starSet centerCap
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  rw [s.center_neighbors]
  refine (Finset.card_union_le _ _).trans ?_
  rw [s.xSet_card]
  exact Nat.add_le_add_left hc _

theorem voter_bound (a : Fin s.L) (j : Fin s.m) :
    (starSet s.graph (vote a j)).card ≤ s.b + s.g + 3 := by
  have he : starSet s.graph (vote a j) = insert (vote a j) (insert (center a)
      (insert (guide a j) (s.peers a j ∪ s.relays a j))) := by
    ext v
    simp only [starSet, Finset.mem_insert, neighbor_mem, (s.site a j).voterEdges,
      Finset.mem_union]
  rw [he]
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  have h := Finset.card_union_le (s.peers a j) (s.relays a j)
  rw [s.peers_card, s.relays_card] at h
  exact h

theorem block_count (a : Fin s.L) : (s.block a).U.card = s.m := s.seats_card a

theorem block_family_count (a : Fin s.L) (v : Vertex s) :
    ((s.block a).family v).card = s.Y+1 := by
  let j := s.voterIndex v
  change (insert (guide a j) (s.ySet a j)).card = s.Y+1
  rw [Finset.card_insert_of_notMem (privateLeaves_exclude_parent s.graph
    (guide a j) (s.ySet a j) (s.private_y a j).leaves), s.ySet_card]

theorem block_window_count (a : Fin s.L) (v : Vertex s) (hv : v ∈ (s.block a).U) :
    ((s.block a).window v).card = s.b+1 := by
  change v ∈ s.seats a at hv
  rw [seats, labels_mem] at hv
  obtain ⟨j,rfl⟩ := hv
  change (insert (vote a j) (s.peers a j)).card = s.b+1
  have hn : vote a j ∉ s.peers a j := by simp [peers, labels_mem]
  rw [Finset.card_insert_of_notMem hn, s.peers_card]

theorem block_guard_bound (a : Fin s.L) (v : Vertex s) :
    ((s.block a).guard v).card ≤ s.g+3 := by
  let j := s.voterIndex v
  change (insert v (insert (center a) (insert (guide a j) (s.relays a j)))).card ≤ s.g+3
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  refine (insert_bound _ _).trans (Nat.succ_le_succ ?_)
  exact (s.relays_card a j).le

theorem block_races (a : Fin s.L) (v : Vertex s) (hv : v ∈ (s.block a).U) :
    (s.block a).RaceBudget v = 1 / (((s.Y : ℝ)+1)+1) +
      (s.m : ℝ) * (1 / ((s.Y : ℝ)+1)) := by
  unfold LearningBlock.RaceBudget
  rw [Finset.card_insert_of_notMem ((s.block a).voter_not_family v hv)]
  simp only [s.block_family_count, Nat.cast_add, Nat.cast_one, Finset.sum_const,
    nsmul_eq_mul, s.block_count]

theorem block_early (a : Fin s.L) (p : ℝ) :
    (s.block a).earlyLower p = (1-p)^3 * ((s.m : ℝ) * ((1/16) / ((s.Y : ℝ)+1))) := by
  simp only [LearningBlock.earlyLower, s.block_family_count, Nat.cast_add, Nat.cast_one,
    Finset.sum_const, nsmul_eq_mul, s.block_count]

theorem block_late (a : Fin s.L) (v : Vertex s) (hv : v ∈ (s.block a).U) (p : ℝ) :
    (1-p)^2 * ((1/16) / ((s.g : ℝ)+3) - 1 / ((s.b : ℝ)+1)) ≤
      (s.block a).lateLower p v := by
  have hg : 0 < (((s.block a).guard v).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v,Finset.mem_insert_self _ _⟩)
  have hc : (((s.block a).guard v).card : ℝ) ≤ ((s.g+3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (s.block_guard_bound a v)
  rw [Nat.cast_add, Nat.cast_ofNat] at hc
  unfold LearningBlock.lateLower
  rw [s.block_window_count a v hv, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1/16) hg hc) le_rfl)
    (sq_nonneg _)

end Sizes

end SocialLearning.Construction



namespace SocialLearning.Construction

/-! Scalar bounds for the graph construction. `M` bounds the number
    of active vertices plus the hub. `F` bounds the full graph size.
    The two quantities are kept separate in the conditional estimates. -/

open Vertex

theorem unit_power_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {i j : ℕ} (h : i ≤ j) : q^j ≤ q^i := by
  have hsmall : q^(j-i) ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hq hq' (j-i)
  calc
    _ = q^i * q^(j-i) := by rw [← pow_add, Nat.add_sub_of_le h]
    _ ≤ q^i * 1 := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hq i)
    _ = _ := mul_one _

namespace Sizes

variable (s : Sizes)

def hubCost (p : ℝ) : ℝ := 1 / ((1-leafRate p) * ((s.N : ℝ)+1))

def identityCost (p η M : ℝ) : ℝ := M * (M * (M * (2*s.hubCost p))) / η

def exceptionCost (p η M : ℝ) (J : ℕ) : ℝ :=
  s.identityCost p η M + ((J : ℝ) / ((s.X : ℝ)+1) +
    M * (2*leafRate p ^ J + 2*s.hubCost p))

def wrongCost (p η M F : ℝ) (K J : ℕ) : ℝ :=
  s.identityCost p η M + (s.L : ℝ) * ((J : ℝ) / ((s.X : ℝ)+1) +
    F * (2*leafRate p ^ J) / (1-p)) +
    ((s.L : ℝ)*(s.m : ℝ)) * voterBudget s.b s.g K

/-- Sufficient inequalities involving only the seven size parameters,
    the signal accuracy, the target, and the numerical thresholds. -/
structure Tests (p ε η z r M F : ℝ) (K H J : ℕ) : Prop where
  tolerance : 0 < η
  factor : 0 ≤ r
  capacityBound : (s.capacity : ℝ)+1 ≤ M
  totalBound : M + (s.N : ℝ) ≤ F
  decision : (p * (1-p)^K + η) * M^3 < (1-p)^3
  shared : 24 < (1-p) * ((1-leafRate p) * ((s.X : ℝ)+1))
  band : 6*H ≤ s.b+1
  width : s.b+s.g+3+1 ≤ 8*H
  privateSize : 64 * (s.centerCap : ℝ) <
    (1-p)^4 * ((1-leafRate p) * ((s.Y : ℝ)+1))
  races : 1 / (((s.Y : ℝ)+1)+1) + (s.m : ℝ) * (1 / ((s.Y : ℝ)+1)) ≤ 1/24
  late : z ≤ (1-p)^2 * ((1/16) / ((s.g : ℝ)+3) - 1 / ((s.b : ℝ)+1))
  early : z ≤ (1-p)^3 * ((s.m : ℝ) * ((1/16) / ((s.Y : ℝ)+1)))
  exceptions : 1-z + s.exceptionCost p η M J ≤ r
  wrong : s.wrongCost p η M F K J ≤ 1/2
  comparison : F * (2 * r^s.L) < ε * ((1-p) * (1-1/2))

theorem scope_cap {M : ℝ} (hc : (s.capacity : ℝ)+1 ≤ M)
    (D : Finset (Vertex s)) (hd : D ⊆ s.active) :
    ((insert (hub : Vertex s) D).card : ℝ) ≤ M := by
  have hh : (insert (hub : Vertex s) D).card ≤ s.capacity+1 :=
    (insert_bound _ _).trans (Nat.succ_le_succ
      ((Finset.card_le_card hd).trans s.active_bound))
  have hh' : ((insert (hub : Vertex s) D).card : ℝ) ≤ ((s.capacity+1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hh
  rw [Nat.cast_add, Nat.cast_one] at hh'
  exact hh'.trans hc

theorem full_cap {M F : ℝ} (hc : (s.capacity : ℝ)+1 ≤ M)
    (hf : M + (s.N : ℝ) ≤ F) : (Fintype.card (Vertex s) : ℝ) ≤ F := by
  have hh : (Fintype.card (Vertex s) : ℝ) ≤ ((s.capacity+1+s.N : ℕ) : ℝ) :=
    Nat.cast_le.mpr s.full_bound
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hh
  exact hh.trans ((add_le_add hc le_rfl).trans hf)

theorem hubCost_nonneg (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) :
    0 ≤ s.hubCost p := by
  exact div_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr (leafRate_bounds p hp hp').2.le)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one))

theorem identity_cost_bound (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) {M : ℝ} (hc : (s.capacity : ℝ)+1 ≤ M)
    (R : Finset (Vertex s)) (hr : (R.card : ℝ) ≤ M) :
    identityBudget p η R s.active s.active s.hubLeaves ≤ s.identityCost p η M := by
  have h0 : (s.active.card : ℝ) ≤ (s.capacity : ℝ) := Nat.cast_le.mpr s.active_bound
  have h1 := (add_le_add h0 (le_refl (1 : ℝ))).trans hc
  have h2 : (s.active.card : ℝ) ≤ M := (le_add_of_nonneg_right zero_le_one).trans h1
  have hm : 0 ≤ M := (Nat.cast_nonneg _).trans h2
  have hn : 0 ≤ (s.active.card : ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hu : 0 ≤ 2*s.hubCost p := mul_nonneg (by norm_num) (s.hubCost_nonneg p hp hp')
  have h3 := mul_le_mul_of_nonneg_right h1 hu
  have h4 := mul_le_mul h2 h3 (mul_nonneg hn hu) hm
  unfold identityBudget identityCost
  rw [s.hubLeaves_card]
  apply div_le_div_of_nonneg_right _ hη
  exact mul_le_mul hr h4 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hn hu)) hm

theorem exception_cost_bound (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) {M : ℝ} (hc : (s.capacity : ℝ)+1 ≤ M)
    (J : ℕ) (a : Fin s.L) :
    (s.block a).exceptionBudget p η J s.hubLeaves ≤ s.exceptionCost p η M J := by
  have hr := s.scope_cap hc (s.region a) (s.region_subset a)
  have hx : (s.block a).X.card = s.X := s.xSet_card a
  have hu : 0 ≤ 2*leafRate p ^ J := mul_nonneg (by norm_num)
    (pow_nonneg (leafRate_bounds p hp hp').1.le _)
  have hv : 0 ≤ 2*s.hubCost p := mul_nonneg (by norm_num) (s.hubCost_nonneg p hp hp')
  unfold LearningBlock.exceptionBudget exceptionCost
  refine add_le_add (s.identity_cost_bound p hp hp' η hη hc _ hr) ?_
  unfold LearningBlock.parentBudget
  rw [hx, s.hubLeaves_card]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (add_nonneg hu hv))

theorem wrong_cost_bound (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) {M F : ℝ} (hc : (s.capacity : ℝ)+1 ≤ M)
    (hf : M + (s.N : ℝ) ≤ F) (K J : ℕ) :
    s.plan.wrongBudget p η K J ≤ s.wrongCost p η M F K J := by
  have hX (j : Vertex s) : (s.plan.blocks j).X.card = s.X := s.xSet_card (s.blockIndex j)
  have hb (i : Vertex s) : ((s.plan.blocks (s.plan.tag i)).C i).card = s.b :=
    s.peers_card (s.blockIndex (s.plan.tag i)) (s.voterIndex i)
  have hg (i : Vertex s) : ((s.plan.blocks (s.plan.tag i)).R i).card = s.g :=
    s.relays_card (s.blockIndex (s.plan.tag i)) (s.voterIndex i)
  have hl : s.plan.P.card = s.L := s.parents_card
  have hu : (s.plan.U.card : ℝ) ≤ (s.L : ℝ)*(s.m : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr s.group_card
  have hr := s.scope_cap hc s.active (fun _ h => h)
  have htail : 0 ≤ 2*leafRate p ^ J := mul_nonneg (by norm_num)
    (pow_nonneg (leafRate_bounds p hp hp').1.le J)
  have hv : 0 ≤ voterBudget s.b s.g K := by
    unfold voterBudget pairBudget
    positivity
  unfold Arrangement.wrongBudget wrongCost
  simp only [firstParentBudget, hX, hb, hg, Finset.sum_const, nsmul_eq_mul, hl]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_right hu hv)
  · exact s.identity_cost_bound p hp hp' η hη hc _ hr
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (s.full_cap hc hf) htail) (sub_nonneg.mpr hp')

namespace Tests

variable {s : Sizes} {p ε η z r M F : ℝ} {K H J : ℕ}

theorem decisions (q : s.Tests p ε η z r M F K H J) (hp : 1/2 < p) (hp' : p < 1) :
    DecisionBudget p η (insert (hub : Vertex s) s.active) K := by
  have hM : 1 ≤ M := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans q.capacityBound
  have hcap := s.scope_cap q.capacityBound s.active (fun _ h => h)
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
  have hn : 0 ≤ p * (1-p)^K + η :=
    add_nonneg (mul_nonneg hp0 (pow_nonneg hq K)) q.tolerance.le
  intro m hm
  have hle : m+1 ≤ 3 := by omega
  have hpow := (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap (m+1)).trans
    (pow_le_pow_right₀ hM hle)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow hn)
    (lt_of_lt_of_le q.decision (unit_power_le hq (sub_le_self _ hp0) hle))

theorem block_tests (q : s.Tests p ε η z r M F K H J) (hp : 1/2 < p) (hp' : p < 1)
    (a : Fin s.L) : (s.block a).SizeTests p η K H := by
  refine ⟨q.decisions hp hp', ?_, ?_, ?_, ?_, ?_⟩
  · have hx : (s.block a).X.card = s.X := s.xSet_card a
    rw [hx]
    exact q.shared
  · intro i hi
    rw [s.block_window_count a i hi]
    exact q.band
  · intro i hi
    change i ∈ s.seats a at hi
    rw [seats, labels_mem] at hi
    obtain ⟨j,rfl⟩ := hi
    exact (Nat.succ_le_succ (s.voter_bound a j)).trans q.width
  · intro i _
    have hy : ((s.block a).Y i).card = s.Y := s.ySet_card a (s.voterIndex i)
    have hx : ((starSet s.graph (s.block a).x).card : ℝ) ≤ (s.centerCap : ℝ) :=
      Nat.cast_le.mpr (s.center_bound a)
    rw [hy]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by norm_num)) q.privateSize
  · intro i hi
    rw [s.block_races a i hi]
    exact q.races

/-- All the probability estimates for this graph follow from the scalar
    tests. The upper bound on the probability of a bad event in the wrong
    state is one half, which suffices for the strict comparison. -/
theorem fits (q : s.Tests p ε η z r M F K H J) (hp : 1/2 < p) (hp' : p < 1)
    (hε : 0 < ε) : s.plan.Fits p ε η z r K H J := by
  refine ⟨q.tolerance, q.factor, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    exact q.block_tests hp hp' (s.blockIndex j)
  · intro j _ i hi
    exact q.late.trans (s.block_late (s.blockIndex j) i hi p)
  · intro j _
    exact q.early.trans (le_of_eq (s.block_early (s.blockIndex j) p).symm)
  · intro j _
    have h := s.exception_cost_bound p hp hp'.le η q.tolerance.le q.capacityBound J
      (s.blockIndex j)
    exact (add_le_add (le_refl (1-z)) h).trans q.exceptions
  · have hw := (s.wrong_cost_bound p hp hp'.le η q.tolerance.le q.capacityBound
      q.totalBound K J).trans q.wrong
    have hL : s.plan.P.card = s.L := s.parents_card
    have hpow : 0 ≤ 2*r^s.L := mul_nonneg (by norm_num) (pow_nonneg q.factor _)
    have hdrop : (1-ε)*(2*r^s.L) ≤ 2*r^s.L := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hε.le) hpow
    rw [hL]
    calc
      _ ≤ (Fintype.card (Vertex s) : ℝ) * (2*r^s.L) :=
        mul_le_mul_of_nonneg_left hdrop (Nat.cast_nonneg _)
      _ ≤ F * (2*r^s.L) := mul_le_mul_of_nonneg_right
        (s.full_cap q.capacityBound q.totalBound) hpow
      _ < ε * ((1-p)*(1-1/2)) := q.comparison
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_sub (le_refl (1 : ℝ)) hw) (sub_nonneg.mpr hp'.le)) hε.le

end Tests
end Sizes

/-! A single polynomial family, independent of the signal accuracy.
    Taking the parameter to be a multiple of 720 permits a finite
    geometric estimate with the same power bound at every larger scale. -/

def parameters (n : ℕ) (hn : 0 < n) : Sizes where
  L := n^16
  m := n^5
  X := n^18
  Y := n^19
  g := n^12
  b := 6*n^24
  N := n^320
  lpos := pow_pos hn _
  mpos := pow_pos hn _

def decay (t : ℝ) (j : ℕ) : ℝ := 1 / t^j

theorem decay_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < decay t j :=
  div_pos zero_lt_one (pow_pos ht _)

theorem decay_anti {t : ℝ} (ht : 1 ≤ t) {i j : ℕ} (h : i ≤ j) :
    decay t j ≤ decay t i := by
  exact div_le_div_of_nonneg_left zero_le_one
    (pow_pos (lt_of_lt_of_le zero_lt_one ht) _) (pow_le_pow_right₀ ht h)

theorem decay_times {t : ℝ} (ht : 0 < t) (j : ℕ) : decay t j * t^j = 1 := by
  unfold decay
  exact div_mul_cancel₀ _ (ne_of_gt (pow_pos ht _))

theorem decay_inv (t : ℝ) (j : ℕ) : (decay t j)⁻¹ = t^j := by
  rw [decay, one_div, inv_inv]

theorem mul_decay_div (c t : ℝ) (j : ℕ) : c * decay t j = c / t^j := by
  rw [decay, ← mul_div_assoc, mul_one]

theorem mul_decay {t : ℝ} (ht : 0 < t) (i j : ℕ) :
    t^i * decay t (i+j) = decay t j := by
  rw [mul_decay_div]
  apply (div_eq_iff (ne_of_gt (pow_pos ht _))).mpr
  rw [pow_add, mul_left_comm, decay_times ht, mul_one]

theorem absorb_decay {t c : ℝ} (ht : 1 ≤ t) (hc : c ≤ t) (i j : ℕ) (h : 1+i ≤ j) :
    c * decay t j ≤ decay t i := by
  have ht' := lt_of_lt_of_le zero_lt_one ht
  calc
    _ ≤ t * decay t j := mul_le_mul_of_nonneg_right hc (decay_pos ht' _).le
    _ ≤ t * decay t (1+i) := mul_le_mul_of_nonneg_left (decay_anti ht h) ht'.le
    _ = _ := by simpa only [pow_one] using mul_decay ht' 1 i

/-- An elementary geometric bound. It is uniform in the base, including
    when the base itself depends on the graph size. -/
theorem contraction (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (m : ℕ) :
    r^m * (1 + (m : ℝ)*(1-r)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr m)).trans ih
    have h1 := mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hr')
    have h2 := mul_le_mul_of_nonneg_right hr'
      (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hr'))
    linarith only [h1, h2]

/-- Two applications of the reciprocal decay bound absorb a factor
    `720*k`. Raising the result to the 360th power gives the desired
    polynomial domination of the exponential tail. -/
theorem polynomial_tail (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (k : ℕ) (hk : 0 < (k : ℝ)) (hsize : 720 ≤ (1-r)^2*(k : ℝ)) :
    r^(k*720) ≤ decay ((k*720 : ℕ) : ℝ) 360 := by
  have ht : 0 < ((k*720 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_pos hk (by norm_num)
  have hu := mul_nonneg hk.le (sub_nonneg.mpr hr')
  have hs : ((k*720 : ℕ) : ℝ) ≤ (1+(k : ℝ)*(1-r))^2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (k : ℝ) * ((1-r)^2*(k : ℝ)) := mul_le_mul_of_nonneg_left hsize hk.le
      _ = ((k : ℝ)*(1-r))^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ hu (le_add_of_nonneg_left zero_le_one) 2
  have hb := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr k) (add_nonneg zero_le_one hu))
    (contraction r hr hr' k) 2
  rw [one_pow] at hb
  have hsmall : ((k*720 : ℕ) : ℝ) * (r^k)^2 ≤ 1 := by
    calc
      _ ≤ (1+(k : ℝ)*(1-r))^2 * (r^k)^2 :=
        mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = (r^k * (1+(k : ℝ)*(1-r)))^2 := by rw [mul_pow, mul_comm]
      _ ≤ 1 := hb
  have hp := pow_le_pow_left₀ (mul_nonneg ht.le (sq_nonneg _)) hsmall 360
  rw [mul_pow, ← pow_mul, ← pow_mul, one_pow] at hp
  unfold decay
  apply (le_div_iff₀ (pow_pos ht _)).mpr
  rw [mul_comm]
  exact hp

/-- All lower thresholds can depend on the fixed signal accuracy and
    target. The graph sizes themselves depend only on `n`. -/
structure Scale (p ε : ℝ) (n : ℕ) : Prop where
  half : 1/2 < p
  imperfect : p < 1
  epsilon : 0 < ε
  large : 1000 ≤ (n : ℝ)
  signal : 256 < (1-p)^4 * ((1-leafRate p)*(n : ℝ))
  target : 4 < ε * ((1-p)*(n : ℝ))
  tail : leafRate p ^ n ≤ decay (n : ℝ) 360

theorem sufficiently_large (p ε : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Scale p ε (k*720) := by
  have hq := sub_pos.mpr hp'
  obtain ⟨hr,hr'⟩ := leafRate_bounds p hp hp'.le
  have hd := sub_pos.mpr hr'
  have hD := mul_pos (pow_pos hq 4) hd
  have hE := mul_pos hε hq
  have hδ := pow_pos hd 2
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt
    (max (1000 : ℝ) (max (256 / ((1-p)^4 * (1-leafRate p)))
      (max (4 / (ε*(1-p))) (720 / (1-leafRate p)^2))))
  refine ⟨k₀, ?_⟩
  intro k hle
  have hk := lt_of_lt_of_le hk₀ (show (k₀ : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hle)
  obtain ⟨hl,ha⟩ := max_lt_iff.mp hk
  obtain ⟨hs,hb⟩ := max_lt_iff.mp ha
  obtain ⟨ht,htail⟩ := max_lt_iff.mp hb
  have hkn : (k : ℝ) ≤ ((k*720 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  refine ⟨hp,hp',hε,hl.le.trans hkn,?_,?_,?_⟩
  · have h := (div_lt_iff₀ hD).mp (lt_of_lt_of_le hs hkn)
    rw [mul_comm, mul_assoc] at h
    exact h
  · have h := (div_lt_iff₀ hE).mp (lt_of_lt_of_le ht hkn)
    rw [mul_comm, mul_assoc] at h
    exact h
  · have h := (div_lt_iff₀ hδ).mp htail
    rw [mul_comm] at h
    exact polynomial_tail (leafRate p) hr.le hr'.le k (by linarith only [hl]) h.le

namespace Scale

variable {p ε : ℝ} {n : ℕ} (a : Scale p ε n)
include a

theorem pos : 0 < (n : ℝ) := by linarith only [a.large]

theorem base : 1 ≤ (n : ℝ) := by linarith only [a.large]

theorem npos : 0 < n := Nat.cast_pos.mp a.pos

def sizes : Sizes := parameters n a.npos

theorem pnonneg : 0 ≤ p := by linarith only [a.half]

theorem qpos : 0 < 1-p := sub_pos.mpr a.imperfect

theorem dpos : 0 < 1-leafRate p := sub_pos.mpr (leafRate_bounds p a.half a.imperfect.le).2

theorem rate_half : 1/2 ≤ leafRate p := by
  unfold leafRate
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) a.pnonneg) a.qpos.le)

theorem power_le (i j : ℕ) (h : i ≤ j) : (n : ℝ)^i ≤ (n : ℝ)^j :=
  pow_le_pow_right₀ a.base h

theorem big (i : ℕ) (hi : 1 ≤ i) : 1000 ≤ (n : ℝ)^i := by
  have h := a.power_le 1 i hi
  rw [pow_one] at h
  exact a.large.trans h

theorem small (i : ℕ) (hi : 1 ≤ i) : decay (n : ℝ) i ≤ 1/1000 :=
  div_le_div_of_nonneg_left zero_le_one (by norm_num) (a.big i hi)

theorem qd (i : ℕ) (hi : i ≤ 4) :
    256 < (1-p)^i * ((1-leafRate p)*(n : ℝ)) := by
  exact lt_of_lt_of_le a.signal (mul_le_mul_of_nonneg_right
    (unit_power_le a.qpos.le (sub_le_self _ a.pnonneg) hi) (mul_nonneg a.dpos.le a.pos.le))

theorem q_big (i : ℕ) (hi : i ≤ 4) : 256 < (1-p)^i * (n : ℝ) := by
  have hr := (leafRate_bounds p a.half a.imperfect.le).1
  have h : (1-leafRate p)*(n : ℝ) ≤ (n : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hr.le) a.pos.le
  exact lt_of_lt_of_le (a.qd i hi) (mul_le_mul_of_nonneg_left h (pow_nonneg a.qpos.le _))

theorem d_big : 1 ≤ (1-leafRate p)*(n : ℝ) := by
  have h := a.qd 0 (by decide)
  rw [pow_zero, one_mul] at h
  linarith only [h]

theorem inverse_q : (1-p)⁻¹ ≤ (n : ℝ) := by
  have h := a.q_big 1 (by decide)
  rw [pow_one] at h
  rw [← one_div]
  apply (div_le_iff₀ a.qpos).mpr
  linarith only [h]

theorem factor : 0 ≤ 1-decay (n : ℝ) 15 := by
  linarith only [a.small 15 (by decide)]

/-- There are `n^16` blocks. A loss of `1/n^15` per block yields an
    upper bound of one half to the power `n`, hence the same polynomial
    bound already proved for the leaf tail. -/
theorem block_power :
    (1-decay (n : ℝ) 15)^(n^16) ≤ decay (n : ℝ) 360 := by
  have hc := contraction (1-decay (n : ℝ) 15) a.factor
    (sub_le_self _ (decay_pos a.pos 15).le) (n^15)
  have hs : (n : ℝ)^15 * decay (n : ℝ) 15 = 1 :=
    (mul_comm _ _).trans (decay_times a.pos 15)
  rw [Nat.cast_pow, show 1-(1-decay (n : ℝ) 15) = decay (n : ℝ) 15 by ring, hs] at hc
  have hh : (1-decay (n : ℝ) 15)^(n^15) ≤ 1/2 := by linarith only [hc]
  rw [show n^16 = n^15*n from pow_succ n 15, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg a.factor _) (hh.trans a.rate_half) n).trans a.tail

/-- The total number of active vertices plus the hub is at most `n^46`. -/
theorem capacity_test : (a.sizes.capacity : ℝ)+1 ≤ (n : ℝ)^46 := by
  simp only [Sizes.capacity, sizes, parameters, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  let t : ℝ := n
  have h (j : ℕ) (hj : j ≤ 45) : t^j ≤ t^45 := a.power_le j 45 hj
  have h0 : 1 ≤ t^45 := by simpa only [pow_zero] using h 0 (by decide)
  have h13 : 13 ≤ t := by exact le_trans (by norm_num) a.large
  calc
    _ = t^34 + t^40 + 6*t^45 + t^33 + t^21 + t^21 + t^16 + 1 := by ring
    _ ≤ 13*t^45 := by
      linarith only [h0, h 34 (by decide), h 40 (by decide), h 33 (by decide),
        h 21 (by decide), h 16 (by decide)]
    _ ≤ t*t^45 := mul_le_mul_of_nonneg_right h13 (pow_nonneg a.pos.le _)
    _ = _ := by rw [mul_comm, ← pow_succ]

theorem total_test : (n : ℝ)^46 + (a.sizes.N : ℝ) ≤ (n : ℝ)^321 := by
  simp only [sizes, parameters, Nat.cast_pow]
  have h2 : 2 ≤ (n : ℝ) := by linarith only [a.large]
  calc
    _ ≤ 2*(n : ℝ)^320 := by linarith only [a.power_le 46 320 (by decide)]
    _ ≤ (n : ℝ)*(n : ℝ)^320 :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg a.pos.le _)
    _ = _ := by rw [mul_comm, ← pow_succ]

theorem decision_test :
    (p*(1-p)^n + decay (n : ℝ) 144) * ((n : ℝ)^46)^3 < (1-p)^3 := by
  have hqr : 1-p ≤ leafRate p := by linarith only [a.half, a.rate_half]
  have hq := (pow_le_pow_left₀ a.qpos.le hqr n).trans a.tail
  have hpq : p*(1-p)^n ≤ decay (n : ℝ) 144 := by
    calc
      _ ≤ 1*(1-p)^n := mul_le_mul_of_nonneg_right a.imperfect.le (pow_nonneg a.qpos.le _)
      _ ≤ _ := by rw [one_mul]; exact hq.trans (decay_anti a.base (by decide))
  calc
    _ ≤ (decay (n : ℝ) 144 + decay (n : ℝ) 144) * ((n : ℝ)^46)^3 :=
      mul_le_mul_of_nonneg_right (add_le_add hpq le_rfl)
        (pow_nonneg (pow_nonneg a.pos.le _) _)
    _ = 2 * ((n : ℝ)^138 * decay (n : ℝ) 144) := by ring
    _ = 2 * decay (n : ℝ) 6 := by
      rw [show (n : ℝ)^138 * decay (n : ℝ) 144 = decay (n : ℝ) 6 from
        mul_decay a.pos 138 6]
    _ ≤ 2 * decay (n : ℝ) 1 := mul_le_mul_of_nonneg_left
      (decay_anti a.base (by decide)) (by norm_num)
    _ < _ := by
      rw [mul_decay_div, pow_one]
      apply (div_lt_iff₀ a.pos).mpr
      linarith only [a.q_big 3 (by decide)]

theorem shared_test : 24 < (1-p) * ((1-leafRate p) * ((a.sizes.X : ℝ)+1)) := by
  simp only [sizes, parameters, Nat.cast_pow]
  have h := a.qd 1 (by decide)
  rw [pow_one] at h
  have hx := a.power_le 1 18 (by decide)
  rw [pow_one] at hx
  have hle : (n : ℝ) ≤ (n : ℝ)^18+1 := hx.trans (le_add_of_nonneg_right zero_le_one)
  exact lt_of_lt_of_le (show 24 < (1-p)*((1-leafRate p)*(n : ℝ)) by linarith only [h])
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle a.dpos.le) a.qpos.le)

theorem width_test : a.sizes.b + a.sizes.g + 3 + 1 ≤ 8*n^24 := by
  have hr : ((6*n^24 + n^12 + 3 + 1 : ℕ) : ℝ) ≤ ((8*n^24 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    linarith only [a.power_le 12 24 (by decide), a.big 24 (by decide)]
  exact Nat.cast_le.mp hr

theorem private_test : 64 * (a.sizes.centerCap : ℝ) <
    (1-p)^4 * ((1-leafRate p) * ((a.sizes.Y : ℝ)+1)) := by
  have hc : (a.sizes.centerCap : ℝ) ≤ 4*(n : ℝ)^18 := by
    simp only [Sizes.centerCap, sizes, parameters, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_one]
    calc
      _ = (n : ℝ)^18 + (n : ℝ)^17 + (n : ℝ)^5 + 1 := by ring
      _ ≤ _ := by linarith only [a.power_le 17 18 (by decide),
        a.power_le 5 18 (by decide), a.big 18 (by decide)]
  have hy : (a.sizes.Y : ℝ) = (n : ℝ)^19 := by simp only [sizes, parameters, Nat.cast_pow]
  rw [hy]
  calc
    _ ≤ 64*(4*(n : ℝ)^18) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = 256*(n : ℝ)^18 := by ring
    _ < ((1-p)^4 * ((1-leafRate p)*(n : ℝ))) * (n : ℝ)^18 :=
      mul_lt_mul_of_pos_right a.signal (pow_pos a.pos _)
    _ = (1-p)^4 * ((1-leafRate p)*(n : ℝ)^19) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) a.dpos.le)
      (pow_nonneg a.qpos.le _)

theorem race_test : 1 / (((a.sizes.Y : ℝ)+1)+1) +
    (a.sizes.m : ℝ) * (1 / ((a.sizes.Y : ℝ)+1)) ≤ 1/24 := by
  simp only [sizes, parameters, Nat.cast_pow]
  have h1 : 1 / (((n : ℝ)^19+1)+1) ≤ decay (n : ℝ) 1 := by
    rw [decay, pow_one]
    apply div_le_div_of_nonneg_left zero_le_one a.pos
    have h := a.power_le 1 19 (by decide)
    rw [pow_one] at h
    linarith only [h]
  have h2 : (n : ℝ)^5 * (1 / ((n : ℝ)^19+1)) ≤ decay (n : ℝ) 1 := by
    calc
      _ ≤ (n : ℝ)^5 * decay (n : ℝ) 19 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (pow_pos a.pos _)
          (le_add_of_nonneg_right zero_le_one)) (pow_nonneg a.pos.le _)
      _ = decay (n : ℝ) 14 := mul_decay a.pos 5 14
      _ ≤ _ := decay_anti a.base (by decide)
  linarith only [h1, h2, a.small 1 (by decide)]

theorem clique_discount (j : ℕ) (hj : j ≤ 24) :
    1 / (6*(n : ℝ)^24+1) ≤ decay (n : ℝ) j := by
  apply div_le_div_of_nonneg_left zero_le_one (pow_pos a.pos _)
  linarith only [a.power_le j 24 hj, pow_nonneg a.pos.le 24]

theorem late_test : 2*decay (n : ℝ) 15 ≤
    (1-p)^2 * ((1/16) / ((a.sizes.g : ℝ)+3) - 1 / ((a.sizes.b : ℝ)+1)) := by
  simp only [sizes, parameters, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h12 := a.big 12 (by decide)
  have hpos : 0 < (n : ℝ)^12+3 := by linarith only [h12]
  have hfirst : 2*decay (n : ℝ) 14 ≤ (1/16) / ((n : ℝ)^12+3) := by
    rw [mul_decay_div]
    apply (div_le_div_iff₀ (pow_pos a.pos 14) hpos).mpr
    calc
      _ ≤ 4*(n : ℝ)^12 := by linarith only [h12]
      _ ≤ (1/16)*((n : ℝ)^12*(n : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left (show 64 ≤ (n : ℝ) by linarith only [a.large])
          (pow_nonneg a.pos.le 12)
        linarith only [h]
      _ ≤ _ := by
        rw [← pow_succ]
        exact mul_le_mul_of_nonneg_left (a.power_le 13 14 (by decide)) (by norm_num)
  have hgap : decay (n : ℝ) 14 ≤ (1/16) / ((n : ℝ)^12+3) - 1 / (6*(n : ℝ)^24+1) := by
    linarith only [hfirst, a.clique_discount 14 (by decide)]
  have hq : 2 ≤ (1-p)^2*(n : ℝ) := by linarith only [a.q_big 2 (by decide)]
  have hm : (n : ℝ) * decay (n : ℝ) 15 = decay (n : ℝ) 14 := by
    simpa only [pow_one] using mul_decay a.pos 1 14
  calc
    _ ≤ ((1-p)^2*(n : ℝ))*decay (n : ℝ) 15 :=
      mul_le_mul_of_nonneg_right hq (decay_pos a.pos _).le
    _ = (1-p)^2 * decay (n : ℝ) 14 := by rw [mul_assoc, hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (sq_nonneg _)

theorem early_test : 2*decay (n : ℝ) 15 ≤
    (1-p)^3 * ((a.sizes.m : ℝ) * ((1/16) / ((a.sizes.Y : ℝ)+1))) := by
  simp only [sizes, parameters, Nat.cast_pow]
  have h19 := a.big 19 (by decide)
  have hpos : 0 < (n : ℝ)^19+1 := by linarith only [h19]
  rw [mul_decay_div, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos a.pos 15) hpos).mpr
  calc
    _ ≤ 4*(n : ℝ)^19 := by linarith only [h19]
    _ ≤ ((1-p)^3*(n : ℝ))*((n : ℝ)^19/16) := by
      have h := mul_le_mul_of_nonneg_right
        (show 64 ≤ (1-p)^3*(n : ℝ) by linarith only [a.q_big 3 (by decide)])
        (div_nonneg (pow_nonneg a.pos.le 19) (by norm_num : (0 : ℝ) ≤ 16))
      linarith only [h]
    _ = _ := by ring

/-- The hub has many more private leaves than the combined size of
    the blocks, even after accounting for conditional amplification. -/
theorem hub_small : a.sizes.hubCost p ≤ decay (n : ℝ) 319 := by
  simp only [Sizes.hubCost, sizes, parameters, Nat.cast_pow]
  apply div_le_div_of_nonneg_left zero_le_one (pow_pos a.pos _)
  calc
    _ = 1*(n : ℝ)^319 := (one_mul _).symm
    _ ≤ ((1-leafRate p)*(n : ℝ))*(n : ℝ)^319 :=
      mul_le_mul_of_nonneg_right a.d_big (pow_nonneg a.pos.le _)
    _ = (1-leafRate p)*(n : ℝ)^320 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) a.dpos.le

theorem identity_small :
    a.sizes.identityCost p (decay (n : ℝ) 144) ((n : ℝ)^46) ≤ decay (n : ℝ) 17 := by
  let t : ℝ := n
  have hm : 0 ≤ t^46 := pow_nonneg a.pos.le _
  have h2 : 2 ≤ t := le_trans (by norm_num) a.large
  unfold Sizes.identityCost
  calc
    _ ≤ t^46 * (t^46 * (t^46 * (2*decay t 319))) / decay t 144 := by
      apply div_le_div_of_nonneg_right _ (decay_pos a.pos _).le
      apply mul_le_mul_of_nonneg_left _ hm
      apply mul_le_mul_of_nonneg_left _ hm
      apply mul_le_mul_of_nonneg_left _ hm
      exact mul_le_mul_of_nonneg_left a.hub_small (by norm_num)
    _ = 2 * (t^282 * decay t 319) := by
      rw [div_eq_mul_inv, decay_inv]
      ring
    _ = 2 * decay t 37 := by
      rw [show t^282 * decay t 319 = decay t 37 from mul_decay a.pos 282 37]
    _ ≤ _ := absorb_decay a.base h2 17 37 (by decide)

theorem sample_small : (n : ℝ) / ((a.sizes.X : ℝ)+1) ≤ decay (n : ℝ) 17 := by
  simp only [sizes, parameters, Nat.cast_pow]
  calc
    _ ≤ (n : ℝ) / (n : ℝ)^18 := div_le_div_of_nonneg_left a.pos.le
      (pow_pos a.pos _) (le_add_of_nonneg_right zero_le_one)
    _ = (n : ℝ)^1 * decay (n : ℝ) 18 := by rw [pow_one, mul_decay_div]
    _ = _ := mul_decay a.pos 1 17

theorem truthful_tail_small :
    (n : ℝ)^46 * (2*leafRate p ^ n + 2*a.sizes.hubCost p) ≤ decay (n : ℝ) 17 := by
  have htail : leafRate p ^ n ≤ decay (n : ℝ) 319 :=
    a.tail.trans (decay_anti a.base (by decide))
  have h4 : 4 ≤ (n : ℝ) := by linarith only [a.large]
  calc
    _ ≤ (n : ℝ)^46 * (2*decay (n : ℝ) 319 + 2*decay (n : ℝ) 319) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg a.pos.le _)
      exact add_le_add (mul_le_mul_of_nonneg_left htail (by norm_num))
        (mul_le_mul_of_nonneg_left a.hub_small (by norm_num))
    _ = 4 * ((n : ℝ)^46 * decay (n : ℝ) 319) := by ring
    _ = 4 * decay (n : ℝ) 273 := by
      rw [show (n : ℝ)^46 * decay (n : ℝ) 319 = decay (n : ℝ) 273 from
        mul_decay a.pos 46 273]
    _ ≤ _ := absorb_decay a.base h4 17 273 (by decide)

theorem exception_small :
    a.sizes.exceptionCost p (decay (n : ℝ) 144) ((n : ℝ)^46) n ≤ decay (n : ℝ) 15 := by
  unfold Sizes.exceptionCost
  have h3 : 3 ≤ (n : ℝ) := by linarith only [a.large]
  calc
    _ ≤ decay (n : ℝ) 17 + (decay (n : ℝ) 17 + decay (n : ℝ) 17) :=
      add_le_add a.identity_small (add_le_add a.sample_small a.truthful_tail_small)
    _ = 3 * decay (n : ℝ) 17 := by ring
    _ ≤ _ := absorb_decay a.base h3 15 17 (by decide)

theorem wrong_tail_small :
    (n : ℝ)^321 * (2*leafRate p ^ n) / (1-p) ≤ decay (n : ℝ) 17 := by
  have h2 : 2 ≤ (n : ℝ) := by linarith only [a.large]
  rw [div_eq_mul_inv]
  calc
    _ ≤ (n : ℝ)^321 * (2 * decay (n : ℝ) 360) * (n : ℝ) := by
      refine mul_le_mul ?_ a.inverse_q (inv_nonneg.mpr a.qpos.le) ?_
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.tail (by norm_num))
          (pow_nonneg a.pos.le _)
      · exact mul_nonneg (pow_nonneg a.pos.le _)
          (mul_nonneg (by norm_num) (decay_pos a.pos _).le)
    _ = 2 * ((n : ℝ)^322 * decay (n : ℝ) 360) := by ring
    _ = 2 * decay (n : ℝ) 38 := by
      rw [show (n : ℝ)^322 * decay (n : ℝ) 360 = decay (n : ℝ) 38 from
        mul_decay a.pos 322 38]
    _ ≤ _ := absorb_decay a.base h2 17 38 (by decide)

/-- The triangular timing loss for each extra parent is at most
    `n^(-22)`. The clique has more than `n^22` members as well. -/
theorem pair_small : pairBudget (n^12) n ≤ decay (n : ℝ) 22 := by
  unfold pairBudget
  rw [Nat.cast_pow]
  have ht := a.pos
  have h12 := pow_pos ht 12
  have h1 : (n : ℝ)^12 ≤ (n : ℝ)^12+1 := le_add_of_nonneg_right zero_le_one
  have h2 : (n : ℝ)^12 ≤ ((n : ℝ)^12+1)+1 := h1.trans (le_add_of_nonneg_right zero_le_one)
  have hprod := mul_le_mul h1 h2 h12.le (h12.le.trans h1)
  have hd : 0 < 2 * (((n : ℝ)^12+1)*(((n : ℝ)^12+1)+1)) := by positivity
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ (n : ℝ)*(2*(n : ℝ)) := mul_le_mul_of_nonneg_left
      (by linarith only [a.base]) ht.le
    _ = (decay (n : ℝ) 22 * (n : ℝ)^22) * ((n : ℝ)*(2*(n : ℝ))) := by
      rw [decay_times ht, one_mul]
    _ = decay (n : ℝ) 22 * (2*((n : ℝ)^12*(n : ℝ)^12)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by norm_num))
      (decay_pos ht _).le

theorem voter_small : voterBudget a.sizes.b a.sizes.g n ≤ 3*decay (n : ℝ) 22 := by
  change voterBudget (6*n^24) (n^12) n ≤ _
  unfold voterBudget
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  linarith only [a.clique_discount 22 (by decide), a.pair_small]

theorem wrong_small :
    a.sizes.wrongCost p (decay (n : ℝ) 144) ((n : ℝ)^46) ((n : ℝ)^321) n n ≤ 1/2 := by
  have hL : (a.sizes.L : ℝ) = (n : ℝ)^16 := by simp only [sizes, parameters, Nat.cast_pow]
  have hm : (a.sizes.m : ℝ) = (n : ℝ)^5 := by simp only [sizes, parameters, Nat.cast_pow]
  unfold Sizes.wrongCost
  rw [hL, hm]
  let t : ℝ := n
  have ht : 0 < t := a.pos
  calc
    _ ≤ decay t 17 + t^16 * (decay t 17 + decay t 17) +
        (t^16*t^5) * (3*decay t 22) := by
      exact add_le_add (add_le_add a.identity_small (mul_le_mul_of_nonneg_left
        (add_le_add a.sample_small a.wrong_tail_small) (pow_nonneg ht.le 16)))
        (mul_le_mul_of_nonneg_left a.voter_small
          (mul_nonneg (pow_nonneg ht.le _) (pow_nonneg ht.le _)))
    _ = decay t 17 + 2*(t^16*decay t 17) + 3*(t^21*decay t 22) := by ring
    _ = decay t 17 + 2*decay t 1 + 3*decay t 1 := by
      rw [show t^16*decay t 17 = decay t 1 from mul_decay ht 16 1,
        show t^21*decay t 22 = decay t 1 from mul_decay ht 21 1]
    _ ≤ _ := by
      have h1 : decay t 1 ≤ 1/1000 := a.small 1 (by decide)
      have h17 : decay t 17 ≤ 1/1000 := a.small 17 (by decide)
      linarith only [h1, h17]

theorem comparison_test :
    (n : ℝ)^321 * (2 * (1-decay (n : ℝ) 15)^a.sizes.L) < ε * ((1-p)*(1-1/2)) := by
  have hL : a.sizes.L = n^16 := rfl
  rw [hL]
  calc
    _ ≤ (n : ℝ)^321 * (2*decay (n : ℝ) 360) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.block_power (by norm_num))
        (pow_nonneg a.pos.le _)
    _ = 2 * ((n : ℝ)^321 * decay (n : ℝ) 360) := by ring
    _ = 2 * decay (n : ℝ) 39 := by
      rw [show (n : ℝ)^321 * decay (n : ℝ) 360 = decay (n : ℝ) 39 from
        mul_decay a.pos 321 39]
    _ ≤ 2 * decay (n : ℝ) 1 := mul_le_mul_of_nonneg_left
      (decay_anti a.base (by decide)) (by norm_num)
    _ < _ := by
      rw [mul_decay_div, pow_one]
      apply (div_lt_iff₀ a.pos).mpr
      linarith only [a.target]

set_option maxRecDepth 4096 in
/-- The explicit choices pass all the finite size tests. -/
theorem numerical :
    a.sizes.Tests p ε (decay (n : ℝ) 144) (2*decay (n : ℝ) 15)
      (1-decay (n : ℝ) 15) ((n : ℝ)^46) ((n : ℝ)^321) n (n^24) n := by
  have hslack (d e : ℝ) (he : e ≤ d) : 1 - 2*d + e ≤ 1 - d := by
    linarith only [he]
  constructor
  · exact decay_pos (t := (n : ℝ)) a.pos 144
  · exact a.factor
  · exact a.capacity_test
  · exact a.total_test
  · exact a.decision_test
  · exact a.shared_test
  · exact Nat.le_succ (6*n^24)
  · exact a.width_test
  · exact a.private_test
  · exact a.race_test
  · exact a.late_test
  · exact a.early_test
  · exact hslack (decay (n : ℝ) 15)
      (a.sizes.exceptionCost p (decay (n : ℝ) 144) ((n : ℝ)^46) n) a.exception_small
  · exact a.wrong_small
  · exact a.comparison_test

theorem fits : a.sizes.plan.Fits p ε (decay (n : ℝ) 144) (2*decay (n : ℝ) 15)
    (1-decay (n : ℝ) 15) n (n^24) n :=
  a.numerical.fits a.half a.imperfect a.epsilon

end Scale

/-- A counterexample graph has a fixed nonempty independent group,
    admits a symmetric equilibrium, and satisfies the strict posterior
    bound at every equilibrium, including all symmetric ones. -/
def UniformWitness (s : Sizes) (p ε : ℝ) : Prop :=
  s.group.Nonempty ∧ IndependentGroup s.graph s.group ∧
  (∃ σ : Profile (Vertex s), IsEquilibrium s.graph p σ ∧ JointSymmetric s.graph p σ) ∧
  ∀ σ : Profile (Vertex s), IsEquilibrium s.graph p σ →
    0 < agreementMass (inducedLaw s.graph p σ) s.group true true +
      agreementMass (inducedLaw s.graph p σ) s.group false true ∧
    posteriorRed (inducedLaw s.graph p σ) s.group < ε

/-- The same graph sequence works for every fixed imperfect signal
    accuracy. The threshold may depend on the accuracy and target. -/
theorem small_posterior_family (p ε : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ hn : 0 < k*720,
      UniformWitness (parameters (k*720) hn) p ε := by
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨k₀,hscale⟩ := sufficiently_large p e hp hp' he
  refine ⟨k₀, ?_⟩
  intro k hk
  have a := hscale k hk
  refine ⟨a.npos, ?_⟩
  change UniformWitness a.sizes p ε
  refine ⟨a.sizes.plan.nonempty, a.sizes.independent_group,
    symmetric_equilibrium_exists a.sizes.graph p, ?_⟩
  intro σ hσ
  obtain ⟨hpos,hlt⟩ := a.sizes.plan.posterior_bound p hp hp' σ hσ e
    (decay ((k*720 : ℕ) : ℝ) 144) (2*decay ((k*720 : ℕ) : ℝ) 15)
    (1-decay ((k*720 : ℕ) : ℝ) 15) (k*720) ((k*720)^24) (k*720) he he1 a.fits
  exact ⟨hpos,lt_of_lt_of_le hlt heε⟩

end SocialLearning.Construction



namespace SocialLearning

/-- The universal assertion at a specified signal accuracy holds exactly
    at the perfect-signal endpoint. The group and graph may be chosen
    before any of the random variables are drawn. -/
theorem fixed_accuracy_iff (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (G : Network W) (σ : Profile W),
      IsEquilibrium G p σ → JointSymmetric G p σ →
      ∀ U : Finset W, U.Nonempty →
        0 < agreementMass (inducedLaw G p σ) U true true +
          agreementMass (inducedLaw G p σ) U false true →
        p ≤ posteriorRed (inducedLaw G p σ) U) ↔ p = 1 := by
  constructor
  · intro claim
    rcases lt_or_eq_of_le hp' with hi | hi
    · have hp0 : 0 < p := by linarith only [hp]
      obtain ⟨k,hk⟩ := Construction.small_posterior_family p p hp hi hp0
      obtain ⟨hn,hw⟩ := hk k le_rfl
      let s := Construction.parameters (k*720) hn
      change Construction.UniformWitness s p p at hw
      unfold Construction.UniformWitness at hw
      obtain ⟨hne,_,⟨σ,he,hs⟩,hall⟩ := hw
      obtain ⟨hpos,hlt⟩ := hall σ he
      have hle := claim (Construction.Vertex s) s.graph σ he hs s.group hne hpos
      exact False.elim ((not_lt_of_ge hle) hlt)
    · exact hi
  · intro hp1
    subst p
    intro W instF instD G σ he hs U hU hpos
    exact equilibrium_perfect_signal G σ he hs U hU hpos

end SocialLearning

namespace SocialLearning.RelayAccuracy

/-! Individual accuracy on the constructed graphs. A relay with empty
    reports contributes a private signal. For a relay with a nonempty
    report, an erroneous action can be charged to the deviation that
    copies one of the two observed parents. -/

variable {V : Type*} [DecidableEq V] [Fintype V]

def factor (p : ℝ) (s : Bool) : Option Bool → ℝ
  | none => 1
  | some b => if b = s then (2*p)⁻¹ else 2*p

theorem factor_nonneg (p : ℝ) (hp : 1/2 < p) (s : Bool) (b : Option Bool) :
    0 ≤ factor p s b := by
  cases b with
  | none => exact zero_le_one
  | some b => exact leafTilt_nonneg p hp s b

theorem rate_formula (p : ℝ) (hp : 1/2 < p) :
    p*(2*p)⁻¹ + (1-p)*(2*p) = leafRate p := by
  exact leafTilt_mean p hp true

theorem correct_factor_le (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) :
    (2*p)⁻¹ ≤ leafRate p := by
  have h2 : 0 < 2*p := by linarith only [hp]
  have h1 : (2*p)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ h2, one_mul]
    linarith only [hp]
  have hle : (2*p)⁻¹ ≤ 2*p := by linarith only [hp,h1]
  calc
    _ = p*(2*p)⁻¹ + (1-p)*(2*p)⁻¹ := by ring
    _ ≤ p*(2*p)⁻¹ + (1-p)*(2*p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hp'))
    _ = _ := rate_formula p hp

def price (p : ℝ) (R : Finset V) (s : Bool) (o : V → Option Bool) : ℝ :=
  ∏ j ∈ R, factor p s (o j)

theorem price_nonneg (p : ℝ) (hp : 1/2 < p) (R : Finset V) (s : Bool)
    (o : V → Option Bool) : 0 ≤ price p R s o :=
  Finset.prod_nonneg (fun j _ => factor_nonneg p hp s (o j))

theorem price_large (p : ℝ) (hp : 1/2 < p) (R : Finset V) (o : V → Option Bool) :
    1 ≤ min 1 (price p R true o) ∨ 1 ≤ min 1 (price p R false o) := by
  have h2 : 0 < 2*p := by linarith only [hp]
  have hid : price p R true o * price p R false o = 1 := by
    unfold price
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    cases ho : o j with
    | none => simp [factor]
    | some b =>
      cases b
      · exact mul_inv_cancel₀ (ne_of_gt h2)
      · exact inv_mul_cancel₀ (ne_of_gt h2)
  rcases le_or_gt 1 (price p R true o) with ht | ht
  · exact Or.inl (le_min le_rfl ht)
  · have hm := mul_le_mul_of_nonneg_right ht.le (price_nonneg p hp R false o)
    rw [hid, one_mul] at hm
    exact Or.inr (le_min le_rfl hm)

/-- A proxy factor replaces each informed relay by its mean bound.
    Empty-report relays retain their actual independent signals. -/
def proxy (G : Network V) (p : ℝ) (s : Bool) (t : Rank V) (j : V) (b : Bool) : ℝ :=
  if earlierSet G t j = ∅ then factor p s (some b) else leafRate p

theorem proxy_nonneg (G : Network V) (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1)
    (s : Bool) (t : Rank V) (j : V) (b : Bool) : 0 ≤ proxy G p s t j b := by
  unfold proxy
  split
  · exact factor_nonneg p hp s _
  · exact (leafRate_bounds p hp hp').1.le

/-- Reweight the transition probabilities on the selected coordinates.
    The new kernel is still causal and normalized, giving an exact
    moment identity without conditioning on successful parent actions. -/
theorem proxy_mean (G : Network V) (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (s : Bool) (t : Rank V)
    (S : Finset V) :
    (∑ a, orderMass G p σ s t a * ∏ j ∈ S, proxy G p s t j (a j)) =
      leafRate p ^ S.card := by
  let k := orderKernel G p σ s t
  let v := proxy G p s t
  have hr := (leafRate_bounds p hp hp').1
  have hk (j : V) (a : V → Bool) : k j a true + k j a false = 1 :=
    policyMass_sum p s (σ j) (reports G t a j)
  have hm (j : V) (a : V → Bool) :
      k j a true * v j true + k j a false * v j false = leafRate p := by
    by_cases hz : earlierSet G t j = ∅
    · have ho : reports G t a j = (fun _ => none) := by
        rw [reports_display, hz]
        funext l
        simp [displayOn]
      have heq (b : Bool) : k j a b = bitMass p s b := by
        change policyMass p s (σ j) (reports G t a j) b = _
        rw [ho, empty_policy_mass G p hp σ he j s b]
      rw [heq true, heq false]
      simp only [v, proxy, ite_eq_left hz]
      cases s
      · exact (add_comm ((1-p)*(2*p)) (p*(2*p)⁻¹)).trans (rate_formula p hp)
      · exact rate_formula p hp
    · simp only [v, proxy, ite_eq_right hz, ← add_mul]
      rw [hk, one_mul]
  let q : BinaryKernel V := fun j a b =>
    if j ∈ S then k j a b * v j b / leafRate p else k j a b
  have hn : (∑ a, ∏ j, q j a (a j)) = 1 := by
    refine normalized_product (fun j => (t j).val) q ?_ ?_
    · intro j a
      by_cases hj : j ∈ S
      · simp only [q, ite_eq_left hj]
        rw [← add_div, hm, div_self (ne_of_gt hr)]
      · simp only [q, ite_eq_right hj]
        exact hk j a
    · intro j a b hab
      have hcaus : k j a = k j b := orderKernel_causal G p σ s t j a b hab
      funext c
      simp only [q,hcaus]
  have hprod (f : V → ℝ) : (∏ j ∈ S, f j) = ∏ j, if j ∈ S then f j else 1 := by
    have hf : Finset.univ.filter (fun j => j ∈ S) = S := by
      ext j
      simp
    rw [← Finset.prod_filter,hf]
  have hfac : leafRate p ^ S.card = ∏ j : V, if j ∈ S then leafRate p else 1 := by
    simpa only [Finset.prod_const] using hprod (fun _ => leafRate p)
  calc
    _ = leafRate p ^ S.card * ∑ a, ∏ j, q j a (a j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [hfac,hprod (fun j => proxy G p s t j (a j))]
      unfold orderMass
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      change k j a (a j) * (if j ∈ S then v j (a j) else 1) =
        (if j ∈ S then leafRate p else 1) * q j a (a j)
      by_cases hj : j ∈ S
      · simp only [q,ite_eq_left hj]
        rw [mul_comm (leafRate p), div_mul_cancel₀ _ (ne_of_gt hr)]
      · simp only [q,ite_eq_right hj,mul_one,one_mul]
    _ = _ := by rw [hn,mul_one]

def sight (l : V) (o : V → Option Bool) : ℝ := if o l = none then 0 else 1

theorem sight_nonneg (l : V) (o : V → Option Bool) : 0 ≤ sight l o := by
  unfold sight
  split <;> simp

theorem score_nonneg (b c : Bool) : 0 ≤ score b c :=
  (score_bounds b c).1

/-- A deviation restricted to reports in which the designated parent
    is visible bounds the equilibrium error on precisely those reports. -/
theorem copy_bound (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (j l : V) :
    errorAt G p σ true j (sight l) + errorAt G p σ false j (sight l) ≤
      2 * (1 - accuracy (inducedLaw G p σ) l) := by
  exact copy_when_seen G hp hp' σ he j l

def charges (G : Network V) (R : Finset V) (l : V) (s : Bool)
    (t : Rank V) (a : V → Bool) : ℝ :=
  ∑ j ∈ R, sight l (reports G t a j) * score (a j) (!s)

theorem charges_nonneg (G : Network V) (R : Finset V) (l : V) (s : Bool)
    (t : Rank V) (a : V → Bool) : 0 ≤ charges G R l s t a := by
  exact Finset.sum_nonneg (fun j _ =>
    mul_nonneg (sight_nonneg l (reports G t a j)) (score_nonneg _ _))

theorem charge_visible (G : Network V) (R : Finset V) (l : V) (s : Bool)
    (t : Rank V) (a : V → Bool) (j : V) (hj : j ∈ R)
    (hed : G.edge j l = true) (hlt : (t l).val < (t j).val) (hne : a j ≠ s) :
    1 ≤ charges G R l s t a := by
  have hsc : score (a j) (!s) = 1 := by
    cases s <;> cases ha : a j <;> simp [ha,score] at hne ⊢
  have hs : sight l (reports G t a j) = 1 := by simp [sight,reports,hed,hlt]
  have hle := Finset.single_le_sum
    (f := fun k => sight l (reports G t a k) * score (a k) (!s))
    (fun k (_ : k ∈ R) => mul_nonneg (sight_nonneg _ _) (score_nonneg _ _)) hj
  rw [hs,hsc,one_mul] at hle
  exact hle

theorem mean_plus (G : Network V) (p : ℝ) (σ : Profile V) (s : Bool)
    (u v : Rank V → (V → Bool) → ℝ) :
    playMean G p σ s (fun t a => u t a + v t a) =
      playMean G p σ s u + playMean G p σ s v := by
  exact playMean_add G p σ s u v

theorem aggregate (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (R : Finset V) (l : V) :
    playMean G p σ true (charges G R l true) +
      playMean G p σ false (charges G R l false) ≤
        (R.card : ℝ) * (2 * (1 - accuracy (inducedLaw G p σ) l)) := by
  have heq (s : Bool) (T : Finset V) :
      playMean G p σ s (charges G T l s) = ∑ j ∈ T, errorAt G p σ s j (sight l) := by
    induction T using Finset.induction_on with
    | empty => simp [charges,playMean,rankMean]
    | @insert j T hj ih =>
      have hfun : charges G (insert j T) l s = fun t a =>
          sight l (reports G t a j) * score (a j) (!s) + charges G T l s t a := by
        funext t a
        unfold charges
        rw [Finset.sum_insert hj]
      rw [hfun,mean_plus,ih,Finset.sum_insert hj] <;> rfl
  rw [heq true R,heq false R,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _j ∈ R, 2 * (1 - accuracy (inducedLaw G p σ) l) :=
      Finset.sum_le_sum (fun j _ => copy_bound G hp hp' σ he j l)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem compare_products (S : Finset V) (f g : V → ℝ)
    (hf : ∀ j, 0 ≤ f j) (h : ∀ j ∈ S, f j ≤ g j) :
    (∏ j ∈ S, f j) ≤ ∏ j ∈ S, g j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have h1 := h j (Finset.mem_insert_self _ _)
    have h2 (k : V) (hk : k ∈ S) := h k (Finset.mem_insert.mpr (Or.inr hk))
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    exact mul_le_mul h1 (ih h2) (Finset.prod_nonneg (fun k _ => hf k)) ((hf j).trans h1)

theorem informed_correct (G : Network V) (R : Finset V) (i h x : V)
    (hneigh : ∀ j ∈ R, ∀ l, G.edge j l = true → l = i ∨ l = h ∨ l = x)
    (s : Bool) (t : Rank V) (a : V → Bool)
    (hsmall : charges G R h s t a + charges G R x s t a < 1)
    (j : V) (hj : j ∈ rankBefore R t i) (hinfo : earlierSet G t j ≠ ∅) : a j = s := by
  obtain ⟨hjR,hji⟩ := Finset.mem_filter.mp hj
  obtain ⟨l,hl⟩ := Finset.nonempty_iff_ne_empty.mpr hinfo
  obtain ⟨hed,hlt⟩ := earlier_mem.mp hl
  by_contra hn
  have hcharge := charge_visible G R l s t a j hjR hed hlt hn
  rcases hneigh j hjR l hed with he | he | he
  · subst l
    exact (not_lt.mpr hji.le) hlt
  · subst l
    exact (not_lt_of_ge (hcharge.trans
      (le_add_of_nonneg_right (charges_nonneg G R x s t a)))) hsmall
  · subst l
    exact (not_lt_of_ge (hcharge.trans
      (le_add_of_nonneg_left (charges_nonneg G R h s t a)))) hsmall

theorem state_estimate (G : Network V) (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (R : Finset V) (i h x : V)
    (hed : ∀ j ∈ R, G.edge i j = true)
    (hneigh : ∀ j ∈ R, ∀ l, G.edge j l = true → l = i ∨ l = h ∨ l = x)
    (s : Bool) :
    playMean G p σ s (fun t a => min 1 (price p R s (reports G t a i))) ≤
      rankMean (fun t => leafRate p ^ (rankBefore R t i).card) +
        (playMean G p σ s (charges G R h s) + playMean G p σ s (charges G R x s)) := by
  let base : Rank V → (V → Bool) → ℝ := fun t a =>
    ∏ j ∈ rankBefore R t i, proxy G p s t j (a j)
  have hb : playMean G p σ s base =
      rankMean (fun t => leafRate p ^ (rankBefore R t i).card) := by
    unfold playMean
    apply rankMean_congr
    intro t _
    exact proxy_mean G p hp hp' σ he s t (rankBefore R t i)
  rw [← hb,← mean_plus G p σ s (charges G R h s) (charges G R x s),← mean_plus]
  apply playMean_mono G (by linarith only [hp]) hp' σ s
  intro t _ a
  have hnon := add_nonneg (charges_nonneg G R h s t a) (charges_nonneg G R x s t a)
  rcases le_or_gt 1 (charges G R h s t a + charges G R x s t a) with hs | hs
  · have hbase : 0 ≤ base t a := Finset.prod_nonneg
      (fun j _ => proxy_nonneg G p hp hp' s t j (a j))
    exact (min_le_left _ _).trans (hs.trans (le_add_of_nonneg_left hbase))
  · refine (min_le_right _ _).trans (le_trans ?_ (le_add_of_nonneg_right hnon))
    have hprice : price p R s (reports G t a i) =
        ∏ j ∈ rankBefore R t i, factor p s (some (a j)) := by
      unfold price rankBefore
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j hj
      by_cases ht : (t j).val < (t i).val <;>
        simp [reports,hed j hj,ht,factor]
    rw [hprice]
    refine compare_products (rankBefore R t i) (fun j => factor p s (some (a j)))
      (fun j => proxy G p s t j (a j)) (fun j => factor_nonneg p hp s _) ?_
    intro j hj
    by_cases hz : earlierSet G t j = ∅
    · simp only [proxy,ite_eq_left hz,le_refl]
    · have hc := informed_correct G R i h x hneigh s t a hs j hj hz
      rw [proxy,ite_eq_right hz,hc]
      simpa [factor] using correct_factor_le p hp hp'

/-- Uniform individual error bound. The factor on the parent errors
    counts relays and is sufficient for the polynomial graph family. -/
theorem voter_error (G : Network V) (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1)
    (σ : Profile V) (he : IsEquilibrium G p σ) (R : Finset V) (i h x : V)
    (hed : ∀ j ∈ R, G.edge i j = true)
    (hneigh : ∀ j ∈ R, ∀ l, G.edge j l = true → l = i ∨ l = h ∨ l = x) :
    1 - accuracy (inducedLaw G p σ) i ≤
      1 / ((1-leafRate p) * ((R.card : ℝ)+1)) + (R.card : ℝ) *
        ((1 - accuracy (inducedLaw G p σ) h) + (1 - accuracy (inducedLaw G p σ) x)) := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hu := weighted_error_bound G hp0 hp' σ he i (fun _ => 1) (fun _ => zero_le_one)
    (fun s o => min 1 (price p R s o))
    (fun s o => le_min zero_le_one (price_nonneg p hp R s o)) (price_large p hp R)
  simp only [one_mul] at hu
  rw [total_error] at hu
  have htot := hu.trans (add_le_add
    (state_estimate G p hp hp' σ he R i h x hed hneigh true)
    (state_estimate G p hp hp' σ he R i h x hed hneigh false))
  have hh := aggregate G hp0 hp' σ he R h
  have hx := aggregate G hp0 hp' σ he R x
  have hi : i ∉ R := by
    intro hm
    have heq := hed i hm
    rw [G.loopless i] at heq
    cases heq
  have hd : rankMean (fun t => leafRate p ^ (rankBefore R t i).card) ≤
      1 / ((1-leafRate p) * ((R.card : ℝ)+1)) := by
    obtain ⟨hr,hr'⟩ := leafRate_bounds p hp hp'
    have hident := rankMean_other R i hi (fun k => leafRate p ^ k)
    have hden : 0 < (1-leafRate p) * ((R.card : ℝ)+1) :=
      mul_pos (sub_pos.mpr hr') (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    apply (le_div_iff₀ hden).mpr
    rw [mul_comm,mul_assoc,hident,geometric_sum_identity]
    exact sub_le_self _ (pow_nonneg hr.le _)
  linarith only [htot,hd,hh,hx]

end SocialLearning.RelayAccuracy

namespace SocialLearning.Construction

open Vertex

namespace Sizes

variable (s : Sizes)

/-- Relabel the blocks and the within-block voter indices simultaneously.
    Leaf and reporter indices are preserved. -/
def permuteLabels (e : Fin s.L ≃ Fin s.L) (f : Fin s.m ≃ Fin s.m) : Vertex s → Vertex s
  | .hub => .hub
  | .spoke k => .spoke k
  | .center a => .center (e a)
  | .xLeaf a k => .xLeaf (e a) k
  | .vote a j => .vote (e a) (f j)
  | .guide a j => .guide (e a) (f j)
  | .yLeaf a j k => .yLeaf (e a) (f j) k
  | .relay a j k => .relay (e a) (f j) k
  | .peer a j k => .peer (e a) (f j) k

def labelsEquiv (e : Fin s.L ≃ Fin s.L) (f : Fin s.m ≃ Fin s.m) : Vertex s ≃ Vertex s where
  toFun := s.permuteLabels e f
  invFun := s.permuteLabels e.symm f.symm
  left_inv v := by cases v <;> simp [permuteLabels]
  right_inv v := by cases v <;> simp [permuteLabels]

theorem adj_permute (e : Fin s.L ≃ Fin s.L) (f : Fin s.m ≃ Fin s.m) (v w : Vertex s) :
    Adj (s.permuteLabels e f v) (s.permuteLabels e f w) ↔ Adj v w := by
  cases v <;> cases w <;> simp [permuteLabels,Adj,e.injective.eq_iff,f.injective.eq_iff]

def VoterTransitive : Prop :=
  ∀ i ∈ s.group, ∀ j ∈ s.group, ∃ e : Vertex s ≃ Vertex s,
    e i = j ∧ (∀ v, e v ∈ s.group ↔ v ∈ s.group) ∧
      ∀ v w, s.graph.edge (e v) (e w) = s.graph.edge v w

/-- The voters form a single orbit under graph automorphisms that
    preserve the selected group. -/
theorem voters_transitive : s.VoterTransitive := by
  intro v hv w hw
  rw [group,collect_mem] at hv hw
  obtain ⟨a,ha⟩ := hv
  obtain ⟨a',ha'⟩ := hw
  rw [seats,labels_mem] at ha ha'
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨j',rfl⟩ := ha'
  let e := Equiv.swap a a'
  let f := Equiv.swap j j'
  refine ⟨s.labelsEquiv e f,?_,?_,?_⟩
  · change (vote (e a) (f j) : Vertex s) = vote a' j'
    simp [e,f]
  · intro u
    change s.permuteLabels e f u ∈ s.group ↔ u ∈ s.group
    cases u <;> simp [permuteLabels,group,collect_mem,seats,labels_mem]
  · intro u z
    exact congrArg truth (propext (s.adj_permute e f u z))

end Sizes

namespace Scale

variable {p ε : ℝ} {n : ℕ}

theorem family_discount (a : Scale p ε n) (j : ℕ) :
    1 / ((1-leafRate p) * (((n^(j+1) : ℕ) : ℝ)+1)) ≤ decay (n : ℝ) j := by
  rw [Nat.cast_pow,decay]
  apply div_le_div_of_nonneg_left zero_le_one (pow_pos a.pos _)
  calc
    _ = 1*(n : ℝ)^j := (one_mul _).symm
    _ ≤ ((1-leafRate p)*(n : ℝ))*(n : ℝ)^j :=
      mul_le_mul_of_nonneg_right a.d_big (pow_nonneg a.pos.le _)
    _ = (1-leafRate p)*(n : ℝ)^(j+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) a.dpos.le

/-- Every individual voter's ex ante error is below the target at
    this scale, uniformly over all equilibria. -/
theorem individual_error (a : Scale p ε n) (σ : Profile (Vertex a.sizes))
    (he : IsEquilibrium a.sizes.graph p σ) (i : Vertex a.sizes) (hi : i ∈ a.sizes.group) :
    1 - accuracy (inducedLaw a.sizes.graph p σ) i < ε := by
  let s := a.sizes
  change i ∈ s.group at hi
  rw [Sizes.group,collect_mem] at hi
  obtain ⟨b,hm⟩ := hi
  rw [Sizes.seats,labels_mem] at hm
  obtain ⟨j,rfl⟩ := hm
  have hed (v : Vertex s) (hv : v ∈ s.relays b j) : s.graph.edge (vote b j) v = true := by
    rw [Sizes.relays,labels_mem] at hv
    obtain ⟨k,rfl⟩ := hv
    rw [s.edge_on]
    simp [Adj]
  have hneigh (v : Vertex s) (hv : v ∈ s.relays b j) (w : Vertex s) :
      s.graph.edge v w = true → w = vote b j ∨ w = hub ∨ w = center b := by
    rw [Sizes.relays,labels_mem] at hv
    obtain ⟨k,rfl⟩ := hv
    rw [s.edge_on]
    cases w <;> simp [Adj,eq_comm]
  have hv := RelayAccuracy.voter_error s.graph p a.half a.imperfect.le σ he
    (s.relays b j) (vote b j) hub (center b) hed hneigh
  rw [s.relays_card] at hv
  have hh := private_leaf_error s.graph p a.half a.imperfect.le σ he hub
    s.hubLeaves s.private_hub
  rw [s.hubLeaves_card] at hh
  have hx := private_leaf_error s.graph p a.half a.imperfect.le σ he (center b)
    (s.xSet b) (s.private_x b)
  rw [s.xSet_card] at hx
  have h1 : 1 / ((1-leafRate p) * ((s.g : ℝ)+1)) ≤ decay (n : ℝ) 1 :=
    (a.family_discount 11).trans (decay_anti a.base (by decide))
  have h2 : 1 - accuracy (inducedLaw s.graph p σ) hub ≤ decay (n : ℝ) 17 :=
    hh.trans (a.hub_small.trans (decay_anti a.base (by decide)))
  have h3 : 1 - accuracy (inducedLaw s.graph p σ) (center b) ≤ decay (n : ℝ) 17 :=
    hx.trans (a.family_discount 17)
  have hcard : (s.g : ℝ) = (n : ℝ)^12 := by
    change ((n^12 : ℕ) : ℝ) = _
    rw [Nat.cast_pow]
  have hfirst := mul_le_mul_of_nonneg_left (add_le_add h2 h3)
    (show 0 ≤ (s.g : ℝ) from Nat.cast_nonneg _)
  have hw : (s.g : ℝ)*(decay (n : ℝ) 17 + decay (n : ℝ) 17) ≤ decay (n : ℝ) 1 := by
    rw [hcard,mul_add,show (n : ℝ)^12 * decay (n : ℝ) 17 = decay (n : ℝ) 5 from
      mul_decay a.pos 12 5,← two_mul]
    exact absorb_decay a.base (by linarith only [a.large]) 1 5 (by decide)
  have htarget : 2*decay (n : ℝ) 1 < ε := by
    rw [mul_decay_div,pow_one]
    apply (div_lt_iff₀ a.pos).mpr
    have hq : (1-p)*(n : ℝ) ≤ (n : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 a.pnonneg) a.pos.le
    have hb := mul_le_mul_of_nonneg_left hq a.epsilon.le
    linarith only [a.target,hb]
  refine lt_of_le_of_lt hv (lt_of_le_of_lt ?_ htarget)
  rw [two_mul]
  exact add_le_add h1 (hfirst.trans hw)

end Scale

/-- The same graph witnesses both arbitrarily poor inference from
    unanimity and arbitrarily accurate individual decisions. -/
def SharpWitness (s : Sizes) (p ε : ℝ) : Prop :=
  UniformWitness s p ε ∧ s.VoterTransitive ∧
    ∀ σ : Profile (Vertex s), IsEquilibrium s.graph p σ →
      ∀ i ∈ s.group, 1 - accuracy (inducedLaw s.graph p σ) i < ε

theorem sharp_family (p ε : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ hn : 0 < k*720,
      SharpWitness (parameters (k*720) hn) p ε := by
  obtain ⟨k₀,hk₀⟩ := small_posterior_family p ε hp hp' hε
  obtain ⟨k₁,hk₁⟩ := sufficiently_large p ε hp hp' hε
  refine ⟨max k₀ k₁,?_⟩
  intro k hk
  obtain ⟨hu,hs⟩ := max_le_iff.mp hk
  obtain ⟨hn,hw⟩ := hk₀ k hu
  have a := hk₁ k hs
  refine ⟨hn,?_⟩
  change SharpWitness a.sizes p ε
  exact ⟨hw,a.sizes.voters_transitive,a.individual_error⟩

end SocialLearning.Construction

/-- Disproof of the pilot assertion attributed to Arieli, Sandomirskiy
    and Smorodinsky, On social networks that support learning, talk p. 105.
    The observer conditions on the specified group's red actions and
    averages over all hidden arrival orders and outsider actions. -/
theorem resolution : ¬ SocialLearning.PilotClaim := by
  intro hall
  have hp : (1 : ℝ)/2 < 2/3 := by norm_num
  have hp' : (2 : ℝ)/3 < 1 := by norm_num
  have heq : (2 : ℝ)/3 = 1 := by
    apply (SocialLearning.fixed_accuracy_iff (2/3) hp hp'.le).mp
    intro W instF instD G
    exact hall W G (2/3) hp hp'.le
  exact (ne_of_lt hp') heq

#print axioms resolution


