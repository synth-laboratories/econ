
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

noncomputable section
namespace FE191

abbrev Table (I A : Type) := I → A → ℝ

variable {I A M : Type} [Fintype I] [Fintype A] [Fintype M]

structure Lottery {T : Type} [Fintype T] (v : T → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ v t
  total : (∑ t, v t) = 1

structure FullPrior (p : I → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  total : (∑ i, p i) = 1

/-- Unnormalized expected utility of an action at a vector of state masses. -/
def score (U : Table I A) (a : A) (q : I → ℝ) : ℝ :=
  ∑ i, q i * U i a

def rowUtility (U : Table I A) (i : I) (v : A → ℝ) : ℝ :=
  ∑ a, v a * U i a

def Best (R : Table I A) (q : I → ℝ) (a : A) : Prop :=
  ∀ b, score R b q ≤ score R a q

def posterior (q : I → ℝ) : I → ℝ :=
  fun i => q i / (∑ k, q k)

theorem posterior_lottery {q : I → ℝ} (hn : ∀ i, 0 ≤ q i)
    (hm : 0 < ∑ i, q i) : Lottery (posterior q) := by
  constructor
  · intro i
    exact div_nonneg (hn i) hm.le
  · unfold posterior
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ hm.ne']

theorem score_posterior (U : Table I A) (a : A) (q : I → ℝ) :
    score U a (posterior q) = score U a q / (∑ i, q i) := by
  unfold score posterior
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem best_posterior_iff {q : I → ℝ} (R : Table I A) (a : A)
    (hm : 0 < ∑ i, q i) : Best R (posterior q) a ↔ Best R q a := by
  unfold Best
  simp only [score_posterior, div_le_div_iff_of_pos_right hm]

/-- The column x a is the joint mass of the states and realized action a. -/
structure Feasible (p : I → ℝ) (R : Table I A) (x : A → I → ℝ) : Prop where
  nonneg : ∀ a i, 0 ≤ x a i
  marginal : ∀ i, (∑ a, x a i) = p i
  obedient : ∀ a, Best R (x a) a

def payoff (S : Table I A) (x : A → I → ℝ) : ℝ :=
  ∑ a, score S a (x a)

def Optimal (p : I → ℝ) (S R : Table I A) (x : A → I → ℝ) : Prop :=
  Feasible p R x ∧ ∀ w, Feasible p R w → payoff S w ≤ payoff S x

/-- z j i is the joint mass of message j and state i, and y j is the response lottery. -/
structure Signal (p : I → ℝ) (R : Table I A) (z : M → I → ℝ)
    (y : M → A → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ z j i
  marginal : ∀ i, (∑ j, z j i) = p i
  response : ∀ j, Lottery (y j)
  rational : ∀ j a, 0 < y j a → Best R (z j) a

/-- Every sender type using j can deviate to any label k. -/
structure CheapTalk (p : I → ℝ) (S R : Table I A) (z : M → I → ℝ)
    (y : M → A → ℝ) : Prop where
  signal : Signal p R z y
  incentive : ∀ i j k, 0 < z j i → rowUtility S i (y k) ≤ rowUtility S i (y j)

def kernel (p : I → ℝ) (z : M → I → ℝ) : I → M → ℝ :=
  fun i j => z j i / p i

def induced (z : M → I → ℝ) (y : M → A → ℝ) : A → I → ℝ :=
  fun a i => ∑ j, y j a * z j i

def signalPayoff (S : Table I A) (z : M → I → ℝ) (y : M → A → ℝ) : ℝ :=
  ∑ j, ∑ i, z j i * rowUtility S i (y j)

variable {p : I → ℝ} {S R : Table I A} {x : A → I → ℝ}
variable {z : M → I → ℝ} {y : M → A → ℝ}

theorem Signal.implementation (h : Signal p R z y) (hp : FullPrior p) :
    (∀ i, Lottery (kernel p z i)) ∧ (∀ j i, p i * kernel p z i j = z j i) := by
  constructor
  · intro i
    constructor
    · intro j
      exact div_nonneg (h.nonneg j i) (hp.pos i).le
    · unfold kernel
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, h.marginal i, mul_inv_cancel₀ (hp.pos i).ne']
  · intro j i
    unfold kernel
    rw [mul_comm, div_mul_cancel₀ _ (hp.pos i).ne']

theorem score_induced (U : Table I A) (z : M → I → ℝ) (y : M → A → ℝ)
    (a b : A) : score U b (induced z y a) = ∑ j, y j a * score U b (z j) := by
  unfold score induced
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem Signal.feasible (h : Signal p R z y) : Feasible p R (induced z y) := by
  constructor
  · intro a i
    exact Finset.sum_nonneg fun j _ => mul_nonneg ((h.response j).nonneg a) (h.nonneg j i)
  · intro i
    unfold induced
    rw [Finset.sum_comm, ← h.marginal i]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, (h.response j).total, one_mul]
  · intro a b
    rw [score_induced, score_induced]
    apply Finset.sum_le_sum
    intro j _
    rcases ((h.response j).nonneg a).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h.rational j a hp b) hp.le

theorem payoff_induced (S : Table I A) (z : M → I → ℝ) (y : M → A → ℝ) :
    payoff S (induced z y) = signalPayoff S z y := by
  unfold payoff signalPayoff
  simp only [score_induced]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold score rowUtility
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

def pureReply [DecidableEq A] (a : A) : A → ℝ :=
  fun b => if a = b then 1 else 0

theorem pureReply_lottery [DecidableEq A] (a : A) : Lottery (pureReply a) := by
  constructor
  · intro b
    by_cases h : a = b <;> simp [pureReply, h]
  · simp [pureReply]

theorem Feasible.direct [DecidableEq A] (h : Feasible p R x) :
    Signal p R x pureReply := by
  refine ⟨h.nonneg, h.marginal, pureReply_lottery, ?_⟩
  intro j a hpos
  by_cases hja : j = a
  · subst a
    exact h.obedient j
  · simp [pureReply, hja] at hpos

theorem induced_direct [DecidableEq A] (x : A → I → ℝ) :
    induced x pureReply = x := by
  funext a i
  unfold induced
  rw [Finset.sum_eq_single a]
  · simp [pureReply]
  · intro b _ hba
    simp [pureReply, hba]
  · simp

theorem feasible_iff_direct_signal :
    Feasible p R x ↔ ∃ (w : A → I → ℝ) (v : A → A → ℝ),
      Signal p R w v ∧ induced w v = x := by
  classical
  constructor
  · intro h
    exact ⟨x, pureReply, h.direct, induced_direct x⟩
  · rintro ⟨w, v, hw, he⟩
    rw [← he]
    exact hw.feasible

theorem CheapTalk.le_optimal (h : CheapTalk p S R z y) (ho : Optimal p S R x) :
    signalPayoff S z y ≤ payoff S x := by
  rw [← payoff_induced]
  exact ho.2 _ h.signal.feasible

section Coordinate
variable [DecidableEq I] [DecidableEq A]

/-- A change in just one sender utility entry, with the receiver array fixed. -/
def perturb (S : Table I A) (i : I) (a : A) (t : ℝ) : Table I A :=
  fun k b => S k b + if b = a ∧ k = i then t else 0

theorem payoff_perturb (S : Table I A) (i : I) (a : A) (t : ℝ) (x : A → I → ℝ) :
    payoff (perturb S i a t) x = payoff S x + x a i * t := by
  unfold payoff score perturb
  simp only [mul_add, Finset.sum_add_distrib]
  apply congrArg (fun r : ℝ => payoff S x + r)
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · simp
  · intro b _ hba
    simp [hba]
  · simp

theorem optimal_coordinate_monotone {i : I} {a : A} {s t : ℝ} {u v : A → I → ℝ}
    (hst : s < t) (hu : Optimal p (perturb S i a s) R u)
    (hv : Optimal p (perturb S i a t) R v) : u a i ≤ v a i := by
  have hs := hu.2 v hv.1
  have ht := hv.2 u hu.1
  rw [payoff_perturb, payoff_perturb] at hs ht
  apply le_of_not_gt
  intro h
  have hpos := mul_pos (sub_pos.mpr hst) (sub_pos.mpr h)
  have he : (t - s) * (u a i - v a i) =
      ((payoff S v + v a i * s) + (payoff S u + u a i * t)) -
      ((payoff S u + u a i * s) + (payoff S v + v a i * t)) := by ring
  rw [he] at hpos
  exact (not_lt_of_ge (sub_nonpos.mpr (add_le_add hs ht))) hpos

def OptimumGap (p : I → ℝ) (S R : Table I A) (i : I) (a : A) (lo hi : ℝ) : Prop :=
  ∃ u v : A → I → ℝ, Optimal p S R u ∧ Optimal p S R v ∧ u a i ≤ lo ∧ hi ≤ v a i

/-- On any coordinate line, a prescribed positive gap can occur at most once. -/
theorem optimumGap_subsingleton (p : I → ℝ) (S R : Table I A) (i : I) (a : A)
    {lo hi : ℝ} (hgap : lo < hi) :
    {t : ℝ | OptimumGap p (perturb S i a t) R i a lo hi}.Subsingleton := by
  intro s hs t ht
  obtain ⟨u, v, hu, hv, hlu, hhv⟩ := hs
  obtain ⟨w, z', hw, hz, hlw, hhz⟩ := ht
  rcases lt_trichotomy s t with hst | he | hts
  · have hbad := hhv.trans ((optimal_coordinate_monotone hst hv hw).trans hlw)
    exact (not_le_of_gt hgap hbad).elim
  · exact he
  · have hbad := hhz.trans ((optimal_coordinate_monotone hts hz hu).trans hlu)
    exact (not_le_of_gt hgap hbad).elim

end Coordinate



theorem positive_term {T : Type} [Fintype T] {v : T → ℝ}
    (h : 0 < ∑ t, v t) : ∃ t, 0 < v t := by
  by_contra hn
  exact (not_le_of_gt h) (Finset.sum_nonpos fun t _ =>
    le_of_not_gt fun ht => hn ⟨t, ht⟩)

theorem term_le_total {T : Type} [Fintype T] {v : T → ℝ}
    (hn : ∀ t, 0 ≤ v t) (t : T) : v t ≤ ∑ k, v k := by
  exact Finset.single_le_sum (f := v) (fun k _ => hn k) (Finset.mem_univ t)

theorem FullPrior.some_state (hp : FullPrior p) : ∃ i, 0 < p i := by
  apply positive_term
  rw [hp.total]
  exact zero_lt_one

theorem Signal.some_message (h : Signal p R z y) (hp : FullPrior p) :
    ∃ j, 0 < ∑ i, z j i := by
  obtain ⟨i, hi⟩ := hp.some_state
  have hs : 0 < ∑ j, z j i := by rw [h.marginal i]; exact hi
  obtain ⟨j, hj⟩ := positive_term (v := fun j => z j i) hs
  exact ⟨j, hj.trans_le (term_le_total (h.nonneg j) i)⟩

theorem rowUtility_pure [DecidableEq A] (S : Table I A) (i : I) (a : A) :
    rowUtility S i (pureReply a) = S i a := by
  unfold rowUtility
  rw [Finset.sum_eq_single a]
  · simp [pureReply]
  · intro b _ hba
    simp [pureReply, Ne.symm hba]
  · simp

theorem FullPrior.babble [Nonempty A] [Nonempty M] (hp : FullPrior p)
    (S R : Table I A) : ∃ (z : M → I → ℝ) (y : M → A → ℝ), CheapTalk p S R z y := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset A)
    (fun b => score R b p) Finset.univ_nonempty
  let j : M := Classical.choice (inferInstance : Nonempty M)
  let w : M → I → ℝ := fun k i => if k = j then p i else 0
  refine ⟨w, fun _ => pureReply a, ⟨?_, ?_⟩⟩
  · constructor
    · intro k i
      by_cases hk : k = j
      · simpa [w, hk] using (hp.pos i).le
      · simp [w, hk]
    · intro i
      simp [w]
    · intro k
      exact pureReply_lottery a
    · intro k b hb
      by_cases hab : a = b
      · subst b
        intro c
        by_cases hk : k = j
        · have he : w k = p := by funext i; simp [w, hk]
          rw [he]
          exact ha c (Finset.mem_univ c)
        · simp [score, w, hk]
      · simp [pureReply, hab] at hb
  · intro i k l _
    exact le_rfl

/-- Beliefs are specified even at messages of zero probability. -/
structure Beliefs (R : Table I A) (z : M → I → ℝ) (y : M → A → ℝ)
    (q : M → I → ℝ) : Prop where
  lottery : ∀ j, Lottery (q j)
  bayes : ∀ j, 0 < (∑ i, z j i) → q j = posterior (z j)
  optimal : ∀ j a, 0 < y j a → Best R (q j) a

/-- Copy an on-path response and its belief at every unused message. -/
theorem CheapTalk.with_beliefs_preserving (h : CheapTalk p S R z y) (hp : FullPrior p)
    (U : Table I A) :
    ∃ (v : M → A → ℝ) (q : M → I → ℝ), CheapTalk p S R z v ∧
      Beliefs R z v q ∧ signalPayoff U z v = signalPayoff U z y := by
  classical
  obtain ⟨j₀, hj₀⟩ := h.signal.some_message hp
  let f : M → M := fun j => if 0 < ∑ i, z j i then j else j₀
  let v : M → A → ℝ := fun j => y (f j)
  let q : M → I → ℝ := fun j => posterior (z (f j))
  have hf (j : M) : 0 < ∑ i, z (f j) i := by
    by_cases hj : 0 < ∑ i, z j i
    · simpa [f, hj] using hj
    · simpa [f, hj] using hj₀
  have he (j : M) (i : I) (hji : 0 < z j i) : f j = j := by
    have hm := hji.trans_le (term_le_total (h.signal.nonneg j) i)
    simp [f, hm]
  have hz (j : M) (hj : ¬ 0 < ∑ i, z j i) : z j = 0 := by
    funext i
    exact le_antisymm (le_of_not_gt fun hi =>
      hj (hi.trans_le (term_le_total (h.signal.nonneg j) i))) (h.signal.nonneg j i)
  refine ⟨v, q, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨h.signal.nonneg, h.signal.marginal, fun j => h.signal.response (f j), ?_⟩
    intro j a ha
    by_cases hj : 0 < ∑ i, z j i
    · have hfj : f j = j := by simp [f, hj]
      have hr := h.signal.rational (f j) a ha
      rw [hfj] at hr
      exact hr
    · rw [hz j hj]
      intro b
      simp [score]
  · intro i j k hji
    change rowUtility S i (y (f k)) ≤ rowUtility S i (y (f j))
    rw [he j i hji]
    exact h.incentive i j (f k) hji
  · intro j
    exact posterior_lottery (h.signal.nonneg (f j)) (hf j)
  · intro j hj
    simp [q, f, hj]
  · intro j a ha
    exact (best_posterior_iff R a (hf j)).mpr (h.signal.rational (f j) a ha)
  · unfold signalPayoff
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rcases (h.signal.nonneg j i).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul, zero_mul]
    · simp [v, he j i hpos]

theorem CheapTalk.with_beliefs (h : CheapTalk p S R z y) (hp : FullPrior p) :
    ∃ (v : M → A → ℝ) (q : M → I → ℝ), CheapTalk p S R z v ∧
      Beliefs R z v q ∧ signalPayoff S z v = signalPayoff S z y :=
  h.with_beliefs_preserving hp S

section Compression

/-- A finite alphabet indexed by the two supports at a message. -/
abbrev Labels (I A : Type) := Finset I × Finset A

def groupMass {T : Type} [DecidableEq T] (tag : M → T) (z : M → I → ℝ)
    (c : T) (i : I) : ℝ := ∑ j, if tag j = c then z j i else 0

theorem score_groupMass {T : Type} [DecidableEq T] (tag : M → T)
    (z : M → I → ℝ) (U : Table I A) (b : A) (c : T) :
    score U b (groupMass tag z c) =
      ∑ j, if tag j = c then score U b (z j) else 0 := by
  unfold score groupMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : tag j = c <;> simp [hj]

/-- Pooling messages with identical sender and receiver supports preserves the
sender payoff. The bound on alphabet size depends only on the game dimensions. -/
theorem CheapTalk.compress (h : CheapTalk p S R z y) (hp : FullPrior p) :
    ∃ (w : Labels I A → I → ℝ) (v : Labels I A → A → ℝ),
      CheapTalk p S R w v ∧ signalPayoff S w v = signalPayoff S z y := by
  classical
  obtain ⟨j₀, _⟩ := h.signal.some_message hp
  let tag : M → Labels I A := fun j =>
    (Finset.univ.filter (fun i => 0 < z j i), Finset.univ.filter (fun a => 0 < y j a))
  have hr (c : Labels I A) : ∃ j : M, ∀ k, tag k = c → tag j = c := by
    by_cases hc : ∃ k, tag k = c
    · obtain ⟨j, hj⟩ := hc
      exact ⟨j, fun _ _ => hj⟩
    · exact ⟨j₀, fun k hk => (hc ⟨k, hk⟩).elim⟩
  let rep : Labels I A → M := fun c => Classical.choose (hr c)
  let w : Labels I A → I → ℝ := groupMass tag z
  let v : Labels I A → A → ℝ := fun c => y (rep c)
  have same {j : M} {c : Labels I A} (hj : tag j = c) : tag j = tag (rep c) := by
    exact hj.trans (Classical.choose_spec (hr c) j hj).symm
  have hz {j : M} {c : Labels I A} (hj : tag j = c) (i : I) :
      0 < z j i ↔ 0 < z (rep c) i := by
    have e : i ∈ (tag j).1 ↔ i ∈ (tag (rep c)).1 := by rw [same hj]
    simpa [tag] using e
  have hy {j : M} {c : Labels I A} (hj : tag j = c) (a : A) :
      0 < y j a ↔ 0 < v c a := by
    have e : a ∈ (tag j).2 ↔ a ∈ (tag (rep c)).2 := by rw [same hj]
    simpa [tag, v] using e
  have hw {c : Labels I A} {i : I} (hc : 0 < w c i) : 0 < z (rep c) i := by
    obtain ⟨j, hj⟩ := positive_term
      (v := fun j => if tag j = c then z j i else 0) hc
    by_cases he : tag j = c
    · rw [if_pos he] at hj
      exact (hz he i).mp hj
    · simp [he] at hj
  have hsig : Signal p R w v := by
    constructor
    · intro c i
      change 0 ≤ ∑ j, if tag j = c then z j i else 0
      apply Finset.sum_nonneg
      intro j _
      by_cases he : tag j = c
      · rw [if_pos he]
        exact h.signal.nonneg j i
      · simp [he]
    · intro i
      change (∑ c : Labels I A, ∑ j, if tag j = c then z j i else 0) = p i
      rw [Finset.sum_comm]
      simp [h.signal.marginal i]
    · exact fun c => h.signal.response (rep c)
    · intro c a ha b
      change score R b (groupMass tag z c) ≤ score R a (groupMass tag z c)
      rw [score_groupMass, score_groupMass]
      apply Finset.sum_le_sum
      intro j _
      by_cases he : tag j = c
      · rw [if_pos he, if_pos he]
        exact h.signal.rational j a ((hy he a).mpr ha) b
      · simp [he]
  refine ⟨w, v, ⟨hsig, ?_⟩, ?_⟩
  · intro i c d hc
    exact h.incentive i (rep c) (rep d) (hw hc)
  · have hind (j : M) (i : I) :
        z j i * rowUtility S i (v (tag j)) = z j i * rowUtility S i (y j) := by
      rcases (h.signal.nonneg j i).eq_or_lt with he | hpos
      · rw [← he, zero_mul, zero_mul]
      · have hrep := (hz (j := j) (c := tag j) rfl i).mp hpos
        exact congrArg (fun u : ℝ => z j i * u) (le_antisymm
          (h.incentive i j (rep (tag j)) hpos)
          (h.incentive i (rep (tag j)) j hrep))
    unfold signalPayoff
    calc
      _ = ∑ c : Labels I A, ∑ j, if tag j = c then
            (∑ i, z j i * rowUtility S i (y j)) else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        change (∑ i, (∑ j, if tag j = c then z j i else 0) * rowUtility S i (v c)) = _
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : tag j = c
        · subst c
          simp only [if_pos rfl]
          exact Finset.sum_congr rfl (fun i _ => hind j i)
        · simp [he]
      _ = _ := by
        rw [Finset.sum_comm]
        simp

end Compression

section Closed
variable {D : Type} [TopologicalSpace D]

theorem closed_forall {T : Type} {P : D → T → Prop}
    (h : ∀ t, IsClosed {d | P d t}) : IsClosed {d | ∀ t, P d t} := by
  have e : {d | ∀ t, P d t} = ⋂ t, {d | P d t} := by ext d; simp
  rw [e]
  exact isClosed_iInter h

theorem closed_pos_imp {f : D → ℝ} {P : D → Prop}
    (hf : Continuous f) (hP : IsClosed {d | P d}) :
    IsClosed {d | 0 < f d → P d} := by
  have he : {d | 0 < f d → P d} = {d | f d ≤ 0} ∪ {d | P d} := by
    ext d
    by_cases h : 0 < f d
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  rw [he]
  exact (isClosed_le hf continuous_const).union hP

theorem closed_lottery {v : D → A → ℝ} (hv : Continuous v) :
    IsClosed {d | Lottery (v d)} := by
  have he : {d | Lottery (v d)} =
      {d | ∀ a, 0 ≤ v d a} ∩ {d | (∑ a, v d a) = 1} := by
    ext d
    change Lottery (v d) ↔ _
    exact ⟨fun h => ⟨h.nonneg, h.total⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [he]
  apply IsClosed.inter
  · apply closed_forall
    intro a
    apply isClosed_le <;> fun_prop
  · apply isClosed_eq <;> fun_prop

theorem closed_feasible (p : I → ℝ) {r : D → Table I A} {u : D → A → I → ℝ}
    (hr : Continuous r) (hu : Continuous u) : IsClosed {d | Feasible p (r d) (u d)} := by
  have he : {d | Feasible p (r d) (u d)} =
      {d | ∀ a i, 0 ≤ u d a i} ∩
        ({d | ∀ i, (∑ a, u d a i) = p i} ∩
          {d | ∀ a b, score (r d) b (u d a) ≤ score (r d) a (u d a)}) := by
    ext d
    change Feasible p (r d) (u d) ↔ _
    exact ⟨fun h => ⟨h.nonneg, h.marginal, h.obedient⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [he]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · apply closed_forall
    intro a
    apply closed_forall
    intro i
    apply isClosed_le <;> fun_prop
  · apply closed_forall
    intro i
    apply isClosed_eq <;> fun_prop
  · apply closed_forall
    intro a
    apply closed_forall
    intro b
    apply isClosed_le <;> unfold score <;> fun_prop

theorem closed_signal (p : I → ℝ) {r : D → Table I A}
    {u : D → M → I → ℝ} {v : D → M → A → ℝ}
    (hr : Continuous r) (hu : Continuous u) (hv : Continuous v) :
    IsClosed {d | Signal p (r d) (u d) (v d)} := by
  have he : {d | Signal p (r d) (u d) (v d)} =
      {d | ∀ j i, 0 ≤ u d j i} ∩
        ({d | ∀ i, (∑ j, u d j i) = p i} ∩
          ({d | ∀ j, Lottery (v d j)} ∩
            {d | ∀ j a, 0 < v d j a → Best (r d) (u d j) a})) := by
    ext d
    change Signal p (r d) (u d) (v d) ↔ _
    exact ⟨fun h => ⟨h.nonneg, h.marginal, h.response, h.rational⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [he]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · apply closed_forall
    intro j
    apply closed_forall
    intro i
    apply isClosed_le <;> fun_prop
  · apply closed_forall
    intro i
    apply isClosed_eq <;> fun_prop
  · apply closed_forall
    intro j
    apply closed_lottery
    fun_prop
  · apply closed_forall
    intro j
    apply closed_forall
    intro a
    apply closed_pos_imp
    · fun_prop
    · unfold Best
      apply closed_forall
      intro b
      apply isClosed_le <;> unfold score <;> fun_prop

theorem closed_talk (p : I → ℝ) {s r : D → Table I A}
    {u : D → M → I → ℝ} {v : D → M → A → ℝ}
    (hs : Continuous s) (hr : Continuous r) (hu : Continuous u) (hv : Continuous v) :
    IsClosed {d | CheapTalk p (s d) (r d) (u d) (v d)} := by
  have he : {d | CheapTalk p (s d) (r d) (u d) (v d)} =
      {d | Signal p (r d) (u d) (v d)} ∩
        {d | ∀ i j k, 0 < u d j i →
          rowUtility (s d) i (v d k) ≤ rowUtility (s d) i (v d j)} := by
    ext d
    change CheapTalk p (s d) (r d) (u d) (v d) ↔ _
    exact ⟨fun h => ⟨h.signal, h.incentive⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [he]
  apply IsClosed.inter
  · exact closed_signal p hr hu hv
  · apply closed_forall
    intro i
    apply closed_forall
    intro j
    apply closed_forall
    intro k
    apply closed_pos_imp
    · fun_prop
    · apply isClosed_le <;> unfold rowUtility <;> fun_prop

theorem compact_best {K : Set D} (hc : IsCompact K) (hn : K.Nonempty)
    {f : D → ℝ} (hf : Continuous f) :
    ∃ d ∈ K, (∀ e ∈ K, f e ≤ f d) ∧ f d = sSup (f '' K) := by
  obtain ⟨d, hd, hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  refine ⟨d, hd, fun e he => hmax he, ?_⟩
  symm
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨d, hd, rfl⟩
  · rintro _ ⟨e, he, rfl⟩
    exact hmax he

end Closed

abbrev TalkPlan (I A M : Type) := (M → I → ℝ) × (M → A → ℝ)

def talkSpace (p : I → ℝ) (S R : Table I A) (N : Type) [Fintype N] :
    Set (TalkPlan I A N) := {w | CheapTalk p S R w.1 w.2}

def planPayoff (S : Table I A) (w : TalkPlan I A M) : ℝ :=
  signalPayoff S w.1 w.2

def persuasionValue (p : I → ℝ) (S R : Table I A) : ℝ :=
  sSup (payoff S '' {x | Feasible p R x})

/-- This value uses the support-indexed alphabet. `CheapTalk.le_value` below
shows that every finite alphabet is covered. -/
def cheapTalkValue (p : I → ℝ) (S R : Table I A) : ℝ :=
  sSup (planPayoff (M := Labels I A) S '' talkSpace p S R (Labels I A))

theorem compact_feasible (p : I → ℝ) (R : Table I A) :
    IsCompact {x | Feasible p R x} := by
  have hc : IsCompact (Set.Icc (0 : A → I → ℝ) (fun _ => p)) := isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · exact closed_feasible (D := A → I → ℝ) p (r := fun _ => R) (u := id)
      continuous_const continuous_id
  · intro x hx
    change Feasible p R x at hx
    refine ⟨hx.nonneg, ?_⟩
    intro a i
    change x a i ≤ p i
    rw [← hx.marginal i]
    exact term_le_total (v := fun b => x b i) (fun b => hx.nonneg b i) a

theorem compact_talk (N : Type) [Fintype N] (p : I → ℝ) (S R : Table I A) :
    IsCompact (talkSpace p S R N) := by
  have hc : IsCompact (Set.prod (Set.Icc (0 : N → I → ℝ) (fun _ => p))
      (Set.Icc (0 : N → A → ℝ) (fun _ _ => 1))) := isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · exact closed_talk (D := TalkPlan I A N) p (s := fun _ => S) (r := fun _ => R)
      (u := Prod.fst) (v := Prod.snd) continuous_const continuous_const
      continuous_fst continuous_snd
  · intro w hw
    change CheapTalk p S R w.1 w.2 at hw
    refine ⟨⟨hw.signal.nonneg, ?_⟩, ⟨fun j => (hw.signal.response j).nonneg, ?_⟩⟩
    · intro j i
      change w.1 j i ≤ p i
      rw [← hw.signal.marginal i]
      exact term_le_total (v := fun k => w.1 k i) (fun k => hw.signal.nonneg k i) j
    · intro j a
      change w.2 j a ≤ 1
      exact (term_le_total (hw.signal.response j).nonneg a).trans_eq
        (hw.signal.response j).total

theorem FullPrior.persuasion_attained [Nonempty A] (hp : FullPrior p) (S R : Table I A) :
    ∃ x, Optimal p S R x ∧ payoff S x = persuasionValue p S R := by
  obtain ⟨w, v, h⟩ := hp.babble (M := Unit) R R
  have hc : Continuous (payoff S) := by
    unfold payoff score
    fun_prop
  obtain ⟨x, hx, hmax, he⟩ := compact_best (compact_feasible p R)
    ⟨induced w v, h.signal.feasible⟩ hc
  exact ⟨x, ⟨hx, hmax⟩, he⟩

theorem FullPrior.talk_max [Nonempty A] (hp : FullPrior p) (S R : Table I A) :
    ∃ w ∈ talkSpace p S R (Labels I A),
      (∀ v ∈ talkSpace p S R (Labels I A), planPayoff S v ≤ planPayoff S w) ∧
      planPayoff S w = cheapTalkValue p S R := by
  obtain ⟨u, v, h⟩ := hp.babble (M := Labels I A) S R
  have hc : Continuous (planPayoff (M := Labels I A) S) := by
    unfold planPayoff signalPayoff rowUtility
    fun_prop
  exact compact_best (compact_talk (Labels I A) p S R) ⟨(u, v), h⟩ hc

theorem CheapTalk.le_value [Nonempty A] (h : CheapTalk p S R z y) (hp : FullPrior p) :
    signalPayoff S z y ≤ cheapTalkValue p S R := by
  obtain ⟨u, v, huv, he⟩ := h.compress hp
  obtain ⟨w, _, hmax, hw⟩ := hp.talk_max S R
  rw [← he, ← hw]
  exact hmax (u, v) huv

theorem FullPrior.cheapTalk_attained [Nonempty A] (hp : FullPrior p) (S R : Table I A) :
    ∃ (w : Labels I A → I → ℝ) (v : Labels I A → A → ℝ) (q : Labels I A → I → ℝ),
      CheapTalk p S R w v ∧ Beliefs R w v q ∧ signalPayoff S w v = cheapTalkValue p S R := by
  obtain ⟨w, hw, _, he⟩ := hp.talk_max S R
  change CheapTalk p S R w.1 w.2 at hw
  obtain ⟨v, q, hv, hq, hvp⟩ := hw.with_beliefs hp
  exact ⟨w.1, v, q, hv, hq, hvp.trans he⟩

theorem weak_dominance [Nonempty A] (hp : FullPrior p) (S R : Table I A) :
    cheapTalkValue p S R ≤ persuasionValue p S R := by
  obtain ⟨x, hx, he⟩ := hp.persuasion_attained S R
  obtain ⟨w, v, _, hw, _, hv⟩ := hp.cheapTalk_attained S R
  rw [← hv, ← he]
  exact hw.le_optimal hx

section Purity

def UniqueOpt (p : I → ℝ) (S R : Table I A) : Prop :=
  ∀ u v, Optimal p S R u → Optimal p S R v → u = v

theorem messagePayoff_eq (S : Table I A) (q : I → ℝ) (v : A → ℝ) :
    (∑ i, q i * rowUtility S i v) = ∑ a, v a * score S a q := by
  unfold rowUtility score
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [DecidableEq A]

/-- Among the actions in the support of a mixed response, some pure action
is at least as good for the sender at that message. -/
theorem Signal.better_pure (h : Signal p R z y) (S : Table I A) (j : M) :
    ∃ a, Best R (z j) a ∧ (∑ i, z j i * rowUtility S i (y j)) ≤
      ∑ i, z j i * rowUtility S i (pureReply a) := by
  let L : Finset A := Finset.univ.filter (fun a => 0 < y j a)
  have hn : L.Nonempty := by
    obtain ⟨a, ha⟩ := positive_term (v := y j)
      (by rw [(h.response j).total]; exact zero_lt_one)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image L (fun b => score S b (z j)) hn
  refine ⟨a, h.rational j a (Finset.mem_filter.mp ha).2, ?_⟩
  simp only [rowUtility_pure]
  rw [messagePayoff_eq]
  calc
    _ ≤ ∑ b, y j b * score S a (z j) := by
      apply Finset.sum_le_sum
      intro b _
      rcases ((h.response j).nonneg b).eq_or_lt with he | hb
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          (hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)) hb.le
    _ = score S a (z j) := by rw [← Finset.sum_mul, (h.response j).total, one_mul]

/-- The replacement only has to be feasible under commitment. Uniqueness
of the optimal joint array then identifies the entire used response. -/
theorem Signal.pure_of_optimal (h : Signal p R z y)
    (ho : Optimal p S R (induced z y)) (hu : UniqueOpt p S R)
    {j : M} {i : I} (hji : 0 < z j i) : ∃ a, y j = pureReply a := by
  classical
  obtain ⟨a, ha, hbetter⟩ := h.better_pure S j
  let v : M → A → ℝ := fun k => if k = j then pureReply a else y k
  have hvj : v j = pureReply a := by simp [v]
  have hvk (k : M) (hk : k ≠ j) : v k = y k := by simp [v, hk]
  have hv : Signal p R z v := by
    refine ⟨h.nonneg, h.marginal, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        rw [hvj]
        exact pureReply_lottery a
      · rw [hvk k hk]
        exact h.response k
    · intro k b hb
      by_cases hk : k = j
      · subst k
        rw [hvj] at hb
        by_cases hab : a = b
        · subst b
          exact ha
        · simp [pureReply, hab] at hb
      · rw [hvk k hk] at hb
        exact h.rational k b hb
  have hle : payoff S (induced z y) ≤ payoff S (induced z v) := by
    rw [payoff_induced, payoff_induced]
    unfold signalPayoff
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = j
    · subst k
      rw [hvj]
      exact hbetter
    · rw [hvk k hk]
  have hov : Optimal p S R (induced z v) :=
    ⟨hv.feasible, fun w hw => (ho.2 w hw).trans hle⟩
  have heq := hu _ _ ho hov
  refine ⟨a, ?_⟩
  funext b
  have hdiff : y j b * z j i - v j b * z j i = 0 := by
    calc
      _ = ∑ k, (y k b * z k i - v k b * z k i) := by
        symm
        refine Finset.sum_eq_single j ?_ ?_
        · intro k _ hk
          rw [hvk k hk, sub_self]
        · simp
      _ = 0 := by
        rw [Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (congrFun (congrFun heq b) i)
  rw [hvj] at hdiff
  exact mul_right_cancel₀ hji.ne' (sub_eq_zero.mp hdiff)

theorem Signal.pure_message (h : Signal p R z y)
    (ho : Optimal p S R (induced z y)) (hu : UniqueOpt p S R)
    {a : A} {i : I} (hpos : 0 < induced z y a i) :
    ∃ j, 0 < z j i ∧ y j = pureReply a := by
  obtain ⟨j, hj⟩ := positive_term (v := fun j => y j a * z j i) hpos
  have hz : 0 < z j i := by
    refine lt_of_le_of_ne (h.nonneg j i) ?_
    intro he
    rw [← he, mul_zero] at hj
    exact lt_irrefl _ hj
  obtain ⟨b, hb⟩ := h.pure_of_optimal ho hu hz
  by_cases hba : b = a
  · subst b
    exact ⟨j, hz, hb⟩
  · rw [hb] at hj
    simp [pureReply, hba] at hj

def pool (p : I → ℝ) (g : I → A) (a : A) (i : I) : ℝ :=
  if g i = a then p i else 0

def Favored (S : Table I A) (C : Finset A) (g : I → A) : Prop :=
  (∀ i, g i ∈ C) ∧ ∀ i a, a ∈ C → S i a ≤ S i (g i)

theorem CheapTalk.pooling (h : CheapTalk p S R z y) (hp : FullPrior p)
    (ho : Optimal p S R (induced z y)) (hu : UniqueOpt p S R)
    (hs : ∀ i, Function.Injective (S i)) :
    ∃ g : I → A, induced z y = pool p g ∧ Favored S (Finset.univ.image g) g := by
  have hf := h.signal.feasible
  have hpos (i : I) : ∃ a, 0 < induced z y a i := by
    apply positive_term (v := fun a => induced z y a i)
    rw [hf.marginal i]
    exact hp.pos i
  let g : I → A := fun i => Classical.choose (hpos i)
  have hg (i : I) : 0 < induced z y (g i) i := Classical.choose_spec (hpos i)
  have hcomp (i : I) (a : A) (ha : 0 < induced z y a i)
      (k : I) (b : A) (hb : 0 < induced z y b k) : S i b ≤ S i a := by
    obtain ⟨j, hj, hjy⟩ := h.signal.pure_message ho hu ha
    obtain ⟨l, _, hly⟩ := h.signal.pure_message ho hu hb
    simpa only [hjy, hly, rowUtility_pure] using h.incentive i j l hj
  have hzero (i : I) (a : A) (ha : g i ≠ a) : induced z y a i = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hf.nonneg a i)
    intro hia
    exact ha (hs i (le_antisymm (hcomp i a hia i (g i) (hg i))
      (hcomp i (g i) (hg i) i a hia)))
  refine ⟨g, ?_, ?_⟩
  · funext a i
    unfold pool
    by_cases ha : g i = a
    · rw [if_pos ha, ← hf.marginal i]
      symm
      refine Finset.sum_eq_single a ?_ ?_
      · intro b _ hba
        exact hzero i b (fun hb => hba (hb.symm.trans ha))
      · simp
    · rw [if_neg ha]
      exact hzero i a ha
  · constructor
    · intro i
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro i a ha
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ha
      subst a
      exact hcomp i (g i) (hg i) k (g k) (hg k)

end Purity

/-- Strict comparisons against each distinct rival, using unnormalized masses. -/
def StrictBest (R : Table I A) (q : I → ℝ) (a : A) : Prop :=
  ∀ b, b ≠ a → score R b q < score R a q

def StateBest (R : Table I A) (i : I) (a : A) : Prop := ∀ b, R i b ≤ R i a

/-- Strict obedience survives removal of a sufficiently small amount of one state. -/
theorem StrictBest.removal {q : I → ℝ} {a : A} (hs : StrictBest R q a)
    (i : I) {w : ℝ} (hw : 0 < w) :
    ∃ d : ℝ, 0 < d ∧ d ≤ w ∧ ∀ b,
      score R b q - d * R i b ≤ score R a q - d * R i a := by
  classical
  have hsmall (b : A) : ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
      score R b q - d * R i b ≤ score R a q - d * R i a := by
    by_cases hba : b = a
    · subst b
      exact ⟨1, zero_lt_one, fun _ _ _ => le_rfl⟩
    have gap := hs b hba
    by_cases hsign : R i b < R i a
    · refine ⟨(score R a q - score R b q) / (R i a - R i b),
        div_pos (sub_pos.mpr gap) (sub_pos.mpr hsign), ?_⟩
      intro d _ hd
      have hle := (le_div_iff₀ (sub_pos.mpr hsign)).mp hd
      rw [mul_sub] at hle
      linarith only [hle]
    · refine ⟨1, zero_lt_one, ?_⟩
      intro d hd _
      exact sub_le_sub gap.le (mul_le_mul_of_nonneg_left (le_of_not_gt hsign) hd.le)
  let r : A → ℝ := fun b => Classical.choose (hsmall b)
  have hr (b : A) : 0 < r b ∧ ∀ d : ℝ, 0 < d → d ≤ r b →
      score R b q - d * R i b ≤ score R a q - d * R i a :=
    Classical.choose_spec (hsmall b)
  obtain ⟨b₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset A) r
    ⟨a, Finset.mem_univ a⟩
  have hd : 0 < min w (r b₀) := lt_min hw (hr b₀).1
  refine ⟨min w (r b₀), hd, min_le_left _ _, ?_⟩
  intro b
  exact (hr b).2 _ hd ((min_le_right _ _).trans (hmin b (Finset.mem_univ b)))

section Transfer
variable [DecidableEq I] [DecidableEq A]

def atom (i : I) (d : ℝ) (k : I) : ℝ := if k = i then d else 0

/-- Move mass d at state i from recommendation a to recommendation b. -/
def transferMass (x : A → I → ℝ) (i : I) (a b : A) (d : ℝ) (c : A) (k : I) : ℝ :=
  (x c k - (if c = a then atom i d k else 0)) + (if c = b then atom i d k else 0)

theorem sum_atom_if (U : Table I A) (i : I) (d : ℝ) (e : A)
    (P : Prop) [Decidable P] :
    (∑ k, (if P then atom i d k else 0) * U k e) = if P then d * U i e else 0 := by
  by_cases hp : P
  · simp only [if_pos hp]
    rw [Finset.sum_eq_single i]
    · simp [atom]
    · intro k _ hk
      simp [atom, hk]
    · simp
  · simp [hp]

theorem score_transfer (U : Table I A) (x : A → I → ℝ) (i : I)
    (a b c e : A) (d : ℝ) :
    score U e (transferMass x i a b d c) =
      (score U e (x c) - (if c = a then d * U i e else 0)) +
        (if c = b then d * U i e else 0) := by
  unfold score transferMass
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_atom_if]

theorem payoff_transfer (S : Table I A) (x : A → I → ℝ) (i : I)
    (a b : A) (d : ℝ) :
    payoff S (transferMass x i a b d) = payoff S x - d * S i a + d * S i b := by
  simp [payoff, score_transfer, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem Feasible.transfer (hx : Feasible p R x) {i : I} {a b : A} {d : ℝ}
    (hd : 0 < d) (hle : d ≤ x a i) (hb : StateBest R i b)
    (hsafe : ∀ e, score R e (x a) - d * R i e ≤ score R a (x a) - d * R i a) :
    Feasible p R (transferMass x i a b d) := by
  have hatom (k : I) : 0 ≤ atom i d k ∧ atom i d k ≤ x a k := by
    by_cases hk : k = i
    · subst k
      simpa [atom] using And.intro hd.le hle
    · simp [atom, hk, hx.nonneg a k]
  constructor
  · intro c k
    unfold transferMass
    apply add_nonneg
    · apply sub_nonneg.mpr
      by_cases hc : c = a
      · subst c
        simpa using (hatom k).2
      · simpa [hc] using hx.nonneg c k
    · by_cases hc : c = b
      · simpa [hc] using (hatom k).1
      · simp [hc]
  · intro k
    simp [transferMass, Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.marginal]
  · intro c e
    rw [score_transfer, score_transfer]
    apply add_le_add
    · by_cases hc : c = a
      · subst c
        simpa using hsafe e
      · simpa [hc] using hx.obedient c e
    · by_cases hc : c = b
      · subst c
        simpa using mul_le_mul_of_nonneg_left (hb e) hd.le
      · simp [hc]

/-- Revealing a small amount of a state cannot improve the sender payoff at
an optimum whose original recommendation has strict obedience. -/
theorem Optimal.no_better_revelation (ho : Optimal p S R x) {i : I} {a b : A}
    (hpos : 0 < x a i) (hs : StrictBest R (x a) a) (hb : StateBest R i b) :
    S i b ≤ S i a := by
  obtain ⟨d, hd, hle, hsafe⟩ := hs.removal i hpos
  have hopt := ho.2 _ (ho.1.transfer hd hle hb hsafe)
  rw [payoff_transfer] at hopt
  apply le_of_not_gt
  intro hgt
  have hmul := mul_lt_mul_of_pos_left hgt hd
  linarith only [hopt, hmul]

def subsetMass (p : I → ℝ) (E : Finset I) (i : I) : ℝ := if i ∈ E then p i else 0

/-- The generic receiver condition is required only on prior restrictions. -/
def SubsetRegular (p : I → ℝ) (R : Table I A) : Prop :=
  ∀ E : Finset I, E.Nonempty → Function.Injective (fun a => score R a (subsetMass p E))

theorem SubsetRegular.strict_pool (hr : SubsetRegular p R) (g : I → A) {a : A}
    (ha : a ∈ Finset.univ.image g) (hb : Best R (pool p g a) a) :
    StrictBest R (pool p g a) a := by
  let E : Finset I := Finset.univ.filter (fun i => g i = a)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  have hn : E.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have he : subsetMass p E = pool p g a := by
    funext k
    simp [subsetMass, E, pool]
  have hinj := hr E hn
  rw [he] at hinj
  intro b hba
  exact lt_of_le_of_ne (hb b) (fun h => hba (hinj h))

def GroupBest (p : I → ℝ) (R : Table I A) (C : Finset A) (g : I → A) : Prop :=
  ∀ a ∈ C, (∃ i, g i = a) ∧ StrictBest R (pool p g a) a

def NoDisclosureGain (S R : Table I A) (g : I → A) : Prop :=
  ∀ i b, StateBest R i b → S i b ≤ S i (g i)

def Candidate (p : I → ℝ) (S R : Table I A) (C : Finset A) : Prop :=
  ∃ g : I → A, Favored S C g ∧ GroupBest p R C g ∧ NoDisclosureGain S R g

/-- Deterministic containment underlying the union over possible action sets. -/
theorem CheapTalk.necessary_candidate (h : CheapTalk p S R z y) (hp : FullPrior p)
    (ho : Optimal p S R (induced z y)) (hu : UniqueOpt p S R)
    (hs : ∀ i, Function.Injective (S i)) (hr : SubsetRegular p R) :
    ∃ C : Finset A, C.Nonempty ∧ Candidate p S R C := by
  obtain ⟨g, he, htop⟩ := h.pooling hp ho hu hs
  rw [he] at ho
  have hstrict (a : A) (ha : a ∈ Finset.univ.image g) : StrictBest R (pool p g a) a :=
    hr.strict_pool g ha (ho.1.obedient a)
  obtain ⟨i₀, _⟩ := hp.some_state
  refine ⟨Finset.univ.image g, ⟨g i₀, htop.1 i₀⟩, g, htop, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    exact ⟨⟨i, hi⟩, hstrict a ha⟩
  · intro i b hb
    have hpos : 0 < pool p g (g i) i := by simpa [pool] using hp.pos i
    exact ho.no_better_revelation hpos (hstrict (g i) (htop.1 i)) hb

/-- Equal best values force the two fixed-set restrictions whenever the
three genericity conditions hold. -/
theorem equal_values_require_candidate [Nonempty A] (hp : FullPrior p)
    (hs : ∀ i, Function.Injective (S i)) (hr : SubsetRegular p R)
    (hu : UniqueOpt p S R) (he : cheapTalkValue p S R = persuasionValue p S R) :
    ∃ C : Finset A, C.Nonempty ∧ Candidate p S R C := by
  obtain ⟨x, hx, hval⟩ := hp.persuasion_attained S R
  obtain ⟨w, v, _, hw, _, hwv⟩ := hp.cheapTalk_attained S R
  have ho : Optimal p S R (induced w v) := by
    refine ⟨hw.signal.feasible, ?_⟩
    intro u hfeas
    rw [payoff_induced, hwv, he, ← hval]
    exact hx.2 u hfeas
  exact hw.necessary_candidate hp ho hu hs hr

end Transfer
end FE191
end


noncomputable section
namespace FE191

open Finset MeasureTheory
open scoped ENNReal

/-- The first coordinate is the sender array and the second is the receiver array. -/
abbrev Game (I A : Type) := Table I A × Table I A

section Projections

/-- A closed relation with witnesses in one fixed compact set has closed projection. -/
theorem closed_bounded_exists {D W : Type} [TopologicalSpace D] [TopologicalSpace W]
    {K : Set W} {P : D → W → Prop} (hK : IsCompact K)
    (hP : IsClosed {z : D × W | P z.1 z.2})
    (hb : ∀ d w, P d w → w ∈ K) : IsClosed {d | ∃ w, P d w} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun z : D × K => (z.1, z.2.1)) := by fun_prop
  have hc : IsClosed {z : D × K | P z.1 z.2.1} := hP.preimage hcont
  have he : {d | ∃ w, P d w} = Prod.fst '' {z : D × K | P z.1 z.2.1} := by
    ext d
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(d, ⟨w, hb d w hw⟩), hw, rfl⟩
    · rintro ⟨⟨e, w⟩, hw, rfl⟩
      exact ⟨w.1, hw⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem measurable_of_closed_upper {D : Type} [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {f : D → ℝ}
    (h : IsClosed {z : D × ℝ | z.2 ≤ f z.1}) : Measurable f := by
  apply measurable_of_Iio
  intro a
  have he : f ⁻¹' Set.Iio a =
      ((fun d : D => (d, a)) ⁻¹' {z : D × ℝ | z.2 ≤ f z.1})ᶜ := by
    ext d
    simp
  rw [he]
  have hc : Continuous (fun d : D => (d, a)) := by fun_prop
  exact (h.preimage hc).measurableSet.compl

variable {I A M : Type} [Fintype I] [Fintype A] [Fintype M]
variable {p : I → ℝ} {S R : Table I A} {x : A → I → ℝ}

theorem Feasible.mem_box (h : Feasible p R x) :
    x ∈ Set.Icc (0 : A → I → ℝ) (fun _ => p) := by
  refine ⟨h.nonneg, ?_⟩
  intro a i
  change x a i ≤ p i
  rw [← h.marginal i]
  exact term_le_total (v := fun b => x b i) (fun b => h.nonneg b i) a

theorem CheapTalk.mem_box {w : TalkPlan I A M} (h : CheapTalk p S R w.1 w.2) :
    w ∈ (Set.Icc (0 : M → I → ℝ) (fun _ => p)) ×ˢ
      (Set.Icc (0 : M → A → ℝ) (fun _ _ => 1)) := by
  refine ⟨⟨h.signal.nonneg, ?_⟩, ⟨fun j => (h.signal.response j).nonneg, ?_⟩⟩
  · intro j i
    change w.1 j i ≤ p i
    rw [← h.signal.marginal i]
    exact term_le_total (v := fun k => w.1 k i) (fun k => h.signal.nonneg k i) j
  · intro j a
    change w.2 j a ≤ 1
    exact (term_le_total (h.signal.response j).nonneg a).trans_eq
      (h.signal.response j).total

/-- An extra closed restriction on the joint array is allowed. This is useful
for detecting optimal arrays separated in one coordinate. -/
def feasibleUpper (p : I → ℝ) (F : Set (A → I → ℝ)) : Set (Game I A × ℝ) :=
  {z | ∃ w, Feasible p z.1.2 w ∧ w ∈ F ∧ z.2 ≤ payoff z.1.1 w}

theorem closed_feasibleUpper (p : I → ℝ) {F : Set (A → I → ℝ)} (hF : IsClosed F) :
    IsClosed (feasibleUpper p F) := by
  let P : (Game I A × ℝ) → (A → I → ℝ) → Prop := fun z w =>
    Feasible p z.1.2 w ∧ w ∈ F ∧ z.2 ≤ payoff z.1.1 w
  refine closed_bounded_exists (P := P)
    (K := Set.Icc (0 : A → I → ℝ) (fun _ => p)) isCompact_Icc ?_ ?_
  · have h₁ : IsClosed {z : (Game I A × ℝ) × (A → I → ℝ) |
        Feasible p z.1.1.2 z.2} :=
      closed_feasible p (r := fun z : (Game I A × ℝ) × (A → I → ℝ) => z.1.1.2)
        (u := Prod.snd) (by fun_prop) continuous_snd
    have h₂ : IsClosed {z : (Game I A × ℝ) × (A → I → ℝ) |
        z.1.2 ≤ payoff z.1.1.1 z.2} := by
      apply isClosed_le
      · fun_prop
      · unfold payoff score
        fun_prop
    exact h₁.inter ((hF.preimage continuous_snd).inter h₂)
  · intro z w hw
    exact hw.1.mem_box

theorem closed_talkUpper (p : I → ℝ) (A M : Type) [Fintype A] [Fintype M] :
    IsClosed {z : Game I A × ℝ | ∃ w : TalkPlan I A M,
      CheapTalk p z.1.1 z.1.2 w.1 w.2 ∧ z.2 ≤ planPayoff z.1.1 w} := by
  let P : (Game I A × ℝ) → TalkPlan I A M → Prop := fun z w =>
    CheapTalk p z.1.1 z.1.2 w.1 w.2 ∧ z.2 ≤ planPayoff z.1.1 w
  let K := (Set.Icc (0 : M → I → ℝ) (fun _ => p)) ×ˢ
    (Set.Icc (0 : M → A → ℝ) (fun _ _ => 1))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  refine closed_bounded_exists (P := P) hK ?_ ?_
  · have h₁ : IsClosed {z : (Game I A × ℝ) × TalkPlan I A M |
        CheapTalk p z.1.1.1 z.1.1.2 z.2.1 z.2.2} :=
      closed_talk p (D := (Game I A × ℝ) × TalkPlan I A M)
        (s := fun z => z.1.1.1) (r := fun z => z.1.1.2)
        (u := fun z => z.2.1) (v := fun z => z.2.2)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have h₂ : IsClosed {z : (Game I A × ℝ) × TalkPlan I A M |
        z.1.2 ≤ planPayoff z.1.1.1 z.2} := by
      apply isClosed_le
      · fun_prop
      · unfold planPayoff signalPayoff rowUtility
        fun_prop
    exact h₁.inter h₂
  · intro z w hw
    exact CheapTalk.mem_box (w := w) hw.1

variable [Nonempty A]

theorem measurable_persuasionValue (hp : FullPrior p) :
    Measurable (fun G : Game I A => persuasionValue p G.1 G.2) := by
  apply measurable_of_closed_upper
  have he : {z : Game I A × ℝ | z.2 ≤ persuasionValue p z.1.1 z.1.2} =
      feasibleUpper p (Set.univ : Set (A → I → ℝ)) := by
    ext z
    obtain ⟨w, hw, hv⟩ := hp.persuasion_attained z.1.1 z.1.2
    constructor
    · intro hz
      exact ⟨w, hw.1, Set.mem_univ _, le_trans hz hv.ge⟩
    · rintro ⟨u, hu, _, hle⟩
      exact hle.trans ((hw.2 u hu).trans_eq hv)
  rw [he]
  exact closed_feasibleUpper p isClosed_univ

theorem measurable_cheapTalkValue (hp : FullPrior p) :
    Measurable (fun G : Game I A => cheapTalkValue p G.1 G.2) := by
  apply measurable_of_closed_upper
  have he : {z : Game I A × ℝ | z.2 ≤ cheapTalkValue p z.1.1 z.1.2} =
      {z : Game I A × ℝ | ∃ w : TalkPlan I A (Labels I A),
        CheapTalk p z.1.1 z.1.2 w.1 w.2 ∧ z.2 ≤ planPayoff z.1.1 w} := by
    ext z
    obtain ⟨w, hw, hmax, hv⟩ := hp.talk_max z.1.1 z.1.2
    constructor
    · intro hz
      exact ⟨w, hw, le_trans hz hv.ge⟩
    · rintro ⟨u, hu, hle⟩
      exact hle.trans ((hmax u hu).trans_eq hv)
  rw [he]
  exact closed_talkUpper p A (Labels I A)

def equalityEvent (p : I → ℝ) (A : Type) [Fintype A] : Set (Game I A) :=
  {G | cheapTalkValue p G.1 G.2 = persuasionValue p G.1 G.2}

def gainEvent (p : I → ℝ) (A : Type) [Fintype A] : Set (Game I A) :=
  {G | cheapTalkValue p G.1 G.2 < persuasionValue p G.1 G.2}

theorem measurable_equalityEvent (hp : FullPrior p) : MeasurableSet (equalityEvent p A) :=
  measurableSet_eq_fun (measurable_cheapTalkValue hp) (measurable_persuasionValue hp)

theorem measurable_gainEvent (hp : FullPrior p) : MeasurableSet (gainEvent p A) :=
  measurableSet_lt (measurable_cheapTalkValue hp) (measurable_persuasionValue hp)

theorem gainEvent_eq_compl (hp : FullPrior p) : gainEvent p A = (equalityEvent p A)ᶜ := by
  ext G
  change cheapTalkValue p G.1 G.2 < persuasionValue p G.1 G.2 ↔
    ¬ cheapTalkValue p G.1 G.2 = persuasionValue p G.1 G.2
  exact ⟨ne_of_lt, fun h => lt_of_le_of_ne (weak_dominance hp G.1 G.2) h⟩

theorem measurable_optimal_in (hp : FullPrior p) {F : Set (A → I → ℝ)} (hF : IsClosed F) :
    MeasurableSet {G : Game I A | ∃ w, Optimal p G.1 G.2 w ∧ w ∈ F} := by
  let f : Game I A → Game I A × ℝ := fun G => (G, persuasionValue p G.1 G.2)
  have hf : Measurable f := measurable_id.prodMk (measurable_persuasionValue hp)
  have he : {G : Game I A | ∃ w, Optimal p G.1 G.2 w ∧ w ∈ F} =
      f ⁻¹' feasibleUpper p F := by
    ext G
    obtain ⟨x, hx, hv⟩ := hp.persuasion_attained G.1 G.2
    constructor
    · rintro ⟨w, hw, hF'⟩
      exact ⟨w, hw.1, hF', hv.ge.trans (hw.2 x hx.1)⟩
    · rintro ⟨w, hw, hF', hle⟩
      refine ⟨w, ⟨hw, ?_⟩, hF'⟩
      intro u hu
      exact (hx.2 u hu).trans (hv.le.trans hle)
  rw [he]
  exact (closed_feasibleUpper p hF).measurableSet.preimage hf

theorem measurable_optimumGap (hp : FullPrior p) (i : I) (a : A) (lo hi : ℝ) :
    MeasurableSet {G : Game I A | OptimumGap p G.1 G.2 i a lo hi} := by
  let L := {w : A → I → ℝ | w a i ≤ lo}
  let H := {w : A → I → ℝ | hi ≤ w a i}
  have hL : IsClosed L := by unfold L; apply isClosed_le <;> fun_prop
  have hH : IsClosed H := by unfold H; apply isClosed_le <;> fun_prop
  have he : {G : Game I A | OptimumGap p G.1 G.2 i a lo hi} =
      {G : Game I A | ∃ w, Optimal p G.1 G.2 w ∧ w ∈ L} ∩
      {G : Game I A | ∃ w, Optimal p G.1 G.2 w ∧ w ∈ H} := by
    ext G
    constructor
    · rintro ⟨u, v, hu, hv, hul, hvh⟩
      exact ⟨⟨u, hu, hul⟩, ⟨v, hv, hvh⟩⟩
    · rintro ⟨⟨u, hu, hul⟩, ⟨v, hv, hvh⟩⟩
      exact ⟨u, v, hu, hv, hul, hvh⟩
  rw [he]
  exact (measurable_optimal_in hp hL).inter (measurable_optimal_in hp hH)

end Projections

section PayoffLaw

/-- Each utility coordinate lies in the unit interval. -/
def rowCube (A : Type) : Set (A → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

def tableCube (I A : Type) : Set (Table I A) :=
  Set.pi Set.univ (fun _ => rowCube A)

def gameCube (I A : Type) : Set (Game I A) := tableCube I A ×ˢ tableCube I A

/-- Product Lebesgue measure on both payoff arrays restricted to the unit cube. -/
def draw (I A : Type) [Fintype I] [Fintype A] : Measure (Game I A) :=
  volume.restrict (gameCube I A)

theorem closed_rowCube (A : Type) : IsClosed (rowCube A) := by
  have he : rowCube A = Set.Icc (0 : A → ℝ) (fun _ => 1) := by
    ext u
    constructor
    · intro h
      exact ⟨fun a => (h a (Set.mem_univ a)).1, fun a => (h a (Set.mem_univ a)).2⟩
    · intro h a _
      exact ⟨h.1 a, h.2 a⟩
  rw [he]
  exact isClosed_Icc

theorem closed_tableCube (I A : Type) : IsClosed (tableCube I A) := by
  have he : tableCube I A = {U : Table I A | ∀ i, U i ∈ rowCube A} := by
    ext U
    exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  rw [he]
  apply closed_forall
  intro i
  exact (closed_rowCube A).preimage (continuous_apply i)

theorem closed_gameCube (I A : Type) : IsClosed (gameCube I A) :=
  (closed_tableCube I A).prod (closed_tableCube I A)

theorem volume_rowCube (A : Type) [Fintype A] : volume (rowCube A) = 1 := by
  change (Measure.pi (fun _ : A => (volume : Measure ℝ)))
    (Set.pi Set.univ (fun _ : A => Set.Icc (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

variable {I A : Type} [Fintype I] [Fintype A]

theorem volume_pi_rows (W : I → Set (A → ℝ)) :
    volume (Set.pi Set.univ W) = ∏ i, volume (W i) := by
  change (Measure.pi (fun _ : I => (volume : Measure (A → ℝ))))
    (Set.pi Set.univ W) = _
  rw [Measure.pi_pi]

theorem volume_tableCube (I A : Type) [Fintype I] [Fintype A] :
    volume (tableCube I A) = 1 := by
  unfold tableCube
  rw [volume_pi_rows]
  simp [volume_rowCube]

theorem volume_table_prod (E F : Set (Table I A)) :
    volume (E ×ˢ F) = volume E * volume F := by
  change ((volume : Measure (Table I A)).prod volume) (E ×ˢ F) = _
  rw [Measure.prod_prod]

theorem volume_gameCube (I A : Type) [Fintype I] [Fintype A] :
    volume (gameCube I A) = 1 := by
  unfold gameCube
  rw [volume_table_prod, volume_tableCube, one_mul]

instance draw_probability (I A : Type) [Fintype I] [Fintype A] :
    IsProbabilityMeasure (draw I A) where
  measure_univ := by rw [draw, Measure.restrict_apply_univ, volume_gameCube]

/-- Hold the receiver's entire payoff table fixed before integrating over sender rows. -/
def senderSlice (E : Set (Game I A)) (R : Table I A) : Set (Table I A) :=
  {S | (S, R) ∈ E} ∩ tableCube I A

theorem draw_by_receiver {E : Set (Game I A)} (hE : MeasurableSet E) :
    draw I A E = ∫⁻ R in tableCube I A, volume (senderSlice E R) ∂volume := by
  rw [draw, Measure.restrict_apply hE]
  change ((volume : Measure (Table I A)).prod volume) (E ∩ gameCube I A) = _
  rw [Measure.prod_apply_symm (hE.inter (closed_gameCube I A).measurableSet)]
  rw [← lintegral_indicator (closed_tableCube I A).measurableSet]
  apply lintegral_congr
  intro R
  by_cases hR : R ∈ tableCube I A
  · rw [Set.indicator_of_mem hR]
    have he : (fun S : Table I A => (S, R)) ⁻¹' (E ∩ gameCube I A) = senderSlice E R := by
      ext S
      simp [gameCube, senderSlice, hR]
    rw [he]
  · rw [Set.indicator_of_notMem hR]
    have he : (fun S : Table I A => (S, R)) ⁻¹' (E ∩ gameCube I A) = ∅ := by
      ext S
      simp [gameCube, hR]
    rw [he, measure_empty]

end PayoffLaw

section NullLines

variable {I A : Type} [Fintype I] [Fintype A]

/-- Relabeling independent coordinates and applying a measure-preserving map
in each coordinate preserves the product law. -/
theorem preserve_pi_relabel {B D : Type} [Fintype B] [MeasureSpace D]
    [SigmaFinite (volume : Measure D)] (e : Equiv.Perm B) (f : B → D → D)
    (hf : ∀ b, MeasurePreserving (f b) volume volume) :
    MeasurePreserving (fun x : B → D => fun b => f b (x (e b))) volume volume := by
  let T : (B → D) → B → D := fun x b => f b (x (e b))
  have hT : Measurable T := Measurable.of_eval fun b =>
    (hf b).measurable.comp (measurable_pi_apply (e b))
  refine ⟨hT, ?_⟩
  change Measure.map T (Measure.pi (fun _ : B => (volume : Measure D))) =
    Measure.pi (fun _ : B => (volume : Measure D))
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hms : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.pi Set.countable_univ (fun b _ => hs b)
  let w : B → Set D := fun j => f (e.symm j) ⁻¹' s (e.symm j)
  have he : T ⁻¹' Set.pi Set.univ s = Set.pi Set.univ w := by
    ext x
    constructor
    · intro hx j _
      change f (e.symm j) (x j) ∈ s (e.symm j)
      have h : f (e.symm j) (x (e (e.symm j))) ∈ s (e.symm j) :=
        hx (e.symm j) (Set.mem_univ _)
      simpa only [Equiv.apply_symm_apply] using h
    · intro hx b _
      change f b (x (e b)) ∈ s b
      have h : f (e.symm (e b)) (x (e b)) ∈ s (e.symm (e b)) :=
        hx (e b) (Set.mem_univ _)
      simpa only [Equiv.symm_apply_apply] using h
  rw [Measure.map_apply hT hms, he, Measure.pi_pi]
  refine Fintype.prod_equiv e.symm _ _ ?_
  intro j
  exact (hf (e.symm j)).measure_preimage (hs (e.symm j)).nullMeasurableSet

/-- Translate a payoff table by translating its real coordinates separately. -/
theorem preserve_translate_table (v : Table I A) :
    MeasurePreserving (fun U : Table I A => v + U) volume volume := by
  refine preserve_pi_relabel (Equiv.refl I) (fun i (u : A → ℝ) => v i + u) ?_
  intro i
  exact preserve_pi_relabel (Equiv.refl A) (fun a (t : ℝ) => v i a + t)
    (fun a => measurePreserving_add_left (volume : Measure ℝ) (v i a))

theorem preserve_translate_game (v : Game I A) :
    MeasurePreserving (fun G : Game I A => v + G) volume volume := by
  exact (preserve_translate_table v.1).prod (preserve_translate_table v.2)

/-- Translation invariance and Fubini turn a one-point bound on each line
into a null-set statement for the entire array space. -/
theorem volume_zero_of_lines {E : Set (Game I A)} (hE : MeasurableSet E)
    (u : ℝ → Game I A) (hu : Continuous u)
    (hs : ∀ G : Game I A, {t : ℝ | u t + G ∈ E}.Subsingleton) : volume E = 0 := by
  let F : Set (ℝ × Game I A) := {z | u z.1 + z.2 ∈ E}
  have hF : MeasurableSet F :=
    hE.preimage ((hu.comp continuous_fst).add continuous_snd).measurable
  have hzero : ((volume : Measure ℝ).prod (volume : Measure (Game I A))) F = 0 := by
    rw [Measure.prod_apply_symm hF]
    have hx (G : Game I A) : volume ((fun t : ℝ => (t, G)) ⁻¹' F) = 0 :=
      (hs G).countable.measure_zero volume
    simp only [hx, lintegral_zero]
  rw [Measure.prod_apply hF] at hzero
  have ht (t : ℝ) : volume (Prod.mk t ⁻¹' F) = volume E :=
    (preserve_translate_game (u t)).measure_preimage hE.nullMeasurableSet
  simp only [ht, lintegral_const] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by simp)

variable [DecidableEq I] [DecidableEq A]

def bump (i : I) (a : A) (t : ℝ) : Table I A :=
  fun k b => if b = a ∧ k = i then t else 0

theorem continuous_bump (i : I) (a : A) : Continuous (bump i a) := by
  refine continuous_pi fun k => continuous_pi fun b => ?_
  by_cases h : b = a ∧ k = i
  · simp only [bump, if_pos h]
    exact continuous_id
  · simp only [bump, if_neg h]
    exact continuous_const

theorem null_vary_sender {E : Set (Game I A)} (i : I) (a : A) (hE : MeasurableSet E)
    (hs : ∀ S R : Table I A, {t : ℝ | (perturb S i a t, R) ∈ E}.Subsingleton) :
    volume E = 0 := by
  refine volume_zero_of_lines hE (fun t => (bump i a t, 0))
    ((continuous_bump i a).prodMk continuous_const) ?_
  intro G
  have he (t : ℝ) : (bump i a t, (0 : Table I A)) + G =
      (perturb G.1 i a t, G.2) := by
    apply Prod.ext
    · funext k b
      exact add_comm (bump i a t k b) (G.1 k b)
    · exact zero_add G.2
  intro s h₁ t h₂
  change (bump i a s, (0 : Table I A)) + G ∈ E at h₁
  change (bump i a t, (0 : Table I A)) + G ∈ E at h₂
  rw [he] at h₁ h₂
  exact hs G.1 G.2 h₁ h₂

theorem null_vary_receiver {E : Set (Game I A)} (i : I) (a : A) (hE : MeasurableSet E)
    (hs : ∀ S R : Table I A, {t : ℝ | (S, perturb R i a t) ∈ E}.Subsingleton) :
    volume E = 0 := by
  refine volume_zero_of_lines hE (fun t => (0, bump i a t))
    (continuous_const.prodMk (continuous_bump i a)) ?_
  intro G
  have he (t : ℝ) : ((0 : Table I A), bump i a t) + G =
      (G.1, perturb G.2 i a t) := by
    apply Prod.ext
    · exact zero_add G.1
    · funext k b
      exact add_comm (bump i a t k b) (G.2 k b)
  intro s h₁ t h₂
  change ((0 : Table I A), bump i a s) + G ∈ E at h₁
  change ((0 : Table I A), bump i a t) + G ∈ E at h₂
  rw [he] at h₁ h₂
  exact hs G.1 G.2 h₁ h₂

theorem score_perturb (U : Table I A) (i : I) (a b : A) (t : ℝ) (q : I → ℝ) :
    score (perturb U i a t) b q = score U b q + if b = a then q i * t else 0 := by
  unfold score perturb
  simp only [mul_add, Finset.sum_add_distrib]
  apply congrArg (fun r : ℝ => score U b q + r)
  rw [Finset.sum_eq_single i]
  · by_cases h : b = a <;> simp [h]
  · intro k _ hk
    simp [hk]
  · simp

end NullLines

section Genericity

/-- A countable family of comparisons with null tie events is simultaneously strict. -/
theorem ae_injective_family {Ω J B : Type} [MeasurableSpace Ω] [Countable J] [Countable B]
    {μ : Measure Ω} (P : J → Prop) (f : Ω → J → B → ℝ)
    (h : ∀ j, P j → ∀ a b, a ≠ b → μ {ω | f ω j a = f ω j b} = 0) :
    ∀ᵐ ω ∂μ, ∀ j, P j → Function.Injective (f ω j) := by
  refine ae_all_iff.mpr fun j => ?_
  by_cases hj : P j
  · have hne : ∀ᵐ ω ∂μ, ∀ a b, a ≠ b → f ω j a ≠ f ω j b := by
      refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun _ hn => (hn hab).elim
      · have hn : ∀ᵐ ω ∂μ, f ω j a ≠ f ω j b := by
          rw [ae_iff]
          simp only [ne_eq, not_not]
          exact h j hj a b hab
        exact hn.mono fun _ hw _ => hw
    refine hne.mono ?_
    intro ω hω _ a b he
    by_contra hab
    exact hω a b hab he
  · exact Filter.Eventually.of_forall fun _ hp => (hj hp).elim

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable {p : I → ℝ}

theorem ae_sender_injective :
    ∀ᵐ G : Game I A ∂volume, ∀ i, Function.Injective (G.1 i) := by
  have h : ∀ᵐ G : Game I A ∂volume, ∀ i, True → Function.Injective (G.1 i) := by
    refine ae_injective_family (fun _ : I => True) (fun G : Game I A => G.1) ?_
    intro i _ a b hab
    have hc : IsClosed {G : Game I A | G.1 i a = G.1 i b} := by
      apply isClosed_eq <;> fun_prop
    refine null_vary_sender i a hc.measurableSet ?_
    intro S R s hs t ht
    change perturb S i a s i a = perturb S i a s i b at hs
    change perturb S i a t i a = perturb S i a t i b at ht
    simp [perturb, hab.symm] at hs ht
    exact add_left_cancel (hs.trans ht.symm)
  exact h.mono fun _ hG i => hG i trivial

theorem ae_subsetRegular (hp : FullPrior p) :
    ∀ᵐ G : Game I A ∂volume, SubsetRegular p G.2 := by
  refine ae_injective_family (fun E : Finset I => E.Nonempty)
    (fun (G : Game I A) E a => score G.2 a (subsetMass p E)) ?_
  intro E hE a b hab
  obtain ⟨i, hi⟩ := hE
  have hc (c : A) : Continuous (fun G : Game I A => score G.2 c (subsetMass p E)) := by
    unfold score
    fun_prop
  refine null_vary_receiver i a (isClosed_eq (hc a) (hc b)).measurableSet ?_
  intro S R s hs t ht
  change score (perturb R i a s) a (subsetMass p E) =
    score (perturb R i a s) b (subsetMass p E) at hs
  change score (perturb R i a t) a (subsetMass p E) =
    score (perturb R i a t) b (subsetMass p E) at ht
  simp [score_perturb, hab.symm, subsetMass, hi] at hs ht
  exact mul_left_cancel₀ (hp.pos i).ne' (add_left_cancel (hs.trans ht.symm))

variable [Nonempty A]

/-- Rational gaps make the exceptional set countable even though the feasible
joint distributions form a continuum. -/
theorem ae_uniqueOpt (hp : FullPrior p) :
    ∀ᵐ G : Game I A ∂volume, UniqueOpt p G.1 G.2 := by
  have hg : ∀ᵐ G : Game I A ∂volume, ∀ (i : I) (a : A) (l r : ℚ),
      (l : ℝ) < (r : ℝ) → ¬ OptimumGap p G.1 G.2 i a l r := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun a =>
      ae_all_iff.mpr fun l => ae_all_iff.mpr fun r => ?_
    by_cases hlr : (l : ℝ) < (r : ℝ)
    · have hn : ∀ᵐ G : Game I A ∂volume, ¬ OptimumGap p G.1 G.2 i a l r := by
        rw [ae_iff]
        simp only [not_not]
        refine null_vary_sender i a (measurable_optimumGap hp i a l r) ?_
        intro S R
        exact optimumGap_subsingleton p S R i a hlr
      exact hn.mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hlr h).elim
  refine hg.mono ?_
  intro G hG u v hu hv
  have hle (x y : A → I → ℝ) (hx : Optimal p G.1 G.2 x) (hy : Optimal p G.1 G.2 y)
      (a : A) (i : I) : x a i ≤ y a i := by
    apply le_of_not_gt
    intro hlt
    obtain ⟨l, hyl, hlx⟩ := exists_rat_btwn hlt
    obtain ⟨r, hlr, hrx⟩ := exists_rat_btwn hlx
    exact hG i a l r hlr ⟨y, x, hy, hx, hyl.le, hrx.le⟩
  funext a i
  exact le_antisymm (hle u v hu hv a i) (hle v u hv hu a i)

/-- Each prior is fixed outside the probability quantifier. -/
theorem ae_equal_requires_candidate (hp : FullPrior p) :
    ∀ᵐ G ∂draw I A, G ∈ equalityEvent p A →
      ∃ C : Finset A, C.Nonempty ∧ Candidate p G.1 G.2 C := by
  unfold draw
  apply ae_restrict_of_ae
  filter_upwards [ae_sender_injective (I := I) (A := A),
    ae_subsetRegular (A := A) hp, ae_uniqueOpt (A := A) hp] with G hs hr hu
  intro he
  exact equal_values_require_candidate hp hs hr hu he

end Genericity

section MeasurableEvents

variable {Ω : Type} [MeasurableSpace Ω]

theorem ms_forall {J : Type} [Countable J] {P : Ω → J → Prop}
    (h : ∀ j, MeasurableSet {ω | P ω j}) : MeasurableSet {ω | ∀ j, P ω j} := by
  have he : {ω | ∀ j, P ω j} = ⋂ j, {ω | P ω j} := by ext ω; simp
  rw [he]
  exact MeasurableSet.iInter h

theorem ms_exists {J : Type} [Countable J] {P : Ω → J → Prop}
    (h : ∀ j, MeasurableSet {ω | P ω j}) : MeasurableSet {ω | ∃ j, P ω j} := by
  have he : {ω | ∃ j, P ω j} = ⋃ j, {ω | P ω j} := by ext ω; simp
  rw [he]
  exact MeasurableSet.iUnion h

theorem ms_fact (P : Prop) : MeasurableSet { _ω : Ω | P} := by
  by_cases h : P <;> simp [h]

theorem ms_and {P Q : Ω → Prop} (hp : MeasurableSet {ω | P ω})
    (hq : MeasurableSet {ω | Q ω}) : MeasurableSet {ω | P ω ∧ Q ω} := hp.inter hq

theorem ms_imp {P Q : Ω → Prop} (hp : MeasurableSet {ω | P ω})
    (hq : MeasurableSet {ω | Q ω}) : MeasurableSet {ω | P ω → Q ω} := by
  have he : {ω | P ω → Q ω} = {ω | P ω}ᶜ ∪ {ω | Q ω} := by
    ext ω
    simp [imp_iff_not_or]
  rw [he]
  exact hp.compl.union hq

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def groupEvent (p : I → ℝ) (C : Finset A) (g : I → A) : Set (Table I A) :=
  {R | GroupBest p R C g}

def candidateEvent (p : I → ℝ) (C : Finset A) : Set (Game I A) :=
  {G | Candidate p G.1 G.2 C}

theorem measurable_stateBest (i : I) (a : A) :
    MeasurableSet {G : Game I A | StateBest G.2 i a} := by
  unfold StateBest
  apply ms_forall
  intro b
  apply IsClosed.measurableSet
  apply isClosed_le <;> fun_prop

theorem measurable_groupEvent (p : I → ℝ) (C : Finset A) (g : I → A) :
    MeasurableSet (groupEvent p C g) := by
  unfold groupEvent GroupBest
  apply ms_forall
  intro a
  apply ms_imp (ms_fact _)
  apply ms_and (ms_fact _)
  unfold StrictBest
  apply ms_forall
  intro b
  apply ms_imp (ms_fact _)
  apply IsOpen.measurableSet
  apply isOpen_lt <;> unfold score <;> fun_prop

theorem measurable_candidateEvent (p : I → ℝ) (C : Finset A) :
    MeasurableSet (candidateEvent p C) := by
  classical
  unfold candidateEvent Candidate
  apply ms_exists
  intro g
  apply ms_and
  · unfold Favored
    apply ms_and (ms_fact _)
    apply ms_forall
    intro i
    apply ms_forall
    intro a
    apply ms_imp (ms_fact _)
    apply IsClosed.measurableSet
    apply isClosed_le <;> fun_prop
  · apply ms_and
    · exact (measurable_groupEvent p C g).preimage measurable_snd
    · unfold NoDisclosureGain
      apply ms_forall
      intro i
      apply ms_forall
      intro b
      apply ms_imp (measurable_stateBest i b)
      apply IsClosed.measurableSet
      apply isClosed_le <;> fun_prop

/-- Test only the receiver favorites on the specified set of states. -/
def distinctTest (J : Finset I) (A : Type) : Set (Game I A) :=
  {G | ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ a, StateBest G.2 i a → ¬ StateBest G.2 j a}

theorem measurable_distinctTest (J : Finset I) : MeasurableSet (distinctTest J A) := by
  unfold distinctTest
  apply ms_forall
  intro i
  apply ms_imp (ms_fact _)
  apply ms_forall
  intro j
  apply ms_imp (ms_fact _)
  apply ms_imp (ms_fact _)
  apply ms_forall
  intro a
  apply ms_imp (measurable_stateBest i a)
  exact (measurable_stateBest j a).compl

/-- The exceptional test event is counted once, independently of the number
of candidate action sets. -/
theorem equality_le_tested_union [Nonempty A] {p : I → ℝ} (hp : FullPrior p)
    (D : Set (Game I A)) :
    draw I A (equalityEvent p A) ≤ draw I A Dᶜ +
      ∑ C ∈ (Finset.univ : Finset (Finset A)).filter Finset.Nonempty,
        draw I A (D ∩ candidateEvent p C) := by
  classical
  let L := (Finset.univ : Finset (Finset A)).filter Finset.Nonempty
  have hs : equalityEvent p A ≤ᵐ[draw I A]
      Dᶜ ∪ ⋃ C ∈ L, D ∩ candidateEvent p C := by
    refine (ae_equal_requires_candidate (A := A) hp).mono ?_
    intro G hG he
    by_cases hd : G ∈ D
    · obtain ⟨C, hc, hcan⟩ := hG he
      have hL : C ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, hL, hd, hcan⟩)
    · exact Or.inl hd
  refine (measure_mono_ae hs).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add le_rfl (measure_biUnion_finset_le L (fun C => D ∩ candidateEvent p C))

end MeasurableEvents

section FixedSetReduction

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- A prescribed action weakly dominates all actions in C in a single row. -/
def winBox (C : Finset A) (a : A) : Set (A → ℝ) :=
  {u | u ∈ rowCube A ∧ ∀ b ∈ C, u b ≤ u a}

theorem closed_winBox (C : Finset A) (a : A) : IsClosed (winBox C a) := by
  have hc : IsClosed {u : A → ℝ | ∀ b : ↥C, u b.1 ≤ u a} := by
    apply closed_forall
    intro b
    apply isClosed_le <;> fun_prop
  have he : winBox C a = rowCube A ∩ {u : A → ℝ | ∀ b : ↥C, u b.1 ≤ u a} := by
    ext u
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨hu, fun b => h b.1 b.2⟩
    · rintro ⟨hu, h⟩
      exact ⟨hu, fun b hb => h ⟨b, hb⟩⟩
  rw [he]
  exact (closed_rowCube A).inter hc

/-- Conditional on a receiver array, enumerate every possible assignment of
sender favorites. Each assignment imposes a product of one-row restrictions.
This step makes no independence assumption about receiver group and state comparisons. -/
theorem candidate_slice_bound (p : I → ℝ) (C : Finset A) (R : Table I A)
    (B : I → A) (hB : ∀ i, StateBest R i (B i)) :
    volume (senderSlice (candidateEvent p C) R) ≤
      ∑ g : I → ↥C, (groupEvent p C (fun i => (g i).1)).indicator
        (fun _ => ∏ i, volume (winBox (insert (B i) C) (g i).1)) R := by
  classical
  let W : (I → ↥C) → Set (Table I A) := fun g =>
    Set.pi Set.univ (fun i => winBox (insert (B i) C) (g i).1)
  let E : (I → ↥C) → Set (Table I A) := fun g =>
    if R ∈ groupEvent p C (fun i => (g i).1) then W g else ∅
  have hs : senderSlice (candidateEvent p C) R ⊆ ⋃ g, E g := by
    intro S hS
    obtain ⟨⟨g, hg, hr, hn⟩, hcube⟩ := hS
    let f : I → ↥C := fun i => ⟨g i, hg.1 i⟩
    have hf : R ∈ groupEvent p C (fun i => (f i).1) := hr
    refine Set.mem_iUnion.mpr ⟨f, ?_⟩
    change S ∈ if R ∈ groupEvent p C (fun i => (f i).1) then W f else ∅
    rw [if_pos hf]
    intro i _
    refine ⟨hcube i (Set.mem_univ i), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with he | hc
    · subst b
      exact hn i (B i) (hB i)
    · exact hg.2 i b hc
  refine (measure_mono hs).trans ((measure_iUnion_le E).trans ?_)
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro g _
  by_cases h : R ∈ groupEvent p C (fun i => (g i).1)
  · rw [Set.indicator_of_mem h]
    have he : E g = W g := if_pos h
    rw [he]
    exact le_of_eq (volume_pi_rows (fun i => winBox (insert (B i) C) (g i).1))
  · rw [Set.indicator_of_notMem h]
    have he : E g = ∅ := if_neg h
    rw [he, measure_empty]

/-- Every receiver table admits a statewise selection. No genericity is needed. -/
theorem exists_stateBest [Nonempty A] (R : Table I A) :
    ∃ B : I → A, ∀ i, StateBest R i (B i) := by
  classical
  have h (i : I) : ∃ a, StateBest R i a := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset A) (R i)
      Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

/-- Distinct favorites in the test states force at least |J| - |C| misses,
simultaneously for every possible candidate C. -/
theorem distinctTest_misses {G : Game I A} {J : Finset I}
    (hJ : G ∈ distinctTest J A) (C : Finset A) (B : I → A)
    (hB : ∀ i, StateBest G.2 i (B i)) :
    J.card - C.card ≤ (Finset.univ.filter (fun i => B i ∉ C)).card := by
  classical
  let H := J.filter (fun i => B i ∈ C)
  let L := Finset.univ.filter (fun i => B i ∉ C)
  have hinj : Set.InjOn B (↑H : Set I) := by
    intro i hi j hj he
    have hi' : i ∈ J := (Finset.mem_filter.mp hi).1
    have hj' : j ∈ J := (Finset.mem_filter.mp hj).1
    by_contra hne
    have hb : StateBest G.2 j (B i) := by rw [he]; exact hB j
    exact hJ i hi' j hj' hne (B i) (hB i) hb
  have hhit : H.card ≤ C.card := by
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  have hc : J ⊆ L ∪ H := by
    intro i hi
    by_cases h : B i ∈ C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, h⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  apply Nat.sub_le_iff_le_add.mpr
  exact (Finset.card_le_card hc).trans ((Finset.card_union_le L H).trans
    (add_le_add le_rfl hhit))

end FixedSetReduction

section Collision

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def jointWin (i j : I) (a : A) : Set (Game I A) :=
  {G | i ≠ j ∧ StateBest G.2 i a ∧ StateBest G.2 j a}

theorem measurable_jointWin (i j : I) (a : A) : MeasurableSet (jointWin i j a) := by
  unfold jointWin
  exact ms_and (ms_fact _) (ms_and (measurable_stateBest i a) (measurable_stateBest j a))

/-- Two distinct receiver rows have independent utility coordinates. -/
theorem jointWin_le (i j : I) (a : A) :
    draw I A (jointWin i j a) ≤ volume (winBox Finset.univ a) *
      volume (winBox Finset.univ a) := by
  classical
  by_cases hij : i = j
  · have he : jointWin i j a = ∅ := by ext G; simp [jointWin, hij]
    rw [he, measure_empty]
    exact bot_le
  let W : I → Set (A → ℝ) := fun k =>
    if k = i ∨ k = j then winBox Finset.univ a else rowCube A
  have hs : jointWin i j a ∩ gameCube I A ⊆
      tableCube I A ×ˢ Set.pi Set.univ W := by
    rintro G ⟨⟨_, hi, hj⟩, hs, hr⟩
    refine ⟨hs, ?_⟩
    intro k _
    have hk := hr k (Set.mem_univ k)
    by_cases h : k = i ∨ k = j
    · change G.2 k ∈ if k = i ∨ k = j then winBox Finset.univ a else rowCube A
      rw [if_pos h]
      refine ⟨hk, ?_⟩
      intro b _
      rcases h with h | h
      · subst k
        exact hi b
      · subst k
        exact hj b
    · simpa [W, h] using hk
  rw [draw, Measure.restrict_apply (measurable_jointWin i j a)]
  refine (measure_mono hs).trans ?_
  rw [volume_table_prod, volume_tableCube, one_mul, volume_pi_rows]
  let c := volume (winBox Finset.univ a)
  have he : (∏ k, volume (W k)) =
      ∏ k : I, ((if k = i then c else 1) * (if k = j then c else 1)) := by
    apply Finset.prod_congr rfl
    intro k _
    by_cases hki : k = i
    · subst k
      simp [W, c, hij]
    · by_cases hkj : k = j
      · subst k
        simp [W, c, hki]
      · simp [W, c, hki, hkj, volume_rowCube]
  rw [he, Finset.prod_mul_distrib]
  simp [c]

/-- Ordered pairs suffice for the collision bound. This loses a factor of two
relative to counting unordered pairs and has the same joint-limit consequence. -/
theorem collision_le (J : Finset I) (A : Type) [Fintype A] [DecidableEq A] :
    draw I A (distinctTest J A)ᶜ ≤
      ∑ _i ∈ J, ∑ _j ∈ J, ∑ a : A,
        volume (winBox Finset.univ a) * volume (winBox Finset.univ a) := by
  classical
  have hs : (distinctTest J A)ᶜ ⊆ ⋃ i ∈ J, ⋃ j ∈ J, ⋃ a : A, jointWin i j a := by
    intro G hG
    by_contra hn
    apply hG
    intro i hi j hj hij a hia hja
    apply hn
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr
      ⟨j, hj, Set.mem_iUnion.mpr ⟨a, hij, hia, hja⟩⟩⟩
  refine (measure_mono hs).trans ((measure_biUnion_finset_le J
    (fun i => ⋃ j ∈ J, ⋃ a : A, jointWin i j a)).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  refine (measure_biUnion_finset_le J (fun j => ⋃ a : A, jointWin i j a)).trans ?_
  apply Finset.sum_le_sum
  intro j _
  refine (measure_iUnion_le (fun a : A => jointWin i j a)).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum (fun a _ => jointWin_le i j a)

end Collision
end FE191
end




noncomputable section
namespace FE191
open Finset MeasureTheory
open scoped ENNReal

section Symmetry

theorem volume_uniform_union {X T : Type} [MeasureSpace X] [Fintype T]
    (E : T → Set X) (hm : ∀ t, MeasurableSet (E t))
    (hd : ∀ s t, s ≠ t → Disjoint (E s) (E t)) {v : ℝ≥0∞}
    (hv : ∀ t, volume (E t) = v) :
    volume (⋃ t, E t) = (Fintype.card T : ℝ≥0∞) * v := by
  have h : volume (⋃ t, E t) = ∑' t, volume (E t) :=
    measure_iUnion (fun s t hst => hd s t hst) hm
  rw [h, tsum_fintype]
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem natCast_mul_recip {k : ℕ} (hk : 0 < k) :
    (k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (by simp)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- Use a one-state game to extract the null tie set for a single row. -/
theorem ae_row_injective : ∀ᵐ u : A → ℝ ∂volume, Function.Injective u := by
  let E : Set (A → ℝ) := {u | ¬ Function.Injective u}
  have hn : volume {G : Game Unit A | ¬ ∀ i, Function.Injective (G.1 i)} = 0 :=
    ae_iff.mp (ae_sender_injective (I := Unit) (A := A))
  have hz : volume ((Set.pi Set.univ (fun _ : Unit => E)) ×ˢ tableCube Unit A) = 0 := by
    refine measure_mono_null ?_ hn
    rintro G ⟨hG, _⟩ h
    exact hG () (Set.mem_univ ()) (h ())
  rw [volume_table_prod, volume_tableCube, mul_one, volume_pi_rows] at hz
  rw [ae_iff]
  change volume E = 0
  simpa using hz

theorem measurable_injective_row :
    MeasurableSet {u : A → ℝ | Function.Injective u} := by
  have he : {u : A → ℝ | Function.Injective u} =
      {u : A → ℝ | ∀ a b, u a = u b → a = b} := by
    ext u
    exact ⟨fun h _ _ heq => h heq, fun h a b heq => h a b heq⟩
  rw [he]
  apply ms_forall
  intro a
  apply ms_forall
  intro b
  apply ms_imp
  · apply IsClosed.measurableSet
    apply isClosed_eq <;> fun_prop
  · exact ms_fact _

theorem preserve_row_relabel (e : Equiv.Perm A) :
    MeasurePreserving (fun u : A → ℝ => fun b => u (e b)) volume volume := by
  have hid : MeasurePreserving (id : ℝ → ℝ) volume volume := ⟨measurable_id, by simp⟩
  exact preserve_pi_relabel e (fun _ => (id : ℝ → ℝ)) (fun _ => hid)

theorem winBox_swap_le {C : Finset A} {a b : A} (ha : a ∈ C) (hb : b ∈ C) :
    volume (winBox C b) ≤ volume (winBox C a) := by
  let e : Equiv.Perm A := Equiv.swap a b
  have hea : e a = b := Equiv.swap_apply_left _ _
  have heb : e b = a := Equiv.swap_apply_right _ _
  rw [← (preserve_row_relabel e).measure_preimage
    (closed_winBox C a).measurableSet.nullMeasurableSet]
  apply measure_mono
  rintro u ⟨hu, hmax⟩
  refine ⟨fun c _ => hu (e c) (Set.mem_univ _), ?_⟩
  intro c hc
  change u (e c) ≤ u (e a)
  rw [hea]
  apply hmax
  by_cases hca : c = a
  · rw [hca, hea]
    exact hb
  by_cases hcb : c = b
  · rw [hcb, heb]
    exact ha
  have hec : e c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
  rw [hec]
  exact hc

/-- The weak winner boxes partition the cube up to ties. -/
theorem card_mul_volume_winBox {C : Finset A} {a : A} (ha : a ∈ C) :
    (C.card : ℝ≥0∞) * volume (winBox C a) = 1 := by
  classical
  let E : ↥C → Set (A → ℝ) := fun b => winBox C b.1 ∩ {u | Function.Injective u}
  have hm (b : ↥C) : MeasurableSet (E b) :=
    (closed_winBox C b.1).measurableSet.inter measurable_injective_row
  have hv (b : ↥C) : volume (E b) = volume (winBox C a) := by
    have he : volume (E b) = volume (winBox C b.1) := by
      apply le_antisymm
      · apply measure_mono
        intro u hu
        exact hu.1
      · apply measure_mono_ae
        filter_upwards [ae_row_injective (A := A)] with u hu
        exact fun h => ⟨h, hu⟩
    exact he.trans (le_antisymm (winBox_swap_le ha b.2) (winBox_swap_le b.2 ha))
  have hd (b c : ↥C) (hbc : b ≠ c) : Disjoint (E b) (E c) := by
    apply Set.disjoint_left.mpr
    intro u hb hc
    apply hbc
    apply Subtype.ext
    exact hb.2 (le_antisymm (hc.1.2 b.1 b.2) (hb.1.2 c.1 c.2))
  have he := volume_uniform_union E hm hd hv
  rw [Fintype.card_coe] at he
  rw [← he, ← volume_rowCube A]
  apply le_antisymm
  · apply measure_mono
    apply Set.iUnion_subset
    intro b u hu
    exact hu.1.1
  · apply measure_mono_ae
    filter_upwards [ae_row_injective (A := A)] with u hu
    intro hcube
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image C u ⟨a, ha⟩
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, ⟨hcube, hmax⟩, hu⟩

theorem volume_winBox {C : Finset A} {a : A} (ha : a ∈ C) :
    volume (winBox C a) = (C.card : ℝ≥0∞)⁻¹ := by
  have hi := natCast_mul_recip (Finset.card_pos.mpr (show C.Nonempty from ⟨a, ha⟩))
  calc
    _ = ((C.card : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹) * volume (winBox C a) := by
      rw [hi, one_mul]
    _ = _ := by rw [mul_right_comm, card_mul_volume_winBox ha, one_mul]

/-- Each sender group gets its own permutation of receiver actions. -/
def groupRelabel (g : I → A) (e : A → Equiv.Perm A) (R : Table I A) : Table I A :=
  fun i b => R i (e (g i) b)

theorem preserve_groupRelabel (g : I → A) (e : A → Equiv.Perm A) :
    MeasurePreserving (groupRelabel g e) volume volume := by
  exact preserve_pi_relabel (Equiv.refl I) (fun i (u : A → ℝ) b => u (e (g i) b))
    (fun i => preserve_row_relabel (e (g i)))

theorem score_groupRelabel (p : I → ℝ) (g : I → A) (e : A → Equiv.Perm A)
    (R : Table I A) (a b : A) :
    score (groupRelabel g e R) b (pool p g a) = score R (e a b) (pool p g a) := by
  unfold score
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g i = a <;> simp [groupRelabel, pool, h]

theorem strict_groupRelabel (p : I → ℝ) (g : I → A) (e : A → Equiv.Perm A)
    (R : Table I A) (a : A) (h : StrictBest (groupRelabel g e R) (pool p g a) a) :
    StrictBest R (pool p g a) (e a a) := by
  intro b hb
  obtain ⟨c, rfl⟩ := (e a).surjective b
  have hc : c ≠ a := fun hca => hb (congrArg (e a) hca)
  simpa only [score_groupRelabel] using h c hc

/-- Every prescription of one winner per group gives a disjoint copy of
 the same event inside the receiver cube. Empty groups cause no difficulty. -/
theorem group_volume_bound (p : I → ℝ) (C : Finset A) (g : I → A) :
    (Fintype.card A : ℝ≥0∞) ^ C.card * volume (groupEvent p C g ∩ tableCube I A) ≤ 1 := by
  classical
  let e : (↥C → A) → A → Equiv.Perm A := fun t a =>
    if h : a ∈ C then Equiv.swap a (t ⟨a, h⟩) else Equiv.refl A
  have he (t : ↥C → A) (a : ↥C) : e t a.1 a.1 = t a := by
    simp [e, a.2]
  let H := groupEvent p C g ∩ tableCube I A
  have hH : MeasurableSet H :=
    (measurable_groupEvent p C g).inter (closed_tableCube I A).measurableSet
  let E : (↥C → A) → Set (Table I A) := fun t => groupRelabel g (e t) ⁻¹' H
  have hm (t : ↥C → A) : MeasurableSet (E t) :=
    hH.preimage (preserve_groupRelabel g (e t)).measurable
  have hv (t : ↥C → A) : volume (E t) = volume H :=
    (preserve_groupRelabel g (e t)).measure_preimage hH.nullMeasurableSet
  have hbest (t : ↥C → A) (R : Table I A) (h : R ∈ E t) (a : ↥C) :
      StrictBest R (pool p g a.1) (t a) := by
    have hb := strict_groupRelabel p g (e t) R a.1 (h.1 a.1 a.2).2
    rw [he t a] at hb
    exact hb
  have hd (s t : ↥C → A) (hst : s ≠ t) : Disjoint (E s) (E t) := by
    apply Set.disjoint_left.mpr
    intro R hs ht
    apply hst
    funext a
    by_contra hne
    exact (not_lt_of_ge (hbest s R hs a (t a) (Ne.symm hne)).le)
      (hbest t R ht a (s a) hne)
  have hsub : (⋃ t, E t) ⊆ tableCube I A := by
    apply Set.iUnion_subset
    intro t R hR i _ b _
    obtain ⟨c, hc⟩ := (e t (g i)).surjective b
    rw [← hc]
    exact hR.2 i (Set.mem_univ i) c (Set.mem_univ c)
  have hunion := volume_uniform_union E hm hd hv
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hunion
  exact hunion.symm.le.trans ((measure_mono hsub).trans_eq (volume_tableCube I A))

end Symmetry

section Integration

/-- The relative one-row volume when the receiver favorite is outside the menu. -/
def survival (k : ℕ) : ℝ≥0∞ := (k : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹

theorem survival_le_one (k : ℕ) : survival k ≤ 1 := by
  have h : (k : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_right bot_le
  unfold survival
  calc
    _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right h bot_le
    _ = 1 := natCast_mul_recip (Nat.succ_pos k)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem row_win_product_le {C : Finset A} (hC : C.Nonempty) (B : I → A)
    (g : I → ↥C) {d : ℕ} (hd : d ≤ (Finset.univ.filter (fun i => B i ∉ C)).card) :
    (∏ i, volume (winBox (insert (B i) C) (g i).1)) ≤
      (C.card : ℝ≥0∞)⁻¹ ^ Fintype.card I * survival C.card ^ d := by
  have hi (i : I) : volume (winBox (insert (B i) C) (g i).1) =
      (C.card : ℝ≥0∞)⁻¹ * (if B i ∉ C then survival C.card else 1) := by
    have hg : (g i).1 ∈ insert (B i) C := Finset.mem_insert.mpr (Or.inr (g i).2)
    rw [volume_winBox hg]
    by_cases hb : B i ∈ C
    · rw [Finset.insert_eq_of_mem hb, if_neg (not_not.mpr hb), mul_one]
    · rw [Finset.card_insert_of_notMem hb, if_pos hb]
      unfold survival
      rw [← mul_assoc, mul_comm ((C.card : ℝ≥0∞)⁻¹) (C.card : ℝ≥0∞),
        natCast_mul_recip (Finset.card_pos.mpr hC), one_mul]
  calc
    _ = (∏ _i : I, (C.card : ℝ≥0∞)⁻¹) *
        (∏ i ∈ Finset.univ.filter (fun i => B i ∉ C), survival C.card) := by
      rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hi i
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.prod_const, Finset.card_univ]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
      have he' : survival C.card ^ e ≤ 1 := pow_le_one₀ bot_le (survival_le_one C.card)
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [he, pow_add]
      exact (mul_le_mul_of_nonneg_left he' (show 0 ≤ survival C.card ^ d from bot_le)).trans_eq
        (mul_one _)

def sliceWeight (n k r : ℕ) : ℝ≥0∞ :=
  (k : ℝ≥0∞)⁻¹ ^ n * survival k ^ (r - k)

theorem tested_slice_le [Nonempty A] (p : I → ℝ) (J : Finset I) (C : Finset A)
    (hC : C.Nonempty) (R : Table I A) :
    volume (senderSlice (distinctTest J A ∩ candidateEvent p C) R) ≤
      ∑ g : I → ↥C, (groupEvent p C (fun i => (g i).1)).indicator
        (fun _ => sliceWeight (Fintype.card I) C.card J.card) R := by
  classical
  by_cases hd : ((0 : Table I A), R) ∈ distinctTest J A
  · obtain ⟨B, hB⟩ := exists_stateBest R
    have hs : senderSlice (distinctTest J A ∩ candidateEvent p C) R ⊆
        senderSlice (candidateEvent p C) R := fun _ h => ⟨h.1.2, h.2⟩
    refine (measure_mono hs).trans ((candidate_slice_bound p C R B hB).trans ?_)
    apply Finset.sum_le_sum
    intro g _
    by_cases hg : R ∈ groupEvent p C (fun i => (g i).1)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
      exact row_win_product_le hC B g (distinctTest_misses hd C B hB)
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]
  · have he : senderSlice (distinctTest J A ∩ candidateEvent p C) R = ∅ := by
      refine Set.Subset.antisymm ?_ (Set.empty_subset _)
      intro S hS
      exact (hd hS.1.1).elim
    rw [he, measure_empty]
    exact bot_le

theorem lintegral_finite_indicators {X T : Type} [MeasureSpace X] [Fintype T]
    (K : Set X) (E : T → Set X) (hm : ∀ t, MeasurableSet (E t)) (v : ℝ≥0∞) :
    (∫⁻ x in K, ∑ t, (E t).indicator (fun _ => v) x ∂volume) =
      ∑ t, v * volume (E t ∩ K) := by
  classical
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro t _
    rw [lintegral_indicator (hm t), lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply (hm t)]
  · intro t _
    exact measurable_const.indicator (hm t)

/-- Summing over all sender assignments cancels the factor |C| to the
power of the number of states. The test and obedience may be dependent. -/
theorem tested_candidate_scaled [Nonempty A] (p : I → ℝ) (J : Finset I)
    (C : Finset A) (hC : C.Nonempty) :
    (Fintype.card A : ℝ≥0∞) ^ C.card *
      draw I A (distinctTest J A ∩ candidateEvent p C) ≤
        survival C.card ^ (J.card - C.card) := by
  classical
  let G : (I → ↥C) → Set (Table I A) := fun g => groupEvent p C (fun i => (g i).1)
  let w := sliceWeight (Fintype.card I) C.card J.card
  let m := (Fintype.card A : ℝ≥0∞) ^ C.card
  have hm (g : I → ↥C) : MeasurableSet (G g) :=
    measurable_groupEvent p C (fun i => (g i).1)
  have hd : draw I A (distinctTest J A ∩ candidateEvent p C) ≤
      ∑ g, w * volume (G g ∩ tableCube I A) := by
    rw [draw_by_receiver ((measurable_distinctTest (A := A) J).inter
      (measurable_candidateEvent p C)), ← lintegral_finite_indicators (tableCube I A) G hm w]
    exact lintegral_mono (tested_slice_le p J C hC)
  refine (mul_le_mul_of_nonneg_left hd (show 0 ≤ m from bot_le)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _g : I → ↥C, w := by
      apply Finset.sum_le_sum
      intro g _
      have hg : m * volume (G g ∩ tableCube I A) ≤ 1 :=
        group_volume_bound p C (fun i => (g i).1)
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hg (show 0 ≤ w from bot_le)).trans_eq (mul_one w)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_pow]
      dsimp only [w, sliceWeight]
      rw [← mul_assoc, ← mul_pow, natCast_mul_recip (Finset.card_pos.mpr hC),
        one_pow, one_mul]

theorem collision_scaled [Nonempty A] (J : Finset I) :
    (Fintype.card A : ℝ≥0∞) * draw I A (distinctTest J A)ᶜ ≤ (J.card : ℝ≥0∞) ^ 2 := by
  let m : ℝ≥0∞ := Fintype.card A
  have hi : m * m⁻¹ = 1 := natCast_mul_recip (show 0 < Fintype.card A from Fintype.card_pos)
  have hv (a : A) : volume (winBox Finset.univ a) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    simpa only [Finset.card_univ] using volume_winBox (Finset.mem_univ a)
  refine (mul_le_mul_of_nonneg_left (collision_le J A) (show 0 ≤ m from bot_le)).trans ?_
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change m * ((J.card : ℝ≥0∞) * ((J.card : ℝ≥0∞) * (m * (m⁻¹ * m⁻¹)))) ≤ _
  rw [← mul_assoc m m⁻¹ m⁻¹, hi, one_mul, mul_left_comm m, mul_left_comm m,
    hi, mul_one, pow_two]

end Integration

section Summation

theorem survival_balance (k : ℕ) :
    ((k : ℝ) + 1) * (survival k).toReal = (k : ℝ) := by
  have h : ((k + 1 : ℕ) : ℝ≥0∞) * survival k = (k : ℝ≥0∞) := by
    unfold survival
    rw [mul_left_comm, natCast_mul_recip (Nat.succ_pos k), mul_one]
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_add, Nat.cast_one] at ht
  exact ht

/-- The linear estimate avoids truncating an infinite series. -/
theorem survival_linear (k r : ℕ) :
    (r : ℝ) * (survival k).toReal ^ (r - k) ≤ (k : ℝ) := by
  let q := (survival k).toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hq₁ : q ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (survival_le_one k)
  have h (d : ℕ) : ((k : ℝ) + d) * q ^ d ≤ k := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        _ = (((k : ℝ) + d) * q ^ d + q ^ d) * q := by
          rw [Nat.cast_succ, pow_succ]
          ring
        _ ≤ ((k : ℝ) + 1) * q :=
          mul_le_mul_of_nonneg_right (add_le_add ih (pow_le_one₀ hq hq₁)) hq
        _ = _ := survival_balance k
  have hr : r ≤ k + (r - k) := by
    by_cases hkr : k ≤ r
    · rw [Nat.add_sub_of_le hkr]
    · exact (lt_of_not_ge hkr).le.trans (Nat.le_add_right _ _)
  have hc : (r : ℝ) ≤ (k : ℝ) + ((r - k : ℕ) : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hr
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hq (r - k))).trans (h (r - k))

theorem card_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  have h : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [ih, hk]
  linarith only [h]

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nonempty A]

theorem tested_candidate_real (p : I → ℝ) (J : Finset I) (C : Finset A)
    (hC : C.Nonempty) :
    (J.card : ℝ) * (draw I A (distinctTest J A ∩ candidateEvent p C)).toReal ≤
      (2 / (Fintype.card A : ℝ)) ^ C.card := by
  have hm : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf : survival C.card ^ (J.card - C.card) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ bot_le (survival_le_one _))
  have ht := ENNReal.toReal_mono hf (tested_candidate_scaled p J C hC)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_pow] at ht
  rw [div_pow, le_div_iff₀ (pow_pos hm _), mul_assoc,
    mul_comm _ ((Fintype.card A : ℝ) ^ C.card)]
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg J.card)).trans
    ((survival_linear C.card J.card).trans (card_le_two_pow C.card))

theorem collision_real (J : Finset I) :
    (draw I A (distinctTest J A)ᶜ).toReal ≤ (J.card : ℝ)^2 / Fintype.card A := by
  have hm : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf : (J.card : ℝ≥0∞)^2 ≠ ∞ := by rw [← Nat.cast_pow]; simp
  have ht := ENNReal.toReal_mono hf (collision_scaled (A := A) J)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] at ht
  rw [le_div_iff₀ hm, mul_comm]
  exact ht

theorem menu_sum_le (L : Finset (Finset A)) :
    (∑ C ∈ L, (2 / (Fintype.card A : ℝ)) ^ C.card) ≤ Real.exp 2 := by
  let m : ℝ := Fintype.card A
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hx : 0 ≤ 2 / m := div_nonneg zero_le_two hm.le
  have hs : L ⊆ (Finset.univ : Finset A).powerset :=
    fun C _ => Finset.mem_powerset.mpr (Finset.subset_univ C)
  calc
    _ ≤ ∑ C ∈ (Finset.univ : Finset A).powerset, (2 / m) ^ C.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg hx _)
    _ = ∏ _a : A, (1 + 2 / m) := by
      rw [Finset.prod_one_add]
      simp only [Finset.prod_const]
    _ ≤ ∏ _a : A, Real.exp (2 / m) := by
      rw [Finset.prod_const, Finset.prod_const]
      have hle : 1 + 2 / m ≤ Real.exp (2 / m) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      exact pow_le_pow_left₀ (add_nonneg zero_le_one hx) hle _
    _ = Real.exp 2 := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      change Real.exp (m * (2 / m)) = Real.exp 2
      rw [mul_comm, div_mul_cancel₀ _ hm.ne']

/-- This finite bound holds for each prior chosen before the utilities are drawn. -/
theorem equality_finite_bound {p : I → ℝ} (hp : FullPrior p)
    (J : Finset I) (hJ : J.Nonempty) :
    (draw I A (equalityEvent p A)).toReal ≤
      (J.card : ℝ)^2 / Fintype.card A + Real.exp 2 / J.card := by
  classical
  let L := (Finset.univ : Finset (Finset A)).filter Finset.Nonempty
  let T : Finset A → ℝ≥0∞ := fun C => draw I A (distinctTest J A ∩ candidateEvent p C)
  have hT : ∀ C ∈ L, T C ≠ ∞ := fun _ _ => measure_ne_top _ _
  have hf : (∑ C ∈ L, T C) ≠ ∞ := ENNReal.sum_ne_top.mpr hT
  have h₀ := measure_ne_top (draw I A) (distinctTest J A)ᶜ
  have he : draw I A (equalityEvent p A) ≤ draw I A (distinctTest J A)ᶜ + ∑ C ∈ L, T C :=
    equality_le_tested_union hp (distinctTest J A)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₀, hf⟩) he
  rw [ENNReal.toReal_add h₀ hf, ENNReal.toReal_sum hT] at hr
  refine hr.trans (add_le_add (collision_real (A := A) J) ?_)
  have hj : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  rw [le_div_iff₀ hj, mul_comm, Finset.mul_sum]
  refine le_trans ?_ (menu_sum_le L)
  apply Finset.sum_le_sum
  intro C hC
  exact tested_candidate_real p J C (Finset.mem_filter.mp hC).2

end Summation

/-- The same dimension threshold works for every fixed full-support prior. -/
theorem uniform_equality_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty A],
      N ≤ Fintype.card I → N ≤ Fintype.card A →
      ∀ p : I → ℝ, FullPrior p → (draw I A (equalityEvent p A)).toReal < ε := by
  classical
  have hh : 0 < ε / 2 := half_pos hε
  obtain ⟨r, hr⟩ := exists_nat_gt (Real.exp 2 / (ε / 2))
  have hr0 : 0 < (r : ℝ) := (div_pos (Real.exp_pos 2) hh).trans hr
  have hr₁ : Real.exp 2 / (r : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hr0, mul_comm]
    exact (div_lt_iff₀ hh).mp hr
  obtain ⟨M, hM⟩ := exists_nat_gt ((r : ℝ)^2 / (ε / 2))
  refine ⟨max r M, ?_⟩
  intro I A _ _ _ hn hm p hp
  have hI : r ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact (le_max_left r M).trans hn
  have htests : (Finset.powersetCard r (Finset.univ : Finset I)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hI
  obtain ⟨J, hmem⟩ := htests
  have hJ : J.card = r := (Finset.mem_powersetCard.mp hmem).2
  have hne : J.Nonempty := by
    rw [← Finset.card_pos, hJ]
    exact Nat.cast_pos.mp hr0
  have hm0 : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm₁ : (r : ℝ)^2 / Fintype.card A < ε / 2 := by
    rw [div_lt_iff₀ hm0, mul_comm]
    exact (div_lt_iff₀ hh).mp
      (hM.trans_le (Nat.cast_le.mpr ((le_max_right r M).trans hm)))
  have hb := equality_finite_bound (A := A) hp J hne
  rw [hJ] at hb
  refine hb.trans_lt ?_
  linarith only [hm₁, hr₁]

end FE191
end


noncomputable section
namespace FE191

open Finset MeasureTheory Filter
open scoped ENNReal Topology

section JointLimit

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A] {p : I → ℝ}

theorem gain_add_equality (hp : FullPrior p) :
    (draw I A (gainEvent p A)).toReal + (draw I A (equalityEvent p A)).toReal = 1 := by
  rw [gainEvent_eq_compl hp, ← ENNReal.toReal_add
    (measure_ne_top (draw I A) (equalityEvent p A)ᶜ)
    (measure_ne_top (draw I A) (equalityEvent p A)),
    add_comm, measure_add_measure_compl (measurable_equalityEvent hp),
    measure_univ, ENNReal.toReal_one]

theorem gain_error (hp : FullPrior p) :
    dist (draw I A (gainEvent p A)).toReal 1 = (draw I A (equalityEvent p A)).toReal := by
  have he : 1 - (draw I A (gainEvent p A)).toReal =
      (draw I A (equalityEvent p A)).toReal := by
    linarith only [gain_add_equality (A := A) hp]
  rw [dist_comm, Real.dist_eq, he, abs_of_nonneg ENNReal.toReal_nonneg]

/-- The quantifier over priors is inside the uniform dimension threshold. -/
theorem uniform_gain_close (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty A],
      N ≤ Fintype.card I → N ≤ Fintype.card A →
      ∀ p : I → ℝ, FullPrior p → dist (draw I A (gainEvent p A)).toReal 1 < ε := by
  obtain ⟨N, hN⟩ := uniform_equality_small ε hε
  refine ⟨N, ?_⟩
  intro X Y _ _ _ hx hy π hπ
  rw [gain_error hπ]
  exact hN X Y hx hy π hπ

/-- The supremum ranges over probabilities of equality, one for each prior.
It does not take a union of events inside the probability. -/
def worstEquality (I A : Type) [Fintype I] [Fintype A] : ℝ :=
  sSup {v : ℝ | ∃ p : I → ℝ, FullPrior p ∧ v = (draw I A (equalityEvent p A)).toReal}

theorem worstEquality_close (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty Y],
      N ≤ Fintype.card X → N ≤ Fintype.card Y →
      ∀ p : X → ℝ, FullPrior p → dist (worstEquality X Y) 0 < ε := by
  obtain ⟨N, hN⟩ := uniform_equality_small (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro X Y _ _ _ hx hy π hπ
  let E := {v : ℝ | ∃ p : X → ℝ, FullPrior p ∧ v = (draw X Y (equalityEvent p Y)).toReal}
  have hv : (draw X Y (equalityEvent π Y)).toReal ∈ E := ⟨π, hπ, rfl⟩
  have hu : ε / 2 ∈ upperBounds E := by
    rintro v ⟨p, hp, rfl⟩
    exact (hN X Y hx hy p hp).le
  have hbd : BddAbove E := ⟨ε / 2, hu⟩
  have hne : E.Nonempty := ⟨_, hv⟩
  have h0 : 0 ≤ sSup E := ENNReal.toReal_nonneg.trans (le_csSup hbd hv)
  change dist (sSup E) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact (csSup_le hne (fun _ h => hu h)).trans_lt (half_lt_self hε)

end JointLimit

/-- Arbitrary sequences of finite games, allowing the prior to vary with
the dimensions. No cross-game independence assumption is used. -/
theorem joint_limit (X Y : ℕ → Type) [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (hn : Tendsto (fun t => Fintype.card (X t)) atTop atTop)
    (hm : Tendsto (fun t => Fintype.card (Y t)) atTop atTop)
    (π : ∀ t, X t → ℝ) (hπ : ∀ t, FullPrior (π t)) :
    Tendsto (fun t => worstEquality (X t) (Y t)) atTop (𝓝 0) ∧
    Tendsto (fun t => (draw (X t) (Y t) (gainEvent (π t) (Y t))).toReal)
      atTop (𝓝 1) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := worstEquality_close ε hε
    filter_upwards [hn.eventually (eventually_ge_atTop N),
      hm.eventually (eventually_ge_atTop N), hm.eventually (eventually_ge_atTop 1)]
      with t hx hy ht
    letI : Nonempty (Y t) := Fintype.card_pos_iff.mp ht
    exact hN (X t) (Y t) hx hy (π t) (hπ t)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := uniform_gain_close ε hε
    filter_upwards [hn.eventually (eventually_ge_atTop N),
      hm.eventually (eventually_ge_atTop N), hm.eventually (eventually_ge_atTop 1)]
      with t hx hy ht
    letI : Nonempty (Y t) := Fintype.card_pos_iff.mp ht
    exact hN (X t) (Y t) hx hy (π t) (hπ t)

section Averaging

variable {W : Type} [MeasurableSpace W]
variable {I A C : Type} [Fintype I] [Fintype A] [Fintype C]

/-- Measurable lotteries on a finite set, indexed by the observed message. -/
structure MixedRule (v : W → A → ℝ) : Prop where
  coord : ∀ a, Measurable (fun w => v w a)
  lottery : ∀ w, Lottery (v w)

variable {q : W → I → ℝ} {y : W → A → ℝ} {f : W → C → ℝ}

theorem MixedRule.le_one (h : MixedRule y) (w : W) (a : A) : y w a ≤ 1 :=
  (term_le_total (h.lottery w).nonneg a).trans_eq (h.lottery w).total

theorem MixedRule.measurable_utility (hy : MixedRule y) (S : Table I A) (i : I) :
    Measurable (fun w => rowUtility S i (y w)) := by
  have hm : Measurable y := Measurable.of_eval hy.coord
  have hc : Continuous (fun v : A → ℝ => rowUtility S i v) := by
    unfold rowUtility
    fun_prop
  exact hc.measurable.comp hm

theorem MixedRule.bounded_utility (hy : MixedRule y) (S : Table I A) (i : I) :
    ∃ B : ℝ, ∀ w, |rowUtility S i (y w)| ≤ B := by
  refine ⟨∑ a, |S i a|, ?_⟩
  intro w
  unfold rowUtility
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul, abs_of_nonneg ((hy.lottery w).nonneg a)]
  exact (mul_le_mul_of_nonneg_right (hy.le_one w a) (abs_nonneg (S i a))).trans_eq (one_mul _)

variable (μ : Measure W) [IsProbabilityMeasure μ]

theorem MixedRule.integrable_coord (hq : MixedRule q) (i : I) :
    Integrable (fun w => q w i) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (hq.coord i).aestronglyMeasurable (Eventually.of_forall ?_)
  intro w
  change ‖q w i‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg ((hq.lottery w).nonneg i)]
  exact hq.le_one w i

theorem pair_integrable (hq : MixedRule q) (hy : MixedRule y) (a : A) (i : I) :
    Integrable (fun w => y w a * q w i) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    ((hy.coord a).mul (hq.coord i)).aestronglyMeasurable (Eventually.of_forall ?_)
  intro w
  change ‖y w a * q w i‖ ≤ (1 : ℝ)
  have h1 := (hy.lottery w).nonneg a
  have h2 := (hq.lottery w).nonneg i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
  exact (mul_le_mul_of_nonneg_left (hq.le_one w i) h1).trans
    ((mul_one _).le.trans (hy.le_one w a))

theorem finite_expectation {T : Type} (s : Finset T) (v : T → W → ℝ)
    (hv : ∀ t, Integrable (v t) μ) :
    Integrable (fun w => ∑ t ∈ s, v t w) μ ∧
    (∫ w, ∑ t ∈ s, v t w ∂μ) = ∑ t ∈ s, ∫ w, v t w ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    refine ⟨(hv t).add ih.1, ?_⟩
    rw [integral_add (hv t) ih.1, ih.2]

theorem interim_integrable (hq : MixedRule q) (hy : MixedRule y) (S : Table I A) (i : I) :
    Integrable (fun w => q w i * rowUtility S i (y w)) μ := by
  simp only [rowUtility, Finset.mul_sum, ← mul_assoc]
  exact (finite_expectation μ Finset.univ (fun a w => q w i * y w a * S i a)
    (fun a => (pair_integrable μ hy hq i a).mul_const _)).1

/-- Joint mass of states and labels for an arbitrary finite randomization f
applied after observing the message. -/
def aggregate (q : W → I → ℝ) (f : W → C → ℝ) (c : C) (i : I) : ℝ :=
  ∫ w, f w c * q w i ∂μ

theorem aggregate_nonneg (hq : MixedRule q) (hf : MixedRule f) (c : C) (i : I) :
    0 ≤ aggregate μ q f c i :=
  integral_nonneg fun w => mul_nonneg ((hf.lottery w).nonneg c) ((hq.lottery w).nonneg i)

theorem aggregate_marginal (hq : MixedRule q) (hf : MixedRule f) (i : I) :
    (∑ c, aggregate μ q f c i) = ∫ w, q w i ∂μ := by
  have he (w : W) : (∑ c, f w c * q w i) = q w i := by
    rw [← Finset.sum_mul, (hf.lottery w).total, one_mul]
  unfold aggregate
  rw [← (finite_expectation μ Finset.univ (fun c w => f w c * q w i)
    (fun c => pair_integrable μ hq hf c i)).2]
  simp only [he]

theorem aggregate_score (hq : MixedRule q) (hf : MixedRule f)
    (U : Table I A) (a : A) (c : C) :
    Integrable (fun w => f w c * score U a (q w)) μ ∧
    (∫ w, f w c * score U a (q w) ∂μ) = score U a (aggregate μ q f c) := by
  have h := finite_expectation μ Finset.univ (fun i w => f w c * q w i * U i a)
    (fun i => (pair_integrable μ hq hf c i).mul_const _)
  simp only [score, Finset.mul_sum, ← mul_assoc]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [integral_mul_const, aggregate]

theorem aggregate_best (hq : MixedRule q) (hf : MixedRule f)
    {R : Table I A} {a : A} {c : C}
    (hb : ∀ᵐ w ∂μ, 0 < f w c → Best R (q w) a) :
    Best R (aggregate μ q f c) a := by
  intro b
  have h1 := aggregate_score μ hq hf R b c
  have h2 := aggregate_score μ hq hf R a c
  rw [← h1.2, ← h2.2]
  refine integral_mono_ae h1.1 h2.1 ?_
  filter_upwards [hb] with w hw
  change f w c * score R b (q w) ≤ f w c * score R a (q w)
  rcases ((hf.lottery w).nonneg c).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hw hp b) hp.le

theorem aggregate_payoff (hq : MixedRule q) (hy : MixedRule y) (S : Table I A) :
    payoff S (aggregate μ q y) = ∫ w, ∑ i, q w i * rowUtility S i (y w) ∂μ := by
  unfold payoff
  simp only [messagePayoff_eq]
  rw [(finite_expectation μ Finset.univ (fun a w => y w a * score S a (q w))
    (fun a => (aggregate_score μ hq hy S a a).1)).2]
  exact Finset.sum_congr rfl fun a _ => (aggregate_score μ hq hy S a a).2.symm

end Averaging

section MeasurableMessages

variable {W : Type} [MeasurableSpace W]
variable {I A : Type} [Fintype I] [Fintype A]

/-- In state i the message is drawn from κ i. The marginal message law is μ.
Bayes' rule is the defining identity of conditional probabilities against
all bounded measurable test functions, so it also covers atomless laws. -/
structure Experiment (p : I → ℝ) (R : Table I A) (κ : I → Measure W)
    (μ : Measure W) (q : W → I → ℝ) (y : W → A → ℝ) : Prop where
  conditional : ∀ i, IsProbabilityMeasure (κ i)
  beliefs : MixedRule q
  replies : MixedRule y
  bayes : ∀ (i : I) (f : W → ℝ), Measurable f → (∃ B : ℝ, ∀ w, |f w| ≤ B) →
    (∫ w, q w i * f w ∂μ) = p i * ∫ w, f w ∂(κ i)
  rational : ∀ᵐ w ∂μ, ∀ a, 0 < y w a → Best R (q w) a

def interim (S : Table I A) (κ : I → Measure W) (y : W → A → ℝ) (i : I) : ℝ :=
  ∫ w, rowUtility S i (y w) ∂(κ i)

def exAnte (p : I → ℝ) (S : Table I A) (κ : I → Measure W) (y : W → A → ℝ) : ℝ :=
  ∑ i, p i * interim S κ y i

/-- Receivers optimize at every message. Each informed sender type
compares its own mixed strategy against every available message. -/
structure MessageEquilibrium (p : I → ℝ) (S R : Table I A) (κ : I → Measure W)
    (μ : Measure W) (q : W → I → ℝ) (y : W → A → ℝ) : Prop where
  experiment : Experiment p R κ μ q y
  sequential : ∀ w a, 0 < y w a → Best R (q w) a
  deviation : ∀ i w, rowUtility S i (y w) ≤ interim S κ y i

variable {p : I → ℝ} {S R : Table I A}
variable {κ : I → Measure W} {μ : Measure W} [IsProbabilityMeasure μ]
variable {q : W → I → ℝ} {y : W → A → ℝ}

theorem Experiment.mean (h : Experiment p R κ μ q y) (i : I) :
    (∫ w, q w i ∂μ) = p i := by
  letI : IsProbabilityMeasure (κ i) := h.conditional i
  have hb : ∃ B : ℝ, ∀ _w : W, |(1 : ℝ)| ≤ B := ⟨1, fun _ => by simp⟩
  simpa [integral_const] using h.bayes i (fun _ => 1) measurable_const hb

theorem Experiment.weighted_interim (h : Experiment p R κ μ q y) (S : Table I A) (i : I) :
    (∫ w, q w i * rowUtility S i (y w) ∂μ) = p i * interim S κ y i :=
  h.bayes i (fun w => rowUtility S i (y w))
    (h.replies.measurable_utility S i) (h.replies.bounded_utility S i)

theorem Experiment.expected (h : Experiment p R κ μ q y) (S : Table I A) :
    (∫ w, ∑ i, q w i * rowUtility S i (y w) ∂μ) = exAnte p S κ y := by
  rw [(finite_expectation μ Finset.univ (fun i w => q w i * rowUtility S i (y w))
    (interim_integrable μ h.beliefs h.replies S)).2]
  exact Finset.sum_congr rfl fun i _ => h.weighted_interim S i

theorem Experiment.feasible (h : Experiment p R κ μ q y) :
    Feasible p R (aggregate μ q y) := by
  refine ⟨aggregate_nonneg μ h.beliefs h.replies, ?_, ?_⟩
  · intro i
    exact (aggregate_marginal μ h.beliefs h.replies i).trans (h.mean i)
  · intro a
    exact aggregate_best μ h.beliefs h.replies (h.rational.mono fun _ hw => hw a)

theorem Experiment.le_value [Nonempty A] (h : Experiment p R κ μ q y)
    (hp : FullPrior p) (S : Table I A) : exAnte p S κ y ≤ persuasionValue p S R := by
  obtain ⟨x, hx, he⟩ := hp.persuasion_attained S R
  have hv := hx.2 _ h.feasible
  rw [aggregate_payoff μ h.beliefs h.replies, h.expected, he] at hv
  exact hv

/-- A nonnegative deviation loss has zero mean. Wherever a type has
positive posterior probability it must receive its full interim payoff. -/
theorem MessageEquilibrium.active (h : MessageEquilibrium p S R κ μ q y) :
    ∀ᵐ w ∂μ, ∀ i, 0 < q w i → rowUtility S i (y w) = interim S κ y i := by
  refine ae_all_iff.mpr fun i => ?_
  let u := interim S κ y i
  have hq := h.experiment.beliefs
  have hi : Integrable (fun w => q w i * u) μ :=
    (MixedRule.integrable_coord μ hq i).mul_const u
  have hj := interim_integrable μ hq h.experiment.replies S i
  let d : W → ℝ := fun w => q w i * u - q w i * rowUtility S i (y w)
  have hn : ∀ w, 0 ≤ d w := fun w => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (h.deviation i w) ((hq.lottery w).nonneg i))
  have hz : (∫ w, d w ∂μ) = 0 := by
    unfold d
    rw [integral_sub hi hj, integral_mul_const, h.experiment.mean, h.experiment.weighted_interim]
    exact sub_self _
  have hae : d =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (f := d) (Eventually.of_forall hn) (hi.sub hj)).mp hz
  filter_upwards [hae] with w hw
  intro hwi
  change q w i * u - q w i * rowUtility S i (y w) = 0 at hw
  exact (mul_left_cancel₀ hwi.ne' (sub_eq_zero.mp hw)).symm

def supportSet {T : Type} [Fintype T] (v : T → ℝ) : Finset T :=
  Finset.univ.filter (fun t => 0 < v t)

theorem measurable_supportSet (hy : MixedRule y) (C : Finset A) :
    MeasurableSet {w | supportSet (y w) = C} := by
  have he : {w | supportSet (y w) = C} =
      {w | ∀ a, (0 < y w a → a ∈ C) ∧ (a ∈ C → 0 < y w a)} := by
    ext w
    constructor
    · intro hw a
      have hm : a ∈ supportSet (y w) ↔ a ∈ C := by
        rw [show supportSet (y w) = C from hw]
      have ha : 0 < y w a ↔ a ∈ C := by simpa [supportSet] using hm
      exact ⟨ha.mp, ha.mpr⟩
    · intro hw
      apply Finset.ext
      intro a
      have ha : 0 < y w a ↔ a ∈ C := ⟨(hw a).1, (hw a).2⟩
      simpa [supportSet] using ha
  rw [he]
  apply ms_forall
  intro a
  have ha : MeasurableSet {w | 0 < y w a} := measurableSet_lt measurable_const (hy.coord a)
  exact ms_and (ms_imp ha (ms_fact _)) (ms_imp (ms_fact _) ha)

theorem measurable_support_pair (hq : MixedRule q) (hy : MixedRule y) (c : Labels I A) :
    MeasurableSet {w | (supportSet (q w), supportSet (y w)) = c} := by
  have he : {w | (supportSet (q w), supportSet (y w)) = c} =
      {w | supportSet (q w) = c.1} ∩ {w | supportSet (y w) = c.2} := by
    ext w
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · intro h
      exact Prod.ext h.1 h.2
  rw [he]
  exact (measurable_supportSet hq c.1).inter (measurable_supportSet hy c.2)

/-- Pool a possibly atomless equilibrium by the two supports. Each occupied
cell uses one actual equilibrium response, so no new deviation is created. -/
theorem MessageEquilibrium.compress (h : MessageEquilibrium p S R κ μ q y) :
    ∃ (z : Labels I A → I → ℝ) (v : Labels I A → A → ℝ),
      CheapTalk p S R z v ∧ signalPayoff S z v = exAnte p S κ y := by
  classical
  let good : W → Prop := fun w => ∀ i, 0 < q w i → rowUtility S i (y w) = interim S κ y i
  have hgood : ∀ᵐ w ∂μ, good w := h.active
  obtain ⟨w₀, hw₀⟩ := hgood.exists
  let tag : W → Labels I A := fun w => (supportSet (q w), supportSet (y w))
  let f : W → Labels I A → ℝ := fun w => pureReply (tag w)
  have hq := h.experiment.beliefs
  have hy := h.experiment.replies
  have hf : MixedRule f := by
    refine ⟨?_, fun w => pureReply_lottery (tag w)⟩
    intro c
    have hm : MeasurableSet {w | tag w = c} := measurable_support_pair hq hy c
    change Measurable (fun w => if tag w = c then (1 : ℝ) else 0)
    exact Measurable.ite hm measurable_const measurable_const
  have hr (c : Labels I A) :
      ∃ r, good r ∧ ∀ w, good w → tag w = c → tag r = c := by
    by_cases hc : ∃ w, good w ∧ tag w = c
    · obtain ⟨w, hw, he⟩ := hc
      exact ⟨w, hw, fun _ _ _ => he⟩
    · exact ⟨w₀, hw₀, fun w hw he => (hc ⟨w, hw, he⟩).elim⟩
  let rep : Labels I A → W := fun c => Classical.choose (hr c)
  have hrep (c : Labels I A) : good (rep c) := (Classical.choose_spec (hr c)).1
  have same {w : W} {c : Labels I A} (hw : good w) (he : tag w = c) :
      tag w = tag (rep c) :=
    he.trans ((Classical.choose_spec (hr c)).2 w hw he).symm
  let z := aggregate μ q f
  let v : Labels I A → A → ℝ := fun c => y (rep c)
  have hstates {w : W} {c : Labels I A} (hw : good w) (he : tag w = c) (i : I) :
      0 < q w i ↔ 0 < q (rep c) i := by
    have hm : i ∈ (tag w).1 ↔ i ∈ (tag (rep c)).1 := by rw [same hw he]
    simpa [tag, supportSet] using hm
  have hactions {w : W} {c : Labels I A} (hw : good w) (he : tag w = c) (a : A) :
      0 < y w a ↔ 0 < v c a := by
    have hm : a ∈ (tag w).2 ↔ a ∈ (tag (rep c)).2 := by rw [same hw he]
    simpa [tag, supportSet, v] using hm
  have hpos {c : Labels I A} {i : I} (hci : 0 < z c i) : 0 < q (rep c) i := by
    by_contra hn
    have hz : (fun w => f w c * q w i) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hgood] with w hw
      change f w c * q w i = 0
      by_cases he : tag w = c
      · have heq := le_antisymm (le_of_not_gt (fun hi => hn ((hstates hw he i).mp hi)))
          ((hq.lottery w).nonneg i)
        rw [heq, mul_zero]
      · simp [f, pureReply, he]
    have hzero : z c i = 0 := by
      change (∫ w, f w c * q w i ∂μ) = 0
      rw [integral_congr_ae hz, integral_zero]
    exact hci.ne' hzero
  have hs : Signal p R z v := by
    refine ⟨aggregate_nonneg μ hq hf, ?_, fun c => hy.lottery (rep c), ?_⟩
    · intro i
      exact (aggregate_marginal μ hq hf i).trans (h.experiment.mean i)
    · intro c a ha
      refine aggregate_best μ hq hf (c := c) ?_
      filter_upwards [hgood] with w hw
      intro hwc
      by_cases he : tag w = c
      · exact h.sequential w a ((hactions hw he a).mpr ha)
      · simp [f, pureReply, he] at hwc
  refine ⟨z, v, ⟨hs, ?_⟩, ?_⟩
  · intro i c d hc
    exact (h.deviation i (rep d)).trans_eq (hrep c i (hpos hc)).symm
  · let U : Table I (Labels I A) := fun i c => rowUtility S i (v c)
    change payoff U (aggregate μ q f) = exAnte p S κ y
    rw [aggregate_payoff μ hq hf U, ← h.experiment.expected S]
    apply integral_congr_ae
    filter_upwards [hgood] with w hw
    apply Finset.sum_congr rfl
    intro i _
    change q w i * rowUtility U i (pureReply (tag w)) = _
    rw [rowUtility_pure]
    rcases ((hq.lottery w).nonneg i).eq_or_lt with hz | hi
    · rw [← hz, zero_mul, zero_mul]
    · have hri := (hstates (w := w) (c := tag w) hw rfl i).mp hi
      exact congrArg (fun b : ℝ => q w i * b)
        ((hrep (tag w) i hri).trans (hw i hi).symm)

theorem MessageEquilibrium.le_value [Nonempty A] (h : MessageEquilibrium p S R κ μ q y)
    (hp : FullPrior p) : exAnte p S κ y ≤ cheapTalkValue p S R := by
  obtain ⟨z, v, hv, he⟩ := h.compress
  rw [← he]
  exact hv.le_value hp

end MeasurableMessages

section EconomicValues

variable {I A M : Type} [Fintype I] [Fintype A] [Fintype M]
variable {p : I → ℝ} {S R : Table I A}

theorem Signal.le_value [Nonempty A] {z : M → I → ℝ} {y : M → A → ℝ}
    (h : Signal p R z y) (hp : FullPrior p) (S : Table I A) :
    signalPayoff S z y ≤ persuasionValue p S R := by
  obtain ⟨x, hx, he⟩ := hp.persuasion_attained S R
  rw [← payoff_induced, ← he]
  exact hx.2 _ h.feasible

/-- A constant auxiliary sender table makes every finite signal incentive
compatible. This lets us reuse the off-path completion while preserving
payoffs for the original table S. -/
theorem FullPrior.commitment_attained [Nonempty A] (hp : FullPrior p) (S R : Table I A) :
    ∃ (z : A → I → ℝ) (y : A → A → ℝ) (q : A → I → ℝ),
      Signal p R z y ∧ Beliefs R z y q ∧ signalPayoff S z y = persuasionValue p S R := by
  classical
  obtain ⟨x, hx, he⟩ := hp.persuasion_attained S R
  have h : CheapTalk p (0 : Table I A) R x pureReply := by
    refine ⟨hx.1.direct, ?_⟩
    intro i j k _
    simp [rowUtility_pure]
  obtain ⟨v, q, hv, hq, hpay⟩ := h.with_beliefs_preserving hp S
  refine ⟨x, v, q, hv.signal, hq, hpay.trans ?_⟩
  rw [← payoff_induced, induced_direct, he]

/-- A finite scheme is recorded by joint message and state masses.
`Signal.implementation` recovers the conditional signal laws. The second
constructor also permits an arbitrary measurable space of public signals. -/
inductive CommittedPayoff (p : I → ℝ) (S R : Table I A) : ℝ → Prop where
  | finite {N : Type} [Fintype N] {z : N → I → ℝ} {y : N → A → ℝ} {q : N → I → ℝ}
      (hs : Signal p R z y) (hb : Beliefs R z y q) :
      CommittedPayoff p S R (signalPayoff S z y)
  | measurable {W : Type} [MeasurableSpace W] {κ : I → Measure W}
      {μ : Measure W} [IsProbabilityMeasure μ] {q : W → I → ℝ} {y : W → A → ℝ}
      (h : Experiment p R κ μ q y) :
      CommittedPayoff p S R (exAnte p S κ y)

/-- Payoffs over all equilibria, including mixed play and all selections
from receiver best replies. -/
inductive EquilibriumPayoff (p : I → ℝ) (S R : Table I A) : ℝ → Prop where
  | finite {N : Type} [Fintype N] {z : N → I → ℝ} {y : N → A → ℝ} {q : N → I → ℝ}
      (ht : CheapTalk p S R z y) (hb : Beliefs R z y q) :
      EquilibriumPayoff p S R (signalPayoff S z y)
  | measurable {W : Type} [MeasurableSpace W] {κ : I → Measure W}
      {μ : Measure W} [IsProbabilityMeasure μ] {q : W → I → ℝ} {y : W → A → ℝ}
      (h : MessageEquilibrium p S R κ μ q y) :
      EquilibriumPayoff p S R (exAnte p S κ y)

variable [Nonempty A]

theorem commitment_maximum (hp : FullPrior p) (S R : Table I A) :
    IsGreatest {v | CommittedPayoff p S R v} (persuasionValue p S R) := by
  constructor
  · obtain ⟨z, y, q, hs, hb, he⟩ := hp.commitment_attained S R
    rw [← he]
    exact CommittedPayoff.finite hs hb
  · intro v hv
    change CommittedPayoff p S R v at hv
    cases hv with
    | finite hs _ => exact hs.le_value hp S
    | measurable h => exact h.le_value hp S

theorem equilibrium_maximum (hp : FullPrior p) (S R : Table I A) :
    IsGreatest {v | EquilibriumPayoff p S R v} (cheapTalkValue p S R) := by
  constructor
  · obtain ⟨z, y, q, ht, hb, he⟩ := hp.cheapTalk_attained S R
    rw [← he]
    exact EquilibriumPayoff.finite ht hb
  · intro v hv
    change EquilibriumPayoff p S R v at hv
    cases hv with
    | finite ht _ => exact ht.le_value hp
    | measurable h => exact h.le_value hp

/-- A definition of strict gain stated entirely in terms of attainable
payoffs, without referring to the finite optimization programs. -/
def strictImprovement (p : I → ℝ) (A : Type) [Fintype A] : Set (Game I A) :=
  {G | ∃ c v : ℝ, IsGreatest {u | EquilibriumPayoff p G.1 G.2 u} c ∧
    IsGreatest {u | CommittedPayoff p G.1 G.2 u} v ∧ c < v}

theorem strictImprovement_eq (hp : FullPrior p) : strictImprovement p A = gainEvent p A := by
  ext G
  have hc := equilibrium_maximum hp G.1 G.2
  have hv := commitment_maximum hp G.1 G.2
  constructor
  · rintro ⟨c, v, hc', hv', hlt⟩
    exact lt_of_le_of_lt (hc'.2 hc.1) (lt_of_lt_of_le hlt (hv.2 hv'.1))
  · intro h
    exact ⟨_, _, hc, hv, h⟩

theorem measurable_strictImprovement (hp : FullPrior p) :
    MeasurableSet (strictImprovement p A) := by
  rw [strictImprovement_eq hp]
  exact measurable_gainEvent hp

end EconomicValues

end FE191

open FE191 Filter
open scoped Topology

/-- Joint large-game commitment question of Kamenica and Lin (2026).
Both maxima are over unrestricted communication. The prior is fixed
before drawing the two payoff arrays. -/
theorem resolution :
    (∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty A] (p : I → ℝ),
      FullPrior p → ∀ S R : Table I A,
        IsGreatest {v | CommittedPayoff p S R v} (persuasionValue p S R) ∧
        IsGreatest {v | EquilibriumPayoff p S R v} (cheapTalkValue p S R) ∧
        cheapTalkValue p S R ≤ persuasionValue p S R) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty A],
      N ≤ Fintype.card I → N ≤ Fintype.card A →
      ∀ p : I → ℝ, FullPrior p →
        MeasurableSet (strictImprovement p A) ∧
        dist (draw I A (strictImprovement p A)).toReal 1 < ε) ∧
    (∀ (X Y : ℕ → Type) [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)],
      Tendsto (fun t => Fintype.card (X t)) atTop atTop →
      Tendsto (fun t => Fintype.card (Y t)) atTop atTop →
      ∀ (π : ∀ t, X t → ℝ), (∀ t, FullPrior (π t)) →
        Tendsto (fun t => worstEquality (X t) (Y t)) atTop (𝓝 0) ∧
        Tendsto (fun t => (draw (X t) (Y t) (strictImprovement (π t) (Y t))).toReal)
          atTop (𝓝 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I A _ _ _ p hp S R
    exact ⟨commitment_maximum hp S R, equilibrium_maximum hp S R, weak_dominance hp S R⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := uniform_gain_close ε hε
    refine ⟨N, ?_⟩
    intro I A _ _ _ hn hm p hp
    refine ⟨measurable_strictImprovement hp, ?_⟩
    rw [strictImprovement_eq hp]
    exact hN I A hn hm p hp
  · intro X Y _ _ hn hm π hπ
    have h := joint_limit X Y hn hm π hπ
    refine ⟨h.1, h.2.congr' ?_⟩
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with t ht
    letI : Nonempty (Y t) := Fintype.card_pos_iff.mp ht
    change (draw (X t) (Y t) (gainEvent (π t) (Y t))).toReal =
      (draw (X t) (Y t) (strictImprovement (π t) (Y t))).toReal
    rw [strictImprovement_eq (hπ t)]

#print axioms resolution
end
