import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace FE284

/-! ## Section 0: Algebraic and Finset Helpers -/

lemma bernoulli_rat (a : ℚ) (ha : -1 ≤ a) : ∀ n : ℕ, 1 + (n : ℚ) * a ≤ (1 + a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_rat a ha n
    have h1a : 0 ≤ 1 + a := by linarith
    have hmul : (1 + (n : ℚ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
      mul_le_mul_of_nonneg_right ih h1a
    have hsq : 0 ≤ (n : ℚ) * (a * a) := mul_nonneg (Nat.cast_nonneg n) (mul_self_nonneg a)
    push_cast
    rw [pow_succ]
    linarith

lemma geom_sum_quarter_eq :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, ((1 : ℚ) / 4) ^ k = (4 / 3) * (1 - ((1 : ℚ) / 4) ^ K)
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, geom_sum_quarter_eq K]
    ring

lemma geom_sum_quarter_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 : ℚ) / 4) ^ k ≤ 4 / 3 := by
  rw [geom_sum_quarter_eq]
  have hpow : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ K := by positivity
  linarith

lemma six_mul_two_pow_le_factorial :
    ∀ t : ℕ, 3 ≤ t → 6 * 2 ^ (t - 3) ≤ t.factorial
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | t + 4, _ => by
    have ih := six_mul_two_pow_le_factorial (t + 3) (by omega)
    have hsub : t + 4 - 3 = (t + 3 - 3) + 1 := by omega
    rw [hsub, pow_succ, Nat.factorial_succ]
    have h2 : 2 ≤ t + 4 := by omega
    calc
      6 * (2 ^ (t + 3 - 3) * 2) = 2 * (6 * 2 ^ (t + 3 - 3)) := by ring
      _ ≤ (t + 4) * (t + 3).factorial := Nat.mul_le_mul h2 ih

lemma sum_range_succ_rat :
    ∀ M : ℕ, 2 * ∑ r ∈ Finset.range (2 * M), ((r : ℚ) + 1) = (2 * M : ℚ) * (2 * M + 1)
  | 0 => by simp
  | M + 1 => by
    have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have ih := sum_range_succ_rat M
    push_cast
    linarith

lemma sum_range_sq_rat :
    ∀ M : ℕ,
      4 * ∑ r ∈ Finset.range (2 * M), ((r : ℚ) + 1) ^ 2 =
        (4 : ℚ) / 3 * M * (2 * M + 1) * (4 * M + 1)
  | 0 => by simp
  | M + 1 => by
    have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have ih := sum_range_sq_rat M
    push_cast
    linarith

section FoldMax

variable {α : Type*} [DecidableEq α]

lemma le_fold_max_init (S : Finset α) (init : ℚ) (f : α → ℚ) :
    init ≤ S.fold max init f := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

lemma le_fold_max_of_mem {S : Finset α} {a : α} (ha : a ∈ S) (init : ℚ) (f : α → ℚ) :
    f a ≤ S.fold max init f := by
  induction S using Finset.induction with
  | empty => simp at ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_trans (ih has) (le_max_right _ _)

lemma fold_max_le {S : Finset α} {init b : ℚ} {f : α → ℚ}
    (hinit : init ≤ b) (hf : ∀ a ∈ S, f a ≤ b) :
    S.fold max init f ≤ b := by
  induction S using Finset.induction with
  | empty => simpa using hinit
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma fold_max_eq_or_exists (S : Finset α) (init : ℚ) (f : α → ℚ) :
    S.fold max init f = init ∨ ∃ a ∈ S, S.fold max init f = f a := by
  induction S using Finset.induction with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases max_choice (f a) (s.fold max init f) with h | h
    · right
      exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rw [h]
      rcases ih with h0 | ⟨x, hx, hfx⟩
      · left; exact h0
      · right; exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

lemma fold_max_mono {S : Finset α} {init₁ init₂ : ℚ} {f g : α → ℚ}
    (hinit : init₁ ≤ init₂) (hfg : ∀ a ∈ S, f a ≤ g a) :
    S.fold max init₁ f ≤ S.fold max init₂ g :=
  fold_max_le (le_trans hinit (le_fold_max_init S init₂ g))
    (fun a ha => le_trans (hfg a ha) (le_fold_max_of_mem ha init₂ g))

lemma fold_max_congr {S : Finset α} {init : ℚ} {f g : α → ℚ}
    (hfg : ∀ a ∈ S, f a = g a) :
    S.fold max init f = S.fold max init g :=
  le_antisymm
    (fold_max_mono le_rfl (fun a ha => le_of_eq (hfg a ha)))
    (fold_max_mono le_rfl (fun a ha => le_of_eq (hfg a ha).symm))

lemma fold_max_subset {S T : Finset α} (hST : S ⊆ T) (init : ℚ) (f : α → ℚ) :
    S.fold max init f ≤ T.fold max init f :=
  fold_max_le (le_fold_max_init T init f) (fun _ ha => le_fold_max_of_mem (hST ha) init f)

lemma fold_max_max (S : Finset α) (a b : ℚ) (f : α → ℚ) :
    S.fold max (max a b) f = max a (S.fold max b f) := by
  apply le_antisymm
  · apply fold_max_le
    · exact max_le (le_max_left _ _) (le_trans (le_fold_max_init S b f) (le_max_right _ _))
    · intro x hx
      exact le_trans (le_fold_max_of_mem hx b f) (le_max_right _ _)
  · exact max_le (le_trans (le_max_left a b) (le_fold_max_init S (max a b) f))
      (fold_max_mono (le_max_right a b) (fun _ _ => le_rfl))

lemma fold_max_insert_any (S : Finset α) (a : α) (init : ℚ) (f : α → ℚ) :
    (insert a S).fold max init f = max (f a) (S.fold max init f) := by
  apply le_antisymm
  · apply fold_max_le
    · exact le_trans (le_fold_max_init S init f) (le_max_right _ _)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_max_left _ _
      · exact le_trans (le_fold_max_of_mem hxs init f) (le_max_right _ _)
  · exact max_le (le_fold_max_of_mem (Finset.mem_insert_self a S) init f)
      (fold_max_subset (Finset.subset_insert a S) init f)

end FoldMax

lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (g : α → ℚ) :
    (l.map g).sum = ∑ k : Fin l.length, g l[k] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    simpa using (Fin.sum_univ_succ (n := t.length) (fun k : Fin (t.length + 1) => g (a :: t)[k]))

/-! ## Section 1: Finite Rational PBNI Model -/

/-- A Pandora's box with explicitly listed finite rational support and nonnegative cost. -/
structure Box where
  outcomes : List (ℚ × ℚ)
  prizes_nonneg : ∀ p ∈ outcomes, 0 ≤ p.1
  probs_pos : ∀ p ∈ outcomes, 0 < p.2
  probs_sum_one : (outcomes.map Prod.snd).sum = 1
  cost : ℚ
  cost_nonneg : 0 ≤ cost

namespace Box

def expect (b : Box) (f : ℚ → ℚ) : ℚ :=
  (b.outcomes.map fun p => p.2 * f p.1).sum

def mean (b : Box) : ℚ :=
  b.expect id

lemma outcomes_ne_nil (b : Box) : b.outcomes ≠ [] := by
  intro h
  have h1 := b.probs_sum_one
  rw [h] at h1
  norm_num at h1

lemma expect_eq_sum_fin (b : Box) (f : ℚ → ℚ) :
    b.expect f = ∑ k : Fin b.outcomes.length, b.outcomes[k].2 * f b.outcomes[k].1 :=
  list_sum_map_eq_fin_sum b.outcomes (fun p => p.2 * f p.1)

lemma probs_sum_fin (b : Box) :
    ∑ k : Fin b.outcomes.length, b.outcomes[k].2 = 1 := by
  rw [← list_sum_map_eq_fin_sum b.outcomes Prod.snd, b.probs_sum_one]

lemma expect_const (b : Box) (c : ℚ) : b.expect (fun _ => c) = c := by
  rw [expect_eq_sum_fin, ← Finset.sum_mul, probs_sum_fin, one_mul]

lemma expect_add (b : Box) (f g : ℚ → ℚ) :
    b.expect (fun x => f x + g x) = b.expect f + b.expect g := by
  simp only [expect_eq_sum_fin, mul_add, Finset.sum_add_distrib]

lemma expect_sub (b : Box) (f g : ℚ → ℚ) :
    b.expect (fun x => f x - g x) = b.expect f - b.expect g := by
  simp only [expect_eq_sum_fin, mul_sub, Finset.sum_sub_distrib]

lemma expect_mul_left (b : Box) (c : ℚ) (f : ℚ → ℚ) :
    b.expect (fun x => c * f x) = c * b.expect f := by
  simp only [expect_eq_sum_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma expect_congr (b : Box) {f g : ℚ → ℚ} (h : ∀ p ∈ b.outcomes, f p.1 = g p.1) :
    b.expect f = b.expect g := by
  simp only [expect_eq_sum_fin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Fin.getElem_fin, h _ (List.getElem_mem k.isLt)]

lemma expect_mono (b : Box) {f g : ℚ → ℚ} (h : ∀ p ∈ b.outcomes, f p.1 ≤ g p.1) :
    b.expect f ≤ b.expect g := by
  simp only [expect_eq_sum_fin]
  refine Finset.sum_le_sum (fun k _ => ?_)
  simp only [Fin.getElem_fin]
  have hp : 0 ≤ b.outcomes[k.val].2 := le_of_lt (b.probs_pos _ (List.getElem_mem k.isLt))
  exact mul_le_mul_of_nonneg_left (h _ (List.getElem_mem k.isLt)) hp

lemma expect_nonneg (b : Box) {f : ℚ → ℚ} (h : ∀ p ∈ b.outcomes, 0 ≤ f p.1) :
    0 ≤ b.expect f := by
  calc
    0 = b.expect (fun _ => 0) := (b.expect_const 0).symm
    _ ≤ b.expect f := b.expect_mono h

lemma mean_nonneg (b : Box) : 0 ≤ b.mean :=
  b.expect_nonneg (fun p hp => b.prizes_nonneg p hp)

lemma mean_le_of_le (b : Box) (M : ℚ) (h : ∀ p ∈ b.outcomes, p.1 ≤ M) :
    b.mean ≤ M := by
  calc
    b.mean = b.expect id := rfl
    _ ≤ b.expect (fun _ => M) := b.expect_mono h
    _ = M := b.expect_const M

end Box

/-- Binary bit length of a rational number (numerator + denominator). -/
def ratBitLen (q : ℚ) : ℕ :=
  Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2

/-- Binary bit length of a single box description. -/
def Box.bitLen (b : Box) : ℕ :=
  (b.outcomes.map fun p => ratBitLen p.1 + ratBitLen p.2).sum + ratBitLen b.cost + 1

/-- An instance of Pandora's Box with Optional Inspection consisting of `N` independent boxes. -/
structure Instance (N : ℕ) where
  box : Fin N → Box

def Instance.bitLen {N : ℕ} (inst : Instance N) : ℕ :=
  ∑ i : Fin N, (inst.box i).bitLen

/-- Strong polynomial bound on every rational numerator and denominator in the instance. -/
def Instance.maxRatBound {N : ℕ} (inst : Instance N) (K : ℕ) : Prop :=
  ∀ i : Fin N,
    (inst.box i).cost.num.natAbs ≤ K ∧ (inst.box i).cost.den ≤ K ∧
    ∀ p ∈ (inst.box i).outcomes,
      p.1.num.natAbs ≤ K ∧ p.1.den ≤ K ∧ p.2.num.natAbs ≤ K ∧ p.2.den ≤ K

/-- A fully adaptive deterministic policy given the set `S` of currently unopened boxes.
    `stopBox i` permits selecting either an already-opened box (`i ∉ S`) or an unopened box (`i ∈ S`).
    At most one box is selected on every realization. -/
inductive DetPolicy {N : ℕ} : Finset (Fin N) → Type
  | stopNone {S} : DetPolicy S
  | stopBox {S} (i : Fin N) : DetPolicy S
  | inspect {S} (i : Fin N) (hi : i ∈ S) (next : ℚ → DetPolicy (S.erase i)) : DetPolicy S

/-- Obligatory-inspection restriction: cannot select an unopened box. -/
def DetPolicy.IsObligatory {N : ℕ} : ∀ {S : Finset (Fin N)}, DetPolicy S → Prop
  | _, .stopNone => True
  | S, .stopBox i => i ∉ S
  | _, .inspect _ _ next => ∀ x, (next x).IsObligatory

/-- Exact realized net payoff (realized value of selected box, or 0, minus sum of incurred costs). -/
def DetPolicy.payoff {N : ℕ} (inst : Instance N) (val : Fin N → ℚ) :
    ∀ {S : Finset (Fin N)}, DetPolicy S → ℚ
  | _, .stopNone => 0
  | _, .stopBox i => val i
  | _, .inspect i _ next => -(inst.box i).cost + (next (val i)).payoff inst val

/-- Terminal selection action taken along an execution path. -/
inductive TerminalAction (N : ℕ) where
  | none
  | box (i : Fin N)
  deriving DecidableEq

/-- Online simulation of a deterministic policy on the all-zeros realization. -/
def DetPolicy.zeroTrace {N : ℕ} :
    ∀ {S : Finset (Fin N)}, DetPolicy S → Finset (Fin N) × TerminalAction N
  | S, .stopNone => (S, .none)
  | S, .stopBox i => (S, .box i)
  | _, .inspect _ _ next => (next 0).zeroTrace

/-- Full product outcome space of the `N` independent boxes. -/
abbrev OutcomeSpace {N : ℕ} (inst : Instance N) : Type :=
  (i : Fin N) → Fin (inst.box i).outcomes.length

def Instance.prize {N : ℕ} (inst : Instance N) (ω : OutcomeSpace inst) (i : Fin N) : ℚ :=
  ((inst.box i).outcomes[ω i]).1

def Instance.prob {N : ℕ} (inst : Instance N) (ω : OutcomeSpace inst) : ℚ :=
  ∏ i : Fin N, ((inst.box i).outcomes[ω i]).2

/-- Exact expected payoff of a deterministic policy over the independent prize distribution. -/
def evalDet {N : ℕ} (inst : Instance N)
    (π : DetPolicy (Finset.univ : Finset (Fin N))) : ℚ :=
  ∑ ω : OutcomeSpace inst, inst.prob ω * π.payoff inst (inst.prize ω)

/-- Recursive conditional-expectation evaluation given already-opened realizations `openedVal`. -/
def evalOn {N : ℕ} (inst : Instance N) (openedVal : Fin N → ℚ) :
    ∀ {S : Finset (Fin N)}, DetPolicy S → ℚ
  | _, .stopNone => 0
  | S, .stopBox i => if i ∈ S then (inst.box i).mean else openedVal i
  | _, .inspect i _ next =>
      -(inst.box i).cost +
        (inst.box i).expect (fun x => evalOn inst (Function.update openedVal i x) (next x))

/-- Partial outcome space over a subset `S` of unopened boxes. -/
abbrev SubOutcome {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) : Type :=
  (i : S) → Fin (inst.box i.1).outcomes.length

def subProb {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (ω : SubOutcome inst S) : ℚ :=
  ∏ i : S, ((inst.box i.1).outcomes[ω i]).2

def subPrize {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} (ω : SubOutcome inst S)
    (i : Fin N) (hi : i ∈ S) : ℚ :=
  ((inst.box i).outcomes[ω ⟨i, hi⟩]).1

def extendVal {N : ℕ} (inst : Instance N) (S : Finset (Fin N))
    (openedVal : Fin N → ℚ) (ω : SubOutcome inst S) (j : Fin N) : ℚ :=
  if hj : j ∈ S then subPrize inst ω j hj else openedVal j

lemma subProb_nonneg {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (ω : SubOutcome inst S) :
    0 ≤ subProb inst S ω := by
  unfold subProb
  refine Finset.prod_nonneg (fun i _ => ?_)
  exact le_of_lt ((inst.box i.1).probs_pos _ (List.getElem_mem (ω i).isLt))

lemma sum_subProb {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) :
    ∑ ω : SubOutcome inst S, subProb inst S ω = 1 := by
  unfold subProb
  rw [← Fintype.prod_sum (fun (i : S) (k : Fin (inst.box i.1).outcomes.length) =>
    ((inst.box i.1).outcomes[k]).2)]
  refine Finset.prod_eq_one (fun i _ => ?_)
  exact (inst.box i.1).probs_sum_fin

/-- Splitting a single box `i ∈ S` off the partial product space `SubOutcome inst S`. -/
def splitSubOutcome {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    SubOutcome inst S ≃ Fin (inst.box i).outcomes.length × SubOutcome inst (S.erase i) where
  toFun ω := (ω ⟨i, hi⟩, fun j => ω ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
  invFun p j :=
    if h : j.1 = i then
      p.1.cast (by rw [h])
    else
      p.2 ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
  left_inv ω := by
    funext ⟨j, hj⟩
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨k, ω'⟩
    apply Prod.ext
    · simp
    · funext ⟨j, hj⟩
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne]

lemma subProb_split {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (k : Fin (inst.box i).outcomes.length) (ω' : SubOutcome inst (S.erase i)) :
    subProb inst S ((splitSubOutcome inst hi).symm (k, ω')) =
      ((inst.box i).outcomes[k]).2 * subProb inst (S.erase i) ω' := by
  unfold subProb
  have hmem : (⟨i, hi⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1
  · simp [splitSubOutcome]
  · refine Finset.prod_bij (fun (j : S) (hj : j ∈ Finset.univ.erase ⟨i, hi⟩) =>
        (⟨j.1, Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hj).1 (Subtype.ext heq), j.2⟩⟩ :
          S.erase i)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Subtype.ext (congrArg (fun x : S.erase i => x.1) h)
    · intro j _
      refine ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩, ?_, by rfl⟩
      rw [Finset.mem_erase]
      exact ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
    · intro j hj
      have hne : j.1 ≠ i := fun heq => (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
      simp [splitSubOutcome, hne]

lemma extendVal_split {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (openedVal : Fin N → ℚ) (k : Fin (inst.box i).outcomes.length)
    (ω' : SubOutcome inst (S.erase i)) :
    extendVal inst S openedVal ((splitSubOutcome inst hi).symm (k, ω')) =
      extendVal inst (S.erase i) (Function.update openedVal i ((inst.box i).outcomes[k]).1) ω' := by
  funext j
  unfold extendVal subPrize
  by_cases hji : j = i
  · subst hji
    simp [splitSubOutcome, hi]
  · by_cases hjS : j ∈ S
    · have hje : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hjS⟩
      simp [splitSubOutcome, hji, hjS, hje]
    · have hje : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
      simp [hji, hjS, hje]

lemma subExpect_split {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (f : SubOutcome inst S → ℚ) :
    ∑ ω : SubOutcome inst S, subProb inst S ω * f ω =
      ∑ k : Fin (inst.box i).outcomes.length, ((inst.box i).outcomes[k]).2 *
        ∑ ω' : SubOutcome inst (S.erase i),
          subProb inst (S.erase i) ω' * f ((splitSubOutcome inst hi).symm (k, ω')) := by
  rw [← Equiv.sum_comp (splitSubOutcome inst hi).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  rw [subProb_split]
  ring

def evalSub {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (openedVal : Fin N → ℚ)
    (π : DetPolicy S) : ℚ :=
  ∑ ω : SubOutcome inst S, subProb inst S ω * π.payoff inst (extendVal inst S openedVal ω)

lemma evalSub_eq_evalOn {N : ℕ} (inst : Instance N) :
    ∀ {S : Finset (Fin N)} (openedVal : Fin N → ℚ) (π : DetPolicy S),
      evalSub inst S openedVal π = evalOn inst openedVal π
  | S, openedVal, .stopNone => by
    simp [evalSub, evalOn, DetPolicy.payoff]
  | S, openedVal, .stopBox i => by
    unfold evalSub evalOn DetPolicy.payoff
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [subExpect_split inst hi]
      have hterm : ∀ k : Fin (inst.box i).outcomes.length,
          (∑ ω' : SubOutcome inst (S.erase i),
            subProb inst (S.erase i) ω' *
              extendVal inst S openedVal ((splitSubOutcome inst hi).symm (k, ω')) i) =
          ((inst.box i).outcomes[k]).1 := by
        intro k
        have heq : ∀ ω' : SubOutcome inst (S.erase i),
            extendVal inst S openedVal ((splitSubOutcome inst hi).symm (k, ω')) i =
              ((inst.box i).outcomes[k]).1 := by
          intro ω'
          simp [extendVal, subPrize, hi, splitSubOutcome]
        simp_rw [heq, ← Finset.sum_mul, sum_subProb, one_mul]
      simp_rw [hterm]
      exact ((inst.box i).expect_eq_sum_fin id).symm
    · simp only [hi, ↓reduceIte]
      have heq : ∀ ω : SubOutcome inst S, extendVal inst S openedVal ω i = openedVal i := by
        intro ω; simp [extendVal, hi]
      simp_rw [heq, ← Finset.sum_mul, sum_subProb, one_mul]
  | S, openedVal, .inspect i hi next => by
    unfold evalSub evalOn
    rw [subExpect_split inst hi]
    have hinner : ∀ k : Fin (inst.box i).outcomes.length,
        (∑ ω' : SubOutcome inst (S.erase i),
          subProb inst (S.erase i) ω' *
            (DetPolicy.inspect i hi next).payoff inst
              (extendVal inst S openedVal ((splitSubOutcome inst hi).symm (k, ω')))) =
        -(inst.box i).cost +
          evalOn inst (Function.update openedVal i ((inst.box i).outcomes[k]).1)
            (next ((inst.box i).outcomes[k]).1) := by
      intro k
      have hval : ∀ ω' : SubOutcome inst (S.erase i),
          (DetPolicy.inspect i hi next).payoff inst
            (extendVal inst S openedVal ((splitSubOutcome inst hi).symm (k, ω'))) =
          -(inst.box i).cost +
            (next ((inst.box i).outcomes[k]).1).payoff inst
              (extendVal inst (S.erase i)
                (Function.update openedVal i ((inst.box i).outcomes[k]).1) ω') := by
        intro ω'
        dsimp only [DetPolicy.payoff]
        have heval :
            extendVal inst S openedVal ((splitSubOutcome inst hi).symm (k, ω')) i =
              ((inst.box i).outcomes[k]).1 := by
          simp [extendVal, subPrize, hi, splitSubOutcome]
        rw [heval, extendVal_split]
      simp_rw [hval, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_subProb, one_mul]
      congr 1
      exact evalSub_eq_evalOn inst (Function.update openedVal i ((inst.box i).outcomes[k]).1)
        (next ((inst.box i).outcomes[k]).1)
    simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      (inst.box i).probs_sum_fin, one_mul]
    congr 1
    exact ((inst.box i).expect_eq_sum_fin
      (fun x => evalOn inst (Function.update openedVal i x) (next x))).symm

/-- Equivalence between `SubOutcome inst Finset.univ` and `OutcomeSpace inst`. -/
def univSubOutcomeEquiv {N : ℕ} (inst : Instance N) :
    SubOutcome inst Finset.univ ≃ OutcomeSpace inst where
  toFun ω i := ω ⟨i, Finset.mem_univ i⟩
  invFun ω i := ω i.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem evalDet_eq_evalOn {N : ℕ} (inst : Instance N)
    (π : DetPolicy (Finset.univ : Finset (Fin N))) :
    evalDet inst π = evalOn inst (fun _ => 0) π := by
  rw [← evalSub_eq_evalOn]
  unfold evalDet evalSub
  rw [← Equiv.sum_comp (univSubOutcomeEquiv inst)]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  congr 1
  · unfold Instance.prob subProb univSubOutcomeEquiv
    exact (Finset.prod_coe_sort Finset.univ
      (fun i => ((inst.box i).outcomes[ω ⟨i, Finset.mem_univ i⟩]).2)).symm
  · congr 1
    funext i
    simp [Instance.prize, extendVal, subPrize, univSubOutcomeEquiv]

/-! ## Section 2: Bellman Optimality, Value Decomposition (Lemma 2), and Weitzman/KWW (Lemmas 1 & 3) -/

def V_fuel {N : ℕ} (inst : Instance N) : ℕ → Finset (Fin N) → ℚ → ℚ
  | 0, _, y => y
  | k + 1, S, y =>
      let stopVal := S.fold max y (fun i => (inst.box i).mean)
      S.fold max stopVal (fun i =>
        -(inst.box i).cost + (inst.box i).expect (fun x => V_fuel inst k (S.erase i) (max y x)))

/-- Optimal optional-inspection continuation value `V(S, y)`. -/
def V {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (y : ℚ) : ℚ :=
  V_fuel inst S.card S y

/-- Optimal optional-inspection value `OPT(I) = V(univ, 0)`. -/
def OPT {N : ℕ} (inst : Instance N) : ℚ :=
  V inst Finset.univ 0

def W_fuel {N : ℕ} (inst : Instance N) : ℕ → Finset (Fin N) → ℚ → ℚ
  | 0, _, y => y
  | k + 1, S, y =>
      S.fold max y (fun i =>
        -(inst.box i).cost + (inst.box i).expect (fun x => W_fuel inst k (S.erase i) (max y x)))

/-- Optimal obligatory-inspection continuation value `W(S, y)`. -/
def W {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (y : ℚ) : ℚ :=
  W_fuel inst S.card S y

lemma V_eq {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (y : ℚ) :
    V inst S y =
      S.fold max (S.fold max y (fun i => (inst.box i).mean)) (fun i =>
        -(inst.box i).cost + (inst.box i).expect (fun x => V inst (S.erase i) (max y x))) := by
  unfold V
  cases h : S.card with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp h
    subst hS
    simp [V_fuel]
  | succ k =>
    simp only [V_fuel]
    refine fold_max_congr (fun i hi => ?_)
    have hcard : (S.erase i).card = k := by
      have := Finset.card_erase_of_mem hi
      omega
    rw [hcard]

lemma W_eq {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (y : ℚ) :
    W inst S y =
      S.fold max y (fun i =>
        -(inst.box i).cost + (inst.box i).expect (fun x => W inst (S.erase i) (max y x))) := by
  unfold W
  cases h : S.card with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp h
    subst hS
    simp [W_fuel]
  | succ k =>
    simp only [W_fuel]
    refine fold_max_congr (fun i hi => ?_)
    have hcard : (S.erase i).card = k := by
      have := Finset.card_erase_of_mem hi
      omega
    rw [hcard]

lemma V_empty {N : ℕ} (inst : Instance N) (y : ℚ) : V inst ∅ y = y := by
  rw [V_eq]; simp

lemma W_empty {N : ℕ} (inst : Instance N) (y : ℚ) : W inst ∅ y = y := by
  rw [W_eq]; simp

lemma le_V_self {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (y : ℚ) :
    y ≤ V inst S y := by
  rw [V_eq]
  exact le_trans (le_fold_max_init S y _) (le_fold_max_init S _ _)

lemma mean_le_V {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (y : ℚ) : (inst.box i).mean ≤ V inst S y := by
  rw [V_eq]
  exact le_trans (le_fold_max_of_mem hi y _) (le_fold_max_init S _ _)

lemma inspect_le_V {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (y : ℚ) :
    -(inst.box i).cost + (inst.box i).expect (fun x => V inst (S.erase i) (max y x)) ≤ V inst S y := by
  rw [V_eq]
  exact le_fold_max_of_mem hi _ _

lemma le_W_self {N : ℕ} (inst : Instance N) (S : Finset (Fin N)) (y : ℚ) :
    y ≤ W inst S y := by
  rw [W_eq]
  exact le_fold_max_init S y _

lemma inspect_le_W {N : ℕ} (inst : Instance N) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (y : ℚ) :
    -(inst.box i).cost + (inst.box i).expect (fun x => W inst (S.erase i) (max y x)) ≤ W inst S y := by
  rw [W_eq]
  exact le_fold_max_of_mem hi y _

lemma V_mono_y {N : ℕ} (inst : Instance N) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k → ∀ {y₁ y₂ : ℚ}, y₁ ≤ y₂ →
      V inst S y₁ ≤ V inst S y₂
  | 0, S, hk, y₁, y₂, hy => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS; simpa [V_empty] using hy
  | k + 1, S, hk, y₁, y₂, hy => by
    rw [V_eq inst S y₁, V_eq inst S y₂]
    refine fold_max_mono (fold_max_mono hy (fun _ _ => le_rfl)) (fun i hi => ?_)
    have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
    have hexp : (inst.box i).expect (fun x => V inst (S.erase i) (max y₁ x)) ≤
        (inst.box i).expect (fun x => V inst (S.erase i) (max y₂ x)) :=
      (inst.box i).expect_mono (fun p _ => V_mono_y inst k (S.erase i) hcard (max_le_max_right p.1 hy))
    linarith

lemma W_mono_y {N : ℕ} (inst : Instance N) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k → ∀ {y₁ y₂ : ℚ}, y₁ ≤ y₂ →
      W inst S y₁ ≤ W inst S y₂
  | 0, S, hk, y₁, y₂, hy => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS; simpa [W_empty] using hy
  | k + 1, S, hk, y₁, y₂, hy => by
    rw [W_eq inst S y₁, W_eq inst S y₂]
    refine fold_max_mono hy (fun i hi => ?_)
    have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
    have hexp : (inst.box i).expect (fun x => W inst (S.erase i) (max y₁ x)) ≤
        (inst.box i).expect (fun x => W inst (S.erase i) (max y₂ x)) :=
      (inst.box i).expect_mono (fun p _ => W_mono_y inst k (S.erase i) hcard (max_le_max_right p.1 hy))
    linarith

lemma W_le_V {N : ℕ} (inst : Instance N) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k → ∀ y : ℚ, W inst S y ≤ V inst S y
  | 0, S, hk, y => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS; simp [W_empty, V_empty]
  | k + 1, S, hk, y => by
    rw [W_eq, V_eq]
    refine fold_max_mono (le_fold_max_init S y _) (fun i hi => ?_)
    have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
    have hexp : (inst.box i).expect (fun x => W inst (S.erase i) (max y x)) ≤
        (inst.box i).expect (fun x => V inst (S.erase i) (max y x)) :=
      (inst.box i).expect_mono (fun p _ => W_le_V inst k (S.erase i) hcard (max y p.1))
    linarith

/-- Bellman upper bound: every adaptive deterministic policy has expected value `≤ V(S, y)`. -/
theorem evalOn_le_V {N : ℕ} (inst : Instance N) :
    ∀ {S : Finset (Fin N)} (openedVal : Fin N → ℚ) (y : ℚ),
      0 ≤ y → (∀ i ∉ S, openedVal i ≤ y) →
      ∀ π : DetPolicy S, evalOn inst openedVal π ≤ V inst S y
  | S, _, y, hy, _, .stopNone => le_trans hy (le_V_self inst S y)
  | S, openedVal, y, _, hopen, .stopBox i => by
    unfold evalOn
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact mean_le_V inst hi y
    · simp only [hi, ↓reduceIte]
      exact le_trans (hopen i hi) (le_V_self inst S y)
  | S, openedVal, y, hy, hopen, .inspect i hi next => by
    unfold evalOn
    refine le_trans ?_ (inspect_le_V inst hi y)
    have hexp :
        (inst.box i).expect (fun x => evalOn inst (Function.update openedVal i x) (next x)) ≤
          (inst.box i).expect (fun x => V inst (S.erase i) (max y x)) := by
      refine (inst.box i).expect_mono (fun p hp => ?_)
      apply evalOn_le_V inst (Function.update openedVal i p.1) (max y p.1)
        (le_trans hy (le_max_left _ _))
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · have hjS : j ∉ S := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
          simp only [Function.update_of_ne hji]
          exact le_trans (hopen j hjS) (le_max_left _ _)
    linarith

theorem evalDet_le_OPT {N : ℕ} (inst : Instance N)
    (π : DetPolicy (Finset.univ : Finset (Fin N))) :
    evalDet inst π ≤ OPT inst := by
  rw [evalDet_eq_evalOn]
  exact evalOn_le_V inst (fun _ => 0) 0 le_rfl (fun _ hi => absurd (Finset.mem_univ _) hi) π

theorem evalRand_le_OPT {N : ℕ} (inst : Instance N)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℚ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (π : Ω → DetPolicy (Finset.univ : Finset (Fin N))) :
    ∑ ω, w ω * evalDet inst (π ω) ≤ OPT inst := by
  calc
    ∑ ω, w ω * evalDet inst (π ω)
        ≤ ∑ ω, w ω * OPT inst :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (evalDet_le_OPT inst (π ω)) (hw0 ω))
    _ = (∑ ω, w ω) * OPT inst := (Finset.sum_mul _ _ _).symm
    _ = OPT inst := by rw [hw1, one_mul]

/-- Bellman attainment: there exists a deterministic policy attaining `V(S, y)`. -/
theorem exists_detPolicy_eq_V {N : ℕ} (inst : Instance N) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k →
      ∀ (openedVal : Fin N → ℚ) (y : ℚ),
        0 ≤ y → (y = 0 ∨ ∃ j ∉ S, openedVal j = y) →
        ∃ π : DetPolicy S, evalOn inst openedVal π = V inst S y
  | 0, S, hk, openedVal, y, _, hy => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    rw [V_empty]
    rcases hy with rfl | ⟨j, _, hj⟩
    · exact ⟨.stopNone, rfl⟩
    · exact ⟨.stopBox j, by simp [evalOn, hj]⟩
  | k + 1, S, hk, openedVal, y, hy0, hy => by
    rw [V_eq]
    rcases fold_max_eq_or_exists S (S.fold max y (fun i => (inst.box i).mean))
        (fun i => -(inst.box i).cost + (inst.box i).expect (fun x => V inst (S.erase i) (max y x)))
      with hstop | ⟨i, hi, hinsp⟩
    · rw [hstop]
      rcases fold_max_eq_or_exists S y (fun i => (inst.box i).mean) with hy' | ⟨i, hi, hmean⟩
      · rw [hy']
        rcases hy with rfl | ⟨j, hjS, hj⟩
        · exact ⟨.stopNone, rfl⟩
        · exact ⟨.stopBox j, by simp [evalOn, hjS, hj]⟩
      · rw [hmean]
        exact ⟨.stopBox i, by simp [evalOn, hi]⟩
    · rw [hinsp]
      have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
      have hnext : ∀ x : ℚ, ∃ πx : DetPolicy (S.erase i),
          0 ≤ x → evalOn inst (Function.update openedVal i x) πx = V inst (S.erase i) (max y x) := by
        intro x
        by_cases hx : 0 ≤ x
        · have hyx : max y x = 0 ∨ ∃ j ∉ S.erase i, Function.update openedVal i x j = max y x := by
            rcases le_total y x with hle | hle
            · right
              refine ⟨i, Finset.notMem_erase i S, ?_⟩
              simp [max_eq_right hle]
            · rw [max_eq_left hle]
              rcases hy with hyz | ⟨j, hjS, hj⟩
              · left; exact hyz
              · right
                have hji : j ≠ i := fun h => hjS (h ▸ hi)
                refine ⟨j, fun h => hjS (Finset.mem_of_mem_erase h), ?_⟩
                simp [Function.update_of_ne hji, hj]
          rcases exists_detPolicy_eq_V inst k (S.erase i) hcard
              (Function.update openedVal i x) (max y x) (le_trans hy0 (le_max_left _ _)) hyx
            with ⟨πx, hπx⟩
          exact ⟨πx, fun _ => hπx⟩
        · exact ⟨.stopNone, fun h => absurd h hx⟩
      choose next hnext using hnext
      refine ⟨.inspect i hi next, ?_⟩
      unfold evalOn
      congr 1
      exact (inst.box i).expect_congr (fun p hp => hnext p.1 ((inst.box i).prizes_nonneg p hp))

theorem exists_opt_detPolicy {N : ℕ} (inst : Instance N) :
    ∃ π : DetPolicy (Finset.univ : Finset (Fin N)), evalDet inst π = OPT inst := by
  rcases exists_detPolicy_eq_V inst (Finset.univ : Finset (Fin N)).card Finset.univ rfl
      (fun _ => 0) 0 le_rfl (Or.inl rfl) with ⟨π, hπ⟩
  exact ⟨π, by rw [evalDet_eq_evalOn, hπ]; rfl⟩

/-- Obligatory-policy attainment: there exists an obligatory deterministic policy attaining `W(S, y)`. -/
theorem exists_obligPolicy_eq_W {N : ℕ} (inst : Instance N) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k →
      ∀ (openedVal : Fin N → ℚ) (y : ℚ),
        0 ≤ y → (y = 0 ∨ ∃ j ∉ S, openedVal j = y) →
        ∃ π : DetPolicy S, π.IsObligatory ∧ evalOn inst openedVal π = W inst S y
  | 0, S, hk, openedVal, y, _, hy => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    rw [W_empty]
    rcases hy with rfl | ⟨j, _, hj⟩
    · exact ⟨.stopNone, trivial, rfl⟩
    · exact ⟨.stopBox j, Finset.notMem_empty j, by simp [evalOn, hj]⟩
  | k + 1, S, hk, openedVal, y, hy0, hy => by
    rw [W_eq]
    rcases fold_max_eq_or_exists S y
        (fun i => -(inst.box i).cost + (inst.box i).expect (fun x => W inst (S.erase i) (max y x)))
      with hy' | ⟨i, hi, hinsp⟩
    · rw [hy']
      rcases hy with rfl | ⟨j, hjS, hj⟩
      · exact ⟨.stopNone, trivial, rfl⟩
      · exact ⟨.stopBox j, hjS, by simp [evalOn, hjS, hj]⟩
    · rw [hinsp]
      have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
      have hnext : ∀ x : ℚ, ∃ πx : DetPolicy (S.erase i),
          πx.IsObligatory ∧
          (0 ≤ x → evalOn inst (Function.update openedVal i x) πx = W inst (S.erase i) (max y x)) := by
        intro x
        by_cases hx : 0 ≤ x
        · have hyx : max y x = 0 ∨ ∃ j ∉ S.erase i, Function.update openedVal i x j = max y x := by
            rcases le_total y x with hle | hle
            · right
              exact ⟨i, Finset.notMem_erase i S, by simp [max_eq_right hle]⟩
            · rw [max_eq_left hle]
              rcases hy with hyz | ⟨j, hjS, hj⟩
              · left; exact hyz
              · right
                have hji : j ≠ i := fun h => hjS (h ▸ hi)
                exact ⟨j, fun h => hjS (Finset.mem_of_mem_erase h),
                  by simp [Function.update_of_ne hji, hj]⟩
          rcases exists_obligPolicy_eq_W inst k (S.erase i) hcard
              (Function.update openedVal i x) (max y x) (le_trans hy0 (le_max_left _ _)) hyx
            with ⟨πx, hob, hπx⟩
          exact ⟨πx, hob, fun _ => hπx⟩
        · exact ⟨.stopNone, trivial, fun h => absurd h hx⟩
      choose next hnext_ob hnext_eq using hnext
      refine ⟨.inspect i hi next, hnext_ob, ?_⟩
      unfold evalOn
      congr 1
      exact (inst.box i).expect_congr (fun p hp => hnext_eq p.1 ((inst.box i).prizes_nonneg p hp))

/-- **Lemma 2 (Exact Value Decomposition for PBNI):**
    `V(S, y) = max (V(S, 0)) (W(S, y))` for every `S` and `y ≥ 0`. -/
theorem lemma2_value_decomp {N : ℕ} (inst : Instance N) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k → ∀ y : ℚ, 0 ≤ y →
      V inst S y = max (V inst S 0) (W inst S y)
  | 0, S, hk, y, hy => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp [V_empty, W_empty, max_eq_right hy]
  | k + 1, S, hk, y, hy => by
    apply le_antisymm
    · rw [V_eq inst S y]
      apply fold_max_le
      · apply fold_max_le
        · exact le_trans (le_W_self inst S y) (le_max_right _ _)
        · intro i hi
          exact le_trans (mean_le_V inst hi 0) (le_max_left _ _)
      · intro i hi
        have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
        by_cases hcmp : V inst (S.erase i) 0 ≤ W inst (S.erase i) y
        · have heq : (inst.box i).expect (fun x => V inst (S.erase i) (max y x)) =
              (inst.box i).expect (fun x => W inst (S.erase i) (max y x)) := by
            refine (inst.box i).expect_congr (fun p hp => ?_)
            have h0 : 0 ≤ max y p.1 := le_trans hy (le_max_left _ _)
            rw [lemma2_value_decomp inst k (S.erase i) hcard (max y p.1) h0]
            have hW : W inst (S.erase i) y ≤ W inst (S.erase i) (max y p.1) :=
              W_mono_y inst k (S.erase i) hcard (le_max_left _ _)
            exact max_eq_right (le_trans hcmp hW)
          rw [heq]
          exact le_trans (inspect_le_W inst hi y) (le_max_right _ _)
        · push Not at hcmp
          have heq : (inst.box i).expect (fun x => V inst (S.erase i) (max y x)) =
              (inst.box i).expect (fun x => V inst (S.erase i) (max 0 x)) := by
            refine (inst.box i).expect_congr (fun p hp => ?_)
            have hx0 : 0 ≤ p.1 := (inst.box i).prizes_nonneg p hp
            rcases le_total p.1 y with hxy | hyx
            · rw [max_eq_left hxy, max_eq_right hx0,
                lemma2_value_decomp inst k (S.erase i) hcard y hy,
                lemma2_value_decomp inst k (S.erase i) hcard p.1 hx0]
              have hWx : W inst (S.erase i) p.1 ≤ W inst (S.erase i) y :=
                W_mono_y inst k (S.erase i) hcard hxy
              rw [max_eq_left (le_of_lt hcmp), max_eq_left (le_trans hWx (le_of_lt hcmp))]
            · rw [max_eq_right hyx, max_eq_right hx0]
          rw [heq]
          exact le_trans (inspect_le_V inst hi 0) (le_max_left _ _)
    · exact max_le (V_mono_y inst (k + 1) S hk hy) (W_le_V inst (k + 1) S hk y)

/-- Weitzman reservation value predicate: `E[(X - σ)^+] = c`. -/
def IsReservation (b : Box) (σ : ℚ) : Prop :=
  b.expect (fun x => max (x - σ) 0) = b.cost

/-- Every box admits an exact rational Weitzman reservation value. -/
theorem exists_reservation (b : Box) : ∃ σ : ℚ, IsReservation b σ := by
  let f : ℚ → ℚ := fun s => b.expect (fun x => max (x - s) 0)
  have hf_anti : ∀ {s₁ s₂ : ℚ}, s₁ ≤ s₂ → f s₂ ≤ f s₁ := by
    intro s₁ s₂ hle
    exact b.expect_mono (fun p _ => max_le_max_right 0 (by linarith))
  let P : Finset ℚ := (b.outcomes.map Prod.fst).toFinset
  have hP : P.Nonempty := by
    cases h : b.outcomes with
    | nil => exact absurd h b.outcomes_ne_nil
    | cons p ps => exact ⟨p.1, by simp [P, h]⟩
  let pts : Finset ℚ := insert (-b.cost) P
  let loPts : Finset ℚ := pts.filter (fun s => b.cost ≤ f s)
  have hlo : loPts.Nonempty := by
    refine ⟨-b.cost, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩⟩
    have hneg : f (-b.cost) = b.mean + b.cost := by
      have h1 : f (-b.cost) = b.expect (fun x => x + b.cost) :=
        b.expect_congr (fun p hp => by
          have hp0 := b.prizes_nonneg p hp
          have hc0 := b.cost_nonneg
          rw [sub_neg_eq_add, max_eq_left (by linarith)])
      rw [h1, b.expect_add, b.expect_const]
      rfl
    have hm := b.mean_nonneg
    linarith
  let a := loPts.max' hlo
  have ha_mem : a ∈ loPts := Finset.max'_mem loPts hlo
  have ha_ge : b.cost ≤ f a := (Finset.mem_filter.mp ha_mem).2
  by_cases heq : f a = b.cost
  · exact ⟨a, heq⟩
  · have ha_gt : b.cost < f a := lt_of_le_of_ne ha_ge (Ne.symm heq)
    let hiPts : Finset ℚ := pts.filter (fun s => a < s)
    have hhi : hiPts.Nonempty := by
      let m := P.max' hP
      have hm_pts : m ∈ pts := Finset.mem_insert_of_mem (Finset.max'_mem P hP)
      have hfm : f m = 0 := by
        calc
          f m = b.expect (fun _ => 0) :=
            b.expect_congr (fun p hp => by
              have hpm : p.1 ≤ m := Finset.le_max' P p.1 (by simp [P]; exact ⟨p.2, hp⟩)
              exact max_eq_right (by linarith))
          _ = 0 := b.expect_const 0
      have hlt : a < m := by
        by_contra hle
        push Not at hle
        have := hf_anti hle
        linarith [b.cost_nonneg]
      exact ⟨m, Finset.mem_filter.mpr ⟨hm_pts, hlt⟩⟩
    let b_hi := hiPts.min' hhi
    have hb_mem : b_hi ∈ hiPts := Finset.min'_mem hiPts hhi
    have hab : a < b_hi := (Finset.mem_filter.mp hb_mem).2
    have hfb : f b_hi < b.cost := by
      by_contra hge
      push Not at hge
      have hmem : b_hi ∈ loPts := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb_mem).1, hge⟩
      have hle : b_hi ≤ a := Finset.le_max' loPts b_hi hmem
      linarith
    have hsplit : ∀ p ∈ b.outcomes, p.1 ≤ a ∨ b_hi ≤ p.1 := by
      intro p hp
      by_cases hpa : p.1 ≤ a
      · left; exact hpa
      · right
        push Not at hpa
        have hp_pts : p.1 ∈ pts :=
          Finset.mem_insert_of_mem (by simp [P]; exact ⟨p.2, hp⟩)
        exact Finset.min'_le hiPts p.1 (Finset.mem_filter.mpr ⟨hp_pts, hpa⟩)
    let A_hi : ℚ := b.expect (fun x => if b_hi ≤ x then x else 0)
    let P_hi : ℚ := b.expect (fun x => if b_hi ≤ x then 1 else 0)
    have haff : ∀ s : ℚ, a ≤ s → s ≤ b_hi → f s = A_hi - P_hi * s := by
      intro s hsa hsb
      have hstep : f s = b.expect (fun x => (if b_hi ≤ x then x else 0) -
          s * (if b_hi ≤ x then 1 else 0)) := by
        refine b.expect_congr (fun p hp => ?_)
        rcases hsplit p hp with hle | hge
        · have hnot : ¬ (b_hi ≤ p.1) := by linarith
          simp only [hnot, ↓reduceIte, mul_zero, sub_zero]
          exact max_eq_right (by linarith)
        · simp only [hge, ↓reduceIte, mul_one]
          exact max_eq_left (by linarith)
      rw [hstep, b.expect_sub, b.expect_mul_left]
      ring
    have hfa_eq := haff a le_rfl (le_of_lt hab)
    have hfb_eq := haff b_hi (le_of_lt hab) le_rfl
    have hP_pos : 0 < P_hi := by
      have hdiff : P_hi * (b_hi - a) = f a - f b_hi := by linarith
      have hpos : 0 < P_hi * (b_hi - a) := by linarith
      have hba : 0 < b_hi - a := by linarith
      nlinarith
    let σ : ℚ := (A_hi - b.cost) / P_hi
    have hσa : a ≤ σ := by
      rw [le_div_iff₀ hP_pos]
      linarith
    have hσb : σ ≤ b_hi := by
      rw [div_le_iff₀ hP_pos]
      linarith
    refine ⟨σ, ?_⟩
    show f σ = b.cost
    rw [haff σ hσa hσb]
    dsimp only [σ]
    have hPne : P_hi ≠ 0 := ne_of_gt hP_pos
    field_simp [hPne]
    ring

/-- Pointwise single-step identity underlying Lemmas 1 and 3. -/
lemma pointwise_step (x z s : ℚ) :
    max x z - max (x - s) 0 = max (min x s) z - max (min x z - s) 0 := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Capped-prize expectation `E_S[max(y, max_{i ∈ S} min(X_i, σ_i))]`. -/
def KWW {N : ℕ} (inst : Instance N) (σ : Fin N → ℚ) (S : Finset (Fin N)) (y : ℚ) : ℚ :=
  ∑ ω : SubOutcome inst S,
    subProb inst S ω *
      S.attach.fold max y (fun i => min (subPrize inst ω i.1 i.2) (σ i.1))

lemma KWW_empty {N : ℕ} (inst : Instance N) (σ : Fin N → ℚ) (y : ℚ) :
    KWW inst σ ∅ y = y := by
  unfold KWW
  have h1 : ∀ ω : SubOutcome inst ∅,
      (∅ : Finset (Fin N)).attach.fold max y
        (fun i => min (subPrize inst ω i.1 i.2) (σ i.1)) = y := by
    intro ω; simp
  simp_rw [h1, ← Finset.sum_mul, sum_subProb, one_mul]

lemma fold_attach_split {N : ℕ} (inst : Instance N) (σ : Fin N → ℚ)
    {S : Finset (Fin N)} {j : Fin N} (hj : j ∈ S) (y : ℚ)
    (k : Fin (inst.box j).outcomes.length) (ω' : SubOutcome inst (S.erase j)) :
    S.attach.fold max y
        (fun i => min (subPrize inst ((splitSubOutcome inst hj).symm (k, ω')) i.1 i.2) (σ i.1)) =
      max (min ((inst.box j).outcomes[k]).1 (σ j))
        ((S.erase j).attach.fold max y (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1))) := by
  apply le_antisymm
  · apply fold_max_le
    · exact le_trans (le_fold_max_init _ y _) (le_max_right _ _)
    · intro ⟨i, hi⟩ _
      by_cases hij : i = j
      · subst hij
        have hprize : subPrize inst ((splitSubOutcome inst hj).symm (k, ω')) i hi =
            ((inst.box i).outcomes[k]).1 := by
          simp [subPrize, splitSubOutcome]
        rw [hprize]
        exact le_max_left _ _
      · have hie : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        have hprize : subPrize inst ((splitSubOutcome inst hj).symm (k, ω')) i hi =
            subPrize inst ω' i hie := by
          simp [subPrize, splitSubOutcome, hij]
        rw [hprize]
        exact le_trans
          (le_fold_max_of_mem (Finset.mem_attach (S.erase j) ⟨i, hie⟩) y _)
          (le_max_right _ _)
  · refine max_le ?_ ?_
    · have hmem : (⟨j, hj⟩ : {x // x ∈ S}) ∈ S.attach := Finset.mem_attach S ⟨j, hj⟩
      have h := le_fold_max_of_mem hmem y
        (fun i => min (subPrize inst ((splitSubOutcome inst hj).symm (k, ω')) i.1 i.2) (σ i.1))
      simpa [subPrize, splitSubOutcome] using h
    · apply fold_max_le
      · exact le_fold_max_init _ y _
      · intro ⟨i, hie⟩ _
        have hij : i ≠ j := (Finset.mem_erase.mp hie).1
        have hi : i ∈ S := Finset.mem_of_mem_erase hie
        have hmem : (⟨i, hi⟩ : {x // x ∈ S}) ∈ S.attach := Finset.mem_attach S ⟨i, hi⟩
        have h := le_fold_max_of_mem hmem y
          (fun a => min (subPrize inst ((splitSubOutcome inst hj).symm (k, ω')) a.1 a.2) (σ a.1))
        simpa [subPrize, splitSubOutcome, hij] using h

/-- Exact single-step algebraic identity on `KWW` (yields both Lemma 1 and Lemma 3). -/
theorem KWW_step {N : ℕ} (inst : Instance N) (σ : Fin N → ℚ)
    {S : Finset (Fin N)} {j : Fin N} (hj : j ∈ S) (hres : IsReservation (inst.box j) (σ j))
    (y : ℚ) :
    -(inst.box j).cost + (inst.box j).expect (fun x => KWW inst σ (S.erase j) (max y x)) =
      KWW inst σ S y -
        (inst.box j).expect (fun x =>
          ∑ ω' : SubOutcome inst (S.erase j),
            subProb inst (S.erase j) ω' *
              max (min x ((S.erase j).attach.fold max y
                (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1))) - σ j) 0) := by
  let Z : SubOutcome inst (S.erase j) → ℚ := fun ω' =>
    (S.erase j).attach.fold max y (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1))
  have hL :
      -(inst.box j).cost + (inst.box j).expect (fun x => KWW inst σ (S.erase j) (max y x)) =
        (inst.box j).expect (fun x =>
          ∑ ω' : SubOutcome inst (S.erase j),
            subProb inst (S.erase j) ω' * (max x (Z ω') - max (x - σ j) 0)) := by
    rw [← hres]
    have hsub : (inst.box j).expect (fun x => KWW inst σ (S.erase j) (max y x)) -
        (inst.box j).expect (fun x => max (x - σ j) 0) =
        (inst.box j).expect (fun x => KWW inst σ (S.erase j) (max y x) - max (x - σ j) 0) :=
      ((inst.box j).expect_sub _ _).symm
    rw [neg_add_eq_sub, hsub]
    refine (inst.box j).expect_congr (fun p _ => ?_)
    have hK : KWW inst σ (S.erase j) (max y p.1) =
        ∑ ω' : SubOutcome inst (S.erase j), subProb inst (S.erase j) ω' * max p.1 (Z ω') := by
      unfold KWW
      refine Finset.sum_congr rfl (fun ω' _ => ?_)
      congr 1
      rw [max_comm y p.1, fold_max_max]
    rw [hK]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_subProb, one_mul]
  have hR :
      KWW inst σ S y =
        (inst.box j).expect (fun x =>
          ∑ ω' : SubOutcome inst (S.erase j),
            subProb inst (S.erase j) ω' * max (min x (σ j)) (Z ω')) := by
    unfold KWW
    rw [subExpect_split inst hj, (inst.box j).expect_eq_sum_fin]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun ω' _ => ?_)
    congr 1
    exact fold_attach_split inst σ hj y k ω'
  rw [hL, hR, ← (inst.box j).expect_sub]
  refine (inst.box j).expect_congr (fun p _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  rw [← mul_sub, pointwise_step]

/-- **Lemma 1 (Weitzman / Kleinberg-Waggoner-Weyl Identity):**
    `W(S, y) = E_S[max(y, max_{i ∈ S} min(X_i, σ_i))]`. -/
theorem lemma1_W_eq_KWW {N : ℕ} (inst : Instance N) (σ : Fin N → ℚ) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k →
      (∀ i ∈ S, IsReservation (inst.box i) (σ i)) →
      ∀ y : ℚ, W inst S y = KWW inst σ S y
  | 0, S, hk, _, y => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    rw [W_empty, KWW_empty]
  | k + 1, S, hk, hres, y => by
    apply le_antisymm
    · rw [W_eq]
      apply fold_max_le
      · unfold KWW
        calc
          y = (∑ ω : SubOutcome inst S, subProb inst S ω) * y := by rw [sum_subProb, one_mul]
          _ = ∑ ω : SubOutcome inst S, subProb inst S ω * y := Finset.sum_mul _ _ _
          _ ≤ ∑ ω : SubOutcome inst S,
                subProb inst S ω *
                  S.attach.fold max y (fun i => min (subPrize inst ω i.1 i.2) (σ i.1)) :=
            Finset.sum_le_sum (fun ω _ =>
              mul_le_mul_of_nonneg_left (le_fold_max_init _ y _) (subProb_nonneg inst S ω))
      · intro j hj
        have hcard : (S.erase j).card = k := by have := Finset.card_erase_of_mem hj; omega
        have hres' : ∀ i ∈ S.erase j, IsReservation (inst.box i) (σ i) :=
          fun i hi => hres i (Finset.mem_of_mem_erase hi)
        have heq : (inst.box j).expect (fun x => W inst (S.erase j) (max y x)) =
            (inst.box j).expect (fun x => KWW inst σ (S.erase j) (max y x)) :=
          (inst.box j).expect_congr (fun p _ => lemma1_W_eq_KWW inst σ k (S.erase j) hcard hres' _)
        rw [heq, KWW_step inst σ hj (hres j hj) y]
        have hpen : 0 ≤ (inst.box j).expect (fun x =>
            ∑ ω' : SubOutcome inst (S.erase j),
              subProb inst (S.erase j) ω' *
                max (min x ((S.erase j).attach.fold max y
                  (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1))) - σ j) 0) :=
          (inst.box j).expect_nonneg (fun p _ =>
            Finset.sum_nonneg (fun ω' _ =>
              mul_nonneg (subProb_nonneg inst (S.erase j) ω') (le_max_right _ _)))
        linarith
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image S σ hSne
      rcases le_or_gt (σ j) y with hσy | hyσ
      · have hK : KWW inst σ S y = y := by
          unfold KWW
          have hpt : ∀ ω : SubOutcome inst S,
              S.attach.fold max y (fun i => min (subPrize inst ω i.1 i.2) (σ i.1)) = y := by
            intro ω
            apply le_antisymm
            · apply fold_max_le le_rfl
              intro ⟨i, hi⟩ _
              exact le_trans (min_le_right _ _) (le_trans (hjmax i hi) hσy)
            · exact le_fold_max_init _ y _
          simp_rw [hpt, ← Finset.sum_mul, sum_subProb, one_mul]
        rw [hK]
        exact le_W_self inst S y
      · have hcard : (S.erase j).card = k := by have := Finset.card_erase_of_mem hj; omega
        have hres' : ∀ i ∈ S.erase j, IsReservation (inst.box i) (σ i) :=
          fun i hi => hres i (Finset.mem_of_mem_erase hi)
        have hstep := KWW_step inst σ hj (hres j hj) y
        have hzero : (inst.box j).expect (fun x =>
            ∑ ω' : SubOutcome inst (S.erase j),
              subProb inst (S.erase j) ω' *
                max (min x ((S.erase j).attach.fold max y
                  (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1))) - σ j) 0) = 0 := by
          calc
            _ = (inst.box j).expect (fun _ => 0) := by
              refine (inst.box j).expect_congr (fun p _ => ?_)
              refine Finset.sum_eq_zero (fun ω' _ => ?_)
              have hZ : (S.erase j).attach.fold max y
                  (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1)) ≤ σ j := by
                apply fold_max_le (le_of_lt hyσ)
                intro ⟨i, hie⟩ _
                exact le_trans (min_le_right _ _) (hjmax i (Finset.mem_of_mem_erase hie))
              have hmin : min p.1 ((S.erase j).attach.fold max y
                  (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1))) ≤ σ j :=
                le_trans (min_le_right _ _) hZ
              rw [max_eq_right (by linarith), mul_zero]
            _ = 0 := (inst.box j).expect_const 0
        rw [hzero, sub_zero] at hstep
        have heq : (inst.box j).expect (fun x => W inst (S.erase j) (max y x)) =
            (inst.box j).expect (fun x => KWW inst σ (S.erase j) (max y x)) :=
          (inst.box j).expect_congr (fun p _ => lemma1_W_eq_KWW inst σ k (S.erase j) hcard hres' _)
        calc
          KWW inst σ S y = -(inst.box j).cost +
              (inst.box j).expect (fun x => W inst (S.erase j) (max y x)) := by
            rw [heq, hstep]
          _ ≤ W inst S y := inspect_le_W inst hj y

/-- **Lemma 3 (Exact Single-Step Algebraic Identity for `W`):** -/
theorem lemma3_W_step {N : ℕ} (inst : Instance N) (σ : Fin N → ℚ)
    {S : Finset (Fin N)} {j : Fin N} (hj : j ∈ S)
    (hres : ∀ i ∈ S, IsReservation (inst.box i) (σ i)) (y : ℚ) :
    -(inst.box j).cost + (inst.box j).expect (fun x => W inst (S.erase j) (max y x)) =
      W inst S y -
        (inst.box j).expect (fun x =>
          ∑ ω' : SubOutcome inst (S.erase j),
            subProb inst (S.erase j) ω' *
              max (min x ((S.erase j).attach.fold max y
                (fun i => min (subPrize inst ω' i.1 i.2) (σ i.1))) - σ j) 0) := by
  have h1 := lemma1_W_eq_KWW inst σ S.card S rfl hres y
  have h2 : ∀ x : ℚ, W inst (S.erase j) (max y x) = KWW inst σ (S.erase j) (max y x) :=
    fun x => lemma1_W_eq_KWW inst σ (S.erase j).card (S.erase j) rfl
      (fun i hi => hres i (Finset.mem_of_mem_erase hi)) (max y x)
  rw [h1, (inst.box j).expect_congr (g := fun x => KWW inst σ (S.erase j) (max y x))
    (fun p _ => h2 p.1)]
  exact KWW_step inst σ hj (hres j hj) y

/-! ## Section 3: Simple Graphs and Self-Contained Regularization (Lemma 4) -/

/-- Simple undirected graph on vertex set `Fin n` represented by its symmetric loopless adjacency. -/
structure Graph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

namespace Graph

def deg {n : ℕ} (G : Graph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => G.adj v u = true)).card

def maxDeg {n : ℕ} (G : Graph n) : ℕ :=
  Finset.univ.sup G.deg

def IsRegular {n : ℕ} (G : Graph n) (d : ℕ) : Prop :=
  ∀ v : Fin n, G.deg v = d

def IsClique {n : ℕ} (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

instance instDecidableIsClique {n : ℕ} (G : Graph n) (S : Finset (Fin n)) :
    Decidable (G.IsClique S) := by
  unfold IsClique; infer_instance

def HasClique {n : ℕ} (G : Graph n) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ G.IsClique S

instance instDecidableHasClique {n : ℕ} (G : Graph n) (k : ℕ) :
    Decidable (G.HasClique k) := by
  unfold HasClique; infer_instance

/-- Undirected edges represented uniquely as pairs `(u, v)` with `u < v`. -/
def edges {n : ℕ} (G : Graph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1.val < p.2.val ∧ G.adj p.1 p.2 = true)

lemma deg_le_maxDeg {n : ℕ} (G : Graph n) (v : Fin n) : G.deg v ≤ G.maxDeg :=
  Finset.le_sup (f := G.deg) (Finset.mem_univ v)

lemma deg_le_pred {n : ℕ} (G : Graph n) (v : Fin n) : G.deg v ≤ n - 1 := by
  unfold deg
  have hsub : Finset.univ.filter (fun u => G.adj v u = true) ⊆ Finset.univ.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ u⟩
    rintro rfl
    rw [G.loopless] at hu
    cases hu.2
  calc
    (Finset.univ.filter (fun u => G.adj v u = true)).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
    _ = n - 1 := by simp

lemma maxDeg_le_pred {n : ℕ} (G : Graph n) : G.maxDeg ≤ n - 1 := by
  unfold maxDeg
  exact Finset.sup_le (fun v _ => G.deg_le_pred v)

lemma dirEdges_card_eq_sum_deg {n : ℕ} (G : Graph n) :
    (Finset.univ.filter (fun p : Fin n × Fin n => G.adj p.1 p.2 = true)).card =
      ∑ v : Fin n, G.deg v := by
  let fiber : Fin n → Finset (Fin n × Fin n) := fun v =>
    (Finset.univ.filter (fun u => G.adj v u = true)).image (fun u => (v, u))
  have hpart :
      (Finset.univ.filter (fun p : Fin n × Fin n => G.adj p.1 p.2 = true)) =
        Finset.univ.biUnion fiber := by
    ext ⟨u, w⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨u, w, h, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) fiber := by
    intro v₁ _ v₂ _ hne
    change Disjoint (fiber v₁) (fiber v₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [fiber, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have hinj : Function.Injective (fun u : Fin n => (v, u)) := fun _ _ h => (Prod.mk.inj h).2
  exact Finset.card_image_of_injective _ hinj

lemma two_mul_card_edges_eq_sum_deg {n : ℕ} (G : Graph n) :
    2 * G.edges.card = ∑ v : Fin n, G.deg v := by
  rw [← G.dirEdges_card_eq_sum_deg]
  let dn := Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < p.1.val ∧ G.adj p.1 p.2 = true)
  have hdisj : Disjoint G.edges dn := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [dn, edges, Finset.mem_filter] at h1 h2
    omega
  have hunion :
      Finset.univ.filter (fun p : Fin n × Fin n => G.adj p.1 p.2 = true) = G.edges ∪ dn := by
    ext ⟨u, w⟩
    simp only [dn, edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      rcases lt_trichotomy u.val w.val with hlt | heq | hgt
      · left; exact ⟨hlt, hadj⟩
      · have : u = w := Fin.ext heq
        subst this
        rw [G.loopless] at hadj
        cases hadj
      · right; exact ⟨hgt, hadj⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdn : dn.card = G.edges.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, w⟩ hp
      simp only [dn, edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by rw [G.symm]; exact hp.2⟩
    · intro ⟨u₁, w₁⟩ _ ⟨u₂, w₂⟩ _ h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · intro ⟨u, w⟩ hp
      refine ⟨(w, u), ?_, rfl⟩
      simp only [dn, edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by rw [G.symm]; exact hp.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hdn]
  omega

lemma card_incident_edges_eq_deg {n : ℕ} (G : Graph n) (j : Fin n) :
    (G.edges.filter (fun e => j = e.1 ∨ j = e.2)).card = G.deg j := by
  unfold deg
  refine Finset.card_bij
    (fun e _ => if j = e.1 then e.2 else e.1) ?_ ?_ ?_
  · intro ⟨u, w⟩ he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨⟨hlt, hadj⟩, hju | hjw⟩
    · simp only [hju, ↓reduceIte]; exact hadj
    · have hne : j ≠ u := fun h => by rw [← h, hjw] at hlt; omega
      simp only [hne, ↓reduceIte]; rw [hjw, G.symm]; exact hadj
  · intro ⟨u₁, w₁⟩ he₁ ⟨u₂, w₂⟩ he₂ h
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    dsimp only at h
    split_ifs at h with c1 c2 c2
    · exact Prod.ext (c1.symm.trans c2) h
    · rcases he₂.2 with h2 | h2
      · exact absurd h2 c2
      · rw [← c1, h] at he₁
        rw [← h2] at he₂
        omega
    · rcases he₁.2 with h1 | h1
      · exact absurd h1 c1
      · rw [← c2, ← h] at he₂
        rw [← h1] at he₁
        omega
    · rcases he₁.2 with h1 | h1
      · exact absurd h1 c1
      · rcases he₂.2 with h2 | h2
        · exact absurd h2 c2
        · exact Prod.ext h (h1.symm.trans h2)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases lt_trichotomy j.val u.val with hlt | heq | hgt
    · refine ⟨(j, u), ?_, by simp⟩
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hlt, hu⟩, Or.inl trivial⟩
    · have : j = u := Fin.ext heq
      subst this
      rw [G.loopless] at hu
      cases hu
    · have hne : j ≠ u := fun hc => by subst hc; omega
      refine ⟨(u, j), ?_, by simp [hne]⟩
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hgt, by rw [G.symm]; exact hu⟩, Or.inr trivial⟩

lemma card_edges_containing_pair {n : ℕ} (G : Graph n) {i j : Fin n} (hij : i ≠ j) :
    (G.edges.filter (fun e => (i = e.1 ∨ i = e.2) ∧ (j = e.1 ∨ j = e.2))).card =
      if G.adj i j = true then 1 else 0 := by
  by_cases hadj : G.adj i j = true
  · simp only [hadj, ↓reduceIte]
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hset : G.edges.filter (fun e => (i = e.1 ∨ i = e.2) ∧ (j = e.1 ∨ j = e.2)) = {(i, j)} := by
        ext ⟨u, w⟩
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huw, _⟩, hi, hj⟩
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact absurd rfl hij
          · exact ⟨rfl, rfl⟩
          · omega
          · exact absurd rfl hij
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hlt, hadj⟩, Or.inl rfl, Or.inr rfl⟩
      rw [hset]; simp
    · exact absurd (Fin.ext heq) hij
    · have hset : G.edges.filter (fun e => (i = e.1 ∨ i = e.2) ∧ (j = e.1 ∨ j = e.2)) = {(j, i)} := by
        ext ⟨u, w⟩
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huw, _⟩, hi, hj⟩
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact absurd rfl hij
          · omega
          · exact ⟨rfl, rfl⟩
          · exact absurd rfl hij
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hgt, by rw [G.symm]; exact hadj⟩, Or.inr rfl, Or.inl rfl⟩
      rw [hset]; simp
  · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, w⟩ he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rintro ⟨hi, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hij rfl
    · exact hadj he.2
    · exact hadj (by rw [G.symm]; exact he.2)
    · exact hij rfl

end Graph

/-- Complete graph `K_4` (3-regular, contains a 3-clique). -/
def graphK4 : Graph 4 where
  adj u v := decide (u ≠ v)
  symm u v := by
    by_cases h : u = v <;> simp [h, eq_comm]
  loopless v := by simp

lemma graphK4_regular : graphK4.IsRegular 3 := by
  unfold Graph.IsRegular; decide

lemma graphK4_hasClique3 : graphK4.HasClique 3 := by
  refine ⟨{(0 : Fin 4), (1 : Fin 4), (2 : Fin 4)}, by decide, ?_⟩
  intro u _ v _ hne
  simp [graphK4, hne]

/-- 4-cycle `C_4` (2-regular, triangle-free). -/
def graphC4 : Graph 4 where
  adj u v := decide ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val)
  symm u v := by
    simp only [or_comm]
  loopless := by
    decide

lemma graphC4_regular : graphC4.IsRegular 2 := by
  unfold Graph.IsRegular; decide

lemma graphC4_noClique3 : ¬ graphC4.HasClique 3 := by
  rintro ⟨S, hcard, hcl⟩
  have h02 : ¬ ((0 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) := by
    rintro ⟨h0, h2⟩
    have := hcl 0 h0 2 h2 (by decide)
    simp [graphC4] at this
  have h13 : ¬ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := by
    rintro ⟨h1, h3⟩
    have := hcl 1 h1 3 h3 (by decide)
    simp [graphC4] at this
  have hsum : S.card = (S ∩ {(0 : Fin 4), 2}).card + (S ∩ {(1 : Fin 4), 3}).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨x, hx⟩
      match x, hx with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
      | 3, _ => simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1.2 with rfl | rfl <;> rcases hx2.2 with h | h <;> simp at h
  have hc02 : (S ∩ {(0 : Fin 4), 2}).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have heq : S ∩ {(0 : Fin 4), 2} = {(0 : Fin 4), 2} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        have : ({(0 : Fin 4), 2} : Finset (Fin 4)).card = 2 := by decide
        omega)
    have h0m : (0 : Fin 4) ∈ S ∩ {(0 : Fin 4), 2} := by rw [heq]; decide
    have h2m : (2 : Fin 4) ∈ S ∩ {(0 : Fin 4), 2} := by rw [heq]; decide
    exact h02 ⟨(Finset.mem_inter.mp h0m).1, (Finset.mem_inter.mp h2m).1⟩
  have hc13 : (S ∩ {(1 : Fin 4), 3}).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have heq : S ∩ {(1 : Fin 4), 3} = {(1 : Fin 4), 3} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        have : ({(1 : Fin 4), 3} : Finset (Fin 4)).card = 2 := by decide
        omega)
    have h1m : (1 : Fin 4) ∈ S ∩ {(1 : Fin 4), 3} := by rw [heq]; decide
    have h3m : (3 : Fin 4) ∈ S ∩ {(1 : Fin 4), 3} := by rw [heq]; decide
    exact h13 ⟨(Finset.mem_inter.mp h1m).1, (Finset.mem_inter.mp h3m).1⟩
  omega

/-- Tagged vertex type for the regularization gadget `V_L ⊔ V_R ⊔ U_L ⊔ U_R`. -/
inductive RegVert (n0 N : ℕ) where
  | vL (v : Fin n0)
  | vR (v : Fin n0)
  | uL (u : Fin N)
  | uR (u : Fin N)
  deriving DecidableEq

/-- Canonical bijection between `RegVert n0 N` and `Fin (2 * n0 + 2 * N)`. -/
def regVertEquiv (n0 N : ℕ) : RegVert n0 N ≃ Fin (2 * n0 + 2 * N) where
  toFun
    | .vL v => ⟨v.val, by omega⟩
    | .vR v => ⟨n0 + v.val, by omega⟩
    | .uL u => ⟨2 * n0 + u.val, by omega⟩
    | .uR u => ⟨2 * n0 + N + u.val, by omega⟩
  invFun x :=
    if h1 : x.val < n0 then .vL ⟨x.val, h1⟩
    else if h2 : x.val < 2 * n0 then .vR ⟨x.val - n0, by omega⟩
    else if h3 : x.val < 2 * n0 + N then .uL ⟨x.val - 2 * n0, by omega⟩
    else .uR ⟨x.val - (2 * n0 + N), by omega⟩
  left_inv x := by
    cases x with
    | vL v => simp [v.isLt]
    | vR v =>
      have h1 : ¬ (n0 + v.val < n0) := by omega
      have h2 : n0 + v.val < 2 * n0 := by omega
      simp [h1, h2]
    | uL u =>
      have h1 : ¬ (2 * n0 + u.val < n0) := by omega
      have h2 : ¬ (2 * n0 + u.val < 2 * n0) := by omega
      have h3 : 2 * n0 + u.val < 2 * n0 + N := by omega
      simp [h1, h2, h3]
    | uR u =>
      have h1 : ¬ (2 * n0 + N + u.val < n0) := by omega
      have h2 : ¬ (2 * n0 + N + u.val < 2 * n0) := by omega
      have h3 : ¬ (2 * n0 + N + u.val < 2 * n0 + N) := by omega
      simp [h1, h2, h3]
  right_inv x := by
    by_cases h1 : x.val < n0
    · simp [h1]
    · by_cases h2 : x.val < 2 * n0
      · apply Fin.ext; simp [h1, h2]; omega
      · by_cases h3 : x.val < 2 * n0 + N
        · apply Fin.ext; simp [h1, h2, h3]; omega
        · apply Fin.ext; simp [h1, h2, h3]; omega

section RegularizeGadget

variable {n0 : ℕ} (G0 : Graph n0)

def regDeficit (v : Fin n0) : ℕ := G0.maxDeg - G0.deg v

def regPrefix (m : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin n0 => v.val < m), regDeficit G0 v

def regN0 : ℕ := ∑ v : Fin n0, regDeficit G0 v

def regN : ℕ := max (regN0 G0) G0.maxDeg

lemma regPrefix_zero : regPrefix G0 0 = 0 := by
  simp [regPrefix]

lemma regPrefix_n0 : regPrefix G0 n0 = regN0 G0 := by
  unfold regPrefix regN0
  congr 1
  ext v
  simp

lemma regPrefix_succ (v : Fin n0) :
    regPrefix G0 (v.val + 1) = regPrefix G0 v.val + regDeficit G0 v := by
  unfold regPrefix
  have hsub : Finset.univ.filter (fun u : Fin n0 => u.val < v.val + 1) =
      insert v (Finset.univ.filter (fun u : Fin n0 => u.val < v.val)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases heq : u.val = v.val
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | h) <;> omega
  have hnotmem : v ∉ Finset.univ.filter (fun u : Fin n0 => u.val < v.val) := by
    simp
  rw [hsub, Finset.sum_insert hnotmem, add_comm]

lemma regPrefix_mono {a b : ℕ} (hab : a ≤ b) : regPrefix G0 a ≤ regPrefix G0 b := by
  unfold regPrefix
  exact Finset.sum_le_sum_of_subset
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hab⟩)

lemma regPrefix_unique {u : ℕ} {v₁ v₂ : Fin n0}
    (h1 : regPrefix G0 v₁.val ≤ u ∧ u < regPrefix G0 (v₁.val + 1))
    (h2 : regPrefix G0 v₂.val ≤ u ∧ u < regPrefix G0 (v₂.val + 1)) : v₁ = v₂ := by
  rcases lt_trichotomy v₁.val v₂.val with hlt | heq | hgt
  · have hle : regPrefix G0 (v₁.val + 1) ≤ regPrefix G0 v₂.val := regPrefix_mono G0 (by omega)
    omega
  · exact Fin.ext heq
  · have hle : regPrefix G0 (v₂.val + 1) ≤ regPrefix G0 v₁.val := regPrefix_mono G0 (by omega)
    omega

lemma regPrefix_exists_of_lt {u : ℕ} (hu : u < regN0 G0) :
    ∃ v : Fin n0, regPrefix G0 v.val ≤ u ∧ u < regPrefix G0 (v.val + 1) := by
  have haux : ∀ m ≤ n0, u < regPrefix G0 m →
      ∃ v : Fin n0, v.val < m ∧ regPrefix G0 v.val ≤ u ∧ u < regPrefix G0 (v.val + 1) := by
    intro m
    induction m with
    | zero => intro _ h; rw [regPrefix_zero] at h; omega
    | succ m ih =>
      intro hm hlt
      by_cases hprev : u < regPrefix G0 m
      · rcases ih (by omega) hprev with ⟨v, hv1, hv2, hv3⟩
        exact ⟨v, by omega, hv2, hv3⟩
      · exact ⟨⟨m, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; exact hlt⟩
  rw [← regPrefix_n0] at hu
  rcases haux n0 le_rfl hu with ⟨v, _, h1, h2⟩
  exact ⟨v, h1, h2⟩

def regOwner (u : ℕ) : Option (Fin n0) :=
  (List.finRange n0).find? (fun v => decide (regPrefix G0 v.val ≤ u ∧ u < regPrefix G0 (v.val + 1)))

lemma regOwner_eq_some_iff (u : ℕ) (v : Fin n0) :
    regOwner G0 u = some v ↔ regPrefix G0 v.val ≤ u ∧ u < regPrefix G0 (v.val + 1) := by
  unfold regOwner
  constructor
  · intro h
    have hp := List.find?_some h
    simpa using hp
  · intro hv
    cases hfind : (List.finRange n0).find?
        (fun w => decide (regPrefix G0 w.val ≤ u ∧ u < regPrefix G0 (w.val + 1))) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind v (List.mem_finRange v)
      simp [hv] at hnone
    | some w =>
      have hw : regPrefix G0 w.val ≤ u ∧ u < regPrefix G0 (w.val + 1) := by
        simpa using List.find?_some hfind
      have hvw : w = v := regPrefix_unique G0 hw hv
      rw [hvw]

lemma regOwner_isSome_iff (u : ℕ) :
    (∃ v : Fin n0, regOwner G0 u = some v) ↔ u < regN0 G0 := by
  constructor
  · rintro ⟨v, hv⟩
    rw [regOwner_eq_some_iff] at hv
    have hle : regPrefix G0 (v.val + 1) ≤ regPrefix G0 n0 := regPrefix_mono G0 (by omega)
    rw [regPrefix_n0] at hle
    omega
  · intro hu
    rcases regPrefix_exists_of_lt G0 hu with ⟨v, hv⟩
    exact ⟨v, (regOwner_eq_some_iff G0 u v).mpr hv⟩

def regCircAdj (u w : Fin (regN G0)) : Bool :=
  let diff := (w.val + regN G0 - u.val) % regN G0
  decide ((1 ≤ diff ∧ diff ≤ G0.maxDeg - 1) ∨ (u.val = w.val ∧ regN0 G0 ≤ u.val))

def regRawAdj : RegVert n0 (regN G0) → RegVert n0 (regN G0) → Bool
  | .vL v₁, .vL v₂ => G0.adj v₁ v₂
  | .vR v₁, .vR v₂ => G0.adj v₁ v₂
  | .vL v, .uL u => decide (regOwner G0 u.val = some v)
  | .uL u, .vL v => decide (regOwner G0 u.val = some v)
  | .vR v, .uR u => decide (regOwner G0 u.val = some v)
  | .uR u, .vR v => decide (regOwner G0 u.val = some v)
  | .uL u, .uR w => regCircAdj G0 u w
  | .uR w, .uL u => regCircAdj G0 u w
  | _, _ => false

lemma regRawAdj_symm (x y : RegVert n0 (regN G0)) :
    regRawAdj G0 x y = regRawAdj G0 y x := by
  cases x <;> cases y <;> simp [regRawAdj, G0.symm]

lemma regRawAdj_loopless (x : RegVert n0 (regN G0)) :
    regRawAdj G0 x x = false := by
  cases x <;> simp [regRawAdj, G0.loopless]

def regGadgetGraph : Graph (2 * n0 + 2 * regN G0) where
  adj x y := regRawAdj G0 ((regVertEquiv n0 (regN G0)).symm x) ((regVertEquiv n0 (regN G0)).symm y)
  symm _ _ := regRawAdj_symm G0 _ _
  loopless _ := regRawAdj_loopless G0 _

lemma regGadgetGraph_adj_equiv (a b : RegVert n0 (regN G0)) :
    (regGadgetGraph G0).adj (regVertEquiv n0 (regN G0) a) (regVertEquiv n0 (regN G0) b) =
      regRawAdj G0 a b := by
  simp [regGadgetGraph]

def regGadgetProj (hn0 : 0 < n0) (x : Fin (2 * n0 + 2 * regN G0)) : Fin n0 :=
  match (regVertEquiv n0 (regN G0)).symm x with
  | .vL v => v
  | .vR v => v
  | .uL _ => ⟨0, hn0⟩
  | .uR _ => ⟨0, hn0⟩

lemma card_regOwner_eq_deficit (v : Fin n0) :
    (Finset.univ.filter (fun u : Fin (regN G0) => regOwner G0 u.val = some v)).card =
      regDeficit G0 v := by
  have hN0le : regN0 G0 ≤ regN G0 := le_max_left _ _
  have hpre_le : regPrefix G0 (v.val + 1) ≤ regN G0 := by
    have := regPrefix_mono G0 (by omega : v.val + 1 ≤ n0)
    rw [regPrefix_n0] at this
    omega
  have hcf : (Finset.univ : Finset (Fin (regDeficit G0 v))).card = regDeficit G0 v := by simp
  rw [← hcf]
  refine Finset.card_bij
    (fun (u : Fin (regN G0)) (hu : u ∈ Finset.univ.filter (fun u : Fin (regN G0) => regOwner G0 u.val = some v)) =>
      (⟨u.val - regPrefix G0 v.val, by
        have hmem := (regOwner_eq_some_iff G0 u.val v).mp (Finset.mem_filter.mp hu).2
        rw [regPrefix_succ] at hmem
        omega⟩ : Fin (regDeficit G0 v))) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u₁ hu₁ u₂ hu₂ h
    have h1 := (regOwner_eq_some_iff G0 u₁.val v).mp (Finset.mem_filter.mp hu₁).2
    have h2 := (regOwner_eq_some_iff G0 u₂.val v).mp (Finset.mem_filter.mp hu₂).2
    have hval : u₁.val - regPrefix G0 v.val = u₂.val - regPrefix G0 v.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro t _
    have hlt : regPrefix G0 v.val + t.val < regN G0 := by
      rw [regPrefix_succ] at hpre_le
      omega
    refine ⟨⟨regPrefix G0 v.val + t.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, regOwner_eq_some_iff,
        regPrefix_succ]
      omega
    · apply Fin.ext; dsimp; omega

lemma regGadget_deg_vL (v : Fin n0) :
    (regGadgetGraph G0).deg (regVertEquiv n0 (regN G0) (.vL v)) = G0.maxDeg := by
  unfold Graph.deg
  let Sv := (Finset.univ.filter (fun w => G0.adj v w = true)).image
    (fun w => regVertEquiv n0 (regN G0) (.vL w))
  let Su := (Finset.univ.filter (fun u : Fin (regN G0) => regOwner G0 u.val = some v)).image
    (fun u => regVertEquiv n0 (regN G0) (.uL u))
  have hpart :
      Finset.univ.filter (fun y => (regGadgetGraph G0).adj (regVertEquiv n0 (regN G0) (.vL v)) y = true) =
        Sv ∪ Su := by
    ext y
    obtain ⟨z, rfl⟩ := (regVertEquiv n0 (regN G0)).surjective y
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, regGadgetGraph_adj_equiv, Sv, Su, Finset.mem_image,
      Finset.mem_filter, (regVertEquiv n0 (regN G0)).injective.eq_iff]
    cases z with
    | vL w => simp [regRawAdj]
    | vR w => simp [regRawAdj]
    | uL u => simp [regRawAdj]
    | uR u => simp [regRawAdj]
  have hdisj : Disjoint Sv Su := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Sv, Su, Finset.mem_image] at h1 h2
    rcases h1 with ⟨w, _, rfl⟩
    rcases h2 with ⟨u, _, h⟩
    have := (regVertEquiv n0 (regN G0)).injective h
    cases this
  have hinjV : Function.Injective (fun w : Fin n0 => regVertEquiv n0 (regN G0) (.vL w)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hinjU : Function.Injective (fun u : Fin (regN G0) => regVertEquiv n0 (regN G0) (.uL u)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hSv : Sv.card = G0.deg v := Finset.card_image_of_injective _ hinjV
  have hSu : Su.card = regDeficit G0 v := by
    rw [Finset.card_image_of_injective _ hinjU, card_regOwner_eq_deficit]
  have hdeg_le : G0.deg v ≤ G0.maxDeg := G0.deg_le_maxDeg v
  rw [hpart, Finset.card_union_of_disjoint hdisj, hSv, hSu]
  unfold regDeficit
  omega

lemma regGadget_deg_vR (v : Fin n0) :
    (regGadgetGraph G0).deg (regVertEquiv n0 (regN G0) (.vR v)) = G0.maxDeg := by
  unfold Graph.deg
  let Sv := (Finset.univ.filter (fun w => G0.adj v w = true)).image
    (fun w => regVertEquiv n0 (regN G0) (.vR w))
  let Su := (Finset.univ.filter (fun u : Fin (regN G0) => regOwner G0 u.val = some v)).image
    (fun u => regVertEquiv n0 (regN G0) (.uR u))
  have hpart :
      Finset.univ.filter (fun y => (regGadgetGraph G0).adj (regVertEquiv n0 (regN G0) (.vR v)) y = true) =
        Sv ∪ Su := by
    ext y
    obtain ⟨z, rfl⟩ := (regVertEquiv n0 (regN G0)).surjective y
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, regGadgetGraph_adj_equiv, Sv, Su, Finset.mem_image,
      Finset.mem_filter, (regVertEquiv n0 (regN G0)).injective.eq_iff]
    cases z with
    | vL w => simp [regRawAdj]
    | vR w => simp [regRawAdj]
    | uL u => simp [regRawAdj]
    | uR u => simp [regRawAdj]
  have hdisj : Disjoint Sv Su := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Sv, Su, Finset.mem_image] at h1 h2
    rcases h1 with ⟨w, _, rfl⟩
    rcases h2 with ⟨u, _, h⟩
    have := (regVertEquiv n0 (regN G0)).injective h
    cases this
  have hinjV : Function.Injective (fun w : Fin n0 => regVertEquiv n0 (regN G0) (.vR w)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hinjU : Function.Injective (fun u : Fin (regN G0) => regVertEquiv n0 (regN G0) (.uR u)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hSv : Sv.card = G0.deg v := Finset.card_image_of_injective _ hinjV
  have hSu : Su.card = regDeficit G0 v := by
    rw [Finset.card_image_of_injective _ hinjU, card_regOwner_eq_deficit]
  have hdeg_le : G0.deg v ≤ G0.maxDeg := G0.deg_le_maxDeg v
  rw [hpart, Finset.card_union_of_disjoint hdisj, hSv, hSu]
  unfold regDeficit
  omega

lemma card_circ_out (hΔ : 1 ≤ G0.maxDeg) (u : Fin (regN G0)) :
    (Finset.univ.filter (fun w : Fin (regN G0) =>
      let diff := (w.val + regN G0 - u.val) % regN G0
      1 ≤ diff ∧ diff ≤ G0.maxDeg - 1)).card = G0.maxDeg - 1 := by
  have hNge : G0.maxDeg ≤ regN G0 := le_max_right _ _
  have hNpos : 0 < regN G0 := by omega
  trans (Finset.univ : Finset (Fin (G0.maxDeg - 1))).card
  swap; exact Finset.card_fin _
  refine Finset.card_bij
    (fun w hw => (⟨(w.val + regN G0 - u.val) % regN G0 - 1, by
      have h := (Finset.mem_filter.mp hw).2
      dsimp at h; omega⟩ : Fin (G0.maxDeg - 1))) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro w₁ hw₁ w₂ hw₂ h
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    dsimp at h1 h2
    have heq : (w₁.val + regN G0 - u.val) % regN G0 = (w₂.val + regN G0 - u.val) % regN G0 := by
      have hv := congrArg Fin.val h
      dsimp at hv; omega
    have hw₁lt := w₁.isLt
    have hw₂lt := w₂.isLt
    have hult := u.isLt
    apply Fin.ext
    by_cases hc1 : u.val ≤ w₁.val <;> by_cases hc2 : u.val ≤ w₂.val
    · have e1 : (w₁.val + regN G0 - u.val) % regN G0 = w₁.val - u.val := by
        rw [show w₁.val + regN G0 - u.val = (w₁.val - u.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (w₂.val + regN G0 - u.val) % regN G0 = w₂.val - u.val := by
        rw [show w₂.val + regN G0 - u.val = (w₂.val - u.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (w₁.val + regN G0 - u.val) % regN G0 = w₁.val - u.val := by
        rw [show w₁.val + regN G0 - u.val = (w₁.val - u.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (w₂.val + regN G0 - u.val) % regN G0 = w₂.val + regN G0 - u.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have e1 : (w₁.val + regN G0 - u.val) % regN G0 = w₁.val + regN G0 - u.val :=
        Nat.mod_eq_of_lt (by omega)
      have e2 : (w₂.val + regN G0 - u.val) % regN G0 = w₂.val - u.val := by
        rw [show w₂.val + regN G0 - u.val = (w₂.val - u.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (w₁.val + regN G0 - u.val) % regN G0 = w₁.val + regN G0 - u.val :=
        Nat.mod_eq_of_lt (by omega)
      have e2 : (w₂.val + regN G0 - u.val) % regN G0 = w₂.val + regN G0 - u.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · intro t _
    let w : Fin (regN G0) := ⟨(u.val + (t.val + 1)) % regN G0, Nat.mod_lt _ hNpos⟩
    have hdiff : (w.val + regN G0 - u.val) % regN G0 = t.val + 1 := by
      have hult := u.isLt
      have htlt : t.val + 1 < regN G0 := by omega
      by_cases hsum : u.val + (t.val + 1) < regN G0
      · have hw : w.val = u.val + (t.val + 1) := Nat.mod_eq_of_lt hsum
        rw [hw, show u.val + (t.val + 1) + regN G0 - u.val = (t.val + 1) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
      · have hw : w.val = u.val + (t.val + 1) - regN G0 := by
          calc
            w.val = (u.val + (t.val + 1)) % regN G0 := rfl
            _ = ((u.val + (t.val + 1) - regN G0) + regN G0) % regN G0 := by
                congr 1; omega
            _ = (u.val + (t.val + 1) - regN G0) % regN G0 := Nat.add_mod_right _ _
            _ = u.val + (t.val + 1) - regN G0 := Nat.mod_eq_of_lt (by omega)
        rw [hw, show u.val + (t.val + 1) - regN G0 + regN G0 - u.val = t.val + 1 by omega,
          Nat.mod_eq_of_lt htlt]
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdiff]
      omega
    · apply Fin.ext; dsimp only; omega

lemma card_circ_in (hΔ : 1 ≤ G0.maxDeg) (w : Fin (regN G0)) :
    (Finset.univ.filter (fun u : Fin (regN G0) =>
      let diff := (w.val + regN G0 - u.val) % regN G0
      1 ≤ diff ∧ diff ≤ G0.maxDeg - 1)).card = G0.maxDeg - 1 := by
  have hNge : G0.maxDeg ≤ regN G0 := le_max_right _ _
  have hNpos : 0 < regN G0 := by omega
  trans (Finset.univ : Finset (Fin (G0.maxDeg - 1))).card
  swap; exact Finset.card_fin _
  refine Finset.card_bij
    (fun u hu => (⟨(w.val + regN G0 - u.val) % regN G0 - 1, by
      have h := (Finset.mem_filter.mp hu).2
      dsimp at h; omega⟩ : Fin (G0.maxDeg - 1))) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u₁ hu₁ u₂ hu₂ h
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    dsimp at h1 h2
    have heq : (w.val + regN G0 - u₁.val) % regN G0 = (w.val + regN G0 - u₂.val) % regN G0 := by
      have hv := congrArg Fin.val h
      dsimp at hv; omega
    have hu₁lt := u₁.isLt
    have hu₂lt := u₂.isLt
    have hwlt := w.isLt
    apply Fin.ext
    by_cases hc1 : u₁.val ≤ w.val <;> by_cases hc2 : u₂.val ≤ w.val
    · have e1 : (w.val + regN G0 - u₁.val) % regN G0 = w.val - u₁.val := by
        rw [show w.val + regN G0 - u₁.val = (w.val - u₁.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (w.val + regN G0 - u₂.val) % regN G0 = w.val - u₂.val := by
        rw [show w.val + regN G0 - u₂.val = (w.val - u₂.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (w.val + regN G0 - u₁.val) % regN G0 = w.val - u₁.val := by
        rw [show w.val + regN G0 - u₁.val = (w.val - u₁.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (w.val + regN G0 - u₂.val) % regN G0 = w.val + regN G0 - u₂.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have e1 : (w.val + regN G0 - u₁.val) % regN G0 = w.val + regN G0 - u₁.val :=
        Nat.mod_eq_of_lt (by omega)
      have e2 : (w.val + regN G0 - u₂.val) % regN G0 = w.val - u₂.val := by
        rw [show w.val + regN G0 - u₂.val = (w.val - u₂.val) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (w.val + regN G0 - u₁.val) % regN G0 = w.val + regN G0 - u₁.val :=
        Nat.mod_eq_of_lt (by omega)
      have e2 : (w.val + regN G0 - u₂.val) % regN G0 = w.val + regN G0 - u₂.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · intro t _
    let u : Fin (regN G0) := ⟨(w.val + regN G0 - (t.val + 1)) % regN G0, Nat.mod_lt _ hNpos⟩
    have hdiff : (w.val + regN G0 - u.val) % regN G0 = t.val + 1 := by
      have hwlt := w.isLt
      have htlt : t.val + 1 < regN G0 := by omega
      by_cases hcmp : t.val + 1 ≤ w.val
      · have hu : u.val = w.val - (t.val + 1) := by
          dsimp [u]
          rw [show w.val + regN G0 - (t.val + 1) = (w.val - (t.val + 1)) + regN G0 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hu, show w.val + regN G0 - (w.val - (t.val + 1)) = (t.val + 1) + regN G0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
      · have hu : u.val = w.val + regN G0 - (t.val + 1) := by
          dsimp [u]; exact Nat.mod_eq_of_lt (by omega)
        rw [hu, show w.val + regN G0 - (w.val + regN G0 - (t.val + 1)) = t.val + 1 by omega,
          Nat.mod_eq_of_lt htlt]
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdiff]
      omega
    · apply Fin.ext; dsimp only; omega

lemma regGadget_deg_uL (hΔ : 1 ≤ G0.maxDeg) (u : Fin (regN G0)) :
    (regGadgetGraph G0).deg (regVertEquiv n0 (regN G0) (.uL u)) = G0.maxDeg := by
  unfold Graph.deg
  let Sv := (Finset.univ.filter (fun v : Fin n0 => regOwner G0 u.val = some v)).image
    (fun v => regVertEquiv n0 (regN G0) (.vL v))
  let Sc := (Finset.univ.filter (fun w : Fin (regN G0) =>
      let diff := (w.val + regN G0 - u.val) % regN G0
      1 ≤ diff ∧ diff ≤ G0.maxDeg - 1)).image
    (fun w => regVertEquiv n0 (regN G0) (.uR w))
  let Sm := (Finset.univ.filter (fun w : Fin (regN G0) => u.val = w.val ∧ regN0 G0 ≤ u.val)).image
    (fun w => regVertEquiv n0 (regN G0) (.uR w))
  have hpart :
      Finset.univ.filter (fun y => (regGadgetGraph G0).adj (regVertEquiv n0 (regN G0) (.uL u)) y = true) =
        Sv ∪ (Sc ∪ Sm) := by
    ext y
    obtain ⟨z, rfl⟩ := (regVertEquiv n0 (regN G0)).surjective y
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, regGadgetGraph_adj_equiv, Sv, Sc, Sm, Finset.mem_image,
      Finset.mem_filter, (regVertEquiv n0 (regN G0)).injective.eq_iff]
    cases z with
    | vL v => simp [regRawAdj]
    | vR v => simp [regRawAdj]
    | uL w => simp [regRawAdj]
    | uR w => simp [regRawAdj, regCircAdj]
  have hdisj1 : Disjoint Sv (Sc ∪ Sm) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Sv, Sc, Sm, Finset.mem_union, Finset.mem_image] at h1 h2
    rcases h1 with ⟨v, _, rfl⟩
    rcases h2 with ⟨w, _, h⟩ | ⟨w, _, h⟩ <;> (have := (regVertEquiv n0 (regN G0)).injective h; cases this)
  have hdisj2 : Disjoint Sc Sm := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Sc, Sm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨w₁, hw₁, rfl⟩
    rcases h2 with ⟨w₂, hw₂, h⟩
    have hw : w₂ = w₁ := by have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
    subst hw
    have heq : (w₂.val + regN G0 - u.val) % regN G0 = 0 := by
      rw [hw₂.1, show w₂.val + regN G0 - w₂.val = regN G0 by omega, Nat.mod_self]
    omega
  have hinjV : Function.Injective (fun v : Fin n0 => regVertEquiv n0 (regN G0) (.vL v)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hinjU : Function.Injective (fun w : Fin (regN G0) => regVertEquiv n0 (regN G0) (.uR w)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hSc : Sc.card = G0.maxDeg - 1 := by
    rw [Finset.card_image_of_injective _ hinjU, card_circ_out G0 hΔ u]
  rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hSc]
  by_cases hlt : u.val < regN0 G0
  · obtain ⟨v, hv⟩ := (regOwner_isSome_iff G0 u.val).mpr hlt
    have hSv : Sv.card = 1 := by
      rw [Finset.card_image_of_injective _ hinjV]
      have hfilt : Finset.univ.filter (fun v' : Fin n0 => regOwner G0 u.val = some v') = {v} := by
        ext v'; simp [hv, eq_comm]
      rw [hfilt]; simp
    have hSm : Sm.card = 0 := by
      rw [Finset.card_image_of_injective _ hinjU]
      have hfilt : Finset.univ.filter (fun w : Fin (regN G0) => u.val = w.val ∧ regN0 G0 ≤ u.val) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hfilt]; simp
    rw [hSv, hSm]; omega
  · have hSv : Sv.card = 0 := by
      rw [Finset.card_image_of_injective _ hinjV]
      have hfilt : Finset.univ.filter (fun v' : Fin n0 => regOwner G0 u.val = some v') = ∅ := by
        ext v'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact hlt ((regOwner_isSome_iff G0 u.val).mp ⟨v', h⟩)
      rw [hfilt]; simp
    have hSm : Sm.card = 1 := by
      rw [Finset.card_image_of_injective _ hinjU]
      have hfilt : Finset.univ.filter (fun w : Fin (regN G0) => u.val = w.val ∧ regN0 G0 ≤ u.val) = {u} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext h.1.symm
        · rintro rfl; exact ⟨rfl, by omega⟩
      rw [hfilt]; simp
    rw [hSv, hSm]; omega

lemma regGadget_deg_uR (hΔ : 1 ≤ G0.maxDeg) (w : Fin (regN G0)) :
    (regGadgetGraph G0).deg (regVertEquiv n0 (regN G0) (.uR w)) = G0.maxDeg := by
  unfold Graph.deg
  let Sv := (Finset.univ.filter (fun v : Fin n0 => regOwner G0 w.val = some v)).image
    (fun v => regVertEquiv n0 (regN G0) (.vR v))
  let Sc := (Finset.univ.filter (fun u : Fin (regN G0) =>
      let diff := (w.val + regN G0 - u.val) % regN G0
      1 ≤ diff ∧ diff ≤ G0.maxDeg - 1)).image
    (fun u => regVertEquiv n0 (regN G0) (.uL u))
  let Sm := (Finset.univ.filter (fun u : Fin (regN G0) => u.val = w.val ∧ regN0 G0 ≤ u.val)).image
    (fun u => regVertEquiv n0 (regN G0) (.uL u))
  have hpart :
      Finset.univ.filter (fun y => (regGadgetGraph G0).adj (regVertEquiv n0 (regN G0) (.uR w)) y = true) =
        Sv ∪ (Sc ∪ Sm) := by
    ext y
    obtain ⟨z, rfl⟩ := (regVertEquiv n0 (regN G0)).surjective y
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, regGadgetGraph_adj_equiv, Sv, Sc, Sm, Finset.mem_image,
      Finset.mem_filter, (regVertEquiv n0 (regN G0)).injective.eq_iff]
    cases z with
    | vL v => simp [regRawAdj]
    | vR v => simp [regRawAdj]
    | uL u => simp [regRawAdj, regCircAdj]
    | uR u => simp [regRawAdj]
  have hdisj1 : Disjoint Sv (Sc ∪ Sm) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Sv, Sc, Sm, Finset.mem_union, Finset.mem_image] at h1 h2
    rcases h1 with ⟨v, _, rfl⟩
    rcases h2 with ⟨u, _, h⟩ | ⟨u, _, h⟩ <;> (have := (regVertEquiv n0 (regN G0)).injective h; cases this)
  have hdisj2 : Disjoint Sc Sm := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Sc, Sm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨u₁, hu₁, rfl⟩
    rcases h2 with ⟨u₂, hu₂, h⟩
    have hu : u₂ = u₁ := by have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
    subst hu
    have heq : (w.val + regN G0 - u₂.val) % regN G0 = 0 := by
      rw [← hu₂.1, show u₂.val + regN G0 - u₂.val = regN G0 by omega, Nat.mod_self]
    omega
  have hinjV : Function.Injective (fun v : Fin n0 => regVertEquiv n0 (regN G0) (.vR v)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hinjU : Function.Injective (fun u : Fin (regN G0) => regVertEquiv n0 (regN G0) (.uL u)) := by
    intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
  have hSc : Sc.card = G0.maxDeg - 1 := by
    rw [Finset.card_image_of_injective _ hinjU, card_circ_in G0 hΔ w]
  rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hSc]
  by_cases hlt : w.val < regN0 G0
  · obtain ⟨v, hv⟩ := (regOwner_isSome_iff G0 w.val).mpr hlt
    have hSv : Sv.card = 1 := by
      rw [Finset.card_image_of_injective _ hinjV]
      have hfilt : Finset.univ.filter (fun v' : Fin n0 => regOwner G0 w.val = some v') = {v} := by
        ext v'; simp [hv, eq_comm]
      rw [hfilt]; simp
    have hSm : Sm.card = 0 := by
      rw [Finset.card_image_of_injective _ hinjU]
      have hfilt : Finset.univ.filter (fun u : Fin (regN G0) => u.val = w.val ∧ regN0 G0 ≤ u.val) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hfilt]; simp
    rw [hSv, hSm]; omega
  · have hSv : Sv.card = 0 := by
      rw [Finset.card_image_of_injective _ hinjV]
      have hfilt : Finset.univ.filter (fun v' : Fin n0 => regOwner G0 w.val = some v') = ∅ := by
        ext v'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact hlt ((regOwner_isSome_iff G0 w.val).mp ⟨v', h⟩)
      rw [hfilt]; simp
    have hSm : Sm.card = 1 := by
      rw [Finset.card_image_of_injective _ hinjU]
      have hfilt : Finset.univ.filter (fun u : Fin (regN G0) => u.val = w.val ∧ regN0 G0 ≤ u.val) = {w} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext h.1
        · rintro rfl; exact ⟨rfl, by omega⟩
      rw [hfilt]; simp
    rw [hSv, hSm]; omega

lemma regGadget_regular (hΔ : 1 ≤ G0.maxDeg) :
    (regGadgetGraph G0).IsRegular G0.maxDeg := by
  intro x
  obtain ⟨z, rfl⟩ := (regVertEquiv n0 (regN G0)).surjective x
  cases z with
  | vL v => exact regGadget_deg_vL G0 v
  | vR v => exact regGadget_deg_vR G0 v
  | uL u => exact regGadget_deg_uL G0 hΔ u
  | uR w => exact regGadget_deg_uR G0 hΔ w

lemma regGadget_no_triangle_uL (u : Fin (regN G0)) (y z : RegVert n0 (regN G0))
    (hy : regRawAdj G0 (.uL u) y = true) (hz : regRawAdj G0 (.uL u) z = true) :
    regRawAdj G0 y z = false := by
  cases y with
  | vL v₁ =>
    cases z with
    | vL v₂ =>
      simp only [regRawAdj, decide_eq_true_eq] at hy hz ⊢
      have hv : v₁ = v₂ := Option.some.inj (hy.symm.trans hz)
      subst hv
      exact G0.loopless v₁
    | vR v₂ => simp [regRawAdj] at hz
    | uL u₂ => simp [regRawAdj] at hz
    | uR w₂ => simp [regRawAdj]
  | vR v₁ => simp [regRawAdj] at hy
  | uL u₁ => simp [regRawAdj] at hy
  | uR w₁ =>
    cases z with
    | vL v₂ => simp [regRawAdj]
    | vR v₂ => simp [regRawAdj] at hz
    | uL u₂ => simp [regRawAdj] at hz
    | uR w₂ => simp [regRawAdj]

lemma regGadget_no_triangle_uR (w : Fin (regN G0)) (y z : RegVert n0 (regN G0))
    (hy : regRawAdj G0 (.uR w) y = true) (hz : regRawAdj G0 (.uR w) z = true) :
    regRawAdj G0 y z = false := by
  cases y with
  | vL v₁ => simp [regRawAdj] at hy
  | vR v₁ =>
    cases z with
    | vL v₂ => simp [regRawAdj] at hz
    | vR v₂ =>
      simp only [regRawAdj, decide_eq_true_eq] at hy hz ⊢
      have hv : v₁ = v₂ := Option.some.inj (hy.symm.trans hz)
      subst hv
      exact G0.loopless v₁
    | uL u₂ => simp [regRawAdj]
    | uR w₂ => simp [regRawAdj] at hz
  | uL u₁ =>
    cases z with
    | vL v₂ => simp [regRawAdj] at hz
    | vR v₂ => simp [regRawAdj]
    | uL u₂ => simp [regRawAdj]
    | uR w₂ => simp [regRawAdj] at hz
  | uR w₁ => simp [regRawAdj] at hy

lemma regGadget_clique_proj (hn0 : 0 < n0) {k : ℕ} (hk3 : 3 ≤ k)
    {R : Finset (Fin (2 * n0 + 2 * regN G0))}
    (hcard : R.card = k) (hcl : (regGadgetGraph G0).IsClique R) :
    (R.image (regGadgetProj G0 hn0)).card = k ∧ G0.IsClique (R.image (regGadgetProj G0 hn0)) := by
  have hnoU : ∀ x ∈ R,
      (∃ v, (regVertEquiv n0 (regN G0)).symm x = .vL v) ∨
      (∃ v, (regVertEquiv n0 (regN G0)).symm x = .vR v) := by
    intro x hx
    have hcard2 : 2 ≤ (R.erase x).card := by
      have := Finset.card_erase_of_mem hx; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase x).card)
    have hcard1 : 1 ≤ ((R.erase x).erase y).card := by
      have := Finset.card_erase_of_mem hy; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((R.erase x).erase y).card)
    have hyR : y ∈ R := Finset.mem_of_mem_erase hy
    have hzR : z ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1.symm
    have hyz : y ≠ z := (Finset.mem_erase.mp hz).1.symm
    have hadj_xy := hcl x hx y hyR hxy
    have hadj_xz := hcl x hx z hzR hxz
    have hadj_yz := hcl y hyR z hzR hyz
    cases hx' : (regVertEquiv n0 (regN G0)).symm x with
    | vL v => left; exact ⟨v, rfl⟩
    | vR v => right; exact ⟨v, rfl⟩
    | uL u =>
      simp only [regGadgetGraph, hx'] at hadj_xy hadj_xz hadj_yz
      have hfalse := regGadget_no_triangle_uL G0 u _ _ hadj_xy hadj_xz
      rw [hfalse] at hadj_yz
      cases hadj_yz
    | uR w =>
      simp only [regGadgetGraph, hx'] at hadj_xy hadj_xz hadj_yz
      have hfalse := regGadget_no_triangle_uR G0 w _ _ hadj_xy hadj_xz
      rw [hfalse] at hadj_yz
      cases hadj_yz
  have hsameSide :
      (∀ x ∈ R, ∃ v, (regVertEquiv n0 (regN G0)).symm x = .vL v) ∨
      (∀ x ∈ R, ∃ v, (regVertEquiv n0 (regN G0)).symm x = .vR v) := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    rcases hnoU x₀ hx₀ with ⟨v₀, hv₀⟩ | ⟨v₀, hv₀⟩
    · left
      intro x hx
      rcases hnoU x hx with hL | ⟨v, hv⟩
      · exact hL
      · have hne : x₀ ≠ x := by
          intro heq; subst heq; rw [hv₀] at hv; cases hv
        have hadj := hcl x₀ hx₀ x hx hne
        simp only [regGadgetGraph, hv₀, hv, regRawAdj] at hadj
        cases hadj
    · right
      intro x hx
      rcases hnoU x hx with ⟨v, hv⟩ | hR
      · have hne : x₀ ≠ x := by
          intro heq; subst heq; rw [hv₀] at hv; cases hv
        have hadj := hcl x₀ hx₀ x hx hne
        simp only [regGadgetGraph, hv₀, hv, regRawAdj] at hadj
        cases hadj
      · exact hR
  have hinj : Set.InjOn (regGadgetProj G0 hn0) R := by
    intro x₁ hx₁ x₂ hx₂ heq
    rcases hsameSide with hL | hR
    · obtain ⟨v₁, hv₁⟩ := hL x₁ hx₁
      obtain ⟨v₂, hv₂⟩ := hL x₂ hx₂
      simp only [regGadgetProj, hv₁, hv₂] at heq
      subst heq
      exact (regVertEquiv n0 (regN G0)).symm.injective (hv₁.trans hv₂.symm)
    · obtain ⟨v₁, hv₁⟩ := hR x₁ hx₁
      obtain ⟨v₂, hv₂⟩ := hR x₂ hx₂
      simp only [regGadgetProj, hv₁, hv₂] at heq
      subst heq
      exact (regVertEquiv n0 (regN G0)).symm.injective (hv₁.trans hv₂.symm)
  refine ⟨by rw [Finset.card_image_of_injOn hinj, hcard], ?_⟩
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨x, hxR, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hyR, rfl⟩
  have hxy : x ≠ y := fun h => huv (congrArg _ h)
  have hadj := hcl x hxR y hyR hxy
  rcases hsameSide with hL | hR
  · obtain ⟨vx, hvx⟩ := hL x hxR
    obtain ⟨vy, hvy⟩ := hL y hyR
    simp only [regGadgetProj, hvx, hvy]
    simpa [regGadgetGraph, hvx, hvy, regRawAdj] using hadj
  · obtain ⟨vx, hvx⟩ := hR x hxR
    obtain ⟨vy, hvy⟩ := hR y hyR
    simp only [regGadgetProj, hvx, hvy]
    simpa [regGadgetGraph, hvx, hvy, regRawAdj] using hadj

lemma regGadget_hasClique_iff (hn0 : 0 < n0) {k : ℕ} (hk3 : 3 ≤ k) :
    (regGadgetGraph G0).HasClique k ↔ G0.HasClique k := by
  constructor
  · rintro ⟨R, hcard, hcl⟩
    exact ⟨R.image (regGadgetProj G0 hn0), regGadget_clique_proj G0 hn0 hk3 hcard hcl⟩
  · rintro ⟨S, hcard, hcl⟩
    have hinj : Function.Injective (fun v : Fin n0 => regVertEquiv n0 (regN G0) (.vL v)) := by
      intro a b h; have := (regVertEquiv n0 (regN G0)).injective h; cases this; rfl
    refine ⟨S.image (fun v => regVertEquiv n0 (regN G0) (.vL v)),
      by rw [Finset.card_image_of_injective _ hinj, hcard], ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, huS, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hvS, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg (fun a => regVertEquiv n0 (regN G0) (.vL a)) h)
    rw [regGadgetGraph_adj_equiv]
    exact hcl u huS v hvS huv

lemma regGadget_size_le (hn0 : 1 ≤ n0) :
    2 * n0 + 2 * regN G0 ≤ 2 * n0 ^ 2 + 2 * n0 := by
  have hΔle : G0.maxDeg ≤ n0 - 1 := G0.maxDeg_le_pred
  have hN0 : regN0 G0 ≤ n0 * (n0 - 1) := by
    unfold regN0 regDeficit
    calc
      ∑ v : Fin n0, (G0.maxDeg - G0.deg v) ≤ ∑ _ : Fin n0, G0.maxDeg :=
        Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ = n0 * G0.maxDeg := by simp
      _ ≤ n0 * (n0 - 1) := Nat.mul_le_mul_left n0 hΔle
  have hΔle2 : G0.maxDeg ≤ n0 * (n0 - 1) := by
    calc
      G0.maxDeg ≤ 1 * (n0 - 1) := by omega
      _ ≤ n0 * (n0 - 1) := Nat.mul_le_mul_right (n0 - 1) hn0
  have hN : regN G0 ≤ n0 * (n0 - 1) := max_le hN0 hΔle2
  have hmul : n0 * (n0 - 1) ≤ n0 ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left n0 (Nat.sub_le n0 1)
  omega

end RegularizeGadget

/-- A `d`-regular simple graph instance satisfying all regularity and size invariants for PBNI reduction. -/
structure RegInstance where
  n : ℕ
  d : ℕ
  k : ℕ
  G : Graph n
  hreg : G.IsRegular d
  hn4 : 4 ≤ n
  hd1 : 1 ≤ d
  hk3 : 3 ≤ k
  hkn : k ≤ n

/-- **Lemma 4 (CLIQUE `≤_p` `d`-Regular CLIQUE):**
    Explicit regularization of any CLIQUE instance `(G0, k)` into a `RegInstance`. -/
def regularize {n0 : ℕ} (G0 : Graph n0) (k : ℕ) : RegInstance :=
  if hnt : 4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg then
    if hN0 : regN0 G0 = 0 then
      { n := n0
        d := G0.maxDeg
        k := k
        G := G0
        hreg := by
          intro v
          have h0 : regDeficit G0 v = 0 := by
            have hle : regDeficit G0 v ≤ regN0 G0 :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            omega
          unfold regDeficit at h0
          have hle := G0.deg_le_maxDeg v
          omega
        hn4 := hnt.1
        hd1 := by omega
        hk3 := hnt.2.1
        hkn := hnt.2.2.1 }
    else
      { n := 2 * n0 + 2 * regN G0
        d := G0.maxDeg
        k := k
        G := regGadgetGraph G0
        hreg := regGadget_regular G0 (by omega)
        hn4 := by omega
        hd1 := by omega
        hk3 := hnt.2.1
        hkn := by omega }
  else
    if G0.HasClique k then
      { n := 4, d := 3, k := 3, G := graphK4, hreg := graphK4_regular,
        hn4 := le_rfl, hd1 := by decide, hk3 := le_rfl, hkn := by decide }
    else
      { n := 4, d := 2, k := 3, G := graphC4, hreg := graphC4_regular,
        hn4 := le_rfl, hd1 := by decide, hk3 := le_rfl, hkn := by decide }

lemma regularize_eq_of_nontrivial_zero {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
    (hnt : 4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg) (hN0 : regN0 G0 = 0) :
    ∃ hreg hn4 hd1 hk3 hkn,
      regularize G0 k =
        { n := n0, d := G0.maxDeg, k := k, G := G0,
          hreg := hreg, hn4 := hn4, hd1 := hd1, hk3 := hk3, hkn := hkn } := by
  unfold regularize
  rw [dite_eq_left_of_eq_true (eq_true hnt), dite_eq_left_of_eq_true (eq_true hN0)]
  exact ⟨_, _, _, _, _, rfl⟩

lemma regularize_eq_of_nontrivial_pos {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
    (hnt : 4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg) (hN0 : regN0 G0 ≠ 0) :
    ∃ hreg hn4 hd1 hk3 hkn,
      regularize G0 k =
        { n := 2 * n0 + 2 * regN G0, d := G0.maxDeg, k := k, G := regGadgetGraph G0,
          hreg := hreg, hn4 := hn4, hd1 := hd1, hk3 := hk3, hkn := hkn } := by
  unfold regularize
  rw [dite_eq_left_of_eq_true (eq_true hnt), dite_eq_right_of_eq_false (eq_false hN0)]
  exact ⟨_, _, _, _, _, rfl⟩

lemma regularize_eq_of_trivial_yes {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
    (hnt : ¬ (4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg)) (hcl : G0.HasClique k) :
    ∃ hreg hn4 hd1 hk3 hkn,
      regularize G0 k =
        { n := 4, d := 3, k := 3, G := graphK4,
          hreg := hreg, hn4 := hn4, hd1 := hd1, hk3 := hk3, hkn := hkn } := by
  unfold regularize
  rw [dite_eq_right_of_eq_false (eq_false hnt), ite_eq_left_of_eq_true _ _ (eq_true hcl)]
  exact ⟨_, _, _, _, _, rfl⟩

lemma regularize_eq_of_trivial_no {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
    (hnt : ¬ (4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg)) (hcl : ¬ G0.HasClique k) :
    ∃ hreg hn4 hd1 hk3 hkn,
      regularize G0 k =
        { n := 4, d := 2, k := 3, G := graphC4,
          hreg := hreg, hn4 := hn4, hd1 := hd1, hk3 := hk3, hkn := hkn } := by
  unfold regularize
  rw [dite_eq_right_of_eq_false (eq_false hnt), ite_eq_right_of_eq_false _ _ (eq_false hcl)]
  exact ⟨_, _, _, _, _, rfl⟩

theorem lemma4_regularize_size {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
    (regularize G0 k).n ≤ max 4 (2 * n0 ^ 2 + 2 * n0) := by
  by_cases hnt : 4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg
  · by_cases hN0 : regN0 G0 = 0
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_nontrivial_zero G0 k hnt hN0
      rw [heq]
      dsimp only
      exact le_trans (by omega : n0 ≤ 2 * n0 ^ 2 + 2 * n0) (le_max_right _ _)
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_nontrivial_pos G0 k hnt hN0
      rw [heq]
      dsimp only
      exact le_trans (regGadget_size_le G0 (by omega)) (le_max_right _ _)
  · by_cases hcl : G0.HasClique k
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_trivial_yes G0 k hnt hcl
      rw [heq]; exact le_max_left _ _
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_trivial_no G0 k hnt hcl
      rw [heq]; exact le_max_left _ _

theorem lemma4_regularize_hasClique_iff {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
    (regularize G0 k).G.HasClique (regularize G0 k).k ↔ G0.HasClique k := by
  by_cases hnt : 4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg
  · by_cases hN0 : regN0 G0 = 0
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_nontrivial_zero G0 k hnt hN0
      rw [heq]
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_nontrivial_pos G0 k hnt hN0
      rw [heq]
      exact regGadget_hasClique_iff G0 (by omega) hnt.2.1
  · by_cases hcl : G0.HasClique k
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_trivial_yes G0 k hnt hcl
      rw [heq]
      exact ⟨fun _ => hcl, fun _ => graphK4_hasClique3⟩
    · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_trivial_no G0 k hnt hcl
      rw [heq]
      exact ⟨fun h => absurd h graphC4_noClique3, fun h => absurd h hcl⟩

theorem lemma4_regularize_nontrivial_proj {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
    (hnt : 4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg) :
    (regularize G0 k).k = k ∧
    ∃ proj : Fin (regularize G0 k).n → Fin n0,
      ∀ R : Finset (Fin (regularize G0 k).n),
        R.card = (regularize G0 k).k → (regularize G0 k).G.IsClique R →
        (R.image proj).card = k ∧ G0.IsClique (R.image proj) := by
  by_cases hN0 : regN0 G0 = 0
  · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_nontrivial_zero G0 k hnt hN0
    generalize hR : regularize G0 k = R at heq ⊢
    subst heq
    refine ⟨rfl, id, fun S hcard hcl => ?_⟩
    simpa using ⟨hcard, hcl⟩
  · obtain ⟨_, _, _, _, _, heq⟩ := regularize_eq_of_nontrivial_pos G0 k hnt hN0
    generalize hR : regularize G0 k = R at heq ⊢
    subst heq
    refine ⟨rfl, regGadgetProj G0 (by omega), fun S hcard hcl => ?_⟩
    exact regGadget_clique_proj G0 (by omega) hnt.2.1 hcard hcl

/-! ## Section 4: Explicit Rational PBNI Reduction Construction and Lemmas 5–8 -/

/-- Pairing equivalence splitting `Fin (2 * m)` into mirrored halves `(t, 2m - 1 - t)`. -/
def mirrorPairEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | .inl t => ⟨t.val, by omega⟩
    | .inr t => ⟨2 * m - 1 - t.val, by omega⟩
  invFun r :=
    if h : r.val < m then .inl ⟨r.val, h⟩
    else .inr ⟨2 * m - 1 - r.val, by omega⟩
  left_inv x := by
    cases x with
    | inl t => simp [t.isLt]
    | inr t =>
      have h : ¬ (2 * m - 1 - t.val < m) := by omega
      simp only [h, ↓reduceDIte, Sum.inr.injEq]
      apply Fin.ext; dsimp; omega
  right_inv r := by
    by_cases h : r.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp; omega

lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℚ) :
    ∑ r : Fin (2 * m), f r =
      ∑ t : Fin m, (f ⟨t.val, by omega⟩ + f ⟨2 * m - 1 - t.val, by omega⟩) := by
  rw [← Equiv.sum_comp (mirrorPairEquiv m), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

namespace RegInstance

variable (cfg : RegInstance)

def M : ℕ := cfg.G.edges.card

lemma two_mul_M : 2 * cfg.M = cfg.n * cfg.d := by
  unfold M
  rw [cfg.G.two_mul_card_edges_eq_sum_deg]
  have hsum : ∑ v : Fin cfg.n, cfg.G.deg v = ∑ _ : Fin cfg.n, cfg.d :=
    Finset.sum_congr rfl (fun v _ => cfg.hreg v)
  rw [hsum]
  simp

lemma M_ge_two : 2 ≤ cfg.M := by
  have h1 := cfg.two_mul_M
  have h2 := cfg.hn4
  have h3 := cfg.hd1
  have hmul : 4 * 1 ≤ cfg.n * cfg.d := Nat.mul_le_mul h2 h3
  omega

lemma two_mul_d_le_M : 2 * cfg.d ≤ cfg.M := by
  have h1 := cfg.two_mul_M
  have h2 := cfg.hn4
  have hmul : 4 * cfg.d ≤ cfg.n * cfg.d := Nat.mul_le_mul_right cfg.d h2
  omega

lemma d_le_n : cfg.d ≤ cfg.n - 1 := by
  have hv : Fin cfg.n := ⟨0, by have := cfg.hn4; omega⟩
  have hreg := cfg.hreg hv
  have hle := cfg.G.deg_le_pred hv
  omega

lemma two_mul_M_le_sq : 2 * cfg.M ≤ cfg.n ^ 2 := by
  rw [cfg.two_mul_M, sq]
  exact Nat.mul_le_mul_left cfg.n (le_trans cfg.d_le_n (Nat.sub_le _ _))

/-- Enumeration of undirected edges of `cfg.G`. -/
noncomputable def edgeEquiv : Fin cfg.M ≃ {e // e ∈ cfg.G.edges} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe cfg.G.edges)).symm

noncomputable def edgeAt (t : Fin cfg.M) : Fin cfg.n × Fin cfg.n :=
  (cfg.edgeEquiv t).1

/-- Mirrored edge sequence `e(r)` for `r ∈ {0, ..., 2M - 1}`. -/
noncomputable def eMir (r : Fin (2 * cfg.M)) : Fin cfg.n × Fin cfg.n :=
  if h : r.val < cfg.M then cfg.edgeAt ⟨r.val, h⟩
  else cfg.edgeAt ⟨2 * cfg.M - 1 - r.val, by omega⟩

lemma eMir_fst (t : Fin cfg.M) :
    cfg.eMir ⟨t.val, by omega⟩ = cfg.edgeAt t := by
  unfold eMir
  simp [t.isLt]

lemma eMir_snd (t : Fin cfg.M) :
    cfg.eMir ⟨2 * cfg.M - 1 - t.val, by omega⟩ = cfg.edgeAt t := by
  unfold eMir
  have h : ¬ (2 * cfg.M - 1 - t.val < cfg.M) := by omega
  simp only [h, ↓reduceDIte]
  congr 1
  apply Fin.ext; dsimp; omega

noncomputable def inc (j : Fin cfg.n) (r : Fin (2 * cfg.M)) : ℕ :=
  if j = (cfg.eMir r).1 ∨ j = (cfg.eMir r).2 then 1 else 0

noncomputable def wNat (j : Fin cfg.n) (r : Fin (2 * cfg.M)) : ℕ :=
  2 * (r.val + 1) + cfg.inc j r

noncomputable def w (j : Fin cfg.n) (r : Fin (2 * cfg.M)) : ℚ :=
  (cfg.wNat j r : ℚ)

lemma sum_edgeAt_inc (j : Fin cfg.n) :
    ∑ t : Fin cfg.M, (if j = (cfg.edgeAt t).1 ∨ j = (cfg.edgeAt t).2 then (1 : ℚ) else 0) =
      (cfg.d : ℚ) := by
  have h1 :
      ∑ t : Fin cfg.M, (if j = (cfg.edgeAt t).1 ∨ j = (cfg.edgeAt t).2 then (1 : ℚ) else 0) =
        ∑ e : {e // e ∈ cfg.G.edges}, (if j = e.1.1 ∨ j = e.1.2 then (1 : ℚ) else 0) :=
    Equiv.sum_comp cfg.edgeEquiv (fun e : {e // e ∈ cfg.G.edges} =>
      if j = e.1.1 ∨ j = e.1.2 then (1 : ℚ) else 0)
  rw [h1, Finset.sum_coe_sort cfg.G.edges
    (fun e => if j = e.1 ∨ j = e.2 then (1 : ℚ) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [cfg.G.card_incident_edges_eq_deg j, cfg.hreg j]

lemma sum_edgeAt_pair {i j : Fin cfg.n} (hij : i ≠ j) :
    ∑ t : Fin cfg.M,
        (if i = (cfg.edgeAt t).1 ∨ i = (cfg.edgeAt t).2 then (1 : ℚ) else 0) *
        (if j = (cfg.edgeAt t).1 ∨ j = (cfg.edgeAt t).2 then (1 : ℚ) else 0) =
      if cfg.G.adj i j = true then 1 else 0 := by
  have h1 :
      ∑ t : Fin cfg.M,
          (if i = (cfg.edgeAt t).1 ∨ i = (cfg.edgeAt t).2 then (1 : ℚ) else 0) *
          (if j = (cfg.edgeAt t).1 ∨ j = (cfg.edgeAt t).2 then (1 : ℚ) else 0) =
        ∑ e : {e // e ∈ cfg.G.edges},
          (if i = e.1.1 ∨ i = e.1.2 then (1 : ℚ) else 0) *
          (if j = e.1.1 ∨ j = e.1.2 then (1 : ℚ) else 0) :=
    Equiv.sum_comp cfg.edgeEquiv (fun e : {e // e ∈ cfg.G.edges} =>
      (if i = e.1.1 ∨ i = e.1.2 then (1 : ℚ) else 0) *
      (if j = e.1.1 ∨ j = e.1.2 then (1 : ℚ) else 0))
  rw [h1, Finset.sum_coe_sort cfg.G.edges
    (fun e => (if i = e.1 ∨ i = e.2 then (1 : ℚ) else 0) *
      (if j = e.1 ∨ j = e.2 then (1 : ℚ) else 0))]
  have hite : ∀ e : Fin cfg.n × Fin cfg.n,
      (if i = e.1 ∨ i = e.2 then (1 : ℚ) else 0) *
      (if j = e.1 ∨ j = e.2 then (1 : ℚ) else 0) =
      if (i = e.1 ∨ i = e.2) ∧ (j = e.1 ∨ j = e.2) then 1 else 0 := by
    intro e; split_ifs <;> simp_all
  simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rw [cfg.G.card_edges_containing_pair hij]
  split_ifs <;> simp

lemma sum_inc_eq_two_mul_d (j : Fin cfg.n) :
    ∑ r : Fin (2 * cfg.M), (cfg.inc j r : ℚ) = 2 * cfg.d := by
  rw [sum_fin_two_mul]
  have hterm : ∀ t : Fin cfg.M,
      (cfg.inc j ⟨t.val, by omega⟩ : ℚ) + (cfg.inc j ⟨2 * cfg.M - 1 - t.val, by omega⟩ : ℚ) =
        2 * (if j = (cfg.edgeAt t).1 ∨ j = (cfg.edgeAt t).2 then (1 : ℚ) else 0) := by
    intro t
    unfold inc
    rw [cfg.eMir_fst t, cfg.eMir_snd t]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, cfg.sum_edgeAt_inc j]

lemma sum_row_mul_inc (j : Fin cfg.n) :
    ∑ r : Fin (2 * cfg.M), ((r.val : ℚ) + 1) * (cfg.inc j r : ℚ) =
      (cfg.d : ℚ) * (2 * cfg.M + 1) := by
  rw [sum_fin_two_mul]
  have hterm : ∀ t : Fin cfg.M,
      (((t.val : ℚ) + 1) * (cfg.inc j ⟨t.val, by omega⟩ : ℚ) +
        (((2 * cfg.M - 1 - t.val : ℕ) : ℚ) + 1) *
          (cfg.inc j ⟨2 * cfg.M - 1 - t.val, by omega⟩ : ℚ)) =
        (2 * cfg.M + 1 : ℚ) *
          (if j = (cfg.edgeAt t).1 ∨ j = (cfg.edgeAt t).2 then (1 : ℚ) else 0) := by
    intro t
    unfold inc
    rw [cfg.eMir_fst t, cfg.eMir_snd t]
    have hsub : ((2 * cfg.M - 1 - t.val : ℕ) : ℚ) = 2 * cfg.M - 1 - t.val := by
      have hle : 1 + t.val ≤ 2 * cfg.M := by omega
      have hnat : (2 * cfg.M - 1 - t.val) + (1 + t.val) = 2 * cfg.M := by omega
      have hq : ((2 * cfg.M - 1 - t.val : ℕ) : ℚ) + (1 + (t.val : ℚ)) = 2 * (cfg.M : ℚ) := by
        exact_mod_cast hnat
      linarith
    rw [hsub]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, cfg.sum_edgeAt_inc j]
  ring

lemma sum_inc_mul_inc {i j : Fin cfg.n} (hij : i ≠ j) :
    ∑ r : Fin (2 * cfg.M), (cfg.inc i r : ℚ) * (cfg.inc j r : ℚ) =
      if cfg.G.adj i j = true then 2 else 0 := by
  rw [sum_fin_two_mul]
  have hterm : ∀ t : Fin cfg.M,
      (cfg.inc i ⟨t.val, by omega⟩ : ℚ) * (cfg.inc j ⟨t.val, by omega⟩ : ℚ) +
      (cfg.inc i ⟨2 * cfg.M - 1 - t.val, by omega⟩ : ℚ) *
        (cfg.inc j ⟨2 * cfg.M - 1 - t.val, by omega⟩ : ℚ) =
        2 * ((if i = (cfg.edgeAt t).1 ∨ i = (cfg.edgeAt t).2 then (1 : ℚ) else 0) *
             (if j = (cfg.edgeAt t).1 ∨ j = (cfg.edgeAt t).2 then (1 : ℚ) else 0)) := by
    intro t
    unfold inc
    rw [cfg.eMir_fst t, cfg.eMir_snd t]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, cfg.sum_edgeAt_pair hij]
  split_ifs <;> ring

/-! ### Construction Parameters -/

def wTopNat : ℕ := 4 * cfg.M + 2
def wTop : ℚ := cfg.wTopNat
def yNat : ℕ := 6 * cfg.M + 4
def y : ℚ := cfg.yNat
def LposNat : ℕ := 4 * cfg.M ^ 2 + 6 * cfg.M + 2 * cfg.d + 2
def Lpos : ℚ := cfg.LposNat
def C1 : ℚ := (4 : ℚ) / 3 * cfg.M * (2 * cfg.M + 1) * (4 * cfg.M + 1)
def C2 : ℚ := 4 * cfg.d * (2 * cfg.M + 1)
def Qpos : ℚ := cfg.C1 + cfg.C2 + cfg.wTop ^ 2
def DdeltaNat : ℕ := (2 * cfg.M + 1) * cfg.yNat ^ 3 * cfg.n ^ 3
def Ddelta : ℚ := cfg.DdeltaNat
def delta : ℚ := 1 / cfg.Ddelta
def A : ℚ :=
  (cfg.Lpos + cfg.delta * cfg.Qpos * ((cfg.k : ℚ) - 1 / 2)) /
    (cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2))
def alpha2 : ℚ := cfg.A * cfg.y ^ 2 - cfg.Qpos
def lamNat : ℕ := 2 * cfg.M + 2
def lam : ℚ := cfg.lamNat
def m1Nat : ℕ := 4 * cfg.M + 6
def m1 : ℚ := cfg.m1Nat
def sigmaNat : ℕ := 6 * cfg.M + 7
def sigma : ℚ := cfg.sigmaNat
def BNat : ℕ := 12 * cfg.M + 11
def B : ℚ := cfg.BNat
def HNat : ℕ := 20 * cfg.M + 20
def H : ℚ := cfg.HNat
def T : ℚ := cfg.m1 - cfg.A - 1
def d0 : ℚ := 1 / (1 + cfg.delta * cfg.y)
def Dall : ℚ := cfg.d0 ^ cfg.n

lemma M_rat_ge_two : (2 : ℚ) ≤ cfg.M := by exact_mod_cast cfg.M_ge_two
lemma n_rat_ge_four : (4 : ℚ) ≤ cfg.n := by exact_mod_cast cfg.hn4
lemma d_rat_ge_one : (1 : ℚ) ≤ cfg.d := by exact_mod_cast cfg.hd1
lemma k_rat_ge_three : (3 : ℚ) ≤ cfg.k := by exact_mod_cast cfg.hk3
lemma k_rat_le_n : (cfg.k : ℚ) ≤ cfg.n := by exact_mod_cast cfg.hkn
lemma two_d_rat_le_M : 2 * (cfg.d : ℚ) ≤ cfg.M := by exact_mod_cast cfg.two_mul_d_le_M

lemma y_eq : cfg.y = 6 * cfg.M + 4 := by unfold y yNat; push_cast; ring
lemma wTop_eq : cfg.wTop = 4 * cfg.M + 2 := by unfold wTop wTopNat; push_cast; ring
lemma Lpos_eq : cfg.Lpos = 4 * (cfg.M : ℚ) ^ 2 + 6 * cfg.M + 2 * cfg.d + 2 := by
  unfold Lpos LposNat; push_cast; ring
lemma Ddelta_eq : cfg.Ddelta = (2 * cfg.M + 1) * cfg.y ^ 3 * (cfg.n : ℚ) ^ 3 := by
  unfold Ddelta DdeltaNat y; push_cast; ring
lemma lam_eq : cfg.lam = 2 * cfg.M + 2 := by unfold lam lamNat; push_cast; ring
lemma m1_eq : cfg.m1 = 4 * cfg.M + 6 := by unfold m1 m1Nat; push_cast; ring
lemma sigma_eq : cfg.sigma = 6 * cfg.M + 7 := by unfold sigma sigmaNat; push_cast; ring
lemma B_eq : cfg.B = 12 * cfg.M + 11 := by unfold B BNat; push_cast; ring
lemma H_eq : cfg.H = 20 * cfg.M + 20 := by unfold H HNat; push_cast; ring

lemma y_pos : 0 < cfg.y := by rw [cfg.y_eq]; linarith [cfg.M_rat_ge_two]
lemma Ddelta_pos : 0 < cfg.Ddelta := by
  rw [cfg.Ddelta_eq]
  have hM := cfg.M_rat_ge_two
  have hy := cfg.y_pos
  have hn := cfg.n_rat_ge_four
  positivity
lemma delta_pos : 0 < cfg.delta := by unfold delta; exact one_div_pos.mpr cfg.Ddelta_pos
lemma Qpos_pos : 0 < cfg.Qpos := by
  unfold Qpos C1 C2
  have hM := cfg.M_rat_ge_two
  have hd := cfg.d_rat_ge_one
  rw [cfg.wTop_eq]
  nlinarith
lemma Lpos_pos : 0 < cfg.Lpos := by
  rw [cfg.Lpos_eq]; have := cfg.M_rat_ge_two; have := cfg.d_rat_ge_one; nlinarith

lemma Qpos_nat : ∃ q : ℕ, cfg.Qpos = (q : ℚ) := by
  have h3 : 3 ∣ cfg.M * (2 * cfg.M + 1) * (4 * cfg.M + 1) := by
    have hmod := Nat.mod_lt cfg.M (by decide : 0 < 3)
    rcases (show cfg.M % 3 = 0 ∨ cfg.M % 3 = 1 ∨ cfg.M % 3 = 2 by omega) with h | h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  rcases h3 with ⟨t, ht⟩
  refine ⟨4 * t + 4 * cfg.d * (2 * cfg.M + 1) + cfg.wTopNat ^ 2, ?_⟩
  unfold Qpos C1 C2 wTop
  have htq : (cfg.M : ℚ) * (2 * cfg.M + 1) * (4 * cfg.M + 1) = 3 * (t : ℚ) := by
    exact_mod_cast ht
  push_cast
  linarith [show (4 : ℚ) / 3 * cfg.M * (2 * cfg.M + 1) * (4 * cfg.M + 1) =
      (4 / 3) * ((cfg.M : ℚ) * (2 * cfg.M + 1) * (4 * cfg.M + 1)) by ring]

/-- **Lemma 5 (Parameter Inequalities):** -/
lemma lemma5_1 : 13 * (cfg.M : ℚ) ^ 3 < cfg.y * cfg.Lpos - cfg.Qpos := by
  unfold Qpos C1 C2
  rw [cfg.y_eq, cfg.Lpos_eq, cfg.wTop_eq]
  have hM := cfg.M_rat_ge_two
  have hd := cfg.d_rat_ge_one
  have hexp :
      (6 * (cfg.M : ℚ) + 4) * (4 * (cfg.M : ℚ) ^ 2 + 6 * cfg.M + 2 * cfg.d + 2) -
        ((4 : ℚ) / 3 * cfg.M * (2 * cfg.M + 1) * (4 * cfg.M + 1) +
          4 * cfg.d * (2 * cfg.M + 1) + (4 * cfg.M + 2) ^ 2) =
        (40 : ℚ) / 3 * cfg.M ^ 3 + 28 * cfg.M ^ 2 + ((56 : ℚ) / 3 + 4 * cfg.d) * cfg.M +
          4 * cfg.d + 4 := by ring
  rw [hexp]
  nlinarith [sq_nonneg (cfg.M : ℚ)]

lemma one_add_delta_y_pos : 0 < 1 + cfg.delta * cfg.y := by
  have h := mul_pos cfg.delta_pos cfg.y_pos; linarith

lemma lemma5_2 : cfg.delta * cfg.y * cfg.n ≤ 1 / 20480 := by
  unfold delta
  rw [cfg.Ddelta_eq]
  have hM := cfg.M_rat_ge_two
  have hy : (16 : ℚ) ≤ cfg.y := by rw [cfg.y_eq]; linarith
  have hn := cfg.n_rat_ge_four
  have hpos : (0 : ℚ) < (2 * cfg.M + 1) * cfg.y ^ 2 * (cfg.n : ℚ) ^ 2 := by positivity
  have hy2 : (256 : ℚ) ≤ cfg.y ^ 2 := by nlinarith
  have hn2 : (16 : ℚ) ≤ (cfg.n : ℚ) ^ 2 := by nlinarith
  have hyn2 : (4096 : ℚ) ≤ cfg.y ^ 2 * (cfg.n : ℚ) ^ 2 := by nlinarith
  have hge : (20480 : ℚ) ≤ (2 * cfg.M + 1) * cfg.y ^ 2 * (cfg.n : ℚ) ^ 2 := by nlinarith
  have hsimp :
      1 / ((2 * (cfg.M : ℚ) + 1) * cfg.y ^ 3 * (cfg.n : ℚ) ^ 3) * cfg.y * cfg.n =
        1 / ((2 * (cfg.M : ℚ) + 1) * cfg.y ^ 2 * (cfg.n : ℚ) ^ 2) := by
    have hyne : cfg.y ≠ 0 := ne_of_gt cfg.y_pos
    have hnne : (cfg.n : ℚ) ≠ 0 := by linarith
    have hmne : (2 * (cfg.M : ℚ) + 1) ≠ 0 := by linarith
    field_simp [hyne, hnne, hmne]
  rw [hsimp, div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 20480)]
  linarith

lemma delta_y_n_lt_half : cfg.delta * cfg.y * cfg.n < 1 / 2 :=
  lt_of_le_of_lt cfg.lemma5_2 (by norm_num)

lemma A_denom_pos : 0 < cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2) := by
  have hy := cfg.y_pos
  have h1 : 0 < cfg.delta * cfg.y ^ 2 := mul_pos cfg.delta_pos (pow_pos hy 2)
  have hk := cfg.k_rat_ge_three
  nlinarith

lemma lemma5_3 :
    0 < cfg.Qpos / cfg.y ^ 2 ∧
    cfg.Qpos / cfg.y ^ 2 < cfg.A ∧
    cfg.A < cfg.Lpos / cfg.y ∧
    cfg.Lpos / cfg.y ≤ cfg.M ∧
    (cfg.M : ℚ) < 2 * cfg.M + 1 := by
  have hM := cfg.M_rat_ge_two
  have hy := cfg.y_pos
  have hδ := cfg.delta_pos
  have hk := cfg.k_rat_ge_three
  have hQ := cfg.Qpos_pos
  have h51 := cfg.lemma5_1
  have hden := cfg.A_denom_pos
  have hM3 : (0 : ℚ) < (cfg.M : ℚ) ^ 3 := by positivity
  have hdiff : 0 < cfg.y * cfg.Lpos - cfg.Qpos := by linarith
  have h1 : 0 < cfg.Qpos / cfg.y ^ 2 := div_pos hQ (pow_pos hy 2)
  have h2 : cfg.Qpos / cfg.y ^ 2 < cfg.A := by
    unfold A
    rw [div_lt_div_iff₀ (pow_pos hy 2) hden]
    have hprod : 0 < cfg.y * (cfg.y * cfg.Lpos - cfg.Qpos) := mul_pos hy hdiff
    linarith
  have h3 : cfg.A < cfg.Lpos / cfg.y := by
    unfold A
    rw [div_lt_div_iff₀ hden hy]
    have hfactor : 0 < cfg.delta * ((cfg.k : ℚ) - 1 / 2) := mul_pos hδ (by linarith)
    have hprod : 0 < cfg.delta * ((cfg.k : ℚ) - 1 / 2) * (cfg.y * cfg.Lpos - cfg.Qpos) * cfg.y :=
      mul_pos (mul_pos hfactor hdiff) hy
    have hident :
        cfg.Lpos * (cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2)) -
          (cfg.Lpos + cfg.delta * cfg.Qpos * ((cfg.k : ℚ) - 1 / 2)) * cfg.y =
        cfg.delta * ((cfg.k : ℚ) - 1 / 2) * (cfg.y * cfg.Lpos - cfg.Qpos) * cfg.y := by ring
    linarith
  have h4 : cfg.Lpos / cfg.y ≤ cfg.M := by
    rw [div_le_iff₀ hy, cfg.y_eq, cfg.Lpos_eq]
    have h2d := cfg.two_d_rat_le_M
    nlinarith
  exact ⟨h1, h2, h3, h4, by linarith⟩

lemma A_key_identity :
    -cfg.A * cfg.y + cfg.Lpos = cfg.delta * cfg.alpha2 * ((cfg.k : ℚ) - 1 / 2) := by
  have hden : cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2) ≠ 0 := ne_of_gt cfg.A_denom_pos
  have hA : cfg.A * (cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2)) =
      cfg.Lpos + cfg.delta * cfg.Qpos * ((cfg.k : ℚ) - 1 / 2) := by
    unfold A; exact div_mul_cancel₀ _ hden
  unfold alpha2
  have h1 : (-cfg.A * cfg.y + cfg.Lpos) - cfg.delta * (cfg.A * cfg.y ^ 2 - cfg.Qpos) * ((cfg.k : ℚ) - 1 / 2) =
      (cfg.Lpos + cfg.delta * cfg.Qpos * ((cfg.k : ℚ) - 1 / 2)) -
        cfg.A * (cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2)) := by ring
  linarith

lemma lemma5_4 : 8 * (cfg.M : ℚ) ^ 3 < cfg.alpha2 := by
  have hdy : 0 < cfg.delta * cfg.y := mul_pos cfg.delta_pos cfg.y_pos
  have hden_pos : 0 < 1 + cfg.delta * cfg.y * ((cfg.k : ℚ) - 1 / 2) := by
    have hk := cfg.k_rat_ge_three; nlinarith
  have hden_lt : 1 + cfg.delta * cfg.y * ((cfg.k : ℚ) - 1 / 2) < 3 / 2 := by
    have h1 := cfg.delta_y_n_lt_half
    have hkn := cfg.k_rat_le_n
    nlinarith
  have hden1 : cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2) ≠ 0 := ne_of_gt cfg.A_denom_pos
  have hA : cfg.A * (cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2)) =
      cfg.Lpos + cfg.delta * cfg.Qpos * ((cfg.k : ℚ) - 1 / 2) := by
    unfold A; exact div_mul_cancel₀ _ hden1
  have hal_mul : cfg.alpha2 * (1 + cfg.delta * cfg.y * ((cfg.k : ℚ) - 1 / 2)) =
      cfg.y * cfg.Lpos - cfg.Qpos := by
    unfold alpha2
    have h1 : (cfg.A * cfg.y ^ 2 - cfg.Qpos) * (1 + cfg.delta * cfg.y * ((cfg.k : ℚ) - 1 / 2)) -
        (cfg.y * cfg.Lpos - cfg.Qpos) =
        cfg.y * (cfg.A * (cfg.y + cfg.delta * cfg.y ^ 2 * ((cfg.k : ℚ) - 1 / 2)) -
          (cfg.Lpos + cfg.delta * cfg.Qpos * ((cfg.k : ℚ) - 1 / 2))) := by ring
    rw [sub_eq_zero.mpr hA, mul_zero] at h1
    linarith
  have h51 := cfg.lemma5_1
  have hM3 : (0 : ℚ) < (cfg.M : ℚ) ^ 3 := by
    have := cfg.M_rat_ge_two; positivity
  nlinarith

lemma T_bounds : 3 * (cfg.M : ℚ) + 5 < cfg.T ∧ cfg.T < 4 * cfg.M + 5 ∧ cfg.T < cfg.m1 := by
  unfold T
  rw [cfg.m1_eq]
  have h53 := cfg.lemma5_3
  have hApos : 0 < cfg.A := lt_trans h53.1 h53.2.1
  have hAltM : cfg.A < cfg.M := lt_of_lt_of_le h53.2.2.1 h53.2.2.2.1
  refine ⟨by linarith, by linarith, by linarith⟩

lemma sigmaBackup_gt_B : cfg.B < cfg.H - cfg.T := by
  rw [cfg.B_eq, cfg.H_eq]
  have hT := cfg.T_bounds
  have hM := cfg.M_rat_ge_two
  linarith

lemma m1_lt_sigma : cfg.m1 < cfg.sigma := by
  rw [cfg.m1_eq, cfg.sigma_eq]; linarith [cfg.M_rat_ge_two]

lemma sigma_lt_B : cfg.sigma < cfg.B := by
  rw [cfg.sigma_eq, cfg.B_eq]; linarith [cfg.M_rat_ge_two]

/-! ### Explicit Rational Boxes and Instance -/

/-- Monotone weight sequence `0, w_{j,1}, ..., w_{j,2M}, w_top, y` indexed by `s ∈ {0, ..., 2M+2}`. -/
noncomputable def wSeqNat (j : Fin cfg.n) (s : ℕ) : ℕ :=
  if h0 : s = 0 then 0
  else if h : s ≤ 2 * cfg.M then cfg.wNat j ⟨s - 1, by have := cfg.M_ge_two; omega⟩
  else if s = 2 * cfg.M + 1 then cfg.wTopNat
  else cfg.yNat

noncomputable def wSeq (j : Fin cfg.n) (s : ℕ) : ℚ := (cfg.wSeqNat j s : ℚ)

lemma wSeqNat_strictMono (j : Fin cfg.n) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * cfg.M + 2) :
    cfg.wSeqNat j (s - 1) < cfg.wSeqNat j s := by
  have hM := cfg.M_ge_two
  by_cases h1 : s = 1
  · subst h1
    unfold wSeqNat
    have hle : 1 ≤ 2 * cfg.M := by omega
    simp only [Nat.sub_self, one_ne_zero, hle, ↓reduceDIte]
    unfold wNat
    dsimp only
    omega
  · by_cases h2 : s ≤ 2 * cfg.M
    · unfold wSeqNat
      have hs0 : s ≠ 0 := by omega
      have hsp0 : s - 1 ≠ 0 := by omega
      have hsp : s - 1 ≤ 2 * cfg.M := by omega
      simp only [hsp0, hsp, ↓reduceDIte, hs0, h2]
      unfold wNat inc
      split_ifs <;> dsimp only <;> omega
    · by_cases h3 : s = 2 * cfg.M + 1
      · subst h3
        unfold wSeqNat
        have hsp0 : 2 * cfg.M + 1 - 1 ≠ 0 := by omega
        have hsp : 2 * cfg.M + 1 - 1 ≤ 2 * cfg.M := by omega
        have hnot : ¬ (2 * cfg.M + 1 ≤ 2 * cfg.M) := by omega
        simp only [hsp0, hsp, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hnot,
          ↓reduceIte]
        unfold wNat inc wTopNat
        split_ifs <;> dsimp only <;> omega
      · have hs_eq : s = 2 * cfg.M + 2 := by omega
        subst hs_eq
        have hL : cfg.wSeqNat j (2 * cfg.M + 2 - 1) = cfg.wTopNat := by
          rw [show 2 * cfg.M + 2 - 1 = 2 * cfg.M + 1 by omega]
          unfold wSeqNat
          have hnot : ¬ (2 * cfg.M + 1 ≤ 2 * cfg.M) := by omega
          simp [hnot]
        have hR : cfg.wSeqNat j (2 * cfg.M + 2) = cfg.yNat := by
          unfold wSeqNat
          have hnot : ¬ (2 * cfg.M + 2 ≤ 2 * cfg.M) := by omega
          simp [hnot]
        rw [hL, hR]
        unfold wTopNat yNat
        omega

lemma wSeqNat_le_yNat (j : Fin cfg.n) (s : ℕ) : cfg.wSeqNat j s ≤ cfg.yNat := by
  unfold wSeqNat
  split_ifs with h1 h2 h3
  · omega
  · unfold wNat inc yNat; split_ifs <;> dsimp only <;> omega
  · unfold wTopNat yNat; omega
  · exact le_rfl

/-- Prize values `0, m_1, ..., m_{2M+1}, B` indexed by `s ∈ {0, ..., 2M + 2}`. -/
def prizeAtNat (s : ℕ) : ℕ :=
  if s = 0 then 0
  else if s ≤ 2 * cfg.M + 1 then cfg.m1Nat + (s - 1)
  else cfg.BNat

def prizeAt (s : ℕ) : ℚ := (cfg.prizeAtNat s : ℚ)

/-- Point probabilities of vertex box `j` indexed by `s ∈ {0, ..., 2M + 2}`. -/
noncomputable def probAt (j : Fin cfg.n) (s : ℕ) : ℚ :=
  if s = 0 then cfg.d0
  else cfg.delta * (cfg.wSeq j s - cfg.wSeq j (s - 1)) * cfg.d0

lemma d0_pos : 0 < cfg.d0 := by
  unfold d0
  have := cfg.delta_pos; have := cfg.y_pos
  positivity

lemma probAt_pos (j : Fin cfg.n) {s : ℕ} (hs : s ≤ 2 * cfg.M + 2) :
    0 < cfg.probAt j s := by
  unfold probAt
  by_cases h0 : s = 0
  · simp only [h0, ↓reduceIte]; exact cfg.d0_pos
  · simp only [h0, ↓reduceIte]
    have hlt : cfg.wSeq j (s - 1) < cfg.wSeq j s := by
      unfold wSeq
      exact_mod_cast cfg.wSeqNat_strictMono j (by omega) hs
    exact mul_pos (mul_pos cfg.delta_pos (sub_pos.mpr hlt)) cfg.d0_pos

lemma sum_probAt_range (j : Fin cfg.n) :
    ∀ t : ℕ, ∑ s ∈ Finset.range (t + 1), cfg.probAt j s =
      (1 + cfg.delta * cfg.wSeq j t) * cfg.d0
  | 0 => by
    simp [probAt, wSeq, wSeqNat]
  | t + 1 => by
    rw [Finset.sum_range_succ, sum_probAt_range j t]
    unfold probAt
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

lemma sum_probAt_all (j : Fin cfg.n) :
    ∑ s : Fin (2 * cfg.M + 3), cfg.probAt j s.val = 1 := by
  have h1 : ∑ s : Fin (2 * cfg.M + 3), cfg.probAt j s.val =
      ∑ s ∈ Finset.range (2 * cfg.M + 2 + 1), cfg.probAt j s := by
    rw [Fin.sum_univ_eq_sum_range (fun s => cfg.probAt j s) (2 * cfg.M + 3)]
  rw [h1, cfg.sum_probAt_range j (2 * cfg.M + 2)]
  have hw : cfg.wSeq j (2 * cfg.M + 2) = cfg.y := by
    unfold wSeq wSeqNat y
    have h1' : ¬ (2 * cfg.M + 2 ≤ 2 * cfg.M) := by omega
    simp [h1']
  rw [hw]
  unfold d0
  have hpos : (1 + cfg.delta * cfg.y) ≠ 0 := ne_of_gt cfg.one_add_delta_y_pos
  field_simp [hpos]

lemma vertexCost_eq (j : Fin cfg.n) :
    cfg.probAt j (2 * cfg.M + 2) * (cfg.B - cfg.sigma) = cfg.lam * (1 - cfg.d0) := by
  have hw2 : cfg.wSeq j (2 * cfg.M + 2) = cfg.y := by
    unfold wSeq wSeqNat y
    have h1' : ¬ (2 * cfg.M + 2 ≤ 2 * cfg.M) := by omega
    simp [h1']
  have hw1 : cfg.wSeq j (2 * cfg.M + 1) = cfg.wTop := by
    unfold wSeq wSeqNat wTop
    have h1' : ¬ (2 * cfg.M + 1 ≤ 2 * cfg.M) := by omega
    simp [h1']
  unfold probAt d0
  have h0 : 2 * cfg.M + 2 ≠ 0 := by omega
  simp only [h0, ↓reduceIte, show 2 * cfg.M + 2 - 1 = 2 * cfg.M + 1 by omega, hw2, hw1]
  rw [cfg.B_eq, cfg.sigma_eq, cfg.y_eq, cfg.wTop_eq, cfg.lam_eq]
  have hpos : (1 + cfg.delta * (6 * (cfg.M : ℚ) + 4)) ≠ 0 := by
    rw [← cfg.y_eq]; exact ne_of_gt cfg.one_add_delta_y_pos
  field_simp [hpos]
  ring

lemma d0_le_one : cfg.d0 ≤ 1 := by
  unfold d0
  rw [div_le_one cfg.one_add_delta_y_pos]
  have := mul_pos cfg.delta_pos cfg.y_pos
  linarith

noncomputable def vertexBox (j : Fin cfg.n) : Box where
  outcomes := (List.finRange (2 * cfg.M + 3)).map (fun s => (cfg.prizeAt s.val, cfg.probAt j s.val))
  prizes_nonneg := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
    unfold prizeAt; exact Nat.cast_nonneg _
  probs_pos := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
    exact cfg.probAt_pos j (by omega)
  probs_sum_one := by
    rw [List.map_map, list_sum_map_eq_fin_sum]
    have hlen : (List.finRange (2 * cfg.M + 3)).length = 2 * cfg.M + 3 := List.length_finRange
    rw [← cfg.sum_probAt_all j]
    refine Finset.sum_bij (fun k _ => Fin.cast hlen k) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro s _; exact ⟨Fin.cast hlen.symm s, Finset.mem_univ _, by simp⟩
    · intro k _
      simp only [Function.comp_apply, Fin.getElem_fin, List.getElem_finRange]
  cost := cfg.lam * (1 - cfg.d0)
  cost_nonneg := by
    have hlam : 0 ≤ cfg.lam := by rw [cfg.lam_eq]; linarith [cfg.M_rat_ge_two]
    have hd0_le := cfg.d0_le_one
    nlinarith

lemma vertexBox_expect (j : Fin cfg.n) (f : ℚ → ℚ) :
    (cfg.vertexBox j).expect f =
      ∑ s : Fin (2 * cfg.M + 3), cfg.probAt j s.val * f (cfg.prizeAt s.val) := by
  unfold Box.expect vertexBox
  dsimp only
  rw [List.map_map, list_sum_map_eq_fin_sum]
  have hlen : (List.finRange (2 * cfg.M + 3)).length = 2 * cfg.M + 3 := List.length_finRange
  refine Finset.sum_bij (fun k _ => Fin.cast hlen k) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro s _; exact ⟨Fin.cast hlen.symm s, Finset.mem_univ _, by simp⟩
  · intro k _
    simp only [Function.comp_apply, Fin.getElem_fin, List.getElem_finRange]

lemma vertexBox_isReservation (j : Fin cfg.n) :
    IsReservation (cfg.vertexBox j) cfg.sigma := by
  unfold IsReservation
  rw [cfg.vertexBox_expect]
  let sLast : Fin (2 * cfg.M + 3) := ⟨2 * cfg.M + 2, by omega⟩
  rw [Finset.sum_eq_single sLast]
  · have hB : cfg.prizeAt sLast.val = cfg.B := by
      unfold prizeAt prizeAtNat B
      simp [sLast]
    rw [hB, max_eq_left (by linarith [cfg.sigma_lt_B])]
    exact cfg.vertexCost_eq j
  · intro s _ hsne
    have hslt : s.val ≤ 2 * cfg.M + 1 := by
      have hne : s.val ≠ 2 * cfg.M + 2 := fun h => hsne (Fin.ext h)
      omega
    have hple : cfg.prizeAt s.val ≤ cfg.sigma := by
      unfold prizeAt prizeAtNat
      rw [cfg.sigma_eq]
      split_ifs with h0
      · simp only [Nat.cast_zero]; linarith [cfg.M_rat_ge_two]
      · unfold m1Nat; push_cast
        have hq : (s.val : ℚ) ≤ 2 * cfg.M + 1 := by exact_mod_cast hslt
        have hsub : ((s.val - 1 : ℕ) : ℚ) = (s.val : ℚ) - 1 := by
          have hs1 : 1 ≤ s.val := by omega
          exact_mod_cast Nat.cast_sub (R := ℚ) hs1
        linarith
    rw [max_eq_right (by linarith), mul_zero]
  · intro h; exact absurd (Finset.mem_univ sLast) h

lemma vertexBox_prize_le_B (j : Fin cfg.n) {p : ℚ × ℚ} (hp : p ∈ (cfg.vertexBox j).outcomes) :
    p.1 ≤ cfg.B := by
  unfold vertexBox at hp
  dsimp only at hp
  rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
  dsimp only
  unfold prizeAt prizeAtNat
  rw [cfg.B_eq]
  split_ifs with h0 h1
  · simp only [Nat.cast_zero]; linarith [cfg.M_rat_ge_two]
  · unfold m1Nat; push_cast
    have hq : ((s.val - 1 : ℕ) : ℚ) ≤ 2 * cfg.M := by exact_mod_cast (by omega : s.val - 1 ≤ 2 * cfg.M)
    linarith [cfg.M_rat_ge_two]
  · unfold BNat; push_cast; linarith

lemma vertexBox_nonzero_ge_m1 (j : Fin cfg.n) {p : ℚ × ℚ} (hp : p ∈ (cfg.vertexBox j).outcomes)
    (h0 : p.1 ≠ 0) : cfg.m1 ≤ p.1 := by
  unfold vertexBox at hp
  dsimp only at hp
  rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
  dsimp only at h0 ⊢
  unfold prizeAt prizeAtNat at h0 ⊢
  by_cases hs0 : s.val = 0
  · simp [hs0] at h0
  · split_ifs with h1
    · rw [cfg.m1_eq]; unfold m1Nat; push_cast; linarith [Nat.cast_nonneg (α := ℚ) (s.val - 1)]
    · rw [cfg.m1_eq]; unfold BNat; push_cast; linarith [cfg.M_rat_ge_two]

lemma vertexBox_cdf_zero (j : Fin cfg.n) :
    (cfg.vertexBox j).expect (fun x => if x ≤ 0 then 1 else 0) = cfg.d0 := by
  rw [cfg.vertexBox_expect]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * cfg.M + 3))]
  · simp [prizeAt, prizeAtNat, probAt]
  · intro s _ hsne
    have hs0 : s.val ≠ 0 := fun h => hsne (Fin.ext h)
    have hpos : 0 < cfg.prizeAt s.val := by
      unfold prizeAt prizeAtNat
      simp only [hs0, ↓reduceIte]
      split_ifs
      · unfold m1Nat; push_cast; linarith [cfg.M_rat_ge_two, Nat.cast_nonneg (α := ℚ) (s.val - 1)]
      · unfold BNat; push_cast; linarith [cfg.M_rat_ge_two]
    have hnot : ¬ (cfg.prizeAt s.val ≤ 0) := by linarith
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma vertexBox_cdf_m (j : Fin cfg.n) {r : ℕ} (hr : r ≤ 2 * cfg.M) :
    (cfg.vertexBox j).expect (fun x => if x ≤ cfg.m1 + (r : ℚ) then 1 else 0) =
      (1 + cfg.delta * cfg.wSeq j (r + 1)) * cfg.d0 := by
  rw [cfg.vertexBox_expect]
  have h1 :
      ∑ s : Fin (2 * cfg.M + 3),
          cfg.probAt j s.val * (if cfg.prizeAt s.val ≤ cfg.m1 + (r : ℚ) then 1 else 0) =
        ∑ s ∈ Finset.range (2 * cfg.M + 3),
          cfg.probAt j s * (if cfg.prizeAt s ≤ cfg.m1 + (r : ℚ) then 1 else 0) :=
    Fin.sum_univ_eq_sum_range (fun s => cfg.probAt j s * (if cfg.prizeAt s ≤ cfg.m1 + (r : ℚ) then 1 else 0)) (2 * cfg.M + 3)
  rw [h1, ← cfg.sum_probAt_range j (r + 1)]
  have hsplit : Finset.range (2 * cfg.M + 3) =
      Finset.range (r + 1 + 1) ∪ (Finset.range (2 * cfg.M + 3) \ Finset.range (r + 1 + 1)) := by
    rw [Finset.union_sdiff_of_subset (Finset.range_mono (by omega))]
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have hleft :
      ∑ s ∈ Finset.range (r + 1 + 1),
          cfg.probAt j s * (if cfg.prizeAt s ≤ cfg.m1 + (r : ℚ) then 1 else 0) =
        ∑ s ∈ Finset.range (r + 1 + 1), cfg.probAt j s := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hslt : s ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hle : cfg.prizeAt s ≤ cfg.m1 + (r : ℚ) := by
      unfold prizeAt prizeAtNat
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte, Nat.cast_zero]
        rw [cfg.m1_eq]; linarith [cfg.M_rat_ge_two, Nat.cast_nonneg (α := ℚ) r]
      · have hsle : s ≤ 2 * cfg.M + 1 := by omega
        simp only [hs0, ↓reduceIte, hsle]
        unfold m1; push_cast
        have : ((s - 1 : ℕ) : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : s - 1 ≤ r)
        linarith
    simp [hle]
  have hright :
      ∑ s ∈ Finset.range (2 * cfg.M + 3) \ Finset.range (r + 1 + 1),
          cfg.probAt j s * (if cfg.prizeAt s ≤ cfg.m1 + (r : ℚ) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun s hs => ?_)
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hs
    have hgt : cfg.m1 + (r : ℚ) < cfg.prizeAt s := by
      unfold prizeAt prizeAtNat
      have hs0 : s ≠ 0 := by omega
      simp only [hs0, ↓reduceIte]
      split_ifs with hle
      · unfold m1; push_cast
        have : (r : ℚ) < ((s - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : r < s - 1)
        linarith
      · rw [cfg.m1_eq]; unfold BNat; push_cast
        have hrq : (r : ℚ) ≤ 2 * cfg.M := by exact_mod_cast hr
        linarith [cfg.M_rat_ge_two]
    have hnot : ¬ (cfg.prizeAt s ≤ cfg.m1 + (r : ℚ)) := not_le.mpr hgt
    simp [hnot]
  rw [hleft, hright, add_zero]

/-- Backup box `b*`: prize `0` or `H` with probability `1/2` each, cost `(1/2) * T`. -/
def backupBox : Box where
  outcomes := [(0, 1 / 2), (cfg.H, 1 / 2)]
  prizes_nonneg := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · rw [cfg.H_eq]; linarith [cfg.M_rat_ge_two]
  probs_pos := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  probs_sum_one := by norm_num
  cost := (1 / 2) * cfg.T
  cost_nonneg := by
    have := cfg.T_bounds.1; have := cfg.M_rat_ge_two; linarith

lemma backupBox_expect (f : ℚ → ℚ) :
    cfg.backupBox.expect f = (1 / 2) * f 0 + (1 / 2) * f cfg.H := by
  simp [Box.expect, backupBox]

lemma backupBox_mean : cfg.backupBox.mean = 10 * cfg.M + 10 := by
  unfold Box.mean
  rw [cfg.backupBox_expect, cfg.H_eq]
  dsimp only [id]
  ring

lemma backupBox_mean_alt :
    cfg.backupBox.mean = (1 / 2) * (cfg.H - cfg.T) + (1 / 2) * cfg.T := by
  unfold Box.mean
  rw [cfg.backupBox_expect]
  dsimp only [id]
  ring

lemma backupBox_isReservation :
    IsReservation cfg.backupBox (cfg.H - cfg.T) := by
  unfold IsReservation
  rw [cfg.backupBox_expect]
  have h1 : 0 ≤ cfg.H - cfg.T := by
    have := cfg.sigmaBackup_gt_B; rw [cfg.B_eq] at this; linarith [cfg.M_rat_ge_two]
  have h2 : 0 ≤ cfg.T := by linarith [cfg.T_bounds.1, cfg.M_rat_ge_two]
  rw [max_eq_right (by linarith), show cfg.H - (cfg.H - cfg.T) = cfg.T by ring,
    max_eq_left h2]
  simp [backupBox]

/-- The full `(n + 1)`-box PBNI instance `I(G, k)`. -/
noncomputable def inst : Instance (cfg.n + 1) where
  box i :=
    if h : i.val < cfg.n then cfg.vertexBox ⟨i.val, h⟩
    else cfg.backupBox

/-- Exact reservation value vector for all `n + 1` boxes. -/
def sigmaVec (i : Fin (cfg.n + 1)) : ℚ :=
  if i.val < cfg.n then cfg.sigma else cfg.H - cfg.T

lemma inst_box_vertex (j : Fin cfg.n) :
    cfg.inst.box j.castSucc = cfg.vertexBox j := by
  simp [inst, j.isLt]

lemma inst_box_backup :
    cfg.inst.box (Fin.last cfg.n) = cfg.backupBox := by
  simp [inst]

lemma sigmaVec_vertex (j : Fin cfg.n) :
    cfg.sigmaVec j.castSucc = cfg.sigma := by
  simp [sigmaVec, j.isLt]

lemma sigmaVec_backup :
    cfg.sigmaVec (Fin.last cfg.n) = cfg.H - cfg.T := by
  simp [sigmaVec]

lemma all_isReservation (i : Fin (cfg.n + 1)) :
    IsReservation (cfg.inst.box i) (cfg.sigmaVec i) := by
  by_cases h : i.val < cfg.n
  · simp only [inst, sigmaVec, h, ↓reduceDIte, ↓reduceIte]
    exact cfg.vertexBox_isReservation ⟨i.val, h⟩
  · simp only [inst, sigmaVec, h, ↓reduceDIte, ↓reduceIte]
    exact cfg.backupBox_isReservation

/-! ### Lemma 6: Auxiliary Bounds on Means, Survival Probability, and OPT -/

lemma vertexBox_mean_lt (j : Fin cfg.n) :
    (cfg.vertexBox j).mean < 3 / ((2 * cfg.M + 1) * cfg.y * (cfg.n : ℚ) ^ 3) := by
  have hle : (cfg.vertexBox j).mean ≤ (1 - cfg.d0) * cfg.B := by
    have h1 : (cfg.vertexBox j).mean ≤
        (cfg.vertexBox j).expect (fun x => if x ≤ 0 then 0 else cfg.B) := by
      refine (cfg.vertexBox j).expect_mono (fun p hp => ?_)
      have hp0 := (cfg.vertexBox j).prizes_nonneg p hp
      have hpB := cfg.vertexBox_prize_le_B j hp
      split_ifs with h
      · dsimp only [id]; linarith
      · exact hpB
    have h2 : (cfg.vertexBox j).expect (fun x => if x ≤ 0 then 0 else cfg.B) =
        cfg.B * (1 - (cfg.vertexBox j).expect (fun x => if x ≤ 0 then 1 else 0)) := by
      have hpt : (cfg.vertexBox j).expect (fun x => if x ≤ 0 then 0 else cfg.B) =
          (cfg.vertexBox j).expect (fun x => cfg.B * (1 - (if x ≤ 0 then 1 else 0))) := by
        refine (cfg.vertexBox j).expect_congr (fun p _ => ?_)
        split_ifs <;> ring
      rw [hpt, (cfg.vertexBox j).expect_mul_left, (cfg.vertexBox j).expect_sub,
        (cfg.vertexBox j).expect_const]
    rw [h2, cfg.vertexBox_cdf_zero] at h1
    linarith
  have h1d0 : 1 - cfg.d0 < cfg.delta * cfg.y := by
    unfold d0
    have hdy : 0 < cfg.delta * cfg.y := mul_pos cfg.delta_pos cfg.y_pos
    have hden : 0 < 1 + cfg.delta * cfg.y := by linarith
    have heq : 1 - 1 / (1 + cfg.delta * cfg.y) = cfg.delta * cfg.y / (1 + cfg.delta * cfg.y) := by
      field_simp [ne_of_gt hden]; ring
    rw [heq, div_lt_iff₀ hden]
    nlinarith
  have hBpos : 0 < cfg.B := by rw [cfg.B_eq]; linarith [cfg.M_rat_ge_two]
  have hBlt : cfg.B < 3 * cfg.y := by rw [cfg.B_eq, cfg.y_eq]; linarith [cfg.M_rat_ge_two]
  have hstep : cfg.delta * cfg.y * cfg.B < 3 / ((2 * cfg.M + 1) * cfg.y * (cfg.n : ℚ) ^ 3) := by
    unfold delta
    rw [cfg.Ddelta_eq]
    have hM := cfg.M_rat_ge_two
    have hy := cfg.y_pos
    have hn := cfg.n_rat_ge_four
    have hden1 : (0 : ℚ) < (2 * cfg.M + 1) * cfg.y ^ 3 * (cfg.n : ℚ) ^ 3 := by positivity
    have hden2 : (0 : ℚ) < (2 * cfg.M + 1) * cfg.y * (cfg.n : ℚ) ^ 3 := by positivity
    have hsimp :
        1 / ((2 * (cfg.M : ℚ) + 1) * cfg.y ^ 3 * (cfg.n : ℚ) ^ 3) * cfg.y * cfg.B =
          cfg.B / ((2 * (cfg.M : ℚ) + 1) * cfg.y ^ 2 * (cfg.n : ℚ) ^ 3) := by
      field_simp [ne_of_gt hy, ne_of_gt hden1]
    rw [hsimp, div_lt_div_iff₀ (by positivity) hden2]
    nlinarith [mul_pos (show (0 : ℚ) < (2 * cfg.M + 1) * (cfg.n : ℚ) ^ 3 by positivity) hy]
  calc
    (cfg.vertexBox j).mean ≤ (1 - cfg.d0) * cfg.B := hle
    _ < cfg.delta * cfg.y * cfg.B := mul_lt_mul_of_pos_right h1d0 hBpos
    _ < 3 / ((2 * cfg.M + 1) * cfg.y * (cfg.n : ℚ) ^ 3) := hstep

lemma lemma6_1_sum_means_lt :
    ∑ j : Fin cfg.n, (cfg.vertexBox j).mean < 1 / 400 := by
  have hM := cfg.M_rat_ge_two
  have hy : (16 : ℚ) ≤ cfg.y := by rw [cfg.y_eq]; linarith
  have hn := cfg.n_rat_ge_four
  have hsum :
      ∑ j : Fin cfg.n, (cfg.vertexBox j).mean <
        ∑ _ : Fin cfg.n, (3 / ((2 * cfg.M + 1) * cfg.y * (cfg.n : ℚ) ^ 3)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := cfg.hn4; omega⟩⟩)
      (fun j _ => cfg.vertexBox_mean_lt j)
  have hconst :
      (∑ _ : Fin cfg.n, (3 / ((2 * (cfg.M : ℚ) + 1) * cfg.y * (cfg.n : ℚ) ^ 3))) =
        3 / ((2 * (cfg.M : ℚ) + 1) * cfg.y * (cfg.n : ℚ) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnne : (cfg.n : ℚ) ≠ 0 := by linarith
    have hmne : (2 * (cfg.M : ℚ) + 1) ≠ 0 := by linarith
    have hyne : cfg.y ≠ 0 := ne_of_gt cfg.y_pos
    field_simp [hnne, hmne, hyne]
  rw [hconst] at hsum
  have hbound : 3 / ((2 * (cfg.M : ℚ) + 1) * cfg.y * (cfg.n : ℚ) ^ 2) ≤ 1 / 400 := by
    have hden : (0 : ℚ) < (2 * cfg.M + 1) * cfg.y * (cfg.n : ℚ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 400)]
    have hn2 : (16 : ℚ) ≤ (cfg.n : ℚ) ^ 2 := by nlinarith
    have hyn2 : (256 : ℚ) ≤ cfg.y * (cfg.n : ℚ) ^ 2 := by nlinarith
    have hge : (1280 : ℚ) ≤ (2 * cfg.M + 1) * cfg.y * (cfg.n : ℚ) ^ 2 := by nlinarith
    linarith
  exact lt_of_lt_of_le hsum hbound

lemma lemma6_2_Dall_gt :
    1 - cfg.delta * cfg.y * cfg.n < cfg.Dall ∧ 1 / 2 < cfg.Dall := by
  have hdy_pos : 0 < cfg.delta * cfg.y := mul_pos cfg.delta_pos cfg.y_pos
  have hdyn := cfg.delta_y_n_lt_half
  have hdy_lt : cfg.delta * cfg.y < 1 / 2 := by
    have hn := cfg.n_rat_ge_four
    nlinarith
  have h1 : 1 - cfg.delta * cfg.y < cfg.d0 := by
    unfold d0
    have hden : 0 < 1 + cfg.delta * cfg.y := by linarith
    rw [lt_div_iff₀ hden]
    nlinarith
  have h1_nonneg : 0 ≤ 1 - cfg.delta * cfg.y := by linarith
  have hpow : (1 - cfg.delta * cfg.y) ^ cfg.n < cfg.d0 ^ cfg.n :=
    pow_lt_pow_left₀ h1 h1_nonneg (by have := cfg.hn4; omega)
  have hbern : 1 - cfg.delta * cfg.y * cfg.n ≤ (1 - cfg.delta * cfg.y) ^ cfg.n := by
    have hb := bernoulli_rat (-(cfg.delta * cfg.y)) (by linarith) cfg.n
    have heq1 : 1 + -(cfg.delta * cfg.y) = 1 - cfg.delta * cfg.y := by ring
    have heq2 : 1 + (cfg.n : ℚ) * -(cfg.delta * cfg.y) = 1 - cfg.delta * cfg.y * cfg.n := by ring
    rw [heq1, heq2] at hb
    exact hb
  have hgt : 1 - cfg.delta * cfg.y * cfg.n < cfg.Dall := lt_of_le_of_lt hbern hpow
  exact ⟨hgt, by linarith⟩

lemma lemma6_2_inv_Dall : 1 / cfg.Dall - 1 < 2 * cfg.delta * cfg.y * cfg.n := by
  have hD := cfg.lemma6_2_Dall_gt
  have hDpos : 0 < cfg.Dall := by linarith
  have hdyn_pos : 0 < cfg.delta * cfg.y * cfg.n := by
    have := cfg.delta_pos; have := cfg.y_pos; have := cfg.n_rat_ge_four; positivity
  have heq : 1 / cfg.Dall - 1 = (1 - cfg.Dall) / cfg.Dall := by
    field_simp [ne_of_gt hDpos]
  rw [heq, div_lt_iff₀ hDpos]
  nlinarith

lemma V_le_add_sum_means {N : ℕ} (inst : Instance N) :
    ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k → ∀ y : ℚ, 0 ≤ y →
      V inst S y ≤ y + ∑ i ∈ S, (inst.box i).mean
  | 0, S, hk, y, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS; simp [V_empty]
  | k + 1, S, hk, y, hy => by
    rw [V_eq]
    apply fold_max_le
    · apply fold_max_le
      · have hnonneg : 0 ≤ ∑ i ∈ S, (inst.box i).mean :=
          Finset.sum_nonneg (fun i _ => (inst.box i).mean_nonneg)
        linarith
      · intro i hi
        have hle : (inst.box i).mean ≤ ∑ j ∈ S, (inst.box j).mean :=
          Finset.single_le_sum (fun j _ => (inst.box j).mean_nonneg) hi
        linarith
    · intro i hi
      have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
      have hexp :
          (inst.box i).expect (fun x => V inst (S.erase i) (max y x)) ≤
            y + (inst.box i).mean + ∑ j ∈ S.erase i, (inst.box j).mean := by
        calc
          (inst.box i).expect (fun x => V inst (S.erase i) (max y x))
              ≤ (inst.box i).expect (fun x => (y + x) + ∑ j ∈ S.erase i, (inst.box j).mean) := by
                refine (inst.box i).expect_mono (fun p hp => ?_)
                have hp0 := (inst.box i).prizes_nonneg p hp
                have hih := V_le_add_sum_means inst k (S.erase i) hcard (max y p.1)
                  (le_trans hy (le_max_left _ _))
                have hmax : max y p.1 ≤ y + p.1 := max_le (by linarith) (by linarith)
                linarith
          _ = y + (inst.box i).mean + ∑ j ∈ S.erase i, (inst.box j).mean := by
                rw [(inst.box i).expect_add, (inst.box i).expect_add, (inst.box i).expect_const,
                  (inst.box i).expect_const]
                rfl
      have hsum : (inst.box i).mean + ∑ j ∈ S.erase i, (inst.box j).mean =
          ∑ j ∈ S, (inst.box j).mean := Finset.add_sum_erase S (fun j => (inst.box j).mean) hi
      have hc0 := (inst.box i).cost_nonneg
      linarith

lemma lemma6_3_OPT_lt : OPT cfg.inst < 10 * cfg.M + 11 := by
  have hle := V_le_add_sum_means cfg.inst (Finset.univ : Finset (Fin (cfg.n + 1))).card
    Finset.univ rfl 0 le_rfl
  rw [zero_add, Fin.sum_univ_castSucc] at hle
  have hsumV : ∑ j : Fin cfg.n, (cfg.inst.box j.castSucc).mean =
      ∑ j : Fin cfg.n, (cfg.vertexBox j).mean :=
    Finset.sum_congr rfl (fun j _ => by rw [cfg.inst_box_vertex])
  rw [hsumV, cfg.inst_box_backup, cfg.backupBox_mean] at hle
  have h61 := cfg.lemma6_1_sum_means_lt
  unfold OPT
  linarith

lemma OPT_ge_backupMean : 10 * (cfg.M : ℚ) + 10 ≤ OPT cfg.inst := by
  rw [← cfg.backupBox_mean, ← cfg.inst_box_backup]
  exact mean_le_V cfg.inst (Finset.mem_univ (Fin.last cfg.n)) 0

/-! ### Lemma 7: Exact Abel Summation Formula and Two-Phase Policy Value -/

def embedV (R : Finset (Fin cfg.n)) : Finset (Fin (cfg.n + 1)) :=
  R.image Fin.castSucc

lemma last_notMem_embedV (R : Finset (Fin cfg.n)) :
    Fin.last cfg.n ∉ cfg.embedV R := by
  intro h
  rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
  have hval : j.val = cfg.n := congrArg Fin.val hj
  omega

lemma embedV_erase (R : Finset (Fin cfg.n)) (j : Fin cfg.n) :
    (insert (Fin.last cfg.n) (cfg.embedV R)).erase j.castSucc =
      insert (Fin.last cfg.n) (cfg.embedV (R.erase j)) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, embedV, Finset.mem_image]
  constructor
  · rintro ⟨hxj, rfl | ⟨i, hiR, rfl⟩⟩
    · left; rfl
    · right
      refine ⟨i, ⟨fun hij => hxj (congrArg Fin.castSucc hij), hiR⟩, rfl⟩
  · rintro (rfl | ⟨i, ⟨hij, hiR⟩, rfl⟩)
    · refine ⟨?_, Or.inl rfl⟩
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
    · exact ⟨fun h => hij (Fin.castSucc_inj.mp h), Or.inr ⟨i, hiR, rfl⟩⟩

lemma embedV_univ :
    insert (Fin.last cfg.n) (cfg.embedV Finset.univ) = (Finset.univ : Finset (Fin (cfg.n + 1))) := by
  ext x
  simp only [Finset.mem_insert, embedV, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  by_cases h : x.val < cfg.n
  · right; exact ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · left; apply Fin.ext; simp only [Fin.val_last]; omega

/-- Product expectation of independent functions over `SubOutcome`. -/
lemma subExpect_prod {N : ℕ} (inst : Instance N) (S : Finset (Fin N))
    (g : Fin N → ℚ → ℚ) :
    ∑ ω : SubOutcome inst S,
        subProb inst S ω * ∏ i : S, g i.1 (subPrize inst ω i.1 i.2) =
      ∏ i : S, (inst.box i.1).expect (g i.1) := by
  have hmul : ∀ ω : SubOutcome inst S,
      subProb inst S ω * ∏ i : S, g i.1 (subPrize inst ω i.1 i.2) =
        ∏ i : S, ((inst.box i.1).outcomes[ω i]).2 * g i.1 (((inst.box i.1).outcomes[ω i]).1) := by
    intro ω
    unfold subProb subPrize
    rw [← Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun (i : S) (k : Fin (inst.box i.1).outcomes.length) =>
    ((inst.box i.1).outcomes[k]).2 * g i.1 ((inst.box i.1).outcomes[k]).1)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact ((inst.box i.1).expect_eq_sum_fin (g i.1)).symm

/-- Pointwise Abel-summation identity for `u ∈ {z, m1, m1 + 1, ..., m1 + 2M, sigma}`. -/
lemma pointwise_abel (z u : ℚ) (hz : z ≤ cfg.m1)
    (hu : u = z ∨ (∃ s : ℕ, s ≤ 2 * cfg.M ∧ u = cfg.m1 + s) ∨ u = cfg.sigma) :
    u = cfg.sigma - (cfg.m1 - z) * (if u ≤ z then 1 else 0) -
      ∑ r ∈ Finset.range (2 * cfg.M + 1), (if u ≤ cfg.m1 + (r : ℚ) then 1 else 0) := by
  rcases hu with hu | ⟨s, hs, rfl⟩ | rfl
  · rw [hu]
    have hsum : ∑ r ∈ Finset.range (2 * cfg.M + 1),
        (if z ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) = 2 * cfg.M + 1 := by
      have h1 : ∀ r ∈ Finset.range (2 * cfg.M + 1),
          (if z ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) = 1 := by
        intro r _
        have hle : z ≤ cfg.m1 + (r : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) r]
        simp [hle]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; ring
    simp only [le_refl, ↓reduceIte, mul_one, hsum]
    rw [cfg.sigma_eq, cfg.m1_eq]
    ring
  · have hfirst : (cfg.m1 - z) * (if cfg.m1 + (s : ℚ) ≤ z then (1 : ℚ) else 0) = 0 := by
      split_ifs with h
      · have hs0 : (0 : ℚ) ≤ s := Nat.cast_nonneg s
        linarith
      · ring
    have hsplit : Finset.range (2 * cfg.M + 1) =
        Finset.range s ∪ (Finset.range (2 * cfg.M + 1) \ Finset.range s) := by
      rw [Finset.union_sdiff_of_subset (Finset.range_mono (by omega))]
    have hsum :
        ∑ r ∈ Finset.range (2 * cfg.M + 1),
          (if cfg.m1 + (s : ℚ) ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) =
          (2 * cfg.M + 1 : ℚ) - s := by
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hL : ∑ r ∈ Finset.range s,
          (if cfg.m1 + (s : ℚ) ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun r hr => ?_)
        have hrlt : (r : ℚ) < s := by exact_mod_cast Finset.mem_range.mp hr
        have hnot : ¬ (cfg.m1 + (s : ℚ) ≤ cfg.m1 + (r : ℚ)) := by linarith
        simp [hnot]
      have hR : ∑ r ∈ Finset.range (2 * cfg.M + 1) \ Finset.range s,
          (if cfg.m1 + (s : ℚ) ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) =
          ((2 * cfg.M + 1 - s : ℕ) : ℚ) := by
        have h1 : ∀ r ∈ Finset.range (2 * cfg.M + 1) \ Finset.range s,
            (if cfg.m1 + (s : ℚ) ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) = 1 := by
          intro r hr
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
          have hge : (s : ℚ) ≤ r := by exact_mod_cast (by omega : s ≤ r)
          have hle : cfg.m1 + (s : ℚ) ≤ cfg.m1 + (r : ℚ) := by linarith
          simp [hle]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.range_mono (by omega)),
          Finset.card_range, Finset.card_range]
      rw [hL, zero_add, hR]
      have hsub : ((2 * cfg.M + 1 - s : ℕ) : ℚ) = (2 * cfg.M + 1 : ℚ) - s := by
        have hle : s ≤ 2 * cfg.M + 1 := by omega
        exact_mod_cast Nat.cast_sub (R := ℚ) hle
      exact hsub
    rw [hfirst, hsum, cfg.sigma_eq, cfg.m1_eq]
    ring
  · have hfirst : (if cfg.sigma ≤ z then (1 : ℚ) else 0) = 0 := by
      have hnot : ¬ (cfg.sigma ≤ z) := by linarith [cfg.m1_lt_sigma]
      simp [hnot]
    have hsum : ∑ r ∈ Finset.range (2 * cfg.M + 1),
        (if cfg.sigma ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hrle : (r : ℚ) ≤ 2 * cfg.M := by
        exact_mod_cast (by have := Finset.mem_range.mp hr; omega : r ≤ 2 * cfg.M)
      have hnot : ¬ (cfg.sigma ≤ cfg.m1 + (r : ℚ)) := by rw [cfg.sigma_eq, cfg.m1_eq]; linarith
      simp [hnot]
    rw [hfirst, hsum]
    ring

/-- Product CDF `F_R(m_1 + r)` over a subset `R` of vertex boxes. -/
noncomputable def FprodM (R : Finset (Fin cfg.n)) (r : ℕ) : ℚ :=
  ∏ j ∈ R, ((1 + cfg.delta * cfg.wSeq j (r + 1)) * cfg.d0)

/-- Exact evaluation of `KWW` on vertex subset `embedV R` for `z ∈ [0, m1]`. -/
lemma KWW_embedV_eq (R : Finset (Fin cfg.n)) {z : ℚ} (hz0 : 0 ≤ z) (hzm1 : z ≤ cfg.m1) :
    KWW cfg.inst cfg.sigmaVec (cfg.embedV R) z =
      cfg.sigma - (cfg.m1 - z) * cfg.d0 ^ R.card -
        ∑ r ∈ Finset.range (2 * cfg.M + 1), cfg.FprodM R r := by
  let S := cfg.embedV R
  let U : SubOutcome cfg.inst S → ℚ := fun ω =>
    S.attach.fold max z (fun i => min (subPrize cfg.inst ω i.1 i.2) (cfg.sigmaVec i.1))
  have hU_vals : ∀ ω : SubOutcome cfg.inst S,
      U ω = z ∨ (∃ s : ℕ, s ≤ 2 * cfg.M ∧ U ω = cfg.m1 + s) ∨ U ω = cfg.sigma := by
    intro ω
    rcases fold_max_eq_or_exists S.attach z
        (fun i => min (subPrize cfg.inst ω i.1 i.2) (cfg.sigmaVec i.1)) with hz' | ⟨⟨i, hi⟩, _, hi'⟩
    · left; exact hz'
    · change U ω = min (subPrize cfg.inst ω i hi) (cfg.sigmaVec i) at hi'
      rw [hi']
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      rw [cfg.sigmaVec_vertex]
      have hmem : ((cfg.inst.box j.castSucc).outcomes[ω ⟨j.castSucc, hi⟩]) ∈
          (cfg.vertexBox j).outcomes := by
        rw [← cfg.inst_box_vertex]
        exact List.getElem_mem (ω ⟨j.castSucc, hi⟩).isLt
      unfold vertexBox at hmem
      dsimp only at hmem
      rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
      have hpr : subPrize cfg.inst ω j.castSucc hi = cfg.prizeAt s.val := by
        unfold subPrize
        exact congrArg Prod.fst hs.symm
      rw [hpr]
      by_cases hs0 : s.val = 0
      · have hp0 : cfg.prizeAt s.val = 0 := by simp [prizeAt, prizeAtNat, hs0]
        have hσ0 : 0 ≤ cfg.sigma := by rw [cfg.sigma_eq]; linarith [cfg.M_rat_ge_two]
        rw [hp0, min_eq_left hσ0]
        have hge : z ≤ U ω := le_fold_max_init _ z _
        rw [hi', cfg.sigmaVec_vertex, hpr, hp0, min_eq_left hσ0] at hge
        left; linarith
      · by_cases hsle : s.val ≤ 2 * cfg.M + 1
        · have hpm : cfg.prizeAt s.val = cfg.m1 + ((s.val - 1 : ℕ) : ℚ) := by
            unfold prizeAt prizeAtNat m1
            simp [hs0, hsle]
          have hltσ : cfg.prizeAt s.val ≤ cfg.sigma := by
            rw [hpm, cfg.m1_eq, cfg.sigma_eq]
            have : ((s.val - 1 : ℕ) : ℚ) ≤ 2 * cfg.M := by exact_mod_cast (by omega : s.val - 1 ≤ 2 * cfg.M)
            linarith
          rw [min_eq_left hltσ, hpm]
          right; left; exact ⟨s.val - 1, by omega, rfl⟩
        · have hB : cfg.prizeAt s.val = cfg.B := by
            unfold prizeAt prizeAtNat B
            simp [hs0, hsle]
          rw [hB, min_eq_right (le_of_lt cfg.sigma_lt_B)]
          right; right; rfl
  have hpoint : ∀ ω : SubOutcome cfg.inst S,
      U ω = cfg.sigma - (cfg.m1 - z) *
          (∏ i : S, if subPrize cfg.inst ω i.1 i.2 ≤ 0 then (1 : ℚ) else 0) -
        ∑ r ∈ Finset.range (2 * cfg.M + 1),
          (∏ i : S, if subPrize cfg.inst ω i.1 i.2 ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0) := by
    intro ω
    rw [cfg.pointwise_abel z (U ω) hzm1 (hU_vals ω)]
    congr 1
    · congr 1
      by_cases hzm : z = cfg.m1
      · subst hzm; ring
      · have hzlt : z < cfg.m1 := lt_of_le_of_ne hzm1 hzm
        congr 1
        have hiff : U ω ≤ z ↔ ∀ i : S, subPrize cfg.inst ω i.1 i.2 ≤ 0 := by
          constructor
          · intro hle ⟨i, hi⟩
            have h1 := le_trans (le_fold_max_of_mem (Finset.mem_attach S ⟨i, hi⟩) z
              (fun a => min (subPrize cfg.inst ω a.1 a.2) (cfg.sigmaVec a.1))) hle
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
            rw [cfg.sigmaVec_vertex] at h1
            have hmem : ((cfg.inst.box j.castSucc).outcomes[ω ⟨j.castSucc, hi⟩]) ∈
                (cfg.vertexBox j).outcomes := by
              rw [← cfg.inst_box_vertex]
              exact List.getElem_mem (ω ⟨j.castSucc, hi⟩).isLt
            by_contra hpos
            push Not at hpos
            have hge := cfg.vertexBox_nonzero_ge_m1 j hmem (ne_of_gt hpos)
            have hmin : cfg.m1 ≤ min (subPrize cfg.inst ω j.castSucc hi) cfg.sigma :=
              le_min hge (le_of_lt cfg.m1_lt_sigma)
            linarith
          · intro hall
            apply fold_max_le le_rfl
            intro ⟨i, hi⟩ _
            exact le_trans (min_le_left _ _) (le_trans (hall ⟨i, hi⟩) hz0)
        by_cases hc : ∀ i : S, subPrize cfg.inst ω i.1 i.2 ≤ 0
        · have hl : U ω ≤ z := hiff.mpr hc
          simp only [hl, ↓reduceIte]
          symm
          exact Finset.prod_eq_one (fun i _ => by simp [hc i])
        · have hl : ¬ (U ω ≤ z) := fun h => hc (hiff.mp h)
          simp only [hl, ↓reduceIte]
          push Not at hc
          rcases hc with ⟨i₀, hi₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_le.mpr hi₀])
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrle : (r : ℚ) ≤ 2 * cfg.M := by
        exact_mod_cast (by have := Finset.mem_range.mp hr; omega : r ≤ 2 * cfg.M)
      have hmr_lt : cfg.m1 + (r : ℚ) < cfg.sigma := by
        rw [cfg.m1_eq, cfg.sigma_eq]; linarith
      have hiff : U ω ≤ cfg.m1 + (r : ℚ) ↔ ∀ i : S, subPrize cfg.inst ω i.1 i.2 ≤ cfg.m1 + (r : ℚ) := by
        constructor
        · intro hle ⟨i, hi⟩
          have h1 := le_trans (le_fold_max_of_mem (Finset.mem_attach S ⟨i, hi⟩) z
            (fun a => min (subPrize cfg.inst ω a.1 a.2) (cfg.sigmaVec a.1))) hle
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          rw [cfg.sigmaVec_vertex] at h1
          rcases le_total (subPrize cfg.inst ω j.castSucc hi) cfg.sigma with hle' | hge'
          · rwa [min_eq_left hle'] at h1
          · rw [min_eq_right hge'] at h1; linarith
        · intro hall
          apply fold_max_le (by linarith [Nat.cast_nonneg (α := ℚ) r])
          intro ⟨i, hi⟩ _
          exact le_trans (min_le_left _ _) (hall ⟨i, hi⟩)
      by_cases hc : ∀ i : S, subPrize cfg.inst ω i.1 i.2 ≤ cfg.m1 + (r : ℚ)
      · have hl : U ω ≤ cfg.m1 + (r : ℚ) := hiff.mpr hc
        simp only [hl, ↓reduceIte]
        symm
        exact Finset.prod_eq_one (fun i _ => by simp [hc i])
      · have hl : ¬ (U ω ≤ cfg.m1 + (r : ℚ)) := fun h => hc (hiff.mp h)
        simp only [hl, ↓reduceIte]
        push Not at hc
        rcases hc with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_le.mpr hi₀])
  show ∑ ω : SubOutcome cfg.inst S, subProb cfg.inst S ω * U ω = _
  simp_rw [hpoint, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_subProb, one_mul]
  congr 1
  · congr 1
    have hmul : ∀ ω : SubOutcome cfg.inst S,
        subProb cfg.inst S ω *
          ((cfg.m1 - z) * ∏ i : S, if subPrize cfg.inst ω i.1 i.2 ≤ 0 then (1 : ℚ) else 0) =
        (cfg.m1 - z) *
          (subProb cfg.inst S ω * ∏ i : S, if subPrize cfg.inst ω i.1 i.2 ≤ 0 then (1 : ℚ) else 0) :=
      fun _ => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    rw [subExpect_prod cfg.inst S (fun _ x => if x ≤ 0 then (1 : ℚ) else 0)]
    have hprod :
        ∏ i : S, (cfg.inst.box i.1).expect (fun x => if x ≤ 0 then (1 : ℚ) else 0) =
          ∏ j ∈ R, cfg.d0 := by
      rw [Finset.prod_coe_sort S (fun i => (cfg.inst.box i).expect (fun x => if x ≤ 0 then (1 : ℚ) else 0))]
      unfold S embedV
      rw [Finset.prod_image (fun a _ b _ h => Fin.castSucc_inj.mp h)]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [cfg.inst_box_vertex, cfg.vertexBox_cdf_zero]
    rw [hprod, Finset.prod_const]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [subExpect_prod cfg.inst S (fun _ x => if x ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0)]
    rw [Finset.prod_coe_sort S (fun i => (cfg.inst.box i).expect (fun x => if x ≤ cfg.m1 + (r : ℚ) then (1 : ℚ) else 0))]
    unfold S embedV FprodM
    rw [Finset.prod_image (fun a _ b _ h => Fin.castSucc_inj.mp h)]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [cfg.inst_box_vertex]
    exact cfg.vertexBox_cdf_m j (by have := Finset.mem_range.mp hr; omega)

/-- Exact formula `W(R ∪ {b*}, z) = (1/2)*(H - T) + (1/2)*KWW(R, z)` for `z ∈ [0, m1]`. -/
lemma W_insert_backup_eq (R : Finset (Fin cfg.n)) {z : ℚ} (hz0 : 0 ≤ z) (hzm1 : z ≤ cfg.m1) :
    W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R)) z =
      (1 / 2) * (cfg.H - cfg.T) +
        (1 / 2) * (cfg.sigma - (cfg.m1 - z) * cfg.d0 ^ R.card -
          ∑ r ∈ Finset.range (2 * cfg.M + 1), cfg.FprodM R r) := by
  let S := insert (Fin.last cfg.n) (cfg.embedV R)
  have hmem : Fin.last cfg.n ∈ S := Finset.mem_insert_self _ _
  have herase : S.erase (Fin.last cfg.n) = cfg.embedV R :=
    Finset.erase_insert (cfg.last_notMem_embedV R)
  rw [lemma1_W_eq_KWW cfg.inst cfg.sigmaVec S.card S rfl (fun i _ => cfg.all_isReservation i) z]
  rw [← cfg.KWW_embedV_eq R hz0 hzm1]
  unfold KWW
  rw [subExpect_split cfg.inst hmem]
  have hexp :
      ∑ k : Fin (cfg.inst.box (Fin.last cfg.n)).outcomes.length,
          ((cfg.inst.box (Fin.last cfg.n)).outcomes[k]).2 *
            ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
              subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' *
                S.attach.fold max z (fun i =>
                  min (subPrize cfg.inst ((splitSubOutcome cfg.inst hmem).symm (k, ω')) i.1 i.2)
                    (cfg.sigmaVec i.1)) =
        (cfg.inst.box (Fin.last cfg.n)).expect (fun x =>
          ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
            subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' *
              max (min x (cfg.H - cfg.T))
                ((S.erase (Fin.last cfg.n)).attach.fold max z
                  (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1)))) := by
    rw [(cfg.inst.box (Fin.last cfg.n)).expect_eq_sum_fin]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun ω' _ => ?_)
    congr 1
    rw [fold_attach_split cfg.inst cfg.sigmaVec hmem z k ω', cfg.sigmaVec_backup]
  rw [hexp, cfg.inst_box_backup, cfg.backupBox_expect]
  have h0_lt : 0 ≤ cfg.H - cfg.T := by
    have := cfg.sigmaBackup_gt_B; rw [cfg.B_eq] at this; linarith [cfg.M_rat_ge_two]
  have hT_pos : 0 ≤ cfg.T := by linarith [cfg.T_bounds.1, cfg.M_rat_ge_two]
  have hzero :
      ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
          subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' *
            max (min 0 (cfg.H - cfg.T))
              ((S.erase (Fin.last cfg.n)).attach.fold max z
                (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) =
        ∑ ω' : SubOutcome cfg.inst (cfg.embedV R),
          subProb cfg.inst (cfg.embedV R) ω' *
            (cfg.embedV R).attach.fold max z
              (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1)) := by
    have hpt : ∀ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
        max (min 0 (cfg.H - cfg.T))
            ((S.erase (Fin.last cfg.n)).attach.fold max z
              (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) =
          (S.erase (Fin.last cfg.n)).attach.fold max z
            (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1)) := by
      intro ω'
      rw [min_eq_left h0_lt]
      exact max_eq_right (le_trans hz0 (le_fold_max_init _ z _))
    simp_rw [hpt]
    rw [herase]
  have hH :
      ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
          subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' *
            max (min cfg.H (cfg.H - cfg.T))
              ((S.erase (Fin.last cfg.n)).attach.fold max z
                (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) =
        cfg.H - cfg.T := by
    have hpt : ∀ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
        max (min cfg.H (cfg.H - cfg.T))
            ((S.erase (Fin.last cfg.n)).attach.fold max z
              (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) =
          cfg.H - cfg.T := by
      intro ω'
      rw [min_eq_right (by linarith)]
      apply max_eq_left
      apply fold_max_le (by linarith [cfg.m1_lt_sigma, cfg.sigma_lt_B, cfg.sigmaBackup_gt_B])
      intro ⟨i, hi⟩ _
      have hiR : i ∈ cfg.embedV R := herase ▸ hi
      rcases Finset.mem_image.mp hiR with ⟨j, _, rfl⟩
      rw [cfg.sigmaVec_vertex]
      exact le_trans (min_le_right _ _) (by linarith [cfg.sigma_lt_B, cfg.sigmaBackup_gt_B])
    simp_rw [hpt, ← Finset.sum_mul, sum_subProb, one_mul]
  rw [hzero, hH]
  ring

/-- Potential `Φ(R0)`, terminal threshold `θ_term(R0)`, and root threshold `θ_0(R0)`. -/
noncomputable def Phi (R0 : Finset (Fin cfg.n)) : ℚ :=
  -cfg.A * (1 + cfg.delta * cfg.y) ^ R0.card +
    (∑ r : Fin (2 * cfg.M), ∏ j ∈ R0, (1 + cfg.delta * cfg.w j r)) +
    (1 + cfg.delta * cfg.wTop) ^ R0.card

noncomputable def thetaTerm (R0 : Finset (Fin cfg.n)) : ℚ :=
  cfg.m1 - (cfg.sigma - cfg.T) * (1 + cfg.delta * cfg.y) ^ R0.card +
    (∑ r : Fin (2 * cfg.M), ∏ j ∈ R0, (1 + cfg.delta * cfg.w j r)) +
    (1 + cfg.delta * cfg.wTop) ^ R0.card

noncomputable def theta0 (R0 : Finset (Fin cfg.n)) : ℚ :=
  cfg.m1 - cfg.lam / cfg.Dall + cfg.Phi R0

/-- Intermediate threshold `θ_S(R0)` for `R0 ⊆ R ⊆ Finset.univ`. -/
noncomputable def thetaAt (R R0 : Finset (Fin cfg.n)) : ℚ :=
  cfg.thetaTerm R0 - cfg.lam * (1 / cfg.d0 ^ R.card - 1 / cfg.d0 ^ R0.card)

lemma sigma_sub_T_eq : cfg.sigma - cfg.T = cfg.A + cfg.lam := by
  unfold T
  rw [cfg.sigma_eq, cfg.m1_eq, cfg.lam_eq]
  ring

lemma inv_d0_eq : 1 / cfg.d0 = 1 + cfg.delta * cfg.y := by
  unfold d0
  rw [one_div_one_div]

lemma thetaTerm_sub_theta0 (R0 : Finset (Fin cfg.n)) :
    cfg.thetaTerm R0 - cfg.theta0 R0 = cfg.lam * (1 / cfg.Dall - 1 / cfg.d0 ^ R0.card) := by
  unfold thetaTerm theta0 Phi
  rw [cfg.sigma_sub_T_eq, ← cfg.inv_d0_eq, one_div_pow]
  ring

lemma thetaAt_self (R0 : Finset (Fin cfg.n)) : cfg.thetaAt R0 R0 = cfg.thetaTerm R0 := by
  unfold thetaAt; ring

lemma thetaAt_univ (R0 : Finset (Fin cfg.n)) : cfg.thetaAt Finset.univ R0 = cfg.theta0 R0 := by
  unfold thetaAt
  rw [Finset.card_univ, Fintype.card_fin]
  have h := cfg.thetaTerm_sub_theta0 R0
  unfold Dall at h
  linarith

lemma sum_FprodM_div_d0 (R0 : Finset (Fin cfg.n)) :
    (∑ r ∈ Finset.range (2 * cfg.M + 1), cfg.FprodM R0 r) / cfg.d0 ^ R0.card =
      (∑ r : Fin (2 * cfg.M), ∏ j ∈ R0, (1 + cfg.delta * cfg.w j r)) +
        (1 + cfg.delta * cfg.wTop) ^ R0.card := by
  have hd0ne : cfg.d0 ≠ 0 := ne_of_gt cfg.d0_pos
  have hterm : ∀ r : ℕ, cfg.FprodM R0 r / cfg.d0 ^ R0.card =
      ∏ j ∈ R0, (1 + cfg.delta * cfg.wSeq j (r + 1)) := by
    intro r
    unfold FprodM
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_div_cancel_right₀ _ (pow_ne_zero _ hd0ne)]
  have hdiv : (∑ r ∈ Finset.range (2 * cfg.M + 1), cfg.FprodM R0 r) / cfg.d0 ^ R0.card =
      ∑ r ∈ Finset.range (2 * cfg.M + 1), cfg.FprodM R0 r / cfg.d0 ^ R0.card := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
  rw [hdiv]
  simp_rw [hterm]
  rw [Finset.sum_range_succ]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    refine Finset.prod_congr rfl (fun j _ => ?_)
    congr 2
    unfold wSeq wSeqNat w
    have hle : r.val + 1 ≤ 2 * cfg.M := by omega
    simp [hle]
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    congr 2
    unfold wSeq wSeqNat wTop
    have hnot : ¬ (2 * cfg.M + 1 ≤ 2 * cfg.M) := by omega
    simp [hnot]

lemma KWW_embedV_zero_le (R0 : Finset (Fin cfg.n)) :
    KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) 0 < 1 := by
  have hW : W cfg.inst (cfg.embedV R0) 0 = KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) 0 :=
    lemma1_W_eq_KWW cfg.inst cfg.sigmaVec (cfg.embedV R0).card (cfg.embedV R0) rfl
      (fun i _ => cfg.all_isReservation i) 0
  rw [← hW]
  have h1 : W cfg.inst (cfg.embedV R0) 0 ≤ V cfg.inst (cfg.embedV R0) 0 :=
    W_le_V cfg.inst (cfg.embedV R0).card (cfg.embedV R0) rfl 0
  have h2 := V_le_add_sum_means cfg.inst (cfg.embedV R0).card (cfg.embedV R0) rfl 0 le_rfl
  rw [zero_add] at h2
  have h3 : ∑ i ∈ cfg.embedV R0, (cfg.inst.box i).mean ≤ ∑ j : Fin cfg.n, (cfg.vertexBox j).mean := by
    unfold embedV
    rw [Finset.sum_image (fun a _ b _ h => Fin.castSucc_inj.mp h)]
    have heq : ∑ j ∈ R0, (cfg.inst.box j.castSucc).mean = ∑ j ∈ R0, (cfg.vertexBox j).mean :=
      Finset.sum_congr rfl (fun j _ => by rw [cfg.inst_box_vertex])
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j => (cfg.vertexBox j).mean_nonneg)
  linarith [cfg.lemma6_1_sum_means_lt]

lemma thetaTerm_bounds (R0 : Finset (Fin cfg.n)) :
    cfg.T - 1 < cfg.thetaTerm R0 ∧ cfg.thetaTerm R0 ≤ cfg.T := by
  have hd0pos : 0 < cfg.d0 ^ R0.card := pow_pos cfg.d0_pos _
  have hd0le : cfg.d0 ^ R0.card ≤ 1 := pow_le_one₀ (le_of_lt cfg.d0_pos) cfg.d0_le_one
  have hK0 := cfg.KWW_embedV_eq R0 le_rfl (by rw [cfg.m1_eq]; linarith [cfg.M_rat_ge_two])
  have hK0_nonneg : 0 ≤ KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) 0 := by
    unfold KWW
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (subProb_nonneg _ _ ω) (le_fold_max_init _ 0 _))
  have hK0_lt : KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) 0 < 1 := cfg.KWW_embedV_zero_le R0
  have hθ_eq : cfg.thetaTerm R0 =
      (cfg.T - KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) 0) / cfg.d0 ^ R0.card := by
    rw [hK0, sub_zero]
    have hsum := cfg.sum_FprodM_div_d0 R0
    unfold thetaTerm
    have hinv : (1 + cfg.delta * cfg.y) ^ R0.card = 1 / cfg.d0 ^ R0.card := by
      rw [← cfg.inv_d0_eq, one_div_pow]
    rw [hinv, add_assoc, ← hsum]
    have hdne : cfg.d0 ^ R0.card ≠ 0 := ne_of_gt hd0pos
    field_simp [hdne]
    ring
  have hT_gt1 : 1 < cfg.T := by linarith [cfg.T_bounds.1, cfg.M_rat_ge_two]
  have hnum_pos : 0 < cfg.T - KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) 0 := by linarith
  have hlow : cfg.T - 1 < cfg.thetaTerm R0 := by
    rw [hθ_eq, lt_div_iff₀ hd0pos]
    have h1 : (cfg.T - 1) * cfg.d0 ^ R0.card ≤ (cfg.T - 1) * 1 :=
      mul_le_mul_of_nonneg_left hd0le (by linarith)
    linarith
  have hhigh : cfg.thetaTerm R0 ≤ cfg.T := by
    have hKT := cfg.KWW_embedV_eq R0 (by linarith) (le_of_lt cfg.T_bounds.2.2)
    have hKT_ge : cfg.T ≤ KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) cfg.T := by
      unfold KWW
      calc
        cfg.T = (∑ ω : SubOutcome cfg.inst (cfg.embedV R0), subProb cfg.inst (cfg.embedV R0) ω) * cfg.T := by
          rw [sum_subProb, one_mul]
        _ = ∑ ω : SubOutcome cfg.inst (cfg.embedV R0), subProb cfg.inst (cfg.embedV R0) ω * cfg.T :=
          Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum (fun ω _ =>
            mul_le_mul_of_nonneg_left (le_fold_max_init _ cfg.T _) (subProb_nonneg _ _ ω))
    have hdiff : KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) cfg.T =
        KWW cfg.inst cfg.sigmaVec (cfg.embedV R0) 0 + cfg.T * cfg.d0 ^ R0.card := by
      rw [hKT, hK0]; ring
    rw [hθ_eq, div_le_iff₀ hd0pos]
    linarith
  exact ⟨hlow, hhigh⟩

lemma theta0_bounds (R0 : Finset (Fin cfg.n)) :
    3 * (cfg.M : ℚ) + 3 < cfg.theta0 R0 ∧
    cfg.theta0 R0 ≤ cfg.thetaTerm R0 ∧
    cfg.thetaTerm R0 ≤ cfg.T ∧
    cfg.T < cfg.m1 := by
  have hterm := cfg.thetaTerm_bounds R0
  have hT := cfg.T_bounds
  have hsub := cfg.thetaTerm_sub_theta0 R0
  have hd0_le_one : cfg.d0 ≤ 1 := cfg.d0_le_one
  have hR0_le : R0.card ≤ cfg.n := by
    calc
      R0.card ≤ (Finset.univ : Finset (Fin cfg.n)).card := Finset.card_le_univ R0
      _ = cfg.n := Finset.card_fin cfg.n
  have hDall_le : cfg.Dall ≤ cfg.d0 ^ R0.card :=
    pow_le_pow_of_le_one (le_of_lt cfg.d0_pos) hd0_le_one hR0_le
  have hinv_ge : 1 / cfg.d0 ^ R0.card ≤ 1 / cfg.Dall :=
    one_div_le_one_div_of_le (by linarith [cfg.lemma6_2_Dall_gt.2]) hDall_le
  have hlam_pos : 0 < cfg.lam := by rw [cfg.lam_eq]; linarith [cfg.M_rat_ge_two]
  have hle : cfg.theta0 R0 ≤ cfg.thetaTerm R0 := by nlinarith
  have hinv1 : 1 ≤ 1 / cfg.d0 ^ R0.card :=
    one_le_one_div (pow_pos cfg.d0_pos _) (pow_le_one₀ (le_of_lt cfg.d0_pos) hd0_le_one)
  have hgap_lt : cfg.thetaTerm R0 - cfg.theta0 R0 < 1 := by
    have h1 : cfg.thetaTerm R0 - cfg.theta0 R0 ≤ cfg.lam * (1 / cfg.Dall - 1) := by
      rw [hsub]; nlinarith
    have h2 : cfg.lam * (1 / cfg.Dall - 1) < cfg.lam * (2 * cfg.delta * cfg.y * cfg.n) :=
      mul_lt_mul_of_pos_left cfg.lemma6_2_inv_Dall hlam_pos
    have h3 : cfg.lam * (2 * cfg.delta * cfg.y * cfg.n) < 1 := by
      unfold delta
      rw [cfg.Ddelta_eq, cfg.lam_eq]
      have hM := cfg.M_rat_ge_two
      have hy : (16 : ℚ) ≤ cfg.y := by rw [cfg.y_eq]; linarith
      have hn := cfg.n_rat_ge_four
      have hden : (0 : ℚ) < (2 * cfg.M + 1) * cfg.y ^ 2 * (cfg.n : ℚ) ^ 2 := by positivity
      have hsimp :
          (2 * (cfg.M : ℚ) + 2) *
              (2 * (1 / ((2 * (cfg.M : ℚ) + 1) * cfg.y ^ 3 * (cfg.n : ℚ) ^ 3)) * cfg.y * cfg.n) =
            (4 * cfg.M + 4) / ((2 * cfg.M + 1) * cfg.y ^ 2 * (cfg.n : ℚ) ^ 2) := by
        have hyne : cfg.y ≠ 0 := ne_of_gt cfg.y_pos
        have hnne : (cfg.n : ℚ) ≠ 0 := by linarith
        have hmne : (2 * (cfg.M : ℚ) + 1) ≠ 0 := by linarith
        field_simp [hyne, hnne, hmne]; ring
      rw [hsimp, div_lt_one hden]
      have hyn : (4096 : ℚ) ≤ cfg.y ^ 2 * (cfg.n : ℚ) ^ 2 := by
        nlinarith [sq_nonneg (cfg.y - 16), sq_nonneg ((cfg.n : ℚ) - 4)]
      nlinarith
    linarith
  exact ⟨by linarith, hle, hterm.2, hT.2.2⟩

lemma thetaAt_bounds {R R0 : Finset (Fin cfg.n)} (hsub : R0 ⊆ R) :
    cfg.theta0 R0 ≤ cfg.thetaAt R R0 ∧ cfg.thetaAt R R0 ≤ cfg.thetaTerm R0 := by
  have hd0_le_one : cfg.d0 ≤ 1 := cfg.d0_le_one
  have h1 : R0.card ≤ R.card := Finset.card_le_card hsub
  have h2 : R.card ≤ cfg.n := by
    calc R.card ≤ (Finset.univ : Finset (Fin cfg.n)).card := Finset.card_le_univ R
      _ = cfg.n := Finset.card_fin cfg.n
  have hpow1 : cfg.d0 ^ R.card ≤ cfg.d0 ^ R0.card :=
    pow_le_pow_of_le_one (le_of_lt cfg.d0_pos) hd0_le_one h1
  have hpow2 : cfg.Dall ≤ cfg.d0 ^ R.card :=
    pow_le_pow_of_le_one (le_of_lt cfg.d0_pos) hd0_le_one h2
  have hinv1 : 1 / cfg.d0 ^ R0.card ≤ 1 / cfg.d0 ^ R.card :=
    one_div_le_one_div_of_le (pow_pos cfg.d0_pos _) hpow1
  have hinv2 : 1 / cfg.d0 ^ R.card ≤ 1 / cfg.Dall :=
    one_div_le_one_div_of_le (by linarith [cfg.lemma6_2_Dall_gt.2]) hpow2
  have hlam : 0 < cfg.lam := by rw [cfg.lam_eq]; linarith [cfg.M_rat_ge_two]
  unfold thetaAt
  have hsub0 := cfg.thetaTerm_sub_theta0 R0
  exact ⟨by nlinarith, by nlinarith⟩

lemma lemma7_2_W_thetaTerm (R0 : Finset (Fin cfg.n)) :
    W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R0)) (cfg.thetaTerm R0) = cfg.backupBox.mean := by
  have htb := cfg.thetaTerm_bounds R0
  have hT := cfg.T_bounds
  have h0 : 0 ≤ cfg.thetaTerm R0 := by linarith [cfg.M_rat_ge_two]
  have hm1 : cfg.thetaTerm R0 ≤ cfg.m1 := le_of_lt (lt_of_le_of_lt htb.2 hT.2.2)
  rw [cfg.W_insert_backup_eq R0 h0 hm1, cfg.backupBox_mean_alt]
  have hsum := cfg.sum_FprodM_div_d0 R0
  have hdne : cfg.d0 ^ R0.card ≠ 0 := pow_ne_zero _ (ne_of_gt cfg.d0_pos)
  have hinv : (1 + cfg.delta * cfg.y) ^ R0.card = 1 / cfg.d0 ^ R0.card := by
    rw [← cfg.inv_d0_eq, one_div_pow]
  have hinner :
      cfg.sigma - (cfg.m1 - cfg.thetaTerm R0) * cfg.d0 ^ R0.card -
          ∑ r ∈ Finset.range (2 * cfg.M + 1), cfg.FprodM R0 r = cfg.T := by
    unfold thetaTerm
    rw [hinv, add_assoc, ← hsum]
    field_simp [hdne]
    ring
  rw [hinner]

lemma W_insert_backup_diff (R : Finset (Fin cfg.n)) {a b : ℚ}
    (ha0 : 0 ≤ a) (ham1 : a ≤ cfg.m1) (hb0 : 0 ≤ b) (hbm1 : b ≤ cfg.m1) :
    W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R)) b -
        W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R)) a =
      (1 / 2) * cfg.d0 ^ R.card * (b - a) := by
  rw [cfg.W_insert_backup_eq R hb0 hbm1, cfg.W_insert_backup_eq R ha0 ham1]
  ring

lemma penalty_with_backup (S' : Finset (Fin (cfg.n + 1))) (hbS' : Fin.last cfg.n ∈ S')
    (p θ : ℚ) (hpB : p ≤ cfg.B) (hθ0 : 0 ≤ θ) (hθm1 : θ ≤ cfg.m1) :
    (∑ ω' : SubOutcome cfg.inst S',
      subProb cfg.inst S' ω' *
        max (min p (S'.attach.fold max θ
          (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) - cfg.sigma) 0) =
    (1 / 2) * max (p - cfg.sigma) 0 := by
  rw [subExpect_split cfg.inst hbS']
  simp_rw [fold_attach_split cfg.inst cfg.sigmaVec hbS' θ, cfg.sigmaVec_backup]
  rw [← (cfg.inst.box (Fin.last cfg.n)).expect_eq_sum_fin (fun xb =>
    ∑ ω'' : SubOutcome cfg.inst (S'.erase (Fin.last cfg.n)),
      subProb cfg.inst (S'.erase (Fin.last cfg.n)) ω'' *
        max (min p (max (min xb (cfg.H - cfg.T))
          ((S'.erase (Fin.last cfg.n)).attach.fold max θ
            (fun i => min (subPrize cfg.inst ω'' i.1 i.2) (cfg.sigmaVec i.1)))) - cfg.sigma) 0)]
  rw [cfg.inst_box_backup, cfg.backupBox_expect]
  have h0_lt : 0 ≤ cfg.H - cfg.T := by
    have := cfg.sigmaBackup_gt_B; rw [cfg.B_eq] at this; linarith [cfg.M_rat_ge_two]
  have hT_pos : 0 ≤ cfg.T := by linarith [cfg.T_bounds.1, cfg.M_rat_ge_two]
  have hlow :
      ∑ ω'' : SubOutcome cfg.inst (S'.erase (Fin.last cfg.n)),
          subProb cfg.inst (S'.erase (Fin.last cfg.n)) ω'' *
            max (min p (max (min 0 (cfg.H - cfg.T))
              ((S'.erase (Fin.last cfg.n)).attach.fold max θ
                (fun i => min (subPrize cfg.inst ω'' i.1 i.2) (cfg.sigmaVec i.1)))) - cfg.sigma) 0 = 0 := by
    refine Finset.sum_eq_zero (fun ω'' _ => ?_)
    have hZle : (S'.erase (Fin.last cfg.n)).attach.fold max θ
        (fun i => min (subPrize cfg.inst ω'' i.1 i.2) (cfg.sigmaVec i.1)) ≤ cfg.sigma := by
      apply fold_max_le (le_trans hθm1 (le_of_lt cfg.m1_lt_sigma))
      intro ⟨i, hi⟩ _
      have hne : i ≠ Fin.last cfg.n := (Finset.mem_erase.mp hi).1
      have hlt : i.val < cfg.n := by
        have h1 := i.isLt
        have h2 : i.val ≠ cfg.n := fun h => hne (Fin.ext h)
        omega
      have hsig : cfg.sigmaVec i = cfg.sigma := by simp [sigmaVec, hlt]
      rw [hsig]
      exact min_le_right _ _
    have hmax_le : max (min 0 (cfg.H - cfg.T))
        ((S'.erase (Fin.last cfg.n)).attach.fold max θ
          (fun i => min (subPrize cfg.inst ω'' i.1 i.2) (cfg.sigmaVec i.1))) ≤ cfg.sigma := by
      rw [min_eq_left h0_lt]
      exact max_le (by linarith [cfg.m1_lt_sigma, hθ0, hθm1]) hZle
    have hmin_le : min p _ ≤ cfg.sigma := le_trans (min_le_right _ _) hmax_le
    rw [max_eq_right (by linarith), mul_zero]
  have hhigh :
      ∑ ω'' : SubOutcome cfg.inst (S'.erase (Fin.last cfg.n)),
          subProb cfg.inst (S'.erase (Fin.last cfg.n)) ω'' *
            max (min p (max (min cfg.H (cfg.H - cfg.T))
              ((S'.erase (Fin.last cfg.n)).attach.fold max θ
                (fun i => min (subPrize cfg.inst ω'' i.1 i.2) (cfg.sigmaVec i.1)))) - cfg.sigma) 0 =
        max (p - cfg.sigma) 0 := by
    have hpt : ∀ ω'' : SubOutcome cfg.inst (S'.erase (Fin.last cfg.n)),
        max (min p (max (min cfg.H (cfg.H - cfg.T))
          ((S'.erase (Fin.last cfg.n)).attach.fold max θ
            (fun i => min (subPrize cfg.inst ω'' i.1 i.2) (cfg.sigmaVec i.1)))) - cfg.sigma) 0 =
        max (p - cfg.sigma) 0 := by
      intro ω''
      have hHmin : min cfg.H (cfg.H - cfg.T) = cfg.H - cfg.T := min_eq_right (by linarith)
      rw [hHmin]
      have hp_le : p ≤ max (cfg.H - cfg.T)
          ((S'.erase (Fin.last cfg.n)).attach.fold max θ
            (fun i => min (subPrize cfg.inst ω'' i.1 i.2) (cfg.sigmaVec i.1))) :=
        le_trans (le_trans hpB (le_of_lt cfg.sigmaBackup_gt_B)) (le_max_left _ _)
      rw [min_eq_left hp_le]
    simp_rw [hpt, ← Finset.sum_mul, sum_subProb, one_mul]
  rw [hlow, hhigh]
  ring

lemma W_step_vertex {R : Finset (Fin cfg.n)} {j : Fin cfg.n} (hj : j ∉ R)
    {θ : ℚ} (hθ0 : 0 ≤ θ) (hθm1 : θ ≤ cfg.m1) :
    -(cfg.vertexBox j).cost +
        (cfg.vertexBox j).expect (fun x =>
          W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R)) (max θ x)) =
      W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV (insert j R))) θ -
        (1 / 2) * (cfg.vertexBox j).cost := by
  let S := insert (Fin.last cfg.n) (cfg.embedV (insert j R))
  have hjS : j.castSucc ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_insert_self j R))
  have herase : S.erase j.castSucc = insert (Fin.last cfg.n) (cfg.embedV R) := by
    rw [cfg.embedV_erase (insert j R) j, Finset.erase_insert hj]
  have hstep := lemma3_W_step cfg.inst cfg.sigmaVec hjS (fun i _ => cfg.all_isReservation i) θ
  rw [herase, cfg.inst_box_vertex, cfg.sigmaVec_vertex] at hstep
  rw [hstep]
  congr 1
  have hpen_eq : ∀ p ∈ (cfg.vertexBox j).outcomes,
      (∑ ω' : SubOutcome cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R)),
        subProb cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R)) ω' *
          max (min p.1 ((insert (Fin.last cfg.n) (cfg.embedV R)).attach.fold max θ
            (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) - cfg.sigma) 0) =
      (1 / 2) * max (p.1 - cfg.sigma) 0 :=
    fun p hp => cfg.penalty_with_backup (insert (Fin.last cfg.n) (cfg.embedV R))
      (Finset.mem_insert_self _ _) p.1 θ (cfg.vertexBox_prize_le_B j hp) hθ0 hθm1
  rw [(cfg.vertexBox j).expect_congr (g := fun x => (1 / 2) * max (x - cfg.sigma) 0) hpen_eq,
    (cfg.vertexBox j).expect_mul_left, cfg.vertexBox_isReservation j]

lemma thetaAt_step {R R0 : Finset (Fin cfg.n)} {j : Fin cfg.n} (hj : j ∉ R) :
    cfg.thetaAt (insert j R) R0 =
      cfg.thetaAt R R0 - (cfg.vertexBox j).cost / cfg.d0 ^ (insert j R).card := by
  unfold thetaAt vertexBox
  dsimp only
  rw [Finset.card_insert_of_notMem hj, pow_succ]
  have hd0ne : cfg.d0 ≠ 0 := ne_of_gt cfg.d0_pos
  have hpne : cfg.d0 ^ R.card ≠ 0 := pow_ne_zero _ hd0ne
  field_simp [hd0ne, hpne]
  ring

lemma evalOn_cast_eq {N : ℕ} (inst : Instance N) (openedVal : Fin N → ℚ)
    {S₁ S₂ : Finset (Fin N)} (h : S₁ = S₂) (π : DetPolicy S₁) :
    evalOn inst openedVal (h ▸ π) = evalOn inst openedVal π := by
  subst h; rfl

/-- **Lemma 7(3):** For every `R0 ⊆ Finset.univ`, there exists a deterministic policy attaining
    `W([n+1], θ_0(R0)) = W([n+1], 0) + (1/2) * D_all * θ_0(R0)`. -/
lemma exists_policy_eq_W_thetaAt (R0 : Finset (Fin cfg.n)) :
    ∀ (m : ℕ) (R : Finset (Fin cfg.n)), R0 ⊆ R → (R \ R0).card = m →
      ∃ π : DetPolicy (insert (Fin.last cfg.n) (cfg.embedV R)),
        evalOn cfg.inst (fun _ => 0) π =
          W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R)) (cfg.thetaAt R R0)
  | 0, R, hsub, hm => by
    have hdiff : R \ R0 = ∅ := Finset.card_eq_zero.mp hm
    have hReq : R = R0 := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hdiff) hsub
    subst hReq
    refine ⟨.stopBox (Fin.last cfg.n), ?_⟩
    simp only [evalOn, Finset.mem_insert_self, ↓reduceIte, cfg.inst_box_backup,
      cfg.thetaAt_self, cfg.lemma7_2_W_thetaTerm]
  | m + 1, R, hsub, hm => by
    have hne : (R \ R0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hjdiff⟩ := hne
    have hjR : j ∈ R := (Finset.mem_sdiff.mp hjdiff).1
    have hjR0 : j ∉ R0 := (Finset.mem_sdiff.mp hjdiff).2
    let R' := R.erase j
    have hsub' : R0 ⊆ R' := Finset.subset_erase.mpr ⟨hsub, hjR0⟩
    have hm' : (R' \ R0).card = m := by
      have heq : R' \ R0 = (R \ R0).erase j := by
        ext x; simp only [R', Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hjdiff]; omega
    obtain ⟨π0, hπ0⟩ := exists_policy_eq_W_thetaAt R0 m R' hsub' hm'
    have hjS : j.castSucc ∈ insert (Fin.last cfg.n) (cfg.embedV R) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hjR)
    have herase : (insert (Fin.last cfg.n) (cfg.embedV R)).erase j.castSucc =
        insert (Fin.last cfg.n) (cfg.embedV R') := cfg.embedV_erase R j
    have hnext : ∀ x : ℚ, ∃ πx : DetPolicy ((insert (Fin.last cfg.n) (cfg.embedV R)).erase j.castSucc),
        (x = 0 → evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc x) πx =
          W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R')) (cfg.thetaAt R' R0)) ∧
        (cfg.m1 ≤ x → evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc x) πx =
          W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R')) x) := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨herase.symm ▸ π0, ?_, fun h => by linarith [cfg.m1_eq, cfg.M_rat_ge_two]⟩
        intro _
        have hupd : Function.update (fun _ : Fin (cfg.n + 1) => (0 : ℚ)) j.castSucc 0 = fun _ => 0 := by
          funext i; by_cases hi : i = j.castSucc <;> simp [hi]
        rw [hupd, evalOn_cast_eq cfg.inst _ herase.symm π0, hπ0]
      · by_cases hxm1 : cfg.m1 ≤ x
        · have hxnonneg : 0 ≤ x := by linarith [cfg.m1_eq, cfg.M_rat_ge_two]
          obtain ⟨πx, _, hπx⟩ := exists_obligPolicy_eq_W cfg.inst
            ((insert (Fin.last cfg.n) (cfg.embedV R)).erase j.castSucc).card
            ((insert (Fin.last cfg.n) (cfg.embedV R)).erase j.castSucc) rfl
            (Function.update (fun _ => 0) j.castSucc x) x hxnonneg
            (Or.inr ⟨j.castSucc, Finset.notMem_erase _ _, by simp⟩)
          refine ⟨πx, fun h => absurd h hx0, fun _ => ?_⟩
          rw [hπx, herase]
        · exact ⟨.stopNone, fun h => absurd h hx0, fun h => absurd h hxm1⟩
    choose next hnext0 hnextm using hnext
    refine ⟨.inspect j.castSucc hjS next, ?_⟩
    unfold evalOn
    rw [cfg.inst_box_vertex]
    have hθ' := cfg.thetaAt_bounds hsub'
    have hθ0_b := cfg.theta0_bounds R0
    have hθ'0 : 0 ≤ cfg.thetaAt R' R0 := by linarith [cfg.M_rat_ge_two]
    have hθ'm1 : cfg.thetaAt R' R0 ≤ cfg.m1 := le_of_lt (lt_of_le_of_lt hθ'.2 (lt_of_le_of_lt hθ0_b.2.2.1 hθ0_b.2.2.2))
    have hexp_eq :
        (cfg.vertexBox j).expect (fun x =>
          evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc x) (next x)) =
        (cfg.vertexBox j).expect (fun x =>
          W cfg.inst (insert (Fin.last cfg.n) (cfg.embedV R')) (max (cfg.thetaAt R' R0) x)) := by
      refine (cfg.vertexBox j).expect_congr (fun p hp => ?_)
      by_cases hp0 : p.1 = 0
      · rw [hnext0 p.1 hp0, hp0, max_eq_left hθ'0]
      · have hpm1 := cfg.vertexBox_nonzero_ge_m1 j hp hp0
        rw [hnextm p.1 hpm1, max_eq_right (le_trans hθ'm1 hpm1)]
    rw [hexp_eq]
    have hRins : insert j R' = R := Finset.insert_erase hjR
    have hjR' : j ∉ R' := Finset.notMem_erase j R
    have hstep := cfg.W_step_vertex hjR' hθ'0 hθ'm1
    rw [hRins] at hstep
    rw [hstep]
    have hθR := cfg.thetaAt_bounds hsub
    have hθR0 : 0 ≤ cfg.thetaAt R R0 := by linarith [cfg.M_rat_ge_two]
    have hθRm1 : cfg.thetaAt R R0 ≤ cfg.m1 := le_of_lt (lt_of_le_of_lt hθR.2 (lt_of_le_of_lt hθ0_b.2.2.1 hθ0_b.2.2.2))
    have hdiff := cfg.W_insert_backup_diff R hθR0 hθRm1 hθ'0 hθ'm1
    have hthstep := cfg.thetaAt_step (R := R') (R0 := R0) hjR'
    rw [hRins] at hthstep
    have hdne : cfg.d0 ^ R.card ≠ 0 := pow_ne_zero _ (ne_of_gt cfg.d0_pos)
    have halg : (1 / 2) * cfg.d0 ^ R.card * (cfg.thetaAt R' R0 - cfg.thetaAt R R0) =
        (1 / 2) * (cfg.vertexBox j).cost := by
      rw [hthstep]
      field_simp [hdne]
      ring
    linarith

lemma lemma7_3_exists_policy (R0 : Finset (Fin cfg.n)) :
    ∃ π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))),
      evalDet cfg.inst π = W cfg.inst Finset.univ (cfg.theta0 R0) ∧
      W cfg.inst Finset.univ (cfg.theta0 R0) =
        W cfg.inst Finset.univ 0 + (1 / 2) * cfg.Dall * cfg.theta0 R0 := by
  obtain ⟨π, hπ⟩ := cfg.exists_policy_eq_W_thetaAt R0 (Finset.univ \ R0).card Finset.univ
    (Finset.subset_univ R0) rfl
  refine ⟨cfg.embedV_univ ▸ π, ?_, ?_⟩
  · rw [evalDet_eq_evalOn, evalOn_cast_eq cfg.inst _ cfg.embedV_univ π, hπ,
      cfg.embedV_univ, cfg.thetaAt_univ]
  · have hθ0 := cfg.theta0_bounds R0
    have hdiff := cfg.W_insert_backup_diff Finset.univ le_rfl
      (by rw [cfg.m1_eq]; linarith [cfg.M_rat_ge_two])
      (by linarith [cfg.M_rat_ge_two])
      (le_of_lt (lt_of_le_of_lt hθ0.2.1 (lt_of_le_of_lt hθ0.2.2.1 hθ0.2.2.2)))
    rw [cfg.embedV_univ, Finset.card_univ, Fintype.card_fin] at hdiff
    unfold Dall
    linarith

/-! ### Lemma 8: Exact Quadratic Expansion of `Φ(R0)` and Clique Separation -/

lemma prod_le_prod_rat {α : Type*} [DecidableEq α] (T : Finset α) (f g : α → ℚ)
    (hf0 : ∀ a ∈ T, 0 ≤ f a) (hfg : ∀ a ∈ T, f a ≤ g a) :
    ∏ a ∈ T, f a ≤ ∏ a ∈ T, g a := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf0 a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
    have hih := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

lemma card_offDiag_eq {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = s.card * s.card - s.card := by
  have h1 := Finset.offDiag_card (s := s)
  exact h1

lemma prod_one_add_split (R0 : Finset (Fin cfg.n)) (a : Fin cfg.n → ℚ)
    (ha0 : ∀ j ∈ R0, 0 ≤ a j) (hay : ∀ j ∈ R0, a j ≤ cfg.y) :
    ∃ rem : ℚ,
      (∏ j ∈ R0, (1 + cfg.delta * a j)) =
        1 + cfg.delta * (∑ j ∈ R0, a j) +
          (1 / 2) * cfg.delta ^ 2 * (∑ p ∈ R0.offDiag, a p.1 * a p.2) + rem ∧
      0 ≤ rem ∧ rem ≤ (1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3 := by
  let f : Finset (Fin cfg.n) → ℚ := fun T => cfg.delta ^ T.card * ∏ j ∈ T, a j
  have hexp : ∏ j ∈ R0, (1 + cfg.delta * a j) = ∑ T ∈ R0.powerset, f T := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    unfold f
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  let P0 := R0.powersetCard 0
  let P1 := R0.powersetCard 1
  let P2 := R0.powersetCard 2
  let P3 := R0.powerset.filter (fun T => 3 ≤ T.card)
  have hpart : R0.powerset = P0 ∪ (P1 ∪ (P2 ∪ P3)) := by
    ext T
    simp only [P0, P1, P2, P3, Finset.mem_union, Finset.mem_powerset, Finset.mem_powersetCard,
      Finset.mem_filter]
    constructor
    · intro hT
      by_cases h0 : T.card = 0
      · exact Or.inl ⟨hT, h0⟩
      · by_cases h1 : T.card = 1
        · exact Or.inr (Or.inl ⟨hT, h1⟩)
        · by_cases h2 : T.card = 2
          · exact Or.inr (Or.inr (Or.inl ⟨hT, h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hT, by omega⟩))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd0 : Disjoint P0 (P1 ∪ (P2 ∪ P3)) := by
    rw [Finset.disjoint_left]; intro T h1 h2
    simp only [P0, P1, P2, P3, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_filter] at h1 h2
    omega
  have hd1 : Disjoint P1 (P2 ∪ P3) := by
    rw [Finset.disjoint_left]; intro T h1 h2
    simp only [P1, P2, P3, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_filter] at h1 h2
    omega
  have hd2 : Disjoint P2 P3 := by
    rw [Finset.disjoint_left]; intro T h1 h2
    simp only [P2, P3, Finset.mem_powersetCard, Finset.mem_filter] at h1 h2
    omega
  have hS0 : ∑ T ∈ P0, f T = 1 := by
    simp [P0, f]
  have hS1 : ∑ T ∈ P1, f T = cfg.delta * ∑ j ∈ R0, a j := by
    have hbij : ∑ T ∈ P1, f T = ∑ j ∈ R0, f {j} := by
      refine Finset.sum_bij (fun T hT => (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2).choose)
        ?_ ?_ ?_ ?_
      · intro T hT
        have hspec := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2).choose_spec
        have hsub := (Finset.mem_powersetCard.mp hT).1
        have hmem_of_eq : ∀ (U : Finset (Fin cfg.n)) (x : Fin cfg.n), U = {x} → x ∈ U := by
          rintro _ x rfl; exact Finset.mem_singleton_self x
        exact hsub (hmem_of_eq T _ hspec)
      · intro T₁ hT₁ T₂ hT₂ h
        have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT₂).2).choose_spec
        rw [h1, h2, h]
      · intro j hj
        refine ⟨{j}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hj, Finset.card_singleton j⟩, ?_⟩
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
        exact (Finset.singleton_injective hspec).symm
      · intro T hT
        have hspec := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2).choose_spec
        conv_lhs => rw [hspec]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by simp [f])
  have hS2 : ∑ T ∈ P2, f T = (1 / 2) * cfg.delta ^ 2 * ∑ p ∈ R0.offDiag, a p.1 * a p.2 := by
    have hP2_eq : ∑ T ∈ P2, f T = cfg.delta ^ 2 * ∑ T ∈ P2, ∏ j ∈ T, a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      simp [f, (Finset.mem_powersetCard.mp hT).2]
    have hdouble : ∑ p ∈ R0.offDiag, a p.1 * a p.2 = 2 * ∑ T ∈ P2, ∏ j ∈ T, a j := by
      have hfib : R0.offDiag = P2.biUnion (fun T => R0.offDiag.filter (fun p => ({p.1, p.2} : Finset (Fin cfg.n)) = T)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_offDiag, Finset.mem_biUnion, P2, Finset.mem_powersetCard,
          Finset.mem_filter]
        constructor
        · intro ⟨hi, hj, hij⟩
          refine ⟨{i, j}, ⟨?_, Finset.card_pair hij⟩, ⟨hi, hj, hij⟩, rfl⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rintro ⟨T, _, h, _⟩; exact h
      have hdisj : Set.PairwiseDisjoint (↑P2 : Set (Finset (Fin cfg.n)))
          (fun T => R0.offDiag.filter (fun p => ({p.1, p.2} : Finset (Fin cfg.n)) = T)) := by
        intro T₁ _ T₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have e1 := (Finset.mem_filter.mp hp1).2
        have e2 := (Finset.mem_filter.mp hp2).2
        exact hne (e1.symm.trans e2)
      rw [hfib, Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
      have hiR : i ∈ R0 := (Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self i {j})
      have hjR : j ∈ R0 := (Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      have hfilt : R0.offDiag.filter (fun p => ({p.1, p.2} : Finset (Fin cfg.n)) = {i, j}) =
          {(i, j), (j, i)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, huv⟩, heq⟩
          have hu : u ∈ ({i, j} : Finset (Fin cfg.n)) := by rw [← heq]; exact Finset.mem_insert_self u {v}
          have hv : v ∈ ({i, j} : Finset (Fin cfg.n)) := by
            rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact absurd rfl huv
        · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
          · subst hu; subst hv; exact ⟨⟨hiR, hjR, hij⟩, rfl⟩
          · subst hu; subst hv; exact ⟨⟨hjR, hiR, hij.symm⟩, Finset.pair_comm _ _⟩
      rw [hfilt, Finset.sum_pair (fun h => hij (Prod.mk.inj h).1), Finset.prod_pair hij]
      ring
    rw [hP2_eq, hdouble]; ring
  refine ⟨∑ T ∈ P3, f T, ?_, ?_, ?_⟩
  · rw [hexp, hpart, Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2,
      hS0, hS1, hS2]
    ring
  · refine Finset.sum_nonneg (fun T hT => ?_)
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    exact mul_nonneg (pow_nonneg (le_of_lt cfg.delta_pos) _)
      (Finset.prod_nonneg (fun j hj => ha0 j (hsub hj)))
  · have hδ0 : 0 ≤ cfg.delta := le_of_lt cfg.delta_pos
    have hy0 : 0 ≤ cfg.y := le_of_lt cfg.y_pos
    have hP3_part : P3 = (Finset.Icc 3 R0.card).biUnion (fun t => R0.powersetCard t) := by
      ext T
      simp only [P3, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard]
      constructor
      · intro ⟨hsub, h3⟩
        exact ⟨T.card, ⟨h3, Finset.card_le_card hsub⟩, hsub, rfl⟩
      · rintro ⟨t, ⟨h3, _⟩, hsub, rfl⟩
        exact ⟨hsub, h3⟩
    have hP3_disj : Set.PairwiseDisjoint (↑(Finset.Icc 3 R0.card) : Set ℕ)
        (fun t => R0.powersetCard t) := by
      intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
    have hR0le : R0.card ≤ cfg.n := by
      calc R0.card ≤ (Finset.univ : Finset (Fin cfg.n)).card := Finset.card_le_univ R0
        _ = cfg.n := Finset.card_fin cfg.n
    calc
      ∑ T ∈ P3, f T
          = ∑ t ∈ Finset.Icc 3 R0.card, ∑ T ∈ R0.powersetCard t, f T := by
            rw [hP3_part, Finset.sum_biUnion hP3_disj]
      _ ≤ ∑ t ∈ Finset.Icc 3 R0.card,
            (R0.card.choose t : ℚ) * (cfg.delta * cfg.y) ^ t := by
            refine Finset.sum_le_sum (fun t _ => ?_)
            calc
              ∑ T ∈ R0.powersetCard t, f T
                  ≤ ∑ _ ∈ R0.powersetCard t, (cfg.delta * cfg.y) ^ t := by
                    refine Finset.sum_le_sum (fun T hT => ?_)
                    rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
                    unfold f
                    rw [hcard, mul_pow]
                    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ0 t)
                    calc
                      ∏ j ∈ T, a j ≤ ∏ _ ∈ T, cfg.y :=
                        prod_le_prod_rat T a (fun _ => cfg.y)
                          (fun j hj => ha0 j (hsub hj)) (fun j hj => hay j (hsub hj))
                      _ = cfg.y ^ t := by rw [Finset.prod_const, hcard]
              _ = (R0.card.choose t : ℚ) * (cfg.delta * cfg.y) ^ t := by
                    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.Icc 3 R0.card,
            ((cfg.delta * cfg.y * cfg.n) ^ 3 / 6) * ((1 : ℚ) / 4) ^ (t - 3) := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
            have hch_nat : R0.card.choose t * t.factorial ≤ cfg.n ^ t := by
              have h1 : R0.card.choose t * t.factorial = R0.card.descFactorial t := by
                rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              rw [h1]
              exact le_trans (Nat.descFactorial_le_pow R0.card t) (Nat.pow_le_pow_left hR0le t)
            have hfact_nat : 6 * 2 ^ (t - 3) ≤ t.factorial := six_mul_two_pow_le_factorial t ht3
            have hch_q : (R0.card.choose t : ℚ) ≤ (cfg.n : ℚ) ^ t / (6 * (2 : ℚ) ^ (t - 3)) := by
              have hden : (0 : ℚ) < 6 * (2 : ℚ) ^ (t - 3) := by positivity
              rw [le_div_iff₀ hden]
              have hnat : R0.card.choose t * (6 * 2 ^ (t - 3)) ≤ cfg.n ^ t :=
                le_trans (Nat.mul_le_mul_left _ hfact_nat) hch_nat
              exact_mod_cast hnat
            have hdyn_le : cfg.delta * cfg.y * cfg.n ≤ 1 / 2 := le_of_lt cfg.delta_y_n_lt_half
            have hdyn_nonneg : 0 ≤ cfg.delta * cfg.y * cfg.n := by positivity
            have hpow_n : (cfg.n : ℚ) ^ t = (cfg.n : ℚ) ^ 3 * (cfg.n : ℚ) ^ (t - 3) := by
              rw [← pow_add, show 3 + (t - 3) = t by omega]
            have hpow_dy : (cfg.delta * cfg.y) ^ t =
                (cfg.delta * cfg.y) ^ 3 * (cfg.delta * cfg.y) ^ (t - 3) := by
              rw [← pow_add, show 3 + (t - 3) = t by omega]
            calc
              (R0.card.choose t : ℚ) * (cfg.delta * cfg.y) ^ t
                  ≤ ((cfg.n : ℚ) ^ t / (6 * (2 : ℚ) ^ (t - 3))) * (cfg.delta * cfg.y) ^ t :=
                    mul_le_mul_of_nonneg_right hch_q (pow_nonneg (mul_nonneg hδ0 hy0) t)
              _ = ((cfg.delta * cfg.y * cfg.n) ^ 3 / 6) *
                    ((cfg.delta * cfg.y * cfg.n) / 2) ^ (t - 3) := by
                    rw [hpow_n, hpow_dy, div_pow, mul_pow]
                    ring
              _ ≤ ((cfg.delta * cfg.y * cfg.n) ^ 3 / 6) * ((1 : ℚ) / 4) ^ (t - 3) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact pow_le_pow_left₀ (by positivity) (by linarith) (t - 3)
      _ ≤ ((cfg.delta * cfg.y * cfg.n) ^ 3 / 6) * (4 / 3) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbij : ∑ t ∈ Finset.Icc 3 R0.card, ((1 : ℚ) / 4) ^ (t - 3) ≤
                ∑ k ∈ Finset.range (R0.card + 1), ((1 : ℚ) / 4) ^ k := by
              have hsub : (Finset.Icc 3 R0.card).image (fun t => t - 3) ⊆ Finset.range (R0.card + 1) := by
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
                rw [Finset.mem_Icc] at ht
                rw [Finset.mem_range]; omega
              have hinj : Set.InjOn (fun t : ℕ => t - 3) (Finset.Icc 3 R0.card) := by
                intro t₁ ht₁ t₂ ht₂ heq
                rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
                dsimp only at heq
                omega
              rw [← Finset.sum_image (f := fun k => ((1 : ℚ) / 4) ^ k) (g := fun t => t - 3)
                (fun x hx y hy h => hinj hx hy h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            exact le_trans hbij (geom_sum_quarter_le (R0.card + 1))
      _ ≤ (1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3 := by
            have hcube : 0 ≤ (cfg.delta * cfg.y * cfg.n) ^ 3 := by positivity
            linarith

/-- Constant `C_0` in Lemma 8 (independent of `R0`). -/
def C0 : ℚ := 2 * cfg.M + 1 - cfg.A + (1 / 2) * cfg.delta ^ 2 * cfg.alpha2 * (cfg.k : ℚ) ^ 2

/-- Directed induced edge count `2 * e(R0)` inside `R0`. -/
def dirEdges (R0 : Finset (Fin cfg.n)) : ℕ :=
  (R0.offDiag.filter (fun p => cfg.G.adj p.1 p.2 = true)).card

lemma sum_w_linear (j : Fin cfg.n) :
    (∑ r : Fin (2 * cfg.M), cfg.w j r) + cfg.wTop = cfg.Lpos := by
  have h1 : ∑ r : Fin (2 * cfg.M), cfg.w j r =
      2 * (∑ r ∈ Finset.range (2 * cfg.M), ((r : ℚ) + 1)) +
        ∑ r : Fin (2 * cfg.M), (cfg.inc j r : ℚ) := by
    unfold w wNat
    simp_rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun r => ((r : ℚ) + 1)) (2 * cfg.M)]
  rw [h1, sum_range_succ_rat, cfg.sum_inc_eq_two_mul_d, cfg.wTop_eq, cfg.Lpos_eq]
  ring

lemma sum_w_quad {i j : Fin cfg.n} (hij : i ≠ j) :
    (∑ r : Fin (2 * cfg.M), cfg.w i r * cfg.w j r) + cfg.wTop ^ 2 =
      cfg.Qpos + if cfg.G.adj i j = true then 2 else 0 := by
  have hterm : ∀ r : Fin (2 * cfg.M),
      cfg.w i r * cfg.w j r =
        4 * ((r.val : ℚ) + 1) ^ 2 +
          2 * (((r.val : ℚ) + 1) * (cfg.inc i r : ℚ)) +
          2 * (((r.val : ℚ) + 1) * (cfg.inc j r : ℚ)) +
          (cfg.inc i r : ℚ) * (cfg.inc j r : ℚ) := by
    intro r
    unfold w wNat
    push_cast
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((r : ℚ) + 1) ^ 2) (2 * cfg.M),
    sum_range_sq_rat, cfg.sum_row_mul_inc i, cfg.sum_row_mul_inc j, cfg.sum_inc_mul_inc hij]
  unfold Qpos C1 C2
  ring

/-- **Lemma 8 (Exact Quadratic Expansion of `Φ(R0)`):** -/
theorem lemma8_Phi_expansion (R0 : Finset (Fin cfg.n)) :
    |cfg.Phi R0 - (cfg.C0 - (1 / 2) * cfg.delta ^ 2 * cfg.alpha2 * ((R0.card : ℚ) - cfg.k) ^ 2 +
        cfg.delta ^ 2 * (cfg.dirEdges R0 : ℚ))| ≤ (1 / 4) * cfg.delta ^ 2 := by
  -- Expand each of the `2M + 2` products in `Φ(R0)`.
  have hneg := cfg.prod_one_add_split R0 (fun _ => cfg.y)
    (fun _ _ => le_of_lt cfg.y_pos) (fun _ _ => le_rfl)
  obtain ⟨remY, hremY_eq, hremY_0, hremY_le⟩ := hneg
  have htop := cfg.prod_one_add_split R0 (fun _ => cfg.wTop)
    (fun _ _ => by rw [cfg.wTop_eq]; linarith [cfg.M_rat_ge_two])
    (fun _ _ => by rw [cfg.wTop_eq, cfg.y_eq]; linarith)
  obtain ⟨remT, hremT_eq, hremT_0, hremT_le⟩ := htop
  have hrows : ∀ r : Fin (2 * cfg.M), ∃ rem : ℚ,
      (∏ j ∈ R0, (1 + cfg.delta * cfg.w j r)) =
        1 + cfg.delta * (∑ j ∈ R0, cfg.w j r) +
          (1 / 2) * cfg.delta ^ 2 * (∑ p ∈ R0.offDiag, cfg.w p.1 r * cfg.w p.2 r) + rem ∧
      0 ≤ rem ∧ rem ≤ (1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3 := by
    intro r
    apply cfg.prod_one_add_split R0 (fun j => cfg.w j r)
    · intro j _; unfold w; exact Nat.cast_nonneg _
    · intro j _; unfold w wNat inc; rw [cfg.y_eq]
      have hr : (r.val : ℚ) + 1 ≤ 2 * cfg.M := by exact_mod_cast (by omega : r.val + 1 ≤ 2 * cfg.M)
      split_ifs <;> (push_cast; linarith)
  choose remR hremR_eq hremR_0 hremR_le using hrows
  let E3 : ℚ := -cfg.A * remY + (∑ r : Fin (2 * cfg.M), remR r) + remT
  have hPhi_eq :
      cfg.Phi R0 - (cfg.C0 - (1 / 2) * cfg.delta ^ 2 * cfg.alpha2 * ((R0.card : ℚ) - cfg.k) ^ 2 +
        cfg.delta ^ 2 * (cfg.dirEdges R0 : ℚ)) = E3 := by
    unfold Phi
    have hyprod : (1 + cfg.delta * cfg.y) ^ R0.card = ∏ _ ∈ R0, (1 + cfg.delta * cfg.y) := by
      rw [Finset.prod_const]
    have htprod : (1 + cfg.delta * cfg.wTop) ^ R0.card = ∏ _ ∈ R0, (1 + cfg.delta * cfg.wTop) := by
      rw [Finset.prod_const]
    rw [hyprod, htprod, hremY_eq, hremT_eq]
    simp_rw [hremR_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconstR : (∑ _ : Fin (2 * cfg.M), (1 : ℚ)) = 2 * cfg.M := by simp
    have hlinR : (∑ r : Fin (2 * cfg.M), ∑ j ∈ R0, cfg.w j r) + ∑ _ ∈ R0, cfg.wTop =
        (R0.card : ℚ) * cfg.Lpos := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      have hterm : ∀ j ∈ R0, (∑ r : Fin (2 * cfg.M), cfg.w j r) + cfg.wTop = cfg.Lpos :=
        fun j _ => cfg.sum_w_linear j
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hlinY : (∑ _ ∈ R0, cfg.y) = (R0.card : ℚ) * cfg.y := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hquadY : (∑ _ ∈ R0.offDiag, cfg.y * cfg.y) =
        (R0.card : ℚ) * ((R0.card : ℚ) - 1) * cfg.y ^ 2 := by
      rw [Finset.sum_const, card_offDiag_eq, nsmul_eq_mul]
      have hsub : ((R0.card * R0.card - R0.card : ℕ) : ℚ) =
          (R0.card : ℚ) * ((R0.card : ℚ) - 1) := by
        have hle : R0.card ≤ R0.card * R0.card := Nat.le_mul_self R0.card
        rw [Nat.cast_sub hle, Nat.cast_mul]; ring
      rw [hsub]; ring
    have hquadR :
        (∑ r : Fin (2 * cfg.M), ∑ p ∈ R0.offDiag, cfg.w p.1 r * cfg.w p.2 r) +
          ∑ _ ∈ R0.offDiag, cfg.wTop * cfg.wTop =
        (R0.card : ℚ) * ((R0.card : ℚ) - 1) * cfg.Qpos + 2 * (cfg.dirEdges R0 : ℚ) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      have hterm : ∀ p ∈ R0.offDiag,
          (∑ r : Fin (2 * cfg.M), cfg.w p.1 r * cfg.w p.2 r) + cfg.wTop * cfg.wTop =
            cfg.Qpos + if cfg.G.adj p.1 p.2 = true then 2 else 0 := by
        intro p hp
        rw [← sq]
        exact cfg.sum_w_quad (Finset.mem_offDiag.mp hp).2.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        card_offDiag_eq, nsmul_eq_mul]
      have hsub : ((R0.card * R0.card - R0.card : ℕ) : ℚ) =
          (R0.card : ℚ) * ((R0.card : ℚ) - 1) := by
        have hle : R0.card ≤ R0.card * R0.card := Nat.le_mul_self R0.card
        rw [Nat.cast_sub hle, Nat.cast_mul]; ring
      have hdir : ∑ p ∈ R0.offDiag, (if cfg.G.adj p.1 p.2 = true then (2 : ℚ) else 0) =
          2 * (cfg.dirEdges R0 : ℚ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        unfold dirEdges; ring
      rw [hsub, hdir]
    have hAkey := cfg.A_key_identity
    have hα2 : cfg.Qpos - cfg.A * cfg.y ^ 2 = -cfg.alpha2 := by unfold alpha2; ring
    have hsumR_lin : (∑ r : Fin (2 * cfg.M), ∑ j ∈ R0, cfg.w j r) =
        (R0.card : ℚ) * cfg.Lpos - ∑ _ ∈ R0, cfg.wTop := by linarith
    have hsumR_quad : (∑ r : Fin (2 * cfg.M), ∑ p ∈ R0.offDiag, cfg.w p.1 r * cfg.w p.2 r) =
        (R0.card : ℚ) * ((R0.card : ℚ) - 1) * cfg.Qpos + 2 * (cfg.dirEdges R0 : ℚ) -
          ∑ _ ∈ R0.offDiag, cfg.wTop * cfg.wTop := by linarith
    have hquadY_alt : cfg.y * ∑ _ ∈ R0.offDiag, cfg.y =
        (R0.card : ℚ) * ((R0.card : ℚ) - 1) * cfg.y ^ 2 := by
      rw [Finset.mul_sum]; exact hquadY
    have hquadT_alt : cfg.wTop * ∑ _ ∈ R0.offDiag, cfg.wTop =
        ∑ _ ∈ R0.offDiag, cfg.wTop * cfg.wTop := by
      rw [Finset.mul_sum]
    rw [hconstR, hlinY, hquadY_alt, hquadT_alt, hsumR_lin, hsumR_quad]
    unfold C0 E3
    have hLpos : cfg.Lpos = cfg.A * cfg.y + cfg.delta * cfg.alpha2 * ((cfg.k : ℚ) - 1 / 2) := by linarith
    have hQpos : cfg.Qpos = cfg.A * cfg.y ^ 2 - cfg.alpha2 := by linarith
    rw [hLpos, hQpos]
    ring
  rw [hPhi_eq, abs_le]
  have h53 := cfg.lemma5_3
  have hApos : 0 < cfg.A := lt_trans h53.1 h53.2.1
  have hAlt : cfg.A < 2 * cfg.M + 1 := lt_trans (lt_of_lt_of_le h53.2.2.1 h53.2.2.2.1) h53.2.2.2.2
  have hsumR_nonneg : 0 ≤ ∑ r : Fin (2 * cfg.M), remR r := Finset.sum_nonneg (fun r _ => hremR_0 r)
  have hsumR_le : ∑ r : Fin (2 * cfg.M), remR r ≤
      (2 * cfg.M : ℚ) * ((1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3) := by
    calc
      ∑ r : Fin (2 * cfg.M), remR r
          ≤ ∑ _ : Fin (2 * cfg.M), ((1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3) :=
            Finset.sum_le_sum (fun r _ => hremR_le r)
      _ = (2 * cfg.M : ℚ) * ((1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hcube_eq : (2 * (cfg.M : ℚ) + 1) * ((1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3) =
      (1 / 4) * cfg.delta ^ 2 := by
    unfold delta
    rw [cfg.Ddelta_eq]
    have hM := cfg.M_rat_ge_two
    have hy := cfg.y_pos
    have hn := cfg.n_rat_ge_four
    have hmne : (2 * (cfg.M : ℚ) + 1) ≠ 0 := by linarith
    have hyne : cfg.y ≠ 0 := ne_of_gt hy
    have hnne : (cfg.n : ℚ) ≠ 0 := by linarith
    field_simp [hmne, hyne, hnne]
  constructor
  · have h1 : -(2 * (cfg.M : ℚ) + 1) * ((1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3) ≤ -cfg.A * remY := by
      have hArem : cfg.A * remY ≤ (2 * cfg.M + 1) * ((1 / 4) * (cfg.delta * cfg.y * cfg.n) ^ 3) :=
        mul_le_mul (le_of_lt hAlt) hremY_le hremY_0 (by linarith [cfg.M_rat_ge_two])
      linarith
    dsimp only [E3]
    linarith
  · have hArem : 0 ≤ cfg.A * remY := mul_nonneg (le_of_lt hApos) hremY_0
    dsimp only [E3]
    linarith

lemma dirEdges_le_two_mul_M (R0 : Finset (Fin cfg.n)) : cfg.dirEdges R0 ≤ 2 * cfg.M := by
  rw [cfg.two_mul_M]
  have hsub : R0.offDiag.filter (fun p => cfg.G.adj p.1 p.2 = true) ⊆
      Finset.univ.filter (fun p : Fin cfg.n × Fin cfg.n => cfg.G.adj p.1 p.2 = true) :=
    fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
  calc
    cfg.dirEdges R0
        ≤ (Finset.univ.filter (fun p : Fin cfg.n × Fin cfg.n => cfg.G.adj p.1 p.2 = true)).card :=
          Finset.card_le_card hsub
    _ = ∑ v : Fin cfg.n, cfg.G.deg v := cfg.G.dirEdges_card_eq_sum_deg
    _ = cfg.n * cfg.d := by
          rw [Finset.sum_congr rfl (fun v _ => cfg.hreg v)]; simp

lemma dirEdges_eq_of_clique {R0 : Finset (Fin cfg.n)} (hcard : R0.card = cfg.k)
    (hcl : cfg.G.IsClique R0) : cfg.dirEdges R0 = cfg.k * (cfg.k - 1) := by
  unfold dirEdges
  have hfilt : R0.offDiag.filter (fun p => cfg.G.adj p.1 p.2 = true) = R0.offDiag := by
    rw [Finset.filter_eq_self]
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    exact hcl p.1 h1 p.2 h2 hne
  rw [hfilt, card_offDiag_eq, hcard]
  have hk := cfg.hk3
  rcases cfg.k with _ | k'
  · omega
  · simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.add_sub_cancel]

lemma dirEdges_le_of_not_clique {R0 : Finset (Fin cfg.n)} (hcard : R0.card = cfg.k)
    (hncl : ¬ cfg.G.IsClique R0) : cfg.dirEdges R0 + 2 ≤ cfg.k * (cfg.k - 1) := by
  unfold Graph.IsClique at hncl
  push Not at hncl
  rcases hncl with ⟨u, hu, v, hv, huv, hnadj⟩
  have h1 : (u, v) ∈ R0.offDiag := Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩
  have h2 : (v, u) ∈ R0.offDiag := Finset.mem_offDiag.mpr ⟨hv, hu, huv.symm⟩
  have hne : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
  have hsub : R0.offDiag.filter (fun p => cfg.G.adj p.1 p.2 = true) ⊆
      (R0.offDiag.erase (u, v)).erase (v, u) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, hp.1⟩
    · rintro rfl; rw [cfg.G.symm] at hp; exact hnadj hp.2
    · rintro rfl; exact hnadj hp.2
  have hle := Finset.card_le_card hsub
  have hmem2 : (v, u) ∈ R0.offDiag.erase (u, v) := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
  rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem h1, card_offDiag_eq, hcard] at hle
  have hprod : cfg.k * cfg.k - cfg.k = cfg.k * (cfg.k - 1) := by
    have hk := cfg.hk3
    rcases cfg.k with _ | k'
    · omega
    · simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.add_sub_cancel]
  have hk2 : 2 ≤ cfg.k * (cfg.k - 1) := by
    have hk := cfg.hk3
    have h1' : 3 * 2 ≤ cfg.k * (cfg.k - 1) := Nat.mul_le_mul hk (by omega)
    omega
  unfold dirEdges
  omega

lemma lemma8_Phi_clique_ge {R0 : Finset (Fin cfg.n)} (hcard : R0.card = cfg.k)
    (hcl : cfg.G.IsClique R0) :
    cfg.Phi R0 ≥ cfg.C0 + cfg.delta ^ 2 * ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) - (1 / 4) * cfg.delta ^ 2 := by
  have hexp := abs_le.mp (cfg.lemma8_Phi_expansion R0)
  rw [hcard, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero,
    cfg.dirEdges_eq_of_clique hcard hcl] at hexp
  linarith

lemma lemma8_Phi_not_clique_le (R0 : Finset (Fin cfg.n))
    (hnot : ¬ (R0.card = cfg.k ∧ cfg.G.IsClique R0)) :
    cfg.Phi R0 ≤ cfg.C0 + cfg.delta ^ 2 * ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) - (7 / 4) * cfg.delta ^ 2 := by
  have hexp := abs_le.mp (cfg.lemma8_Phi_expansion R0)
  have hδ2 : 0 < cfg.delta ^ 2 := pow_pos cfg.delta_pos 2
  by_cases hcard : R0.card = cfg.k
  · have hncl : ¬ cfg.G.IsClique R0 := fun h => hnot ⟨hcard, h⟩
    have hdir : (cfg.dirEdges R0 : ℚ) + 2 ≤ ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) := by
      exact_mod_cast cfg.dirEdges_le_of_not_clique hcard hncl
    rw [hcard, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hexp
    nlinarith
  · have hsq1 : (1 : ℚ) ≤ ((R0.card : ℚ) - cfg.k) ^ 2 := by
      rcases lt_or_gt_of_ne hcard with hlt | hgt
      · have : (R0.card : ℚ) + 1 ≤ cfg.k := by exact_mod_cast hlt
        nlinarith
      · have : (cfg.k : ℚ) + 1 ≤ R0.card := by exact_mod_cast hgt
        nlinarith
    have hα := cfg.lemma5_4
    have hM := cfg.M_rat_ge_two
    have hM2 : (4 : ℚ) ≤ (cfg.M : ℚ) ^ 2 := by nlinarith
    have hM3 : (8 : ℚ) ≤ (cfg.M : ℚ) ^ 3 := by nlinarith
    have hdir : (cfg.dirEdges R0 : ℚ) ≤ 2 * cfg.M := by exact_mod_cast cfg.dirEdges_le_two_mul_M R0
    have hα_pos : 0 < cfg.alpha2 := by linarith
    have hpen : (1 / 2) * cfg.alpha2 * ((R0.card : ℚ) - cfg.k) ^ 2 ≥ 4 * (cfg.M : ℚ) ^ 3 := by
      nlinarith
    have hk0 : (0 : ℚ) ≤ ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) := Nat.cast_nonneg _
    have hMgap : (2 * (cfg.M : ℚ)) + 2 ≤ 4 * (cfg.M : ℚ) ^ 3 := by
      have : 4 * (cfg.M : ℚ) ≤ (cfg.M : ℚ) ^ 3 := by nlinarith
      linarith
    nlinarith

/-! ## Section 5: Lemmas 9–10, Exact OPT, Value Gap, Zero-Path Extraction, Bit Bounds & Main Theorem -/

/-- **Lemma 9 (All-Subsets Post-Threshold Weitzman Property):**
    For every subset `S` and every `x ≥ m1`, `V(S, x) = W(S, x)`. -/
lemma W_ge_backupMean_of_mem {S : Finset (Fin (cfg.n + 1))} (hb : Fin.last cfg.n ∈ S) :
    cfg.backupBox.mean ≤ W cfg.inst S cfg.m1 := by
  rw [lemma1_W_eq_KWW cfg.inst cfg.sigmaVec S.card S rfl (fun i _ => cfg.all_isReservation i) cfg.m1]
  unfold KWW
  rw [subExpect_split cfg.inst hb]
  simp_rw [fold_attach_split cfg.inst cfg.sigmaVec hb cfg.m1, cfg.sigmaVec_backup]
  rw [← (cfg.inst.box (Fin.last cfg.n)).expect_eq_sum_fin (fun xb =>
    ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
      subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' *
        max (min xb (cfg.H - cfg.T))
          ((S.erase (Fin.last cfg.n)).attach.fold max cfg.m1
            (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))))]
  rw [cfg.inst_box_backup, cfg.backupBox_expect, cfg.backupBox_mean_alt]
  have h0_le : 0 ≤ cfg.H - cfg.T := by
    have := cfg.sigmaBackup_gt_B; rw [cfg.B_eq] at this; linarith [cfg.M_rat_ge_two]
  have hT_nonneg : 0 ≤ cfg.T := by linarith [cfg.T_bounds.1, cfg.M_rat_ge_two]
  have hlow :
      cfg.m1 ≤ ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
        subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' *
          max (min 0 (cfg.H - cfg.T))
            ((S.erase (Fin.last cfg.n)).attach.fold max cfg.m1
              (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) := by
    calc
      cfg.m1 = (∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
          subProb cfg.inst (S.erase (Fin.last cfg.n)) ω') * cfg.m1 := by rw [sum_subProb, one_mul]
      _ = ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
          subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' * cfg.m1 := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun ω' _ =>
          mul_le_mul_of_nonneg_left
            (le_trans (le_fold_max_init _ cfg.m1 _) (le_max_right _ _))
            (subProb_nonneg _ _ ω'))
  have hhigh :
      cfg.H - cfg.T ≤ ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
        subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' *
          max (min cfg.H (cfg.H - cfg.T))
            ((S.erase (Fin.last cfg.n)).attach.fold max cfg.m1
              (fun i => min (subPrize cfg.inst ω' i.1 i.2) (cfg.sigmaVec i.1))) := by
    have hHmin : min cfg.H (cfg.H - cfg.T) = cfg.H - cfg.T := min_eq_right (by linarith)
    simp_rw [hHmin]
    calc
      cfg.H - cfg.T = (∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
          subProb cfg.inst (S.erase (Fin.last cfg.n)) ω') * (cfg.H - cfg.T) := by rw [sum_subProb, one_mul]
      _ = ∑ ω' : SubOutcome cfg.inst (S.erase (Fin.last cfg.n)),
          subProb cfg.inst (S.erase (Fin.last cfg.n)) ω' * (cfg.H - cfg.T) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun ω' _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (subProb_nonneg _ _ ω'))
  have hTm1 := cfg.T_bounds.2.2
  linarith

lemma vertexBox_mean_lt_one (j : Fin cfg.n) : (cfg.vertexBox j).mean < 1 := by
  have hle : (cfg.vertexBox j).mean ≤ ∑ i : Fin cfg.n, (cfg.vertexBox i).mean :=
    Finset.single_le_sum (fun i _ => (cfg.vertexBox i).mean_nonneg) (Finset.mem_univ j)
  linarith [cfg.lemma6_1_sum_means_lt]

lemma V_zero_le_W_m1 :
    ∀ (k : ℕ) (S : Finset (Fin (cfg.n + 1))), S.card = k → V cfg.inst S 0 ≤ W cfg.inst S cfg.m1
  | 0, S, hk => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    rw [V_empty, W_empty, cfg.m1_eq]
    linarith [cfg.M_rat_ge_two]
  | k + 1, S, hk => by
    rw [V_eq]
    apply fold_max_le
    · apply fold_max_le
      · exact le_trans (by rw [cfg.m1_eq]; linarith [cfg.M_rat_ge_two]) (le_W_self cfg.inst S cfg.m1)
      · intro i hi
        by_cases hlt : i.val < cfg.n
        · have hbox : cfg.inst.box i = cfg.vertexBox ⟨i.val, hlt⟩ := by simp [inst, hlt]
          rw [hbox]
          have h1 := cfg.vertexBox_mean_lt_one ⟨i.val, hlt⟩
          have h2 : (1 : ℚ) ≤ cfg.m1 := by rw [cfg.m1_eq]; linarith [cfg.M_rat_ge_two]
          exact le_trans (le_of_lt (lt_of_lt_of_le h1 h2)) (le_W_self cfg.inst S cfg.m1)
        · have hi_last : i = Fin.last cfg.n := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hi_last
          rw [cfg.inst_box_backup]
          exact cfg.W_ge_backupMean_of_mem hi
    · intro i hi
      have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
      have hih := V_zero_le_W_m1 k (S.erase i) hcard
      have hexp :
          (cfg.inst.box i).expect (fun x => V cfg.inst (S.erase i) (max 0 x)) ≤
            (cfg.inst.box i).expect (fun x => W cfg.inst (S.erase i) (max cfg.m1 x)) := by
        refine (cfg.inst.box i).expect_mono (fun p hp => ?_)
        have hp0 : 0 ≤ p.1 := (cfg.inst.box i).prizes_nonneg p hp
        rw [max_eq_right hp0, lemma2_value_decomp cfg.inst k (S.erase i) hcard p.1 hp0]
        refine max_le ?_ ?_
        · exact le_trans hih (W_mono_y cfg.inst k (S.erase i) hcard (le_max_left _ _))
        · exact W_mono_y cfg.inst k (S.erase i) hcard (le_max_right _ _)
      have hW := inspect_le_W cfg.inst hi cfg.m1
      linarith

theorem lemma9_V_eq_W_of_ge_m1 (S : Finset (Fin (cfg.n + 1))) {x : ℚ} (hx : cfg.m1 ≤ x) :
    V cfg.inst S x = W cfg.inst S x := by
  have hx0 : 0 ≤ x := by rw [cfg.m1_eq] at hx; linarith [cfg.M_rat_ge_two]
  rw [lemma2_value_decomp cfg.inst S.card S rfl x hx0]
  have hle : V cfg.inst S 0 ≤ W cfg.inst S x :=
    le_trans (cfg.V_zero_le_W_m1 S.card S rfl) (W_mono_y cfg.inst S.card S rfl hx)
  exact max_eq_right hle

/-! ### Lemma 10: Universal Bound on Any Deterministic Policy via Its Zero-Path -/

def unopenedVerts (S : Finset (Fin (cfg.n + 1))) : Finset (Fin cfg.n) :=
  Finset.univ.filter (fun j : Fin cfg.n => j.castSucc ∈ S)

lemma S_eq_insert_embedV {S : Finset (Fin (cfg.n + 1))} (hb : Fin.last cfg.n ∈ S) :
    S = insert (Fin.last cfg.n) (cfg.embedV (cfg.unopenedVerts S)) := by
  ext x
  simp only [Finset.mem_insert, embedV, unopenedVerts, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hx
    by_cases hlt : x.val < cfg.n
    · right
      refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
      convert hx
      exact Fin.ext rfl
    · left
      apply Fin.ext; simp only [Fin.val_last]; omega
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact hb
    · exact hj

lemma unopenedVerts_univ : cfg.unopenedVerts Finset.univ = Finset.univ := by
  ext j; simp [unopenedVerts]

lemma unopenedVerts_erase (S : Finset (Fin (cfg.n + 1))) (j : Fin cfg.n) :
    cfg.unopenedVerts (S.erase j.castSucc) = (cfg.unopenedVerts S).erase j := by
  ext i
  simp only [unopenedVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_eq, Fin.castSucc_inj]

lemma zeroTrace_subset {N : ℕ} :
    ∀ {S : Finset (Fin N)} (π : DetPolicy S), π.zeroTrace.1 ⊆ S
  | S, .stopNone => Finset.Subset.refl S
  | S, .stopBox _ => Finset.Subset.refl S
  | S, .inspect i _ next =>
    Finset.Subset.trans (zeroTrace_subset (next 0)) (Finset.erase_subset i S)

lemma V_vertexOnly_zero_lt_one (S : Finset (Fin (cfg.n + 1))) (hb : Fin.last cfg.n ∉ S) :
    V cfg.inst S 0 < 1 := by
  have h1 := V_le_add_sum_means cfg.inst S.card S rfl 0 le_rfl
  rw [zero_add] at h1
  have hS : S = cfg.embedV (cfg.unopenedVerts S) := by
    ext x
    simp only [embedV, unopenedVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hlt : x.val < cfg.n := by
        have hne : x ≠ Fin.last cfg.n := fun h => hb (h ▸ hx)
        have hval : x.val ≠ cfg.n := fun h => hne (Fin.ext h)
        omega
      refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
      convert hx
      exact Fin.ext rfl
    · rintro ⟨j, hj, rfl⟩; exact hj
  have h2 : ∑ i ∈ S, (cfg.inst.box i).mean ≤ ∑ j : Fin cfg.n, (cfg.vertexBox j).mean := by
    rw [hS]
    unfold embedV
    rw [Finset.sum_image (fun a _ b _ h => Fin.castSucc_inj.mp h)]
    have heq : ∑ j ∈ cfg.unopenedVerts S, (cfg.inst.box j.castSucc).mean =
        ∑ j ∈ cfg.unopenedVerts S, (cfg.vertexBox j).mean :=
      Finset.sum_congr rfl (fun j _ => by rw [cfg.inst_box_vertex])
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j => (cfg.vertexBox j).mean_nonneg)
  linarith [cfg.lemma6_1_sum_means_lt]

lemma V_vertexOnly_H_le :
    ∀ (k : ℕ) (S : Finset (Fin (cfg.n + 1))), S.card = k → Fin.last cfg.n ∉ S →
      V cfg.inst S cfg.H ≤ cfg.H
  | 0, S, hk, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS; rw [V_empty]
  | k + 1, S, hk, hb => by
    rw [V_eq]
    have hBH : cfg.B ≤ cfg.H := by
      rw [cfg.B_eq, cfg.H_eq]; linarith [cfg.M_rat_ge_two]
    apply fold_max_le
    · apply fold_max_le le_rfl
      intro i hi
      have hlt : i.val < cfg.n := by
        have hne : i ≠ Fin.last cfg.n := fun h => hb (h ▸ hi)
        have hval : i.val ≠ cfg.n := fun h => hne (Fin.ext h)
        omega
      have hbox : cfg.inst.box i = cfg.vertexBox ⟨i.val, hlt⟩ := by simp [inst, hlt]
      rw [hbox]
      exact (cfg.vertexBox ⟨i.val, hlt⟩).mean_le_of_le cfg.H
        (fun p hp => le_trans (cfg.vertexBox_prize_le_B _ hp) hBH)
    · intro i hi
      have hcard : (S.erase i).card = k := by have := Finset.card_erase_of_mem hi; omega
      have hb' : Fin.last cfg.n ∉ S.erase i := fun h => hb (Finset.mem_of_mem_erase h)
      have hih := V_vertexOnly_H_le k (S.erase i) hcard hb'
      have hlt : i.val < cfg.n := by
        have hne : i ≠ Fin.last cfg.n := fun h => hb (h ▸ hi)
        have hval : i.val ≠ cfg.n := fun h => hne (Fin.ext h)
        omega
      have hbox : cfg.inst.box i = cfg.vertexBox ⟨i.val, hlt⟩ := by simp [inst, hlt]
      have hexp : (cfg.inst.box i).expect (fun x => V cfg.inst (S.erase i) (max cfg.H x)) ≤ cfg.H := by
        calc
          (cfg.inst.box i).expect (fun x => V cfg.inst (S.erase i) (max cfg.H x))
              ≤ (cfg.inst.box i).expect (fun _ => cfg.H) := by
                refine (cfg.inst.box i).expect_mono (fun p hp => ?_)
                rw [hbox] at hp
                have hpH : p.1 ≤ cfg.H := le_trans (cfg.vertexBox_prize_le_B _ hp) hBH
                rw [max_eq_left hpH]
                exact hih
          _ = cfg.H := (cfg.inst.box i).expect_const cfg.H
      have hc0 := (cfg.inst.box i).cost_nonneg
      linarith

/-- **Lemma 10(a) (inductive form):** Every deterministic policy terminating on `0` by selecting
    `b*` unopened is bounded by `W(S, θ_S(R0))`. -/
lemma det_case_a_aux {S : Finset (Fin (cfg.n + 1))} (hb : Fin.last cfg.n ∈ S) (π : DetPolicy S)
    (hact : π.zeroTrace.2 = .box (Fin.last cfg.n)) (hbin : Fin.last cfg.n ∈ π.zeroTrace.1) :
    evalOn cfg.inst (fun _ => 0) π ≤
      W cfg.inst S (cfg.thetaAt (cfg.unopenedVerts S) (cfg.unopenedVerts π.zeroTrace.1)) := by
  induction π with
  | @stopNone S => cases hact
  | @stopBox S i =>
    have hi : i = Fin.last cfg.n := TerminalAction.box.inj hact
    subst hi
    dsimp only [DetPolicy.zeroTrace, evalOn]
    simp only [hb, ↓reduceIte, cfg.inst_box_backup, cfg.thetaAt_self]
    have hW := cfg.lemma7_2_W_thetaTerm (cfg.unopenedVerts S)
    rw [← cfg.S_eq_insert_embedV hb] at hW
    rw [hW]
  | @inspect S i hi next ih =>
    have hsub_tr := zeroTrace_subset (next 0)
    have hine : i ≠ Fin.last cfg.n := by
      rintro rfl
      exact Finset.notMem_erase (Fin.last cfg.n) S (hsub_tr hbin)
    have hilt : i.val < cfg.n := by
      have hval : i.val ≠ cfg.n := fun h => hine (Fin.ext h)
      omega
    have hb' : Fin.last cfg.n ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hine, hb⟩
    have hih := ih 0 hb' hact hbin
    obtain ⟨j, rfl⟩ : ∃ j : Fin cfg.n, i = j.castSucc := ⟨⟨i.val, hilt⟩, Fin.ext rfl⟩
    let R := cfg.unopenedVerts S
    let R' := cfg.unopenedVerts (S.erase j.castSucc)
    let R0 := cfg.unopenedVerts (next 0).zeroTrace.1
    have hR'_eq : R' = R.erase j := cfg.unopenedVerts_erase S j
    have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩
    have hjR' : j ∉ R' := by rw [hR'_eq]; exact Finset.notMem_erase j R
    have hRins : insert j R' = R := by rw [hR'_eq]; exact Finset.insert_erase hjR
    have hR0_sub' : R0 ⊆ R' := by
      intro x hx
      dsimp only [R0, R', unopenedVerts] at hx ⊢
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ x, hsub_tr hx.2⟩
    have hR0_sub : R0 ⊆ R := Finset.Subset.trans hR0_sub' (by rw [hR'_eq]; exact Finset.erase_subset j R)
    have hθ' := cfg.thetaAt_bounds hR0_sub'
    have hθ0_b := cfg.theta0_bounds R0
    have hθ'0 : 0 ≤ cfg.thetaAt R' R0 := by linarith [cfg.M_rat_ge_two]
    have hθ'm1 : cfg.thetaAt R' R0 ≤ cfg.m1 :=
      le_of_lt (lt_of_le_of_lt hθ'.2 (lt_of_le_of_lt hθ0_b.2.2.1 hθ0_b.2.2.2))
    have hθR := cfg.thetaAt_bounds hR0_sub
    have hθR0 : 0 ≤ cfg.thetaAt R R0 := by linarith [cfg.M_rat_ge_two]
    have hθRm1 : cfg.thetaAt R R0 ≤ cfg.m1 :=
      le_of_lt (lt_of_le_of_lt hθR.2 (lt_of_le_of_lt hθ0_b.2.2.1 hθ0_b.2.2.2))
    dsimp only [DetPolicy.zeroTrace]
    unfold evalOn
    rw [cfg.inst_box_vertex]
    have hexp :
        (cfg.vertexBox j).expect (fun x =>
          evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc x) (next x)) ≤
        (cfg.vertexBox j).expect (fun x =>
          W cfg.inst (S.erase j.castSucc) (max (cfg.thetaAt R' R0) x)) := by
      refine (cfg.vertexBox j).expect_mono (fun p hp => ?_)
      by_cases hp0 : p.1 = 0
      · rw [hp0, max_eq_left hθ'0]
        have hupd : Function.update (fun _ : Fin (cfg.n + 1) => (0 : ℚ)) j.castSucc 0 = fun _ => 0 := by
          funext a; by_cases ha : a = j.castSucc <;> simp [ha]
        rw [hupd]
        exact hih
      · have hpm1 := cfg.vertexBox_nonzero_ge_m1 j hp hp0
        rw [max_eq_right (le_trans hθ'm1 hpm1)]
        have hp_nonneg : 0 ≤ p.1 := (cfg.vertexBox j).prizes_nonneg p hp
        calc
          evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc p.1) (next p.1)
              ≤ V cfg.inst (S.erase j.castSucc) p.1 := by
                apply evalOn_le_V cfg.inst _ p.1 hp_nonneg
                intro a _
                by_cases ha : a = j.castSucc
                · subst ha; simp
                · simp [Function.update_of_ne ha, hp_nonneg]
          _ = W cfg.inst (S.erase j.castSucc) p.1 := cfg.lemma9_V_eq_W_of_ge_m1 _ hpm1
    have hS_eq : S = insert (Fin.last cfg.n) (cfg.embedV R) := cfg.S_eq_insert_embedV hb
    have hS'_eq : S.erase j.castSucc = insert (Fin.last cfg.n) (cfg.embedV R') :=
      cfg.S_eq_insert_embedV hb'
    have hstep := cfg.W_step_vertex hjR' hθ'0 hθ'm1
    rw [hRins, ← hS_eq, ← hS'_eq] at hstep
    have hdiff := cfg.W_insert_backup_diff R hθR0 hθRm1 hθ'0 hθ'm1
    rw [← hS_eq] at hdiff
    have hthstep := cfg.thetaAt_step (R := R') (R0 := R0) hjR'
    rw [hRins] at hthstep
    have hdne : cfg.d0 ^ R.card ≠ 0 := pow_ne_zero _ (ne_of_gt cfg.d0_pos)
    have halg : (1 / 2) * cfg.d0 ^ R.card * (cfg.thetaAt R' R0 - cfg.thetaAt R R0) =
        (1 / 2) * (cfg.vertexBox j).cost := by
      rw [hthstep]
      field_simp [hdne]
      ring
    linarith

theorem lemma10_a (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))))
    (hact : π.zeroTrace.2 = .box (Fin.last cfg.n)) (hbin : Fin.last cfg.n ∈ π.zeroTrace.1) :
    evalDet cfg.inst π ≤
      W cfg.inst Finset.univ 0 + (1 / 2) * cfg.Dall * cfg.theta0 (cfg.unopenedVerts π.zeroTrace.1) := by
  have h1 := cfg.det_case_a_aux (Finset.mem_univ (Fin.last cfg.n)) π hact hbin
  rw [← evalDet_eq_evalOn, cfg.unopenedVerts_univ, cfg.thetaAt_univ] at h1
  have h2 := (cfg.lemma7_3_exists_policy (cfg.unopenedVerts π.zeroTrace.1)).choose_spec.2
  linarith

/-- **Lemma 10(b) (inductive form):** Every deterministic policy NOT stopping on `0` by selecting
    `b*` unopened loses at least `3 * d0 ^ |unopenedVerts S|` relative to `V(S, 0)`. -/
lemma det_case_b_aux {S : Finset (Fin (cfg.n + 1))} (hb : Fin.last cfg.n ∈ S) (π : DetPolicy S)
    (hnot : ¬ (π.zeroTrace.2 = .box (Fin.last cfg.n) ∧ Fin.last cfg.n ∈ π.zeroTrace.1)) :
    cfg.d0 ^ (cfg.unopenedVerts S).card * 3 ≤ V cfg.inst S 0 - evalOn cfg.inst (fun _ => 0) π := by
  induction π with
  | @stopNone S =>
    have hV : cfg.backupBox.mean ≤ V cfg.inst S 0 := by
      rw [← cfg.inst_box_backup]; exact mean_le_V cfg.inst hb 0
    have hdle : cfg.d0 ^ (cfg.unopenedVerts S).card ≤ 1 :=
      pow_le_one₀ (le_of_lt cfg.d0_pos) cfg.d0_le_one
    rw [cfg.backupBox_mean] at hV
    dsimp only [evalOn]
    linarith [cfg.M_rat_ge_two]
  | @stopBox S i =>
    have hine : i ≠ Fin.last cfg.n := by
      rintro rfl; exact hnot ⟨rfl, hb⟩
    have hV : cfg.backupBox.mean ≤ V cfg.inst S 0 := by
      rw [← cfg.inst_box_backup]; exact mean_le_V cfg.inst hb 0
    have hdle : cfg.d0 ^ (cfg.unopenedVerts S).card ≤ 1 :=
      pow_le_one₀ (le_of_lt cfg.d0_pos) cfg.d0_le_one
    have heval : evalOn cfg.inst (fun _ => 0) (DetPolicy.stopBox (S := S) i) ≤ 1 := by
      unfold evalOn
      split_ifs with hi
      · have hilt : i.val < cfg.n := by
          have hval : i.val ≠ cfg.n := fun h => hine (Fin.ext h)
          omega
        have hbox : cfg.inst.box i = cfg.vertexBox ⟨i.val, hilt⟩ := by simp [inst, hilt]
        rw [hbox]
        exact le_of_lt (cfg.vertexBox_mean_lt_one ⟨i.val, hilt⟩)
      · norm_num
    rw [cfg.backupBox_mean] at hV
    linarith [cfg.M_rat_ge_two]
  | @inspect S i hi next ih =>
    by_cases hib : i = Fin.last cfg.n
    · subst hib
      have hV : cfg.backupBox.mean ≤ V cfg.inst S 0 := by
        rw [← cfg.inst_box_backup]; exact mean_le_V cfg.inst hb 0
      have hb' : Fin.last cfg.n ∉ S.erase (Fin.last cfg.n) := Finset.notMem_erase _ _
      have h0 : evalOn cfg.inst (Function.update (fun _ => 0) (Fin.last cfg.n) 0) (next 0) < 1 := by
        calc
          evalOn cfg.inst (Function.update (fun _ => 0) (Fin.last cfg.n) 0) (next 0)
              ≤ V cfg.inst (S.erase (Fin.last cfg.n)) 0 := by
                apply evalOn_le_V cfg.inst _ 0 le_rfl
                intro a _
                by_cases ha : a = Fin.last cfg.n <;> simp [ha]
          _ < 1 := cfg.V_vertexOnly_zero_lt_one (S.erase (Fin.last cfg.n)) hb'
      have hH : evalOn cfg.inst (Function.update (fun _ => 0) (Fin.last cfg.n) cfg.H) (next cfg.H) ≤ cfg.H := by
        have hH0 : 0 ≤ cfg.H := by rw [cfg.H_eq]; linarith [cfg.M_rat_ge_two]
        calc
          evalOn cfg.inst (Function.update (fun _ => 0) (Fin.last cfg.n) cfg.H) (next cfg.H)
              ≤ V cfg.inst (S.erase (Fin.last cfg.n)) cfg.H := by
                apply evalOn_le_V cfg.inst _ cfg.H hH0
                intro a _
                by_cases ha : a = Fin.last cfg.n
                · subst ha; simp
                · simp [Function.update_of_ne ha, hH0]
          _ ≤ cfg.H := cfg.V_vertexOnly_H_le (S.erase (Fin.last cfg.n)).card _ rfl hb'
      have heval_le :
          evalOn cfg.inst (fun _ => 0) (DetPolicy.inspect (Fin.last cfg.n) hi next) ≤
            cfg.backupBox.mean - (1 / 2) * (cfg.T - 1) := by
        unfold evalOn
        rw [cfg.inst_box_backup, cfg.backupBox_expect]
        have hcost : cfg.backupBox.cost = (1 / 2) * cfg.T := rfl
        rw [hcost, cfg.backupBox_mean_alt]
        linarith
      have hT := cfg.T_bounds.1
      have hdle : cfg.d0 ^ (cfg.unopenedVerts S).card ≤ 1 :=
        pow_le_one₀ (le_of_lt cfg.d0_pos) cfg.d0_le_one
      linarith [cfg.M_rat_ge_two]
    · have hilt : i.val < cfg.n := by
        have hval : i.val ≠ cfg.n := fun h => hib (Fin.ext h)
        omega
      have hb' : Fin.last cfg.n ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hib, hb⟩
      have hih := ih 0 hb' hnot
      obtain ⟨j, rfl⟩ : ∃ j : Fin cfg.n, i = j.castSucc := ⟨⟨i.val, hilt⟩, Fin.ext rfl⟩
      have hjR : j ∈ cfg.unopenedVerts S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩
      have hcard : (cfg.unopenedVerts S).card = (cfg.unopenedVerts (S.erase j.castSucc)).card + 1 := by
        rw [cfg.unopenedVerts_erase, Finset.card_erase_add_one hjR]
      have hV_insp := inspect_le_V cfg.inst hi 0
      unfold evalOn
      rw [cfg.inst_box_vertex] at hV_insp ⊢
      have hdiff_ge :
          (cfg.vertexBox j).expect (fun x =>
            V cfg.inst (S.erase j.castSucc) (max 0 x) -
              evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc x) (next x)) ≤
            V cfg.inst S 0 -
              (-(cfg.vertexBox j).cost +
                (cfg.vertexBox j).expect (fun x =>
                  evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc x) (next x))) := by
        rw [(cfg.vertexBox j).expect_sub]
        linarith
      have hsingle :
          cfg.d0 * (V cfg.inst (S.erase j.castSucc) 0 - evalOn cfg.inst (fun _ => 0) (next 0)) ≤
            (cfg.vertexBox j).expect (fun x =>
              V cfg.inst (S.erase j.castSucc) (max 0 x) -
                evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc x) (next x)) := by
        rw [cfg.vertexBox_expect]
        let s0 : Fin (2 * cfg.M + 3) := ⟨0, by omega⟩
        have hnonneg : ∀ s ∈ (Finset.univ : Finset (Fin (2 * cfg.M + 3))),
            0 ≤ cfg.probAt j s.val *
              (V cfg.inst (S.erase j.castSucc) (max 0 (cfg.prizeAt s.val)) -
                evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc (cfg.prizeAt s.val))
                  (next (cfg.prizeAt s.val))) := by
          intro s _
          have hprob : 0 ≤ cfg.probAt j s.val := le_of_lt (cfg.probAt_pos j (by omega))
          have hle : evalOn cfg.inst (Function.update (fun _ => 0) j.castSucc (cfg.prizeAt s.val))
                (next (cfg.prizeAt s.val)) ≤
              V cfg.inst (S.erase j.castSucc) (max 0 (cfg.prizeAt s.val)) := by
            apply evalOn_le_V cfg.inst _ (max 0 (cfg.prizeAt s.val)) (le_max_left _ _)
            intro a _
            by_cases ha : a = j.castSucc
            · subst ha; simp
            · simp [Function.update_of_ne ha]
          exact mul_nonneg hprob (by linarith)
        have hle_sum := Finset.single_le_sum hnonneg (Finset.mem_univ s0)
        have hs0_prob : cfg.probAt j s0.val = cfg.d0 := by simp [s0, probAt]
        have hs0_prize : cfg.prizeAt s0.val = 0 := by simp [s0, prizeAt, prizeAtNat]
        have hupd : Function.update (fun _ : Fin (cfg.n + 1) => (0 : ℚ)) j.castSucc 0 = fun _ => 0 := by
          funext a; by_cases ha : a = j.castSucc <;> simp [ha]
        rw [hs0_prob, hs0_prize, max_self, hupd] at hle_sum
        exact hle_sum
      have hmul : cfg.d0 ^ (cfg.unopenedVerts S).card * 3 ≤
          cfg.d0 * (V cfg.inst (S.erase j.castSucc) 0 - evalOn cfg.inst (fun _ => 0) (next 0)) := by
        rw [hcard, pow_succ]
        have hd0 := le_of_lt cfg.d0_pos
        nlinarith
      linarith

theorem lemma10_b (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))))
    (hnot : ¬ (π.zeroTrace.2 = .box (Fin.last cfg.n) ∧ Fin.last cfg.n ∈ π.zeroTrace.1)) :
    3 / 2 < OPT cfg.inst - evalDet cfg.inst π := by
  have h1 := cfg.det_case_b_aux (Finset.mem_univ (Fin.last cfg.n)) π hnot
  rw [← evalDet_eq_evalOn, cfg.unopenedVerts_univ, Finset.card_univ, Fintype.card_fin] at h1
  unfold OPT
  have hD := cfg.lemma6_2_Dall_gt.2
  unfold Dall at hD
  linarith

/-! ### Value Gap and Zero-Path Witness Extraction -/

/-- Polynomial-time computable rational midpoint threshold `τ_mid`. -/
noncomputable def tauMid : ℚ :=
  W cfg.inst Finset.univ 0 +
    (1 / 2) * cfg.Dall *
      (cfg.m1 - cfg.lam / cfg.Dall + cfg.C0 +
        cfg.delta ^ 2 * ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) - cfg.delta ^ 2)

/-- Explicit rational approximation accuracy `ε = 3 δ² / (64 (10 M + 11))`. -/
def eps : ℚ :=
  3 * cfg.delta ^ 2 / (64 * (10 * cfg.M + 11))

lemma eps_pos : 0 < cfg.eps := by
  unfold eps
  have hδ := cfg.delta_pos
  have hM := cfg.M_rat_ge_two
  positivity

lemma delta_lt_one : cfg.delta < 1 := by
  have h1 := cfg.delta_y_n_lt_half
  have hy : (16 : ℚ) ≤ cfg.y := by rw [cfg.y_eq]; linarith [cfg.M_rat_ge_two]
  have hn := cfg.n_rat_ge_four
  have hyn : (64 : ℚ) ≤ cfg.y * cfg.n := by nlinarith
  have hδ0 := cfg.delta_pos
  have hmul : cfg.delta * (cfg.y * cfg.n) < 1 / 2 := by linarith
  nlinarith

lemma eps_lt_one : cfg.eps < 1 := by
  unfold eps
  have hM := cfg.M_rat_ge_two
  have hden : (0 : ℚ) < 64 * (10 * cfg.M + 11) := by linarith
  rw [div_lt_one hden]
  have hδ1 := cfg.delta_lt_one
  have hδ2 : cfg.delta ^ 2 < 1 := by nlinarith [cfg.delta_pos]
  linarith

lemma eps_OPT_lt : cfg.eps * OPT cfg.inst < (3 / 64) * cfg.delta ^ 2 := by
  unfold eps
  have hOPT := cfg.lemma6_3_OPT_lt
  have hden : (0 : ℚ) < 10 * cfg.M + 11 := by linarith [cfg.M_rat_ge_two]
  have hδ2 : 0 < cfg.delta ^ 2 := pow_pos cfg.delta_pos 2
  have heq : 3 * cfg.delta ^ 2 / (64 * (10 * cfg.M + 11)) * OPT cfg.inst =
      ((3 / 64) * cfg.delta ^ 2) * (OPT cfg.inst / (10 * cfg.M + 11)) := by
    field_simp [ne_of_gt hden]
  rw [heq]
  have hfrac : OPT cfg.inst / (10 * cfg.M + 11) < 1 := (div_lt_one hden).mpr hOPT
  nlinarith

/-- Zero-path clique extraction predicate on deterministic policies. -/
def extractsClique (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1)))) : Prop :=
  π.zeroTrace.2 = .box (Fin.last cfg.n) ∧
  Fin.last cfg.n ∈ π.zeroTrace.1 ∧
  (cfg.unopenedVerts π.zeroTrace.1).card = cfg.k ∧
  cfg.G.IsClique (cfg.unopenedVerts π.zeroTrace.1)

instance instDecidableExtractsClique (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1)))) :
    Decidable (cfg.extractsClique π) := by
  unfold extractsClique; infer_instance

theorem gap_yes (hcl : cfg.G.HasClique cfg.k) :
    cfg.tauMid + 4 * cfg.eps * OPT cfg.inst ≤ OPT cfg.inst := by
  rcases hcl with ⟨R0, hcard, hclR⟩
  obtain ⟨π, hπval, hW⟩ := cfg.lemma7_3_exists_policy R0
  have hOPT_ge : W cfg.inst Finset.univ 0 + (1 / 2) * cfg.Dall * cfg.theta0 R0 ≤ OPT cfg.inst := by
    rw [← hW, ← hπval]; exact evalDet_le_OPT cfg.inst π
  have hPhi := cfg.lemma8_Phi_clique_ge hcard hclR
  have hD := cfg.lemma6_2_Dall_gt.2
  have hδ2 : 0 < cfg.delta ^ 2 := pow_pos cfg.delta_pos 2
  have h4eps : 4 * cfg.eps * OPT cfg.inst < (3 / 16) * cfg.delta ^ 2 := by
    linarith [cfg.eps_OPT_lt]
  unfold tauMid theta0 at *
  have hdiff : (1 / 2) * cfg.Dall * ((3 / 4) * cfg.delta ^ 2) ≤
      (1 / 2) * cfg.Dall * (cfg.Phi R0 - (cfg.C0 + cfg.delta ^ 2 * ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) - cfg.delta ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    linarith
  nlinarith

theorem gap_no (hncl : ¬ cfg.G.HasClique cfg.k) :
    OPT cfg.inst ≤ cfg.tauMid - 4 * cfg.eps * OPT cfg.inst := by
  obtain ⟨π, hπopt⟩ := exists_opt_detPolicy cfg.inst
  have hcaseA : π.zeroTrace.2 = .box (Fin.last cfg.n) ∧ Fin.last cfg.n ∈ π.zeroTrace.1 := by
    by_contra hnot
    have hloss := cfg.lemma10_b π hnot
    linarith
  have hle := cfg.lemma10_a π hcaseA.1 hcaseA.2
  rw [hπopt] at hle
  let R0 := cfg.unopenedVerts π.zeroTrace.1
  have hnotR : ¬ (R0.card = cfg.k ∧ cfg.G.IsClique R0) := fun h => hncl ⟨R0, h⟩
  have hPhi := cfg.lemma8_Phi_not_clique_le R0 hnotR
  have hD := cfg.lemma6_2_Dall_gt.2
  have hδ2 : 0 < cfg.delta ^ 2 := pow_pos cfg.delta_pos 2
  have h4eps : 4 * cfg.eps * OPT cfg.inst < (3 / 16) * cfg.delta ^ 2 := by
    linarith [cfg.eps_OPT_lt]
  unfold tauMid theta0 at *
  have hdiff :
      (1 / 2) * cfg.Dall * (cfg.Phi R0 - (cfg.C0 + cfg.delta ^ 2 * ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) - cfg.delta ^ 2)) ≤
      -(1 / 2) * cfg.Dall * ((3 / 4) * cfg.delta ^ 2) := by
    have : cfg.Phi R0 - (cfg.C0 + cfg.delta ^ 2 * ((cfg.k * (cfg.k - 1) : ℕ) : ℚ) - cfg.delta ^ 2) ≤
        -((3 / 4) * cfg.delta ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℚ) ≤ (1 / 2) * cfg.Dall)
    linarith
  nlinarith

theorem extract_no (hncl : ¬ cfg.G.HasClique cfg.k)
    (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1)))) :
    ¬ cfg.extractsClique π := by
  rintro ⟨_, _, hcard, hcl⟩
  exact hncl ⟨cfg.unopenedVerts π.zeroTrace.1, hcard, hcl⟩

theorem extract_bad_subopt (hcl : cfg.G.HasClique cfg.k)
    (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))))
    (hbad : ¬ cfg.extractsClique π) :
    (3 / 8) * cfg.delta ^ 2 < OPT cfg.inst - evalDet cfg.inst π := by
  have hδ2_pos : 0 < cfg.delta ^ 2 := pow_pos cfg.delta_pos 2
  by_cases hcaseA : π.zeroTrace.2 = .box (Fin.last cfg.n) ∧ Fin.last cfg.n ∈ π.zeroTrace.1
  · rcases hcl with ⟨Rstar, hcardS, hclS⟩
    obtain ⟨πstar, hπstar, hWstar⟩ := cfg.lemma7_3_exists_policy Rstar
    have hOPT_ge : W cfg.inst Finset.univ 0 + (1 / 2) * cfg.Dall * cfg.theta0 Rstar ≤ OPT cfg.inst := by
      rw [← hWstar, ← hπstar]; exact evalDet_le_OPT cfg.inst πstar
    have hπ_le := cfg.lemma10_a π hcaseA.1 hcaseA.2
    let R0 := cfg.unopenedVerts π.zeroTrace.1
    have hnotR : ¬ (R0.card = cfg.k ∧ cfg.G.IsClique R0) :=
      fun h => hbad ⟨hcaseA.1, hcaseA.2, h.1, h.2⟩
    have hPhi_star := cfg.lemma8_Phi_clique_ge hcardS hclS
    have hPhi_bad := cfg.lemma8_Phi_not_clique_le R0 hnotR
    have hgap_Phi : (3 / 2) * cfg.delta ^ 2 ≤ cfg.Phi Rstar - cfg.Phi R0 := by linarith
    have hgap_θ : (3 / 2) * cfg.delta ^ 2 ≤ cfg.theta0 Rstar - cfg.theta0 R0 := by
      unfold theta0; linarith
    have hD := cfg.lemma6_2_Dall_gt.2
    nlinarith
  · have hloss := cfg.lemma10_b π hcaseA
    have hδ1 := cfg.delta_lt_one
    have hδ2 : cfg.delta ^ 2 < 1 := by nlinarith [cfg.delta_pos]
    linarith

theorem extract_yes_det (hcl : cfg.G.HasClique cfg.k)
    (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))))
    (happrox : (1 - cfg.eps) * OPT cfg.inst ≤ evalDet cfg.inst π) :
    cfg.extractsClique π := by
  by_contra hbad
  have hloss := cfg.extract_bad_subopt hcl π hbad
  have heps := cfg.eps_OPT_lt
  have hδ2 : 0 < cfg.delta ^ 2 := pow_pos cfg.delta_pos 2
  have hsub : OPT cfg.inst - evalDet cfg.inst π ≤ cfg.eps * OPT cfg.inst := by
    have h1 : (1 - cfg.eps) * OPT cfg.inst = OPT cfg.inst - cfg.eps * OPT cfg.inst := by ring
    linarith
  linarith

theorem extract_yes_rand (hcl : cfg.G.HasClique cfg.k)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℚ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (π : Ω → DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))))
    (happrox : (1 - cfg.eps) * OPT cfg.inst ≤ ∑ ω, w ω * evalDet cfg.inst (π ω)) :
    7 / 8 < ∑ ω ∈ Finset.univ.filter (fun ω => cfg.extractsClique (π ω)), w ω := by
  let good := Finset.univ.filter (fun ω => cfg.extractsClique (π ω))
  let bad := Finset.univ.filter (fun ω => ¬ cfg.extractsClique (π ω))
  have hsum_gb : (∑ ω ∈ good, w ω) + (∑ ω ∈ bad, w ω) = 1 := by
    rw [← hw1]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => cfg.extractsClique (π ω)) w
  have hmarkov :
      (∑ ω ∈ bad, w ω) * ((3 / 8) * cfg.delta ^ 2) ≤
        OPT cfg.inst - ∑ ω, w ω * evalDet cfg.inst (π ω) := by
    have h1 :
        OPT cfg.inst - ∑ ω, w ω * evalDet cfg.inst (π ω) =
          ∑ ω : Ω, w ω * (OPT cfg.inst - evalDet cfg.inst (π ω)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    rw [h1, Finset.sum_mul]
    calc
      ∑ ω ∈ bad, w ω * ((3 / 8) * cfg.delta ^ 2)
          ≤ ∑ ω ∈ bad, w ω * (OPT cfg.inst - evalDet cfg.inst (π ω)) := by
            refine Finset.sum_le_sum (fun ω hω => ?_)
            have hbad := (Finset.mem_filter.mp hω).2
            exact mul_le_mul_of_nonneg_left (le_of_lt (cfg.extract_bad_subopt hcl (π ω) hbad)) (hw0 ω)
      _ ≤ ∑ ω : Ω, w ω * (OPT cfg.inst - evalDet cfg.inst (π ω)) := by
            refine Finset.sum_le_univ_sum_of_nonneg (fun ω => ?_)
            exact mul_nonneg (hw0 ω) (sub_nonneg.mpr (evalDet_le_OPT cfg.inst (π ω)))
  have hδ2 : 0 < cfg.delta ^ 2 := pow_pos cfg.delta_pos 2
  have heps := cfg.eps_OPT_lt
  have hbad_lt : ∑ ω ∈ bad, w ω < 1 / 8 := by nlinarith
  linarith

/-! ### Strong NP-Hardness and Polynomial Bit-Length Bounds -/

lemma rat_num_den_le_of_eq_div_nat {q : ℚ} {a b : ℕ} (hb : 0 < b)
    (hq : q = (a : ℚ) / (b : ℚ)) :
    q.num.natAbs ≤ a ∧ q.den ≤ b := by
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    have heq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := h1.trans hq
    field_simp [hden_ne, hb_ne] at heq
    linarith
  have hcross_int : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_nat : q.num.natAbs * b = a * q.den := by
    have hcast : ((q.num.natAbs * b : ℕ) : ℤ) = ((a * q.den : ℕ) : ℤ) := by
      push_cast; rw [abs_of_nonneg hnum0]; exact hcross_int
    exact_mod_cast hcast
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hdvd_b : q.den ∣ b := by
    have : q.den ∣ q.num.natAbs * b := ⟨a, by linarith⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hden_le : q.den ≤ b := Nat.le_of_dvd hb hdvd_b
  have hnum_le : q.num.natAbs ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : q.num.natAbs * b = 0 := by linarith
      rcases Nat.mul_eq_zero.mp this with h0 | h0
      · omega
      · omega
    · have hdvd_a : q.num.natAbs ∣ a := by
        have : q.num.natAbs ∣ a * q.den := ⟨b, by linarith⟩
        exact q.reduced.dvd_of_dvd_mul_right this
      exact Nat.le_of_dvd ha hdvd_a
  exact ⟨hnum_le, hden_le⟩

lemma M_le_sq : cfg.M ≤ cfg.n ^ 2 := by
  have := cfg.two_mul_M_le_sq; omega

lemma DdeltaNat_le : cfg.DdeltaNat ≤ 1000 * cfg.n ^ 11 := by
  have hM := cfg.M_le_sq
  have hn := cfg.hn4
  have h2M1 : 2 * cfg.M + 1 ≤ 2 * cfg.n ^ 2 := by
    have := cfg.two_mul_M_le_sq
    have hn2 : 16 ≤ cfg.n ^ 2 := by nlinarith
    omega
  have hy : cfg.yNat ≤ 7 * cfg.n ^ 2 := by
    unfold yNat
    have hn2 : 16 ≤ cfg.n ^ 2 := by nlinarith
    have := cfg.two_mul_M_le_sq
    omega
  have hy3 : cfg.yNat ^ 3 ≤ (7 * cfg.n ^ 2) ^ 3 := Nat.pow_le_pow_left hy 3
  unfold DdeltaNat
  calc
    (2 * cfg.M + 1) * cfg.yNat ^ 3 * cfg.n ^ 3
        ≤ (2 * cfg.n ^ 2) * (7 * cfg.n ^ 2) ^ 3 * cfg.n ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2M1 hy3)
    _ = 686 * cfg.n ^ 11 := by ring
    _ ≤ 1000 * cfg.n ^ 11 := Nat.mul_le_mul_right _ (by omega)

lemma inst_maxRatBound : cfg.inst.maxRatBound (90000 * cfg.n ^ 15) := by
  have hD := cfg.DdeltaNat_le
  have hM := cfg.M_le_sq
  have h2M := cfg.two_mul_M_le_sq
  have hn := cfg.hn4
  have hn2 : 16 ≤ cfg.n ^ 2 := by nlinarith
  have hy_le : cfg.yNat ≤ 7 * cfg.n ^ 2 := by unfold yNat; omega
  have hDpos : 0 < cfg.DdeltaNat := by
    unfold DdeltaNat yNat; positivity
  have hDy_le : cfg.DdeltaNat + cfg.yNat ≤ 90000 * cfg.n ^ 15 := by
    have hpow : cfg.n ^ 2 ≤ cfg.n ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : cfg.n ^ 11 ≤ cfg.n ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      cfg.DdeltaNat + cfg.yNat ≤ 1000 * cfg.n ^ 11 + 7 * cfg.n ^ 2 := Nat.add_le_add hD hy_le
      _ ≤ 1000 * cfg.n ^ 11 + 7 * cfg.n ^ 11 := Nat.add_le_add_left (Nat.mul_le_mul_left 7 hpow) _
      _ = 1007 * cfg.n ^ 11 := by ring
      _ ≤ 90000 * cfg.n ^ 15 := Nat.mul_le_mul (by omega) hpow2
  intro i
  by_cases hilt : i.val < cfg.n
  · have hbox : cfg.inst.box i = cfg.vertexBox ⟨i.val, hilt⟩ := by simp [inst, hilt]
    rw [hbox]
    let j : Fin cfg.n := ⟨i.val, hilt⟩
    have hcost_eq : (cfg.vertexBox j).cost =
        ((cfg.lamNat * cfg.yNat : ℕ) : ℚ) / ((cfg.DdeltaNat + cfg.yNat : ℕ) : ℚ) := by
      unfold vertexBox d0 delta Ddelta lam y
      dsimp only
      have hDne : (cfg.DdeltaNat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
      have hDyne : (cfg.DdeltaNat : ℚ) + (cfg.yNat : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hDne, hDyne]
      ring
    have hcost_bd := rat_num_den_le_of_eq_div_nat (by omega : 0 < cfg.DdeltaNat + cfg.yNat) hcost_eq
    have hlamy : cfg.lamNat * cfg.yNat ≤ 90000 * cfg.n ^ 15 := by
      have hlam_le : cfg.lamNat ≤ 2 * cfg.n ^ 2 := by unfold lamNat; omega
      have hpow : cfg.n ^ 4 ≤ cfg.n ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        cfg.lamNat * cfg.yNat ≤ (2 * cfg.n ^ 2) * (7 * cfg.n ^ 2) := Nat.mul_le_mul hlam_le hy_le
        _ = 14 * cfg.n ^ 4 := by ring
        _ ≤ 90000 * cfg.n ^ 15 := Nat.mul_le_mul (by omega) hpow
    refine ⟨le_trans hcost_bd.1 hlamy, le_trans hcost_bd.2 hDy_le, ?_⟩
    intro p hp
    unfold vertexBox at hp
    dsimp only at hp
    rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
    dsimp only
    have hpr_eq : cfg.prizeAt s.val = ((cfg.prizeAtNat s.val : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
      unfold prizeAt; simp
    have hpr_bd := rat_num_den_le_of_eq_div_nat Nat.one_pos hpr_eq
    have hpr_le : cfg.prizeAtNat s.val ≤ 90000 * cfg.n ^ 15 := by
      have hleB : cfg.prizeAtNat s.val ≤ cfg.BNat := by
        unfold prizeAtNat m1Nat BNat
        split_ifs <;> omega
      have hBle : cfg.BNat ≤ 13 * cfg.n ^ 2 := by unfold BNat; omega
      have hpow : cfg.n ^ 2 ≤ cfg.n ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        cfg.prizeAtNat s.val ≤ 13 * cfg.n ^ 2 := le_trans hleB hBle
        _ ≤ 90000 * cfg.n ^ 15 := Nat.mul_le_mul (by omega) hpow
    have hprob_bd : (cfg.probAt j s.val).num.natAbs ≤ 90000 * cfg.n ^ 15 ∧
        (cfg.probAt j s.val).den ≤ 90000 * cfg.n ^ 15 := by
      by_cases hs0 : s.val = 0
      · have heq : cfg.probAt j s.val = ((cfg.DdeltaNat : ℕ) : ℚ) / ((cfg.DdeltaNat + cfg.yNat : ℕ) : ℚ) := by
          unfold probAt d0 delta Ddelta y
          simp only [hs0, ↓reduceIte]
          have hDne : (cfg.DdeltaNat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
          have hDyne : (cfg.DdeltaNat : ℚ) + (cfg.yNat : ℚ) ≠ 0 := by positivity
          push_cast; field_simp [hDne, hDyne]
        have hbd := rat_num_den_le_of_eq_div_nat (by omega : 0 < cfg.DdeltaNat + cfg.yNat) heq
        exact ⟨le_trans hbd.1 (by omega), le_trans hbd.2 hDy_le⟩
      · have hlt_w : cfg.wSeqNat j (s.val - 1) ≤ cfg.wSeqNat j s.val :=
          le_of_lt (cfg.wSeqNat_strictMono j (by omega) (by omega))
        have heq : cfg.probAt j s.val =
            (((cfg.wSeqNat j s.val - cfg.wSeqNat j (s.val - 1) : ℕ) : ℚ)) /
              ((cfg.DdeltaNat + cfg.yNat : ℕ) : ℚ) := by
          unfold probAt d0 delta Ddelta wSeq y
          simp only [hs0, ↓reduceIte]
          have hDne : (cfg.DdeltaNat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
          have hDyne : (cfg.DdeltaNat : ℚ) + (cfg.yNat : ℚ) ≠ 0 := by positivity
          rw [Nat.cast_sub hlt_w]
          push_cast
          field_simp [hDne, hDyne]
        have hbd := rat_num_den_le_of_eq_div_nat (by omega : 0 < cfg.DdeltaNat + cfg.yNat) heq
        have hwle : cfg.wSeqNat j s.val - cfg.wSeqNat j (s.val - 1) ≤ cfg.yNat :=
          le_trans (Nat.sub_le _ _) (cfg.wSeqNat_le_yNat j s.val)
        exact ⟨le_trans hbd.1 (by omega), le_trans hbd.2 hDy_le⟩
    exact ⟨le_trans hpr_bd.1 hpr_le, le_trans hpr_bd.2 (by omega), hprob_bd.1, hprob_bd.2⟩
  · have hbox : cfg.inst.box i = cfg.backupBox := by simp [inst, hilt]
    rw [hbox]
    obtain ⟨qNat, hqNat⟩ := cfg.Qpos_nat
    let denA : ℕ := 2 * cfg.DdeltaNat * cfg.yNat + cfg.yNat ^ 2 * (2 * cfg.k - 1)
    let numA : ℕ := 2 * cfg.DdeltaNat * cfg.LposNat + qNat * (2 * cfg.k - 1)
    have hdenA_pos : 0 < denA := by
      have : 0 < cfg.yNat := by unfold yNat; omega
      dsimp only [denA]; positivity
    have hA_eq : cfg.A = (numA : ℚ) / (denA : ℚ) := by
      unfold A delta Ddelta Lpos y
      rw [hqNat]
      have hDne : (cfg.DdeltaNat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
      have hden1 : (cfg.yNat : ℚ) + 1 / (cfg.DdeltaNat : ℚ) * (cfg.yNat : ℚ) ^ 2 * ((cfg.k : ℚ) - 1 / 2) ≠ 0 := by
        simpa [y, delta, Ddelta] using ne_of_gt cfg.A_denom_pos
      have hden2 : (denA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdenA_pos)
      have hksub : ((2 * cfg.k - 1 : ℕ) : ℚ) = 2 * (cfg.k : ℚ) - 1 := by
        have hk := cfg.hk3
        exact_mod_cast Nat.cast_sub (R := ℚ) (by omega : 1 ≤ 2 * cfg.k)
      dsimp only [numA, denA]
      push_cast [hksub]
      field_simp [hDne, hden1, hden2]
    have hTpos : 0 < cfg.T := by linarith [cfg.T_bounds.1, cfg.M_rat_ge_two]
    have hnum_le : numA ≤ (cfg.m1Nat - 1) * denA := by
      have hlt : cfg.A < cfg.m1 - 1 := by unfold T at hTpos; linarith
      rw [hA_eq, div_lt_iff₀ (Nat.cast_pos.mpr hdenA_pos)] at hlt
      have hm1sub : ((cfg.m1Nat - 1 : ℕ) : ℚ) = cfg.m1 - 1 := by
        unfold m1 m1Nat; push_cast; ring
      have hq : (numA : ℚ) < (((cfg.m1Nat - 1) * denA : ℕ) : ℚ) := by
        push_cast; rw [hm1sub]; exact hlt
      exact le_of_lt (by exact_mod_cast hq)
    have hcost_eq : cfg.backupBox.cost =
        ((((cfg.m1Nat - 1) * denA - numA : ℕ) : ℚ)) / ((2 * denA : ℕ) : ℚ) := by
      show (1 / 2) * cfg.T = _
      unfold T
      rw [hA_eq, Nat.cast_sub hnum_le]
      have hm1sub : ((cfg.m1Nat - 1 : ℕ) : ℚ) = cfg.m1 - 1 := by
        unfold m1 m1Nat; push_cast; ring
      have hden2 : (denA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdenA_pos)
      push_cast; rw [hm1sub]
      field_simp [hden2]
      ring
    have hcost_bd := rat_num_den_le_of_eq_div_nat (by omega : 0 < 2 * denA) hcost_eq
    have hdenA_le : denA ≤ 15000 * cfg.n ^ 13 := by
      have hk_le : 2 * cfg.k - 1 ≤ 2 * cfg.n := by have := cfg.hkn; omega
      have hpow : cfg.n ^ 5 ≤ cfg.n ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [denA]
      calc
        2 * cfg.DdeltaNat * cfg.yNat + cfg.yNat ^ 2 * (2 * cfg.k - 1)
            ≤ 2 * (1000 * cfg.n ^ 11) * (7 * cfg.n ^ 2) + (7 * cfg.n ^ 2) ^ 2 * (2 * cfg.n) :=
              Nat.add_le_add
                (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD) hy_le)
                (Nat.mul_le_mul (Nat.pow_le_pow_left hy_le 2) hk_le)
        _ = 14000 * cfg.n ^ 13 + 98 * cfg.n ^ 5 := by ring
        _ ≤ 14000 * cfg.n ^ 13 + 98 * cfg.n ^ 13 :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 98 hpow) _
        _ = 14098 * cfg.n ^ 13 := by ring
        _ ≤ 15000 * cfg.n ^ 13 := Nat.mul_le_mul_right _ (by omega)
    have h2denA_le : 2 * denA ≤ 90000 * cfg.n ^ 15 := by
      have hpow : cfg.n ^ 13 ≤ cfg.n ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        2 * denA ≤ 2 * (15000 * cfg.n ^ 13) := Nat.mul_le_mul_left 2 hdenA_le
        _ = 30000 * cfg.n ^ 13 := by ring
        _ ≤ 90000 * cfg.n ^ 15 := Nat.mul_le_mul (by omega) hpow
    have hm1den_le : (cfg.m1Nat - 1) * denA ≤ 90000 * cfg.n ^ 15 := by
      have hm1_le : cfg.m1Nat - 1 ≤ 6 * cfg.n ^ 2 := by unfold m1Nat; omega
      calc
        (cfg.m1Nat - 1) * denA ≤ (6 * cfg.n ^ 2) * (15000 * cfg.n ^ 13) :=
          Nat.mul_le_mul hm1_le hdenA_le
        _ = 90000 * cfg.n ^ 15 := by ring
    refine ⟨le_trans hcost_bd.1 (le_trans (Nat.sub_le _ _) hm1den_le),
      le_trans hcost_bd.2 h2denA_le, ?_⟩
    intro p hp
    unfold backupBox at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have h2le : 2 ≤ 90000 * cfg.n ^ 15 := by
      have : 1 ≤ cfg.n ^ 15 := Nat.one_le_pow 15 cfg.n (by omega)
      omega
    have hhalf := rat_num_den_le_of_eq_div_nat (q := (1 / 2 : ℚ)) (a := 1) (b := 2)
      (by omega) (by norm_num)
    rcases hp with rfl | rfl
    · refine ⟨by norm_num, by norm_num; omega,
        le_trans hhalf.1 (by omega), le_trans hhalf.2 h2le⟩
    · have hH_eq : cfg.H = ((cfg.HNat : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by unfold H; simp
      have hH_bd := rat_num_den_le_of_eq_div_nat Nat.one_pos hH_eq
      have hHle : cfg.HNat ≤ 90000 * cfg.n ^ 15 := by
        have h1 : cfg.HNat ≤ 21 * cfg.n ^ 2 := by unfold HNat; omega
        have hpow : cfg.n ^ 2 ≤ cfg.n ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
        calc
          cfg.HNat ≤ 21 * cfg.n ^ 2 := h1
          _ ≤ 90000 * cfg.n ^ 15 := Nat.mul_le_mul (by omega) hpow
      exact ⟨le_trans hH_bd.1 hHle, le_trans hH_bd.2 (by omega),
        le_trans hhalf.1 (by omega), le_trans hhalf.2 h2le⟩

lemma inv_eps_le : 1 / cfg.eps ≤ 10 ^ 9 * (cfg.n : ℚ) ^ 24 := by
  unfold eps delta
  have hDpos : (0 : ℚ) < cfg.Ddelta := cfg.Ddelta_pos
  have hM := cfg.M_rat_ge_two
  have hheq : 1 / (3 * (1 / cfg.Ddelta) ^ 2 / (64 * (10 * cfg.M + 11))) =
      64 * (10 * cfg.M + 11) * cfg.Ddelta ^ 2 / 3 := by
    field_simp [ne_of_gt hDpos]
  rw [hheq]
  have hn := cfg.n_rat_ge_four
  have hMle : (cfg.M : ℚ) ≤ (cfg.n : ℚ) ^ 2 := by exact_mod_cast cfg.M_le_sq
  have h10M : 10 * (cfg.M : ℚ) + 11 ≤ 12 * (cfg.n : ℚ) ^ 2 := by nlinarith
  have hDle : cfg.Ddelta ≤ 1000 * (cfg.n : ℚ) ^ 11 := by
    unfold Ddelta; exact_mod_cast cfg.DdeltaNat_le
  have hD2 : cfg.Ddelta ^ 2 ≤ (1000 * (cfg.n : ℚ) ^ 11) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hDpos) hDle 2
  have hprod : (10 * (cfg.M : ℚ) + 11) * cfg.Ddelta ^ 2 ≤
      (12 * (cfg.n : ℚ) ^ 2) * (1000 * (cfg.n : ℚ) ^ 11) ^ 2 :=
    mul_le_mul h10M hD2 (pow_nonneg (le_of_lt hDpos) 2) (by positivity)
  have hrhs : 64 * ((12 * (cfg.n : ℚ) ^ 2) * (1000 * (cfg.n : ℚ) ^ 11) ^ 2) / 3 ≤
      10 ^ 9 * (cfg.n : ℚ) ^ 24 := by
    have hnn : (0 : ℚ) ≤ (cfg.n : ℚ) ^ 24 := by positivity
    nlinarith [show 64 * ((12 * (cfg.n : ℚ) ^ 2) * (1000 * (cfg.n : ℚ) ^ 11) ^ 2) / 3 =
      256 * 10 ^ 6 * (cfg.n : ℚ) ^ 24 by ring]
  linarith

lemma inst_support_size_le (i : Fin (cfg.n + 1)) :
    (cfg.inst.box i).outcomes.length ≤ cfg.n ^ 2 + 3 := by
  have h2M := cfg.two_mul_M_le_sq
  by_cases hlt : i.val < cfg.n
  · have hbox : cfg.inst.box i = cfg.vertexBox ⟨i.val, hlt⟩ := by simp [inst, hlt]
    rw [hbox]
    unfold vertexBox
    simp only [List.length_map, List.length_finRange]
    omega
  · have hbox : cfg.inst.box i = cfg.backupBox := by simp [inst, hlt]
    rw [hbox]
    unfold backupBox
    dsimp only [List.length_cons, List.length_nil]
    omega

lemma inst_bitLen_le :
    cfg.inst.bitLen ≤ 1000 * cfg.n ^ 3 * (Nat.log 2 cfg.n + 2) := by
  have hbd := cfg.inst_maxRatBound
  have hn := cfg.hn4
  have hlogK : Nat.log 2 (90000 * cfg.n ^ 15) ≤ 17 + 15 * (Nat.log 2 cfg.n + 1) := by
    have hn_lt : cfg.n < 2 ^ (Nat.log 2 cfg.n + 1) := Nat.lt_pow_succ_log_self (by norm_num) cfg.n
    have hpow : cfg.n ^ 15 < (2 ^ (Nat.log 2 cfg.n + 1)) ^ 15 :=
      Nat.pow_lt_pow_left hn_lt (by norm_num)
    have hlt : 90000 * cfg.n ^ 15 < 2 ^ (17 + 15 * (Nat.log 2 cfg.n + 1)) := by
      have h90 : 90000 < 2 ^ 17 := by norm_num
      calc
        90000 * cfg.n ^ 15 < 2 ^ 17 * (2 ^ (Nat.log 2 cfg.n + 1)) ^ 15 :=
          Nat.mul_lt_mul'' h90 hpow
        _ = 2 ^ (17 + 15 * (Nat.log 2 cfg.n + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hne : 90000 * cfg.n ^ 15 ≠ 0 := Nat.mul_ne_zero (by omega) (pow_ne_zero 15 (by omega))
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow hne hlt)
  have hrat_le : ∀ q : ℚ, q.num.natAbs ≤ 90000 * cfg.n ^ 15 → q.den ≤ 90000 * cfg.n ^ 15 →
      ratBitLen q ≤ 35 * (Nat.log 2 cfg.n + 2) := by
    intro q h1 h2
    unfold ratBitLen
    have l1 : Nat.log 2 q.num.natAbs ≤ Nat.log 2 (90000 * cfg.n ^ 15) := Nat.log_mono_right h1
    have l2 : Nat.log 2 q.den ≤ Nat.log 2 (90000 * cfg.n ^ 15) := Nat.log_mono_right h2
    omega
  have hbox_le : ∀ i : Fin (cfg.n + 1),
      (cfg.inst.box i).bitLen ≤ 200 * cfg.n ^ 2 * (Nat.log 2 cfg.n + 2) := by
    intro i
    obtain ⟨hc1, hc2, hout⟩ := hbd i
    unfold Box.bitLen
    have hcost_bit := hrat_le _ hc1 hc2
    have hlist_le : ((cfg.inst.box i).outcomes.map (fun p => ratBitLen p.1 + ratBitLen p.2)).sum ≤
        (cfg.inst.box i).outcomes.length * (70 * (Nat.log 2 cfg.n + 2)) := by
      have haux : ∀ (l : List (ℚ × ℚ)),
          (∀ p ∈ l, ratBitLen p.1 + ratBitLen p.2 ≤ 70 * (Nat.log 2 cfg.n + 2)) →
          (l.map (fun p => ratBitLen p.1 + ratBitLen p.2)).sum ≤
            l.length * (70 * (Nat.log 2 cfg.n + 2)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have ha := h a List.mem_cons_self
          have ht := ih (fun p hp => h p (List.mem_cons_of_mem a hp))
          omega
      apply haux
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := hout p hp
      have r1 := hrat_le p.1 h1 h2
      have r2 := hrat_le p.2 h3 h4
      omega
    have hlen := cfg.inst_support_size_le i
    have h1 : (cfg.inst.box i).outcomes.length * (70 * (Nat.log 2 cfg.n + 2)) ≤
        (cfg.n ^ 2 + 3) * (70 * (Nat.log 2 cfg.n + 2)) := Nat.mul_le_mul_right _ hlen
    have hn2 : 16 ≤ cfg.n ^ 2 := by nlinarith
    have hlog2 : 2 ≤ Nat.log 2 cfg.n + 2 := by omega
    nlinarith
  unfold Instance.bitLen
  calc
    ∑ i : Fin (cfg.n + 1), (cfg.inst.box i).bitLen
        ≤ ∑ _ : Fin (cfg.n + 1), (200 * cfg.n ^ 2 * (Nat.log 2 cfg.n + 2)) :=
          Finset.sum_le_sum (fun i _ => hbox_le i)
    _ = (cfg.n + 1) * (200 * cfg.n ^ 2 * (Nat.log 2 cfg.n + 2)) := by simp
    _ ≤ 1000 * cfg.n ^ 3 * (Nat.log 2 cfg.n + 2) := by
          have hn1 : cfg.n + 1 ≤ 5 * cfg.n := by omega
          have hmul := Nat.mul_le_mul_right (200 * cfg.n ^ 2 * (Nat.log 2 cfg.n + 2)) hn1
          calc
            (cfg.n + 1) * (200 * cfg.n ^ 2 * (Nat.log 2 cfg.n + 2))
                ≤ 5 * cfg.n * (200 * cfg.n ^ 2 * (Nat.log 2 cfg.n + 2)) := hmul
            _ = 1000 * cfg.n ^ 3 * (Nat.log 2 cfg.n + 2) := by ring

end RegInstance

/-! ## Master Theorem (`FE284.fe284_disproof`) and Complexity Corollaries -/

/-- **Main Theorem (Strong NP-Hardness and Non-Existence of an FPTAS for PBNI):**
    Composing Lemma 4 (`regularize G0 k`) with the explicit rational PBNI reduction `cfg.inst`
    produces, for every CLIQUE instance `(G0, k)`, an exact rational PBNI instance with:
    1. Polynomial number of boxes, support size, rational numerators/denominators, binary bit length,
       and `1 / ε` in `n0 = |V(G0)|`;
    2. Exact optimality of `OPT` over all fully adaptive deterministic and randomized policies;
    3. A `± 4 ε OPT` value gap separating YES and NO instances around `τ_mid`;
    4. Direct zero-path clique witness extraction for any deterministic or randomized `(1 - ε)`-optimal
       policy (probability `> 7/8` on YES instances, probability `1` if deterministic, probability `0`
       on NO instances), projecting directly to a `k`-clique in `G0` in the nontrivial regime. -/
theorem fe284_disproof {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
    let cfg := regularize G0 k
    -- (1) Polynomial size, strong NP-hardness bounds, and accuracy parameter `ε ∈ (0, 1)`
    (cfg.n ≤ max 4 (2 * n0 ^ 2 + 2 * n0) ∧
     (∀ i : Fin (cfg.n + 1), (cfg.inst.box i).outcomes.length ≤ cfg.n ^ 2 + 3) ∧
     cfg.inst.maxRatBound (90000 * cfg.n ^ 15) ∧
     cfg.inst.bitLen ≤ 1000 * cfg.n ^ 3 * (Nat.log 2 cfg.n + 2) ∧
     0 < cfg.eps ∧ cfg.eps < 1 ∧
     1 / cfg.eps ≤ 10 ^ 9 * (cfg.n : ℚ) ^ 24) ∧
    -- (2) `OPT` is the exact supremum (attained maximum) over all deterministic & randomized policies
    ((∀ π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))), evalDet cfg.inst π ≤ OPT cfg.inst) ∧
     (∃ π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))), evalDet cfg.inst π = OPT cfg.inst) ∧
     (∀ (Ω : Type) [Fintype Ω] (w : Ω → ℚ),
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
        ∀ π : Ω → DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))),
          ∑ ω, w ω * evalDet cfg.inst (π ω) ≤ OPT cfg.inst)) ∧
    -- (3) Value Gap around `τ_mid`
    ((G0.HasClique k → cfg.tauMid + 4 * cfg.eps * OPT cfg.inst ≤ OPT cfg.inst) ∧
     (¬ G0.HasClique k → OPT cfg.inst ≤ cfg.tauMid - 4 * cfg.eps * OPT cfg.inst)) ∧
    -- (4) Direct zero-path witness extraction (deterministic & randomized) + nontrivial projection
    ((¬ G0.HasClique k →
        ∀ π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))), ¬ cfg.extractsClique π) ∧
     (G0.HasClique k →
        ∀ π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))),
          (1 - cfg.eps) * OPT cfg.inst ≤ evalDet cfg.inst π → cfg.extractsClique π) ∧
     (G0.HasClique k →
        ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℚ),
          (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
          ∀ π : Ω → DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))),
            (1 - cfg.eps) * OPT cfg.inst ≤ ∑ ω, w ω * evalDet cfg.inst (π ω) →
            7 / 8 < ∑ ω ∈ Finset.univ.filter (fun ω => cfg.extractsClique (π ω)), w ω) ∧
     ((4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg) →
        cfg.k = k ∧
        ∃ proj : Fin cfg.n → Fin n0,
          ∀ π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1))),
            cfg.extractsClique π →
            ((cfg.unopenedVerts π.zeroTrace.1).image proj).card = k ∧
            G0.IsClique ((cfg.unopenedVerts π.zeroTrace.1).image proj))) := by
  intro cfg
  have hiff : cfg.G.HasClique cfg.k ↔ G0.HasClique k := lemma4_regularize_hasClique_iff G0 k
  refine ⟨⟨lemma4_regularize_size G0 k, cfg.inst_support_size_le, cfg.inst_maxRatBound,
    cfg.inst_bitLen_le, cfg.eps_pos, cfg.eps_lt_one, cfg.inv_eps_le⟩,
    ⟨evalDet_le_OPT cfg.inst, exists_opt_detPolicy cfg.inst,
      fun Ω _ w hw0 hw1 π => evalRand_le_OPT cfg.inst w hw0 hw1 π⟩,
    ⟨fun h => cfg.gap_yes (hiff.mpr h), fun h => cfg.gap_no (fun hc => h (hiff.mp hc))⟩,
    ⟨fun h => cfg.extract_no (fun hc => h (hiff.mp hc)),
     fun h => cfg.extract_yes_det (hiff.mpr h),
     fun h Ω _ w hw0 hw1 π happrox => cfg.extract_yes_rand (hiff.mpr h) w hw0 hw1 π happrox,
     fun hnt => by
       obtain ⟨hk_eq, proj, hproj⟩ := lemma4_regularize_nontrivial_proj G0 k hnt
       refine ⟨hk_eq, proj, fun π ⟨_, _, hcard, hcl⟩ => hproj _ hcard hcl⟩⟩⟩

/-- Corollary 1: Any value-approximation FPTAS decides CLIQUE directly by comparing against `τ_mid`. -/
theorem fe284_value_fptas_decides_clique
    (valAlg : ∀ {N : ℕ}, Instance N → (ε : ℚ) → 0 < ε → ε < 1 → ℚ)
    (hAlg : ∀ {N : ℕ} (inst : Instance N) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1),
      (1 - ε) * OPT inst ≤ valAlg inst ε h0 h1 ∧
      valAlg inst ε h0 h1 ≤ (1 + ε) * OPT inst)
    {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
    let cfg := regularize G0 k
    (cfg.tauMid ≤ valAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one) ↔ G0.HasClique k := by
  intro cfg
  have hmain := fe284_disproof G0 k
  have hval := hAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one
  have hOPT0 : 0 < OPT cfg.inst := by
    have := cfg.OPT_ge_backupMean; linarith [cfg.M_rat_ge_two]
  have heps0 : 0 < cfg.eps := cfg.eps_pos
  constructor
  · intro hge
    by_contra hncl
    have hno := hmain.2.2.1.2 hncl
    nlinarith
  · intro hcl
    have hyes := hmain.2.2.1.1 hcl
    nlinarith

/-- Corollary 2: Any deterministic-policy FPTAS decides CLIQUE directly via a single zero-path run. -/
theorem fe284_det_policy_fptas_decides_clique
    (polAlg : ∀ {N : ℕ}, Instance N → (ε : ℚ) → 0 < ε → ε < 1 →
      DetPolicy (Finset.univ : Finset (Fin N)))
    (hAlg : ∀ {N : ℕ} (inst : Instance N) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1),
      (1 - ε) * OPT inst ≤ evalDet inst (polAlg inst ε h0 h1))
    {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
    let cfg := regularize G0 k
    cfg.extractsClique (polAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one) ↔ G0.HasClique k := by
  intro cfg
  have hmain := fe284_disproof G0 k
  constructor
  · intro hext
    by_contra hncl
    exact hmain.2.2.2.1 hncl _ hext
  · intro hcl
    exact hmain.2.2.2.2.1 hcl _ (hAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one)

/-- Corollary 3: Any randomized-policy FPTAS (even if the algorithm itself succeeds with probability
    `≥ 2/3` over its own coins `Ω_alg` in outputting a randomized policy over `Ω_pol`) yields a
    one-sided-error (RP) decider for CLIQUE with acceptance probability `> 7/12 > 1/2` on YES
    instances and `0` on NO instances. -/
theorem fe284_rand_policy_fptas_rp_decides_clique
    {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
    {Ω_alg Ω_pol : Type} [Fintype Ω_alg] [Fintype Ω_pol]
    (w_alg : Ω_alg → ℚ) (hwa0 : ∀ a, 0 ≤ w_alg a) (hwa1 : ∑ a, w_alg a = 1)
    (w_pol : Ω_alg → Ω_pol → ℚ)
    (hwp0 : ∀ a b, 0 ≤ w_pol a b) (hwp1 : ∀ a, ∑ b, w_pol a b = 1)
    (π : Ω_alg → Ω_pol →
      DetPolicy (Finset.univ : Finset (Fin ((regularize G0 k).n + 1))))
    (hsucc :
      2 / 3 ≤ ∑ a ∈ Finset.univ.filter (fun a =>
        (1 - (regularize G0 k).eps) * OPT (regularize G0 k).inst ≤
          ∑ b, w_pol a b * evalDet (regularize G0 k).inst (π a b)), w_alg a) :
    let cfg := regularize G0 k
    let acceptProb : ℚ :=
      ∑ a : Ω_alg, w_alg a *
        ∑ b ∈ Finset.univ.filter (fun b => cfg.extractsClique (π a b)), w_pol a b
    (G0.HasClique k → 7 / 12 < acceptProb) ∧
    (¬ G0.HasClique k → acceptProb = 0) := by
  intro cfg acceptProb
  have _ := hwa1
  have hmain := fe284_disproof G0 k
  constructor
  · intro hcl
    let goodAlg := Finset.univ.filter (fun a : Ω_alg =>
      (1 - cfg.eps) * OPT cfg.inst ≤ ∑ b, w_pol a b * evalDet cfg.inst (π a b))
    have hgood_nonneg : ∀ a : Ω_alg,
        0 ≤ w_alg a * ∑ b ∈ Finset.univ.filter (fun b => cfg.extractsClique (π a b)), w_pol a b :=
      fun a => mul_nonneg (hwa0 a) (Finset.sum_nonneg (fun b _ => hwp0 a b))
    have h1 :
        ∑ a ∈ goodAlg,
            w_alg a * ∑ b ∈ Finset.univ.filter (fun b => cfg.extractsClique (π a b)), w_pol a b ≤
          acceptProb :=
      Finset.sum_le_univ_sum_of_nonneg hgood_nonneg
    have h2 :
        (∑ a ∈ goodAlg, w_alg a) * (7 / 8) <
          ∑ a ∈ goodAlg,
            w_alg a * ∑ b ∈ Finset.univ.filter (fun b => cfg.extractsClique (π a b)), w_pol a b := by
      have hne : ∃ a ∈ goodAlg, 0 < w_alg a := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ a ∈ goodAlg, w_alg a = 0 :=
          Finset.sum_eq_zero (fun a ha => le_antisymm (hnone a ha) (hwa0 a))
        linarith
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum ?_ ?_
      · intro a ha
        have happrox := (Finset.mem_filter.mp ha).2
        have hgt := hmain.2.2.2.2.2.1 hcl Ω_pol (w_pol a) (hwp0 a) (hwp1 a) (π a) happrox
        exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (hwa0 a)
      · rcases hne with ⟨a₀, ha₀, hwa₀⟩
        have happrox := (Finset.mem_filter.mp ha₀).2
        have hgt := hmain.2.2.2.2.2.1 hcl Ω_pol (w_pol a₀) (hwp0 a₀) (hwp1 a₀) (π a₀) happrox
        exact ⟨a₀, ha₀, mul_lt_mul_of_pos_left hgt hwa₀⟩
    linarith
  · intro hncl
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hzero :
        ∑ b ∈ Finset.univ.filter (fun b => cfg.extractsClique (π a b)), w_pol a b = 0 := by
      refine Finset.sum_eq_zero (fun b hb => ?_)
      exact absurd (Finset.mem_filter.mp hb).2 (hmain.2.2.2.1 hncl (π a b))
    rw [hzero, mul_zero]

#print axioms FE284.fe284_disproof
#print axioms FE284.fe284_value_fptas_decides_clique
#print axioms FE284.fe284_det_policy_fptas_decides_clique
#print axioms FE284.fe284_rand_policy_fptas_rp_decides_clique

end FE284
