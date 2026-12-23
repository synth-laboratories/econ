import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Induction
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped BigOperators
open Set

namespace FE244

noncomputable section

variable {ι : Type} {A : ι → Type}

/-- Internal vertices have nonempty finite child sets. The type of leaves retains each
distinct path, including paths with identical payoffs. -/
inductive Tree (A : ι → Type) where
  | terminal (sender receiver : Set.Icc (0 : ℝ) 1)
  | chance (n : ℕ) (next : Fin (n + 1) → Tree A)
  | decision (i : ι) (next : A i → Tree A)

namespace Tree

def Leaf : Tree A → Type
  | .terminal _ _ => Unit
  | .chance _ k => Σ a, Leaf (k a)
  | .decision _ k => Σ a, Leaf (k a)

def Plan : Tree A → Type
  | .terminal _ _ => Unit
  | .chance _ k => ∀ a, Plan (k a)
  | .decision i k => A i × (∀ a, Plan (k a))

def Law : Tree A → Type
  | .terminal _ _ => Unit
  | .chance n k => ↥(stdSimplex ℝ (Fin (n + 1))) × (∀ a, Law (k a))
  | .decision _ k => ∀ a, Law (k a)

variable [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

instance leafFintype (t : Tree A) : Fintype t.Leaf := by
  induction t with
  | terminal => exact inferInstanceAs (Fintype Unit)
  | chance n k ih =>
    change Fintype (Σ a, (k a).Leaf)
    letI := ih
    infer_instance
  | decision i k ih =>
    change Fintype (Σ a, (k a).Leaf)
    letI := ih
    infer_instance

instance leafNonempty (t : Tree A) : Nonempty t.Leaf := by
  induction t with
  | terminal => exact inferInstanceAs (Nonempty Unit)
  | chance n k ih => exact ⟨⟨0, Classical.choice (ih 0)⟩⟩
  | decision i k ih =>
    let a : A i := Classical.choice inferInstance
    exact ⟨⟨a, Classical.choice (ih a)⟩⟩

instance planFintype (t : Tree A) : Fintype t.Plan := by
  classical
  induction t with
  | terminal => exact inferInstanceAs (Fintype Unit)
  | chance n k ih =>
    change Fintype (∀ a, (k a).Plan)
    letI := ih
    infer_instance
  | decision i k ih =>
    change Fintype (A i × (∀ a, (k a).Plan))
    letI := ih
    infer_instance

instance planNonempty (t : Tree A) : Nonempty t.Plan := by
  induction t with
  | terminal => exact inferInstanceAs (Nonempty Unit)
  | chance n k ih => exact ⟨fun a => Classical.choice (ih a)⟩
  | decision i k ih => exact ⟨Classical.choice inferInstance, fun a => Classical.choice (ih a)⟩

instance lawNonempty (t : Tree A) : Nonempty t.Law := by
  classical
  induction t with
  | terminal => exact inferInstanceAs (Nonempty Unit)
  | chance n k ih =>
    exact ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ _⟩, fun a => Classical.choice (ih a)⟩
  | decision i k ih => exact ⟨fun a => Classical.choice (ih a)⟩

instance lawTopology (t : Tree A) : TopologicalSpace t.Law := by
  induction t with
  | terminal => exact ⊥
  | chance n k ih =>
    change TopologicalSpace (↥(stdSimplex ℝ (Fin (n + 1))) × (∀ a, (k a).Law))
    letI := ih
    infer_instance
  | decision i k ih =>
    change TopologicalSpace (∀ a, (k a).Law)
    letI := ih
    infer_instance

instance lawCompact (t : Tree A) : CompactSpace t.Law := by
  induction t with
  | terminal f u =>
    letI : Finite (Tree.terminal (A := A) f u).Law := inferInstanceAs (Finite Unit)
    exact Finite.compactSpace
  | chance n k ih =>
    change @CompactSpace (↥(stdSimplex ℝ (Fin (n + 1))) × (∀ a, (k a).Law)) _
    letI := ih
    infer_instance
  | decision i k ih =>
    change @CompactSpace (∀ a, (k a).Law) _
    letI := ih
    infer_instance

def sender : (t : Tree A) → t.Leaf → ℝ
  | .terminal f _, _ => f
  | .chance _ k, ⟨a, z⟩ => sender (k a) z
  | .decision _ k, ⟨a, z⟩ => sender (k a) z

def receiver : (t : Tree A) → t.Leaf → ℝ
  | .terminal _ u, _ => u
  | .chance _ k, ⟨a, z⟩ => receiver (k a) z
  | .decision _ k, ⟨a, z⟩ => receiver (k a) z

theorem sender_mem (t : Tree A) (z : t.Leaf) : t.sender z ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | terminal f u => exact f.2
  | chance n k ih => exact ih z.1 z.2
  | decision i k ih => exact ih z.1 z.2

theorem receiver_mem (t : Tree A) (z : t.Leaf) : t.receiver z ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | terminal f u => exact u.2
  | chance n k ih => exact ih z.1 z.2
  | decision i k ih => exact ih z.1 z.2

/-- The chance factors along a leaf's path. -/
def chanceWeight : (t : Tree A) → t.Law → t.Leaf → ℝ
  | .terminal _ _, _, _ => 1
  | .chance _ k, p, ⟨a, z⟩ => p.1.val a * chanceWeight (k a) (p.2 a) z
  | .decision _ k, p, ⟨a, z⟩ => chanceWeight (k a) (p a) z

theorem chanceWeight_mem (t : Tree A) (p : t.Law) (z : t.Leaf) :
    t.chanceWeight p z ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | terminal => exact ⟨zero_le_one, le_rfl⟩
  | chance n k ih =>
    obtain ⟨a, z⟩ := z
    have hp := mem_Icc_of_mem_stdSimplex p.1.property a
    have hk := ih a (p.2 a) z
    exact ⟨mul_nonneg hp.1 hk.1, mul_le_one₀ hp.2 hk.1 hk.2⟩
  | decision i k ih => exact ih z.1 (p z.1) z.2

theorem continuous_chanceWeight (t : Tree A) (z : t.Leaf) :
    Continuous (fun p : t.Law => t.chanceWeight p z) := by
  induction t with
  | terminal => exact continuous_const
  | chance n k ih =>
    obtain ⟨a, z⟩ := z
    change Continuous (fun p : ↥(stdSimplex ℝ (Fin (n + 1))) × (∀ a, (k a).Law) =>
      p.1.val a * (k a).chanceWeight (p.2 a) z)
    exact ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((ih a z).comp ((continuous_apply a).comp continuous_snd))
  | decision i k ih =>
    exact (ih z.1 z.2).comp (continuous_apply z.1)

open Classical in
/-- The indicator that a pure recommendation plan obeys every receiver edge of a path. -/
def follows : (t : Tree A) → t.Plan → t.Leaf → ℝ
  | .terminal _ _, _, _ => 1
  | .chance _ k, s, ⟨a, z⟩ => follows (k a) (s a) z
  | .decision _ k, s, ⟨a, z⟩ =>
    if s.1 = a then follows (k a) (s.2 a) z else 0

theorem follows_mem (t : Tree A) (s : t.Plan) (z : t.Leaf) :
    t.follows s z ∈ Icc (0 : ℝ) 1 := by
  classical
  induction t with
  | terminal => exact ⟨zero_le_one, le_rfl⟩
  | chance n k ih => exact ih z.1 (s z.1) z.2
  | decision i k ih =>
    obtain ⟨a, z⟩ := z
    change (if s.1 = a then (k a).follows (s.2 a) z else 0) ∈ Icc (0 : ℝ) 1
    split
    · exact ih a (s.2 a) z
    · exact ⟨le_rfl, zero_le_one⟩

theorem pure_mass (t : Tree A) (s : t.Plan) (p : t.Law) :
    ∑ z : t.Leaf, t.chanceWeight p z * t.follows s z = 1 := by
  classical
  induction t with
  | terminal => change (∑ _ : Unit, (1 : ℝ) * 1) = 1
                simp
  | chance n k ih =>
    change (∑ z : (Σ a, (k a).Leaf),
      (p.1.val z.1 * (k z.1).chanceWeight (p.2 z.1) z.2) *
        (k z.1).follows (s z.1) z.2) = 1
    rw [Fintype.sum_sigma]
    simp_rw [mul_assoc, ← Finset.mul_sum, ih, mul_one]
    exact p.1.property.2
  | decision i k ih =>
    change (∑ z : (Σ a, (k a).Leaf), (k z.1).chanceWeight (p z.1) z.2 *
      (if s.1 = z.1 then (k z.1).follows (s.2 z.1) z.2 else 0)) = 1
    rw [Fintype.sum_sigma]
    simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, ih]
    simp

/-- A direct scheme draws a private pure plan. Before a stop, the preceding
recommendations agree with the actions recorded on the visited path. -/
abbrev Scheme (t : Tree A) := ↥(stdSimplex ℝ t.Plan)

def pure (t : Tree A) (s : t.Plan) : t.Scheme := by
  classical
  exact ⟨Pi.single s 1, single_mem_stdSimplex ℝ s⟩

def exposure (t : Tree A) (b : t.Scheme) (z : t.Leaf) : ℝ :=
  ∑ s, b.val s * t.follows s z

def terminalProb (t : Tree A) (p : t.Law) (b : t.Scheme) (z : t.Leaf) : ℝ :=
  t.chanceWeight p z * t.exposure b z

theorem exposure_mem (t : Tree A) (b : t.Scheme) (z : t.Leaf) :
    t.exposure b z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (b.property.1 s) (t.follows_mem s z).1, ?_⟩
  calc
    t.exposure b z ≤ ∑ s, b.val s := Finset.sum_le_sum fun s _ => by
      simpa using mul_le_mul_of_nonneg_left (t.follows_mem s z).2 (b.property.1 s)
    _ = 1 := b.property.2

theorem terminalProb_nonneg (t : Tree A) (p : t.Law) (b : t.Scheme) (z : t.Leaf) :
    0 ≤ t.terminalProb p b z :=
  mul_nonneg (t.chanceWeight_mem p z).1 (t.exposure_mem b z).1

theorem terminalProb_sum (t : Tree A) (p : t.Law) (b : t.Scheme) :
    ∑ z, t.terminalProb p b z = 1 := by
  unfold terminalProb exposure
  simp_rw [Finset.mul_sum, mul_left_comm (t.chanceWeight p _) (b.val _), ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, pure_mass, mul_one]
  exact b.property.2

def payoff (t : Tree A) (g : t.Leaf → ℝ) (b : t.Scheme) (p : t.Law) : ℝ :=
  ∑ z, t.terminalProb p b z * g z

def F (t : Tree A) := t.payoff t.sender
def U (t : Tree A) := t.payoff t.receiver

theorem payoff_mem (t : Tree A) (g : t.Leaf → ℝ) (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1)
    (b : t.Scheme) (p : t.Law) : t.payoff g b p ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg (t.terminalProb_nonneg p b z) (hg z).1, ?_⟩
  calc
    t.payoff g b p ≤ ∑ z, t.terminalProb p b z := Finset.sum_le_sum fun z _ => by
      simpa using mul_le_mul_of_nonneg_left (hg z).2 (t.terminalProb_nonneg p b z)
    _ = 1 := t.terminalProb_sum p b

theorem continuous_payoff (t : Tree A) (g : t.Leaf → ℝ) :
    Continuous (fun bp : t.Scheme × t.Law => t.payoff g bp.1 bp.2) := by
  apply continuous_finsetSum
  intro z _
  refine (((t.continuous_chanceWeight z).comp continuous_snd).mul ?_).mul continuous_const
  apply continuous_finsetSum
  intro s _
  exact ((continuous_apply s).comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const

abbrev Move (A : ι → Type) := Σ i, A i
abbrev Continuation (A : ι → Type) := ∀ i, A i
abbrev Policy (A : ι → Type) := ∀ i, A i → Option (Continuation A)

def obey : Policy A := fun _ _ => none

/-- At a first stop the receiver selects a full continuation using the current
information set and recommendation. The saved continuation ignores later signals. -/
def response (π : Policy A) (i : ι) (r : A i) :
    Option (Continuation A) → Option (Continuation A)
  | none => π i r
  | some c => some c

def act (i : ι) (r : A i) : Option (Continuation A) → A i
  | none => r
  | some c => c i

def projectPlan (π : Policy A) : (t : Tree A) → Option (Continuation A) → t.Plan → t.Plan
  | .terminal _ _, _, _ => ()
  | .chance _ k, c, s => fun a => projectPlan π (k a) c (s a)
  | .decision i k, c, s =>
    let next := response π i s.1 c
    (act i s.1 next, fun a => projectPlan π (k a) next (s.2 a))

theorem projectPlan_obey (t : Tree A) (s : t.Plan) :
    projectPlan obey t none s = s := by
  induction t with
  | terminal => cases s; rfl
  | chance n k ih => exact funext fun a => ih a (s a)
  | decision i k ih => exact Prod.ext rfl (funext fun a => ih a (s.2 a))

/-- Perfect recall identifies the preceding information sets and actions at each
receiver vertex. The list grows only when the receiver takes an action. -/
def Recall (past : ι → List (Move A)) : (t : Tree A) → List (Move A) → Prop
  | .terminal _ _, _ => True
  | .chance _ k, h => ∀ a, Recall past (k a) h
  | .decision i k, h => past i = h ∧ ∀ a, Recall past (k a) (h ++ [⟨i, a⟩])

def push {X Y : Type} [Fintype X] [Fintype Y]
    (m : ↥(stdSimplex ℝ X)) (b : X → Y) : ↥(stdSimplex ℝ Y) := by
  classical
  refine ⟨fun y => ∑ x, if b x = y then m.val x else 0, ?_, ?_⟩
  · exact fun y => Finset.sum_nonneg fun x _ => by split <;> simp [m.property.1]
  · rw [Finset.sum_comm]
    simpa using m.property.2

theorem sum_push {X Y : Type} [Fintype X] [Fintype Y]
    (m : ↥(stdSimplex ℝ X)) (b : X → Y) (g : Y → ℝ) :
    ∑ y, (push m b).val y * g y = ∑ x, m.val x * g (b x) := by
  classical
  simp only [push, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem continuous_push {X Y : Type} [Fintype X] [Fintype Y] (b : X → Y) :
    Continuous (fun m : ↥(stdSimplex ℝ X) => push m b) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro y
  apply continuous_finsetSum
  intro x _
  change Continuous (fun m : ↥(stdSimplex ℝ X) => if b x = y then m.val x else 0)
  by_cases h : b x = y
  · simp only [h, if_true]
    exact (continuous_apply x).comp continuous_subtype_val
  · simp only [h, if_false]
    exact continuous_const

def project (t : Tree A) (π : Policy A) (b : t.Scheme) : t.Scheme :=
  push b (projectPlan π t none)

def devPayoff (t : Tree A) (π : Policy A) (b : t.Scheme) (p : t.Law) : ℝ :=
  t.U (t.project π b) p

theorem exposure_project (t : Tree A) (π : Policy A) (b : t.Scheme) (z : t.Leaf) :
    t.exposure (t.project π b) z = ∑ s, b.val s * t.follows (projectPlan π t none s) z :=
  sum_push b _ _

theorem devPayoff_obey (t : Tree A) (b : t.Scheme) (p : t.Law) :
    t.devPayoff obey b p = t.U b p := by
  simp only [devPayoff, U, payoff, terminalProb, exposure_project, projectPlan_obey]
  rfl

end Tree

end

end FE244


namespace FE244

noncomputable section

namespace Tree

variable {ι : Type} {A : ι → Type}
variable [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def advance (τ : Policy A) (s : Continuation A) (c : Option (Continuation A))
    (m : Move A) : Option (Continuation A) :=
  response τ m.1 (s m.1) c

def switched (past : ι → List (Move A)) (n : ℕ) (τ : Policy A) (s : Continuation A) :
    Continuation A :=
  fun i => act i (s i) (response τ i (s i)
    (((past i).drop n).foldl (advance τ s) none))

def composed (past : ι → List (Move A)) (π τ : Policy A) : Policy A := fun i r =>
  match π i r with
  | none => τ i r
  | some s => some (switched past (past i).length τ s)

theorem projectPlan_stopped (t : Tree A) (c : Continuation A)
    (π τ : Policy A) (x y : t.Plan) :
    projectPlan π t (some c) x = projectPlan τ t (some c) y := by
  induction t with
  | terminal => rfl
  | chance n k ih => exact funext fun a => ih a (x a) (y a)
  | decision i k ih => exact Prod.ext rfl (funext fun a => ih a (x.2 a) (y.2 a))

private theorem drop_append_one {X : Type} (h : List X) (a : X) (n : ℕ)
    (hn : n ≤ h.length) : (h ++ [a]).drop n = h.drop n ++ [a] := by
  induction h generalizing n with
  | nil =>
    have : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    rfl
  | cons b h ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact ih n (Nat.le_of_succ_le_succ hn)

theorem compose_stopped (past : ι → List (Move A)) (n : ℕ) (π τ κ : Policy A)
    (s : Continuation A) (t : Tree A) (h : List (Move A))
    (hr : t.Recall past h) (hn : n ≤ h.length) (x : t.Plan) :
    projectPlan τ t ((h.drop n).foldl (advance τ s) none) (projectPlan π t (some s) x) =
      projectPlan κ t (some (switched past n τ s)) x := by
  induction t generalizing h with
  | terminal => rfl
  | chance a k ih => exact funext fun b => ih b h (hr b) hn (x b)
  | decision i k ih =>
    obtain ⟨hi, hk⟩ := hr
    apply Prod.ext
    · simp [projectPlan, response, act, switched, hi]
    · funext a
      have he := ih a (h ++ [⟨i, a⟩]) (hk a) (by simpa using Nat.le_succ_of_le hn)
        (x.2 a)
      rw [drop_append_one h _ _ hn, List.foldl_append] at he
      simpa [projectPlan, response, act, advance] using he

theorem projectPlan_compose (past : ι → List (Move A))
    (π τ : Policy A) (t : Tree A) (h : List (Move A))
    (hr : t.Recall past h) (x : t.Plan) :
    projectPlan τ t none (projectPlan π t none x) =
      projectPlan (composed past π τ) t none x := by
  induction t generalizing h with
  | terminal => rfl
  | chance a k ih => exact funext fun b => ih b h (hr b) (x b)
  | decision i k ih =>
    obtain ⟨hi, hk⟩ := hr
    cases hπ : π i x.1 with
    | none =>
      cases hτ : τ i x.1 with
      | none =>
        apply Prod.ext
        · simp [projectPlan, response, act, composed, hπ, hτ]
        · funext a
          simpa [projectPlan, response, act, composed, hπ, hτ] using
            ih a (h ++ [⟨i, a⟩]) (hk a) (x.2 a)
      | some c =>
        apply Prod.ext
        · simp [projectPlan, response, act, composed, hπ, hτ]
        · funext a
          simpa [projectPlan, response, act, composed, hπ, hτ] using
            projectPlan_stopped (k a) c τ (composed past π τ)
              (projectPlan π (k a) none (x.2 a)) (x.2 a)
    | some s =>
      apply Prod.ext
      · simp [projectPlan, response, act, composed, hπ, switched]
      · funext a
        have hn : (past i).length ≤ h.length := by rw [hi]
        have he := compose_stopped past (past i).length π τ (composed past π τ) s
          (k a) (h ++ [⟨i, a⟩]) (hk a) (by simpa using Nat.le_succ_of_le hn) (x.2 a)
        rw [drop_append_one h _ _ hn, ← hi, List.drop_length] at he
        simpa [List.foldl, advance, projectPlan, response, act, composed, hπ] using he

theorem project_compose_exposure (past : ι → List (Move A)) (t : Tree A)
    (hr : t.Recall past []) (π τ : Policy A) (b : t.Scheme) (z : t.Leaf) :
    t.exposure (t.project τ (t.project π b)) z =
      t.exposure (t.project (composed past π τ) b) z := by
  rw [exposure_project, project, sum_push, exposure_project]
  simp_rw [projectPlan_compose past π τ t [] hr]

theorem devPayoff_compose (past : ι → List (Move A)) (t : Tree A)
    (hr : t.Recall past []) (π τ : Policy A) (b : t.Scheme) (p : t.Law) :
    t.devPayoff τ (t.project π b) p = t.devPayoff (composed past π τ) b p := by
  simp only [devPayoff, U, payoff, terminalProb, project_compose_exposure past t hr]

theorem continuous_devPayoff (t : Tree A) (π : Policy A) :
    Continuous (fun bp : t.Scheme × t.Law => t.devPayoff π bp.1 bp.2) := by
  simp only [devPayoff, U, payoff, terminalProb, exposure_project]
  apply continuous_finsetSum
  intro z _
  refine (((t.continuous_chanceWeight z).comp continuous_snd).mul ?_).mul continuous_const
  apply continuous_finsetSum
  intro s _
  exact ((continuous_apply s).comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const

theorem continuous_payoff_law (t : Tree A) (g : t.Leaf → ℝ) (b : t.Scheme) :
    Continuous (fun p : t.Law => t.payoff g b p) := by
  unfold payoff terminalProb
  apply continuous_finsetSum
  intro z _
  exact ((t.continuous_chanceWeight z).mul continuous_const).mul continuous_const

instance : Nonempty (Policy A) := ⟨obey⟩

/-- Maximization is over deterministic first-stop rules. A randomized rule
samples deterministic choices at its finitely many observable histories. -/
def D (t : Tree A) (b : t.Scheme) (p : t.Law) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (fun π : Policy A => t.devPayoff π b p)

theorem devPayoff_le_D (t : Tree A) (π : Policy A) (b : t.Scheme) (p : t.Law) :
    t.devPayoff π b p ≤ t.D b p := by
  classical
  exact Finset.le_sup' (f := fun π : Policy A => t.devPayoff π b p) (Finset.mem_univ π)

theorem D_le (t : Tree A) (b : t.Scheme) (p : t.Law) (r : ℝ)
    (h : ∀ π, t.devPayoff π b p ≤ r) : t.D b p ≤ r := by
  classical
  exact Finset.sup'_le _ _ (fun π _ => h π)

theorem D_attained (t : Tree A) (b : t.Scheme) (p : t.Law) :
    ∃ π, t.D b p = t.devPayoff π b p := by
  classical
  obtain ⟨π, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun π : Policy A => t.devPayoff π b p)
  exact ⟨π, h⟩

theorem U_le_D (t : Tree A) (b : t.Scheme) (p : t.Law) : t.U b p ≤ t.D b p := by
  rw [← t.devPayoff_obey b p]
  exact t.devPayoff_le_D obey b p

theorem D_project_le (t : Tree A) (past : ι → List (Move A)) (hr : t.Recall past [])
    (π : Policy A) (b : t.Scheme) (p : t.Law) : t.D (t.project π b) p ≤ t.D b p := by
  apply t.D_le
  intro τ
  rw [devPayoff_compose past t hr]
  exact t.devPayoff_le_D _ b p

def Persuasive (t : Tree A) (b : t.Scheme) (p : t.Law) : Prop := t.D b p = t.U b p

theorem persuasive_iff (t : Tree A) (b : t.Scheme) (p : t.Law) :
    t.Persuasive b p ↔ ∀ π, t.devPayoff π b p ≤ t.U b p := by
  constructor
  · intro h π
    exact (t.devPayoff_le_D π b p).trans_eq h
  · intro h
    exact le_antisymm (t.D_le b p _ h) (t.U_le_D b p)

theorem sum_pure (t : Tree A) (s : t.Plan) (g : t.Plan → ℝ) :
    ∑ r, (t.pure s).val r * g r = g s := by
  classical
  simp [pure, Pi.single_apply, ite_mul]

theorem devPayoff_pure (t : Tree A) (π : Policy A) (s : t.Plan) (p : t.Law) :
    t.devPayoff π (t.pure s) p = t.U (t.pure (projectPlan π t none s)) p := by
  simp only [devPayoff, U, payoff, terminalProb, exposure_project]
  apply Finset.sum_congr rfl
  intro z _
  unfold exposure
  rw [sum_pure, sum_pure]

theorem persuasive_exists (t : Tree A) (p : t.Law) :
    ∃ b, t.Persuasive b p := by
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun s : t.Plan => t.U (t.pure s) p)
  refine ⟨t.pure s, (t.persuasive_iff _ _).2 fun π => ?_⟩
  rw [devPayoff_pure, ← hs]
  exact Finset.le_sup' (f := fun s : t.Plan => t.U (t.pure s) p) (Finset.mem_univ _)

theorem persuasive_closed (t : Tree A) :
    IsClosed {bp : t.Scheme × t.Law | t.Persuasive bp.1 bp.2} := by
  have he : {bp : t.Scheme × t.Law | t.Persuasive bp.1 bp.2} =
      ⋂ π : Policy A, {bp : t.Scheme × t.Law | t.devPayoff π bp.1 bp.2 ≤ t.U bp.1 bp.2} := by
    ext bp
    simpa only [mem_setOf_eq, mem_iInter] using t.persuasive_iff bp.1 bp.2
  rw [he]
  exact isClosed_iInter fun π =>
    isClosed_le (t.continuous_devPayoff π) (t.continuous_payoff t.receiver)

structure Optimistic (t : Tree A) (Q : Set t.Law) where
  scheme : t.Scheme
  law : t.Law
  mem_law : law ∈ Q
  persuasive : t.Persuasive scheme law
  optimal : ∀ b p, p ∈ Q → t.Persuasive b p → t.F b p ≤ t.F scheme law

set_option maxHeartbeats 1500000 in
theorem optimistic_exists (t : Tree A) (Q : Set t.Law) (hQ : IsCompact Q) (hne : Q.Nonempty) :
    Nonempty (t.Optimistic Q) := by
  let S : Set (t.Scheme × t.Law) :=
    (Set.univ ×ˢ Q) ∩ {bp : t.Scheme × t.Law | t.Persuasive bp.1 bp.2}
  have hu : IsCompact (Set.univ : Set t.Scheme) := isCompact_univ
  have hp : IsCompact ((Set.univ : Set t.Scheme) ×ˢ Q) := hu.prod hQ
  have hc : IsCompact S := hp.inter_right t.persuasive_closed
  have hn : S.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨b, hb⟩ := t.persuasive_exists p
    exact ⟨(b,p), ⟨trivial, hp⟩, hb⟩
  have hf : Continuous (fun bp : t.Scheme × t.Law => t.F bp.1 bp.2) :=
    t.continuous_payoff t.sender
  obtain ⟨⟨b,p⟩, hm, hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  refine ⟨⟨b,p,hm.1.2,hm.2,?_⟩⟩
  intro b' p' hp' hb'
  exact hmax (show (b',p') ∈ S from ⟨⟨trivial,hp'⟩,hb'⟩)

def optimistic (t : Tree A) (Q : Set t.Law) (hQ : IsCompact Q) (hne : Q.Nonempty) :
    t.Optimistic Q := Classical.choice (t.optimistic_exists Q hQ hne)

def benchmarkPlan (t : Tree A) (p : t.Law) : t.Scheme :=
  (t.optimistic {p} isCompact_singleton (singleton_nonempty p)).scheme

def benchmark (t : Tree A) (p : t.Law) : ℝ := t.F (t.benchmarkPlan p) p

theorem benchmark_spec (t : Tree A) (p : t.Law) :
    t.Persuasive (t.benchmarkPlan p) p ∧
      ∀ b, t.Persuasive b p → t.F b p ≤ t.benchmark p := by
  let o := t.optimistic {p} isCompact_singleton (singleton_nonempty p)
  have he : o.law = p := o.mem_law
  change t.Persuasive o.scheme p ∧ ∀ b, t.Persuasive b p → t.F b p ≤ t.F o.scheme p
  constructor
  · exact Eq.mp (congrArg (fun q => t.Persuasive o.scheme q) he) o.persuasive
  · intro b hb
    have ho := o.optimal b p (mem_singleton p) hb
    rwa [he] at ho

structure Worst (t : Tree A) (b : t.Scheme) (Q : Set t.Law) where
  policy : Policy A
  law : t.Law
  mem_law : law ∈ Q
  optimal : ∀ p ∈ Q, ∀ π, t.devPayoff π b p ≤ t.devPayoff policy b law

theorem worst_exists (t : Tree A) (b : t.Scheme) (Q : Set t.Law) (hQ : IsCompact Q)
    (hne : Q.Nonempty) : Nonempty (t.Worst b Q) := by
  classical
  have ex (π : Policy A) : ∃ p ∈ Q, IsMaxOn (fun p => t.devPayoff π b p) Q p := by
    have hf : Continuous (fun p : t.Law => t.devPayoff π b p) :=
      t.continuous_payoff_law t.receiver (t.project π b)
    exact hQ.exists_isMaxOn hne hf.continuousOn
  choose loc hmem hmax using ex
  let g := fun π => t.devPayoff π b (loc π)
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  refine ⟨⟨π, loc π, hmem π, fun p hp τ => ?_⟩⟩
  have hh : g τ ≤ g π := hπ ▸ Finset.le_sup' (f := g) (Finset.mem_univ τ)
  exact ((hmax τ) hp).trans hh

def worst (t : Tree A) (b : t.Scheme) (Q : Set t.Law) (hQ : IsCompact Q) (hne : Q.Nonempty) :
    t.Worst b Q := Classical.choice (t.worst_exists b Q hQ hne)

end Tree

end

end FE244


namespace FE244

noncomputable section

open Classical in
def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by
  classical
  simp only [mark]
  split <;> norm_num

theorem mark_le_one (P : Prop) : mark P ≤ 1 := by
  classical
  simp only [mark]
  split <;> norm_num

def rounds {Z : Type} (g : List Z → ℝ) : List Z → ℝ
  | [] => 0
  | _ :: h => rounds g h + g h

theorem rounds_nonneg {Z : Type} (g : List Z → ℝ) (hg : ∀ h, 0 ≤ g h) (h : List Z) :
    0 ≤ rounds g h := by
  induction h with
  | nil => exact le_rfl
  | cons z h ih => exact add_nonneg ih (hg h)

theorem rounds_le {Z : Type} (g j : List Z → ℝ) (h : List Z)
    (hj : ∀ h', g h' ≤ j h') : rounds g h ≤ rounds j h := by
  induction h with
  | nil => exact le_rfl
  | cons z h ih => exact add_le_add ih (hj h)

theorem rounds_const {Z : Type} (h : List Z) (c : ℝ) :
    rounds (fun _ => c) h = (h.length : ℝ) * c := by
  induction h with
  | nil => simp [rounds]
  | cons z h ih => simp [rounds, ih, Nat.cast_succ, add_mul]

theorem rounds_add {Z : Type} (g j : List Z → ℝ) (h : List Z) :
    rounds (fun h => g h + j h) h = rounds g h + rounds j h := by
  induction h with
  | nil => simp [rounds]
  | cons z h ih => simp only [rounds, ih]; ring

theorem rounds_mul {Z : Type} (g : List Z → ℝ) (c : ℝ) (h : List Z) :
    rounds (fun h => c * g h) h = c * rounds g h := by
  induction h with
  | nil => simp [rounds]
  | cons z h ih => simp only [rounds, ih]; ring

theorem rounds_sum {Z X : Type} [Fintype X] (g : X → List Z → ℝ) (h : List Z) :
    rounds (fun h => ∑ x, g x h) h = ∑ x, rounds (g x) h := by
  induction h with
  | nil => simp [rounds]
  | cons z h ih => simp [rounds, ih, Finset.sum_add_distrib]

def Trace (Z : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Trace Z n × Z

instance {Z : Type} [Fintype Z] (n : ℕ) : Fintype (Trace Z n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    change Fintype (Trace Z n × Z)
    letI := ih
    infer_instance

/-- Most recent label first. The learner sees only this list. -/
def labels {Z : Type} : {n : ℕ} → Trace Z n → List Z
  | 0, _ => []
  | _ + 1, (h,z) => z :: labels h

@[simp] theorem labels_length {Z : Type} {n : ℕ} (v : Trace Z n) : (labels v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => change (labels v.1).length + 1 = n + 1; rw [ih]

def traceProb {Z : Type} (K : List Z → Z → ℝ) : {n : ℕ} → Trace Z n → ℝ
  | 0, _ => 1
  | _ + 1, (h,z) => traceProb K h * K (labels h) z

namespace FiniteProcess

variable {Z : Type} [Fintype Z]
variable (K : List Z → Z → ℝ)

def mean (n : ℕ) (g : List Z → ℝ) : ℝ :=
  ∑ v : Trace Z n, traceProb K v * g (labels v)

theorem mean_zero (g : List Z → ℝ) : mean K 0 g = g [] := by
  change (∑ _ : Unit, 1 * g []) = g []
  simp

theorem mean_succ (g : List Z → ℝ) (n : ℕ) :
    mean K (n+1) g = ∑ v : Trace Z n, traceProb K v * ∑ z, K (labels v) z * g (z :: labels v) := by
  change (∑ v : Trace Z n × Z, (traceProb K v.1 * K (labels v.1) v.2) *
    g (v.2 :: labels v.1)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, mul_assoc]

variable (hK : ∀ h z, 0 ≤ K h z) (hs : ∀ h, ∑ z, K h z = 1)

include hK in
theorem trace_nonneg {n : ℕ} (v : Trace Z n) : 0 ≤ traceProb K v := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (ih v.1) (hK _ _)

include hK in
theorem mean_le (n : ℕ) (g j : List Z → ℝ) (h : ∀ v : Trace Z n, g (labels v) ≤ j (labels v)) :
    mean K n g ≤ mean K n j :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (trace_nonneg K hK v)

theorem mean_add (n : ℕ) (g j : List Z → ℝ) :
    mean K n (fun h => g h + j h) = mean K n g + mean K n j := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_scale (n : ℕ) (g : List Z → ℝ) (b : ℝ) :
    mean K n (fun h => b * g h) = b * mean K n g := by
  simp only [mean, Finset.mul_sum, mul_left_comm b]

theorem mean_sum {Y : Type} [Fintype Y] (n : ℕ) (g : Y → List Z → ℝ) :
    mean K n (fun h => ∑ y, g y h) = ∑ y, mean K n (g y) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

include hs in
theorem mean_parent (n : ℕ) (g : List Z → ℝ) :
    mean K (n+1) (fun h => g h.tail) = mean K n g := by
  rw [mean_succ]
  simp [List.tail_cons, ← Finset.sum_mul, hs, mean]

include hs in
theorem mean_one (n : ℕ) : mean K n (fun _ => 1) = 1 := by
  induction n with
  | zero => exact mean_zero K _
  | succ n ih => exact (mean_parent K hs n (fun _ => 1)).trans ih

include hK in
theorem mean_super (n : ℕ) (g : List Z → ℝ)
    (hg : ∀ h, ∑ z, K h z * g (z :: h) ≤ g h) :
    mean K n g ≤ g [] := by
  induction n with
  | zero => exact (mean_zero K _).le
  | succ n ih =>
    rw [mean_succ]
    exact (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hg (labels v)) (trace_nonneg K hK v)).trans ih

def AllGood (bad : List Z → Prop) : List Z → Prop
  | [] => ¬ bad []
  | z :: h => AllGood bad h ∧ ¬ bad (z :: h)

include hK hs in
theorem allGood_mass (bad : List Z → Prop) (B : ℝ) (H : ℕ)
    (localBound : ∀ n ≤ H, mean K n (fun h => mark (bad h)) ≤ B) :
    mean K H (fun h => mark (AllGood bad h)) ≥ 1 - (H + 1 : ℕ) * B := by
  classical
  have hb (n : ℕ) (hn : n ≤ H) :
      mean K n (fun h => mark (¬ AllGood bad h)) ≤ (n + 1 : ℕ) * B := by
    induction n with
    | zero =>
      rw [mean_zero, Nat.cast_one, one_mul]
      simpa [AllGood, mean_zero] using localBound 0 hn
    | succ n ih =>
      have hh : ∀ v : Trace Z (n+1), mark (¬AllGood bad (labels v)) ≤
          mark (¬AllGood bad (labels v).tail) + mark (bad (labels v)) := by
        intro v
        change mark (¬ (AllGood bad (labels v.1) ∧ ¬bad (v.2 :: labels v.1))) ≤
          mark (¬AllGood bad (labels v.1)) + mark (bad (v.2 :: labels v.1))
        by_cases h1 : AllGood bad (labels v.1) <;>
          by_cases h2 : bad (v.2 :: labels v.1) <;>
          simp [labels, mark, h1, h2]
      calc
        _ ≤ mean K (n+1) (fun h => mark (¬AllGood bad h.tail) + mark (bad h)) :=
          mean_le K hK _ _ _ hh
        _ = mean K n (fun h => mark (¬AllGood bad h)) +
              mean K (n+1) (fun h => mark (bad h)) := by
          rw [mean_add, mean_parent K hs n (fun h => mark (¬AllGood bad h))]
        _ ≤ (n + 1 : ℕ) * B + B := add_le_add (ih (Nat.le_of_succ_le hn)) (localBound _ hn)
        _ = _ := by push_cast; ring
  have hsum : mean K H (fun h => mark (AllGood bad h)) +
      mean K H (fun h => mark (¬AllGood bad h)) = 1 := by
    rw [← mean_add]
    have he : (fun h => mark (AllGood bad h) + mark (¬AllGood bad h)) = (fun _ => 1) := by
      funext h
      by_cases hg : AllGood bad h <;> simp [mark, hg]
    rw [he, mean_one K hs H]
  linarith [hb H le_rfl]

end FiniteProcess

namespace TerminalConfidence

open FiniteProcess

variable {Z : Type} [Fintype Z]

def hits (z : Z) : List Z → ℝ
  | [] => 0
  | y :: h => hits z h + mark (y = z)

def amount (x : List Z → Z → ℝ) (z : Z) (h : List Z) : ℝ :=
  rounds (fun h => x h z) h

def score (x : List Z → Z → ℝ) (q : Z → ℝ) (z : Z) (d : ℝ) (h : List Z) : ℝ :=
  d * (hits z h - q z * amount x z h) - d^2 * amount x z h

def tilt (k : ℕ) (b : Bool) : ℝ :=
  if b then (Real.sqrt (1 + k))⁻¹ else -(Real.sqrt (1 + k))⁻¹

def Bad (x : List Z → Z → ℝ) (q : Z → ℝ) (H : ℕ) (L : ℝ) (h : List Z) : Prop :=
  ∃ z, ∃ k : Fin (H+1), ∃ b : Bool, L < score x q z (tilt k b) h

theorem tilt_mem (k : ℕ) (b : Bool) : |tilt k b| ≤ 1 := by
  have ho : (1:ℝ) ≤ Real.sqrt (1 + (k:ℝ)) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [show 0 ≤ (k:ℝ) by positivity])
  have hp : 0 < Real.sqrt (1 + (k:ℝ)) := zero_lt_one.trans_le ho
  have hi : (Real.sqrt (1 + (k:ℝ)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ ho
  cases b <;> simpa [tilt, abs_of_nonneg (inv_nonneg.mpr hp.le)] using hi

private theorem exp_quad (d : ℝ) (hd : |d| ≤ 1) : Real.exp d ≤ 1 + d + d^2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hd)).2]

theorem tilt_step (K x : List Z → Z → ℝ) (q : Z → ℝ)
    (hk : ∀ h, ∑ y, K h y = 1)
    (hK : ∀ h z, K h z = q z * x h z) (hx : ∀ h z, 0 ≤ x h z)
    (hq : ∀ z, q z ∈ Icc (0 : ℝ) 1) (z : Z) (d : ℝ) (hd : |d| ≤ 1) (h : List Z) :
    ∑ y, K h y * Real.exp (score x q z d (y :: h)) ≤ Real.exp (score x q z d h) := by
  classical
  let B := (d * q z + d^2) * x h z
  have he (y : Z) : score x q z d (y :: h) = score x q z d h - B + d * mark (y = z) := by
    simp only [score, hits, amount, rounds, B]
    ring
  have hs : (∑ y, K h y * Real.exp (d * mark (y = z))) = 1 + K h z * (Real.exp d - 1) := by
    have he' (y : Z) :
        K h y * Real.exp (d * mark (y = z)) =
          K h y + (if y = z then K h y * (Real.exp d - 1) else 0) := by
      by_cases hy : y = z
      · simp [mark, hy]; ring
      · simp [mark, hy]
    simp_rw [he', Finset.sum_add_distrib, hk]
    simp
  have hm : (∑ y, K h y * Real.exp (d * mark (y = z))) ≤ Real.exp B := by
    rw [hs, hK]
    have hp : 0 ≤ q z * x h z := mul_nonneg (hq z).1 (hx h z)
    have h1 := mul_le_mul_of_nonneg_left (exp_quad d hd) hp
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hq z).2 (sq_nonneg d)) (hx h z)
    exact (show 1 + q z * x h z * (Real.exp d - 1) ≤ 1 + B by dsimp [B]; nlinarith).trans
      (by simpa [add_comm] using Real.add_one_le_exp B)
  simp_rw [he, sub_eq_add_neg, Real.exp_add]
  have heq : (∑ y, K h y * ((Real.exp (score x q z d h) * Real.exp (-B)) *
        Real.exp (d * mark (y = z)))) =
      (Real.exp (score x q z d h) * Real.exp (-B)) *
        (∑ y, K h y * Real.exp (d * mark (y = z))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [heq]
  calc
    _ ≤ (Real.exp (score x q z d h) * Real.exp (-B)) * Real.exp B :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem local_mass (K x : List Z → Z → ℝ) (q : Z → ℝ)
    (hk : ∀ h, ∑ y, K h y = 1) (hK : ∀ h z, K h z = q z * x h z)
    (hx : ∀ h z, 0 ≤ x h z) (hq : ∀ z, q z ∈ Icc (0 : ℝ) 1)
    (H n : ℕ) (L : ℝ) :
    mean K n (fun h => mark (Bad x q H L h)) ≤
      (Fintype.card Z : ℝ) * ((H : ℝ) + 1) * 2 * Real.exp (-L) := by
  classical
  have hn h z : 0 ≤ K h z := by rw [hK]; exact mul_nonneg (hq z).1 (hx h z)
  let Y := Z × Fin (H + 1) × Bool
  let g (i : Y) (h : List Z) := Real.exp (-L) * Real.exp (score x q i.1 (tilt i.2.1 i.2.2) h)
  have he (i : Y) : mean K n (g i) ≤ Real.exp (-L) := by
    unfold g
    rw [mean_scale]
    have hb := mean_super K hn n (fun h => Real.exp (score x q i.1 (tilt i.2.1 i.2.2) h))
      (tilt_step K x q hk hK hx hq _ _ (tilt_mem _ _))
    have hb' : mean K n (fun h => Real.exp (score x q i.1 (tilt i.2.1 i.2.2) h)) ≤ 1 := by
      simpa [score, hits, amount, rounds] using hb
    simpa using mul_le_mul_of_nonneg_left hb' (Real.exp_nonneg _)
  have hg (h : List Z) : mark (Bad x q H L h) ≤ ∑ i : Y, g i h := by
    by_cases hb : Bad x q H L h
    · obtain ⟨z,k,b,hh⟩ := hb
      rw [show mark (Bad x q H L h) = 1 from if_pos ⟨z,k,b,hh⟩]
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => by dsimp [g]; positivity)
        (Finset.mem_univ ((z,k,b) : Y)))
      dsimp [g]
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [show mark (Bad x q H L h) = 0 from if_neg hb]
      exact Finset.sum_nonneg fun i _ => by dsimp [g]; positivity
  calc
    _ ≤ mean K n (fun h => ∑ i : Y, g i h) := mean_le K hn _ _ _ fun v => hg (labels v)
    _ = ∑ i : Y, mean K n (g i) := mean_sum K _ _
    _ ≤ ∑ _ : Y, Real.exp (-L) := Finset.sum_le_sum fun i _ => he i
    _ = _ := by simp [Y, Fintype.card_prod, Nat.cast_mul, Nat.cast_succ, mul_assoc]

theorem envelope (x : List Z → Z → ℝ) (q : Z → ℝ) (H : ℕ) (L : ℝ) (h : List Z)
    (hx : ∀ h z, x h z ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) (hh : h.length ≤ H)
    (hb : ¬ Bad x q H L h) (z : Z) :
    |hits z h - q z * amount x z h| ≤ 2 * (L + 1) * Real.sqrt (1 + amount x z h) := by
  let a := amount x z h
  have ha : 0 ≤ a := rounds_nonneg _ (fun h => (hx h z).1) _
  have hT : a ≤ (H : ℝ) := by
    have ht := rounds_le (fun h => x h z) (fun _ => 1) h (fun h => (hx h z).2)
    rw [rounds_const, mul_one] at ht
    exact ht.trans (by exact_mod_cast hh)
  let k := ⌈a⌉₊
  have hk : k ≤ H := Nat.ceil_le.mpr hT
  have hak : a ≤ (k : ℝ) := Nat.le_ceil a
  have hka : (k : ℝ) ≤ a + 1 := (Nat.ceil_lt_add_one ha).le
  let s := Real.sqrt (1 + (k : ℝ))
  have hsp : 0 < s := Real.sqrt_pos.2 (by positivity)
  let d := s⁻¹
  have hd : 0 < d := inv_pos.mpr hsp
  have hds : d * s = 1 := inv_mul_cancel₀ hsp.ne'
  have hda : d^2 * a ≤ 1 := by
    dsimp [d, s]
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hs1 : score x q z d h ≤ L := le_of_not_gt fun ht =>
    hb ⟨z, ⟨k, Nat.lt_succ_of_le hk⟩, true, ht⟩
  have hs2 : score x q z (-d) h ≤ L := le_of_not_gt fun ht =>
    hb ⟨z, ⟨k, Nat.lt_succ_of_le hk⟩, false, ht⟩
  have hab : d * |hits z h - q z * a| ≤ L + 1 := by
    rw [← abs_of_pos hd, ← abs_mul, abs_le]
    dsimp [score] at hs1 hs2
    change d * (hits z h - q z * a) - d^2 * a ≤ L at hs1
    change -d * (hits z h - q z * a) - (-d)^2 * a ≤ L at hs2
    rw [neg_sq] at hs2
    constructor <;> nlinarith
  have hsle : s ≤ 2 * Real.sqrt (1 + a) := by
    calc
      s ≤ Real.sqrt (4 * (1 + a)) := Real.sqrt_le_sqrt (by dsimp [s] at *; linarith)
      _ = _ := by
        have he : Real.sqrt 4 = 2 := by convert Real.sqrt_sq (show 0 ≤ (2:ℝ) by norm_num) using 1 <;> norm_num
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)), he]
  calc
    |hits z h - q z * a| = (d * |hits z h - q z * a|) * s := by
      rw [mul_comm d, mul_assoc, hds, mul_one]
    _ ≤ (L + 1) * s := mul_le_mul_of_nonneg_right hab hsp.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsle (by linarith : 0 ≤ L+1)]

end TerminalConfidence

end

end FE244


namespace FE244

noncomputable section

open FiniteProcess TerminalConfidence

namespace Tree

variable {ι : Type} {A : ι → Type}
variable [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def raw (t : Tree A) (L : ℝ) (a n : t.Leaf → ℝ) : Set t.Law :=
  {q | ∀ z, |n z - t.chanceWeight q z * a z| ≤ 2 * (L + 1) * Real.sqrt (1 + a z)}

theorem raw_closed (t : Tree A) (L : ℝ) (a n : t.Leaf → ℝ) :
    IsClosed (t.raw L a n) := by
  have he : t.raw L a n = ⋂ z : t.Leaf,
      {q | |n z - t.chanceWeight q z * a z| ≤ 2 * (L+1) * Real.sqrt (1+a z)} := by
    ext q
    simp [raw]
  rw [he]
  exact isClosed_iInter fun z => isClosed_le
    (continuous_const.sub ((t.continuous_chanceWeight z).mul continuous_const)).abs continuous_const

open Classical in
def confidence (t : Tree A) (L : ℝ) (a n : t.Leaf → ℝ) : Set t.Law :=
  if (t.raw L a n).Nonempty then t.raw L a n else Set.univ

theorem confidence_compact (t : Tree A) (L : ℝ) (a n : t.Leaf → ℝ) :
    IsCompact (t.confidence L a n) := by
  classical
  unfold confidence
  split
  · exact (t.raw_closed L a n).isCompact
  · exact isCompact_univ

theorem confidence_nonempty (t : Tree A) (L : ℝ) (a n : t.Leaf → ℝ) :
    (t.confidence L a n).Nonempty := by
  classical
  unfold confidence
  split
  · assumption
  · exact Set.univ_nonempty

structure Choice (t : Tree A) (Q : Set t.Law) where
  opt : t.Optimistic Q
  dev : t.Worst opt.scheme Q

def chooseRound (t : Tree A) (L : ℝ) (a n : t.Leaf → ℝ) :
    t.Choice (t.confidence L a n) :=
  let Q := t.confidence L a n
  let h := t.confidence_compact L a n
  let hn := t.confidence_nonempty L a n
  let o := t.optimistic Q h hn
  ⟨o, t.worst o.scheme Q h hn⟩

def Choice.explore {t : Tree A} {Q : Set t.Law} (R : t.Choice Q) (ε : ℝ) : Prop :=
  t.U R.opt.scheme R.opt.law + ε < t.devPayoff R.dev.policy R.opt.scheme R.dev.law

open Classical in
def Choice.play {t : Tree A} {Q : Set t.Law} (R : t.Choice Q) (ε : ℝ) : t.Scheme :=
  if R.explore ε then t.project R.dev.policy R.opt.scheme else R.opt.scheme

/-- Predictable exposure is accumulated for every terminal label. Counts are the
number of occurrences of that label in the observed history. -/
def allocation (t : Tree A) (L ε : ℝ) : List t.Leaf → t.Leaf → ℝ
  | [] => fun _ => 0
  | _ :: h => fun z =>
    let a := allocation t L ε h
    a z + t.exposure ((t.chooseRound L a (fun z => hits z h)).play ε) z

def snapshot (t : Tree A) (L ε : ℝ) (h : List t.Leaf) :
    t.Choice (t.confidence L (t.allocation L ε h) (fun z => hits z h)) :=
  t.chooseRound L (t.allocation L ε h) (fun z => hits z h)

def learner (t : Tree A) (L ε : ℝ) (h : List t.Leaf) : t.Scheme :=
  (t.snapshot L ε h).play ε

def observations (t : Tree A) (b : List t.Leaf → t.Scheme) (p : t.Law) :
    List t.Leaf → t.Leaf → ℝ :=
  fun h z => t.terminalProb p (b h) z

theorem allocation_eq (t : Tree A) (L ε : ℝ) (h : List t.Leaf) (z : t.Leaf) :
    t.allocation L ε h z = amount (fun h z => t.exposure (t.learner L ε h) z) z h := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    change t.allocation L ε h z + t.exposure (t.learner L ε h) z = _
    rw [ih]
    rfl

theorem allocation_nonneg (t : Tree A) (L ε : ℝ) (h : List t.Leaf) (z : t.Leaf) :
    0 ≤ t.allocation L ε h z := by
  rw [allocation_eq]
  exact rounds_nonneg _ (fun h => (t.exposure_mem (t.learner L ε h) z).1) _

theorem raw_gap (t : Tree A) (L : ℝ) (hL : 0 ≤ L) (a n : t.Leaf → ℝ)
    (ha : ∀ z, 0 ≤ a z) (p q : t.Law) (hp : p ∈ t.raw L a n) (hq : q ∈ t.raw L a n)
    (z : t.Leaf) : |t.chanceWeight q z - t.chanceWeight p z| ≤
      5 * (L + 1) / Real.sqrt (1 + a z) := by
  let d := |t.chanceWeight q z - t.chanceWeight p z|
  let s := Real.sqrt (1 + a z)
  have h1 : 1 ≤ s := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [ha z])
  have hs : 0 < s := zero_lt_one.trans_le h1
  have hd : d ≤ 1 := by
    have hpz := t.chanceWeight_mem p z
    have hqz := t.chanceWeight_mem q z
    exact abs_le.mpr ⟨by linarith [hpz.2,hqz.1], by linarith [hpz.1,hqz.2]⟩
  have hmul : d * a z ≤ 4 * (L+1) * s := by
    have he : (t.chanceWeight q z - t.chanceWeight p z) * a z =
      (n z - t.chanceWeight p z * a z) - (n z - t.chanceWeight q z * a z) := by ring
    calc
      d * a z = |(t.chanceWeight q z - t.chanceWeight p z) * a z| := by
        rw [abs_mul, abs_of_nonneg (ha z)]
      _ ≤ |n z - t.chanceWeight p z * a z| + |n z - t.chanceWeight q z * a z| := by
        rw [he]
        exact abs_sub _ _
      _ ≤ _ := by
        have h := add_le_add (hp z) (hq z)
        change _ ≤ 2*(L+1)*s + 2*(L+1)*s at h
        linarith
  change d ≤ _
  apply (le_div_iff₀ hs).2
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc, ← pow_two]
  have hss : s^2 = 1 + a z := Real.sq_sqrt (by linarith [ha z])
  rw [hss]
  have h := mul_le_mul_of_nonneg_right h1 (show 0 ≤ L + 1 by linarith)
  nlinarith only [hd, hmul, h, hL]

def width (t : Tree A) (L ε : ℝ) (h : List t.Leaf) : ℝ :=
  (5 * (L + 1)) * ∑ z, t.exposure (t.learner L ε h) z / Real.sqrt (1 + t.allocation L ε h z)

theorem width_nonneg (t : Tree A) (L ε : ℝ) (hL : 0 ≤ L) (h : List t.Leaf) :
    0 ≤ t.width L ε h :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
    div_nonneg (t.exposure_mem _ z).1 (Real.sqrt_nonneg _))

theorem payoff_gap (t : Tree A) (L ε : ℝ) (hL : 0 ≤ L) (h : List t.Leaf)
    (p q : t.Law) (praw : p ∈ t.raw L (t.allocation L ε h) (fun z => hits z h))
    (hq : q ∈ t.confidence L (t.allocation L ε h) (fun z => hits z h))
    (g : t.Leaf → ℝ) (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1) :
    |t.payoff g (t.learner L ε h) q - t.payoff g (t.learner L ε h) p| ≤ t.width L ε h := by
  classical
  let b := t.learner L ε h
  have hq' : q ∈ t.raw L (t.allocation L ε h) (fun z => hits z h) := by
    simpa [confidence, show (t.raw L (t.allocation L ε h) (fun z => hits z h)).Nonempty
      from ⟨p,praw⟩] using hq
  have he : t.payoff g b q - t.payoff g b p =
      ∑ z, (t.chanceWeight q z - t.chanceWeight p z) * t.exposure b z * g z := by
    unfold payoff terminalProb
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  change |t.payoff g b q - t.payoff g b p| ≤ _
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold width
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hw := t.raw_gap L hL _ _ (t.allocation_nonneg L ε h) p q praw hq' z
  have hx := t.exposure_mem b z
  have hgz := hg z
  rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hgz.1]
  calc
    _ ≤ |t.chanceWeight q z - t.chanceWeight p z| * t.exposure b z := by
      simpa using mul_le_mul_of_nonneg_left hgz.2 (mul_nonneg (abs_nonneg _) hx.1)
    _ ≤ (5 * (L+1) / Real.sqrt (1 + t.allocation L ε h z)) * t.exposure b z :=
      mul_le_mul_of_nonneg_right hw hx.1
    _ = _ := by dsimp [b]; ring

theorem two_payoff_gap (t : Tree A) (L ε : ℝ) (hL : 0 ≤ L) (h : List t.Leaf)
    (p q r : t.Law) (praw : p ∈ t.raw L (t.allocation L ε h) (fun z => hits z h))
    (hq : q ∈ t.confidence L (t.allocation L ε h) (fun z => hits z h))
    (hr : r ∈ t.confidence L (t.allocation L ε h) (fun z => hits z h))
    (g : t.Leaf → ℝ) (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1) :
    t.payoff g (t.learner L ε h) q - t.payoff g (t.learner L ε h) r ≤ 2 * t.width L ε h := by
  have h1 := (abs_le.mp (t.payoff_gap L ε hL h p q praw hq g hg)).2
  have h2 := (abs_le.mp (t.payoff_gap L ε hL h p r praw hr g hg)).1
  linarith

def senderRegret (t : Tree A) (b : List t.Leaf → t.Scheme) (p : t.Law) (h : List t.Leaf) : ℝ :=
  rounds (fun h => t.benchmark p - t.F (b h) p) h

def receiverRegret (t : Tree A) (b : List t.Leaf → t.Scheme) (p : t.Law) (h : List t.Leaf) : ℝ :=
  rounds (fun h => t.D (b h) p - t.U (b h) p) h

theorem round_bounds (t : Tree A) (past : ι → List (Move A)) (hr : t.Recall past [])
    (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 ≤ ε) (h : List t.Leaf) (p : t.Law)
    (hp : p ∈ t.raw L (t.allocation L ε h) (fun z => hits z h)) :
    let R := t.snapshot L ε h
    let b := t.learner L ε h
    let w := t.width L ε h
    (t.benchmark p - t.F b p ≤ mark (R.explore ε) + w) ∧
    (t.D b p - t.U b p ≤ ε + w) ∧
    (ε * mark (R.explore ε) ≤ 2 * (mark (R.explore ε) * w)) := by
  classical
  dsimp only
  let R := t.snapshot L ε h
  let b := t.learner L ε h
  let w := t.width L ε h
  have hp' : p ∈ t.confidence L (t.allocation L ε h) (fun z => hits z h) := by
    simp [confidence, show (t.raw L (t.allocation L ε h) (fun z => hits z h)).Nonempty
      from ⟨p,hp⟩, hp]
  have hD : t.D R.opt.scheme p ≤ t.devPayoff R.dev.policy R.opt.scheme R.dev.law :=
    t.D_le _ _ _ fun π => R.dev.optimal p hp' π
  have w0 : 0 ≤ w := t.width_nonneg L ε hL h
  change (t.benchmark p - t.F b p ≤ mark (R.explore ε) + w) ∧
    (t.D b p - t.U b p ≤ ε + w) ∧
    (ε * mark (R.explore ε) ≤ 2 * (mark (R.explore ε) * w))
  by_cases he : R.explore ε
  · have hb : b = t.project R.dev.policy R.opt.scheme := if_pos he
    have h1 : t.U R.opt.scheme R.opt.law + ε < t.U b R.dev.law := by
      rw [hb]; exact he
    have h2 : t.U b R.opt.law ≤ t.U R.opt.scheme R.opt.law := by
      rw [hb]
      exact (t.persuasive_iff _ _).mp R.opt.persuasive R.dev.policy
    have h3 : t.D b p ≤ t.U b R.dev.law := by
      rw [hb]
      exact (t.D_project_le past hr _ _ _).trans hD
    have h4 := (abs_le.mp (t.payoff_gap L ε hL h p R.dev.law hp R.dev.mem_law
      t.receiver t.receiver_mem)).2
    change t.U b R.dev.law - t.U b p ≤ w at h4
    have h5 := t.two_payoff_gap L ε hL h p R.dev.law R.opt.law hp
      R.dev.mem_law R.opt.mem_law t.receiver t.receiver_mem
    change t.U b R.dev.law - t.U b R.opt.law ≤ 2*w at h5
    have hs := (t.payoff_mem t.sender t.sender_mem b p).1
    have hs' := (t.payoff_mem t.sender t.sender_mem (t.benchmarkPlan p) p).2
    change 0 ≤ t.F b p at hs
    change t.benchmark p ≤ 1 at hs'
    simp only [mark, if_pos he, mul_one, one_mul]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hb : b = R.opt.scheme := if_neg he
    have h1 := le_of_not_gt he
    change t.devPayoff R.dev.policy R.opt.scheme R.dev.law ≤ t.U R.opt.scheme R.opt.law + ε at h1
    have ho : t.benchmark p ≤ t.F R.opt.scheme R.opt.law :=
      R.opt.optimal _ p hp' (t.benchmark_spec p).1
    have hf := (abs_le.mp (t.payoff_gap L ε hL h p R.opt.law hp R.opt.mem_law
      t.sender t.sender_mem)).2
    have hu := (abs_le.mp (t.payoff_gap L ε hL h p R.opt.law hp R.opt.mem_law
      t.receiver t.receiver_mem)).2
    change t.F b R.opt.law - t.F b p ≤ w at hf
    change t.U b R.opt.law - t.U b p ≤ w at hu
    rw [hb] at hf hu
    have hm : mark (R.explore ε) = 0 := if_neg he
    refine ⟨?_, ?_, ?_⟩
    · rw [hb, hm, zero_add]; linarith only [ho, hf]
    · rw [hb]; linarith only [hD, h1, hu]
    · rw [hm, mul_zero, zero_mul, mul_zero]

end Tree

end

end FE244


namespace FE244

noncomputable section

namespace Tree

variable {ι : Type} {A : ι → Type}
variable [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

open Classical in
/-- Follow the stopping rule at a single recommendation history. -/
def single (π : Policy A) (g : Move A) : Policy A := fun i r =>
  if (⟨i,r⟩ : Move A) = g then π i r else none

def Clear (π : Policy A) (h : List (Move A)) : Prop :=
  ∀ m ∈ h, π m.1 m.2 = none

def pureU : (t : Tree A) → t.Law → t.Plan → ℝ
  | .terminal _ u, _, _ => u
  | .chance _ k, p, s => ∑ a, p.1.val a * pureU (k a) (p.2 a) (s a)
  | .decision _ k, p, s => pureU (k s.1) (p s.1) (s.2 s.1)

private theorem pureU_step_none (i : ι) (k : A i → Tree A) (π : Policy A)
    (p : ∀ a, (k a).Law) (s : A i × (∀ a, (k a).Plan)) (hπ : π i s.1 = none) :
    (decision i k).pureU p (projectPlan π (.decision i k) none s) =
      (k s.1).pureU (p s.1) (projectPlan π (k s.1) none (s.2 s.1)) := by
  let value (c : Option (Continuation A)) :=
    let a := act i s.1 c
    (k a).pureU (p a) (projectPlan π (k a) c (s.2 a))
  exact congrArg value hπ

private theorem pureU_step_some (i : ι) (k : A i → Tree A) (π : Policy A)
    (p : ∀ a, (k a).Law) (s : A i × (∀ a, (k a).Plan))
    (c : Continuation A) (hπ : π i s.1 = some c) :
    (decision i k).pureU p (projectPlan π (.decision i k) none s) =
      (k (c i)).pureU (p (c i)) (projectPlan π (k (c i)) (some c) (s.2 (c i))) := by
  let value (c : Option (Continuation A)) :=
    let a := act i s.1 c
    (k a).pureU (p a) (projectPlan π (k a) c (s.2 a))
  exact congrArg value hπ

theorem pureU_sum (t : Tree A) (p : t.Law) (s : t.Plan) :
    t.pureU p s = ∑ z, t.chanceWeight p z * t.follows s z * t.receiver z := by
  classical
  induction t with
  | terminal f u =>
    change (u : ℝ) = ∑ _ : Unit, 1 * 1 * (u : ℝ)
    simp
  | chance n k ih =>
    change (∑ a, p.1.val a * (k a).pureU (p.2 a) (s a)) =
      ∑ z : (Σ a, (k a).Leaf),
        p.1.val z.1 * (k z.1).chanceWeight (p.2 z.1) z.2 *
          (k z.1).follows (s z.1) z.2 * (k z.1).receiver z.2
    rw [Fintype.sum_sigma]
    simp_rw [ih, mul_assoc, ← Finset.mul_sum]
  | decision i k ih =>
    change (k s.1).pureU (p s.1) (s.2 s.1) =
      ∑ z : (Σ a, (k a).Leaf), (k z.1).chanceWeight (p z.1) z.2 *
        (if s.1 = z.1 then (k z.1).follows (s.2 z.1) z.2 else 0) * (k z.1).receiver z.2
    rw [Fintype.sum_sigma, ih]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp

theorem U_sum_pureU (t : Tree A) (p : t.Law) (b : t.Scheme) :
    t.U b p = ∑ s, b.val s * t.pureU p s := by
  simp only [pureU_sum, U, payoff, terminalProb, exposure, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem devPayoff_sum_pureU (t : Tree A) (p : t.Law) (b : t.Scheme) (π : Policy A) :
    t.devPayoff π b p = ∑ s, b.val s * t.pureU p (projectPlan π t none s) := by
  rw [devPayoff,U_sum_pureU,project,sum_push]

private theorem single_blocked (past : ι → List (Move A)) (π : Policy A) (g m : Move A)
    (t : Tree A) (h : List (Move A)) (hr : t.Recall past h)
    (hm : m ∈ h) (hn : m ∉ past g.1) (p : t.Law) (s : t.Plan) :
    t.pureU p (projectPlan (single π g) t none s) = t.pureU p s := by
  classical
  induction t generalizing h with
  | terminal => rfl
  | chance n k ih =>
    change (∑ a, p.1.val a * (k a).pureU (p.2 a) (projectPlan (single π g) (k a) none (s a))) =
      ∑ a, p.1.val a * (k a).pureU (p.2 a) (s a)
    exact Finset.sum_congr rfl fun a _ => congrArg (fun r => p.1.val a * r)
      (ih a h (hr a) hm (p.2 a) (s a))
  | decision i k ih =>
    obtain ⟨hi,hh⟩ := hr
    have hne : (⟨i,s.1⟩ : Move A) ≠ g := by
      intro he
      have h' := congrArg Sigma.fst he
      exact hn (by rw [← h',hi]; exact hm)
    have hrule : single π g i s.1 = none := by simp [single,hne]
    change (∀ a, (k a).Law) at p
    change A i × (∀ a, (k a).Plan) at s
    exact (pureU_step_none i k (single π g) p s hrule).trans
      (ih s.1 _ (hh s.1) (by simp [hm]) (p s.1) (s.2 s.1))

open Classical in
/-- The gain of a stopping rule is the sum of the single-history gains at
histories whose strict prefixes never trigger that rule. -/
theorem pure_gain_split (past : ι → List (Move A)) (π : Policy A)
    (t : Tree A) (h : List (Move A)) (hr : t.Recall past h) (hc : Clear π h)
    (p : t.Law) (s : t.Plan) :
    t.pureU p (projectPlan π t none s) - t.pureU p s =
      ∑ g : Move A, if Clear π (past g.1) then
        t.pureU p (projectPlan (single π g) t none s) - t.pureU p s else 0 := by
  classical
  induction t generalizing h with
  | terminal => simp [pureU]
  | chance n k ih =>
    simp only [pureU,projectPlan]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ih _ h (hr _) hc]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : Clear π (past g.1)
    · simp only [if_pos hg, mul_sub, Finset.sum_sub_distrib]
    · simp [hg]
  | decision i k ih =>
    obtain ⟨hi,hh⟩ := hr
    change (∀ a, (k a).Law) at p
    change A i × (∀ a, (k a).Plan) at s
    let m : Move A := ⟨i,s.1⟩
    cases hπ : π i s.1 with
    | none =>
      have hsingle (g : Move A) : single π g i s.1 = none := by simp [single,hπ]
      have hc' : Clear π (h ++ [m]) := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hc g hg
        · have he : g = m := List.mem_singleton.mp hg
          subst g
          exact hπ
      let v := (k s.1).pureU (p s.1) (s.2 s.1)
      calc
        _ = (k s.1).pureU (p s.1) (projectPlan π (k s.1) none (s.2 s.1)) - v :=
          congrArg (fun u => u - v) (pureU_step_none i k π p s hπ)
        _ = ∑ g : Move A, if Clear π (past g.1) then
              (k s.1).pureU (p s.1) (projectPlan (single π g) (k s.1) none (s.2 s.1)) - v
              else 0 := ih s.1 (h ++ [m]) (hh s.1) hc' (p s.1) (s.2 s.1)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro g _
          by_cases hg : Clear π (past g.1)
          · simp only [if_pos hg]
            exact congrArg (fun u => u - v) (pureU_step_none i k (single π g) p s (hsingle g)).symm
          · simp only [if_neg hg]
    | some c =>
      have hm : Clear π (past m.1) := by change Clear π (past i); rwa [hi]
      have hsingle : single π m i s.1 = some c := by simp [m,single,hπ]
      have hsame : (decision i k).pureU p (projectPlan (single π m) (.decision i k) none s) =
          (decision i k).pureU p (projectPlan π (.decision i k) none s) := by
        have he := projectPlan_stopped (k (c i)) c (single π m) π (s.2 (c i)) (s.2 (c i))
        have hv := congrArg ((k (c i)).pureU (p (c i))) he
        exact (pureU_step_some i k (single π m) p s c hsingle).trans
          (hv.trans (pureU_step_some i k π p s c hπ).symm)
      rw [Finset.sum_eq_single m]
      · rw [if_pos hm, hsame]
      · intro g _ hg
        by_cases hcg : Clear π (past g.1)
        · have hn : m ∉ past g.1 := by
            intro ht
            have he := hcg m ht
            change π i s.1 = none at he
            rw [hπ] at he
            contradiction
          have hsingle' : single π g i s.1 = none := if_neg (Ne.symm hg)
          rw [if_pos hcg]
          apply sub_eq_zero.mpr
          exact (pureU_step_none i k (single π g) p s hsingle').trans
            (single_blocked past π g m (k s.1) _ (hh s.1) (by simp [m]) hn (p s.1) (s.2 s.1))
        · simp [hcg]
      · simp

open Classical in
theorem gain_split (past : ι → List (Move A)) (t : Tree A) (hr : t.Recall past [])
    (π : Policy A) (b : t.Scheme) (p : t.Law) :
    t.devPayoff π b p - t.U b p =
      ∑ g : Move A, if Clear π (past g.1) then t.devPayoff (single π g) b p - t.U b p else 0 := by
  classical
  simp only [devPayoff_sum_pureU, U_sum_pureU, ← Finset.sum_sub_distrib, ← mul_sub]
  simp_rw [pure_gain_split past π t [] hr (by simp [Clear]), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : Clear π (past g.1)
  · simp [hg]
  · simp [hg]

theorem persuasive_iff_single (past : ι → List (Move A)) (t : Tree A)
    (hr : t.Recall past []) (b : t.Scheme) (p : t.Law) :
    t.Persuasive b p ↔ ∀ (g : Move A) (π : Policy A), t.devPayoff (single π g) b p ≤ t.U b p := by
  classical
  rw [persuasive_iff]
  constructor
  · intro h g π
    exact h (single π g)
  · intro h π
    apply sub_nonpos.mp
    rw [gain_split past t hr]
    exact Finset.sum_nonpos fun g _ => by
      split
      · exact sub_nonpos.mpr (h g π)
      · exact le_rfl

end Tree

end

end FE244


namespace FE244

noncomputable section

open FiniteProcess TerminalConfidence

theorem rounds_le_on {Z : Type} (bad : List Z → Prop) (g j : List Z → ℝ) (h : List Z)
    (hh : AllGood bad h) (hb : ∀ v, ¬ bad v → g v ≤ j v) :
    rounds g h ≤ rounds j h := by
  induction h with
  | nil => exact le_rfl
  | cons z h ih =>
    obtain ⟨h1,h2⟩ := hh
    change rounds g h + g h ≤ rounds j h + j h
    have h0 : ¬bad h := by cases h with
      | nil => exact h1
      | cons => exact h1.2
    exact add_le_add (ih h1) (hb h h0)

theorem sqrt_increment (a b x : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (hx : x ∈ Icc (0 : ℝ) 1) :
    x / Real.sqrt (1+a) ≤ 3 * (Real.sqrt (1+b+x) - Real.sqrt (1+b)) := by
  let d := Real.sqrt (1+a)
  let e := Real.sqrt (1+b+x)
  let f := Real.sqrt (1+b)
  have ha : 0 ≤ a := hb.trans hba
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hds : d^2 = 1+a := Real.sq_sqrt (by linarith)
  have hes : e^2 = 1+b+x := Real.sq_sqrt (by linarith [hx.1])
  have hfs : f^2 = 1+b := Real.sq_sqrt (by linarith)
  have hfe : f ≤ e := Real.sqrt_le_sqrt (by linarith [hx.1])
  have hfd : f ≤ d := Real.sqrt_le_sqrt (by linarith)
  have hed : e ≤ 2*d := by
    apply (Real.sqrt_le_left (by positivity)).2
    linarith [hx.2, show (2*d)^2 = 4*(1+a) by rw [mul_pow, hds]; norm_num]
  apply (div_le_iff₀ hd).2
  calc
    x = (e-f)*(e+f) := by nlinarith only [hes,hfs]
    _ ≤ (e-f)*(3*d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by ring

theorem selected_coordinate {Z : Type} (x : List Z → ℝ) (hx : ∀ h, x h ∈ Icc (0 : ℝ) 1)
    (P : List Z → Prop) (h : List Z) :
    rounds (fun v => mark (P v) * (x v / Real.sqrt (1 + rounds x v))) h ≤
      3 * Real.sqrt (rounds (fun v => mark (P v)) h) := by
  classical
  let y := fun v => mark (P v) * x v
  have hy0 (v : List Z) : 0 ≤ y v := mul_nonneg (mark_nonneg _) (hx v).1
  have hya (v : List Z) : y v ≤ x v := by
    simpa [y] using mul_le_mul_of_nonneg_right (mark_le_one (P v)) (hx v).1
  have hyP (v : List Z) : y v ≤ mark (P v) := by
    simpa [y] using mul_le_mul_of_nonneg_left (hx v).2 (mark_nonneg (P v))
  have ht (v : List Z) :
      rounds (fun v => mark (P v) * (x v / Real.sqrt (1 + rounds x v))) v ≤
        3 * (Real.sqrt (1+rounds y v) - 1) := by
    induction v with
    | nil => simp [rounds]
    | cons z v ih =>
      by_cases hv : P v
      · have hstep := sqrt_increment (rounds x v) (rounds y v) (x v)
          (rounds_nonneg y hy0 v) (rounds_le y x v hya) (hx v)
        have hm : mark (P v) = 1 := if_pos hv
        have hy : y v = x v := by simp only [y, hm, one_mul]
        simp only [rounds, hm, one_mul, hy, ← add_assoc]
        linarith only [ih,hstep]
      · have hm : mark (P v) = 0 := if_neg hv
        have hy : y v = 0 := by simp only [y, hm, zero_mul]
        simpa only [rounds, hm, hy, zero_mul, add_zero] using ih
  have hr : 0 ≤ rounds y h := rounds_nonneg y hy0 h
  have hr' : Real.sqrt (1 + rounds y h) ≤ 1 + Real.sqrt (rounds y h) := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg (rounds y h)]
  have hm := Real.sqrt_le_sqrt (rounds_le y (fun v => mark (P v)) h hyP)
  linarith [ht h]

namespace Tree

variable {ι : Type} {A : ι → Type}
variable [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def widthScale (t : Tree A) (L : ℝ) : ℝ := 15 * (L + 1) * Fintype.card t.Leaf

theorem width_selected (t : Tree A) (L ε : ℝ) (hL : 0 ≤ L) (P : List t.Leaf → Prop)
    (h : List t.Leaf) :
    rounds (fun v => mark (P v) * t.width L ε v) h ≤
      t.widthScale L * Real.sqrt (rounds (fun v => mark (P v)) h) := by
  let g (z : t.Leaf) (v : List t.Leaf) := mark (P v) *
    (t.exposure (t.learner L ε v) z / Real.sqrt (1+t.allocation L ε v z))
  have he : (fun v => mark (P v) * t.width L ε v) =
      (fun v => (5*(L+1)) * ∑ z, g z v) := by
    funext v
    unfold width
    rw [mul_left_comm, Finset.mul_sum]
  rw [he, rounds_mul, rounds_sum]
  have hs (z : t.Leaf) : rounds (g z) h ≤
      3 * Real.sqrt (rounds (fun v => mark (P v)) h) := by
    unfold g
    simp_rw [allocation_eq]
    exact selected_coordinate _ (fun v => t.exposure_mem (t.learner L ε v) z) P h
  calc
    _ ≤ (5*(L+1)) * ∑ _ : t.Leaf, (3 * Real.sqrt (rounds (fun v => mark (P v)) h)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hs z) (by positivity)
    _ = _ := by simp [widthScale]; ring

theorem width_all (t : Tree A) (L ε : ℝ) (hL : 0 ≤ L) (h : List t.Leaf) :
    rounds (t.width L ε) h ≤ t.widthScale L * Real.sqrt h.length := by
  simpa [mark, rounds_const] using t.width_selected L ε hL (fun _ => True) h

def invalid (t : Tree A) (L ε : ℝ) (p : t.Law) (h : List t.Leaf) : Prop :=
  p ∉ t.raw L (t.allocation L ε h) (fun z => hits z h)

theorem valid_of_scores (t : Tree A) (L ε : ℝ) (p : t.Law) (hL : 0 ≤ L) (H : ℕ)
    (h : List t.Leaf) (hh : h.length ≤ H)
    (hg : AllGood (Bad (fun h z => t.exposure (t.learner L ε h) z) (t.chanceWeight p) H L) h) :
    AllGood (t.invalid L ε p) h := by
  classical
  have hstep (v : List t.Leaf) (hv : v.length ≤ H)
      (hb : ¬Bad (fun h z => t.exposure (t.learner L ε h) z) (t.chanceWeight p) H L v) :
      ¬t.invalid L ε p v := by
    apply not_not_intro
    intro z
    simp_rw [allocation_eq]
    exact envelope _ _ H L v (fun h z => t.exposure_mem _ _) hL hv hb z
  induction h with
  | nil => exact hstep [] hh hg
  | cons z h ih =>
    exact ⟨ih (Nat.le_of_succ_le hh) hg.1, hstep (z::h) hh hg.2⟩

theorem accumulated (t : Tree A) (past : ι → List (Move A)) (hr : t.Recall past [])
    (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) (p : t.Law) (h : List t.Leaf)
    (hg : AllGood (t.invalid L ε p) h) :
    let K := t.widthScale L
    let E := rounds (fun v => mark ((t.snapshot L ε v).explore ε)) h
    t.senderRegret (t.learner L ε) p h ≤ E + K * Real.sqrt h.length ∧
    t.receiverRegret (t.learner L ε) p h ≤ ε * (h.length : ℝ) + K * Real.sqrt h.length ∧
    ε * Real.sqrt E ≤ 2 * K := by
  classical
  let K := t.widthScale L
  let P := fun v => (t.snapshot L ε v).explore ε
  let E := rounds (fun v => mark (P v)) h
  have hK : 0 ≤ K := by dsimp [K,widthScale]; positivity
  have hE : 0 ≤ E := rounds_nonneg _ (fun v => mark_nonneg (P v)) h
  have hc (v : List t.Leaf) (hv : ¬t.invalid L ε p v) :=
    t.round_bounds past hr L ε hL hε.le v p (not_not.mp hv)
  have hm := t.width_all L ε hL h
  have hs := t.width_selected L ε hL P h
  change t.senderRegret (t.learner L ε) p h ≤ E + K * Real.sqrt h.length ∧
    t.receiverRegret (t.learner L ε) p h ≤ ε * (h.length : ℝ) + K * Real.sqrt h.length ∧
    ε * Real.sqrt E ≤ 2 * K
  refine ⟨?_,?_,?_⟩
  · unfold senderRegret
    have hb := rounds_le_on _ _ (fun v => mark (P v) + t.width L ε v) h hg (fun v hv =>
      (hc v hv).1)
    rw [rounds_add] at hb
    linarith
  · unfold receiverRegret
    have hb := rounds_le_on _ _ (fun v => ε + t.width L ε v) h hg (fun v hv =>
      (hc v hv).2.1)
    rw [rounds_add, rounds_const] at hb
    linarith
  · have hb := rounds_le_on _ (fun v => ε * mark (P v))
      (fun v => 2*(mark (P v) * t.width L ε v)) h hg (fun v hv => (hc v hv).2.2)
    rw [rounds_mul, rounds_mul] at hb
    change ε * E ≤ 2 * rounds (fun v => mark (P v) * t.width L ε v) h at hb
    have he : ε * E ≤ 2 * K * Real.sqrt E := by
      change rounds (fun v => mark (P v) * t.width L ε v) h ≤ K * Real.sqrt E at hs
      linarith
    by_cases hz : E = 0
    · rw [hz, Real.sqrt_zero, mul_zero]; positivity
    · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm hz)))
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hE]
      exact he

def complexity (t : Tree A) : ℝ := 1000 * ((Fintype.card t.Leaf : ℝ) + 1)^2

def confidenceLog (t : Tree A) (T : ℕ) (δ : ℝ) : ℝ :=
  Real.log (2 * ((Fintype.card t.Leaf : ℝ) + 1) * ((T : ℝ) + 1)^2 / δ)

theorem rates (t : Tree A) (past : ι → List (Move A)) (hr : t.Recall past [])
    (α L : ℝ) (hα : 2/3 < α) (hα' : α ≤ 1) (hL : 0 ≤ L) (p : t.Law)
    (h : List t.Leaf) (T : ℕ) (hT : 0 < T) (hlen : h.length = T)
    (hg : AllGood (t.invalid L ((T : ℝ) ^ (-α/2)) p) h) :
    let ε := (T : ℝ) ^ (-α/2)
    t.senderRegret (t.learner L ε) p h ≤ t.complexity * (L+1)^2 * (T:ℝ)^α ∧
    t.receiverRegret (t.learner L ε) p h ≤ t.complexity * (L+1)^2 * (T:ℝ)^(1-α/2) := by
  dsimp only
  let H : ℝ := T
  have Hpos : 0 < H := by dsimp [H]; exact_mod_cast hT
  have H1 : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ T from hT)
  let ε := H ^ (-α/2)
  let K := t.widthScale L
  let E := rounds (fun v => mark ((t.snapshot L ε v).explore ε)) h
  have hε : 0 < ε := Real.rpow_pos_of_pos Hpos _
  have hK : 0 ≤ K := by dsimp [K, widthScale]; positivity
  have hE : 0 ≤ E := rounds_nonneg _ (fun _ => mark_nonneg _) _
  have hb := t.accumulated past hr L ε hL hε p h hg
  dsimp only at hb
  change t.senderRegret (t.learner L ε) p h ≤ E + K * Real.sqrt h.length ∧
    t.receiverRegret (t.learner L ε) p h ≤ ε * (h.length : ℝ) + K * Real.sqrt h.length ∧
    ε * Real.sqrt E ≤ 2*K at hb
  rw [hlen] at hb
  have hd : ε = (H ^ (α/2))⁻¹ := by
    dsimp [ε]
    rw [show -α/2 = -(α/2) by ring, Real.rpow_neg Hpos.le]
  have hpow : 0 < H ^ (α/2) := Real.rpow_pos_of_pos Hpos _
  have he : E ≤ 4*K^2*(H^α) := by
    have hsq : (H ^ (α/2))^2 = H^α := by
      rw [pow_two, ← Real.rpow_add Hpos]
      congr 1
      ring
    have hj := hb.2.2
    rw [hd, inv_mul_eq_div] at hj
    have hj' := (div_le_iff₀ hpow).1 hj
    calc
      E = (Real.sqrt E)^2 := (Real.sq_sqrt hE).symm
      _ ≤ (2*K*(H^(α/2)))^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj' 2
      _ = _ := by rw [mul_pow, mul_pow, hsq]; ring
  have hs1 : Real.sqrt H ≤ H^α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le H1 (by linarith)
  have hs2 : Real.sqrt H ≤ H^(1-α/2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le H1 (by linarith)
  have hlin : ε * H = H^(1-α/2) := by
    calc
      ε * H = H ^ (-α/2) * H ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = H ^ (-α/2 + 1) := (Real.rpow_add Hpos _ _).symm
      _ = _ := by congr 1; ring
  let X := ((Fintype.card t.Leaf : ℝ)+1)*(L+1)
  have hX : 1 ≤ X := by
    dsimp [X]
    nlinarith [mul_nonneg (show 0 ≤ (Fintype.card t.Leaf : ℝ) by positivity) hL]
  have hKX : K ≤ 15*X := by
    dsimp [K, widthScale, X]
    linarith
  have hX2 : X ≤ X^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (show 0 ≤ X by linarith)]
  have hcoef : 4*K^2 + K ≤ t.complexity*(L+1)^2 := by
    have hs := pow_le_pow_left₀ hK hKX 2
    have heq : t.complexity*(L+1)^2 = 1000 * X^2 := by dsimp [complexity,X]; ring
    rw [heq]
    nlinarith only [hs,hKX,hX2,hX]
  have hcoef' : 1 + K ≤ t.complexity*(L+1)^2 := by
    have heq : t.complexity*(L+1)^2 = 1000 * X^2 := by dsimp [complexity,X]; ring
    rw [heq]
    linarith only [hKX,hX2,hX]
  change t.senderRegret (t.learner L ε) p h ≤ t.complexity*(L+1)^2*H^α ∧
    t.receiverRegret (t.learner L ε) p h ≤ t.complexity*(L+1)^2*H^(1-α/2)
  constructor
  · calc
      _ ≤ E + K * Real.sqrt H := hb.1
      _ ≤ 4*K^2*H^α + K * H^α := add_le_add he (mul_le_mul_of_nonneg_left hs1 hK)
      _ = (4*K^2+K)*H^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg Hpos.le _)
  · calc
      _ ≤ ε * H + K * Real.sqrt H := hb.2.1
      _ ≤ H^(1-α/2) + K * H^(1-α/2) := by
        rw [hlin]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs2 hK)
      _ = (1+K)*H^(1-α/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef' (Real.rpow_nonneg Hpos.le _)

end Tree

/-- A terminal-label learner achieves both bounds on one event for every fixed
chance law. The benchmark is the attained sender optimum under persuasion. -/
theorem resolution {ι : Type} {A : ι → Type} [Fintype ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (t : Tree A) (past : ι → List (Tree.Move A)) (hrecall : t.Recall past [])
    (α : ℝ) (hα : 2/3 < α) (hα' : α ≤ 1) (T : ℕ) (hT : 0 < T)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ b : List t.Leaf → t.Scheme, ∀ p : t.Law,
      ∃ good : Set (Trace t.Leaf T),
        1 - δ ≤ ∑ v : Trace t.Leaf T, traceProb (t.observations b p) v * mark (v ∈ good) ∧
        ∀ v ∈ good,
          t.senderRegret b p (labels v) ≤ t.complexity * (1 + t.confidenceLog T δ)^2 * (T:ℝ)^α ∧
          t.receiverRegret b p (labels v) ≤
            t.complexity * (1 + t.confidenceLog T δ)^2 * (T:ℝ)^(1-α/2) := by
  let L := t.confidenceLog T δ
  let ε := (T : ℝ)^(-α/2)
  let b := t.learner L ε
  refine ⟨b, fun p => ?_⟩
  let K := t.observations b p
  let x := fun h z => t.exposure (b h) z
  let q := t.chanceWeight p
  let s : ℝ := Fintype.card t.Leaf
  let H : ℝ := (T : ℝ) + 1
  let M := 2 * (s+1) * H^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hH : 1 ≤ H := by dsimp [H]; linarith [show 0 ≤ (T:ℝ) by positivity]
  have hM : 1 ≤ M := by
    have hH2 : 1 ≤ H^2 := by nlinarith
    dsimp [M]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hH2)]
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hL : 0 ≤ L := by
    change 0 ≤ Real.log (M/δ)
    exact Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
  have hex : Real.exp (-L) = δ / M := by
    change Real.exp (-Real.log (M/δ)) = _
    rw [Real.exp_neg, Real.exp_log (div_pos hMp hδ), inv_div]
  have hKn h z : 0 ≤ K h z := t.terminalProb_nonneg p (b h) z
  have hKs h : ∑ z, K h z = 1 := t.terminalProb_sum p (b h)
  let bad := Bad x q T L
  let B := s * H * 2 * Real.exp (-L)
  have hlocal (n : ℕ) : mean K n (fun h => mark (bad h)) ≤ B :=
    local_mass K x q hKs (fun _ _ => rfl) (fun h z => (t.exposure_mem (b h) z).1)
      (t.chanceWeight_mem p) T n L
  have hB : (T + 1 : ℕ) * B ≤ δ := by
    push_cast
    change H * (s*H*2*Real.exp (-L)) ≤ δ
    simp only [hex, ← mul_div_assoc]
    apply (div_le_iff₀ hMp).2
    dsimp [M]
    nlinarith [mul_nonneg (sq_nonneg H) hδ.le]
  let good : Set (Trace t.Leaf T) := {v | AllGood bad (labels v)}
  refine ⟨good, ?_, ?_⟩
  · change 1 - δ ≤ mean K T (fun h => mark (AllGood bad h))
    linarith [allGood_mass K hKn hKs bad B T (fun n _ => hlocal n), hB]
  · intro v hv
    have hv' := t.valid_of_scores L ε p hL T (labels v) (labels_length v).le hv
    change t.senderRegret b p (labels v) ≤ t.complexity * (1+L)^2 * (T:ℝ)^α ∧
      t.receiverRegret b p (labels v) ≤ t.complexity * (1+L)^2 * (T:ℝ)^(1-α/2)
    simpa only [add_comm (1 : ℝ) L] using
      t.rates past hrecall α L hα hα' hL p (labels v) T hT (labels_length v) hv'

end

end FE244

#print axioms FE244.resolution
