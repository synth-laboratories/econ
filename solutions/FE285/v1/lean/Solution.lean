import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Tauto

namespace FE285

open scoped BigOperators

/-!
FE-285: No PTAS for Costly Two-Sided Matching

Standalone Lean 4.36.0 formalization of the disproof of FE-285:
1. Exact model of FE-285 (finite undirected graphs, separate finite rational prize
   distributions and nonnegative rational inspection costs per edge-end, independent
   prizes, behavioral randomized adaptive policies, exact OPT).
2. Stage 1 (Theorem 2): Exact embedding of weighted Query-Commit Stochastic Matching
   into one-sided nonnegative Bernoulli FE-285 with zero gap loss.
3. Stage 2 (Theorems 3 & 4): Gap-preserving reduction from Cubic MAX-IS to Query-Commit
   Stochastic Matching via the 4-way supermodular threshold gadget and bridge components,
   with deterministic sample-path independent-set extraction.
4. Stage 3 (Proposition 5 & Theorem 1): Self-contained derivation of Cubic MAX-IS gap
   from Gap-MAX-E3SAT(B), dyadic gap parameters, scalar OPT gap separation, and
   one-sided-error RP extraction with constant-run amplification.
-/

/-! ## Section 1: Self-Contained Finite Simple Graphs -/

/-- A simple undirected graph on vertex type `V`. -/
structure SGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ ⦃u v : V⦄, Adj u v → Adj v u
  loopless : ∀ v : V, ¬ Adj v v

namespace SGraph

variable {V : Type}

lemma ne_of_adj (G : SGraph V) {u v : V} (h : G.Adj u v) : u ≠ v := by
  intro heq
  subst heq
  exact G.loopless u h

/-- A directed half-edge (edge-end) of `G`: the `fst`-end of edge `{fst, snd}`. -/
abbrev Dart (G : SGraph V) := { p : V × V // G.Adj p.1 p.2 }

def Dart.fst {G : SGraph V} (d : G.Dart) : V := d.1.1
def Dart.snd {G : SGraph V} (d : G.Dart) : V := d.1.2
lemma Dart.adj {G : SGraph V} (d : G.Dart) : G.Adj d.fst d.snd := d.2

def Dart.symm {G : SGraph V} (d : G.Dart) : G.Dart :=
  ⟨(d.snd, d.fst), G.symm d.2⟩

def Dart.edge {G : SGraph V} (d : G.Dart) : Sym2 V :=
  s(d.fst, d.snd)

@[simp] lemma Dart.symm_symm {G : SGraph V} (d : G.Dart) : d.symm.symm = d := by
  cases d with
  | mk p h => cases p; rfl

@[simp] lemma Dart.symm_fst {G : SGraph V} (d : G.Dart) : d.symm.fst = d.snd := rfl
@[simp] lemma Dart.symm_snd {G : SGraph V} (d : G.Dart) : d.symm.snd = d.fst := rfl

lemma Dart.symm_edge {G : SGraph V} (d : G.Dart) : d.symm.edge = d.edge := by
  simp [Dart.edge, Sym2.eq_swap]

lemma Dart.symm_ne {G : SGraph V} (d : G.Dart) : d.symm ≠ d := by
  intro h
  have hf : d.symm.fst = d.fst := congrArg Dart.fst h
  exact G.ne_of_adj d.adj hf.symm

lemma Dart.edge_eq_iff {G : SGraph V} (d₁ d₂ : G.Dart) :
    d₁.edge = d₂.edge ↔ d₁ = d₂ ∨ d₁ = d₂.symm := by
  constructor
  · intro h
    simp only [Dart.edge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      apply Subtype.ext
      exact Prod.ext h1 h2
    · right
      apply Subtype.ext
      exact Prod.ext h1 h2
  · rintro (rfl | rfl)
    · rfl
    · exact Dart.symm_edge d₂

lemma Dart.fst_mem_edge {G : SGraph V} (d : G.Dart) : d.fst ∈ d.edge := by
  simp [Dart.edge]

lemma Dart.snd_mem_edge {G : SGraph V} (d : G.Dart) : d.snd ∈ d.edge := by
  simp [Dart.edge]

section Finite

instance instFintypeDart (G : SGraph V) [Fintype V] [DecidableRel G.Adj] : Fintype G.Dart :=
  Subtype.fintype (fun p : V × V => G.Adj p.1 p.2)

instance instDecidableEqDart (G : SGraph V) [DecidableEq V] : DecidableEq G.Dart :=
  Subtype.instDecidableEq

def neighborFinset (G : SGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

def degree (G : SGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.neighborFinset v).card

def edgeFinset (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  (Finset.univ : Finset G.Dart).image Dart.edge

def edgeDarts (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (e : Sym2 V) :
    Finset G.Dart :=
  Finset.univ.filter (fun d : G.Dart => d.edge = e)

lemma mem_neighborFinset (G : SGraph V) [Fintype V] [DecidableRel G.Adj] {v u : V} :
    u ∈ G.neighborFinset v ↔ G.Adj v u := by
  simp [neighborFinset]

lemma mem_edgeFinset_iff (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {e : Sym2 V} : e ∈ G.edgeFinset ↔ ∃ d : G.Dart, d.edge = e := by
  simp [edgeFinset]

lemma mem_edgeDarts (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {e : Sym2 V} {d : G.Dart} : d ∈ G.edgeDarts e ↔ d.edge = e := by
  simp [edgeDarts]

lemma edgeDarts_eq_pair (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d : G.Dart) : G.edgeDarts d.edge = {d, d.symm} := by
  ext d'
  simp [edgeDarts, Dart.edge_eq_iff]

lemma card_edgeDarts_of_mem (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (G.edgeDarts e).card = 2 := by
  rcases (G.mem_edgeFinset_iff).1 he with ⟨d, rfl⟩
  rw [G.edgeDarts_eq_pair d, Finset.card_pair d.symm_ne.symm]

lemma card_dart_eq_sum_degrees (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fintype.card G.Dart = ∑ v : V, G.degree v := by
  have h1 : Fintype.card G.Dart = (Finset.univ : Finset G.Dart).card := rfl
  rw [h1]
  have hpart : (Finset.univ : Finset G.Dart) =
      Finset.univ.biUnion (fun v : V => Finset.univ.filter (fun d : G.Dart => d.fst = v)) := by
    ext d; simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.card_bij (fun d _ => d.snd) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [mem_neighborFinset, ← hd]
      exact d.adj
    · intro d₁ hd₁ d₂ hd₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      apply Subtype.ext
      exact Prod.ext (hd₁.trans hd₂.symm) hEq
    · intro u hu
      rw [mem_neighborFinset] at hu
      exact ⟨⟨(v, u), hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro d hdu hdv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdu hdv
    exact huv (hdu.symm.trans hdv)

lemma two_mul_card_edgeFinset (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = Fintype.card G.Dart := by
  have hpart : (Finset.univ : Finset G.Dart) =
      G.edgeFinset.biUnion (fun e => G.edgeDarts e) := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_biUnion, mem_edgeFinset_iff, mem_edgeDarts, true_iff]
    exact ⟨d.edge, ⟨d, rfl⟩, rfl⟩
  have hcard : Fintype.card G.Dart =
      ∑ e ∈ G.edgeFinset, (G.edgeDarts e).card := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion]
    intro e₁ _ e₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd1 hd2
    rw [mem_edgeDarts] at hd1 hd2
    exact hne (hd1.symm.trans hd2)
  rw [hcard]
  have hsum : ∑ e ∈ G.edgeFinset, (G.edgeDarts e).card = ∑ _e ∈ G.edgeFinset, 2 :=
    Finset.sum_congr rfl fun e he => G.card_edgeDarts_of_mem he
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_degrees_eq_two_mul_card_edgeFinset
    (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
  rw [← G.card_dart_eq_sum_degrees, G.two_mul_card_edgeFinset]

def IsIndepSet (G : SGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

instance instDecidablePredIsIndepSet (G : SGraph V) [DecidableRel G.Adj] :
    DecidablePred G.IsIndepSet := fun S => by
  unfold IsIndepSet
  infer_instance

lemma isIndepSet_empty (G : SGraph V) : G.IsIndepSet ∅ := by
  intro u hu; simp at hu

def alphaIS (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter G.IsIndepSet).sup Finset.card

lemma card_le_alphaIS (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (hS : G.IsIndepSet S) : S.card ≤ G.alphaIS := by
  unfold alphaIS
  exact Finset.le_sup (f := Finset.card) (by simp [hS])

lemma exists_isIndepSet_card_eq_alphaIS
    (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ∃ S : Finset V, G.IsIndepSet S ∧ S.card = G.alphaIS := by
  unfold alphaIS
  have hne : ((Finset.univ : Finset (Finset V)).filter G.IsIndepSet).Nonempty :=
    ⟨∅, by simp [G.isIndepSet_empty]⟩
  obtain ⟨S, hSm, hSeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSm
  exact ⟨S, hSm, hSeq.symm⟩

lemma alphaIS_le_card (G : SGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.alphaIS ≤ Fintype.card V := by
  obtain ⟨S, _, hEq⟩ := G.exists_isIndepSet_card_eq_alphaIS
  rw [← hEq]
  exact Finset.card_le_univ S

end Finite

end SGraph

/-! ### Matchings -/

def edgeDisjoint {V : Type} (e₁ e₂ : Sym2 V) : Prop :=
  ∀ v : V, v ∈ e₁ → v ∉ e₂

def IsMatching {V : Type} (M : Finset (Sym2 V)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → edgeDisjoint e₁ e₂

def edgeDisjointFrom {V : Type} (e : Sym2 V) (M : Finset (Sym2 V)) : Prop :=
  ∀ f ∈ M, edgeDisjoint e f

instance instDecidableEdgeDisjoint {V : Type} [Fintype V] [DecidableEq V]
    (e₁ e₂ : Sym2 V) : Decidable (edgeDisjoint e₁ e₂) := by
  unfold edgeDisjoint
  infer_instance

instance instDecidableIsMatching {V : Type} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V)) : Decidable (IsMatching M) := by
  unfold IsMatching
  infer_instance

instance instDecidableEdgeDisjointFrom {V : Type} [Fintype V] [DecidableEq V]
    (e : Sym2 V) (M : Finset (Sym2 V)) : Decidable (edgeDisjointFrom e M) := by
  unfold edgeDisjointFrom
  infer_instance

lemma edgeDisjoint_symm {V : Type} {e₁ e₂ : Sym2 V} (h : edgeDisjoint e₁ e₂) :
    edgeDisjoint e₂ e₁ :=
  fun v hv2 hv1 => h v hv1 hv2

lemma isMatching_empty {V : Type} : IsMatching (∅ : Finset (Sym2 V)) := by
  intro e₁ he₁; simp at he₁

lemma isMatching_insert {V : Type} [DecidableEq V] {e : Sym2 V} {M : Finset (Sym2 V)}
    (hM : IsMatching M) (hd : edgeDisjointFrom e M) : IsMatching (insert e M) := by
  intro e₁ h₁ e₂ h₂ hne
  simp only [Finset.mem_insert] at h₁ h₂
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  · exact (hne rfl).elim
  · exact hd e₂ h₂
  · exact edgeDisjoint_symm (hd e₁ h₁)
  · exact hM e₁ h₁ e₂ h₂ hne

lemma isMatching_subset {V : Type} {M₁ M₂ : Finset (Sym2 V)}
    (hsub : M₁ ⊆ M₂) (hM₂ : IsMatching M₂) : IsMatching M₁ :=
  fun e₁ h₁ e₂ h₂ hne => hM₂ e₁ (hsub h₁) e₂ (hsub h₂) hne

/-! ## Section 2: FE-285 and Weighted Query-Commit Models -/

/-- An explicitly listed finite rational probability distribution on `ℚ`
    (values in `support` may be negative, zero, or positive). -/
structure FinRatDist where
  support : Finset ℚ
  prob : ℚ → ℚ
  prob_nonneg : ∀ x ∈ support, 0 ≤ prob x
  sum_prob : ∑ x ∈ support, prob x = 1

namespace FinRatDist

def dirac (a : ℚ) : FinRatDist where
  support := {a}
  prob := fun x => if x = a then 1 else 0
  prob_nonneg := by intro x hx; simp at hx; subst hx; norm_num
  sum_prob := by simp

def twoPoint (p w : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw : w ≠ 0) : FinRatDist where
  support := {0, w}
  prob := fun x => if x = w then p else if x = 0 then 1 - p else 0
  prob_nonneg := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [hw.symm]; linarith
    · simp [hp0]
  sum_prob := by
    rw [Finset.sum_pair hw.symm]
    simp [hw.symm]

@[simp] lemma sum_mul_dirac (a : ℚ) (f : ℚ → ℚ) :
    ∑ x ∈ (dirac a).support, (dirac a).prob x * f x = f a := by
  simp [dirac]

lemma sum_mul_twoPoint (p w : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw : w ≠ 0) (f : ℚ → ℚ) :
    ∑ x ∈ (twoPoint p w hp0 hp1 hw).support, (twoPoint p w hp0 hp1 hw).prob x * f x =
      p * f w + (1 - p) * f 0 := by
  simp only [twoPoint]
  rw [Finset.sum_pair hw.symm]
  simp [hw.symm]
  ring

end FinRatDist

/-- An instance of FE-285 on a finite simple graph `G`:
    each edge-end (`d : G.Dart`) has an independent finite rational prize distribution
    and a nonnegative rational inspection cost. -/
structure FEInstance (V : Type) (G : SGraph V) where
  prize : G.Dart → FinRatDist
  cost : G.Dart → ℚ
  cost_nonneg : ∀ d : G.Dart, 0 ≤ cost d

/-- A feasible behavioral randomized adaptive policy for FE-285, indexed by the set
    `inspected` of previously inspected edge-ends. At each step it may:
    - stop and output a matching `M` using only edges with both ends inspected,
    - pay to inspect any uninspected edge-end `d ∉ inspected` and branch on the observed prize,
    - randomize over finitely many continuations with nonnegative rational weights summing to 1. -/
inductive RandFEPolicy {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (inst : FEInstance V G) :
    Finset G.Dart → Type
  | stop {inspected : Finset G.Dart} (M : Finset (Sym2 V))
      (h_sub : M ⊆ G.edgeFinset)
      (h_match : IsMatching M)
      (h_insp : ∀ e ∈ M, ∀ d : G.Dart, d.edge = e → d ∈ inspected) :
      RandFEPolicy inst inspected
  | inspect {inspected : Finset G.Dart} (d : G.Dart) (h_uninsp : d ∉ inspected)
      (next : ℚ → RandFEPolicy inst (insert d inspected)) :
      RandFEPolicy inst inspected
  | rand {inspected : Finset G.Dart} {k : ℕ} (weights : Fin k → ℚ)
      (h_nonneg : ∀ i, 0 ≤ weights i)
      (h_sum : ∑ i, weights i = 1)
      (branches : Fin k → RandFEPolicy inst inspected) :
      RandFEPolicy inst inspected

/-- A deterministic adaptive policy for FE-285 (no internal randomness). -/
inductive DetFEPolicy {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (inst : FEInstance V G) :
    Finset G.Dart → Type
  | stop {inspected : Finset G.Dart} (M : Finset (Sym2 V))
      (h_sub : M ⊆ G.edgeFinset)
      (h_match : IsMatching M)
      (h_insp : ∀ e ∈ M, ∀ d : G.Dart, d.edge = e → d ∈ inspected) :
      DetFEPolicy inst inspected
  | inspect {inspected : Finset G.Dart} (d : G.Dart) (h_uninsp : d ∉ inspected)
      (next : ℚ → DetFEPolicy inst (insert d inspected)) :
      DetFEPolicy inst inspected

def DetFEPolicy.toRand {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] {inst : FEInstance V G} :
    ∀ {inspected : Finset G.Dart}, DetFEPolicy inst inspected → RandFEPolicy inst inspected
  | _, .stop M hsub hm hi => .stop M hsub hm hi
  | _, .inspect d hu next => .inspect d hu (fun x => (next x).toRand)

/-- Realized payoff of a deterministic policy on a complete realization `ω : G.Dart → ℚ`
    of all `2|E|` edge-end prizes: sum of both prizes on each selected matching edge
    minus all inspection costs paid along the path. -/
def evalDetPayoff {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (inst : FEInstance V G) :
    ∀ {inspected : Finset G.Dart}, (G.Dart → ℚ) → DetFEPolicy inst inspected → ℚ
  | _, ω, .stop M _ _ _ =>
      ∑ e ∈ M, ∑ d ∈ G.edgeDarts e, ω d
  | _, ω, .inspect d _ next =>
      evalDetPayoff inst ω (next (ω d)) - inst.cost d

/-- Expected payoff of a (possibly randomized) FE-285 policy from history `(inspected, obs)`. -/
def expectedPayoff {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (inst : FEInstance V G) :
    ∀ {inspected : Finset G.Dart}, (G.Dart → ℚ) → RandFEPolicy inst inspected → ℚ
  | _, obs, .stop M _ _ _ =>
      ∑ e ∈ M, ∑ d ∈ G.edgeDarts e, obs d
  | _, obs, .inspect d _ next =>
      (∑ x ∈ (inst.prize d).support,
        (inst.prize d).prob x * expectedPayoff inst (Function.update obs d x) (next x)) -
        inst.cost d
  | _, obs, .rand weights _ _ branches =>
      ∑ i, weights i * expectedPayoff inst obs (branches i)

lemma expectedPayoff_congr_obs {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (inst : FEInstance V G) :
    ∀ {inspected : Finset G.Dart} {obs₁ obs₂ : G.Dart → ℚ}
      (π : RandFEPolicy inst inspected),
      (∀ d ∈ inspected, obs₁ d = obs₂ d) →
      expectedPayoff inst obs₁ π = expectedPayoff inst obs₂ π
  | _, _, _, .stop M _ _ h_insp, hEq => by
      simp only [expectedPayoff]
      refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun d hd => ?_
      rw [SGraph.mem_edgeDarts] at hd
      exact hEq d (h_insp e he d hd)
  | _, _, _, .inspect d _ next, hEq => by
      simp only [expectedPayoff]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      apply expectedPayoff_congr_obs inst (next x)
      intro d' hd'
      by_cases hdd : d' = d
      · subst hdd; simp
      · simp only [Finset.mem_insert, hdd, false_or] at hd'
        simp [Function.update, hdd, hEq d' hd']
  | _, _, _, .rand weights _ _ branches, hEq => by
      simp only [expectedPayoff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expectedPayoff_congr_obs inst (branches i) hEq]

/-- Product-measure verification: for every deterministic FE-285 policy starting from `∅`,
    its recursive `expectedPayoff` equals the exact expectation over the product
    distribution of all `2|E|` independent edge-end prizes. -/
private lemma expectedPayoff_det_eq_prod_aux {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (inst : FEInstance V G) :
    ∀ {inspected : Finset G.Dart} (obs : G.Dart → ℚ) (π : DetFEPolicy inst inspected),
      expectedPayoff inst obs π.toRand =
        ∑ ω : (d : {d : G.Dart // d ∉ inspected}) → (inst.prize d.1).support,
          (∏ d : {d : G.Dart // d ∉ inspected}, (inst.prize d.1).prob (ω d).1) *
          evalDetPayoff inst (fun d => if h : d ∈ inspected then obs d else (ω ⟨d, h⟩).1) π := by
  intro inspected obs π
  induction π generalizing obs with
  | @stop inspected M hsub hm h_insp =>
    simp only [DetFEPolicy.toRand, expectedPayoff, evalDetPayoff]
    have hconst : ∀ ω : (d : {d : G.Dart // d ∉ inspected}) → (inst.prize d.1).support,
        (∑ e ∈ M, ∑ d ∈ G.edgeDarts e, if h : d ∈ inspected then obs d else (ω ⟨d, h⟩).1) =
        ∑ e ∈ M, ∑ d ∈ G.edgeDarts e, obs d := by
      intro ω
      refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun d hd => ?_
      rw [SGraph.mem_edgeDarts] at hd
      simp [h_insp e he d hd]
    simp_rw [hconst, ← Finset.sum_mul]
    have hprod : ∑ ω : (d : {d : G.Dart // d ∉ inspected}) → (inst.prize d.1).support,
        ∏ d : {d : G.Dart // d ∉ inspected}, (inst.prize d.1).prob (ω d).1 = 1 := by
      rw [← Fintype.prod_sum
        (fun (d : {d : G.Dart // d ∉ inspected}) (x : (inst.prize d.1).support) =>
          (inst.prize d.1).prob x.1)]
      refine Finset.prod_eq_one fun d _ => ?_
      rw [Finset.univ_eq_attach, Finset.sum_attach (inst.prize d.1).support (inst.prize d.1).prob]
      exact (inst.prize d.1).sum_prob
    rw [hprod, one_mul]
  | @inspect inspected d h_uninsp next ih =>
    simp only [DetFEPolicy.toRand, expectedPayoff]
    let eType :=
      ((inst.prize d).support ×
        ((u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support)) ≃
      ((u : {u : G.Dart // u ∉ inspected}) → (inst.prize u.1).support)
    let hEquiv : eType :=
      { toFun := fun p u =>
          if h : u.1 = d then
            h ▸ p.1
          else
            p.2 ⟨u.1, by simp [h, u.2]⟩
        invFun := fun ω =>
          (ω ⟨d, h_uninsp⟩, fun u => ω ⟨u.1, fun h => u.2 (Finset.mem_insert_of_mem h)⟩)
        left_inv := by
          rintro ⟨x, ω'⟩
          ext
          · simp
          · rename_i u
            have hne : u.1 ≠ d := fun h => u.2 (by simp [h])
            simp [hne]
        right_inv := by
          intro ω
          funext u
          by_cases h : u.1 = d
          · cases u with
            | mk u1 hu1 =>
              dsimp at h
              subst h
              simp
          · simp [h] }
    have hEquiv_at_d : ∀ (x : (inst.prize d).support)
        (ω' : (u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support),
        hEquiv (x, ω') ⟨d, h_uninsp⟩ = x := by
      intro x ω'
      change (if h : d = d then h ▸ x else ω' ⟨d, (h rfl).elim⟩) = x
      simp
    have hEquiv_at_ne : ∀ (x : (inst.prize d).support)
        (ω' : (u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support)
        (u : {u : G.Dart // u ∉ inspected}) (hne : u.1 ≠ d),
        hEquiv (x, ω') u = ω' ⟨u.1, by simp [hne, u.2]⟩ := by
      intro x ω' u hne
      change (if h : u.1 = d then h ▸ x else ω' ⟨u.1, by simp [h, u.2]⟩) = _
      simp only [hne, ↓reduceDIte]
    rw [← Equiv.sum_comp hEquiv, Fintype.sum_prod_type]
    have hprod_split : ∀ (x : (inst.prize d).support)
        (ω' : (u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support),
        (∏ u : {u : G.Dart // u ∉ inspected}, (inst.prize u.1).prob (hEquiv (x, ω') u).1) =
          (inst.prize d).prob x.1 *
          ∏ u : {u : G.Dart // u ∉ insert d inspected}, (inst.prize u.1).prob (ω' u).1 := by
      intro x ω'
      let dSub : {u : G.Dart // u ∉ inspected} := ⟨d, h_uninsp⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ dSub)]
      congr 1
      · rw [show dSub = ⟨d, h_uninsp⟩ from rfl, hEquiv_at_d]
      · refine Finset.prod_bij
          (fun (u : {u : G.Dart // u ∉ inspected}) (hu : u ∈ Finset.univ.erase dSub) =>
            have hne : u.1 ≠ d := fun h => (Finset.mem_erase.1 hu).1 (Subtype.ext h)
            (⟨u.1, by simp [hne, u.2]⟩ : {u : G.Dart // u ∉ insert d inspected}))
          (fun _ _ => Finset.mem_univ _)
          ?_ ?_ ?_
        · intro u₁ _ u₂ _ hEq
          exact Subtype.ext (congrArg (fun z : {u : G.Dart // u ∉ insert d inspected} => z.1) hEq)
        · intro u _
          have hne : u.1 ≠ d := fun h => u.2 (by simp [h])
          refine ⟨⟨u.1, fun h => u.2 (Finset.mem_insert_of_mem h)⟩, ?_, ?_⟩
          · rw [Finset.mem_erase]
            exact ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ _⟩
          · apply Subtype.ext; rfl
        · intro u hu
          have hne : u.1 ≠ d := fun h => (Finset.mem_erase.1 hu).1 (Subtype.ext h)
          rw [hEquiv_at_ne x ω' u hne]
    have heval_eq : ∀ (x : (inst.prize d).support)
        (ω' : (u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support),
        evalDetPayoff inst
          (fun u => if h : u ∈ inspected then obs u else (hEquiv (x, ω') ⟨u, h⟩).1)
          (.inspect d h_uninsp next) =
        evalDetPayoff inst
          (fun u => if h : u ∈ insert d inspected then Function.update obs d x.1 u else (ω' ⟨u, h⟩).1)
          (next x.1) - inst.cost d := by
      intro x ω'
      simp only [evalDetPayoff]
      have hfd : (if h : d ∈ inspected then obs d else (hEquiv (x, ω') ⟨d, h⟩).1) = x.1 := by
        simp only [h_uninsp, ↓reduceDIte, hEquiv_at_d]
      rw [hfd]
      congr 1
      have hfun :
          (fun u => if h : u ∈ inspected then obs u else (hEquiv (x, ω') ⟨u, h⟩).1) =
          (fun u => if h : u ∈ insert d inspected then Function.update obs d x.1 u else (ω' ⟨u, h⟩).1) := by
        funext u
        by_cases hud : u = d
        · subst hud
          have hmem : u ∈ insert u inspected := Finset.mem_insert_self _ _
          simp only [h_uninsp, hmem, ↓reduceDIte, hEquiv_at_d, Function.update_self]
        · by_cases hui : u ∈ inspected
          · have hmem : u ∈ insert d inspected := Finset.mem_insert_of_mem hui
            simp only [hui, hmem, ↓reduceDIte, Function.update_of_ne hud]
          · have hnot : u ∉ insert d inspected := by simp [hud, hui]
            simp only [hui, hnot, ↓reduceDIte, hEquiv_at_ne x ω' ⟨u, hui⟩ hud]
      rw [hfun]
    simp_rw [hprod_split, heval_eq]
    have hsum_inner : ∀ x : (inst.prize d).support,
        ∑ ω' : (u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support,
          (inst.prize d).prob x.1 *
          (∏ u : {u : G.Dart // u ∉ insert d inspected}, (inst.prize u.1).prob (ω' u).1) *
          (evalDetPayoff inst
            (fun u => if h : u ∈ insert d inspected then Function.update obs d x.1 u else (ω' ⟨u, h⟩).1)
            (next x.1) - inst.cost d) =
        (inst.prize d).prob x.1 *
          (expectedPayoff inst (Function.update obs d x.1) (next x.1).toRand - inst.cost d) := by
      intro x
      rw [ih x.1 (Function.update obs d x.1)]
      have hprob1 : ∑ ω' : (u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support,
          ∏ u : {u : G.Dart // u ∉ insert d inspected}, (inst.prize u.1).prob (ω' u).1 = 1 := by
        rw [← Fintype.prod_sum
          (fun (u : {u : G.Dart // u ∉ insert d inspected}) (y : (inst.prize u.1).support) =>
            (inst.prize u.1).prob y.1)]
        refine Finset.prod_eq_one fun u _ => ?_
        rw [Finset.univ_eq_attach, Finset.sum_attach (inst.prize u.1).support (inst.prize u.1).prob]
        exact (inst.prize u.1).sum_prob
      have h1 : ∀ (ω' : (u : {u : G.Dart // u ∉ insert d inspected}) → (inst.prize u.1).support),
          (inst.prize d).prob x.1 *
          (∏ u : {u : G.Dart // u ∉ insert d inspected}, (inst.prize u.1).prob (ω' u).1) *
          (evalDetPayoff inst
            (fun u => if h : u ∈ insert d inspected then Function.update obs d x.1 u else (ω' ⟨u, h⟩).1)
            (next x.1) - inst.cost d) =
          (inst.prize d).prob x.1 *
            ((∏ u : {u : G.Dart // u ∉ insert d inspected}, (inst.prize u.1).prob (ω' u).1) *
             evalDetPayoff inst
               (fun u => if h : u ∈ insert d inspected then Function.update obs d x.1 u else (ω' ⟨u, h⟩).1)
               (next x.1) -
             (∏ u : {u : G.Dart // u ∉ insert d inspected}, (inst.prize u.1).prob (ω' u).1) * inst.cost d) :=
        fun _ => by ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob1, one_mul]
    simp_rw [hsum_inner]
    rw [Finset.sum_coe_sort (s := (inst.prize d).support)
      (f := fun x => (inst.prize d).prob x *
        (expectedPayoff inst (Function.update obs d x) (next x).toRand - inst.cost d))]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (inst.prize d).sum_prob, one_mul]

theorem expectedPayoff_eq_product_expectation {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (inst : FEInstance V G)
    (π : DetFEPolicy inst ∅) :
    expectedPayoff inst (fun _ => 0) π.toRand =
      ∑ ω : (d : G.Dart) → (inst.prize d).support,
        (∏ d : G.Dart, (inst.prize d).prob (ω d).1) *
        evalDetPayoff inst (fun d => (ω d).1) π := by
  rw [expectedPayoff_det_eq_prod_aux inst (fun _ => 0) π]
  let e : ((d : {d : G.Dart // d ∉ (∅ : Finset G.Dart)}) → (inst.prize d.1).support) ≃
          ((d : G.Dart) → (inst.prize d).support) :=
    { toFun := fun ω d => ω ⟨d, by simp⟩
      invFun := fun ω d => ω d.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  refine Finset.prod_bij (fun d _ => d.1) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext h) (fun d _ => ⟨⟨d, by simp⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-! ### Exact Rational OPT for FE-285 -/

section OptFE

variable {V : Type} [Fintype V] [DecidableEq V] {G : SGraph V} [DecidableRel G.Adj]

/-- All valid matchings available to stop with given `inspected`. -/
def validMatchings (G : SGraph V) [DecidableRel G.Adj] (inspected : Finset G.Dart) :
    Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (fun M =>
    IsMatching M ∧ ∀ e ∈ M, ∀ d : G.Dart, d.edge = e → d ∈ inspected)

lemma empty_mem_validMatchings (inspected : Finset G.Dart) :
    ∅ ∈ validMatchings G inspected := by
  simp [validMatchings, isMatching_empty]

/-- Optimal deterministic policy from state `(inspected, obs)` by recursion on the number
    of remaining uninspected darts. -/
noncomputable def optDetFEPolicy (inst : FEInstance V G) (inspected : Finset G.Dart)
    (obs : G.Dart → ℚ) : DetFEPolicy inst inspected :=
  let rem := Finset.univ \ inspected
  let bestStopM : { M : Finset (Sym2 V) // M ∈ validMatchings G inspected } :=
    let cand := (validMatchings G inspected).attach
    let score (M : { M : Finset (Sym2 V) // M ∈ validMatchings G inspected }) : ℚ :=
      ∑ e ∈ M.1, ∑ d ∈ G.edgeDarts e, obs d
    cand.toList.foldl (fun acc x => if score acc < score x then x else acc)
      ⟨∅, empty_mem_validMatchings inspected⟩
  let stopPol : DetFEPolicy inst inspected :=
    let hM := bestStopM.2
    have hmem : bestStopM.1 ⊆ G.edgeFinset ∧ IsMatching bestStopM.1 ∧
        ∀ e ∈ bestStopM.1, ∀ d : G.Dart, d.edge = e → d ∈ inspected := by
      simpa [validMatchings, Finset.mem_filter, Finset.mem_powerset] using hM
    .stop bestStopM.1 hmem.1 hmem.2.1 hmem.2.2
  let inspPols : List (DetFEPolicy inst inspected) :=
    rem.attach.toList.map (fun (d : {d : G.Dart // d ∈ rem}) =>
      have h_uninsp : d.1 ∉ inspected := (Finset.mem_sdiff.1 d.2).2
      have _hdec : Fintype.card G.Dart - (insert d.1 inspected).card <
          Fintype.card G.Dart - inspected.card := by
        rw [Finset.card_insert_of_notMem h_uninsp]
        have hlt : inspected.card < Fintype.card G.Dart :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.2 (fun h => h_uninsp (h ▸ Finset.mem_univ _)))
        omega
      .inspect d.1 h_uninsp (fun x =>
        optDetFEPolicy inst (insert d.1 inspected) (Function.update obs d.1 x)))
  inspPols.foldl
    (fun acc p =>
      if expectedPayoff inst obs acc.toRand < expectedPayoff inst obs p.toRand then p else acc)
    stopPol
termination_by Fintype.card G.Dart - inspected.card

private lemma foldl_max_ge {α : Type*} (f : α → ℚ) (init : α) (l : List α) :
    f init ≤ f (l.foldl (fun acc x => if f acc < f x then x else acc) init) ∧
    ∀ x ∈ l, f x ≤ f (l.foldl (fun acc x => if f acc < f x then x else acc) init) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    set next := if f init < f a then a else init
    have hinit : f init ≤ f next := by
      dsimp [next]; split_ifs with h <;> linarith
    have ha : f a ≤ f next := by
      dsimp [next]; split_ifs with h <;> linarith
    obtain ⟨h1, h2⟩ := ih next
    refine ⟨le_trans hinit h1, ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact le_trans ha h1
    · exact h2 x hxt

lemma expectedPayoff_le_optDetFEPolicy (inst : FEInstance V G) :
    ∀ {inspected : Finset G.Dart} (obs : G.Dart → ℚ) (π : RandFEPolicy inst inspected),
      expectedPayoff inst obs π ≤
        expectedPayoff inst obs (optDetFEPolicy inst inspected obs).toRand := by
  intro inspected obs π
  induction π generalizing obs with
  | @stop inspected M hsub hm hi =>
    rw [optDetFEPolicy]
    dsimp only
    set fPol := fun p : DetFEPolicy inst inspected => expectedPayoff inst obs p.toRand
    refine le_trans ?_ (foldl_max_ge fPol _ _).1
    dsimp [fPol, DetFEPolicy.toRand, expectedPayoff]
    set score := fun x : { M : Finset (Sym2 V) // M ∈ validMatchings G inspected } =>
      ∑ e ∈ x.1, ∑ d ∈ G.edgeDarts e, obs d
    have hMmem : M ∈ validMatchings G inspected := by
      simp only [validMatchings, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hsub, hm, hi⟩
    have hMlist : (⟨M, hMmem⟩ : { M : Finset (Sym2 V) // M ∈ validMatchings G inspected }) ∈
        (validMatchings G inspected).attach.toList := by
      simp
    exact (foldl_max_ge score _ _).2 ⟨M, hMmem⟩ hMlist
  | @inspect inspected d h_uninsp next ih =>
    rw [optDetFEPolicy]
    dsimp only
    set fPol := fun p : DetFEPolicy inst inspected => expectedPayoff inst obs p.toRand
    have hdmem : d ∈ (Finset.univ : Finset G.Dart) \ inspected := by
      simp [h_uninsp]
    refine le_trans ?_ ((foldl_max_ge fPol _ _).2
      (DetFEPolicy.inspect d h_uninsp
        (fun x => optDetFEPolicy inst (insert d inspected) (Function.update obs d x)))
      (List.mem_map.2 ⟨⟨d, hdmem⟩, by simp, rfl⟩))
    dsimp [fPol, DetFEPolicy.toRand, expectedPayoff]
    have hsum :
        ∑ x ∈ (inst.prize d).support,
          (inst.prize d).prob x * expectedPayoff inst (Function.update obs d x) (next x) ≤
        ∑ x ∈ (inst.prize d).support,
          (inst.prize d).prob x *
            expectedPayoff inst (Function.update obs d x)
              (optDetFEPolicy inst (insert d inspected) (Function.update obs d x)).toRand := by
      refine Finset.sum_le_sum fun x hx => ?_
      exact mul_le_mul_of_nonneg_left (ih x (Function.update obs d x)) ((inst.prize d).prob_nonneg x hx)
    linarith
  | @rand inspected k weights h_nonneg h_sum branches ih =>
    simp only [expectedPayoff]
    have hle : ∑ i, weights i * expectedPayoff inst obs (branches i) ≤
        ∑ i, weights i * expectedPayoff inst obs (optDetFEPolicy inst inspected obs).toRand := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (ih i obs) (h_nonneg i)
    rw [← Finset.sum_mul, h_sum, one_mul] at hle
    exact hle

/-- Optimal expected payoff `OPT` of an FE-285 instance over all adaptive (possibly randomized) policies. -/
noncomputable def OPT_FE285 (inst : FEInstance V G) : ℚ :=
  expectedPayoff inst (fun _ => 0) (optDetFEPolicy inst ∅ (fun _ => 0)).toRand

theorem expectedPayoff_le_OPT_FE285 (inst : FEInstance V G) (π : RandFEPolicy inst ∅) :
    expectedPayoff inst (fun _ => 0) π ≤ OPT_FE285 inst :=
  expectedPayoff_le_optDetFEPolicy inst (fun _ => 0) π

theorem exists_det_eq_OPT_FE285 (inst : FEInstance V G) :
    ∃ π : DetFEPolicy inst ∅, expectedPayoff inst (fun _ => 0) π.toRand = OPT_FE285 inst :=
  ⟨optDetFEPolicy inst ∅ (fun _ => 0), rfl⟩

theorem OPT_FE285_nonneg (inst : FEInstance V G) : 0 ≤ OPT_FE285 inst := by
  have h0 : expectedPayoff inst (fun _ => 0)
      (RandFEPolicy.stop ∅ (Finset.empty_subset _) isMatching_empty (by intro e he; simp at he)) ≤
      OPT_FE285 inst :=
    expectedPayoff_le_OPT_FE285 inst _
  simpa [expectedPayoff] using h0

end OptFE

/-! ### Weighted Query-Commit Stochastic Matching Model -/

structure QCInstance (V : Type) [Fintype V] [DecidableEq V] (G : SGraph V) [DecidableRel G.Adj] where
  prob : Sym2 V → ℚ
  weight : Sym2 V → ℚ
  prob_pos : ∀ e ∈ G.edgeFinset, 0 < prob e
  prob_le_one : ∀ e ∈ G.edgeFinset, prob e ≤ 1
  weight_pos : ∀ e ∈ G.edgeFinset, 0 < weight e

/-- Behavioral randomized adaptive Query-Commit policy on `G`. -/
inductive RandQCPolicy {V : Type} [Fintype V] [DecidableEq V]
    (G : SGraph V) [DecidableRel G.Adj] :
    Finset (Sym2 V) → Finset (Sym2 V) → Type
  | stop {queried matched : Finset (Sym2 V)} :
      RandQCPolicy G queried matched
  | query {queried matched : Finset (Sym2 V)}
      (e : Sym2 V) (he : e ∈ G.edgeFinset) (h_unq : e ∉ queried)
      (h_free : edgeDisjointFrom e matched)
      (onTrue : RandQCPolicy G (insert e queried) (insert e matched))
      (onFalse : RandQCPolicy G (insert e queried) matched) :
      RandQCPolicy G queried matched
  | rand {queried matched : Finset (Sym2 V)} {k : ℕ}
      (weights : Fin k → ℚ) (h_nonneg : ∀ i, 0 ≤ weights i) (h_sum : ∑ i, weights i = 1)
      (branches : Fin k → RandQCPolicy G queried matched) :
      RandQCPolicy G queried matched

def RandQCPolicy.cast {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] {q₁ q₂ m₁ m₂ : Finset (Sym2 V)}
    (hq : q₁ = q₂) (hm : m₁ = m₂) (π : RandQCPolicy G q₁ m₁) : RandQCPolicy G q₂ m₂ := by
  subst hq; subst hm; exact π

def expectedLeaf {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G)
    (f : Finset (Sym2 V) → ℚ) :
    ∀ {q m : Finset (Sym2 V)}, RandQCPolicy G q m → ℚ
  | _, m, .stop => f m
  | _, _, .query e _ _ _ onT onF =>
      qc.prob e * expectedLeaf qc f onT + (1 - qc.prob e) * expectedLeaf qc f onF
  | _, _, .rand weights _ _ br =>
      ∑ i, weights i * expectedLeaf qc f (br i)

def expectedQC {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G)
    {q m : Finset (Sym2 V)} (π : RandQCPolicy G q m) : ℚ :=
  expectedLeaf qc (fun matched => ∑ e ∈ matched, qc.weight e) π

def expectedQCGain {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G) :
    ∀ {q m : Finset (Sym2 V)}, RandQCPolicy G q m → ℚ
  | _, _, .stop => 0
  | _, _, .query e _ _ _ onT onF =>
      qc.prob e * (qc.weight e + expectedQCGain qc onT) +
      (1 - qc.prob e) * expectedQCGain qc onF
  | _, _, .rand weights _ _ br =>
      ∑ i, weights i * expectedQCGain qc (br i)

lemma expectedQC_eq_add_gain {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G) :
    ∀ {q m : Finset (Sym2 V)} (π : RandQCPolicy G q m),
      m ⊆ q →
      expectedQC qc π = (∑ e ∈ m, qc.weight e) + expectedQCGain qc π
  | _, _, .stop, _ => by simp [expectedQC, expectedLeaf, expectedQCGain]
  | q, m, .query e _ h_unq _ onT onF, hsub => by
      have hem : e ∉ m := fun h => h_unq (hsub h)
      have hsubT : insert e m ⊆ insert e q := Finset.insert_subset_insert e hsub
      have hsubF : m ⊆ insert e q := Finset.Subset.trans hsub (Finset.subset_insert e q)
      simp only [expectedQC, expectedLeaf, expectedQCGain]
      have ihT := expectedQC_eq_add_gain qc onT hsubT
      have ihF := expectedQC_eq_add_gain qc onF hsubF
      simp only [expectedQC] at ihT ihF
      rw [ihT, ihF, Finset.sum_insert hem]
      ring
  | _, _, .rand weights _ h_sum br, hsub => by
      simp only [expectedQC, expectedLeaf, expectedQCGain]
      have hbr : ∀ i, expectedLeaf qc (fun matched => ∑ e ∈ matched, qc.weight e) (br i) =
          (∑ e ∈ _, qc.weight e) + expectedQCGain qc (br i) :=
        fun i => expectedQC_eq_add_gain qc (br i) hsub
      simp_rw [hbr, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_sum, one_mul]

lemma expectedQC_root_eq_gain {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G)
    (π : RandQCPolicy G ∅ ∅) :
    expectedQC qc π = expectedQCGain qc π := by
  have h := expectedQC_eq_add_gain qc π (Finset.Subset.refl ∅)
  simpa using h

lemma expectedLeaf_const {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G) (c : ℚ) :
    ∀ {q m : Finset (Sym2 V)} (π : RandQCPolicy G q m),
      expectedLeaf qc (fun _ => c) π = c
  | _, _, .stop => rfl
  | _, _, .query e _ _ _ onT onF => by
      simp only [expectedLeaf, expectedLeaf_const qc c onT, expectedLeaf_const qc c onF]
      ring
  | _, _, .rand weights _ h_sum br => by
      simp only [expectedLeaf]
      have hbr : ∀ i, expectedLeaf qc (fun _ => c) (br i) = c := fun i => expectedLeaf_const qc c (br i)
      simp_rw [hbr, ← Finset.sum_mul, h_sum, one_mul]

lemma expectedLeaf_add {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G) (f g : Finset (Sym2 V) → ℚ) :
    ∀ {q m : Finset (Sym2 V)} (π : RandQCPolicy G q m),
      expectedLeaf qc (fun m => f m + g m) π = expectedLeaf qc f π + expectedLeaf qc g π
  | _, _, .stop => rfl
  | _, _, .query e _ _ _ onT onF => by
      simp only [expectedLeaf, expectedLeaf_add qc f g onT, expectedLeaf_add qc f g onF]
      ring
  | _, _, .rand weights _ _ br => by
      simp only [expectedLeaf]
      have hbr : ∀ i, expectedLeaf qc (fun m => f m + g m) (br i) =
          expectedLeaf qc f (br i) + expectedLeaf qc g (br i) := fun i => expectedLeaf_add qc f g (br i)
      simp_rw [hbr, mul_add, Finset.sum_add_distrib]

lemma expectedLeaf_mono {V : Type} [Fintype V] [DecidableEq V]
    {G : SGraph V} [DecidableRel G.Adj] (qc : QCInstance V G) {f g : Finset (Sym2 V) → ℚ}
    (hfg : ∀ m, f m ≤ g m) :
    ∀ {q m : Finset (Sym2 V)} (π : RandQCPolicy G q m),
      expectedLeaf qc f π ≤ expectedLeaf qc g π
  | _, m, .stop => hfg m
  | _, _, .query e he _ _ onT onF => by
      simp only [expectedLeaf]
      have hp0 : 0 ≤ qc.prob e := le_of_lt (qc.prob_pos e he)
      have hp1 : 0 ≤ 1 - qc.prob e := sub_nonneg.2 (qc.prob_le_one e he)
      exact add_le_add
        (mul_le_mul_of_nonneg_left (expectedLeaf_mono qc hfg onT) hp0)
        (mul_le_mul_of_nonneg_left (expectedLeaf_mono qc hfg onF) hp1)
  | _, _, .rand weights h_nonneg _ br => by
      simp only [expectedLeaf]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (expectedLeaf_mono qc hfg (br i)) (h_nonneg i)

section OptQC

variable {V : Type} [Fintype V] [DecidableEq V] {G : SGraph V} [DecidableRel G.Adj]

noncomputable def optQCPolicy (qc : QCInstance V G) (queried matched : Finset (Sym2 V)) :
    RandQCPolicy G queried matched :=
  let rem := (G.edgeFinset \ queried).filter (fun e => edgeDisjointFrom e matched)
  let cands : List (RandQCPolicy G queried matched) :=
    rem.attach.toList.map (fun (e : {e : Sym2 V // e ∈ rem}) =>
      have hmem : e.1 ∈ G.edgeFinset ∧ e.1 ∉ queried ∧ edgeDisjointFrom e.1 matched := by
        have h := e.2
        simp only [rem, Finset.mem_filter, Finset.mem_sdiff] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      have _hdec : (G.edgeFinset \ insert e.1 queried).card < (G.edgeFinset \ queried).card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _), ?_⟩
        intro hEq
        have he1 : e.1 ∈ G.edgeFinset \ queried := Finset.mem_sdiff.2 ⟨hmem.1, hmem.2.1⟩
        rw [← hEq] at he1
        exact (Finset.mem_sdiff.1 he1).2 (Finset.mem_insert_self _ _)
      .query e.1 hmem.1 hmem.2.1 hmem.2.2
        (optQCPolicy qc (insert e.1 queried) (insert e.1 matched))
        (optQCPolicy qc (insert e.1 queried) matched))
  cands.foldl
    (fun acc p => if expectedQC qc acc < expectedQC qc p then p else acc)
    .stop
termination_by (G.edgeFinset \ queried).card

lemma expectedQC_le_optQCPolicy (qc : QCInstance V G) :
    ∀ {q m : Finset (Sym2 V)} (π : RandQCPolicy G q m),
      expectedQC qc π ≤ expectedQC qc (optQCPolicy qc q m) := by
  intro q m π
  induction π with
  | @stop q m =>
    rw [optQCPolicy]
    dsimp only
    exact (foldl_max_ge (expectedQC qc) .stop _).1
  | @query q m e he h_unq h_free onT onF ihT ihF =>
    rw [optQCPolicy]
    dsimp only
    have hrem : e ∈ (G.edgeFinset \ q).filter (fun e' => edgeDisjointFrom e' m) := by
      simp [he, h_unq, h_free]
    refine le_trans ?_ ((foldl_max_ge (expectedQC qc) .stop _).2
      (RandQCPolicy.query e he h_unq h_free
        (optQCPolicy qc (insert e q) (insert e m))
        (optQCPolicy qc (insert e q) m))
      (List.mem_map.2 ⟨⟨e, hrem⟩, by simp, rfl⟩))
    simp only [expectedQC, expectedLeaf]
    have hp0 : 0 ≤ qc.prob e := le_of_lt (qc.prob_pos e he)
    have hp1 : 0 ≤ 1 - qc.prob e := sub_nonneg.2 (qc.prob_le_one e he)
    exact add_le_add (mul_le_mul_of_nonneg_left ihT hp0) (mul_le_mul_of_nonneg_left ihF hp1)
  | @rand q m k weights h_nonneg h_sum br ih =>
    simp only [expectedQC, expectedLeaf]
    have hle : ∑ i, weights i * expectedQC qc (br i) ≤
        ∑ i, weights i * expectedQC qc (optQCPolicy qc q m) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (h_nonneg i)
    rw [← Finset.sum_mul, h_sum, one_mul] at hle
    exact hle

noncomputable def OPT_QC (qc : QCInstance V G) : ℚ :=
  expectedQC qc (optQCPolicy qc ∅ ∅)

theorem expectedQC_le_OPT_QC (qc : QCInstance V G) (π : RandQCPolicy G ∅ ∅) :
    expectedQC qc π ≤ OPT_QC qc :=
  expectedQC_le_optQCPolicy qc π

theorem exists_eq_OPT_QC (qc : QCInstance V G) :
    ∃ π : RandQCPolicy G ∅ ∅, expectedQC qc π = OPT_QC qc :=
  ⟨optQCPolicy qc ∅ ∅, rfl⟩

end OptQC

/-! ## Section 3: Stage 1 — Exact Embedding of Query-Commit into FE-285 (Theorem 2) -/

section Stage1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SGraph V} [DecidableRel G.Adj]

/-- An orientation choosing one primary end (`primary d = true`) for each undirected edge. -/
structure EdgeOrientation (G : SGraph V) where
  primary : G.Dart → Bool
  symm_primary : ∀ d : G.Dart, primary d.symm = !primary d

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma EdgeOrientation.primary_eq_of_edge_eq (ori : EdgeOrientation G) {d₁ d₂ : G.Dart}
    (he : d₁.edge = d₂.edge) (hp₁ : ori.primary d₁ = true) (hp₂ : ori.primary d₂ = true) :
    d₁ = d₂ := by
  rcases (SGraph.Dart.edge_eq_iff d₁ d₂).1 he with rfl | rfl
  · rfl
  · rw [ori.symm_primary] at hp₁
    simp [hp₂] at hp₁

lemma EdgeOrientation.exists_primary_dart (ori : EdgeOrientation G) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    ∃ d : G.Dart, d.edge = e ∧ ori.primary d = true := by
  rcases (G.mem_edgeFinset_iff).1 he with ⟨d, rfl⟩
  cases hp : ori.primary d
  · exact ⟨d.symm, d.symm_edge, by rw [ori.symm_primary, hp]; rfl⟩
  · exact ⟨d, rfl, hp⟩

noncomputable def EdgeOrientation.primaryDart (ori : EdgeOrientation G)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : G.Dart :=
  Classical.choose (ori.exists_primary_dart he)

lemma EdgeOrientation.primaryDart_spec (ori : EdgeOrientation G)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (ori.primaryDart he).edge = e ∧ ori.primary (ori.primaryDart he) = true :=
  Classical.choose_spec (ori.exists_primary_dart he)

/-- Condition (1) of Theorem 2: `η ∈ (0, 1)` satisfies `η W ≤ (1 - η) p_{e₁} w_{e₂}`
    for all pairs of edges `e₁, e₂`. -/
structure EmbedParam (qc : QCInstance V G) where
  η : ℚ
  hη_pos : 0 < η
  hη_lt_one : η < 1
  hη_bound : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset,
    η * (∑ f ∈ G.edgeFinset, qc.weight f) ≤ (1 - η) * qc.prob e₁ * qc.weight e₂

/-- The one-sided nonnegative Bernoulli FE-285 instance `I_η(G, p, w)` from Stage 1. -/
def embedInstance (qc : QCInstance V G) (ori : EdgeOrientation G) (ep : EmbedParam qc) :
    FEInstance V G where
  prize d :=
    if ori.primary d then
      have he : d.edge ∈ G.edgeFinset := G.mem_edgeFinset_iff.2 ⟨d, rfl⟩
      FinRatDist.twoPoint (qc.prob d.edge) (qc.weight d.edge)
        (le_of_lt (qc.prob_pos d.edge he))
        (qc.prob_le_one d.edge he)
        (ne_of_gt (qc.weight_pos d.edge he))
    else
      FinRatDist.dirac 0
  cost d :=
    if ori.primary d then
      qc.prob d.edge * qc.weight d.edge * (1 - ep.η)
    else
      0
  cost_nonneg d := by
    by_cases hp : ori.primary d = true
    · simp only [hp, ↓reduceIte]
      have he : d.edge ∈ G.edgeFinset := G.mem_edgeFinset_iff.2 ⟨d, rfl⟩
      have h1 : 0 ≤ qc.prob d.edge := le_of_lt (qc.prob_pos d.edge he)
      have h2 : 0 ≤ qc.weight d.edge := le_of_lt (qc.weight_pos d.edge he)
      have h3 : 0 ≤ 1 - ep.η := le_of_lt (sub_pos.2 ep.hη_lt_one)
      positivity
    · simp [hp]

/-- Primary edges inspected so far. -/
def inspectedPrimaryEdges (ori : EdgeOrientation G) (inspected : Finset G.Dart) :
    Finset (Sym2 V) :=
  (inspected.filter (fun d => ori.primary d = true)).image SGraph.Dart.edge

/-- Realized primary edges so far (primary dart inspected and observed prize equals `w_e`). -/
def realizedEdges (qc : QCInstance V G) (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) (obs : G.Dart → ℚ) : Finset (Sym2 V) :=
  (inspected.filter (fun d => ori.primary d = true ∧ obs d = qc.weight d.edge)).image SGraph.Dart.edge

/-- Valid observation invariant for `embedInstance`: every inspected secondary dart has prize `0`,
    and every inspected primary dart has prize `0` or `w_e`. -/
def ValidObs (qc : QCInstance V G) (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) (obs : G.Dart → ℚ) : Prop :=
  (∀ d ∈ inspected, ori.primary d = false → obs d = 0) ∧
  (∀ d ∈ inspected, ori.primary d = true → obs d = 0 ∨ obs d = qc.weight d.edge)

lemma validObs_empty (qc : QCInstance V G) (ori : EdgeOrientation G) (obs : G.Dart → ℚ) :
    ValidObs qc ori ∅ obs :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

lemma validObs_insert_secondary (qc : QCInstance V G) (ori : EdgeOrientation G)
    {inspected : Finset G.Dart} {obs : G.Dart → ℚ} (hv : ValidObs qc ori inspected obs)
    {d : G.Dart} (hp : ori.primary d = false) :
    ValidObs qc ori (insert d inspected) (Function.update obs d 0) := by
  constructor
  · intro d' hd' hp'
    by_cases h : d' = d
    · subst h; simp
    · simp only [Finset.mem_insert, h, false_or] at hd'
      simp [Function.update, h, hv.1 d' hd' hp']
  · intro d' hd' hp'
    by_cases h : d' = d
    · subst h; rw [hp] at hp'; cases hp'
    · simp only [Finset.mem_insert, h, false_or] at hd'
      simp [Function.update, h, hv.2 d' hd' hp']

lemma validObs_insert_primary_zero (qc : QCInstance V G) (ori : EdgeOrientation G)
    {inspected : Finset G.Dart} {obs : G.Dart → ℚ} (hv : ValidObs qc ori inspected obs)
    {d : G.Dart} (hp : ori.primary d = true) :
    ValidObs qc ori (insert d inspected) (Function.update obs d 0) := by
  constructor
  · intro d' hd' hp'
    by_cases h : d' = d
    · subst h; rw [hp] at hp'; cases hp'
    · simp only [Finset.mem_insert, h, false_or] at hd'
      simp [Function.update, h, hv.1 d' hd' hp']
  · intro d' hd' hp'
    by_cases h : d' = d
    · subst h; left; simp
    · simp only [Finset.mem_insert, h, false_or] at hd'
      simp [Function.update, h, hv.2 d' hd' hp']

lemma validObs_insert_primary_weight (qc : QCInstance V G) (ori : EdgeOrientation G)
    {inspected : Finset G.Dart} {obs : G.Dart → ℚ} (hv : ValidObs qc ori inspected obs)
    {d : G.Dart} (hp : ori.primary d = true) :
    ValidObs qc ori (insert d inspected) (Function.update obs d (qc.weight d.edge)) := by
  constructor
  · intro d' hd' hp'
    by_cases h : d' = d
    · subst h; rw [hp] at hp'; cases hp'
    · simp only [Finset.mem_insert, h, false_or] at hd'
      simp [Function.update, h, hv.1 d' hd' hp']
  · intro d' hd' hp'
    by_cases h : d' = d
    · subst h; right; simp
    · simp only [Finset.mem_insert, h, false_or] at hd'
      simp [Function.update, h, hv.2 d' hd' hp']

lemma realizedEdges_subset_inspectedPrimary (qc : QCInstance V G) (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) (obs : G.Dart → ℚ) :
    realizedEdges qc ori inspected obs ⊆ inspectedPrimaryEdges ori inspected := by
  intro e he
  simp only [realizedEdges, inspectedPrimaryEdges, Finset.mem_image, Finset.mem_filter] at he ⊢
  rcases he with ⟨d, ⟨hd, hp, _⟩, rfl⟩
  exact ⟨d, ⟨hd, hp⟩, rfl⟩

lemma inspectedPrimaryEdges_subset_edgeFinset (ori : EdgeOrientation G) (inspected : Finset G.Dart) :
    inspectedPrimaryEdges ori inspected ⊆ G.edgeFinset := by
  intro e he
  simp only [inspectedPrimaryEdges, Finset.mem_image, Finset.mem_filter] at he
  rcases he with ⟨d, _, rfl⟩
  exact G.mem_edgeFinset_iff.2 ⟨d, rfl⟩

lemma realizedEdges_subset_edgeFinset (qc : QCInstance V G) (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) (obs : G.Dart → ℚ) :
    realizedEdges qc ori inspected obs ⊆ G.edgeFinset :=
  Finset.Subset.trans (realizedEdges_subset_inspectedPrimary qc ori inspected obs)
    (inspectedPrimaryEdges_subset_edgeFinset ori inspected)

omit [Fintype V] [DecidableRel G.Adj] in
lemma edge_not_mem_inspectedPrimary_of_not_mem (ori : EdgeOrientation G)
    {inspected : Finset G.Dart} {d : G.Dart} (hu : d ∉ inspected) (hp : ori.primary d = true) :
    d.edge ∉ inspectedPrimaryEdges ori inspected := by
  intro hmem
  simp only [inspectedPrimaryEdges, Finset.mem_image, Finset.mem_filter] at hmem
  rcases hmem with ⟨d', ⟨hd', hp'⟩, heq⟩
  have hdd : d' = d := ori.primary_eq_of_edge_eq heq hp' hp
  subst hdd
  exact hu hd'

omit [Fintype V] [DecidableRel G.Adj] in
lemma inspectedPrimaryEdges_insert_secondary (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) {d : G.Dart} (hp : ori.primary d = false) :
    inspectedPrimaryEdges ori (insert d inspected) = inspectedPrimaryEdges ori inspected := by
  ext e
  simp only [inspectedPrimaryEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨d', ⟨rfl | hd', hp'⟩, rfl⟩
    · rw [hp] at hp'; cases hp'
    · exact ⟨d', ⟨hd', hp'⟩, rfl⟩
  · rintro ⟨d', ⟨hd', hp'⟩, rfl⟩
    exact ⟨d', ⟨Or.inr hd', hp'⟩, rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma inspectedPrimaryEdges_insert_primary (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) {d : G.Dart} (hp : ori.primary d = true) :
    inspectedPrimaryEdges ori (insert d inspected) =
      insert d.edge (inspectedPrimaryEdges ori inspected) := by
  ext e
  simp only [inspectedPrimaryEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨d', ⟨rfl | hd', hp'⟩, rfl⟩
    · left; rfl
    · right; exact ⟨d', ⟨hd', hp'⟩, rfl⟩
  · rintro (rfl | ⟨d', ⟨hd', hp'⟩, rfl⟩)
    · exact ⟨d, ⟨Or.inl rfl, hp⟩, rfl⟩
    · exact ⟨d', ⟨Or.inr hd', hp'⟩, rfl⟩

lemma realizedEdges_insert_secondary (qc : QCInstance V G) (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) (obs : G.Dart → ℚ) {d : G.Dart} (hp : ori.primary d = false) :
    realizedEdges qc ori (insert d inspected) (Function.update obs d 0) =
      realizedEdges qc ori inspected obs := by
  ext e
  simp only [realizedEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨d', ⟨rfl | hd', hp', ho'⟩, rfl⟩
    · rw [hp] at hp'; cases hp'
    · have hne : d' ≠ d := fun h => by subst h; rw [hp] at hp'; cases hp'
      rw [Function.update_of_ne hne] at ho'
      exact ⟨d', ⟨hd', hp', ho'⟩, rfl⟩
  · rintro ⟨d', ⟨hd', hp', ho'⟩, rfl⟩
    have hne : d' ≠ d := fun h => by subst h; rw [hp] at hp'; cases hp'
    exact ⟨d', ⟨Or.inr hd', hp', by rwa [Function.update_of_ne hne]⟩, rfl⟩

lemma realizedEdges_insert_primary_zero (qc : QCInstance V G) (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) (obs : G.Dart → ℚ)
    {d : G.Dart} (hu : d ∉ inspected) (hp : ori.primary d = true) :
    realizedEdges qc ori (insert d inspected) (Function.update obs d 0) =
      realizedEdges qc ori inspected obs := by
  ext e
  simp only [realizedEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨d', ⟨rfl | hd', hp', ho'⟩, rfl⟩
    · simp only [Function.update_self] at ho'
      have hw : 0 < qc.weight d'.edge := qc.weight_pos d'.edge (G.mem_edgeFinset_iff.2 ⟨d', rfl⟩)
      linarith
    · have hne : d' ≠ d := fun h => hu (h ▸ hd')
      rw [Function.update_of_ne hne] at ho'
      exact ⟨d', ⟨hd', hp', ho'⟩, rfl⟩
  · rintro ⟨d', ⟨hd', hp', ho'⟩, rfl⟩
    have hne : d' ≠ d := fun h => hu (h ▸ hd')
    exact ⟨d', ⟨Or.inr hd', hp', by rwa [Function.update_of_ne hne]⟩, rfl⟩

lemma realizedEdges_insert_primary_weight (qc : QCInstance V G) (ori : EdgeOrientation G)
    (inspected : Finset G.Dart) (obs : G.Dart → ℚ)
    {d : G.Dart} (hu : d ∉ inspected) (hp : ori.primary d = true) :
    realizedEdges qc ori (insert d inspected) (Function.update obs d (qc.weight d.edge)) =
      insert d.edge (realizedEdges qc ori inspected obs) := by
  ext e
  simp only [realizedEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨d', ⟨rfl | hd', hp', ho'⟩, rfl⟩
    · left; rfl
    · have hne : d' ≠ d := fun h => hu (h ▸ hd')
      rw [Function.update_of_ne hne] at ho'
      right; exact ⟨d', ⟨hd', hp', ho'⟩, rfl⟩
  · rintro (rfl | ⟨d', ⟨hd', hp', ho'⟩, rfl⟩)
    · exact ⟨d, ⟨Or.inl rfl, hp, by simp⟩, rfl⟩
    · have hne : d' ≠ d := fun h => hu (h ▸ hd')
      exact ⟨d', ⟨Or.inr hd', hp', by rwa [Function.update_of_ne hne]⟩, rfl⟩

/-- At any `stop M` node under `ValidObs`, the sum of edge-end prizes over `M` equals
    the weight of edges in `M ∩ realizedEdges`. -/
lemma stop_payoff_eq_realized_inter (qc : QCInstance V G) (ori : EdgeOrientation G)
    {inspected : Finset G.Dart} {obs : G.Dart → ℚ} (hv : ValidObs qc ori inspected obs)
    {M : Finset (Sym2 V)} (hsub : M ⊆ G.edgeFinset)
    (h_insp : ∀ e ∈ M, ∀ d : G.Dart, d.edge = e → d ∈ inspected) :
    (∑ e ∈ M, ∑ d ∈ G.edgeDarts e, obs d) =
      ∑ e ∈ M ∩ realizedEdges qc ori inspected obs, qc.weight e := by
  have h1 : ∀ e ∈ M,
      (∑ d ∈ G.edgeDarts e, obs d) =
        if e ∈ realizedEdges qc ori inspected obs then qc.weight e else 0 := by
    intro e he
    obtain ⟨d, hde, hdp⟩ := ori.exists_primary_dart (hsub he)
    rw [← hde, G.edgeDarts_eq_pair d, Finset.sum_pair d.symm_ne.symm]
    have hd_in : d ∈ inspected := h_insp e he d hde
    have hds_in : d.symm ∈ inspected := h_insp e he d.symm (d.symm_edge.trans hde)
    have hds_p : ori.primary d.symm = false := by rw [ori.symm_primary, hdp]; rfl
    have hds_obs : obs d.symm = 0 := hv.1 d.symm hds_in hds_p
    rw [hds_obs, add_zero]
    rcases hv.2 d hd_in hdp with h0 | hw
    · rw [h0]
      have hnot : d.edge ∉ realizedEdges qc ori inspected obs := by
        intro hm
        simp only [realizedEdges, Finset.mem_image, Finset.mem_filter] at hm
        rcases hm with ⟨d', ⟨_, hp', ho'⟩, heq⟩
        have hdd : d' = d := ori.primary_eq_of_edge_eq heq hp' hdp
        rw [hdd] at ho'
        have hwpos : 0 < qc.weight d.edge := qc.weight_pos d.edge (hde ▸ hsub he)
        linarith
      simp [hnot]
    · rw [hw]
      have hmem : d.edge ∈ realizedEdges qc ori inspected obs := by
        simp only [realizedEdges, Finset.mem_image, Finset.mem_filter]
        exact ⟨d, ⟨hd_in, hdp, hw⟩, rfl⟩
      simp [hmem]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-! #### Theorem 2(1): Exact Simulation of Any QC Policy in `embedInstance` -/

/-- Convert any QC policy `π_qc` into a feasible FE-285 policy on `embedInstance`. -/
noncomputable def qcToFE (qc : QCInstance V G) (ori : EdgeOrientation G) (ep : EmbedParam qc) :
    ∀ {q m : Finset (Sym2 V)} {inspected : Finset G.Dart},
      RandQCPolicy G q m →
      m ⊆ G.edgeFinset →
      IsMatching m →
      (∀ d ∈ inspected, d.edge ∈ q) →
      (∀ e ∈ m, ∀ d : G.Dart, d.edge = e → d ∈ inspected) →
      RandFEPolicy (embedInstance qc ori ep) inspected
  | _, m, _, .stop, hm_sub, hm_match, _, hm_insp =>
      .stop m hm_sub hm_match hm_insp
  | q, m, inspected, .query e he h_unq h_free onT onF, hm_sub, hm_match, h_inv, hm_insp =>
      let d₁ := ori.primaryDart he
      have hd₁_spec : d₁.edge = e ∧ ori.primary d₁ = true := ori.primaryDart_spec he
      have hd₁_un : d₁ ∉ inspected := fun h => h_unq (hd₁_spec.1 ▸ h_inv d₁ h)
      have hd₂_un : d₁.symm ∉ insert d₁ inspected := by
        intro h
        simp only [Finset.mem_insert] at h
        rcases h with h1 | h2
        · exact d₁.symm_ne h1
        · have hmem := h_inv d₁.symm h2
          rw [d₁.symm_edge, hd₁_spec.1] at hmem
          exact h_unq hmem
      .inspect d₁ hd₁_un (fun x =>
        if x = qc.weight e then
          .inspect d₁.symm hd₂_un (fun _ =>
            qcToFE qc ori ep onT
              (Finset.insert_subset he hm_sub)
              (isMatching_insert hm_match h_free)
              (by
                intro d hd
                simp only [Finset.mem_insert] at hd ⊢
                rcases hd with rfl | rfl | hd
                · left; exact d₁.symm_edge.trans hd₁_spec.1
                · left; exact hd₁_spec.1
                · right; exact h_inv d hd)
              (by
                intro f hf d hde
                simp only [Finset.mem_insert] at hf ⊢
                rcases hf with rfl | hf
                · rcases (SGraph.Dart.edge_eq_iff d d₁).1 (hde.trans hd₁_spec.1.symm) with rfl | rfl
                  · right; left; rfl
                  · left; rfl
                · right; right; exact hm_insp f hf d hde))
        else
          qcToFE qc ori ep onF
            hm_sub hm_match
            (by
              intro d hd
              simp only [Finset.mem_insert] at hd ⊢
              rcases hd with rfl | hd
              · left; exact hd₁_spec.1
              · right; exact h_inv d hd)
            (by
              intro f hf d hde
              exact Finset.mem_insert_of_mem (hm_insp f hf d hde)))
  | _, _, _, .rand weights h_nonneg h_sum br, hm_sub, hm_match, h_inv, hm_insp =>
      .rand weights h_nonneg h_sum (fun i =>
        qcToFE qc ori ep (br i) hm_sub hm_match h_inv hm_insp)

private lemma expectedPayoff_qcToFE_aux (qc : QCInstance V G) (ori : EdgeOrientation G)
    (ep : EmbedParam qc) :
    ∀ {q m : Finset (Sym2 V)} {inspected : Finset G.Dart}
      (π : RandQCPolicy G q m)
      (hm_sub : m ⊆ G.edgeFinset) (hm_match : IsMatching m)
      (h_inv : ∀ d ∈ inspected, d.edge ∈ q)
      (hm_insp : ∀ e ∈ m, ∀ d : G.Dart, d.edge = e → d ∈ inspected)
      (obs : G.Dart → ℚ),
      ValidObs qc ori inspected obs →
      realizedEdges qc ori inspected obs = m →
      expectedPayoff (embedInstance qc ori ep) obs
        (qcToFE qc ori ep π hm_sub hm_match h_inv hm_insp) =
        (∑ e ∈ m, qc.weight e) + ep.η * expectedQCGain qc π := by
  intro q m inspected π
  induction π generalizing inspected with
  | @stop q m =>
    intro hm_sub hm_match _ hm_insp obs hv hreal
    simp only [qcToFE, expectedPayoff, expectedQCGain, mul_zero, add_zero]
    rw [stop_payoff_eq_realized_inter qc ori hv hm_sub hm_insp, hreal, Finset.inter_self]
  | @query q m e he h_unq h_free onT onF ihT ihF =>
    intro hm_sub hm_match h_inv hm_insp obs hv hreal
    simp only [qcToFE, expectedPayoff]
    set d₁ := ori.primaryDart he
    have hd₁_spec : d₁.edge = e ∧ ori.primary d₁ = true := ori.primaryDart_spec he
    have hd₁_un : d₁ ∉ inspected := fun h => h_unq (hd₁_spec.1 ▸ h_inv d₁ h)
    have hd₂_p : ori.primary d₁.symm = false := by rw [ori.symm_primary, hd₁_spec.2]; rfl
    have hprize1 : (embedInstance qc ori ep).prize d₁ =
        FinRatDist.twoPoint (qc.prob d₁.edge) (qc.weight d₁.edge)
          (le_of_lt (qc.prob_pos d₁.edge (G.mem_edgeFinset_iff.2 ⟨d₁, rfl⟩)))
          (qc.prob_le_one d₁.edge (G.mem_edgeFinset_iff.2 ⟨d₁, rfl⟩))
          (ne_of_gt (qc.weight_pos d₁.edge (G.mem_edgeFinset_iff.2 ⟨d₁, rfl⟩))) := by
      simp [embedInstance, hd₁_spec.2]
    have hcost1 : (embedInstance qc ori ep).cost d₁ =
        qc.prob e * qc.weight e * (1 - ep.η) := by
      simp [embedInstance, hd₁_spec.2, hd₁_spec.1]
    rw [hprize1, hcost1, FinRatDist.sum_mul_twoPoint]
    simp only [hd₁_spec.1]
    have hw_ne : qc.weight e ≠ 0 := ne_of_gt (qc.weight_pos e he)
    simp only [↓reduceIte, hw_ne.symm]
    -- Simplify both branches directly
    have hd₂_p' : ori.primary (ori.primaryDart he).symm = false := hd₂_p
    have hprize2 : (embedInstance qc ori ep).prize (ori.primaryDart he).symm = FinRatDist.dirac 0 := by
      simp [embedInstance, hd₂_p']
    have hcost2 : (embedInstance qc ori ep).cost (ori.primaryDart he).symm = 0 := by
      simp [embedInstance, hd₂_p']
    simp only [expectedPayoff, hprize2, hcost2, FinRatDist.sum_mul_dirac, sub_zero]
    have hv1W : ValidObs qc ori (insert d₁ inspected) (Function.update obs d₁ (qc.weight e)) := by
      rw [← hd₁_spec.1]
      exact validObs_insert_primary_weight qc ori hv hd₁_spec.2
    have hv2W : ValidObs qc ori (insert d₁.symm (insert d₁ inspected))
        (Function.update (Function.update obs d₁ (qc.weight e)) d₁.symm 0) :=
      validObs_insert_secondary qc ori hv1W hd₂_p
    have hreal2W : realizedEdges qc ori (insert d₁.symm (insert d₁ inspected))
        (Function.update (Function.update obs d₁ (qc.weight e)) d₁.symm 0) = insert e m := by
      rw [realizedEdges_insert_secondary qc ori _ _ hd₂_p]
      rw [← hd₁_spec.1, realizedEdges_insert_primary_weight qc ori inspected obs hd₁_un hd₁_spec.2,
          hd₁_spec.1, hreal]
    have hv1F : ValidObs qc ori (insert d₁ inspected) (Function.update obs d₁ 0) :=
      validObs_insert_primary_zero qc ori hv hd₁_spec.2
    have hreal1F : realizedEdges qc ori (insert d₁ inspected) (Function.update obs d₁ 0) = m := by
      rw [realizedEdges_insert_primary_zero qc ori inspected obs hd₁_un hd₁_spec.2, hreal]
    rw [ihT _ _ _ _ _ hv2W hreal2W, ihF _ _ _ _ _ hv1F hreal1F]
    have hem : e ∉ m := by
      intro hmem
      rw [← hreal] at hmem
      have hmem2 := realizedEdges_subset_inspectedPrimary qc ori inspected obs hmem
      simp only [inspectedPrimaryEdges, Finset.mem_image, Finset.mem_filter] at hmem2
      rcases hmem2 with ⟨d', ⟨hd', _⟩, hde'⟩
      exact h_unq (hde' ▸ h_inv d' hd')
    rw [Finset.sum_insert hem]
    simp only [expectedQCGain]
    ring
  | @rand q m k weights h_nonneg h_sum br ih =>
    intro hm_sub hm_match h_inv hm_insp obs hv hreal
    simp only [qcToFE, expectedPayoff, expectedQCGain]
    have hbr : ∀ i, expectedPayoff (embedInstance qc ori ep) obs
        (qcToFE qc ori ep (br i) hm_sub hm_match h_inv hm_insp) =
        (∑ e ∈ m, qc.weight e) + ep.η * expectedQCGain qc (br i) :=
      fun i => ih i hm_sub hm_match h_inv hm_insp obs hv hreal
    simp_rw [hbr, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_sum, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- **Theorem 2(1):** Every QC policy `π_qc` embeds into `embedInstance` with exact expected payoff
    `η * expectedQC qc π_qc`. -/
theorem expectedPayoff_qcToFE (qc : QCInstance V G) (ori : EdgeOrientation G) (ep : EmbedParam qc)
    (π : RandQCPolicy G ∅ ∅) :
    expectedPayoff (embedInstance qc ori ep) (fun _ => 0)
      (qcToFE qc ori ep π (Finset.empty_subset _) isMatching_empty
        (fun d hd => (Finset.notMem_empty d hd).elim)
        (fun e he => (Finset.notMem_empty e he).elim)) =
      ep.η * expectedQC qc π := by
  have hreal0 : realizedEdges qc ori ∅ (fun _ => 0) = ∅ := by
    ext e; simp [realizedEdges]
  have h := expectedPayoff_qcToFE_aux qc ori ep π (Finset.empty_subset _) isMatching_empty
    (fun d hd => (Finset.notMem_empty d hd).elim)
    (fun e he => (Finset.notMem_empty e he).elim)
    (fun _ => 0) (validObs_empty qc ori _) hreal0
  rw [expectedQC_root_eq_gain]
  rw [Finset.sum_empty, zero_add] at h
  exact h

/-! #### Theorem 2(2): Online Conversion of Any FE-285 Policy to a QC Policy -/

/-- Post-conflict martingale upper bound: for any FE-285 subtree starting from `(inspected, obs)`
    and any `c ≥ 0` such that every matching inside any extension `A' ⊇ A` leaves at least `c`
    unmatched weight, the expected payoff is bounded by `(1 - η) * S_A + η * W - (1 - η) * c`. -/
private lemma postConflict_bound (qc : QCInstance V G) (ori : EdgeOrientation G)
    (ep : EmbedParam qc) :
    ∀ {inspected : Finset G.Dart} (obs : G.Dart → ℚ)
      (π : RandFEPolicy (embedInstance qc ori ep) inspected),
      ValidObs qc ori inspected obs →
      ∀ (c : ℚ),
      (∀ A' : Finset (Sym2 V),
        realizedEdges qc ori inspected obs ⊆ A' → A' ⊆ G.edgeFinset →
        ∀ M : Finset (Sym2 V), M ⊆ A' → IsMatching M →
          (∑ e ∈ M, qc.weight e) + c ≤ ∑ e ∈ A', qc.weight e) →
      expectedPayoff (embedInstance qc ori ep) obs π ≤
        (1 - ep.η) * (∑ e ∈ realizedEdges qc ori inspected obs, qc.weight e) +
        ep.η * (∑ f ∈ G.edgeFinset, qc.weight f) - (1 - ep.η) * c := by
  intro inspected obs π
  induction π generalizing obs with
  | @stop inspected M hsub hm hi =>
    intro hv c hc
    simp only [expectedPayoff]
    rw [stop_payoff_eq_realized_inter qc ori hv hsub hi]
    set A := realizedEdges qc ori inspected obs
    set Mplus := M ∩ A
    have hMplus_sub_A : Mplus ⊆ A := Finset.inter_subset_right
    have hMplus_sub_E : Mplus ⊆ G.edgeFinset :=
      Finset.Subset.trans Finset.inter_subset_left hsub
    have hMplus_match : IsMatching Mplus := isMatching_subset Finset.inter_subset_left hm
    have h1 : (∑ e ∈ Mplus, qc.weight e) + c ≤ ∑ e ∈ A, qc.weight e :=
      hc A (Finset.Subset.refl A) (realizedEdges_subset_edgeFinset qc ori inspected obs)
        Mplus hMplus_sub_A hMplus_match
    have h2 : ∑ e ∈ Mplus, qc.weight e ≤ ∑ f ∈ G.edgeFinset, qc.weight f :=
      Finset.sum_le_sum_of_subset_of_nonneg hMplus_sub_E
        (fun f hf _ => le_of_lt (qc.weight_pos f hf))
    have hη0 : 0 ≤ ep.η := le_of_lt ep.hη_pos
    have hη1 : 0 ≤ 1 - ep.η := le_of_lt (sub_pos.2 ep.hη_lt_one)
    nlinarith
  | @inspect inspected d h_uninsp next ih =>
    intro hv c hc
    simp only [expectedPayoff]
    cases hp : ori.primary d
    · -- Secondary dart: deterministic 0, cost 0
      have hprize : (embedInstance qc ori ep).prize d = FinRatDist.dirac 0 := by
        simp [embedInstance, hp]
      have hcost : (embedInstance qc ori ep).cost d = 0 := by
        simp [embedInstance, hp]
      rw [hprize, hcost, FinRatDist.sum_mul_dirac, sub_zero]
      have hv' := validObs_insert_secondary qc ori hv hp
      have hreal' := realizedEdges_insert_secondary qc ori inspected obs hp
      have hc' : ∀ A', realizedEdges qc ori (insert d inspected) (Function.update obs d 0) ⊆ A' →
          A' ⊆ G.edgeFinset → ∀ M, M ⊆ A' → IsMatching M →
          (∑ e ∈ M, qc.weight e) + c ≤ ∑ e ∈ A', qc.weight e := by
        rw [hreal']; exact hc
      have hres := ih 0 (Function.update obs d 0) hv' c hc'
      rwa [hreal'] at hres
    · -- Primary dart: Bernoulli(p_e) on {0, w_e}, cost p_e * w_e * (1 - η)
      have he : d.edge ∈ G.edgeFinset := G.mem_edgeFinset_iff.2 ⟨d, rfl⟩
      have hprize : (embedInstance qc ori ep).prize d =
          FinRatDist.twoPoint (qc.prob d.edge) (qc.weight d.edge)
            (le_of_lt (qc.prob_pos d.edge he))
            (qc.prob_le_one d.edge he)
            (ne_of_gt (qc.weight_pos d.edge he)) := by
        simp [embedInstance, hp]
      have hcost : (embedInstance qc ori ep).cost d =
          qc.prob d.edge * qc.weight d.edge * (1 - ep.η) := by
        simp [embedInstance, hp]
      rw [hprize, hcost, FinRatDist.sum_mul_twoPoint]
      have hnotA : d.edge ∉ realizedEdges qc ori inspected obs := fun hm =>
        edge_not_mem_inspectedPrimary_of_not_mem ori h_uninsp hp
          (realizedEdges_subset_inspectedPrimary qc ori inspected obs hm)
      -- Branch x = w_e
      have hvW := validObs_insert_primary_weight qc ori hv hp
      have hrealW := realizedEdges_insert_primary_weight qc ori inspected obs h_uninsp hp
      have hcW : ∀ A', realizedEdges qc ori (insert d inspected)
          (Function.update obs d (qc.weight d.edge)) ⊆ A' →
          A' ⊆ G.edgeFinset → ∀ M, M ⊆ A' → IsMatching M →
          (∑ e ∈ M, qc.weight e) + c ≤ ∑ e ∈ A', qc.weight e := by
        intro A' hsubA' hsubE M hM hMm
        rw [hrealW] at hsubA'
        exact hc A' (Finset.Subset.trans (Finset.subset_insert _ _) hsubA') hsubE M hM hMm
      have hW := ih (qc.weight d.edge) (Function.update obs d (qc.weight d.edge)) hvW c hcW
      rw [hrealW, Finset.sum_insert hnotA] at hW
      -- Branch x = 0
      have hv0 := validObs_insert_primary_zero qc ori hv hp
      have hreal0 := realizedEdges_insert_primary_zero qc ori inspected obs h_uninsp hp
      have hc0 : ∀ A', realizedEdges qc ori (insert d inspected) (Function.update obs d 0) ⊆ A' →
          A' ⊆ G.edgeFinset → ∀ M, M ⊆ A' → IsMatching M →
          (∑ e ∈ M, qc.weight e) + c ≤ ∑ e ∈ A', qc.weight e := by
        rw [hreal0]; exact hc
      have h0 := ih 0 (Function.update obs d 0) hv0 c hc0
      rw [hreal0] at h0
      have hp0 : 0 ≤ qc.prob d.edge := le_of_lt (qc.prob_pos d.edge he)
      have hp1 : 0 ≤ 1 - qc.prob d.edge := sub_nonneg.2 (qc.prob_le_one d.edge he)
      nlinarith
  | @rand inspected k weights h_nonneg h_sum br ih =>
    intro hv c hc
    simp only [expectedPayoff]
    have hle : ∑ i, weights i * expectedPayoff (embedInstance qc ori ep) obs (br i) ≤
        ∑ i, weights i *
          ((1 - ep.η) * (∑ e ∈ realizedEdges qc ori inspected obs, qc.weight e) +
           ep.η * (∑ f ∈ G.edgeFinset, qc.weight f) - (1 - ep.η) * c) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i obs hv c hc) (h_nonneg i)
    rw [← Finset.sum_mul, h_sum, one_mul] at hle
    exact hle

/-- Online conversion of any (possibly randomized) FE-285 policy on `embedInstance`
    to a feasible QC policy on `(G, p, w)` (stops immediately on first conflict). -/
def feToQC (qc : QCInstance V G) (ori : EdgeOrientation G) (ep : EmbedParam qc) :
    ∀ {inspected : Finset G.Dart} (obs : G.Dart → ℚ),
      RandFEPolicy (embedInstance qc ori ep) inspected →
      RandQCPolicy G (inspectedPrimaryEdges ori inspected)
        (realizedEdges qc ori inspected obs)
  | _, _, .stop _ _ _ _ => .stop
  | inspected, obs, .inspect d h_uninsp next =>
      if hp : ori.primary d = true then
        if h_free : edgeDisjointFrom d.edge (realizedEdges qc ori inspected obs) then
          have he : d.edge ∈ G.edgeFinset := G.mem_edgeFinset_iff.2 ⟨d, rfl⟩
          have h_unq : d.edge ∉ inspectedPrimaryEdges ori inspected :=
            edge_not_mem_inspectedPrimary_of_not_mem ori h_uninsp hp
          have hq_eq : inspectedPrimaryEdges ori (insert d inspected) =
              insert d.edge (inspectedPrimaryEdges ori inspected) :=
            inspectedPrimaryEdges_insert_primary ori inspected hp
          have hT_eq : realizedEdges qc ori (insert d inspected)
              (Function.update obs d (qc.weight d.edge)) =
              insert d.edge (realizedEdges qc ori inspected obs) :=
            realizedEdges_insert_primary_weight qc ori inspected obs h_uninsp hp
          have hF_eq : realizedEdges qc ori (insert d inspected)
              (Function.update obs d 0) =
              realizedEdges qc ori inspected obs :=
            realizedEdges_insert_primary_zero qc ori inspected obs h_uninsp hp
          .query d.edge he h_unq h_free
            (RandQCPolicy.cast hq_eq hT_eq
              (feToQC qc ori ep (Function.update obs d (qc.weight d.edge)) (next (qc.weight d.edge))))
            (RandQCPolicy.cast hq_eq hF_eq
              (feToQC qc ori ep (Function.update obs d 0) (next 0)))
        else
          .stop
      else
        have hpf : ori.primary d = false := Bool.eq_false_iff.2 hp
        have hq_eq : inspectedPrimaryEdges ori (insert d inspected) =
            inspectedPrimaryEdges ori inspected :=
          inspectedPrimaryEdges_insert_secondary ori inspected hpf
        have hr_eq : realizedEdges qc ori (insert d inspected) (Function.update obs d 0) =
            realizedEdges qc ori inspected obs :=
          realizedEdges_insert_secondary qc ori inspected obs hpf
        RandQCPolicy.cast hq_eq hr_eq (feToQC qc ori ep (Function.update obs d 0) (next 0))
  | _, obs, .rand weights h_nonneg h_sum br =>
      .rand weights h_nonneg h_sum (fun i => feToQC qc ori ep obs (br i))

private lemma expectedQCGain_cast {q₁ q₂ m₁ m₂ : Finset (Sym2 V)}
    (qc : QCInstance V G) (hq : q₁ = q₂) (hm : m₁ = m₂) (π : RandQCPolicy G q₁ m₁) :
    expectedQCGain qc (RandQCPolicy.cast hq hm π) = expectedQCGain qc π := by
  subst hq; subst hm; rfl

private lemma expectedPayoff_le_feToQC_aux (qc : QCInstance V G) (ori : EdgeOrientation G)
    (ep : EmbedParam qc) :
    ∀ {inspected : Finset G.Dart} (obs : G.Dart → ℚ)
      (π : RandFEPolicy (embedInstance qc ori ep) inspected),
      ValidObs qc ori inspected obs →
      expectedPayoff (embedInstance qc ori ep) obs π ≤
        (∑ e ∈ realizedEdges qc ori inspected obs, qc.weight e) +
        ep.η * expectedQCGain qc (feToQC qc ori ep obs π) := by
  intro inspected obs π
  induction π generalizing obs with
  | @stop inspected M hsub hm hi =>
    intro hv
    simp only [feToQC, expectedPayoff, expectedQCGain, mul_zero, add_zero]
    rw [stop_payoff_eq_realized_inter qc ori hv hsub hi]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
    intro e he _
    exact le_of_lt (qc.weight_pos e (realizedEdges_subset_edgeFinset qc ori inspected obs he))
  | @inspect inspected d h_uninsp next ih =>
    intro hv
    by_cases hp : ori.primary d = true
    · have he : d.edge ∈ G.edgeFinset := G.mem_edgeFinset_iff.2 ⟨d, rfl⟩
      have hprize : (embedInstance qc ori ep).prize d =
          FinRatDist.twoPoint (qc.prob d.edge) (qc.weight d.edge)
            (le_of_lt (qc.prob_pos d.edge he))
            (qc.prob_le_one d.edge he)
            (ne_of_gt (qc.weight_pos d.edge he)) := by
        simp [embedInstance, hp]
      have hcost : (embedInstance qc ori ep).cost d =
          qc.prob d.edge * qc.weight d.edge * (1 - ep.η) := by
        simp [embedInstance, hp]
      have hnotA : d.edge ∉ realizedEdges qc ori inspected obs := fun hm =>
        edge_not_mem_inspectedPrimary_of_not_mem ori h_uninsp hp
          (realizedEdges_subset_inspectedPrimary qc ori inspected obs hm)
      have hvW := validObs_insert_primary_weight qc ori hv hp
      have hrealW := realizedEdges_insert_primary_weight qc ori inspected obs h_uninsp hp
      have hv0 := validObs_insert_primary_zero qc ori hv hp
      have hreal0 := realizedEdges_insert_primary_zero qc ori inspected obs h_uninsp hp
      have hp0 : 0 ≤ qc.prob d.edge := le_of_lt (qc.prob_pos d.edge he)
      have hp1 : 0 ≤ 1 - qc.prob d.edge := sub_nonneg.2 (qc.prob_le_one d.edge he)
      by_cases h_free : edgeDisjointFrom d.edge (realizedEdges qc ori inspected obs)
      · -- Non-conflicting primary inspection: query in QC
        simp only [feToQC, hp, h_free, ↓reduceDIte, expectedPayoff, expectedQCGain]
        rw [hprize, hcost, FinRatDist.sum_mul_twoPoint]
        rw [expectedQCGain_cast, expectedQCGain_cast]
        have hW := ih (qc.weight d.edge) (Function.update obs d (qc.weight d.edge)) hvW
        have hsumW :
            (∑ e ∈ realizedEdges qc ori (insert d inspected)
              (Function.update obs d (qc.weight d.edge)), qc.weight e) =
            qc.weight d.edge + ∑ e ∈ realizedEdges qc ori inspected obs, qc.weight e := by
          rw [hrealW, Finset.sum_insert hnotA]
        have h0 := ih 0 (Function.update obs d 0) hv0
        have hsum0 :
            (∑ e ∈ realizedEdges qc ori (insert d inspected) (Function.update obs d 0), qc.weight e) =
            ∑ e ∈ realizedEdges qc ori inspected obs, qc.weight e := by
          rw [hreal0]
        nlinarith
      · -- Conflicting primary inspection: stopping time τ triggered!
        simp only [feToQC, hp, h_free, ↓reduceDIte, expectedPayoff, expectedQCGain, mul_zero, add_zero]
        rw [hprize, hcost, FinRatDist.sum_mul_twoPoint]
        -- Extract conflicting edge e' ∈ A sharing a vertex with d.edge
        unfold edgeDisjointFrom edgeDisjoint at h_free
        push Not at h_free
        rcases h_free with ⟨e', he'A, v, hvd, hve'⟩
        have he'E : e' ∈ G.edgeFinset := realizedEdges_subset_edgeFinset qc ori inspected obs he'A
        have hne_ee' : d.edge ≠ e' := fun h => hnotA (h ▸ he'A)
        -- Apply postConflict_bound on W-branch with c = min (w d.edge) (w e')
        have hcW : ∀ A', realizedEdges qc ori (insert d inspected)
            (Function.update obs d (qc.weight d.edge)) ⊆ A' →
            A' ⊆ G.edgeFinset → ∀ M, M ⊆ A' → IsMatching M →
            (∑ f ∈ M, qc.weight f) + min (qc.weight d.edge) (qc.weight e') ≤ ∑ f ∈ A', qc.weight f := by
          intro A' hsubA' hsubE M hM hMm
          rw [hrealW] at hsubA'
          have hdA' : d.edge ∈ A' := hsubA' (Finset.mem_insert_self _ _)
          have he'A' : e' ∈ A' := hsubA' (Finset.mem_insert_of_mem he'A)
          have hnotboth : ¬ (d.edge ∈ M ∧ e' ∈ M) := by
            rintro ⟨hdM, he'M⟩
            exact hMm d.edge hdM e' he'M hne_ee' v hvd hve'
          by_cases hdM : d.edge ∈ M
          · have he'notM : e' ∉ M := fun h => hnotboth ⟨hdM, h⟩
            have hsub' : insert e' M ⊆ A' := Finset.insert_subset he'A' hM
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub'
              (fun f hf _ => le_of_lt (qc.weight_pos f (hsubE hf)))
            rw [Finset.sum_insert he'notM] at hle
            have hmin : min (qc.weight d.edge) (qc.weight e') ≤ qc.weight e' := min_le_right _ _
            linarith
          · have hsub' : insert d.edge M ⊆ A' := Finset.insert_subset hdA' hM
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub'
              (fun f hf _ => le_of_lt (qc.weight_pos f (hsubE hf)))
            rw [Finset.sum_insert hdM] at hle
            have hmin : min (qc.weight d.edge) (qc.weight e') ≤ qc.weight d.edge := min_le_left _ _
            linarith
        have hW := postConflict_bound qc ori ep (Function.update obs d (qc.weight d.edge))
          (next (qc.weight d.edge)) hvW (min (qc.weight d.edge) (qc.weight e')) hcW
        rw [hrealW, Finset.sum_insert hnotA] at hW
        -- Apply postConflict_bound on 0-branch with c = 0
        have hc0 : ∀ A', realizedEdges qc ori (insert d inspected)
            (Function.update obs d 0) ⊆ A' →
            A' ⊆ G.edgeFinset → ∀ M, M ⊆ A' → IsMatching M →
            (∑ f ∈ M, qc.weight f) + 0 ≤ ∑ f ∈ A', qc.weight f := by
          intro A' _ hsubE M hM _
          rw [add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg hM
            (fun f hf _ => le_of_lt (qc.weight_pos f (hsubE hf)))
        have h0 := postConflict_bound qc ori ep (Function.update obs d 0) (next 0) hv0 0 hc0
        rw [hreal0, mul_zero, sub_zero] at h0
        -- Combine using ep.hη_bound
        have hbound1 := ep.hη_bound d.edge he d.edge he
        have hbound2 := ep.hη_bound d.edge he e' he'E
        have hη1 : 0 ≤ 1 - ep.η := le_of_lt (sub_pos.2 ep.hη_lt_one)
        have hbound_min : ep.η * (∑ f ∈ G.edgeFinset, qc.weight f) ≤
            (1 - ep.η) * qc.prob d.edge * min (qc.weight d.edge) (qc.weight e') := by
          rw [mul_min_of_nonneg _ _ (mul_nonneg hη1 hp0)]
          exact le_min hbound1 hbound2
        have hSA_nonneg : 0 ≤ ∑ f ∈ realizedEdges qc ori inspected obs, qc.weight f :=
          Finset.sum_nonneg fun f hf =>
            le_of_lt (qc.weight_pos f (realizedEdges_subset_edgeFinset qc ori inspected obs hf))
        have hη0 : 0 ≤ ep.η := le_of_lt ep.hη_pos
        nlinarith
    · -- Secondary dart: deterministic 0, cost 0
      have hpf : ori.primary d = false := Bool.eq_false_iff.2 hp
      have hprize : (embedInstance qc ori ep).prize d = FinRatDist.dirac 0 := by
        simp [embedInstance, hpf]
      have hcost : (embedInstance qc ori ep).cost d = 0 := by
        simp [embedInstance, hpf]
      simp only [feToQC, expectedPayoff]
      rw [dite_eq_right (fun h => (hp h).elim), hprize, hcost, FinRatDist.sum_mul_dirac,
          sub_zero, expectedQCGain_cast]
      have hv' := validObs_insert_secondary qc ori hv hpf
      have hreal' := realizedEdges_insert_secondary qc ori inspected obs hpf
      have hres := ih 0 (Function.update obs d 0) hv'
      have hsum' :
          (∑ e ∈ realizedEdges qc ori (insert d inspected) (Function.update obs d 0), qc.weight e) =
          ∑ e ∈ realizedEdges qc ori inspected obs, qc.weight e := by
        rw [hreal']
      linarith
  | @rand inspected k weights h_nonneg h_sum br ih =>
    intro hv
    simp only [feToQC, expectedPayoff, expectedQCGain]
    have hle : ∑ i, weights i * expectedPayoff (embedInstance qc ori ep) obs (br i) ≤
        ∑ i, weights i *
          ((∑ e ∈ realizedEdges qc ori inspected obs, qc.weight e) +
           ep.η * expectedQCGain qc (feToQC qc ori ep obs (br i))) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i obs hv) (h_nonneg i)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_sum, one_mul] at hle
    refine le_trans hle (le_of_eq ?_)
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Root-level online conversion from any FE-285 policy on `embedInstance` to a QC policy on `G`. -/
def feToQCRoot (qc : QCInstance V G) (ori : EdgeOrientation G) (ep : EmbedParam qc)
    (π : RandFEPolicy (embedInstance qc ori ep) ∅) : RandQCPolicy G ∅ ∅ :=
  have hq : inspectedPrimaryEdges ori ∅ = ∅ := by ext e; simp [inspectedPrimaryEdges]
  have hr : realizedEdges qc ori ∅ (fun _ => 0) = ∅ := by ext e; simp [realizedEdges]
  RandQCPolicy.cast hq hr (feToQC qc ori ep (fun _ => 0) π)

/-- **Theorem 2(2):** Every (possibly randomized) FE-285 policy `π` on `embedInstance` converts
    online to a QC policy `feToQCRoot π` satisfying `Val(π) ≤ η * QC(feToQCRoot π)`. -/
theorem expectedPayoff_le_eta_expectedQC (qc : QCInstance V G) (ori : EdgeOrientation G)
    (ep : EmbedParam qc) (π : RandFEPolicy (embedInstance qc ori ep) ∅) :
    expectedPayoff (embedInstance qc ori ep) (fun _ => 0) π ≤
      ep.η * expectedQC qc (feToQCRoot qc ori ep π) := by
  have h := expectedPayoff_le_feToQC_aux qc ori ep (fun _ => 0) π (validObs_empty qc ori _)
  have hsum0 : ∑ e ∈ realizedEdges qc ori ∅ (fun _ => 0), qc.weight e = 0 := by
    have hr : realizedEdges qc ori ∅ (fun _ => 0) = ∅ := by ext e; simp [realizedEdges]
    rw [hr, Finset.sum_empty]
  rw [expectedQC_root_eq_gain]
  unfold feToQCRoot
  rw [expectedQCGain_cast]
  linarith

/-- **Theorem 2(3):** Exact welfare equivalence `OPT_FE285(I_η(G, p, w)) = η * OPT_QC(G, p, w)`. -/
theorem opt_fe285_embed_eq (qc : QCInstance V G) (ori : EdgeOrientation G) (ep : EmbedParam qc) :
    OPT_FE285 (embedInstance qc ori ep) = ep.η * OPT_QC qc := by
  apply le_antisymm
  · obtain ⟨π_opt, hπ⟩ := exists_det_eq_OPT_FE285 (embedInstance qc ori ep)
    rw [← hπ]
    calc expectedPayoff (embedInstance qc ori ep) (fun _ => 0) π_opt.toRand
        ≤ ep.η * expectedQC qc (feToQCRoot qc ori ep π_opt.toRand) :=
          expectedPayoff_le_eta_expectedQC qc ori ep π_opt.toRand
      _ ≤ ep.η * OPT_QC qc :=
          mul_le_mul_of_nonneg_left (expectedQC_le_OPT_QC qc _) (le_of_lt ep.hη_pos)
  · obtain ⟨π_qc, hqc⟩ := exists_eq_OPT_QC qc
    rw [← hqc, ← expectedPayoff_qcToFE qc ori ep π_qc]
    exact expectedPayoff_le_OPT_FE285 (embedInstance qc ori ep) _

end Stage1

/-! ## Section 4: Stage 2 — Gadget Graph `G(K)`, Soundness (Theorem 4), and Completeness (Theorem 3) -/

section Stage2Params

/-- Threshold edge weight `w = 2 / (4 - δ^3)`. -/
def wParam (δ : ℚ) : ℚ := 2 / (4 - δ ^ 3)

/-- Net expected gain per cleanly activated gadget: `C(δ) = w * (2 - δ^4) - 1`. -/
def cParam (δ : ℚ) : ℚ := wParam δ * (2 - δ ^ 4) - 1

lemma denom_pos {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) : 0 < 4 - δ ^ 3 := by
  have h1 : δ ^ 2 < 1 / 16 := by nlinarith
  have h2 : δ ^ 3 < 1 / 64 := by nlinarith
  linarith

lemma wParam_gt_half {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) : 1 / 2 < wParam δ := by
  unfold wParam
  have hd : 0 < 4 - δ ^ 3 := denom_pos hδ0 hδ4
  rw [div_lt_div_iff₀ (by norm_num) hd]
  have h3 : 0 < δ ^ 3 := pow_pos hδ0 3
  linarith

lemma wParam_pos {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) : 0 < wParam δ := by
  linarith [wParam_gt_half hδ0 hδ4]

lemma wParam_lt_one {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) : wParam δ < 1 := by
  unfold wParam
  have hd : 0 < 4 - δ ^ 3 := denom_pos hδ0 hδ4
  rw [div_lt_one hd]
  have h1 : δ ^ 2 < 1 / 16 := by nlinarith
  have h2 : δ ^ 3 < 1 / 64 := by nlinarith
  linarith

lemma cParam_eq {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    cParam δ = δ ^ 3 * (1 - 2 * δ) / (4 - δ ^ 3) := by
  unfold cParam wParam
  have hd : (4 - δ ^ 3 : ℚ) ≠ 0 := ne_of_gt (denom_pos hδ0 hδ4)
  field_simp [hd]
  ring

lemma cParam_pos {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) : 0 < cParam δ := by
  rw [cParam_eq hδ0 hδ4]
  have hd : 0 < 4 - δ ^ 3 := denom_pos hδ0 hδ4
  have h3 : 0 < δ ^ 3 := pow_pos hδ0 3
  have h2 : 0 < 1 - 2 * δ := by linarith
  exact div_pos (mul_pos h3 h2) hd

lemma threshold_three_neg {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    wParam δ * (2 - δ ^ 3) - 1 < 0 := by
  unfold wParam
  have hd : 0 < 4 - δ ^ 3 := denom_pos hδ0 hδ4
  have h3 : 0 < δ ^ 3 := pow_pos hδ0 3
  have heq : 2 / (4 - δ ^ 3) * (2 - δ ^ 3) - 1 = -(δ ^ 3) / (4 - δ ^ 3) := by
    have hne : (4 - δ ^ 3 : ℚ) ≠ 0 := ne_of_gt hd
    field_simp [hne]
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 h3) hd

lemma threshold_one_neg {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    wParam δ * (2 - δ) - 1 < 0 := by
  have hw : 0 < wParam δ := wParam_pos hδ0 hδ4
  have hδlt : δ ^ 3 < δ := by
    have h1 : δ ^ 2 < 1 := by nlinarith
    nlinarith
  have h3 := threshold_three_neg hδ0 hδ4
  nlinarith

lemma pow_le_pow_of_le_one {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    δ ^ n ≤ δ ^ m := by
  have hk : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [hk, pow_add]
  have hle1 : δ ^ (n - m) ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hm0 : 0 ≤ δ ^ m := pow_nonneg hδ0 m
  nlinarith

end Stage2Params

/-! ### Construction and Properties of the Gadget Graph `G(K)` -/

/-- Vertices of the gadget graph `G(K)` for a cubic graph `K`. -/
inductive GV {V_K : Type} (K : SGraph V_K)
  | a (v : V_K)
  | b (v : V_K)
  | x (v : V_K)
  | d (v : V_K)
  | y (e : K.Dart)
  | c (e : K.Dart)
  deriving DecidableEq

section GadgetGraph

variable {V_K : Type} [Fintype V_K] [DecidableEq V_K] (K : SGraph V_K) [DecidableRel K.Adj]

def gvEquiv : GV K ≃ (V_K ⊕ V_K ⊕ V_K ⊕ V_K) ⊕ (K.Dart ⊕ K.Dart) where
  toFun
    | .a v => Sum.inl (Sum.inl v)
    | .b v => Sum.inl (Sum.inr (Sum.inl v))
    | .x v => Sum.inl (Sum.inr (Sum.inr (Sum.inl v)))
    | .d v => Sum.inl (Sum.inr (Sum.inr (Sum.inr v)))
    | .y e => Sum.inr (Sum.inl e)
    | .c e => Sum.inr (Sum.inr e)
  invFun
    | Sum.inl (Sum.inl v) => .a v
    | Sum.inl (Sum.inr (Sum.inl v)) => .b v
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl v))) => .x v
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr v))) => .d v
    | Sum.inr (Sum.inl e) => .y e
    | Sum.inr (Sum.inr e) => .c e
  left_inv u := by cases u <;> rfl
  right_inv u := by
    rcases u with (v | v | v | v) | (e | e) <;> rfl

instance instFintypeGV : Fintype (GV K) :=
  Fintype.ofEquiv _ (gvEquiv K).symm

/-- Adjacency relation of `G(K)`. -/
def gkAdj : GV K → GV K → Prop
  | .a v, .b v' => v = v'
  | .b v, .a v' => v = v'
  | .a v, .x v' => v = v'
  | .x v, .a v' => v = v'
  | .b v, .d v' => v = v'
  | .d v, .b v' => v = v'
  | .b v, .y e => v = e.fst
  | .y e, .b v => v = e.fst
  | .c e, .y e' => e = e'
  | .y e, .c e' => e = e'
  | .c e, .x v => e.snd = v
  | .x v, .c e => e.snd = v
  | _, _ => False

def gkAdjBool : GV K → GV K → Bool
  | .a v, .b v' => decide (v = v')
  | .b v, .a v' => decide (v = v')
  | .a v, .x v' => decide (v = v')
  | .x v, .a v' => decide (v = v')
  | .b v, .d v' => decide (v = v')
  | .d v, .b v' => decide (v = v')
  | .b v, .y e => decide (v = e.fst)
  | .y e, .b v => decide (v = e.fst)
  | .c e, .y e' => decide (e = e')
  | .y e, .c e' => decide (e = e')
  | .c e, .x v => decide (e.snd = v)
  | .x v, .c e => decide (e.snd = v)
  | _, _ => false

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma gkAdj_iff_bool (u v : GV K) : gkAdj K u v ↔ gkAdjBool K u v = true := by
  cases u <;> cases v <;> simp [gkAdj, gkAdjBool]

def GK : SGraph (GV K) where
  Adj := gkAdj K
  symm := by
    intro u v h
    cases u <;> cases v <;> simp only [gkAdj] at h ⊢ <;> first | exact h | exact h.symm
  loopless := by
    intro u
    cases u <;> simp [gkAdj]

instance instDecidableRelGK : DecidableRel (GK K).Adj := fun u v =>
  decidable_of_iff (gkAdjBool K u v = true) (gkAdj_iff_bool K u v).symm

/-- Canonical edge constructors of `G(K)`. -/
def eCore (v : V_K) : Sym2 (GV K) := s(GV.a v, GV.b v)
def eA (v : V_K) : Sym2 (GV K) := s(GV.a v, GV.x v)
def eDummy (v : V_K) : Sym2 (GV K) := s(GV.b v, GV.d v)
def eOut (e : K.Dart) : Sym2 (GV K) := s(GV.b e.fst, GV.y e)
def eBridgeY (e : K.Dart) : Sym2 (GV K) := s(GV.c e, GV.y e)
def eBridgeX (e : K.Dart) : Sym2 (GV K) := s(GV.c e, GV.x e.snd)

/-- Edge classification type for `G(K)`. -/
inductive EdgeKind {V_K : Type} (K : SGraph V_K)
  | core (v : V_K)
  | riskyA (v : V_K)
  | dummy (v : V_K)
  | outPort (e : K.Dart)
  | bridgeY (e : K.Dart)
  | bridgeX (e : K.Dart)
  | other
  deriving DecidableEq

def classifyPair : GV K → GV K → EdgeKind K
  | .a v, .b v' => if v = v' then .core v else .other
  | .b v, .a v' => if v = v' then .core v else .other
  | .a v, .x v' => if v = v' then .riskyA v else .other
  | .x v, .a v' => if v = v' then .riskyA v else .other
  | .b v, .d v' => if v = v' then .dummy v else .other
  | .d v, .b v' => if v = v' then .dummy v else .other
  | .b v, .y e => if v = e.fst then .outPort e else .other
  | .y e, .b v => if v = e.fst then .outPort e else .other
  | .c e, .y e' => if e = e' then .bridgeY e else .other
  | .y e, .c e' => if e = e' then .bridgeY e else .other
  | .c e, .x v => if e.snd = v then .bridgeX e else .other
  | .x v, .c e => if e.snd = v then .bridgeX e else .other
  | _, _ => .other

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma classifyPair_symm (u v : GV K) : classifyPair K u v = classifyPair K v u := by
  cases u <;> cases v <;> simp only [classifyPair] <;> split_ifs <;> simp_all [eq_comm]

def classifyEdge : Sym2 (GV K) → EdgeKind K :=
  Sym2.lift ⟨classifyPair K, classifyPair_symm K⟩

omit [Fintype V_K] [DecidableRel K.Adj] in
@[simp] lemma classifyEdge_core (v : V_K) : classifyEdge K (eCore K v) = .core v := by
  simp [classifyEdge, eCore, classifyPair]

omit [Fintype V_K] [DecidableRel K.Adj] in
@[simp] lemma classifyEdge_eA (v : V_K) : classifyEdge K (eA K v) = .riskyA v := by
  simp [classifyEdge, eA, classifyPair]

omit [Fintype V_K] [DecidableRel K.Adj] in
@[simp] lemma classifyEdge_eDummy (v : V_K) : classifyEdge K (eDummy K v) = .dummy v := by
  simp [classifyEdge, eDummy, classifyPair]

omit [Fintype V_K] [DecidableRel K.Adj] in
@[simp] lemma classifyEdge_eOut (e : K.Dart) : classifyEdge K (eOut K e) = .outPort e := by
  simp [classifyEdge, eOut, classifyPair]

omit [Fintype V_K] [DecidableRel K.Adj] in
@[simp] lemma classifyEdge_eBridgeY (e : K.Dart) : classifyEdge K (eBridgeY K e) = .bridgeY e := by
  simp [classifyEdge, eBridgeY, classifyPair]

omit [Fintype V_K] [DecidableRel K.Adj] in
@[simp] lemma classifyEdge_eBridgeX (e : K.Dart) : classifyEdge K (eBridgeX K e) = .bridgeX e := by
  simp [classifyEdge, eBridgeX, classifyPair]

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma classifyEdge_eq_core {e : Sym2 (GV K)} {v : V_K} (h : classifyEdge K e = .core v) :
    e = eCore K v := by
  induction e using Sym2.ind with
  | _ u w =>
    cases u <;> cases w <;> simp only [classifyEdge, Sym2.lift_mk, classifyPair] at h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals first | (subst_vars; rfl) | (subst_vars; exact Sym2.eq_swap)

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma classifyEdge_eq_riskyA {e : Sym2 (GV K)} {v : V_K} (h : classifyEdge K e = .riskyA v) :
    e = eA K v := by
  induction e using Sym2.ind with
  | _ u w =>
    cases u <;> cases w <;> simp only [classifyEdge, Sym2.lift_mk, classifyPair] at h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals first | (subst_vars; rfl) | (subst_vars; exact Sym2.eq_swap)

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma classifyEdge_eq_dummy {e : Sym2 (GV K)} {v : V_K} (h : classifyEdge K e = .dummy v) :
    e = eDummy K v := by
  induction e using Sym2.ind with
  | _ u w =>
    cases u <;> cases w <;> simp only [classifyEdge, Sym2.lift_mk, classifyPair] at h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals first | (subst_vars; rfl) | (subst_vars; exact Sym2.eq_swap)

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma classifyEdge_eq_outPort {e : Sym2 (GV K)} {d : K.Dart} (h : classifyEdge K e = .outPort d) :
    e = eOut K d := by
  induction e using Sym2.ind with
  | _ u w =>
    cases u <;> cases w <;> simp only [classifyEdge, Sym2.lift_mk, classifyPair] at h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals first | (subst_vars; rfl) | (subst_vars; exact Sym2.eq_swap)

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma classifyEdge_eq_bridgeY {e : Sym2 (GV K)} {d : K.Dart} (h : classifyEdge K e = .bridgeY d) :
    e = eBridgeY K d := by
  induction e using Sym2.ind with
  | _ u w =>
    cases u <;> cases w <;> simp only [classifyEdge, Sym2.lift_mk, classifyPair] at h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals first | (subst_vars; rfl) | (subst_vars; exact Sym2.eq_swap)

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma classifyEdge_eq_bridgeX {e : Sym2 (GV K)} {d : K.Dart} (h : classifyEdge K e = .bridgeX d) :
    e = eBridgeX K d := by
  induction e using Sym2.ind with
  | _ u w =>
    cases u <;> cases w <;> simp only [classifyEdge, Sym2.lift_mk, classifyPair] at h
    all_goals try split_ifs at h
    all_goals cases h
    all_goals first | (subst_vars; rfl) | (subst_vars; exact Sym2.eq_swap)

lemma mem_gk_edgeFinset_iff {e : Sym2 (GV K)} :
    e ∈ (GK K).edgeFinset ↔ classifyEdge K e ≠ .other := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [SGraph.mem_edgeFinset_iff]
    constructor
    · rintro ⟨d, hd⟩
      have hadj : (GK K).Adj d.fst d.snd := d.adj
      have hsw : (d.fst = u ∧ d.snd = w) ∨ (d.fst = w ∧ d.snd = u) := by
        simpa [SGraph.Dart.edge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] using hd
      have huw : gkAdj K u w := by
        rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact (GK K).symm hadj
      cases u <;> cases w <;> simp [gkAdj, classifyEdge, classifyPair] at huw ⊢ <;> exact huw
    · intro hne
      have huw : gkAdj K u w := by
        cases u <;> cases w <;> simp [gkAdj, classifyEdge, classifyPair] at hne ⊢ <;> exact hne
      exact ⟨⟨(u, w), huw⟩, rfl⟩

lemma eCore_mem (v : V_K) : eCore K v ∈ (GK K).edgeFinset := by
  rw [mem_gk_edgeFinset_iff, classifyEdge_core]; simp

lemma eA_mem (v : V_K) : eA K v ∈ (GK K).edgeFinset := by
  rw [mem_gk_edgeFinset_iff, classifyEdge_eA]; simp

lemma eDummy_mem (v : V_K) : eDummy K v ∈ (GK K).edgeFinset := by
  rw [mem_gk_edgeFinset_iff, classifyEdge_eDummy]; simp

lemma eOut_mem (d : K.Dart) : eOut K d ∈ (GK K).edgeFinset := by
  rw [mem_gk_edgeFinset_iff, classifyEdge_eOut]; simp

lemma eBridgeY_mem (d : K.Dart) : eBridgeY K d ∈ (GK K).edgeFinset := by
  rw [mem_gk_edgeFinset_iff, classifyEdge_eBridgeY]; simp

lemma eBridgeX_mem (d : K.Dart) : eBridgeX K d ∈ (GK K).edgeFinset := by
  rw [mem_gk_edgeFinset_iff, classifyEdge_eBridgeX]; simp

/-! ### Graph Dimensions and Max Degree of `G(K)` for Cubic `K` -/

lemma card_dart_cubic (h_cubic : ∀ v : V_K, K.degree v = 3) :
    Fintype.card K.Dart = 3 * Fintype.card V_K := by
  rw [K.card_dart_eq_sum_degrees]
  have hsum : ∑ v : V_K, K.degree v = ∑ _v : V_K, 3 :=
    Finset.sum_congr rfl fun v _ => h_cubic v
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

theorem card_GV (h_cubic : ∀ v : V_K, K.degree v = 3) :
    Fintype.card (GV K) = 10 * Fintype.card V_K := by
  have heq : Fintype.card (GV K) =
      Fintype.card ((V_K ⊕ V_K ⊕ V_K ⊕ V_K) ⊕ (K.Dart ⊕ K.Dart)) :=
    Fintype.card_congr (gvEquiv K)
  rw [heq, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, card_dart_cubic K h_cubic]
  omega

private lemma card_darts_fst_eq (v : V_K) :
    (Finset.univ.filter (fun d : K.Dart => d.fst = v)).card = K.degree v := by
  refine Finset.card_bij (fun d _ => d.snd) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [K.mem_neighborFinset, ← hd]
    exact d.adj
  · intro d₁ hd₁ d₂ hd₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    exact Subtype.ext (Prod.ext (hd₁.trans hd₂.symm) hEq)
  · intro u hu
    rw [K.mem_neighborFinset] at hu
    exact ⟨⟨(v, u), hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private lemma card_darts_snd_eq (v : V_K) :
    (Finset.univ.filter (fun d : K.Dart => d.snd = v)).card = K.degree v := by
  refine Finset.card_bij (fun d _ => d.fst) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [K.mem_neighborFinset, ← hd]
    exact K.symm d.adj
  · intro d₁ hd₁ d₂ hd₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    exact Subtype.ext (Prod.ext hEq (hd₁.trans hd₂.symm))
  · intro u hu
    rw [K.mem_neighborFinset] at hu
    exact ⟨⟨(u, v), K.symm hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩

lemma gk_degree_a (v : V_K) : (GK K).degree (.a v) = 2 := by
  have hnb : (GK K).neighborFinset (.a v) = {.b v, .x v} := by
    ext u
    simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases u <;> simp [GK, gkAdj, eq_comm]
  rw [SGraph.degree, hnb, Finset.card_pair (by simp)]

lemma gk_degree_d (v : V_K) : (GK K).degree (.d v) = 1 := by
  have hnb : (GK K).neighborFinset (.d v) = {.b v} := by
    ext u
    simp only [SGraph.mem_neighborFinset, Finset.mem_singleton]
    cases u <;> simp [GK, gkAdj, eq_comm]
  rw [SGraph.degree, hnb, Finset.card_singleton]

lemma gk_degree_y (e : K.Dart) : (GK K).degree (.y e) = 2 := by
  have hnb : (GK K).neighborFinset (.y e) = {.b e.fst, .c e} := by
    ext u
    simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases u <;> simp [GK, gkAdj, eq_comm]
  rw [SGraph.degree, hnb, Finset.card_pair (by simp)]

lemma gk_degree_c (e : K.Dart) : (GK K).degree (.c e) = 2 := by
  have hnb : (GK K).neighborFinset (.c e) = {.y e, .x e.snd} := by
    ext u
    simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases u <;> simp [GK, gkAdj, eq_comm]
  rw [SGraph.degree, hnb, Finset.card_pair (by simp)]

lemma gk_degree_b (v : V_K) : (GK K).degree (.b v) = 2 + K.degree v := by
  let ys : Finset (GV K) := (Finset.univ.filter (fun d : K.Dart => d.fst = v)).image GV.y
  have hnb : (GK K).neighborFinset (.b v) = insert (.a v) (insert (.d v) ys) := by
    ext u
    simp only [SGraph.mem_neighborFinset, Finset.mem_insert, ys, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases u <;> simp [GK, gkAdj, eq_comm]
  have ha_not : GV.a v ∉ insert (GV.d v) ys := by simp [ys]
  have hd_not : GV.d v ∉ ys := by simp [ys]
  have hcard_ys : ys.card = K.degree v := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), card_darts_fst_eq]
  rw [SGraph.degree, hnb, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hd_not,
      hcard_ys]
  omega

lemma gk_degree_x (v : V_K) : (GK K).degree (.x v) = 1 + K.degree v := by
  let cs : Finset (GV K) := (Finset.univ.filter (fun d : K.Dart => d.snd = v)).image GV.c
  have hnb : (GK K).neighborFinset (.x v) = insert (.a v) cs := by
    ext u
    simp only [SGraph.mem_neighborFinset, Finset.mem_insert, cs, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases u <;> simp [GK, gkAdj, eq_comm]
  have ha_not : GV.a v ∉ cs := by simp [cs]
  have hcard_cs : cs.card = K.degree v := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), card_darts_snd_eq]
  rw [SGraph.degree, hnb, Finset.card_insert_of_notMem ha_not, hcard_cs]
  omega

theorem max_deg_GK (h_cubic : ∀ v : V_K, K.degree v = 3) (u : GV K) :
    (GK K).degree u ≤ 5 := by
  cases u with
  | a v => rw [gk_degree_a]; omega
  | b v => rw [gk_degree_b, h_cubic v]
  | x v => rw [gk_degree_x, h_cubic v]; omega
  | d v => rw [gk_degree_d]; omega
  | y e => rw [gk_degree_y]; omega
  | c e => rw [gk_degree_c]; omega

theorem card_edges_GK (h_cubic : ∀ v : V_K, K.degree v = 3) :
    (GK K).edgeFinset.card = 12 * Fintype.card V_K := by
  have hhand := (GK K).sum_degrees_eq_two_mul_card_edgeFinset
  have hsum : ∑ u : GV K, (GK K).degree u = 24 * Fintype.card V_K := by
    rw [← Equiv.sum_comp (gvEquiv K).symm]
    simp only [Fintype.sum_sum_type, gvEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
    have ha : ∑ v : V_K, (GK K).degree (.a v) = 2 * Fintype.card V_K := by
      simp [gk_degree_a, mul_comm]
    have hb : ∑ v : V_K, (GK K).degree (.b v) = 5 * Fintype.card V_K := by
      simp [gk_degree_b, h_cubic, mul_comm]
    have hx : ∑ v : V_K, (GK K).degree (.x v) = 4 * Fintype.card V_K := by
      simp [gk_degree_x, h_cubic, mul_comm]
    have hd : ∑ v : V_K, (GK K).degree (.d v) = 1 * Fintype.card V_K := by
      simp [gk_degree_d]
    have hy : ∑ e : K.Dart, (GK K).degree (.y e) = 6 * Fintype.card V_K := by
      have h1 : ∑ e : K.Dart, (GK K).degree (.y e) = 2 * Fintype.card K.Dart := by
        simp [gk_degree_y, mul_comm]
      rw [h1, card_dart_cubic K h_cubic]; omega
    have hc : ∑ e : K.Dart, (GK K).degree (.c e) = 6 * Fintype.card V_K := by
      have h1 : ∑ e : K.Dart, (GK K).degree (.c e) = 2 * Fintype.card K.Dart := by
        simp [gk_degree_c, mul_comm]
      rw [h1, card_dart_cubic K h_cubic]; omega
    omega
  omega

/-! ### Edge Attributes, QC Instance `gkQC`, Orientation `gkOri`, and FE-285 Instance `gkFE` -/

def isRiskyEdge (e : Sym2 (GV K)) : Bool :=
  match classifyEdge K e with
  | .riskyA _ => true
  | .dummy _ => true
  | .outPort _ => true
  | _ => false

def gadgetOwner (e : Sym2 (GV K)) : Option V_K :=
  match classifyEdge K e with
  | .riskyA v => some v
  | .dummy v => some v
  | .outPort d => some d.fst
  | _ => none

def isBEdge (v : V_K) (e : Sym2 (GV K)) : Bool :=
  match classifyEdge K e with
  | .dummy v' => decide (v' = v)
  | .outPort d => decide (d.fst = v)
  | _ => false

def bridgeTarget (e : Sym2 (GV K)) : Option V_K :=
  match classifyEdge K e with
  | .riskyA v => some v
  | .outPort d => some d.snd
  | _ => none

def bridgeCompOf (e : Sym2 (GV K)) : Option V_K :=
  match classifyEdge K e with
  | .bridgeY d => some d.snd
  | .bridgeX d => some d.snd
  | _ => none

def gkProb (δ : ℚ) (e : Sym2 (GV K)) : ℚ :=
  if isRiskyEdge K e then 1 - δ else 1

def gkWeight (δ : ℚ) (e : Sym2 (GV K)) : ℚ :=
  if isRiskyEdge K e then wParam δ else 1

def gkQC (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) : QCInstance (GV K) (GK K) where
  prob := gkProb K δ
  weight := gkWeight K δ
  prob_pos e _ := by
    unfold gkProb
    split_ifs <;> linarith
  prob_le_one e _ := by
    unfold gkProb
    split_ifs <;> linarith
  weight_pos e _ := by
    unfold gkWeight
    split_ifs
    · exact wParam_pos hδ0 hδ4
    · norm_num

def gvRank : GV K → ℕ
  | .a _ => 0
  | .b _ => 1
  | .c _ => 2
  | .d _ => 3
  | .x _ => 4
  | .y _ => 5

omit [Fintype V_K] [DecidableEq V_K] [DecidableRel K.Adj] in
lemma gkAdj_ne_rank {u v : GV K} (h : (GK K).Adj u v) : gvRank K u ≠ gvRank K v := by
  cases u <;> cases v <;> simp [GK, gkAdj, gvRank] at h ⊢

def gkOri : EdgeOrientation (GK K) where
  primary d := decide (gvRank K d.fst < gvRank K d.snd)
  symm_primary d := by
    have hne : gvRank K d.fst ≠ gvRank K d.snd := gkAdj_ne_rank K d.adj
    simp only [SGraph.Dart.symm_fst, SGraph.Dart.symm_snd]
    by_cases h : gvRank K d.fst < gvRank K d.snd
    · have h2 : ¬ (gvRank K d.snd < gvRank K d.fst) := by omega
      simp [h, h2]
    · have h2 : gvRank K d.snd < gvRank K d.fst := by omega
      simp [h, h2]

/-- Explicit Stage-1 scaling parameter `η = ((1 - δ) * w) / (W + (1 - δ) * w)` for `G(K)`. -/
def gkEta (δ : ℚ) : ℚ :=
  let W := ∑ f ∈ (GK K).edgeFinset, gkWeight K δ f
  ((1 - δ) * wParam δ) / (W + (1 - δ) * wParam δ)

lemma gkWeight_sum_pos (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hn : Nonempty V_K) :
    0 < ∑ f ∈ (GK K).edgeFinset, gkWeight K δ f := by
  obtain ⟨v₀⟩ := hn
  have hmem : eCore K v₀ ∈ (GK K).edgeFinset := eCore_mem K v₀
  have h1 : gkWeight K δ (eCore K v₀) = 1 := by simp [gkWeight, isRiskyEdge]
  have hle : gkWeight K δ (eCore K v₀) ≤ ∑ f ∈ (GK K).edgeFinset, gkWeight K δ f :=
    Finset.single_le_sum (fun f _ => by unfold gkWeight; split_ifs; exact le_of_lt (wParam_pos hδ0 hδ4); norm_num) hmem
  linarith

def gkEmbedParam (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hn : Nonempty V_K) :
    EmbedParam (gkQC K δ hδ0 hδ4) where
  η := gkEta K δ
  hη_pos := by
    unfold gkEta
    have hW : 0 < ∑ f ∈ (GK K).edgeFinset, gkWeight K δ f := gkWeight_sum_pos K δ hδ0 hδ4 hn
    have hp : 0 < 1 - δ := by linarith
    have hw : 0 < wParam δ := wParam_pos hδ0 hδ4
    positivity
  hη_lt_one := by
    unfold gkEta
    have hW : 0 < ∑ f ∈ (GK K).edgeFinset, gkWeight K δ f := gkWeight_sum_pos K δ hδ0 hδ4 hn
    have hp : 0 < 1 - δ := by linarith
    have hw : 0 < wParam δ := wParam_pos hδ0 hδ4
    rw [div_lt_one (by positivity)]
    linarith
  hη_bound := by
    intro e₁ _ e₂ _
    set W := ∑ f ∈ (GK K).edgeFinset, gkWeight K δ f
    have hW : 0 < W := gkWeight_sum_pos K δ hδ0 hδ4 hn
    have hp : 0 < 1 - δ := by linarith
    have hw : 0 < wParam δ := wParam_pos hδ0 hδ4
    have hden : 0 < W + (1 - δ) * wParam δ := by positivity
    have h1 : 1 - δ ≤ (gkQC K δ hδ0 hδ4).prob e₁ := by
      simp only [gkQC, gkProb]; split_ifs <;> linarith
    have h2 : wParam δ ≤ (gkQC K δ hδ0 hδ4).weight e₂ := by
      simp only [gkQC, gkWeight]; split_ifs
      · exact le_rfl
      · exact le_of_lt (wParam_lt_one hδ0 hδ4)
    have hprod : (1 - δ) * wParam δ ≤
        (gkQC K δ hδ0 hδ4).prob e₁ * (gkQC K δ hδ0 hδ4).weight e₂ :=
      mul_le_mul h1 h2 (le_of_lt hw) (le_of_lt (lt_of_lt_of_le hp h1))
    have h_eq : gkEta K δ * W = (1 - gkEta K δ) * ((1 - δ) * wParam δ) := by
      have hne : (W + (1 - δ) * wParam δ : ℚ) ≠ 0 := ne_of_gt hden
      have hdef : gkEta K δ = ((1 - δ) * wParam δ) / (W + (1 - δ) * wParam δ) := rfl
      rw [hdef]
      field_simp [hne]
      ring
    have h1η : 0 ≤ 1 - gkEta K δ := by
      have hdef : gkEta K δ = ((1 - δ) * wParam δ) / (W + (1 - δ) * wParam δ) := rfl
      rw [hdef, sub_nonneg, div_le_one hden]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod h1η
    calc gkEta K δ * ∑ f ∈ (GK K).edgeFinset, (gkQC K δ hδ0 hδ4).weight f
        = gkEta K δ * W := rfl
      _ = (1 - gkEta K δ) * ((1 - δ) * wParam δ) := h_eq
      _ ≤ (1 - gkEta K δ) * ((gkQC K δ hδ0 hδ4).prob e₁ * (gkQC K δ hδ0 hδ4).weight e₂) := hmul
      _ = (1 - gkEta K δ) * (gkQC K δ hδ0 hδ4).prob e₁ * (gkQC K δ hδ0 hδ4).weight e₂ := by ring

/-- The FE-285 instance `I(K)` constructed from cubic graph `K` and parameter `δ`. -/
def gkFE (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hn : Nonempty V_K) :
    FEInstance (GV K) (GK K) :=
  embedInstance (gkQC K δ hδ0 hδ4) (gkOri K) (gkEmbedParam K δ hδ0 hδ4 hn)

/-! ### Theorem 4: Soundness and Deterministic Sample-Path Independent-Set Extraction -/

/-- Number of risky edges in `m` targeting bridge component `B_u`. -/
def rCount (m : Finset (Sym2 (GV K))) (u : V_K) : ℕ :=
  (m.filter (fun e => bridgeTarget K e = some u)).card

/-- Per-gadget trace status recorded at the first succeeding risky edge `τ_v`. -/
inductive GadgetStatus (V_K : Type)
  | fresh
  | good
  | badB
  | badA (blocked : Finset V_K)
  deriving DecidableEq

/-- Online-observable trace state threaded down any QC execution tree on `G(K)`. -/
structure TraceState (V_K : Type) where
  D : V_K → ℕ
  status : V_K → GadgetStatus V_K

def initTraceState : TraceState V_K where
  D := fun _ => 0
  status := fun _ => .fresh

/-- Update trace state when edge `e` succeeds from current matching `m`. -/
def stepState (m : Finset (Sym2 (GV K))) (e : Sym2 (GV K)) (st : TraceState V_K) :
    TraceState V_K :=
  match gadgetOwner K e with
  | none => st
  | some v =>
      let inc : ℕ :=
        match bridgeTarget K e with
        | some u => if 1 ≤ rCount K m u then 1 else 0
        | none => 0
      let D' := Function.update st.D v (st.D v + inc)
      let status' :=
        if st.status v = .fresh then
          if e = eA K v then
            let bl := (K.neighborFinset v).filter (fun u => 1 ≤ rCount K m u)
            if bl = ∅ then Function.update st.status v .good
            else Function.update st.status v (.badA bl)
          else
            Function.update st.status v .badB
        else
          st.status
      ⟨D', status'⟩

/-- The trace-observable independent set `𝒢'` extracted from a leaf trace state. -/
def goodSet (st : TraceState V_K) : Finset V_K :=
  Finset.univ.filter (fun v => st.status v = .good)

/-- General trace-leaf expectation over a behavioral randomized QC policy on `G(K)`. -/
def expectedTraceLeaf (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (f : Finset (Sym2 (GV K)) → TraceState V_K → ℚ) :
    ∀ {q m : Finset (Sym2 (GV K))}, RandQCPolicy (GK K) q m → TraceState V_K → ℚ
  | _, m, .stop, st => f m st
  | _, m, .query e _ _ _ onT onF, st =>
      (gkQC K δ hδ0 hδ4).prob e * expectedTraceLeaf δ hδ0 hδ4 f onT (stepState K m e st) +
      (1 - (gkQC K δ hδ0 hδ4).prob e) * expectedTraceLeaf δ hδ0 hδ4 f onF st
  | _, _, .rand weights _ _ br, st =>
      ∑ i, weights i * expectedTraceLeaf δ hδ0 hδ4 f (br i) st

lemma expectedTraceLeaf_eq_expectedLeaf (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (f : Finset (Sym2 (GV K)) → ℚ) :
    ∀ {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K),
      expectedTraceLeaf K δ hδ0 hδ4 (fun m _ => f m) π st = expectedLeaf (gkQC K δ hδ0 hδ4) f π
  | _, _, .stop, _ => rfl
  | _, m, .query e _ _ _ onT onF, st => by
      simp only [expectedTraceLeaf, expectedLeaf,
        expectedTraceLeaf_eq_expectedLeaf δ hδ0 hδ4 f onT (stepState K m e st),
        expectedTraceLeaf_eq_expectedLeaf δ hδ0 hδ4 f onF st]
  | _, _, .rand weights _ _ br, st => by
      simp only [expectedTraceLeaf, expectedLeaf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expectedTraceLeaf_eq_expectedLeaf δ hδ0 hδ4 f (br i) st]

lemma expectedTraceLeaf_const (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (c : ℚ)
    {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K) :
    expectedTraceLeaf K δ hδ0 hδ4 (fun _ _ => c) π st = c := by
  rw [expectedTraceLeaf_eq_expectedLeaf, expectedLeaf_const]

lemma expectedTraceLeaf_add (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (f g : Finset (Sym2 (GV K)) → TraceState V_K → ℚ) :
    ∀ {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K),
      expectedTraceLeaf K δ hδ0 hδ4 (fun m st => f m st + g m st) π st =
        expectedTraceLeaf K δ hδ0 hδ4 f π st + expectedTraceLeaf K δ hδ0 hδ4 g π st
  | _, _, .stop, _ => rfl
  | _, m, .query e _ _ _ onT onF, st => by
      simp only [expectedTraceLeaf,
        expectedTraceLeaf_add δ hδ0 hδ4 f g onT (stepState K m e st),
        expectedTraceLeaf_add δ hδ0 hδ4 f g onF st]
      ring
  | _, _, .rand weights _ _ br, st => by
      simp only [expectedTraceLeaf]
      have hbr : ∀ i, expectedTraceLeaf K δ hδ0 hδ4 (fun m st => f m st + g m st) (br i) st =
          expectedTraceLeaf K δ hδ0 hδ4 f (br i) st + expectedTraceLeaf K δ hδ0 hδ4 g (br i) st :=
        fun i => expectedTraceLeaf_add δ hδ0 hδ4 f g (br i) st
      simp_rw [hbr, mul_add, Finset.sum_add_distrib]

lemma expectedTraceLeaf_sub (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (f g : Finset (Sym2 (GV K)) → TraceState V_K → ℚ) :
    ∀ {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K),
      expectedTraceLeaf K δ hδ0 hδ4 (fun m st => f m st - g m st) π st =
        expectedTraceLeaf K δ hδ0 hδ4 f π st - expectedTraceLeaf K δ hδ0 hδ4 g π st
  | _, _, .stop, _ => rfl
  | _, m, .query e _ _ _ onT onF, st => by
      simp only [expectedTraceLeaf,
        expectedTraceLeaf_sub δ hδ0 hδ4 f g onT (stepState K m e st),
        expectedTraceLeaf_sub δ hδ0 hδ4 f g onF st]
      ring
  | _, _, .rand weights _ _ br, st => by
      simp only [expectedTraceLeaf]
      have hbr : ∀ i, expectedTraceLeaf K δ hδ0 hδ4 (fun m st => f m st - g m st) (br i) st =
          expectedTraceLeaf K δ hδ0 hδ4 f (br i) st - expectedTraceLeaf K δ hδ0 hδ4 g (br i) st :=
        fun i => expectedTraceLeaf_sub δ hδ0 hδ4 f g (br i) st
      simp_rw [hbr, mul_sub, Finset.sum_sub_distrib]

lemma expectedTraceLeaf_mul_const (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (c : ℚ)
    (f : Finset (Sym2 (GV K)) → TraceState V_K → ℚ) :
    ∀ {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K),
      expectedTraceLeaf K δ hδ0 hδ4 (fun m st => c * f m st) π st =
        c * expectedTraceLeaf K δ hδ0 hδ4 f π st
  | _, _, .stop, _ => rfl
  | _, m, .query e _ _ _ onT onF, st => by
      simp only [expectedTraceLeaf,
        expectedTraceLeaf_mul_const δ hδ0 hδ4 c f onT (stepState K m e st),
        expectedTraceLeaf_mul_const δ hδ0 hδ4 c f onF st]
      ring
  | _, _, .rand weights _ _ br, st => by
      simp only [expectedTraceLeaf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expectedTraceLeaf_mul_const δ hδ0 hδ4 c f (br i) st]
      ring

lemma expectedTraceLeaf_finset_sum {ι : Type*} (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (s : Finset ι) (f : ι → Finset (Sym2 (GV K)) → TraceState V_K → ℚ)
    {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K) :
    expectedTraceLeaf K δ hδ0 hδ4 (fun m st => ∑ i ∈ s, f i m st) π st =
      ∑ i ∈ s, expectedTraceLeaf K δ hδ0 hδ4 (f i) π st := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact expectedTraceLeaf_const K δ hδ0 hδ4 0 π st
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expectedTraceLeaf_add, ih]

lemma expectedTraceLeaf_congr (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {f g : Finset (Sym2 (GV K)) → TraceState V_K → ℚ} (hfg : ∀ m st, f m st = g m st) :
    ∀ {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K),
      expectedTraceLeaf K δ hδ0 hδ4 f π st = expectedTraceLeaf K δ hδ0 hδ4 g π st
  | _, m, .stop, st => hfg m st
  | _, m, .query e _ _ _ onT onF, st => by
      simp only [expectedTraceLeaf,
        expectedTraceLeaf_congr δ hδ0 hδ4 hfg onT (stepState K m e st),
        expectedTraceLeaf_congr δ hδ0 hδ4 hfg onF st]
  | _, _, .rand weights _ _ br, st => by
      simp only [expectedTraceLeaf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expectedTraceLeaf_congr δ hδ0 hδ4 hfg (br i) st]

/-- Expected size `E[|𝒢'(π')|]` of the extracted independent set. -/
def expectedGoodSetSize (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (π : RandQCPolicy (GK K) ∅ ∅) : ℚ :=
  expectedTraceLeaf K δ hδ0 hδ4 (fun _ st => ((goodSet st).card : ℚ)) π (initTraceState)

/-- Probability `Pr[|𝒢'(π')| > t]` that the extracted independent set exceeds threshold `t`. -/
def probGoodSetGt (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (t : ℚ)
    (π : RandQCPolicy (GK K) ∅ ∅) : ℚ :=
  expectedTraceLeaf K δ hδ0 hδ4
    (fun _ st => if t < ((goodSet st).card : ℚ) then 1 else 0) π (initTraceState)

/-- Trace state invariant maintained along every path of every `RandQCPolicy (GK K) q m`. -/
structure TraceInv (q m : Finset (Sym2 (GV K))) (st : TraceState V_K) : Prop where
  hm_sub_q : m ⊆ q
  hq_sub_E : q ⊆ (GK K).edgeFinset
  hm_match : IsMatching m
  hD_sum : ∑ u : V_K, (rCount K m u - 1) = ∑ v : V_K, st.D v
  hgood_indep : K.IsIndepSet (goodSet st)
  hfresh : ∀ v, st.status v = .fresh → (∀ e ∈ m, gadgetOwner K e ≠ some v) ∧ st.D v = 0
  hgood : ∀ v, st.status v = .good → eA K v ∈ m
  hbadB : ∀ v, st.status v = .badB → ∃ e ∈ m, isBEdge K v e = true
  hbadA : ∀ v bl, st.status v = .badA bl →
    eA K v ∈ m ∧ bl.Nonempty ∧ ∀ u ∈ bl, K.Adj v u ∧ 1 ≤ rCount K m u

lemma traceInv_init : TraceInv K ∅ ∅ (initTraceState) where
  hm_sub_q := Finset.Subset.refl _
  hq_sub_E := Finset.empty_subset _
  hm_match := isMatching_empty
  hD_sum := by simp [rCount, initTraceState]
  hgood_indep := by
    intro u hu
    simp [goodSet, initTraceState] at hu
  hfresh := fun _ _ => ⟨fun _ he => by simp at he, rfl⟩
  hgood := fun _ h => by simp [initTraceState] at h
  hbadB := fun _ h => by simp [initTraceState] at h
  hbadA := fun _ _ h => by simp [initTraceState] at h

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma rCount_insert {m : Finset (Sym2 (GV K))} {e : Sym2 (GV K)} (hem : e ∉ m) (u : V_K) :
    rCount K (insert e m) u =
      rCount K m u + if bridgeTarget K e = some u then 1 else 0 := by
  unfold rCount
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hem])]
  · omega

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma rCount_le_insert {m : Finset (Sym2 (GV K))} {e : Sym2 (GV K)} (hem : e ∉ m) (u : V_K) :
    rCount K m u ≤ rCount K (insert e m) u := by
  rw [rCount_insert K hem]; omega

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma bridgeTarget_some_implies_owner {e : Sym2 (GV K)} {u : V_K}
    (h : bridgeTarget K e = some u) : ∃ v, gadgetOwner K e = some v := by
  unfold bridgeTarget at h
  unfold gadgetOwner
  cases hc : classifyEdge K e <;> simp [hc] at h ⊢

lemma traceInv_step_false {q m : Finset (Sym2 (GV K))} {st : TraceState V_K}
    (hinv : TraceInv K q m st) {e : Sym2 (GV K)} (he : e ∈ (GK K).edgeFinset) :
    TraceInv K (insert e q) m st where
  hm_sub_q := Finset.Subset.trans hinv.hm_sub_q (Finset.subset_insert _ _)
  hq_sub_E := Finset.insert_subset he hinv.hq_sub_E
  hm_match := hinv.hm_match
  hD_sum := hinv.hD_sum
  hgood_indep := hinv.hgood_indep
  hfresh := hinv.hfresh
  hgood := hinv.hgood
  hbadB := hinv.hbadB
  hbadA := hinv.hbadA

lemma traceInv_step_true {q m : Finset (Sym2 (GV K))} {st : TraceState V_K}
    (hinv : TraceInv K q m st) {e : Sym2 (GV K)}
    (he : e ∈ (GK K).edgeFinset) (h_unq : e ∉ q) (h_free : edgeDisjointFrom e m) :
    TraceInv K (insert e q) (insert e m) (stepState K m e st) := by
  have hem : e ∉ m := fun h => h_unq (hinv.hm_sub_q h)
  have hsub_q : insert e m ⊆ insert e q := Finset.insert_subset_insert e hinv.hm_sub_q
  have hq_E : insert e q ⊆ (GK K).edgeFinset := Finset.insert_subset he hinv.hq_sub_E
  have hmatch : IsMatching (insert e m) := isMatching_insert hinv.hm_match h_free
  cases hown : gadgetOwner K e with
  | none =>
    have hbt : bridgeTarget K e = none := by
      cases h : bridgeTarget K e with
      | none => rfl
      | some u =>
        obtain ⟨v, hv⟩ := bridgeTarget_some_implies_owner K h
        rw [hown] at hv; cases hv
    have hr_eq : ∀ u, rCount K (insert e m) u = rCount K m u := by
      intro u; rw [rCount_insert K hem, hbt]; simp
    have hstep : stepState K m e st = st := by simp [stepState, hown]
    rw [hstep]
    exact
      { hm_sub_q := hsub_q
        hq_sub_E := hq_E
        hm_match := hmatch
        hD_sum := by simp_rw [hr_eq]; exact hinv.hD_sum
        hgood_indep := hinv.hgood_indep
        hfresh := fun v hv =>
          ⟨fun f hf => by
            simp only [Finset.mem_insert] at hf
            rcases hf with rfl | hf
            · simp [hown]
            · exact (hinv.hfresh v hv).1 f hf,
           (hinv.hfresh v hv).2⟩
        hgood := fun v hv => Finset.mem_insert_of_mem (hinv.hgood v hv)
        hbadB := fun v hv =>
          let ⟨f, hf, hfb⟩ := hinv.hbadB v hv
          ⟨f, Finset.mem_insert_of_mem hf, hfb⟩
        hbadA := fun v bl hv =>
          let ⟨ha, hne, hbl⟩ := hinv.hbadA v bl hv
          ⟨Finset.mem_insert_of_mem ha, hne, fun u hu => ⟨(hbl u hu).1, by rw [hr_eq]; exact (hbl u hu).2⟩⟩ }
  | some v₀ =>
    have hD_eq : ∀ v, (stepState K m e st).D v =
        st.D v + if v = v₀ then
          match bridgeTarget K e with
          | some u => if 1 ≤ rCount K m u then 1 else 0
          | none => 0
        else 0 := by
      intro v
      simp only [stepState, hown]
      by_cases hv : v = v₀
      · subst hv; simp
      · simp [Function.update, hv]
    have hD_sum' : ∑ u : V_K, (rCount K (insert e m) u - 1) =
        ∑ v : V_K, (stepState K m e st).D v := by
      simp only [hD_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hinv.hD_sum]
      cases hbt : bridgeTarget K e with
      | none =>
        simp only [add_zero]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [rCount_insert K hem, hbt]; simp
      | some u₀ =>
        have hstep_r : ∀ u : V_K,
            (rCount K (insert e m) u - 1) =
            (rCount K m u - 1) + if u = u₀ then (if 1 ≤ rCount K m u₀ then 1 else 0) else 0 := by
          intro u
          rw [rCount_insert K hem, hbt]
          by_cases hu : u = u₀
          · subst hu; simp only [↓reduceIte]; split_ifs <;> omega
          · have hne : some u₀ ≠ some u := fun h => hu (Option.some.inj h).symm
            simp [hu, hne]
        simp only [hstep_r, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hstatus_ne : ∀ v, v ≠ v₀ → (stepState K m e st).status v = st.status v := by
      intro v hv
      simp only [stepState, hown]
      split_ifs <;> simp [Function.update, hv]
    -- Helper: if `e` is owned by `v₀` and `e ≠ eA K v₀`, then `isBEdge K v₀ e = true`
    have hB_of_ne_eA : e ≠ eA K v₀ → isBEdge K v₀ e = true := by
      intro hne
      unfold gadgetOwner at hown
      unfold isBEdge
      cases hc : classifyEdge K e <;> simp [hc] at hown ⊢
      · subst hown
        exact (hne (classifyEdge_eq_riskyA K hc)).elim
      · exact hown
      · exact hown
    -- Helper: check good_indep preservation
    have hgood_indep' : K.IsIndepSet (goodSet (stepState K m e st)) := by
      intro u hu w hw hadj
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
      by_cases hu0 : u = v₀
      · subst hu0
        have hwne : w ≠ u := (K.ne_of_adj hadj).symm
        rw [hstatus_ne w hwne] at hw
        by_cases hst : st.status u = .good
        · exact hinv.hgood_indep u (by simp [goodSet, hst]) w (by simp [goodSet, hw]) hadj
        · -- `u` became `.good` at this step!
          have hfresh_u : st.status u = .fresh := by
            by_contra hnf
            have heq : (stepState K m e st).status u = st.status u := by
              simp [stepState, hown, hnf]
            rw [heq] at hu; exact hst hu
          have hbl_empty : (K.neighborFinset u).filter (fun z => 1 ≤ rCount K m z) = ∅ := by
            simp only [stepState, hown, hfresh_u, ↓reduceIte] at hu
            split_ifs at hu with heA hbl
            · exact hbl
            · simp at hu
            · simp at hu
          have hw_eA : eA K w ∈ m := hinv.hgood w hw
          have hr_w : 1 ≤ rCount K m w := by
            unfold rCount
            refine Finset.card_pos.2 ⟨eA K w, Finset.mem_filter.2 ⟨hw_eA, ?_⟩⟩
            simp [bridgeTarget]
          have hw_mem_bl : w ∈ (K.neighborFinset u).filter (fun z => 1 ≤ rCount K m z) := by
            simp [K.mem_neighborFinset, hadj, hr_w]
          rw [hbl_empty] at hw_mem_bl
          exact Finset.notMem_empty w hw_mem_bl
      · by_cases hw0 : w = v₀
        · subst hw0
          have hune : u ≠ w := K.ne_of_adj hadj
          rw [hstatus_ne u hune] at hu
          by_cases hst : st.status w = .good
          · exact hinv.hgood_indep u (by simp [goodSet, hu]) w (by simp [goodSet, hst]) hadj
          · have hfresh_w : st.status w = .fresh := by
              by_contra hnf
              have heq : (stepState K m e st).status w = st.status w := by
                simp [stepState, hown, hnf]
              rw [heq] at hw; exact hst hw
            have hbl_empty : (K.neighborFinset w).filter (fun z => 1 ≤ rCount K m z) = ∅ := by
              simp only [stepState, hown, hfresh_w, ↓reduceIte] at hw
              split_ifs at hw with heA hbl
              · exact hbl
              · simp at hw
              · simp at hw
            have hu_eA : eA K u ∈ m := hinv.hgood u hu
            have hr_u : 1 ≤ rCount K m u := by
              unfold rCount
              refine Finset.card_pos.2 ⟨eA K u, Finset.mem_filter.2 ⟨hu_eA, ?_⟩⟩
              simp [bridgeTarget]
            have hu_mem_bl : u ∈ (K.neighborFinset w).filter (fun z => 1 ≤ rCount K m z) := by
              simp [K.mem_neighborFinset, K.symm hadj, hr_u]
            rw [hbl_empty] at hu_mem_bl
            exact Finset.notMem_empty u hu_mem_bl
        · rw [hstatus_ne u hu0] at hu
          rw [hstatus_ne w hw0] at hw
          exact hinv.hgood_indep u (by simp [goodSet, hu]) w (by simp [goodSet, hw]) hadj
    refine
      { hm_sub_q := hsub_q
        hq_sub_E := hq_E
        hm_match := hmatch
        hD_sum := hD_sum'
        hgood_indep := hgood_indep'
        hfresh := ?_
        hgood := ?_
        hbadB := ?_
        hbadA := ?_ }
    · intro v hv
      by_cases hvv : v = v₀
      · subst hvv
        simp only [stepState, hown] at hv
        split_ifs at hv with hfr heA hbl
        · simp at hv
        · simp at hv
        · simp at hv
        · exact (hfr hv).elim
      · rw [hstatus_ne v hvv] at hv
        refine ⟨fun f hf => ?_, ?_⟩
        · simp only [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · rw [hown]; exact fun h => hvv (Option.some.inj h).symm
          · exact (hinv.hfresh v hv).1 f hf
        · rw [hD_eq v]; simp [hvv, (hinv.hfresh v hv).2]
    · intro v hv
      by_cases hvv : v = v₀
      · subst hvv
        by_cases hfr : st.status v = .fresh
        · simp only [stepState, hown, hfr, ↓reduceIte] at hv
          split_ifs at hv with heA hbl
          · rw [← heA]; exact Finset.mem_insert_self _ _
          · simp at hv
          · simp at hv
        · have heq : (stepState K m e st).status v = st.status v := by simp [stepState, hown, hfr]
          rw [heq] at hv
          exact Finset.mem_insert_of_mem (hinv.hgood v hv)
      · rw [hstatus_ne v hvv] at hv
        exact Finset.mem_insert_of_mem (hinv.hgood v hv)
    · intro v hv
      by_cases hvv : v = v₀
      · subst hvv
        by_cases hfr : st.status v = .fresh
        · simp only [stepState, hown, hfr, ↓reduceIte] at hv
          split_ifs at hv with heA hbl
          · simp at hv
          · simp at hv
          · exact ⟨e, Finset.mem_insert_self _ _, hB_of_ne_eA heA⟩
        · have heq : (stepState K m e st).status v = st.status v := by simp [stepState, hown, hfr]
          rw [heq] at hv
          obtain ⟨f, hf, hfb⟩ := hinv.hbadB v hv
          exact ⟨f, Finset.mem_insert_of_mem hf, hfb⟩
      · rw [hstatus_ne v hvv] at hv
        obtain ⟨f, hf, hfb⟩ := hinv.hbadB v hv
        exact ⟨f, Finset.mem_insert_of_mem hf, hfb⟩
    · intro v bl hv
      by_cases hvv : v = v₀
      · subst hvv
        by_cases hfr : st.status v = .fresh
        · simp only [stepState, hown, hfr, ↓reduceIte] at hv
          split_ifs at hv with heA hbl
          · simp at hv
          · simp only [Function.update_self, GadgetStatus.badA.injEq] at hv
            subst hv
            refine ⟨heA ▸ Finset.mem_insert_self _ _, Finset.nonempty_iff_ne_empty.2 hbl, ?_⟩
            intro u hu
            simp only [Finset.mem_filter, K.mem_neighborFinset] at hu
            exact ⟨hu.1, le_trans hu.2 (rCount_le_insert K hem u)⟩
          · simp at hv
        · have heq : (stepState K m e st).status v = st.status v := by simp [stepState, hown, hfr]
          rw [heq] at hv
          obtain ⟨ha, hne, hbl⟩ := hinv.hbadA v bl hv
          exact ⟨Finset.mem_insert_of_mem ha, hne,
            fun u hu => ⟨(hbl u hu).1, le_trans (hbl u hu).2 (rCount_le_insert K hem u)⟩⟩
      · rw [hstatus_ne v hvv] at hv
        obtain ⟨ha, hne, hbl⟩ := hinv.hbadA v bl hv
        exact ⟨Finset.mem_insert_of_mem ha, hne,
          fun u hu => ⟨(hbl u hu).1, le_trans (hbl u hu).2 (rCount_le_insert K hem u)⟩⟩

/-- Trace-leaf monotonicity under `TraceInv`: if `f ≤ g` on all valid trace states,
    then `expectedTraceLeaf f ≤ expectedTraceLeaf g`. -/
lemma expectedTraceLeaf_mono_inv (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {f g : Finset (Sym2 (GV K)) → TraceState V_K → ℚ}
    (hfg : ∀ q m st, TraceInv K q m st → f m st ≤ g m st) :
    ∀ {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K),
      TraceInv K q m st →
      expectedTraceLeaf K δ hδ0 hδ4 f π st ≤ expectedTraceLeaf K δ hδ0 hδ4 g π st
  | q, m, .stop, st, hinv => hfg q m st hinv
  | _, m, .query e he h_unq h_free onT onF, st, hinv => by
      simp only [expectedTraceLeaf]
      have hp0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob e := le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos e he)
      have hp1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob e := sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one e he)
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (expectedTraceLeaf_mono_inv δ hδ0 hδ4 hfg onT (stepState K m e st)
            (traceInv_step_true K hinv he h_unq h_free)) hp0)
        (mul_le_mul_of_nonneg_left
          (expectedTraceLeaf_mono_inv δ hδ0 hδ4 hfg onF st
            (traceInv_step_false K hinv he)) hp1)
  | _, _, .rand weights h_nonneg _ br, st, hinv => by
      simp only [expectedTraceLeaf]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (expectedTraceLeaf_mono_inv δ hδ0 hδ4 hfg (br i) st hinv) (h_nonneg i)

/-- **Theorem 4(1) (Zero false positives):** If `alphaIS K ≤ t`, then `probGoodSetGt K δ t π' = 0`
    for every feasible randomized QC policy `π'`. -/
theorem probGoodSetGt_eq_zero_of_alphaIS_le (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {t : ℚ} (hα : (K.alphaIS : ℚ) ≤ t) (π : RandQCPolicy (GK K) ∅ ∅) :
    probGoodSetGt K δ hδ0 hδ4 t π = 0 := by
  unfold probGoodSetGt
  apply le_antisymm
  · calc expectedTraceLeaf K δ hδ0 hδ4
          (fun _ st => if t < ((goodSet st).card : ℚ) then 1 else 0) π (initTraceState)
        ≤ expectedTraceLeaf K δ hδ0 hδ4 (fun _ _ => 0) π (initTraceState) := by
          refine expectedTraceLeaf_mono_inv K δ hδ0 hδ4 ?_ π (initTraceState) (traceInv_init K)
          intro _ _ st hinv
          have hle : ((goodSet st).card : ℚ) ≤ (K.alphaIS : ℚ) := by
            exact_mod_cast K.card_le_alphaIS hinv.hgood_indep
          have hnot : ¬ (t < ((goodSet st).card : ℚ)) := by linarith
          simp [hnot]
      _ = 0 := expectedTraceLeaf_const K δ hδ0 hδ4 0 π _
  · calc (0 : ℚ) = expectedTraceLeaf K δ hδ0 hδ4 (fun _ _ => 0) π (initTraceState) :=
          (expectedTraceLeaf_const K δ hδ0 hδ4 0 π _).symm
      _ ≤ expectedTraceLeaf K δ hδ0 hδ4
          (fun _ st => if t < ((goodSet st).card : ℚ) then 1 else 0) π (initTraceState) := by
          refine expectedTraceLeaf_mono_inv K δ hδ0 hδ4 ?_ π (initTraceState) (traceInv_init K)
          intro _ _ st _
          split_ifs <;> norm_num

/-- **Theorem 4(1) (Expected size upper bound):** `E[|𝒢'(π')|] ≤ alphaIS K`. -/
theorem expectedGoodSetSize_le_alphaIS (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (π : RandQCPolicy (GK K) ∅ ∅) :
    expectedGoodSetSize K δ hδ0 hδ4 π ≤ (K.alphaIS : ℚ) := by
  unfold expectedGoodSetSize
  calc expectedTraceLeaf K δ hδ0 hδ4 (fun _ st => ((goodSet st).card : ℚ)) π (initTraceState)
      ≤ expectedTraceLeaf K δ hδ0 hδ4 (fun _ _ => (K.alphaIS : ℚ)) π (initTraceState) := by
        refine expectedTraceLeaf_mono_inv K δ hδ0 hδ4 ?_ π (initTraceState) (traceInv_init K)
        intro _ _ st hinv
        exact_mod_cast K.card_le_alphaIS hinv.hgood_indep
    _ = (K.alphaIS : ℚ) := expectedTraceLeaf_const K δ hδ0 hδ4 _ π _

/-- Markov lower bound for one-sided RP extraction:
    `E[|𝒢'(π')|] ≤ β n + (1 - β) n * Pr[|𝒢'(π')| > β n]`. -/
theorem expectedGoodSetSize_le_markov (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (β : ℚ) (π : RandQCPolicy (GK K) ∅ ∅) :
    expectedGoodSetSize K δ hδ0 hδ4 π ≤
      β * (Fintype.card V_K : ℚ) +
      (1 - β) * (Fintype.card V_K : ℚ) *
        probGoodSetGt K δ hδ0 hδ4 (β * (Fintype.card V_K : ℚ)) π := by
  unfold expectedGoodSetSize probGoodSetGt
  have hrhs :
      β * (Fintype.card V_K : ℚ) +
      (1 - β) * (Fintype.card V_K : ℚ) *
        expectedTraceLeaf K δ hδ0 hδ4
          (fun _ st => if β * (Fintype.card V_K : ℚ) < ((goodSet st).card : ℚ) then 1 else 0)
          π (initTraceState) =
      expectedTraceLeaf K δ hδ0 hδ4
        (fun _ st => β * (Fintype.card V_K : ℚ) +
          (1 - β) * (Fintype.card V_K : ℚ) *
            (if β * (Fintype.card V_K : ℚ) < ((goodSet st).card : ℚ) then 1 else 0))
        π (initTraceState) := by
    rw [expectedTraceLeaf_add, expectedTraceLeaf_const, expectedTraceLeaf_mul_const]
  rw [hrhs]
  refine expectedTraceLeaf_mono_inv K δ hδ0 hδ4 ?_ π (initTraceState) (traceInv_init K)
  intro _ _ st _
  have hle_n : ((goodSet st).card : ℚ) ≤ (Fintype.card V_K : ℚ) := by
    exact_mod_cast Finset.card_le_univ (goodSet st)
  have hn0 : (0 : ℚ) ≤ (Fintype.card V_K : ℚ) := Nat.cast_nonneg _
  split_ifs with hgt
  · linarith
  · linarith

/-! #### Pointwise Sample-Path Charge Decomposition (Step 1 of Theorem 4) -/

/-- Gadget payoff proxy `Y_v`: `1` if no risky edge of `G_v` is in `m`, else `w * |m ∩ risky(G_v)|`. -/
def gadgetY (δ : ℚ) (m : Finset (Sym2 (GV K))) (v : V_K) : ℚ :=
  let mr := m.filter (fun e => gadgetOwner K e = some v)
  if mr.card = 0 then 1 else wParam δ * (mr.card : ℚ)

/-- Bridge-component matching upper bound: `|m ∩ B_u| ≤ 3 - (r_u - 1)`. -/
lemma bridge_matching_bound (h_cubic : ∀ v : V_K, K.degree v = 3)
    {m : Finset (Sym2 (GV K))} (hm_match : IsMatching m) (u : V_K) :
    ((m.filter (fun e => bridgeCompOf K e = some u)).card : ℚ) ≤
      3 - ((rCount K m u - 1 : ℕ) : ℚ) := by
  set Mb := m.filter (fun e => bridgeCompOf K e = some u)
  set Mr := m.filter (fun e => bridgeTarget K e = some u)
  -- Bound 1: Mb.card ≤ 3 via injection to {c d | d.snd = u}
  let bridgeVert (e : Sym2 (GV K)) : GV K :=
    match classifyEdge K e with
    | .bridgeY d => .c d
    | .bridgeX d => .c d
    | _ => .x u
  have hbv_mem : ∀ e ∈ Mb, bridgeVert e ∈ e ∧
      bridgeVert e ∈ (Finset.univ.filter (fun d : K.Dart => d.snd = u)).image GV.c := by
    intro e he
    have hcomp : bridgeCompOf K e = some u := (Finset.mem_filter.1 he).2
    unfold bridgeCompOf at hcomp
    cases hc : classifyEdge K e <;> simp [hc] at hcomp
    · rename_i d
      have heeq : e = eBridgeY K d := classifyEdge_eq_bridgeY K hc
      subst heeq
      exact ⟨by simp only [bridgeVert, classifyEdge_eBridgeY]; simp [eBridgeY],
             Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcomp⟩,
               by simp [bridgeVert]⟩⟩
    · rename_i d
      have heeq : e = eBridgeX K d := classifyEdge_eq_bridgeX K hc
      subst heeq
      exact ⟨by simp only [bridgeVert, classifyEdge_eBridgeX]; simp [eBridgeX],
             Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcomp⟩,
               by simp [bridgeVert]⟩⟩
  have hMb_le_3 : Mb.card ≤ 3 := by
    have hinj : Set.InjOn bridgeVert Mb := by
      intro e₁ h₁ e₂ h₂ hEq
      by_contra hne
      have hm1 : e₁ ∈ m := (Finset.mem_filter.1 h₁).1
      have hm2 : e₂ ∈ m := (Finset.mem_filter.1 h₂).1
      exact hm_match e₁ hm1 e₂ hm2 hne (bridgeVert e₁) (hbv_mem e₁ h₁).1 (hEq ▸ (hbv_mem e₂ h₂).1)
    have hcard := Finset.card_le_card_of_injOn bridgeVert (fun e he => (hbv_mem e he).2) hinj
    have htarget : ((Finset.univ.filter (fun d : K.Dart => d.snd = u)).image GV.c).card = 3 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), card_darts_snd_eq, h_cubic u]
    omega
  -- Bound 2: Mb.card + Mr.card ≤ 4 via injection to {x u} ∪ {y d | d.snd = u}
  let portVert (e : Sym2 (GV K)) : GV K :=
    match classifyEdge K e with
    | .bridgeY d => .y d
    | .bridgeX _ => .x u
    | .riskyA _ => .x u
    | .outPort d => .y d
    | _ => .x u
  let ports : Finset (GV K) :=
    insert (.x u) ((Finset.univ.filter (fun d : K.Dart => d.snd = u)).image GV.y)
  have hpv_mem : ∀ e ∈ Mb ∪ Mr, portVert e ∈ e ∧ portVert e ∈ ports := by
    intro e he
    simp only [Finset.mem_union] at he
    rcases he with he | he
    · have hcomp : bridgeCompOf K e = some u := (Finset.mem_filter.1 he).2
      unfold bridgeCompOf at hcomp
      cases hc : classifyEdge K e <;> simp [hc] at hcomp
      · rename_i d
        have heeq : e = eBridgeY K d := classifyEdge_eq_bridgeY K hc
        subst heeq
        exact ⟨by simp only [portVert, classifyEdge_eBridgeY]; simp [eBridgeY],
               Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcomp⟩,
                 by simp [portVert]⟩)⟩
      · rename_i d
        have heeq : e = eBridgeX K d := classifyEdge_eq_bridgeX K hc
        subst heeq
        exact ⟨by simp only [portVert, classifyEdge_eBridgeX]; simp [eBridgeX, hcomp],
               by simp only [portVert, classifyEdge_eBridgeX]; exact Finset.mem_insert_self _ _⟩
    · have hbt : bridgeTarget K e = some u := (Finset.mem_filter.1 he).2
      unfold bridgeTarget at hbt
      cases hc : classifyEdge K e <;> simp [hc] at hbt
      · rename_i v
        subst hbt
        have heeq : e = eA K v := classifyEdge_eq_riskyA K hc
        subst heeq
        exact ⟨by simp only [portVert, classifyEdge_eA]; simp [eA],
               by simp only [portVert, classifyEdge_eA]; exact Finset.mem_insert_self _ _⟩
      · rename_i d
        have heeq : e = eOut K d := classifyEdge_eq_outPort K hc
        subst heeq
        exact ⟨by simp only [portVert, classifyEdge_eOut]; simp [eOut],
               Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbt⟩,
                 by simp [portVert]⟩)⟩
  have hdisj : Disjoint Mb Mr := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hc1 := (Finset.mem_filter.1 h1).2
    have hc2 := (Finset.mem_filter.1 h2).2
    unfold bridgeCompOf at hc1
    unfold bridgeTarget at hc2
    cases hc : classifyEdge K e <;> simp [hc] at hc1 hc2
  have hMbMr_le_4 : Mb.card + Mr.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hinj : Set.InjOn portVert ((Mb ∪ Mr : Finset (Sym2 (GV K))) : Set (Sym2 (GV K))) := by
      intro e₁ h₁ e₂ h₂ hEq
      have h₁' : e₁ ∈ Mb ∪ Mr := Finset.mem_coe.1 h₁
      have h₂' : e₂ ∈ Mb ∪ Mr := Finset.mem_coe.1 h₂
      by_contra hne
      have hm1 : e₁ ∈ m := by
        rcases Finset.mem_union.1 h₁' with h₁' | h₁' <;> exact (Finset.mem_filter.1 h₁').1
      have hm2 : e₂ ∈ m := by
        rcases Finset.mem_union.1 h₂' with h₂' | h₂' <;> exact (Finset.mem_filter.1 h₂').1
      exact hm_match e₁ hm1 e₂ hm2 hne (portVert e₁) (hpv_mem e₁ h₁').1 (hEq ▸ (hpv_mem e₂ h₂').1)
    have hcard := Finset.card_le_card_of_injOn portVert (fun e he => (hpv_mem e he).2) hinj
    have hports : ports.card = 4 := by
      have hxnot : GV.x u ∉ (Finset.univ.filter (fun d : K.Dart => d.snd = u)).image GV.y := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro d _ h; cases h
      have h1 : ports.card = ((Finset.univ.filter (fun d : K.Dart => d.snd = u)).image GV.y).card + 1 :=
        Finset.card_insert_of_notMem hxnot
      rw [h1, Finset.card_image_of_injective _ (fun _ _ h => by injection h), card_darts_snd_eq,
          h_cubic u]
    omega
  have hnat : Mb.card + (rCount K m u - 1) ≤ 3 := by
    have hMr : Mr.card = rCount K m u := rfl
    omega
  have hq : (Mb.card : ℚ) + ((rCount K m u - 1 : ℕ) : ℚ) ≤ 3 := by exact_mod_cast hnat
  linarith

/-- Pointwise sample-path bound (Equation (7) of Stage 2):
    `w(m) ≤ 4n + ∑ v, (Y_v - 1 - D_v)` at every valid leaf `(m, st)`. -/
lemma leaf_weight_bound (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {q m : Finset (Sym2 (GV K))} {st : TraceState V_K} (hinv : TraceInv K q m st) :
    ∑ e ∈ m, (gkQC K δ hδ0 hδ4).weight e ≤
      4 * (Fintype.card V_K : ℚ) +
      ∑ v : V_K, (gadgetY K δ m v - 1 - (st.D v : ℚ)) := by
  have hm_E : m ⊆ (GK K).edgeFinset := Finset.Subset.trans hinv.hm_sub_q hinv.hq_sub_E
  -- Partition `m` into: per-gadget (core + risky) and per-bridge-component safe edges
  let mg (v : V_K) : Finset (Sym2 (GV K)) :=
    m.filter (fun e => gadgetOwner K e = some v ∨ e = eCore K v)
  let mb (u : V_K) : Finset (Sym2 (GV K)) :=
    m.filter (fun e => bridgeCompOf K e = some u)
  let part : Finset (V_K ⊕ V_K) := Finset.univ
  let block : V_K ⊕ V_K → Finset (Sym2 (GV K))
    | Sum.inl v => mg v
    | Sum.inr u => mb u
  have hm_part : m = part.biUnion block := by
    ext e
    simp only [part, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hem
      have hne : classifyEdge K e ≠ .other := (mem_gk_edgeFinset_iff K).1 (hm_E hem)
      cases hc : classifyEdge K e
      · rename_i v; exact ⟨Sum.inl v, Finset.mem_filter.2 ⟨hem, Or.inr (classifyEdge_eq_core K hc)⟩⟩
      · rename_i v; exact ⟨Sum.inl v, Finset.mem_filter.2 ⟨hem, Or.inl (by simp [gadgetOwner, hc])⟩⟩
      · rename_i v; exact ⟨Sum.inl v, Finset.mem_filter.2 ⟨hem, Or.inl (by simp [gadgetOwner, hc])⟩⟩
      · rename_i d; exact ⟨Sum.inl d.fst, Finset.mem_filter.2 ⟨hem, Or.inl (by simp [gadgetOwner, hc])⟩⟩
      · rename_i d; exact ⟨Sum.inr d.snd, Finset.mem_filter.2 ⟨hem, by simp [bridgeCompOf, hc]⟩⟩
      · rename_i d; exact ⟨Sum.inr d.snd, Finset.mem_filter.2 ⟨hem, by simp [bridgeCompOf, hc]⟩⟩
      · exact (hne hc).elim
    · rintro ⟨x, hx⟩
      cases x with
      | inl v => exact (Finset.mem_filter.1 hx).1
      | inr u => exact (Finset.mem_filter.1 hx).1
  have hdisj : Set.PairwiseDisjoint (part : Set (V_K ⊕ V_K)) block := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro e hx hy
    cases x <;> cases y
    · rename_i v₁ v₂
      simp only [block, mg, Finset.mem_filter] at hx hy
      rcases hx.2 with h1 | rfl <;> rcases hy.2 with h2 | h2
      · rw [h1] at h2; exact hxy (congrArg Sum.inl (Option.some.inj h2))
      · subst h2; simp [gadgetOwner] at h1
      · simp [gadgetOwner] at h2
      · have hce := congrArg (classifyEdge K) h2
        simp only [classifyEdge_core, EdgeKind.core.injEq] at hce
        exact hxy (congrArg Sum.inl hce)
    · rename_i v u
      simp only [block, mg, mb, Finset.mem_filter] at hx hy
      rcases hx.2 with h1 | rfl
      · unfold gadgetOwner at h1; unfold bridgeCompOf at hy
        cases hc : classifyEdge K e <;> simp [hc] at h1 hy
      · simp [bridgeCompOf] at hy
    · rename_i u v
      simp only [block, mg, mb, Finset.mem_filter] at hx hy
      rcases hy.2 with h2 | rfl
      · unfold gadgetOwner at h2; unfold bridgeCompOf at hx
        cases hc : classifyEdge K e <;> simp [hc] at h2 hx
      · simp [bridgeCompOf] at hx
    · rename_i u₁ u₂
      simp only [block, mb, Finset.mem_filter] at hx hy
      rw [hx.2] at hy
      exact hxy (congrArg Sum.inr (Option.some.inj hy.2))
  have hsum_split : ∑ e ∈ m, (gkQC K δ hδ0 hδ4).weight e =
      (∑ v : V_K, ∑ e ∈ mg v, (gkQC K δ hδ0 hδ4).weight e) +
      (∑ u : V_K, ∑ e ∈ mb u, (gkQC K δ hδ0 hδ4).weight e) := by
    conv_lhs => rw [hm_part]
    rw [Finset.sum_biUnion hdisj]
    exact Fintype.sum_sum_type _
  -- Bound per-gadget sum by `gadgetY K δ m v`
  have hmg_le : ∀ v : V_K, ∑ e ∈ mg v, (gkQC K δ hδ0 hδ4).weight e ≤ gadgetY K δ m v := by
    intro v
    let mr := m.filter (fun e => gadgetOwner K e = some v)
    by_cases hmr : mr.card = 0
    · have hmr_empty : mr = ∅ := Finset.card_eq_zero.1 hmr
      have hsub_core : mg v ⊆ {eCore K v} := by
        intro e he
        simp only [mg, Finset.mem_filter] at he
        rcases he.2 with hown | rfl
        · have hmem : e ∈ mr := Finset.mem_filter.2 ⟨he.1, hown⟩
          rw [hmr_empty] at hmem; exact (Finset.notMem_empty e hmem).elim
        · exact Finset.mem_singleton_self _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_core
        (fun e _ _ => by change 0 ≤ gkWeight K δ e; unfold gkWeight; split_ifs; exact le_of_lt (wParam_pos hδ0 hδ4); norm_num)
      have hwc : gkWeight K δ (eCore K v) = 1 := by simp [gkWeight, isRiskyEdge]
      rw [Finset.sum_singleton, hwc] at hle
      unfold gadgetY; simp only [mr, hmr, ↓reduceIte]; exact hle
    · -- `mr` is nonempty, so `eCore K v ∉ m` (every risky edge of `G_v` touches `a v` or `b v`)
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hmr)
      have he₀_m : e₀ ∈ m := (Finset.mem_filter.1 he₀).1
      have he₀_own : gadgetOwner K e₀ = some v := (Finset.mem_filter.1 he₀).2
      have hcore_not : eCore K v ∉ m := by
        intro hcm
        unfold gadgetOwner at he₀_own
        cases hc : classifyEdge K e₀ <;> simp [hc] at he₀_own
        · rename_i v'; subst v'
          have heq := classifyEdge_eq_riskyA K hc
          subst heq
          have hne : eA K v ≠ eCore K v := fun h => by
            have := congrArg (classifyEdge K) h; simp at this
          exact hinv.hm_match (eA K v) he₀_m (eCore K v) hcm hne (.a v)
            (by simp [eA]) (by simp [eCore])
        · rename_i v'; subst v'
          have heq := classifyEdge_eq_dummy K hc
          subst heq
          have hne : eDummy K v ≠ eCore K v := fun h => by
            have := congrArg (classifyEdge K) h; simp at this
          exact hinv.hm_match (eDummy K v) he₀_m (eCore K v) hcm hne (.b v)
            (by simp [eDummy]) (by simp [eCore])
        · rename_i d; subst he₀_own
          have heq := classifyEdge_eq_outPort K hc
          subst heq
          have hne : eOut K d ≠ eCore K d.fst := fun h => by
            have := congrArg (classifyEdge K) h; simp at this
          exact hinv.hm_match (eOut K d) he₀_m (eCore K d.fst) hcm hne (.b d.fst)
            (by simp [eOut]) (by simp [eCore])
      have hmg_eq : mg v = mr := by
        ext e
        simp only [mg, mr, Finset.mem_filter]
        constructor
        · rintro ⟨hem, hown | rfl⟩
          · exact ⟨hem, hown⟩
          · exact (hcore_not hem).elim
        · rintro ⟨hem, hown⟩
          exact ⟨hem, Or.inl hown⟩
      rw [hmg_eq]
      have hw_eq : ∀ e ∈ mr, (gkQC K δ hδ0 hδ4).weight e = wParam δ := by
        intro e he
        have hown : gadgetOwner K e = some v := (Finset.mem_filter.1 he).2
        have hrisky : isRiskyEdge K e = true := by
          unfold gadgetOwner at hown; unfold isRiskyEdge
          cases hc : classifyEdge K e <;> simp [hc] at hown ⊢
        simp [gkQC, gkWeight, hrisky]
      rw [Finset.sum_congr rfl hw_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp [gadgetY, mr, hmr]
  -- Bound per-bridge sum by `3 - (r_u - 1)`
  have hmb_le : ∀ u : V_K,
      ∑ e ∈ mb u, (gkQC K δ hδ0 hδ4).weight e ≤ 3 - ((rCount K m u - 1 : ℕ) : ℚ) := by
    intro u
    have hw1 : ∀ e ∈ mb u, (gkQC K δ hδ0 hδ4).weight e = 1 := by
      intro e he
      have hcomp : bridgeCompOf K e = some u := (Finset.mem_filter.1 he).2
      have hnr : isRiskyEdge K e = false := by
        unfold bridgeCompOf at hcomp; unfold isRiskyEdge
        cases hc : classifyEdge K e <;> simp [hc] at hcomp ⊢
      simp [gkQC, gkWeight, hnr]
    rw [Finset.sum_congr rfl hw1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact bridge_matching_bound K h_cubic hinv.hm_match u
  -- Combine all sums using `hinv.hD_sum`
  have hsum_D : (∑ u : V_K, ((rCount K m u - 1 : ℕ) : ℚ)) = ∑ v : V_K, (st.D v : ℚ) := by
    exact_mod_cast hinv.hD_sum
  calc ∑ e ∈ m, (gkQC K δ hδ0 hδ4).weight e
      = (∑ v : V_K, ∑ e ∈ mg v, (gkQC K δ hδ0 hδ4).weight e) +
        (∑ u : V_K, ∑ e ∈ mb u, (gkQC K δ hδ0 hδ4).weight e) := hsum_split
    _ ≤ (∑ v : V_K, gadgetY K δ m v) +
        (∑ u : V_K, (3 - ((rCount K m u - 1 : ℕ) : ℚ))) :=
        add_le_add (Finset.sum_le_sum fun v _ => hmg_le v)
                   (Finset.sum_le_sum fun u _ => hmb_le u)
    _ = 4 * (Fintype.card V_K : ℚ) +
        ∑ v : V_K, (gadgetY K δ m v - 1 - (st.D v : ℚ)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hsum_D, mul_one]
        ring

/-! #### Single-Vertex Supermartingale Potential `Φ_v` (Steps 2 & 3 of Theorem 4) -/

/-- All 4 `b`-edges of gadget `G_v`. -/
def bEdgesOf (v : V_K) : Finset (Sym2 (GV K)) :=
  insert (eDummy K v) ((Finset.univ.filter (fun d : K.Dart => d.fst = v)).image (eOut K))

lemma mem_bEdgesOf_iff (v : V_K) (e : Sym2 (GV K)) :
    e ∈ bEdgesOf K v ↔ isBEdge K v e = true := by
  simp only [bEdgesOf, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (rfl | ⟨d, hd, rfl⟩)
    · simp [isBEdge]
    · simp [isBEdge, hd]
  · intro hb
    unfold isBEdge at hb
    cases hc : classifyEdge K e <;> simp [hc] at hb
    · subst hb; left; exact classifyEdge_eq_dummy K hc
    · rename_i d; right; exact ⟨d, hb, (classifyEdge_eq_outPort K hc).symm⟩

lemma card_bEdgesOf (h_cubic : ∀ v : V_K, K.degree v = 3) (v : V_K) :
    (bEdgesOf K v).card = 4 := by
  unfold bEdgesOf
  have hnot : eDummy K v ∉ (Finset.univ.filter (fun d : K.Dart => d.fst = v)).image (eOut K) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro d _ heq
    have := congrArg (classifyEdge K) heq
    simp at this
  have hinj : Function.Injective (eOut K) := by
    intro d₁ d₂ h
    have := congrArg (classifyEdge K) h
    simp at this
    exact this
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
      card_darts_fst_eq, h_cubic v]

/-- Unqueried `b`-edges of `G_v`. -/
def kB (q : Finset (Sym2 (GV K))) (v : V_K) : ℕ :=
  ((bEdgesOf K v).filter (fun e => e ∉ q)).card

/-- Indicator (`0` or `1`) that `eA K v` has not yet been queried. -/
def kA (q : Finset (Sym2 (GV K))) (v : V_K) : ℕ :=
  if eA K v ∈ q then 0 else 1

/-- Unqueried `b`-edges of `G_v` NOT targeting any vertex in `bl`. -/
def kU (q : Finset (Sym2 (GV K))) (v : V_K) (bl : Finset V_K) : ℕ :=
  ((bEdgesOf K v).filter (fun e => e ∉ q ∧ ∀ u ∈ bl, bridgeTarget K e ≠ some u)).card

/-- Whether `b_v` is already matched by a `b`-edge in `m`. -/
def bMatched (m : Finset (Sym2 (GV K))) (v : V_K) : Bool :=
  decide (∃ e ∈ m, isBEdge K v e = true)

/-- Supermartingale potential `Φ_v(q, m, st)` upper-bounding
    `E[Y_v - 1 - D_v - C(δ) * 1[status v = .good]]`. -/
def vertexPotential (δ : ℚ) (q m : Finset (Sym2 (GV K))) (st : TraceState V_K) (v : V_K) : ℚ :=
  match st.status v with
  | .fresh => 0
  | .good =>
      if bMatched K m v then
        2 * wParam δ - 1 - (st.D v : ℚ) - cParam δ
      else
        (wParam δ - 1 - (st.D v : ℚ) - cParam δ) + wParam δ * (1 - δ ^ kB K q v)
  | .badB =>
      if eA K v ∈ m then
        2 * wParam δ - 1 - (st.D v : ℚ)
      else
        (wParam δ - 1 - (st.D v : ℚ)) + wParam δ * (1 - δ ^ kA K q v)
  | .badA bl =>
      if bMatched K m v then
        2 * wParam δ - 1 - (st.D v : ℚ)
      else
        (wParam δ - 1 - (st.D v : ℚ)) + wParam δ * (1 - δ ^ kU K q v bl)

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma bEdge_has_b_mem {v : V_K} {e : Sym2 (GV K)} (hb : isBEdge K v e = true) :
    GV.b v ∈ e := by
  unfold isBEdge at hb
  cases hc : classifyEdge K e <;> simp [hc] at hb
  · subst hb; rw [classifyEdge_eq_dummy K hc]; simp [eDummy]
  · rename_i d; subst hb; rw [classifyEdge_eq_outPort K hc]; simp [eOut]

omit [Fintype V_K] [DecidableRel K.Adj] in
lemma risky_card_of_matching {m : Finset (Sym2 (GV K))} (hm : IsMatching m) (v : V_K) :
    (m.filter (fun e => gadgetOwner K e = some v)).card =
      (if eA K v ∈ m then 1 else 0) + (if bMatched K m v then 1 else 0) := by
  let mr := m.filter (fun e => gadgetOwner K e = some v)
  let mA := mr.filter (fun e => e = eA K v)
  let mB := mr.filter (fun e => isBEdge K v e = true)
  have hpart : mr = mA ∪ mB := by
    ext e
    simp only [mr, mA, mB, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hem, hown⟩
      by_cases h : e = eA K v
      · left; exact ⟨⟨hem, hown⟩, h⟩
      · right
        refine ⟨⟨hem, hown⟩, ?_⟩
        unfold gadgetOwner at hown
        unfold isBEdge
        cases hc : classifyEdge K e <;> simp [hc] at hown ⊢
        · subst hown; exact (h (classifyEdge_eq_riskyA K hc)).elim
        · exact hown
        · exact hown
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint mA mB := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have heq : e = eA K v := (Finset.mem_filter.1 h1).2
    have hb : isBEdge K v e = true := (Finset.mem_filter.1 h2).2
    rw [heq] at hb; simp [isBEdge] at hb
  have hmA_card : mA.card = if eA K v ∈ m then 1 else 0 := by
    by_cases h : eA K v ∈ m
    · have heq : mA = {eA K v} := by
        ext e; simp only [mA, mr, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨h, by simp [gadgetOwner]⟩, rfl⟩
      rw [heq, Finset.card_singleton]; simp [h]
    · have heq : mA = ∅ := by
        ext e; simp only [mA, mr, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hem, _⟩, rfl⟩; exact h hem
      rw [heq, Finset.card_empty]; simp [h]
  have hmB_card : mB.card = if bMatched K m v then 1 else 0 := by
    by_cases hb : bMatched K m v = true
    · simp only [bMatched, decide_eq_true_eq] at hb
      obtain ⟨e₀, he₀m, he₀b⟩ := hb
      have heq : mB = {e₀} := by
        ext e; simp only [mB, mr, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hem, _⟩, heb⟩
          by_contra hne
          exact hm e hem e₀ he₀m hne (.b v) (bEdge_has_b_mem K heb) (bEdge_has_b_mem K he₀b)
        · intro he_eq
          subst e
          have hown : gadgetOwner K e₀ = some v := by
            unfold isBEdge at he₀b; unfold gadgetOwner
            cases hc : classifyEdge K e₀ <;> simp [hc] at he₀b ⊢ <;> exact he₀b
          exact ⟨⟨he₀m, hown⟩, he₀b⟩
      rw [heq, Finset.card_singleton]
      have hbt : bMatched K m v = true := by simp [bMatched]; exact ⟨e₀, he₀m, he₀b⟩
      simp [hbt]
    · have hbf : bMatched K m v = false := Bool.eq_false_iff.2 hb
      have heq : mB = ∅ := by
        ext e; simp only [mB, mr, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hem, _⟩, heb⟩
        apply hb
        simp [bMatched]
        exact ⟨e, hem, heb⟩
      rw [heq, Finset.card_empty, hbf]; simp
  change mr.card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj, hmA_card, hmB_card]

lemma kB_le_four (h_cubic : ∀ v : V_K, K.degree v = 3) (q : Finset (Sym2 (GV K))) (v : V_K) :
    kB K q v ≤ 4 := by
  calc kB K q v ≤ (bEdgesOf K v).card := Finset.card_filter_le _ _
    _ = 4 := card_bEdgesOf K h_cubic v

lemma kU_le_three (h_cubic : ∀ v : V_K, K.degree v = 3) (q : Finset (Sym2 (GV K)))
    (v : V_K) {bl : Finset V_K} (hne : bl.Nonempty) (hadj : ∀ u ∈ bl, K.Adj v u) :
    kU K q v bl ≤ 3 := by
  obtain ⟨u₀, hu₀⟩ := hne
  let d₀ : K.Dart := ⟨(v, u₀), hadj u₀ hu₀⟩
  have hd₀_in : eOut K d₀ ∈ bEdgesOf K v := by
    rw [mem_bEdgesOf_iff]; simp [isBEdge, d₀, SGraph.Dart.fst]
  have hd₀_not : eOut K d₀ ∉ (bEdgesOf K v).filter
      (fun e => e ∉ q ∧ ∀ u ∈ bl, bridgeTarget K e ≠ some u) := by
    simp only [Finset.mem_filter, not_and]
    intro _ _ hfor
    exact hfor u₀ hu₀ (by simp [bridgeTarget, d₀, SGraph.Dart.snd])
  have hsub : (bEdgesOf K v).filter (fun e => e ∉ q ∧ ∀ u ∈ bl, bridgeTarget K e ≠ some u) ⊆
      (bEdgesOf K v).erase (eOut K d₀) := by
    intro e he
    refine Finset.mem_erase.2 ⟨fun h => hd₀_not (h ▸ he), (Finset.mem_filter.1 he).1⟩
  calc kU K q v bl ≤ ((bEdgesOf K v).erase (eOut K d₀)).card := Finset.card_le_card hsub
    _ = (bEdgesOf K v).card - 1 := Finset.card_erase_of_mem hd₀_in
    _ = 3 := by rw [card_bEdgesOf K h_cubic v]

/-- Core supermartingale induction for Theorem 4:
    for every fixed vertex `v : V_K` and every `RandQCPolicy (GK K) q m`,
    `E[Y_v - 1 - D_v - C(δ) * 1[status v = .good]] ≤ Φ_v(q, m, st)`. -/
lemma vertex_potential_bound (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (v : V_K) :
    ∀ {q m : Finset (Sym2 (GV K))} (π : RandQCPolicy (GK K) q m) (st : TraceState V_K),
      TraceInv K q m st →
      expectedTraceLeaf K δ hδ0 hδ4
        (fun m' st' => gadgetY K δ m' v - 1 - (st'.D v : ℚ) -
          if st'.status v = .good then cParam δ else 0)
        π st ≤
      vertexPotential K δ q m st v := by
  have hw0 : 0 < wParam δ := wParam_pos hδ0 hδ4
  have hw1 : wParam δ < 1 := wParam_lt_one hδ0 hδ4
  have hδ1 : δ ≤ 1 := by linarith
  have hδ0' : 0 ≤ δ := le_of_lt hδ0
  intro q m π
  induction π with
  | @stop q m =>
    intro st hinv
    simp only [expectedTraceLeaf]
    have hcard := risky_card_of_matching K hinv.hm_match v
    unfold vertexPotential gadgetY
    cases hst : st.status v with
    | fresh =>
      have hfr := hinv.hfresh v hst
      have h0 : (m.filter (fun e => gadgetOwner K e = some v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun e hem => hfr.1 e hem
      simp [h0, hfr.2]
    | good =>
      have heA : eA K v ∈ m := hinv.hgood v hst
      simp only [heA, ↓reduceIte] at hcard
      by_cases hb : bMatched K m v = true
      · simp only [hb, ↓reduceIte] at hcard ⊢
        rw [hcard]; norm_num; ring_nf; exact le_rfl
      · have hbf : bMatched K m v = false := Bool.eq_false_iff.2 hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hcard ⊢
        rw [hcard]
        have hpow : δ ^ kB K q v ≤ 1 := pow_le_one₀ hδ0' hδ1
        norm_num
        nlinarith
    | badB =>
      obtain ⟨e₀, he₀m, he₀b⟩ := hinv.hbadB v hst
      have hbt : bMatched K m v = true := by simp [bMatched]; exact ⟨e₀, he₀m, he₀b⟩
      simp only [hbt, ↓reduceIte] at hcard
      by_cases ha : eA K v ∈ m
      · simp only [ha, ↓reduceIte] at hcard ⊢
        rw [hcard]; simp; ring_nf; exact le_rfl
      · simp only [ha, ↓reduceIte] at hcard ⊢
        rw [hcard]
        have hpow : δ ^ kA K q v ≤ 1 := pow_le_one₀ hδ0' hδ1
        simp; nlinarith
    | badA bl =>
      have heA : eA K v ∈ m := (hinv.hbadA v bl hst).1
      simp only [heA, ↓reduceIte] at hcard
      by_cases hb : bMatched K m v = true
      · simp only [hb, ↓reduceIte] at hcard ⊢
        rw [hcard]; simp; ring_nf; exact le_rfl
      · have hbf : bMatched K m v = false := Bool.eq_false_iff.2 hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hcard ⊢
        rw [hcard]
        have hpow : δ ^ kU K q v bl ≤ 1 := pow_le_one₀ hδ0' hδ1
        simp; nlinarith
  | @rand q m k weights h_nonneg h_sum br ih =>
    intro st hinv
    simp only [expectedTraceLeaf]
    have hle : ∑ i, weights i *
        expectedTraceLeaf K δ hδ0 hδ4
          (fun m' st' => gadgetY K δ m' v - 1 - (st'.D v : ℚ) -
            if st'.status v = .good then cParam δ else 0) (br i) st ≤
        ∑ i, weights i * vertexPotential K δ q m st v :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i st hinv) (h_nonneg i)
    rw [← Finset.sum_mul, h_sum, one_mul] at hle
    exact hle
  | @query q m e he h_unq h_free onT onF ihT ihF =>
    intro st hinv
    simp only [expectedTraceLeaf]
    have hp0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob e := le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos e he)
    have hp1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob e := sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one e he)
    have hT := ihT (stepState K m e st) (traceInv_step_true K hinv he h_unq h_free)
    have hF := ihF st (traceInv_step_false K hinv he)
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hT hp0)
                                (mul_le_mul_of_nonneg_left hF hp1)) ?_
    -- Now prove the one-step supermartingale inequality:
    -- `p(e) * Φ_v(nextT) + (1 - p(e)) * Φ_v(nextF) ≤ Φ_v(cur)`
    by_cases hown : gadgetOwner K e = some v
    · -- Querying a risky edge of gadget `G_v` itself (`p(e) = 1 - δ`)
      have hrisky : isRiskyEdge K e = true := by
        unfold gadgetOwner at hown; unfold isRiskyEdge
        cases hc : classifyEdge K e <;> simp [hc] at hown ⊢
      have hpe : (gkQC K δ hδ0 hδ4).prob e = 1 - δ := by simp [gkQC, gkProb, hrisky]
      rw [hpe]
      have h1pe : 1 - (1 - δ) = δ := by ring
      rw [h1pe]
      cases hst : st.status v with
      | fresh =>
        -- Φ_v(cur) = 0, Φ_v(nextF) = 0; show Φ_v(nextT) ≤ 0
        have hF0 : vertexPotential K δ (insert e q) m st v = 0 := by
          simp [vertexPotential, hst]
        rw [hF0, mul_zero, add_zero]
        have hcur0 : vertexPotential K δ q m st v = 0 := by simp [vertexPotential, hst]
        rw [hcur0]
        suffices hT0 : vertexPotential K δ (insert e q) (insert e m) (stepState K m e st) v ≤ 0 by
          nlinarith
        have hst_step : (stepState K m e st).status v =
            if e = eA K v then
              let bl := (K.neighborFinset v).filter (fun u => 1 ≤ rCount K m u)
              if bl = ∅ then .good else .badA bl
            else .badB := by
          simp only [stepState, hown, hst, ↓reduceIte]
          split_ifs <;> simp
        have hD_nonneg : (0 : ℚ) ≤ ((stepState K m e st).D v : ℚ) := Nat.cast_nonneg _
        by_cases heA : e = eA K v
        · -- `e = eA K v` succeeded!
          have hbF : bMatched K (insert e m) v = false := by
            simp only [bMatched, decide_eq_false_iff_not, not_exists, not_and]
            intro f hf hfb
            simp only [Finset.mem_insert] at hf
            rcases hf with rfl | hf
            · rw [heA] at hfb; simp [isBEdge] at hfb
            · have hfown : gadgetOwner K f = some v := by
                unfold isBEdge at hfb; unfold gadgetOwner
                cases hc : classifyEdge K f <;> simp [hc] at hfb ⊢ <;> exact hfb
              exact (hinv.hfresh v hst).1 f hf hfown
          set bl := (K.neighborFinset v).filter (fun u => 1 ≤ rCount K m u)
          by_cases hbl : bl = ∅
          · have hst' : (stepState K m e st).status v = .good := by
              rw [hst_step]; simp only [heA, hbl, ↓reduceIte]
            unfold vertexPotential
            rw [hst', hbF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hkB4 : kB K (insert e q) v ≤ 4 := kB_le_four K h_cubic _ v
            have hpow : δ ^ 4 ≤ δ ^ kB K (insert e q) v := pow_le_pow_of_le_one hδ0' hδ1 hkB4
            have hcdef : cParam δ = wParam δ * (2 - δ ^ 4) - 1 := rfl
            nlinarith
          · have hst' : (stepState K m e st).status v = .badA bl := by
              rw [hst_step]; simp only [heA, hbl, ↓reduceIte]
            unfold vertexPotential
            rw [hst', hbF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hkU3 : kU K (insert e q) v bl ≤ 3 :=
              kU_le_three K h_cubic _ v (Finset.nonempty_iff_ne_empty.2 hbl)
                (fun u hu => (K.mem_neighborFinset).1 (Finset.mem_filter.1 hu).1)
            have hpow : δ ^ 3 ≤ δ ^ kU K (insert e q) v bl := pow_le_pow_of_le_one hδ0' hδ1 hkU3
            have hneg := threshold_three_neg hδ0 hδ4
            nlinarith
        · -- A `b`-edge of `G_v` succeeded first!
          have hst' : (stepState K m e st).status v = .badB := by
            simp only [hst_step, heA, ↓reduceIte]
          have ha_not : eA K v ∉ insert e m := by
            simp only [Finset.mem_insert, not_or]
            refine ⟨Ne.symm heA, fun hmA => (hinv.hfresh v hst).1 (eA K v) hmA (by simp [gadgetOwner])⟩
          unfold vertexPotential
          rw [hst']
          simp only [ha_not, ↓reduceIte]
          have hkA1 : kA K (insert e q) v ≤ 1 := by unfold kA; split_ifs <;> omega
          have hpow : δ ^ 1 ≤ δ ^ kA K (insert e q) v := pow_le_pow_of_le_one hδ0' hδ1 hkA1
          rw [pow_one] at hpow
          have hneg := threshold_one_neg hδ0 hδ4
          nlinarith
      | good =>
        -- `a_v` already matched (`eA K v ∈ m`), so `e` must be an unqueried `b`-edge and `bMatched = false`
        have heA_m : eA K v ∈ m := hinv.hgood v hst
        have hne_eA : e ≠ eA K v := fun h => h_unq (hinv.hm_sub_q (h ▸ heA_m))
        have heB : isBEdge K v e = true := by
          unfold gadgetOwner at hown; unfold isBEdge
          cases hc : classifyEdge K e <;> simp [hc] at hown ⊢
          · subst hown; exact (hne_eA (classifyEdge_eq_riskyA K hc)).elim
          · exact hown
          · exact hown
        have hbF : bMatched K m v = false := by
          simp only [bMatched, decide_eq_false_iff_not, not_exists, not_and]
          intro f hf hfb
          exact h_free f hf (.b v) (bEdge_has_b_mem K heB) (bEdge_has_b_mem K hfb)
        have hbT : bMatched K (insert e m) v = true := by
          simp only [bMatched, decide_eq_true_eq]
          exact ⟨e, Finset.mem_insert_self _ _, heB⟩
        have hstT : (stepState K m e st).status v = .good := by
          simp [stepState, hown, hst]
        have hDT_ge : (st.D v : ℚ) ≤ ((stepState K m e st).D v : ℚ) := by
          simp only [stepState, hown, Function.update_self]
          exact_mod_cast Nat.le_add_right _ _
        -- `kB (insert e q) v + 1 = kB q v`
        have hkB_step : kB K q v = kB K (insert e q) v + 1 := by
          unfold kB
          have hmem : e ∈ (bEdgesOf K v).filter (fun f => f ∉ q) :=
            Finset.mem_filter.2 ⟨(mem_bEdgesOf_iff K v e).2 heB, h_unq⟩
          have heq : (bEdgesOf K v).filter (fun f => f ∉ insert e q) =
              ((bEdgesOf K v).filter (fun f => f ∉ q)).erase e := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or]
            tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          have hpos : 0 < ((bEdgesOf K v).filter (fun f => f ∉ q)).card :=
            Finset.card_pos.2 ⟨e, hmem⟩
          omega
        unfold vertexPotential
        rw [hstT, hst, hbT, hbF]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [hkB_step, pow_succ]
        nlinarith
      | badB =>
        -- `b_v` already matched, so `e` must be `eA K v` (unqueried, unmatched)
        obtain ⟨f₀, hf₀m, hf₀b⟩ := hinv.hbadB v hst
        have heA_eq : e = eA K v := by
          unfold gadgetOwner at hown
          cases hc : classifyEdge K e <;> simp [hc] at hown
          · rename_i v'; subst v'; exact classifyEdge_eq_riskyA K hc
          · rename_i v'; subst v'
            have hb : isBEdge K v e = true := by simp [isBEdge, hc]
            exact (h_free f₀ hf₀m (.b v) (bEdge_has_b_mem K hb) (bEdge_has_b_mem K hf₀b)).elim
          · rename_i d; subst hown
            have hb : isBEdge K d.fst e = true := by simp [isBEdge, hc]
            exact (h_free f₀ hf₀m (.b d.fst) (bEdge_has_b_mem K hb) (bEdge_has_b_mem K hf₀b)).elim
        have ha_not_m : eA K v ∉ m := fun hmA => h_unq (hinv.hm_sub_q (heA_eq ▸ hmA))
        have ha_in_T : eA K v ∈ insert e m := heA_eq ▸ Finset.mem_insert_self _ _
        have hstT : (stepState K m e st).status v = .badB := by simp [stepState, hown, hst]
        have hDT_ge : (st.D v : ℚ) ≤ ((stepState K m e st).D v : ℚ) := by
          simp only [stepState, hown, Function.update_self]
          exact_mod_cast Nat.le_add_right _ _
        have hkA_cur : kA K q v = 1 := by simp [kA, heA_eq ▸ h_unq]
        have hkA_F : kA K (insert e q) v = 0 := by
          have hm : eA K v ∈ insert e q := heA_eq ▸ Finset.mem_insert_self _ _
          simp [kA, hm]
        unfold vertexPotential
        rw [hstT, hst]
        simp only [ha_in_T, ha_not_m, ↓reduceIte, hkA_F, hkA_cur, pow_zero, pow_one, sub_self,
          mul_zero, add_zero]
        nlinarith
      | badA bl =>
        -- `a_v` already matched, so `e` is an unqueried `b`-edge of `G_v` and `bMatched = false`
        have heA_m : eA K v ∈ m := (hinv.hbadA v bl hst).1
        have hne_eA : e ≠ eA K v := fun h => h_unq (hinv.hm_sub_q (h ▸ heA_m))
        have heB : isBEdge K v e = true := by
          unfold gadgetOwner at hown; unfold isBEdge
          cases hc : classifyEdge K e <;> simp [hc] at hown ⊢
          · subst hown; exact (hne_eA (classifyEdge_eq_riskyA K hc)).elim
          · exact hown
          · exact hown
        have hbF : bMatched K m v = false := by
          simp only [bMatched, decide_eq_false_iff_not, not_exists, not_and]
          intro f hf hfb
          exact h_free f hf (.b v) (bEdge_has_b_mem K heB) (bEdge_has_b_mem K hfb)
        have hbT : bMatched K (insert e m) v = true := by
          simp only [bMatched, decide_eq_true_eq]
          exact ⟨e, Finset.mem_insert_self _ _, heB⟩
        have hstT : (stepState K m e st).status v = .badA bl := by simp [stepState, hown, hst]
        by_cases hhit : ∃ u ∈ bl, bridgeTarget K e = some u
        · -- Subcase 4b: `e ∈ L_v` targets a blocked neighbor `u ∈ bl`, so `D_v` increments by `1`!
          obtain ⟨u, hubl, hbt⟩ := hhit
          have hr_u : 1 ≤ rCount K m u := ((hinv.hbadA v bl hst).2.2 u hubl).2
          have hDT_inc : (stepState K m e st).D v = st.D v + 1 := by
            simp [stepState, hown, hbt, hr_u]
          have hkU_eq : kU K (insert e q) v bl = kU K q v bl := by
            unfold kU
            congr 1
            ext f
            simp only [Finset.mem_filter, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨hf, ⟨_, hfq⟩, hfor⟩; exact ⟨hf, hfq, hfor⟩
            · rintro ⟨hf, hfq, hfor⟩
              refine ⟨hf, ⟨fun hfe => hfor u hubl (hfe ▸ hbt), hfq⟩, hfor⟩
          unfold vertexPotential
          rw [hstT, hst]
          dsimp only
          rw [hbT, hbF, hDT_inc, hkU_eq]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
          have hpow : δ ^ kU K q v bl ≤ 1 := pow_le_one₀ hδ0' hδ1
          have hw_nonneg : 0 ≤ wParam δ * (1 - δ ^ kU K q v bl) :=
            mul_nonneg (le_of_lt hw0) (sub_nonneg.2 hpow)
          have h1δ : 0 ≤ 1 - δ := by linarith
          nlinarith
        · -- Subcase 4a: `e ∈ U_v` does not target `bl`, so `kU` drops by `1`!
          push Not at hhit
          have hDT_ge : (st.D v : ℚ) ≤ ((stepState K m e st).D v : ℚ) := by
            simp only [stepState, hown, Function.update_self]
            exact_mod_cast Nat.le_add_right _ _
          have hkU_step : kU K q v bl = kU K (insert e q) v bl + 1 := by
            unfold kU
            have hmem : e ∈ (bEdgesOf K v).filter
                (fun f => f ∉ q ∧ ∀ u ∈ bl, bridgeTarget K f ≠ some u) :=
              Finset.mem_filter.2 ⟨(mem_bEdgesOf_iff K v e).2 heB, h_unq, hhit⟩
            have heq : (bEdgesOf K v).filter
                (fun f => f ∉ insert e q ∧ ∀ u ∈ bl, bridgeTarget K f ≠ some u) =
                ((bEdgesOf K v).filter
                  (fun f => f ∉ q ∧ ∀ u ∈ bl, bridgeTarget K f ≠ some u)).erase e := by
              ext f
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or]
              tauto
            rw [heq, Finset.card_erase_of_mem hmem]
            have hpos : 0 < ((bEdgesOf K v).filter
                (fun f => f ∉ q ∧ ∀ u ∈ bl, bridgeTarget K f ≠ some u)).card :=
              Finset.card_pos.2 ⟨e, hmem⟩
            omega
          unfold vertexPotential
          rw [hstT, hst, hbT, hbF]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [hkU_step, pow_succ]
          nlinarith
    · -- Querying an edge NOT owned by `v`: `Φ_v` is completely unchanged on both branches!
      have hne_eA : e ≠ eA K v := fun h => hown (by rw [h]; simp [gadgetOwner])
      have hne_b : isBEdge K v e = false := by
        rw [Bool.eq_false_iff]
        intro hb
        apply hown
        unfold isBEdge at hb; unfold gadgetOwner
        cases hc : classifyEdge K e <;> simp [hc] at hb ⊢ <;> exact hb
      have hst_eq : (stepState K m e st).status v = st.status v := by
        unfold stepState
        cases ho : gadgetOwner K e with
        | none => rfl
        | some v' =>
          have hne : v ≠ v' := fun h => hown (h ▸ ho)
          dsimp only
          split_ifs <;> simp [Function.update, hne]
      have hD_eq : (stepState K m e st).D v = st.D v := by
        unfold stepState
        cases ho : gadgetOwner K e with
        | none => rfl
        | some v' =>
          have hne : v ≠ v' := fun h => hown (h ▸ ho)
          simp [Function.update, hne]
      have hb_eq : bMatched K (insert e m) v = bMatched K m v := by
        simp only [bMatched]
        congr 1
        refine propext ⟨?_, ?_⟩
        · rintro ⟨f, hf, hfb⟩
          simp only [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · rw [hne_b] at hfb; cases hfb
          · exact ⟨f, hf, hfb⟩
        · rintro ⟨f, hf, hfb⟩
          exact ⟨f, Finset.mem_insert_of_mem hf, hfb⟩
      have ha_eq : (eA K v ∈ insert e m) ↔ (eA K v ∈ m) := by
        simp [Finset.mem_insert, Ne.symm hne_eA]
      have hkB_eq : kB K (insert e q) v = kB K q v := by
        unfold kB; congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨hf, _, hfq⟩; exact ⟨hf, hfq⟩
        · rintro ⟨hf, hfq⟩
          refine ⟨hf, fun hfe => ?_, hfq⟩
          rw [mem_bEdgesOf_iff, hfe, hne_b] at hf; cases hf
      have hkA_eq : kA K (insert e q) v = kA K q v := by
        simp [kA, Finset.mem_insert, Ne.symm hne_eA]
      have hkU_eq : ∀ bl, kU K (insert e q) v bl = kU K q v bl := by
        intro bl
        unfold kU; congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨hf, ⟨_, hfq⟩, hfor⟩; exact ⟨hf, hfq, hfor⟩
        · rintro ⟨hf, hfq, hfor⟩
          refine ⟨hf, ⟨fun hfe => ?_, hfq⟩, hfor⟩
          rw [mem_bEdgesOf_iff, hfe, hne_b] at hf; cases hf
      have hphiT : vertexPotential K δ (insert e q) (insert e m) (stepState K m e st) v =
          vertexPotential K δ q m st v := by
        unfold vertexPotential
        rw [hst_eq, hD_eq, hb_eq, hkB_eq, hkA_eq]
        cases st.status v with
        | fresh => rfl
        | good => rfl
        | badB => simp [ha_eq]
        | badA bl => dsimp only; rw [hkU_eq bl]
      have hphiF : vertexPotential K δ (insert e q) m st v = vertexPotential K δ q m st v := by
        unfold vertexPotential
        rw [hkB_eq, hkA_eq]
        cases st.status v with
        | fresh => rfl
        | good => rfl
        | badB => rfl
        | badA bl => dsimp only; rw [hkU_eq bl]
      rw [hphiT, hphiF]
      exact le_of_eq (by ring)

/-- **Theorem 4(2) (Soundness):** For every feasible (possibly randomized) QC policy `π'` on `G(K)`,
    `QC(π') ≤ 4n + C(δ) * E[|𝒢'(π')|]`. -/
theorem soundness_bound (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (π : RandQCPolicy (GK K) ∅ ∅) :
    expectedQC (gkQC K δ hδ0 hδ4) π ≤
      4 * (Fintype.card V_K : ℚ) + cParam δ * expectedGoodSetSize K δ hδ0 hδ4 π := by
  have hqc_eq : expectedQC (gkQC K δ hδ0 hδ4) π =
      expectedTraceLeaf K δ hδ0 hδ4 (fun m _ => ∑ e ∈ m, (gkQC K δ hδ0 hδ4).weight e)
        π (initTraceState) :=
    (expectedTraceLeaf_eq_expectedLeaf K δ hδ0 hδ4 _ π _).symm
  rw [hqc_eq]
  have h1 : expectedTraceLeaf K δ hδ0 hδ4 (fun m _ => ∑ e ∈ m, (gkQC K δ hδ0 hδ4).weight e)
        π (initTraceState) ≤
      expectedTraceLeaf K δ hδ0 hδ4
        (fun m st => 4 * (Fintype.card V_K : ℚ) + ∑ v : V_K, (gadgetY K δ m v - 1 - (st.D v : ℚ)))
        π (initTraceState) := by
    refine expectedTraceLeaf_mono_inv K δ hδ0 hδ4 ?_ π (initTraceState) (traceInv_init K)
    intro _ _ _ hinv
    exact leaf_weight_bound K h_cubic δ hδ0 hδ4 hinv
  rw [expectedTraceLeaf_add, expectedTraceLeaf_const, expectedTraceLeaf_finset_sum] at h1
  have hperv : ∀ v : V_K,
      expectedTraceLeaf K δ hδ0 hδ4 (fun m st => gadgetY K δ m v - 1 - (st.D v : ℚ))
        π (initTraceState) ≤
      cParam δ * expectedTraceLeaf K δ hδ0 hδ4
        (fun _ st => if st.status v = .good then 1 else 0) π (initTraceState) := by
    intro v
    have hpot := vertex_potential_bound K h_cubic δ hδ0 hδ4 v π (initTraceState) (traceInv_init K)
    have hinit0 : vertexPotential K δ ∅ ∅ (initTraceState) v = 0 := by
      simp [vertexPotential, initTraceState]
    rw [hinit0, expectedTraceLeaf_sub] at hpot
    have hmul : expectedTraceLeaf K δ hδ0 hδ4
        (fun _ st => if st.status v = .good then cParam δ else 0) π (initTraceState) =
        cParam δ * expectedTraceLeaf K δ hδ0 hδ4
        (fun _ st => if st.status v = .good then 1 else 0) π (initTraceState) := by
      rw [← expectedTraceLeaf_mul_const]
      exact expectedTraceLeaf_congr K δ hδ0 hδ4 (fun _ st => by split_ifs <;> ring) π _
    linarith
  have hsum_good :
      ∑ v : V_K, expectedTraceLeaf K δ hδ0 hδ4
        (fun _ st => if st.status v = .good then 1 else 0) π (initTraceState) =
      expectedGoodSetSize K δ hδ0 hδ4 π := by
    rw [← expectedTraceLeaf_finset_sum]
    unfold expectedGoodSetSize
    exact expectedTraceLeaf_congr K δ hδ0 hδ4 (fun _ st => by simp [goodSet, Finset.sum_boole]) π _
  have hsum_le :
      ∑ v : V_K, expectedTraceLeaf K δ hδ0 hδ4 (fun m st => gadgetY K δ m v - 1 - (st.D v : ℚ))
        π (initTraceState) ≤
      ∑ v : V_K, cParam δ * expectedTraceLeaf K δ hδ0 hδ4
        (fun _ st => if st.status v = .good then 1 else 0) π (initTraceState) :=
    Finset.sum_le_sum fun v _ => hperv v
  rw [← Finset.mul_sum, hsum_good] at hsum_le
  exact le_trans h1 (add_le_add le_rfl hsum_le)

theorem opt_qc_le_soundness (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    OPT_QC (gkQC K δ hδ0 hδ4) ≤ 4 * (Fintype.card V_K : ℚ) + cParam δ * (K.alphaIS : ℚ) := by
  obtain ⟨π, hπ⟩ := exists_eq_OPT_QC (gkQC K δ hδ0 hδ4)
  rw [← hπ]
  have h1 := soundness_bound K h_cubic δ hδ0 hδ4 π
  have h2 := mul_le_mul_of_nonneg_left (expectedGoodSetSize_le_alphaIS K δ hδ0 hδ4 π)
    (le_of_lt (cParam_pos hδ0 hδ4))
  exact le_trans h1 (add_le_add le_rfl h2)

/-! ### Theorem 3: Completeness Policy `π_S` and Lower Bound -/

/-- Whether any neighbor `u ∈ N_K(v)` already has `r_u ≥ 1`. -/
def isBlocked (m : Finset (Sym2 (GV K))) (v : V_K) : Prop :=
  ∃ u ∈ K.neighborFinset v, 1 ≤ rCount K m u

instance instDecidableIsBlocked (m : Finset (Sym2 (GV K))) (v : V_K) :
    Decidable (isBlocked K m v) := by
  unfold isBlocked
  infer_instance

/-- Net gain contributed by vertex `v ∈ S` relative to keeping its safe core edge `(a_v, b_v)`. -/
def vertexNetGain (δ : ℚ) (m : Finset (Sym2 (GV K))) (v : V_K) : ℚ :=
  if eA K v ∈ m then
    if bMatched K m v then 2 * wParam δ - 1 else wParam δ - 1
  else
    0

/-- Number of distance-2 neighbors of `v₀` appearing strictly before `v₀` in list `l`. -/
def d2Before (v₀ : V_K) : List V_K → ℕ
  | [] => 0
  | v :: rest =>
      if v = v₀ then 0
      else (if ∃ u : V_K, K.Adj v₀ u ∧ K.Adj u v then 1 else 0) + d2Before v₀ rest

lemma d2Before_le_filter_length (v₀ : V_K) (l : List V_K) :
    d2Before K v₀ l ≤
      (l.filter (fun w => decide (w ≠ v₀ ∧ ∃ u : V_K, K.Adj v₀ u ∧ K.Adj u w))).length := by
  induction l with
  | nil => simp [d2Before]
  | cons v rest ih =>
    simp only [d2Before, List.filter_cons]
    by_cases hv : v = v₀
    · subst hv; simp
    · by_cases hd2 : ∃ u : V_K, K.Adj v₀ u ∧ K.Adj u v
      · have hcond : decide (v ≠ v₀ ∧ ∃ u : V_K, K.Adj v₀ u ∧ K.Adj u v) = true :=
          decide_eq_true ⟨hv, hd2⟩
        rw [hcond]
        simp only [hv, hd2, ↓reduceIte, List.length_cons]
        omega
      · have hcond : decide (v ≠ v₀ ∧ ∃ u : V_K, K.Adj v₀ u ∧ K.Adj u v) = false :=
          decide_eq_false (fun h => hd2 h.2)
        rw [hcond]
        simp only [hv, hd2, ↓reduceIte, Bool.false_eq_true, zero_add]
        exact ih

lemma d2Before_le_six (h_cubic : ∀ v : V_K, K.degree v = 3) (v₀ : V_K)
    {l : List V_K} (hnd : l.Nodup) : d2Before K v₀ l ≤ 6 := by
  let fl := l.filter (fun w => decide (w ≠ v₀ ∧ ∃ u : V_K, K.Adj v₀ u ∧ K.Adj u w))
  have hnd_fl : fl.Nodup := List.Nodup.filter _ hnd
  have hlen : fl.length = fl.toFinset.card := (List.toFinset_card_of_nodup hnd_fl).symm
  let target : Finset V_K :=
    (K.neighborFinset v₀).biUnion (fun u => (K.neighborFinset u).erase v₀)
  have hsub : fl.toFinset ⊆ target := by
    intro w hw
    simp only [fl, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
    rcases hw.2 with ⟨hne, u, h1, h2⟩
    simp only [target, Finset.mem_biUnion, Finset.mem_erase, K.mem_neighborFinset]
    exact ⟨u, h1, hne, h2⟩
  have htarget_le : target.card ≤ 6 := by
    calc target.card
        ≤ ∑ u ∈ K.neighborFinset v₀, ((K.neighborFinset u).erase v₀).card := Finset.card_biUnion_le
      _ = ∑ u ∈ K.neighborFinset v₀, 2 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hv0_mem : v₀ ∈ K.neighborFinset u := K.mem_neighborFinset.2 (K.symm (K.mem_neighborFinset.1 hu))
          rw [Finset.card_erase_of_mem hv0_mem]
          change K.degree u - 1 = 2
          rw [h_cubic u]
      _ = 6 := by
          rw [Finset.sum_const, smul_eq_mul]
          change K.degree v₀ * 2 = 6
          rw [h_cubic v₀]
  have h1 : d2Before K v₀ l ≤ fl.length := d2Before_le_filter_length K v₀ l
  have h2 : fl.toFinset.card ≤ target.card := Finset.card_le_card hsub
  omega

/-- Phase 1 invariant for the completeness policy `π_S` over an independent set `S`. -/
structure Phase1Inv (S : Finset V_K) (rem : List V_K)
    (q m : Finset (Sym2 (GV K))) : Prop where
  hm_sub_q : m ⊆ q
  hq_sub_E : q ⊆ (GK K).edgeFinset
  hm_match : IsMatching m
  hq_risky : ∀ e ∈ q, isRiskyEdge K e = true
  hq_owner_S : ∀ e ∈ q, ∀ v, gadgetOwner K e = some v → v ∈ S ∧ v ∉ rem
  hB_imp_A : ∀ v, bMatched K m v = true → eA K v ∈ m
  hr_le_one : ∀ u, rCount K m u ≤ 1

/-- Phase 2b invariant for matching all bridge vertices after core edges are done. -/
structure BridgePhaseInv (ds : List K.Dart) (q m : Finset (Sym2 (GV K))) : Prop where
  hm_sub_q : m ⊆ q
  hq_sub_E : q ⊆ (GK K).edgeFinset
  hm_match : IsMatching m
  hr_le_one : ∀ u, rCount K m u ≤ 1
  hq_disj_ds : ∀ d ∈ ds, eBridgeY K d ∉ q ∧ eBridgeX K d ∉ q
  hBX_imp_out : ∀ d : K.Dart, eBridgeX K d ∈ m → eOut K d ∈ m

/-- Phase 2a invariant for matching all safe core edges `(a_v, b_v)` of unactivated gadgets. -/
structure CorePhaseInv (vs : List V_K) (q m : Finset (Sym2 (GV K))) : Prop where
  hm_sub_q : m ⊆ q
  hq_sub_E : q ⊆ (GK K).edgeFinset
  hm_match : IsMatching m
  hq_no_bridge : ∀ e ∈ q, bridgeCompOf K e = none
  hq_core_not_vs : ∀ v ∈ vs, eCore K v ∉ q
  hB_imp_A : ∀ v, bMatched K m v = true → eA K v ∈ m
  hr_le_one : ∀ u, rCount K m u ≤ 1

lemma edge_mem_of_classify_other_ne {e : Sym2 (GV K)} (he : e ∈ (GK K).edgeFinset) :
    classifyEdge K e ≠ .other := (mem_gk_edgeFinset_iff K).1 he

/-- Phase 2b: deterministically match all remaining bridge vertices `c d` (`d ∈ ds`). -/
def safeBridgePhase : ∀ (ds : List K.Dart) (_hnd : ds.Nodup)
    (q m : Finset (Sym2 (GV K))), BridgePhaseInv K ds q m → RandQCPolicy (GK K) q m
  | [], _, _, _, _ => .stop
  | d :: rest, hnd, q, m, hinv =>
      have hd_not_rest : d ∉ rest := (List.nodup_cons.1 hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hd_unq : eBridgeY K d ∉ q ∧ eBridgeX K d ∉ q :=
        hinv.hq_disj_ds d List.mem_cons_self
      if hout : eOut K d ∈ m then
        -- `y d` is matched to `b d.fst`, so match `c d` to `x d.snd` via `eBridgeX K d`
        have hfree : edgeDisjointFrom (eBridgeX K d) m := by
          intro f hfm v hvX hvf
          have hfmE : f ∈ (GK K).edgeFinset := hinv.hq_sub_E (hinv.hm_sub_q hfm)
          have hne_other : classifyEdge K f ≠ .other := (mem_gk_edgeFinset_iff K).1 hfmE
          have hv_cases : v = .c d ∨ v = .x d.snd := by
            simpa [eBridgeX, Sym2.mem_iff] using hvX
          cases hc : classifyEdge K f with
          | other => exact hne_other hc
          | core w =>
            rw [classifyEdge_eq_core K hc] at hvf
            rcases hv_cases with rfl | rfl <;> simp [eCore] at hvf
          | dummy w =>
            rw [classifyEdge_eq_dummy K hc] at hvf
            rcases hv_cases with rfl | rfl <;> simp [eDummy] at hvf
          | outPort d' =>
            rw [classifyEdge_eq_outPort K hc] at hvf
            rcases hv_cases with rfl | rfl <;> simp [eOut] at hvf
          | bridgeY d' =>
            rw [classifyEdge_eq_bridgeY K hc] at hvf hfm
            rcases hv_cases with rfl | rfl
            · simp only [eBridgeY, Sym2.mem_iff, GV.c.injEq, reduceCtorEq, or_false] at hvf
              subst hvf; exact hd_unq.1 (hinv.hm_sub_q hfm)
            · simp [eBridgeY] at hvf
          | riskyA w =>
            rw [classifyEdge_eq_riskyA K hc] at hvf hfm
            rcases hv_cases with rfl | rfl
            · simp [eA] at hvf
            · simp only [eA, Sym2.mem_iff, reduceCtorEq, GV.x.injEq, false_or] at hvf
              subst hvf
              -- Both `eA K d.snd` and `eOut K d` are in `m` with `bridgeTarget = some d.snd`!
              have hne : eA K d.snd ≠ eOut K d := fun h => by
                have := congrArg (classifyEdge K) h; simp at this
              have hsub2 : {eA K d.snd, eOut K d} ⊆
                  m.filter (fun e => bridgeTarget K e = some d.snd) := by
                intro e he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl
                · exact Finset.mem_filter.2 ⟨hfm, by simp [bridgeTarget]⟩
                · exact Finset.mem_filter.2 ⟨hout, by simp [bridgeTarget]⟩
              have hcard2 : 2 ≤ rCount K m d.snd := by
                calc 2 = ({eA K d.snd, eOut K d} : Finset (Sym2 (GV K))).card :=
                      (Finset.card_pair hne).symm
                  _ ≤ rCount K m d.snd := Finset.card_le_card hsub2
              have hle1 := hinv.hr_le_one d.snd
              omega
          | bridgeX d' =>
            rw [classifyEdge_eq_bridgeX K hc] at hvf hfm
            rcases hv_cases with rfl | rfl
            · simp only [eBridgeX, Sym2.mem_iff, GV.c.injEq, reduceCtorEq, or_false] at hvf
              subst hvf; exact hd_unq.2 (hinv.hm_sub_q hfm)
            · simp only [eBridgeX, Sym2.mem_iff, reduceCtorEq, GV.x.injEq, false_or] at hvf
              have hne_dd' : d' ≠ d := fun h => by subst h; exact hd_unq.2 (hinv.hm_sub_q hfm)
              have hout' : eOut K d' ∈ m := hinv.hBX_imp_out d' hfm
              have hne_out : eOut K d' ≠ eOut K d := fun h => by
                have := congrArg (classifyEdge K) h; simp at this; exact hne_dd' this
              have hsub2 : {eOut K d', eOut K d} ⊆
                  m.filter (fun e => bridgeTarget K e = some d.snd) := by
                intro e he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl
                · exact Finset.mem_filter.2 ⟨hout', by simp [bridgeTarget, hvf]⟩
                · exact Finset.mem_filter.2 ⟨hout, by simp [bridgeTarget]⟩
              have hcard2 : 2 ≤ rCount K m d.snd := by
                calc 2 = ({eOut K d', eOut K d} : Finset (Sym2 (GV K))).card :=
                      (Finset.card_pair hne_out).symm
                  _ ≤ rCount K m d.snd := Finset.card_le_card hsub2
              have hle1 := hinv.hr_le_one d.snd
              omega
        have hinvT : BridgePhaseInv K rest (insert (eBridgeX K d) q) (insert (eBridgeX K d) m) :=
          { hm_sub_q := Finset.insert_subset_insert _ hinv.hm_sub_q
            hq_sub_E := Finset.insert_subset (eBridgeX_mem K d) hinv.hq_sub_E
            hm_match := isMatching_insert hinv.hm_match hfree
            hr_le_one := fun u => by
              have hnm : eBridgeX K d ∉ m := fun h => hd_unq.2 (hinv.hm_sub_q h)
              rw [rCount_insert K hnm]; simp [bridgeTarget]; exact hinv.hr_le_one u
            hq_disj_ds := fun d' hd' => by
              have hne : d' ≠ d := fun h => hd_not_rest (h ▸ hd')
              have hprev := hinv.hq_disj_ds d' (List.mem_cons_of_mem d hd')
              refine ⟨?_, ?_⟩
              · simp only [Finset.mem_insert, not_or]
                exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this, hprev.1⟩
              · simp only [Finset.mem_insert, not_or]
                exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this; exact hne this,
                       hprev.2⟩
            hBX_imp_out := fun d' hd' => by
              simp only [Finset.mem_insert] at hd'
              rcases hd' with hEq | hd'
              · have := congrArg (classifyEdge K) hEq; simp at this
                subst this; exact Finset.mem_insert_of_mem hout
              · exact Finset.mem_insert_of_mem (hinv.hBX_imp_out d' hd') }
        .query (eBridgeX K d) (eBridgeX_mem K d) hd_unq.2 hfree
          (safeBridgePhase rest hnd_rest _ _ hinvT) .stop
      else
        -- `y d` is unmatched, so match `c d` to `y d` via `eBridgeY K d`
        have hfree : edgeDisjointFrom (eBridgeY K d) m := by
          intro f hfm v hvY hvf
          have hfmE : f ∈ (GK K).edgeFinset := hinv.hq_sub_E (hinv.hm_sub_q hfm)
          have hne_other : classifyEdge K f ≠ .other := (mem_gk_edgeFinset_iff K).1 hfmE
          have hv_cases : v = .c d ∨ v = .y d := by
            simpa [eBridgeY, Sym2.mem_iff] using hvY
          cases hc : classifyEdge K f with
          | other => exact hne_other hc
          | core w =>
            rw [classifyEdge_eq_core K hc] at hvf
            rcases hv_cases with rfl | rfl <;> simp [eCore] at hvf
          | riskyA w =>
            rw [classifyEdge_eq_riskyA K hc] at hvf
            rcases hv_cases with rfl | rfl <;> simp [eA] at hvf
          | dummy w =>
            rw [classifyEdge_eq_dummy K hc] at hvf
            rcases hv_cases with rfl | rfl <;> simp [eDummy] at hvf
          | outPort d' =>
            rw [classifyEdge_eq_outPort K hc] at hvf hfm
            rcases hv_cases with rfl | rfl
            · simp [eOut] at hvf
            · simp only [eOut, Sym2.mem_iff, reduceCtorEq, GV.y.injEq, false_or] at hvf
              subst hvf; exact hout hfm
          | bridgeY d' =>
            rw [classifyEdge_eq_bridgeY K hc] at hvf hfm
            rcases hv_cases with rfl | rfl
            · simp only [eBridgeY, Sym2.mem_iff, GV.c.injEq, reduceCtorEq, or_false] at hvf
              subst hvf; exact hd_unq.1 (hinv.hm_sub_q hfm)
            · simp only [eBridgeY, Sym2.mem_iff, reduceCtorEq, GV.y.injEq, false_or] at hvf
              subst hvf; exact hd_unq.1 (hinv.hm_sub_q hfm)
          | bridgeX d' =>
            rw [classifyEdge_eq_bridgeX K hc] at hvf hfm
            rcases hv_cases with rfl | rfl
            · simp only [eBridgeX, Sym2.mem_iff, GV.c.injEq, reduceCtorEq, or_false] at hvf
              subst hvf; exact hd_unq.2 (hinv.hm_sub_q hfm)
            · simp [eBridgeX] at hvf
        have hinvT : BridgePhaseInv K rest (insert (eBridgeY K d) q) (insert (eBridgeY K d) m) :=
          { hm_sub_q := Finset.insert_subset_insert _ hinv.hm_sub_q
            hq_sub_E := Finset.insert_subset (eBridgeY_mem K d) hinv.hq_sub_E
            hm_match := isMatching_insert hinv.hm_match hfree
            hr_le_one := fun u => by
              have hnm : eBridgeY K d ∉ m := fun h => hd_unq.1 (hinv.hm_sub_q h)
              rw [rCount_insert K hnm]; simp [bridgeTarget]; exact hinv.hr_le_one u
            hq_disj_ds := fun d' hd' => by
              have hne : d' ≠ d := fun h => hd_not_rest (h ▸ hd')
              have hprev := hinv.hq_disj_ds d' (List.mem_cons_of_mem d hd')
              refine ⟨?_, ?_⟩
              · simp only [Finset.mem_insert, not_or]
                exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this; exact hne this,
                       hprev.1⟩
              · simp only [Finset.mem_insert, not_or]
                exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this, hprev.2⟩
            hBX_imp_out := fun d' hd' => by
              simp only [Finset.mem_insert] at hd'
              rcases hd' with hEq | hd'
              · have := congrArg (classifyEdge K) hEq; simp at this
              · exact Finset.mem_insert_of_mem (hinv.hBX_imp_out d' hd') }
        .query (eBridgeY K d) (eBridgeY_mem K d) hd_unq.1 hfree
          (safeBridgePhase rest hnd_rest _ _ hinvT) .stop

lemma expectedQCGain_safeBridgePhase (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∀ (ds : List K.Dart) (hnd : ds.Nodup) (q m : Finset (Sym2 (GV K)))
      (hinv : BridgePhaseInv K ds q m),
      expectedQCGain (gkQC K δ hδ0 hδ4) (safeBridgePhase K ds hnd q m hinv) = (ds.length : ℚ)
  | [], _, _, _, _ => by simp [safeBridgePhase, expectedQCGain]
  | d :: rest, hnd, q, m, hinv => by
      simp only [safeBridgePhase]
      split_ifs with hout
      · simp only [expectedQCGain]
        have hp : (gkQC K δ hδ0 hδ4).prob (eBridgeX K d) = 1 := by
          change gkProb K δ (eBridgeX K d) = 1; simp [gkProb, isRiskyEdge]
        have hw : (gkQC K δ hδ0 hδ4).weight (eBridgeX K d) = 1 := by
          change gkWeight K δ (eBridgeX K d) = 1; simp [gkWeight, isRiskyEdge]
        rw [hp, hw, expectedQCGain_safeBridgePhase δ hδ0 hδ4 rest _ _ _ _]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      · simp only [expectedQCGain]
        have hp : (gkQC K δ hδ0 hδ4).prob (eBridgeY K d) = 1 := by
          change gkProb K δ (eBridgeY K d) = 1; simp [gkProb, isRiskyEdge]
        have hw : (gkQC K δ hδ0 hδ4).weight (eBridgeY K d) = 1 := by
          change gkWeight K δ (eBridgeY K d) = 1; simp [gkWeight, isRiskyEdge]
        rw [hp, hw, expectedQCGain_safeBridgePhase δ hδ0 hδ4 rest _ _ _ _]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

/-- Phase 2a: match safe core edges `(a_v, b_v)` for all `v ∈ vs` with `eA K v ∉ m`,
    then run `safeBridgePhase` on all darts of `K`. -/
noncomputable def safeCorePhase : ∀ (vs : List V_K) (_hnd : vs.Nodup)
    (q m : Finset (Sym2 (GV K))), CorePhaseInv K vs q m → RandQCPolicy (GK K) q m
  | [], _, q, m, hinv =>
      let allDarts := (Finset.univ : Finset K.Dart).toList
      have hbinv : BridgePhaseInv K allDarts q m :=
        { hm_sub_q := hinv.hm_sub_q
          hq_sub_E := hinv.hq_sub_E
          hm_match := hinv.hm_match
          hr_le_one := hinv.hr_le_one
          hq_disj_ds := fun d _ =>
            ⟨fun h => by have := hinv.hq_no_bridge _ h; simp [bridgeCompOf] at this,
             fun h => by have := hinv.hq_no_bridge _ h; simp [bridgeCompOf] at this⟩
          hBX_imp_out := fun d hd => by
            have := hinv.hq_no_bridge _ (hinv.hm_sub_q hd); simp [bridgeCompOf] at this }
      safeBridgePhase K allDarts (Finset.nodup_toList _) q m hbinv
  | v :: rest, hnd, q, m, hinv =>
      have hv_not_rest : v ∉ rest := (List.nodup_cons.1 hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hcore_unq : eCore K v ∉ q := hinv.hq_core_not_vs v List.mem_cons_self
      if ha : eA K v ∈ m then
        have hinv' : CorePhaseInv K rest q m :=
          { hm_sub_q := hinv.hm_sub_q
            hq_sub_E := hinv.hq_sub_E
            hm_match := hinv.hm_match
            hq_no_bridge := hinv.hq_no_bridge
            hq_core_not_vs := fun w hw => hinv.hq_core_not_vs w (List.mem_cons_of_mem v hw)
            hB_imp_A := hinv.hB_imp_A
            hr_le_one := hinv.hr_le_one }
        safeCorePhase rest hnd_rest q m hinv'
      else
        have hfree : edgeDisjointFrom (eCore K v) m := by
          intro f hfm u huC huf
          have hfmE : f ∈ (GK K).edgeFinset := hinv.hq_sub_E (hinv.hm_sub_q hfm)
          have hne_other : classifyEdge K f ≠ .other := (mem_gk_edgeFinset_iff K).1 hfmE
          have hu_cases : u = .a v ∨ u = .b v := by simpa [eCore, Sym2.mem_iff] using huC
          cases hc : classifyEdge K f with
          | other => exact hne_other hc
          | core w =>
            rw [classifyEdge_eq_core K hc] at huf hfm
            rcases hu_cases with rfl | rfl
            · simp only [eCore, Sym2.mem_iff, GV.a.injEq, reduceCtorEq, or_false] at huf
              subst huf; exact hcore_unq (hinv.hm_sub_q hfm)
            · simp only [eCore, Sym2.mem_iff, reduceCtorEq, GV.b.injEq, false_or] at huf
              subst huf; exact hcore_unq (hinv.hm_sub_q hfm)
          | riskyA w =>
            rw [classifyEdge_eq_riskyA K hc] at huf hfm
            rcases hu_cases with rfl | rfl
            · simp only [eA, Sym2.mem_iff, GV.a.injEq, reduceCtorEq, or_false] at huf
              subst huf; exact ha hfm
            · simp [eA] at huf
          | dummy w =>
            rw [classifyEdge_eq_dummy K hc] at huf hfm
            rcases hu_cases with rfl | rfl
            · simp [eDummy] at huf
            · simp only [eDummy, Sym2.mem_iff, GV.b.injEq, reduceCtorEq, or_false] at huf
              subst w
              exact ha (hinv.hB_imp_A v (by simp [bMatched]; exact ⟨eDummy K v, hfm, by simp [isBEdge]⟩))
          | outPort d =>
            rw [classifyEdge_eq_outPort K hc] at huf hfm
            rcases hu_cases with rfl | rfl
            · simp [eOut] at huf
            · simp only [eOut, Sym2.mem_iff, GV.b.injEq, reduceCtorEq, or_false] at huf
              subst huf
              exact ha (hinv.hB_imp_A d.fst (by simp [bMatched]; exact ⟨eOut K d, hfm, by simp [isBEdge]⟩))
          | bridgeY d =>
            have := hinv.hq_no_bridge f (hinv.hm_sub_q hfm); simp [bridgeCompOf, hc] at this
          | bridgeX d =>
            have := hinv.hq_no_bridge f (hinv.hm_sub_q hfm); simp [bridgeCompOf, hc] at this
        have hinvT : CorePhaseInv K rest (insert (eCore K v) q) (insert (eCore K v) m) :=
          { hm_sub_q := Finset.insert_subset_insert _ hinv.hm_sub_q
            hq_sub_E := Finset.insert_subset (eCore_mem K v) hinv.hq_sub_E
            hm_match := isMatching_insert hinv.hm_match hfree
            hq_no_bridge := fun e he => by
              simp only [Finset.mem_insert] at he
              rcases he with rfl | he
              · simp [bridgeCompOf]
              · exact hinv.hq_no_bridge e he
            hq_core_not_vs := fun w hw => by
              have hne : w ≠ v := fun h => hv_not_rest (h ▸ hw)
              simp only [Finset.mem_insert, not_or]
              exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this; exact hne this,
                     hinv.hq_core_not_vs w (List.mem_cons_of_mem v hw)⟩
            hB_imp_A := fun w hw => by
              simp only [bMatched, decide_eq_true_eq] at hw
              rcases hw with ⟨f, hf, hfb⟩
              simp only [Finset.mem_insert] at hf
              rcases hf with rfl | hf
              · simp [isBEdge] at hfb
              · exact Finset.mem_insert_of_mem (hinv.hB_imp_A w (by simp [bMatched]; exact ⟨f, hf, hfb⟩))
            hr_le_one := fun u => by
              have hnm : eCore K v ∉ m := fun h => hcore_unq (hinv.hm_sub_q h)
              rw [rCount_insert K hnm]; simp [bridgeTarget]; exact hinv.hr_le_one u }
        .query (eCore K v) (eCore_mem K v) hcore_unq hfree
          (safeCorePhase rest hnd_rest _ _ hinvT) .stop

lemma expectedQCGain_safeCorePhase (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∀ (vs : List V_K) (hnd : vs.Nodup) (q m : Finset (Sym2 (GV K)))
      (hinv : CorePhaseInv K vs q m),
      expectedQCGain (gkQC K δ hδ0 hδ4) (safeCorePhase K vs hnd q m hinv) =
        ((vs.filter (fun v => decide (eA K v ∉ m))).length : ℚ) + (Fintype.card K.Dart : ℚ)
  | [], _, q, m, hinv => by
      simp only [safeCorePhase, List.filter_nil, List.length_nil, Nat.cast_zero, zero_add]
      rw [expectedQCGain_safeBridgePhase K δ hδ0 hδ4]
      simp [Finset.length_toList]
  | v :: rest, hnd, q, m, hinv => by
      simp only [safeCorePhase]
      split_ifs with ha
      · rw [expectedQCGain_safeCorePhase δ hδ0 hδ4 rest _ q m _]
        simp [ha]
      · simp only [expectedQCGain]
        have hp : (gkQC K δ hδ0 hδ4).prob (eCore K v) = 1 := by
          change gkProb K δ (eCore K v) = 1; simp [gkProb, isRiskyEdge]
        have hw : (gkQC K δ hδ0 hδ4).weight (eCore K v) = 1 := by
          change gkWeight K δ (eCore K v) = 1; simp [gkWeight, isRiskyEdge]
        rw [hp, hw, expectedQCGain_safeCorePhase δ hδ0 hδ4 rest _ _ _ _]
        have hfilt : rest.filter (fun w => decide (eA K w ∉ insert (eCore K v) m)) =
            rest.filter (fun w => decide (eA K w ∉ m)) := by
          refine List.filter_congr fun w _ => ?_
          have hne : eA K w ≠ eCore K v := fun h => by
            have := congrArg (classifyEdge K) h; simp at this
          simp [Finset.mem_insert, hne]
        rw [hfilt]
        have hcons : ((v :: rest).filter (fun w => decide (eA K w ∉ m))).length =
            (rest.filter (fun w => decide (eA K w ∉ m))).length + 1 := by
          simp [ha]
        rw [hcons]
        push_cast
        ring

/-- Full Phase 2 safe completion starting from any `Phase1Inv K S [] q m`. -/
noncomputable def safePhase (S : Finset V_K) (q m : Finset (Sym2 (GV K)))
    (hinv : Phase1Inv K S [] q m) : RandQCPolicy (GK K) q m :=
  have hcinv : CorePhaseInv K (Finset.univ : Finset V_K).toList q m :=
    { hm_sub_q := hinv.hm_sub_q
      hq_sub_E := hinv.hq_sub_E
      hm_match := hinv.hm_match
      hq_no_bridge := fun e he => by
        have hr := hinv.hq_risky e he
        unfold isRiskyEdge at hr; unfold bridgeCompOf
        cases hc : classifyEdge K e <;> simp [hc] at hr ⊢
      hq_core_not_vs := fun v _ h => by
        have := hinv.hq_risky _ h; simp [isRiskyEdge] at this
      hB_imp_A := hinv.hB_imp_A
      hr_le_one := hinv.hr_le_one }
  safeCorePhase K (Finset.univ : Finset V_K).toList (Finset.nodup_toList _) q m hcinv

lemma expectedQC_safePhase (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {S : Finset V_K} {q m : Finset (Sym2 (GV K))} (hinv : Phase1Inv K S [] q m) :
    expectedQC (gkQC K δ hδ0 hδ4) (safePhase K S q m hinv) =
      4 * (Fintype.card V_K : ℚ) + ∑ v ∈ S, vertexNetGain K δ m v := by
  rw [expectedQC_eq_add_gain (gkQC K δ hδ0 hδ4) _ hinv.hm_sub_q]
  unfold safePhase
  rw [expectedQCGain_safeCorePhase K δ hδ0 hδ4]
  rw [card_dart_cubic K h_cubic]
  -- Count `{v | eA K v ∉ m}` as `n - |{v ∈ S | eA K v ∈ m}|`
  have hnotA_eq :
      (((Finset.univ : Finset V_K).toList.filter (fun v => decide (eA K v ∉ m))).length : ℚ) =
      (Fintype.card V_K : ℚ) - ∑ v ∈ S, (if eA K v ∈ m then (1 : ℚ) else 0) := by
    have hnd := List.Nodup.filter (fun v => decide (eA K v ∉ m)) (Finset.nodup_toList (Finset.univ : Finset V_K))
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((Finset.univ : Finset V_K).toList.filter (fun v => decide (eA K v ∉ m))).toFinset =
        Finset.univ \ (S.filter (fun v => eA K v ∈ m)) := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
        true_and, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter, not_and]
      constructor
      · intro hnot _; exact hnot
      · intro himp hmem
        have hvS : v ∈ S := (hinv.hq_owner_S (eA K v) (hinv.hm_sub_q hmem) v (by simp [gadgetOwner])).1
        exact himp hvS hmem
    rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : (S.filter (fun v => eA K v ∈ m)).card ≤ Fintype.card V_K := Finset.card_le_univ _
    have hcast : ((Fintype.card V_K - (S.filter (fun v => eA K v ∈ m)).card : ℕ) : ℚ) =
        (Fintype.card V_K : ℚ) - ((S.filter (fun v => eA K v ∈ m)).card : ℚ) := Nat.cast_sub hle
    rw [hcast]
    congr 1
    rw [Finset.sum_boole]
  -- Express `∑ e ∈ m, w e` as `∑ v ∈ S, w * |m_v|`
  have hm_sum : ∑ e ∈ m, (gkQC K δ hδ0 hδ4).weight e =
      ∑ v ∈ S, (if eA K v ∈ m then
        if bMatched K m v then 2 * wParam δ else wParam δ else 0) := by
    have hpart : m = S.biUnion (fun v => m.filter (fun e => gadgetOwner K e = some v)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hem
        have hrisk := hinv.hq_risky e (hinv.hm_sub_q hem)
        unfold isRiskyEdge at hrisk
        have hex : ∃ v, gadgetOwner K e = some v := by
          unfold gadgetOwner
          cases hc : classifyEdge K e <;> simp [hc] at hrisk ⊢
        obtain ⟨v, hv⟩ := hex
        exact ⟨v, (hinv.hq_owner_S e (hinv.hm_sub_q hem) v hv).1, hem, hv⟩
      · rintro ⟨_, _, hem, _⟩; exact hem
    have hdisj : Set.PairwiseDisjoint (S : Set V_K)
        (fun v => m.filter (fun e => gadgetOwner K e = some v)) := by
      intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro e hu hv
      have h1 := (Finset.mem_filter.1 hu).2
      have h2 := (Finset.mem_filter.1 hv).2
      rw [h1] at h2
      exact huv (Option.some.inj h2)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hw : ∀ e ∈ m.filter (fun e => gadgetOwner K e = some v),
        (gkQC K δ hδ0 hδ4).weight e = wParam δ := by
      intro e he
      have hr := hinv.hq_risky e (hinv.hm_sub_q (Finset.mem_filter.1 he).1)
      change gkWeight K δ e = wParam δ
      simp [gkWeight, hr]
    rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul,
        risky_card_of_matching K hinv.hm_match v]
    by_cases ha : eA K v ∈ m
    · by_cases hb : bMatched K m v = true
      · simp [ha, hb]
      · have hbf : bMatched K m v = false := Bool.eq_false_iff.2 hb
        simp [ha, hbf]
    · have hbf : bMatched K m v = false := by
        rw [Bool.eq_false_iff]; exact fun hb => ha (hinv.hB_imp_A v hb)
      simp [ha, hbf]
  rw [hnotA_eq, hm_sum]
  have hdiff :
      (∑ v ∈ S, (if eA K v ∈ m then if bMatched K m v then 2 * wParam δ else wParam δ else 0)) -
      (∑ v ∈ S, if eA K v ∈ m then (1 : ℚ) else 0) =
      ∑ v ∈ S, vertexNetGain K δ m v := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold vertexNetGain
    split_ifs <;> ring
  push_cast
  linarith

/-- Helper: sequentially query out-port edges of `v` from list `ds` until one succeeds,
    then invoke continuation `afterV`. -/
def tryOutPorts (S : Finset V_K) (v : V_K) (hvS : v ∈ S) (hS : K.IsIndepSet S)
    (rest : List V_K) (hv_not_rest : v ∉ rest)
    (afterV : ∀ q m, Phase1Inv K S rest q m → RandQCPolicy (GK K) q m) :
    ∀ (ds : List K.Dart) (_hnd : ds.Nodup)
      (_hfst : ∀ d ∈ ds, d.fst = v)
      (q m : Finset (Sym2 (GV K))),
      Phase1Inv K S rest q m →
      (eA K v ∈ m) →
      (bMatched K m v = false) →
      (∀ d ∈ ds, eOut K d ∉ q ∧ rCount K m d.snd = 0) →
      RandQCPolicy (GK K) q m
  | [], _, _, q, m, hinv, _, _, _ => afterV q m hinv
  | d :: ds', hnd, hfst, q, m, hinv, heA, hnb, hds =>
      have hd_fst : d.fst = v := hfst d List.mem_cons_self
      have hd_info := hds d List.mem_cons_self
      have hd_unq : eOut K d ∉ q := hd_info.1
      have hd_r0 : rCount K m d.snd = 0 := hd_info.2
      have hfree : edgeDisjointFrom (eOut K d) m := by
        intro f hfm u huO huf
        have hr := hinv.hq_risky f (hinv.hm_sub_q hfm)
        have hu_cases : u = .b d.fst ∨ u = .y d := by simpa [eOut, Sym2.mem_iff] using huO
        unfold isRiskyEdge at hr
        cases hc : classifyEdge K f <;> simp [hc] at hr
        · rw [classifyEdge_eq_riskyA K hc] at huf
          rcases hu_cases with rfl | rfl <;> simp [eA] at huf
        · rename_i w
          rw [classifyEdge_eq_dummy K hc] at huf hfm
          rcases hu_cases with rfl | rfl
          · simp only [eDummy, Sym2.mem_iff, GV.b.injEq, reduceCtorEq, or_false] at huf
            subst huf; rw [hd_fst] at hfm
            have hbt : bMatched K m v = true := by
              simp [bMatched]; exact ⟨eDummy K v, hfm, by simp [isBEdge]⟩
            rw [hnb] at hbt; cases hbt
          · simp [eDummy] at huf
        · rename_i d'
          rw [classifyEdge_eq_outPort K hc] at huf hfm
          rcases hu_cases with rfl | rfl
          · simp only [eOut, Sym2.mem_iff, GV.b.injEq, reduceCtorEq, or_false] at huf
            have hbt : bMatched K m v = true := by
              simp [bMatched]; exact ⟨eOut K d', hfm, by simp [isBEdge, ← huf, hd_fst]⟩
            rw [hnb] at hbt; cases hbt
          · simp only [eOut, Sym2.mem_iff, reduceCtorEq, GV.y.injEq, false_or] at huf
            subst huf; exact hd_unq (hinv.hm_sub_q hfm)
      have hinvT : Phase1Inv K S rest (insert (eOut K d) q) (insert (eOut K d) m) :=
        { hm_sub_q := Finset.insert_subset_insert _ hinv.hm_sub_q
          hq_sub_E := Finset.insert_subset (eOut_mem K d) hinv.hq_sub_E
          hm_match := isMatching_insert hinv.hm_match hfree
          hq_risky := fun e he => by
            simp only [Finset.mem_insert] at he
            rcases he with rfl | he
            · simp [isRiskyEdge]
            · exact hinv.hq_risky e he
          hq_owner_S := fun e he w hw => by
            simp only [Finset.mem_insert] at he
            rcases he with rfl | he
            · simp only [gadgetOwner, classifyEdge_eOut, Option.some.injEq] at hw
              rw [← hw, hd_fst]; exact ⟨hvS, hv_not_rest⟩
            · exact hinv.hq_owner_S e he w hw
          hB_imp_A := fun w hw => by
            simp only [bMatched, decide_eq_true_eq] at hw
            rcases hw with ⟨f, hf, hfb⟩
            simp only [Finset.mem_insert] at hf
            rcases hf with rfl | hf
            · simp only [isBEdge, classifyEdge_eOut, decide_eq_true_eq] at hfb
              rw [← hfb, hd_fst]; exact Finset.mem_insert_of_mem heA
            · exact Finset.mem_insert_of_mem (hinv.hB_imp_A w (by simp [bMatched]; exact ⟨f, hf, hfb⟩))
          hr_le_one := fun u => by
            have hnm : eOut K d ∉ m := fun h => hd_unq (hinv.hm_sub_q h)
            rw [rCount_insert K hnm]
            by_cases hu : u = d.snd
            · subst hu; rw [hd_r0]; simp [bridgeTarget]
            · have hne : bridgeTarget K (eOut K d) ≠ some u := by
                simp [bridgeTarget, Ne.symm hu]
              simp only [hne, ↓reduceIte, add_zero]; exact hinv.hr_le_one u }
      have hinvF : Phase1Inv K S rest (insert (eOut K d) q) m :=
        { hm_sub_q := Finset.Subset.trans hinv.hm_sub_q (Finset.subset_insert _ _)
          hq_sub_E := Finset.insert_subset (eOut_mem K d) hinv.hq_sub_E
          hm_match := hinv.hm_match
          hq_risky := fun e he => by
            simp only [Finset.mem_insert] at he
            rcases he with rfl | he
            · simp [isRiskyEdge]
            · exact hinv.hq_risky e he
          hq_owner_S := fun e he w hw => by
            simp only [Finset.mem_insert] at he
            rcases he with rfl | he
            · simp only [gadgetOwner, classifyEdge_eOut, Option.some.injEq] at hw
              rw [← hw, hd_fst]; exact ⟨hvS, hv_not_rest⟩
            · exact hinv.hq_owner_S e he w hw
          hB_imp_A := hinv.hB_imp_A
          hr_le_one := hinv.hr_le_one }
      have hds' : ∀ d' ∈ ds', eOut K d' ∉ insert (eOut K d) q ∧ rCount K m d'.snd = 0 := by
        intro d' hd'
        have hne : d' ≠ d := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hd')
        have hprev := hds d' (List.mem_cons_of_mem d hd')
        refine ⟨?_, hprev.2⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this; exact hne this, hprev.1⟩
      .query (eOut K d) (eOut_mem K d) hd_unq hfree
        (afterV _ _ hinvT)
        (tryOutPorts S v hvS hS rest hv_not_rest afterV ds' (List.nodup_cons.1 hnd).2
          (fun d' hd' => hfst d' (List.mem_cons_of_mem d hd')) _ m hinvF heA hnb hds')

/-- Phase 1 (parameterized by leaf continuation `cont`): process independent-set vertices `rem`
    in order, skipping any vertex with a blocked neighbor. -/
noncomputable def phase1 (S : Finset V_K) (hS : K.IsIndepSet S)
    (cont : ∀ q m, Phase1Inv K S [] q m → RandQCPolicy (GK K) q m) :
    ∀ (rem : List V_K) (_hnd : rem.Nodup) (_hsub : ∀ v ∈ rem, v ∈ S)
      (q m : Finset (Sym2 (GV K))), Phase1Inv K S rem q m → RandQCPolicy (GK K) q m
  | [], _, _, q, m, hinv => cont q m hinv
  | v :: rest, hnd, hsub, q, m, hinv =>
      have hv_not_rest : v ∉ rest := (List.nodup_cons.1 hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hvS : v ∈ S := hsub v List.mem_cons_self
      have hsub_rest : ∀ w ∈ rest, w ∈ S := fun w hw => hsub w (List.mem_cons_of_mem v hw)
      have hinv_skip : Phase1Inv K S rest q m :=
        { hm_sub_q := hinv.hm_sub_q
          hq_sub_E := hinv.hq_sub_E
          hm_match := hinv.hm_match
          hq_risky := hinv.hq_risky
          hq_owner_S := fun e he w hw =>
            let ⟨hwS, hw_not⟩ := hinv.hq_owner_S e he w hw
            ⟨hwS, fun h => hw_not (List.mem_cons_of_mem v h)⟩
          hB_imp_A := hinv.hB_imp_A
          hr_le_one := hinv.hr_le_one }
      if hblk : isBlocked K m v then
        phase1 S hS cont rest hnd_rest hsub_rest q m hinv_skip
      else
        -- Vertex `v` is unblocked and completely untouched so far
        have hnot_own : ∀ e ∈ q, gadgetOwner K e ≠ some v := fun e he hown =>
          (hinv.hq_owner_S e he v hown).2 List.mem_cons_self
        have heA_unq : eA K v ∉ q := fun h => hnot_own _ h (by simp [gadgetOwner])
        have heD_unq : eDummy K v ∉ q := fun h => hnot_own _ h (by simp [gadgetOwner])
        -- `rCount K m v = 0` because `v ∈ S`, `eA K v ∉ m`, and no neighbor of `v` is in `S`
        have hr_v0 : rCount K m v = 0 := by
          rw [rCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro f hfm hbt
          have hfmq := hinv.hm_sub_q hfm
          unfold bridgeTarget at hbt
          cases hc : classifyEdge K f <;> simp [hc] at hbt
          · rename_i w; subst hbt
            exact hnot_own f hfmq (by simp [gadgetOwner, hc])
          · rename_i d; subst hbt
            have hfstS : d.fst ∈ S :=
              (hinv.hq_owner_S f hfmq d.fst (by simp [gadgetOwner, hc])).1
            exact hS d.fst hfstS d.snd hvS d.adj
        have hfreeA : edgeDisjointFrom (eA K v) m := by
          intro f hfm u huA huf
          have hfmq := hinv.hm_sub_q hfm
          have hrisk := hinv.hq_risky f hfmq
          have hu_cases : u = .a v ∨ u = .x v := by simpa [eA, Sym2.mem_iff] using huA
          unfold isRiskyEdge at hrisk
          cases hc : classifyEdge K f <;> simp [hc] at hrisk
          · rename_i w
            rw [classifyEdge_eq_riskyA K hc] at huf
            rcases hu_cases with rfl | rfl
            · simp only [eA, Sym2.mem_iff, GV.a.injEq, reduceCtorEq, or_false] at huf
              subst huf; exact hnot_own f hfmq (by simp [gadgetOwner, hc])
            · simp only [eA, Sym2.mem_iff, reduceCtorEq, GV.x.injEq, false_or] at huf
              subst huf; exact hnot_own f hfmq (by simp [gadgetOwner, hc])
          · rw [classifyEdge_eq_dummy K hc] at huf
            rcases hu_cases with rfl | rfl <;> simp [eDummy] at huf
          · rw [classifyEdge_eq_outPort K hc] at huf
            rcases hu_cases with rfl | rfl <;> simp [eOut] at huf
        have hinvA_F : Phase1Inv K S rest (insert (eA K v) q) m :=
          { hm_sub_q := Finset.Subset.trans hinv.hm_sub_q (Finset.subset_insert _ _)
            hq_sub_E := Finset.insert_subset (eA_mem K v) hinv.hq_sub_E
            hm_match := hinv.hm_match
            hq_risky := fun e he => by
              simp only [Finset.mem_insert] at he
              rcases he with rfl | he
              · simp [isRiskyEdge]
              · exact hinv.hq_risky e he
            hq_owner_S := fun e he w hw => by
              simp only [Finset.mem_insert] at he
              rcases he with rfl | he
              · simp only [gadgetOwner, classifyEdge_eA, Option.some.injEq] at hw
                subst hw; exact ⟨hvS, hv_not_rest⟩
              · exact hinv_skip.hq_owner_S e he w hw
            hB_imp_A := hinv.hB_imp_A
            hr_le_one := hinv.hr_le_one }
        have hinvA_T : Phase1Inv K S rest (insert (eA K v) q) (insert (eA K v) m) :=
          { hm_sub_q := Finset.insert_subset_insert _ hinv.hm_sub_q
            hq_sub_E := Finset.insert_subset (eA_mem K v) hinv.hq_sub_E
            hm_match := isMatching_insert hinv.hm_match hfreeA
            hq_risky := hinvA_F.hq_risky
            hq_owner_S := hinvA_F.hq_owner_S
            hB_imp_A := fun w hw => by
              simp only [bMatched, decide_eq_true_eq] at hw
              rcases hw with ⟨f, hf, hfb⟩
              simp only [Finset.mem_insert] at hf
              rcases hf with rfl | hf
              · simp [isBEdge] at hfb
              · exact Finset.mem_insert_of_mem (hinv.hB_imp_A w (by simp [bMatched]; exact ⟨f, hf, hfb⟩))
            hr_le_one := fun u => by
              have hnm : eA K v ∉ m := fun h => heA_unq (hinv.hm_sub_q h)
              rw [rCount_insert K hnm]
              by_cases hu : u = v
              · subst hu; rw [hr_v0]; simp [bridgeTarget]
              · have hne : bridgeTarget K (eA K v) ≠ some u := by simp [bridgeTarget, Ne.symm hu]
                simp only [hne, ↓reduceIte, add_zero]; exact hinv.hr_le_one u }
        have heD_unq' : eDummy K v ∉ insert (eA K v) q := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this, heD_unq⟩
        have hfreeD : edgeDisjointFrom (eDummy K v) (insert (eA K v) m) := by
          intro f hfm u huD huf
          have hu_cases : u = .b v ∨ u = .d v := by simpa [eDummy, Sym2.mem_iff] using huD
          simp only [Finset.mem_insert] at hfm
          rcases hfm with rfl | hfm
          · rcases hu_cases with rfl | rfl <;> simp [eA] at huf
          · have hfmq := hinv.hm_sub_q hfm
            have hrisk := hinv.hq_risky f hfmq
            unfold isRiskyEdge at hrisk
            cases hc : classifyEdge K f <;> simp [hc] at hrisk
            · rw [classifyEdge_eq_riskyA K hc] at huf
              rcases hu_cases with rfl | rfl <;> simp [eA] at huf
            · rename_i w
              rw [classifyEdge_eq_dummy K hc] at huf
              rcases hu_cases with rfl | rfl
              · simp only [eDummy, Sym2.mem_iff, GV.b.injEq, reduceCtorEq, or_false] at huf
                subst huf; exact hnot_own f hfmq (by simp [gadgetOwner, hc])
              · simp only [eDummy, Sym2.mem_iff, reduceCtorEq, GV.d.injEq, false_or] at huf
                subst huf; exact hnot_own f hfmq (by simp [gadgetOwner, hc])
            · rename_i d
              rw [classifyEdge_eq_outPort K hc] at huf
              rcases hu_cases with rfl | rfl
              · simp only [eOut, Sym2.mem_iff, GV.b.injEq, reduceCtorEq, or_false] at huf
                subst huf; exact hnot_own f hfmq (by simp [gadgetOwner, hc])
              · simp [eOut] at huf
        have hinvD_T : Phase1Inv K S rest
            (insert (eDummy K v) (insert (eA K v) q))
            (insert (eDummy K v) (insert (eA K v) m)) :=
          { hm_sub_q := Finset.insert_subset_insert _ hinvA_T.hm_sub_q
            hq_sub_E := Finset.insert_subset (eDummy_mem K v) hinvA_T.hq_sub_E
            hm_match := isMatching_insert hinvA_T.hm_match hfreeD
            hq_risky := fun e he => by
              rcases Finset.mem_insert.1 he with rfl | he
              · simp [isRiskyEdge]
              · exact hinvA_T.hq_risky e he
            hq_owner_S := fun e he w hw => by
              rcases Finset.mem_insert.1 he with rfl | he
              · simp only [gadgetOwner, classifyEdge_eDummy, Option.some.injEq] at hw
                subst hw; exact ⟨hvS, hv_not_rest⟩
              · exact hinvA_T.hq_owner_S e he w hw
            hB_imp_A := fun w hw => by
              simp only [bMatched, decide_eq_true_eq] at hw
              rcases hw with ⟨f, hf, hfb⟩
              rcases Finset.mem_insert.1 hf with rfl | hf
              · simp only [isBEdge, classifyEdge_eDummy, decide_eq_true_eq] at hfb
                subst hfb; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · have hb' : bMatched K (insert (eA K v) m) w = true := by
                  simp only [bMatched, decide_eq_true_eq]; exact ⟨f, hf, hfb⟩
                exact Finset.mem_insert_of_mem (hinvA_T.hB_imp_A w hb')
            hr_le_one := fun u => by
              have hnm : eDummy K v ∉ insert (eA K v) m := fun h => heD_unq' (hinvA_T.hm_sub_q h)
              rw [rCount_insert K hnm]; simp [bridgeTarget]; exact hinvA_T.hr_le_one u }
        have hinvD_F : Phase1Inv K S rest
            (insert (eDummy K v) (insert (eA K v) q)) (insert (eA K v) m) :=
          { hm_sub_q := Finset.Subset.trans hinvA_T.hm_sub_q (Finset.subset_insert _ _)
            hq_sub_E := hinvD_T.hq_sub_E
            hm_match := hinvA_T.hm_match
            hq_risky := hinvD_T.hq_risky
            hq_owner_S := hinvD_T.hq_owner_S
            hB_imp_A := hinvA_T.hB_imp_A
            hr_le_one := hinvA_T.hr_le_one }
        let outDs := (Finset.univ.filter (fun d : K.Dart => d.fst = v)).toList
        have hout_fst : ∀ d ∈ outDs, d.fst = v := by
          intro d hd; exact (Finset.mem_filter.1 (Finset.mem_toList.1 hd)).2
        have hnb_v : bMatched K (insert (eA K v) m) v = false := by
          simp only [bMatched, decide_eq_false_iff_not, not_exists, not_and]
          intro f hf hfb
          simp only [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · simp [isBEdge] at hfb
          · have hown : gadgetOwner K f = some v := by
              unfold isBEdge at hfb; unfold gadgetOwner
              cases hc : classifyEdge K f <;> simp [hc] at hfb ⊢ <;> exact hfb
            exact hnot_own f (hinv.hm_sub_q hf) hown
        have hout_info : ∀ d ∈ outDs,
            eOut K d ∉ insert (eDummy K v) (insert (eA K v) q) ∧
            rCount K (insert (eA K v) m) d.snd = 0 := by
          intro d hd
          have hfst : d.fst = v := hout_fst d hd
          refine ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, not_or]
            refine ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this,
                    fun h => by have := congrArg (classifyEdge K) h; simp at this,
                    fun h => hnot_own _ h (by simp [gadgetOwner, hfst])⟩
          · have hnm : eA K v ∉ m := fun h => heA_unq (hinv.hm_sub_q h)
            have hne : d.snd ≠ v := by rw [← hfst]; exact (K.ne_of_adj d.adj).symm
            rw [rCount_insert K hnm]
            have hbt : bridgeTarget K (eA K v) ≠ some d.snd := by
              simp [bridgeTarget, Ne.symm hne]
            simp only [hbt, ↓reduceIte, add_zero]
            by_contra hnz
            have hpos : 1 ≤ rCount K m d.snd := Nat.pos_of_ne_zero hnz
            exact hblk ⟨d.snd, K.mem_neighborFinset.2 (hfst ▸ d.adj), hpos⟩
        .query (eA K v) (eA_mem K v) heA_unq hfreeA
          (.query (eDummy K v) (eDummy_mem K v) heD_unq' hfreeD
            (phase1 S hS cont rest hnd_rest hsub_rest _ _ hinvD_T)
            (tryOutPorts K S v hvS hS rest hv_not_rest
              (phase1 S hS cont rest hnd_rest hsub_rest)
              outDs (Finset.nodup_toList _) hout_fst _ _ hinvD_F
              (Finset.mem_insert_self _ _) hnb_v hout_info))
          (phase1 S hS cont rest hnd_rest hsub_rest _ _ hinvA_F)

lemma phase1Inv_init (S : Finset V_K) : Phase1Inv K S S.toList ∅ ∅ where
  hm_sub_q := Finset.Subset.refl _
  hq_sub_E := Finset.empty_subset _
  hm_match := isMatching_empty
  hq_risky := fun _ h => (Finset.notMem_empty _ h).elim
  hq_owner_S := fun _ h => (Finset.notMem_empty _ h).elim
  hB_imp_A := fun _ hb => by simp [bMatched] at hb
  hr_le_one := fun _ => by simp [rCount]

/-- The complete QC policy `π_S` for an independent set `S` of `K`. -/
noncomputable def completenessPolicy (S : Finset V_K) (hS : K.IsIndepSet S) :
    RandQCPolicy (GK K) ∅ ∅ :=
  phase1 K S hS (safePhase K S) S.toList (Finset.nodup_toList S)
    (fun _ hv => Finset.mem_toList.1 hv) ∅ ∅ (phase1Inv_init K S)

/-- Helper: `expectedLeaf` of `tryOutPorts` relates `cont` to stopping at `afterV`. -/
private lemma expectedLeaf_tryOutPorts_bind (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (S : Finset V_K) (v : V_K) (hvS : v ∈ S) (hS : K.IsIndepSet S)
    (rest : List V_K) (hv_not_rest : v ∉ rest)
    (after1 after2 : ∀ q m, Phase1Inv K S rest q m → RandQCPolicy (GK K) q m)
    (f₁ f₂ : Finset (Sym2 (GV K)) → ℚ)
    (hbind : ∀ q m (hinv : Phase1Inv K S rest q m),
      expectedLeaf (gkQC K δ hδ0 hδ4) f₁ (after1 q m hinv) =
      expectedLeaf (gkQC K δ hδ0 hδ4) f₂ (after2 q m hinv)) :
    ∀ (ds : List K.Dart) (hnd : ds.Nodup) (hfst : ∀ d ∈ ds, d.fst = v)
      (q m : Finset (Sym2 (GV K))) (hinv : Phase1Inv K S rest q m)
      (heA : eA K v ∈ m) (hnb : bMatched K m v = false)
      (hds : ∀ d ∈ ds, eOut K d ∉ q ∧ rCount K m d.snd = 0),
      expectedLeaf (gkQC K δ hδ0 hδ4) f₁
        (tryOutPorts K S v hvS hS rest hv_not_rest after1 ds hnd hfst q m hinv heA hnb hds) =
      expectedLeaf (gkQC K δ hδ0 hδ4) f₂
        (tryOutPorts K S v hvS hS rest hv_not_rest after2 ds hnd hfst q m hinv heA hnb hds)
  | [], _, _, q, m, hinv, _, _, _ => hbind q m hinv
  | d :: ds', hnd, hfst, q, m, hinv, heA, hnb, hds => by
      simp only [tryOutPorts, expectedLeaf]
      rw [hbind, expectedLeaf_tryOutPorts_bind δ hδ0 hδ4 S v hvS hS rest hv_not_rest
        after1 after2 f₁ f₂ hbind ds']

/-- Relates `expectedQC (phase1 safePhase ...)` to `expectedLeaf` of the Phase 1 stopping policy. -/
private lemma expectedQC_phase1_safe (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (S : Finset V_K) (hS : K.IsIndepSet S) :
    ∀ (rem : List V_K) (hnd : rem.Nodup) (hsub : ∀ v ∈ rem, v ∈ S)
      (q m : Finset (Sym2 (GV K))) (hinv : Phase1Inv K S rem q m),
      expectedQC (gkQC K δ hδ0 hδ4) (phase1 K S hS (safePhase K S) rem hnd hsub q m hinv) =
      expectedLeaf (gkQC K δ hδ0 hδ4)
        (fun m_end => 4 * (Fintype.card V_K : ℚ) + ∑ v ∈ S, vertexNetGain K δ m_end v)
        (phase1 K S hS (fun _ _ _ => .stop) rem hnd hsub q m hinv)
  | [], _, _, q, m, hinv => by
      simp only [phase1, expectedLeaf]
      exact expectedQC_safePhase K h_cubic δ hδ0 hδ4 hinv
  | v :: rest, hnd, hsub, q, m, hinv => by
      simp only [phase1]
      split_ifs with hblk
      · exact expectedQC_phase1_safe h_cubic δ hδ0 hδ4 S hS rest _ _ q m _
      · simp only [expectedQC, expectedLeaf]
        have ih := expectedQC_phase1_safe h_cubic δ hδ0 hδ4 S hS rest
          (List.nodup_cons.1 hnd).2 (fun w hw => hsub w (List.mem_cons_of_mem v hw))
        simp only [expectedQC] at ih
        rw [ih, ih, expectedLeaf_tryOutPorts_bind K δ hδ0 hδ4 S v (hsub v List.mem_cons_self) hS
          rest (List.nodup_cons.1 hnd).1 _ _ _ _ ih]

omit [Fintype V_K] [DecidableRel K.Adj] in
private lemma vertexNetGain_insert_of_ne_owner (δ : ℚ) {m : Finset (Sym2 (GV K))}
    {e : Sym2 (GV K)} {v₀ : V_K} (hne : gadgetOwner K e ≠ some v₀) :
    vertexNetGain K δ (insert e m) v₀ = vertexNetGain K δ m v₀ := by
  have hneA : e ≠ eA K v₀ := fun h => hne (by rw [h]; simp [gadgetOwner])
  have hneB : isBEdge K v₀ e = false := by
    rw [Bool.eq_false_iff]; intro hb; apply hne
    unfold isBEdge at hb; unfold gadgetOwner
    cases hc : classifyEdge K e <;> simp [hc] at hb ⊢ <;> exact hb
  have hA : (eA K v₀ ∈ insert e m) ↔ (eA K v₀ ∈ m) := by simp [Finset.mem_insert, Ne.symm hneA]
  have hB : bMatched K (insert e m) v₀ = bMatched K m v₀ := by
    simp only [bMatched]
    congr 1; refine propext ⟨?_, ?_⟩
    · rintro ⟨f, hf, hfb⟩
      simp only [Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · rw [hneB] at hfb; cases hfb
      · exact ⟨f, hf, hfb⟩
    · rintro ⟨f, hf, hfb⟩; exact ⟨f, Finset.mem_insert_of_mem hf, hfb⟩
  simp only [vertexNetGain, hA, hB]

private lemma phase1_gain_invariant_of_not_mem (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (S : Finset V_K) (hS : K.IsIndepSet S) (v₀ : V_K) :
    ∀ (rem : List V_K) (hnd : rem.Nodup) (hsub : ∀ v ∈ rem, v ∈ S),
      v₀ ∉ rem → ∀ (q m : Finset (Sym2 (GV K))) (hinv : Phase1Inv K S rem q m),
      expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
        (phase1 K S hS (fun _ _ _ => .stop) rem hnd hsub q m hinv) =
      vertexNetGain K δ m v₀
  | [], _, _, _, _, m, _ => rfl
  | v :: rest, hnd, hsub, hv0, q, m, hinv => by
      have hne : v ≠ v₀ := fun h => hv0 (h ▸ List.mem_cons_self)
      have hv0_rest : v₀ ∉ rest := fun h => hv0 (List.mem_cons_of_mem v h)
      have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hsub_rest : ∀ w ∈ rest, w ∈ S := fun w hw => hsub w (List.mem_cons_of_mem v hw)
      simp only [phase1]
      split_ifs with hblk
      · exact phase1_gain_invariant_of_not_mem δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_rest q m _
      · simp only [expectedLeaf]
        have ih := phase1_gain_invariant_of_not_mem δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_rest
        have hownA : gadgetOwner K (eA K v) ≠ some v₀ := by simp [gadgetOwner, hne]
        have hownD : gadgetOwner K (eDummy K v) ≠ some v₀ := by simp [gadgetOwner, hne]
        have hA_eq : vertexNetGain K δ (insert (eA K v) m) v₀ = vertexNetGain K δ m v₀ :=
          vertexNetGain_insert_of_ne_owner K δ hownA
        have hD_eq : vertexNetGain K δ (insert (eDummy K v) (insert (eA K v) m)) v₀ =
            vertexNetGain K δ m v₀ := by
          rw [vertexNetGain_insert_of_ne_owner K δ hownD, hA_eq]
        have hOut : ∀ (ds : List K.Dart) (hnd_d : ds.Nodup) (hfst : ∀ d ∈ ds, d.fst = v)
            (q' m' : Finset (Sym2 (GV K))) (hinv' : Phase1Inv K S rest q' m')
            (heA : eA K v ∈ m') (hnb : bMatched K m' v = false)
            (hds : ∀ d ∈ ds, eOut K d ∉ q' ∧ rCount K m' d.snd = 0),
            expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
              (tryOutPorts K S v (hsub v List.mem_cons_self) hS rest (List.nodup_cons.1 hnd).1
                (phase1 K S hS (fun _ _ _ => .stop) rest hnd_rest hsub_rest)
                ds hnd_d hfst q' m' hinv' heA hnb hds) =
            vertexNetGain K δ m' v₀ := by
          intro ds
          induction ds with
          | nil => intro _ _ q' m' hinv' _ _ _; exact ih q' m' hinv'
          | cons d ds' ihds =>
            intro hnd_d hfst q' m' hinv' heA hnb hds
            simp only [tryOutPorts, expectedLeaf]
            have hownO : gadgetOwner K (eOut K d) ≠ some v₀ := by
              simp [gadgetOwner, hfst d List.mem_cons_self, hne]
            rw [ih _ _ _, vertexNetGain_insert_of_ne_owner K δ hownO, ihds]
            ring
        rw [ih _ _ _, ih _ _ _, hOut, hD_eq, hA_eq]
        ring

/-- Exact expected net gain when `v₀` itself is at the head of `rem` (`rem = v₀ :: rest`). -/
private lemma tryOutPorts_self_gain (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (S : Finset V_K) (v₀ : V_K) (hv0S : v₀ ∈ S) (hS : K.IsIndepSet S)
    (rest : List V_K) (hnd_rest : rest.Nodup) (hsub_rest : ∀ w ∈ rest, w ∈ S)
    (hv0_not_rest : v₀ ∉ rest) :
    ∀ (ds : List K.Dart) (hnd : ds.Nodup) (hfst : ∀ d ∈ ds, d.fst = v₀)
      (q m : Finset (Sym2 (GV K))) (hinv : Phase1Inv K S rest q m)
      (heA : eA K v₀ ∈ m) (hnb : bMatched K m v₀ = false)
      (hds : ∀ d ∈ ds, eOut K d ∉ q ∧ rCount K m d.snd = 0),
      expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
        (tryOutPorts K S v₀ hv0S hS rest hv0_not_rest
          (phase1 K S hS (fun _ _ _ => .stop) rest hnd_rest hsub_rest)
          ds hnd hfst q m hinv heA hnb hds) =
      (1 - δ ^ ds.length) * (2 * wParam δ - 1) + δ ^ ds.length * (wParam δ - 1)
  | [], _, _, q, m, hinv, heA, hnb, _ => by
      simp only [tryOutPorts, List.length_nil, pow_zero, sub_self, zero_mul, one_mul, zero_add]
      rw [phase1_gain_invariant_of_not_mem K δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_not_rest q m hinv]
      simp [vertexNetGain, heA, hnb]
  | d :: ds', hnd, hfst, q, m, hinv, heA, hnb, hds => by
      simp only [tryOutPorts, expectedLeaf]
      have hp : (gkQC K δ hδ0 hδ4).prob (eOut K d) = 1 - δ := by
        change gkProb K δ (eOut K d) = 1 - δ; simp [gkProb, isRiskyEdge]
      rw [hp, phase1_gain_invariant_of_not_mem K δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_not_rest]
      rw [tryOutPorts_self_gain δ hδ0 hδ4 S v₀ hv0S hS rest hnd_rest hsub_rest hv0_not_rest ds']
      have hbt : bMatched K (insert (eOut K d) m) v₀ = true := by
        simp only [bMatched, decide_eq_true_eq]
        exact ⟨eOut K d, Finset.mem_insert_self _ _, by simp [isBEdge, hfst d List.mem_cons_self]⟩
      have heA' : eA K v₀ ∈ insert (eOut K d) m := Finset.mem_insert_of_mem heA
      simp only [vertexNetGain, heA', hbt, ↓reduceIte, List.length_cons, pow_succ]
      ring

private lemma phase1_self_gain (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (S : Finset V_K) (hS : K.IsIndepSet S)
    (v₀ : V_K) (rest : List V_K) (hnd : (v₀ :: rest).Nodup)
    (hsub : ∀ v ∈ v₀ :: rest, v ∈ S)
    (q m : Finset (Sym2 (GV K))) (hinv : Phase1Inv K S (v₀ :: rest) q m) :
    expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
      (phase1 K S hS (fun _ _ _ => .stop) (v₀ :: rest) hnd hsub q m hinv) =
    if isBlocked K m v₀ then 0 else (1 - δ) * cParam δ := by
  have hv0_not_rest : v₀ ∉ rest := (List.nodup_cons.1 hnd).1
  have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
  have hsub_rest : ∀ w ∈ rest, w ∈ S := fun w hw => hsub w (List.mem_cons_of_mem v₀ hw)
  have hnotA : eA K v₀ ∉ m := fun h =>
    (hinv.hq_owner_S (eA K v₀) (hinv.hm_sub_q h) v₀ (by simp [gadgetOwner])).2 List.mem_cons_self
  simp only [phase1]
  split_ifs with hblk
  · rw [phase1_gain_invariant_of_not_mem K δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_not_rest]
    simp [vertexNetGain, hnotA]
  · simp only [expectedLeaf]
    have hpA : (gkQC K δ hδ0 hδ4).prob (eA K v₀) = 1 - δ := by
      change gkProb K δ (eA K v₀) = 1 - δ; simp [gkProb, isRiskyEdge]
    have hpD : (gkQC K δ hδ0 hδ4).prob (eDummy K v₀) = 1 - δ := by
      change gkProb K δ (eDummy K v₀) = 1 - δ; simp [gkProb, isRiskyEdge]
    rw [hpA, hpD]
    rw [phase1_gain_invariant_of_not_mem K δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_not_rest]
    rw [phase1_gain_invariant_of_not_mem K δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_not_rest]
    rw [tryOutPorts_self_gain K δ hδ0 hδ4 S v₀ (hsub v₀ List.mem_cons_self) hS rest hnd_rest hsub_rest hv0_not_rest]
    have hlen3 : ((Finset.univ.filter (fun d : K.Dart => d.fst = v₀)).toList).length = 3 := by
      rw [Finset.length_toList, card_darts_fst_eq, h_cubic v₀]
    rw [hlen3]
    have hDT : vertexNetGain K δ (insert (eDummy K v₀) (insert (eA K v₀) m)) v₀ = 2 * wParam δ - 1 := by
      have ha : eA K v₀ ∈ insert (eDummy K v₀) (insert (eA K v₀) m) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hb : bMatched K (insert (eDummy K v₀) (insert (eA K v₀) m)) v₀ = true := by
        simp only [bMatched, decide_eq_true_eq]
        exact ⟨eDummy K v₀, Finset.mem_insert_self _ _, by simp [isBEdge]⟩
      simp [vertexNetGain, ha, hb]
    have hAF : vertexNetGain K δ m v₀ = 0 := by simp [vertexNetGain, hnotA]
    rw [hDT, hAF]
    unfold cParam
    ring

/-- Lemma C2: for every `v₀ ∈ rem`, the expected net gain of `v₀` is always nonnegative (`≥ 0`). -/
private lemma phase1_gain_nonneg (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (S : Finset V_K) (hS : K.IsIndepSet S) (v₀ : V_K) :
    ∀ (rem : List V_K) (hnd : rem.Nodup) (hsub : ∀ v ∈ rem, v ∈ S),
      v₀ ∈ rem → ∀ (q m : Finset (Sym2 (GV K))) (hinv : Phase1Inv K S rem q m),
      0 ≤ expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
        (phase1 K S hS (fun _ _ _ => .stop) rem hnd hsub q m hinv)
  | [], _, _, hv0, _, _, _ => (List.not_mem_nil hv0).elim
  | v :: rest, hnd, hsub, hv0, q, m, hinv => by
      by_cases hvv : v = v₀
      · subst hvv
        rw [phase1_self_gain K h_cubic δ hδ0 hδ4 S hS v rest hnd hsub q m hinv]
        split_ifs
        · exact le_rfl
        · have hc : 0 < cParam δ := cParam_pos hδ0 hδ4
          have h1 : 0 < 1 - δ := by linarith
          positivity
      · have hv0_rest : v₀ ∈ rest := by
          rcases List.mem_cons.1 hv0 with h | h
          · exact (hvv h.symm).elim
          · exact h
        have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
        have hsub_rest : ∀ w ∈ rest, w ∈ S := fun w hw => hsub w (List.mem_cons_of_mem v hw)
        have ih := phase1_gain_nonneg h_cubic δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_rest
        have hOut_nn : ∀ (ds : List K.Dart) (hnd_d : ds.Nodup) (hfst : ∀ d ∈ ds, d.fst = v)
            (q' m' : Finset (Sym2 (GV K))) (hinv' : Phase1Inv K S rest q' m')
            (heA : eA K v ∈ m') (hnb : bMatched K m' v = false)
            (hds : ∀ d ∈ ds, eOut K d ∉ q' ∧ rCount K m' d.snd = 0),
            0 ≤ expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
              (tryOutPorts K S v (hsub v List.mem_cons_self) hS rest (List.nodup_cons.1 hnd).1
                (phase1 K S hS (fun _ _ _ => .stop) rest hnd_rest hsub_rest)
                ds hnd_d hfst q' m' hinv' heA hnb hds) := by
          intro ds
          induction ds with
          | nil => intro _ _ q' m' hinv' _ _ _; exact ih q' m' hinv'
          | cons d ds' ihds =>
            intro hnd_d hfst q' m' hinv' heA hnb hds
            simp only [tryOutPorts, expectedLeaf]
            have hp0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob (eOut K d) :=
              le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos _ (eOut_mem K d))
            have hp1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob (eOut K d) :=
              sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one _ (eOut_mem K d))
            exact add_nonneg (mul_nonneg hp0 (ih _ _ _)) (mul_nonneg hp1 (ihds _ _ _ _ _ _ _ _))
        simp only [phase1]
        split_ifs with hblk
        · exact ih q m _
        · simp only [expectedLeaf]
          have hpA0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob (eA K v) :=
            le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos _ (eA_mem K v))
          have hpA1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob (eA K v) :=
            sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one _ (eA_mem K v))
          have hpD0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob (eDummy K v) :=
            le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos _ (eDummy_mem K v))
          have hpD1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob (eDummy K v) :=
            sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one _ (eDummy_mem K v))
          exact add_nonneg
            (mul_nonneg hpA0 (add_nonneg (mul_nonneg hpD0 (ih _ _ _)) (mul_nonneg hpD1 (hOut_nn _ _ _ _ _ _ _ _ _))))
            (mul_nonneg hpA1 (ih _ _ _))

/-- Helper: adding an edge whose `bridgeTarget` is not a neighbor of `v₀` preserves `¬ isBlocked K m v₀`. -/
private lemma not_isBlocked_insert {m : Finset (Sym2 (GV K))} {e : Sym2 (GV K)} {v₀ : V_K}
    (hnb : ¬ isBlocked K m v₀) (hem : e ∉ m)
    (hbt : ∀ u, bridgeTarget K e = some u → ¬ K.Adj v₀ u) :
    ¬ isBlocked K (insert e m) v₀ := by
  rintro ⟨u, hu, hr⟩
  rw [K.mem_neighborFinset] at hu
  rw [rCount_insert K hem] at hr
  have hne : bridgeTarget K e ≠ some u := fun h => hbt u h hu
  simp only [hne, ↓reduceIte, add_zero] at hr
  exact hnb ⟨u, K.mem_neighborFinset.2 hu, hr⟩

/-- Lemma C3: for every `v₀ ∈ rem`, if `¬ isBlocked K m v₀`, then
    `(1 - d2Before v₀ rem * δ) * (1 - δ) * C(δ) ≤ E[vertexNetGain v₀]`. -/
private lemma phase1_gain_lower_bound (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (S : Finset V_K) (hS : K.IsIndepSet S) (v₀ : V_K) :
    ∀ (rem : List V_K) (hnd : rem.Nodup) (hsub : ∀ v ∈ rem, v ∈ S),
      v₀ ∈ rem → ∀ (q m : Finset (Sym2 (GV K))) (hinv : Phase1Inv K S rem q m),
      ¬ isBlocked K m v₀ →
      (1 - (d2Before K v₀ rem : ℚ) * δ) * (1 - δ) * cParam δ ≤
        expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
          (phase1 K S hS (fun _ _ _ => .stop) rem hnd hsub q m hinv)
  | [], _, _, hv0, _, _, _, _ => (List.not_mem_nil hv0).elim
  | v :: rest, hnd, hsub, hv0, q, m, hinv, hnb0 => by
      have hc0 : 0 < cParam δ := cParam_pos hδ0 hδ4
      have h1δ : 0 < 1 - δ := by linarith
      have hC' : 0 ≤ (1 - δ) * cParam δ := mul_nonneg (le_of_lt h1δ) (le_of_lt hc0)
      by_cases hvv : v = v₀
      · subst hvv
        rw [phase1_self_gain K h_cubic δ hδ0 hδ4 S hS v rest hnd hsub q m hinv]
        simp [hnb0, d2Before]
      · have hv0_rest : v₀ ∈ rest := by
          rcases List.mem_cons.1 hv0 with h | h
          · exact (hvv h.symm).elim
          · exact h
        have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
        have hsub_rest : ∀ w ∈ rest, w ∈ S := fun w hw => hsub w (List.mem_cons_of_mem v hw)
        have hvS : v ∈ S := hsub v List.mem_cons_self
        have hv0S : v₀ ∈ S := hsub_rest v₀ hv0_rest
        have hnot_adj : ¬ K.Adj v₀ v := hS v₀ hv0S v hvS
        have ih := phase1_gain_lower_bound h_cubic δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_rest
        have hnot_own : ∀ e ∈ q, gadgetOwner K e ≠ some v := fun e he hown =>
          (hinv.hq_owner_S e he v hown).2 List.mem_cons_self
        have heA_nm : eA K v ∉ m := fun h => hnot_own _ (hinv.hm_sub_q h) (by simp [gadgetOwner])
        have heD_nm : eDummy K v ∉ insert (eA K v) m := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => by have := congrArg (classifyEdge K) h; simp at this,
                 fun h => hnot_own _ (hinv.hm_sub_q h) (by simp [gadgetOwner])⟩
        have hnb_A : ¬ isBlocked K (insert (eA K v) m) v₀ :=
          not_isBlocked_insert K hnb0 heA_nm (fun u hu => by
            simp only [bridgeTarget, classifyEdge_eA, Option.some.injEq] at hu
            subst hu; exact hnot_adj)
        have hnb_D : ¬ isBlocked K (insert (eDummy K v) (insert (eA K v) m)) v₀ :=
          not_isBlocked_insert K hnb_A heD_nm (fun u hu => by simp [bridgeTarget] at hu)
        by_cases hd2 : ∃ u : V_K, K.Adj v₀ u ∧ K.Adj u v
        · -- `v` IS a distance-2 neighbor of `v₀`: `d2Before (v :: rest) = 1 + d2Before rest`
          have hd2_eq : (d2Before K v₀ (v :: rest) : ℚ) = 1 + (d2Before K v₀ rest : ℚ) := by
            have hne' : ¬ (v = v₀) := hvv
            simp [d2Before, hne', hd2]
          rw [hd2_eq]
          simp only [phase1]
          split_ifs with hblk
          · refine le_trans ?_ (ih q m _ hnb0)
            have hδpos : 0 ≤ δ := le_of_lt hδ0
            nlinarith
          · simp only [expectedLeaf]
            have hpA : (gkQC K δ hδ0 hδ4).prob (eA K v) = 1 - δ := by
              change gkProb K δ (eA K v) = 1 - δ; simp [gkProb, isRiskyEdge]
            have hpD : (gkQC K δ hδ0 hδ4).prob (eDummy K v) = 1 - δ := by
              change gkProb K δ (eDummy K v) = 1 - δ; simp [gkProb, isRiskyEdge]
            rw [hpA, hpD]
            have hOut_nn : ∀ (ds : List K.Dart) (hnd_d : ds.Nodup) (hfst : ∀ d ∈ ds, d.fst = v)
                (q' m' : Finset (Sym2 (GV K))) (hinv' : Phase1Inv K S rest q' m')
                (heA : eA K v ∈ m') (hnb : bMatched K m' v = false)
                (hds : ∀ d ∈ ds, eOut K d ∉ q' ∧ rCount K m' d.snd = 0),
                0 ≤ expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
                  (tryOutPorts K S v hvS hS rest (List.nodup_cons.1 hnd).1
                    (phase1 K S hS (fun _ _ _ => .stop) rest hnd_rest hsub_rest)
                    ds hnd_d hfst q' m' hinv' heA hnb hds) := by
              have hnn := phase1_gain_nonneg K h_cubic δ hδ0 hδ4 S hS v₀ rest hnd_rest hsub_rest hv0_rest
              intro ds
              induction ds with
              | nil => intro _ _ q' m' hinv' _ _ _; exact hnn q' m' hinv'
              | cons d ds' ihds =>
                intro hnd_d hfst q' m' hinv' heA hnb hds
                simp only [tryOutPorts, expectedLeaf]
                have hp0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob (eOut K d) :=
                  le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos _ (eOut_mem K d))
                have hp1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob (eOut K d) :=
                  sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one _ (eOut_mem K d))
                exact add_nonneg (mul_nonneg hp0 (hnn _ _ _))
                  (mul_nonneg hp1 (ihds _ _ _ _ _ _ _ _))
            -- Key algebra: `(1 - δ)^2 + δ = 1 - δ + δ^2`, and
            -- `(1 - δ + δ^2) * (1 - k * δ) = (1 - (1 + k) * δ) + δ^2 * (1 + k * (1 - δ)) ≥ 1 - (1 + k) * δ`!
            set k : ℚ := (d2Before K v₀ rest : ℚ)
            have hk0 : 0 ≤ k := Nat.cast_nonneg _
            have hpoly : (1 - (1 + k) * δ) ≤ ((1 - δ) * (1 - δ) + (1 - (1 - δ))) * (1 - k * δ) := by
              have hid : ((1 - δ) * (1 - δ) + (1 - (1 - δ))) * (1 - k * δ) - (1 - (1 + k) * δ) =
                  δ ^ 2 * (1 + k * (1 - δ)) := by ring
              have hnn : 0 ≤ δ ^ 2 * (1 + k * (1 - δ)) := by positivity
              linarith
            have hmul := mul_le_mul_of_nonneg_right hpoly hC'
            refine le_trans (by linarith : (1 - (1 + k) * δ) * (1 - δ) * cParam δ ≤
              (1 - δ) * ((1 - δ) * ((1 - k * δ) * (1 - δ) * cParam δ) + (1 - (1 - δ)) * 0) +
              (1 - (1 - δ)) * ((1 - k * δ) * (1 - δ) * cParam δ)) ?_
            refine add_le_add ?_ ?_
            · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (le_of_lt h1δ)
              · exact mul_le_mul_of_nonneg_left (ih _ _ _ hnb_D) (le_of_lt h1δ)
              · exact mul_le_mul_of_nonneg_left (hOut_nn _ _ _ _ _ _ _ _ _) (by linarith)
            · exact mul_le_mul_of_nonneg_left (ih _ _ _ hnb0) (by linarith)
        · -- `v` is NOT a distance-2 neighbor of `v₀`: `d2Before (v :: rest) = d2Before rest`
          have hd2_eq : d2Before K v₀ (v :: rest) = d2Before K v₀ rest := by
            simp [d2Before, hvv, hd2]
          rw [hd2_eq]
          simp only [phase1]
          split_ifs with hblk
          · exact ih q m _ hnb0
          · simp only [expectedLeaf]
            have hOut_lb : ∀ (ds : List K.Dart) (hnd_d : ds.Nodup) (hfst : ∀ d ∈ ds, d.fst = v)
                (q' m' : Finset (Sym2 (GV K))) (hinv' : Phase1Inv K S rest q' m')
                (heA : eA K v ∈ m') (hnb : bMatched K m' v = false)
                (hds : ∀ d ∈ ds, eOut K d ∉ q' ∧ rCount K m' d.snd = 0)
                (hnb_cur : ¬ isBlocked K m' v₀),
                (1 - (d2Before K v₀ rest : ℚ) * δ) * (1 - δ) * cParam δ ≤
                  expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v₀)
                    (tryOutPorts K S v hvS hS rest (List.nodup_cons.1 hnd).1
                      (phase1 K S hS (fun _ _ _ => .stop) rest hnd_rest hsub_rest)
                      ds hnd_d hfst q' m' hinv' heA hnb hds) := by
              intro ds
              induction ds with
              | nil => intro _ _ q' m' hinv' _ _ _ hnb_cur; exact ih q' m' hinv' hnb_cur
              | cons d ds' ihds =>
                intro hnd_d hfst q' m' hinv' heA hnb hds hnb_cur
                simp only [tryOutPorts, expectedLeaf]
                have hnm : eOut K d ∉ m' := fun h => (hds d List.mem_cons_self).1 (hinv'.hm_sub_q h)
                have hnb_T : ¬ isBlocked K (insert (eOut K d) m') v₀ :=
                  not_isBlocked_insert K hnb_cur hnm (fun u hu hadj => by
                    simp only [bridgeTarget, classifyEdge_eOut, Option.some.injEq] at hu
                    subst hu
                    exact hd2 ⟨d.snd, hadj, K.symm (hfst d List.mem_cons_self ▸ d.adj)⟩)
                have hp0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob (eOut K d) :=
                  le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos _ (eOut_mem K d))
                have hp1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob (eOut K d) :=
                  sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one _ (eOut_mem K d))
                set B := (1 - (d2Before K v₀ rest : ℚ) * δ) * (1 - δ) * cParam δ
                have heqB : B = (gkQC K δ hδ0 hδ4).prob (eOut K d) * B +
                    (1 - (gkQC K δ hδ0 hδ4).prob (eOut K d)) * B := by ring
                rw [heqB]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left (ih _ _ _ hnb_T) hp0)
                  (mul_le_mul_of_nonneg_left (ihds _ _ _ _ _ _ _ _ hnb_cur) hp1)
            have hpA0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob (eA K v) :=
              le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos _ (eA_mem K v))
            have hpA1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob (eA K v) :=
              sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one _ (eA_mem K v))
            have hpD0 : 0 ≤ (gkQC K δ hδ0 hδ4).prob (eDummy K v) :=
              le_of_lt ((gkQC K δ hδ0 hδ4).prob_pos _ (eDummy_mem K v))
            have hpD1 : 0 ≤ 1 - (gkQC K δ hδ0 hδ4).prob (eDummy K v) :=
              sub_nonneg.2 ((gkQC K δ hδ0 hδ4).prob_le_one _ (eDummy_mem K v))
            set B := (1 - (d2Before K v₀ rest : ℚ) * δ) * (1 - δ) * cParam δ
            have hstep1 : B = (gkQC K δ hδ0 hδ4).prob (eA K v) *
                ((gkQC K δ hδ0 hδ4).prob (eDummy K v) * B +
                  (1 - (gkQC K δ hδ0 hδ4).prob (eDummy K v)) * B) +
                (1 - (gkQC K δ hδ0 hδ4).prob (eA K v)) * B := by ring
            rw [hstep1]
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ih _ _ _ hnb0) hpA1)
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hpA0
            · exact mul_le_mul_of_nonneg_left (ih _ _ _ hnb_D) hpD0
            · exact mul_le_mul_of_nonneg_left (hOut_lb _ _ _ _ _ _ _ _ _ hnb_A) hpD1

/-- **Theorem 3 (Completeness):** For every independent set `S` of a cubic graph `K`,
    `expectedQC (completenessPolicy K S hS) ≥ 4n + (1 - 6δ)(1 - δ) C(δ) |S|`. -/
theorem completeness_bound (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {S : Finset V_K} (hS : K.IsIndepSet S) :
    4 * (Fintype.card V_K : ℚ) + (1 - 6 * δ) * (1 - δ) * cParam δ * (S.card : ℚ) ≤
      expectedQC (gkQC K δ hδ0 hδ4) (completenessPolicy K S hS) := by
  unfold completenessPolicy
  rw [expectedQC_phase1_safe K h_cubic δ hδ0 hδ4 S hS]
  rw [expectedLeaf_add, expectedLeaf_const]
  -- Distribute `expectedLeaf` over `∑ v ∈ S`
  have hsum_leaf : ∀ (T : Finset V_K) (π : RandQCPolicy (GK K) ∅ ∅),
      expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => ∑ v ∈ T, vertexNetGain K δ m_end v) π =
      ∑ v ∈ T, expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v) π := by
    intro T π
    induction T using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact expectedLeaf_const _ 0 π
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [expectedLeaf_add, ih]
  rw [hsum_leaf]
  have hperv : ∀ v ∈ S,
      (1 - 6 * δ) * (1 - δ) * cParam δ ≤
        expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v)
          (phase1 K S hS (fun _ _ _ => .stop) S.toList (Finset.nodup_toList S)
            (fun w hw => Finset.mem_toList.1 hw) ∅ ∅ (phase1Inv_init K S)) := by
    intro v hv
    have hnb0 : ¬ isBlocked K ∅ v := by
      rintro ⟨u, _, hr⟩; simp [rCount] at hr
    have hlb := phase1_gain_lower_bound K h_cubic δ hδ0 hδ4 S hS v S.toList
      (Finset.nodup_toList S) (fun w hw => Finset.mem_toList.1 hw) (Finset.mem_toList.2 hv)
      ∅ ∅ (phase1Inv_init K S) hnb0
    have hd2_6 : (d2Before K v S.toList : ℚ) ≤ 6 := by
      exact_mod_cast d2Before_le_six K h_cubic v (Finset.nodup_toList S)
    have hC' : 0 ≤ (1 - δ) * cParam δ :=
      mul_nonneg (by linarith) (le_of_lt (cParam_pos hδ0 hδ4))
    have hmono : (1 - 6 * δ) * ((1 - δ) * cParam δ) ≤
        (1 - (d2Before K v S.toList : ℚ) * δ) * ((1 - δ) * cParam δ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hC'
    linarith
  have hsum_ge : (1 - 6 * δ) * (1 - δ) * cParam δ * (S.card : ℚ) ≤
      ∑ v ∈ S, expectedLeaf (gkQC K δ hδ0 hδ4) (fun m_end => vertexNetGain K δ m_end v)
        (phase1 K S hS (fun _ _ _ => .stop) S.toList (Finset.nodup_toList S)
          (fun w hw => Finset.mem_toList.1 hw) ∅ ∅ (phase1Inv_init K S)) := by
    have hconst : (1 - 6 * δ) * (1 - δ) * cParam δ * (S.card : ℚ) =
        ∑ _v ∈ S, ((1 - 6 * δ) * (1 - δ) * cParam δ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst]
    exact Finset.sum_le_sum hperv
  exact add_le_add le_rfl hsum_ge

theorem completeness_opt_qc (h_cubic : ∀ v : V_K, K.degree v = 3)
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    4 * (Fintype.card V_K : ℚ) + (1 - 6 * δ) * (1 - δ) * cParam δ * (K.alphaIS : ℚ) ≤
      OPT_QC (gkQC K δ hδ0 hδ4) := by
  obtain ⟨S, hS, hcard⟩ := K.exists_isIndepSet_card_eq_alphaIS
  rw [← hcard]
  exact le_trans (completeness_bound K h_cubic δ hδ0 hδ4 hS)
    (expectedQC_le_OPT_QC (gkQC K δ hδ0 hδ4) (completenessPolicy K S hS))

end GadgetGraph

/-! ## Section 5: Stage 3 — Proposition 5 (`Gap-MAX-E3SAT(B)` to Cubic MAX-IS) and Main Theorem -/

section Proposition5

/-- An `E3SAT(B)` formula with `m` clauses of 3 distinct variables and at most `B`
    occurrences per variable. -/
structure E3CNF (m B : ℕ) where
  clauses : Fin m → Fin 3 → ℕ × Bool
  distinct_vars : ∀ c : Fin m, Function.Injective (fun j : Fin 3 => (clauses c j).1)
  bounded_occ : ∀ x : ℕ,
    ((Finset.univ : Finset (Fin m × Fin 3)).filter (fun p => (clauses p.1 p.2).1 = x)).card ≤ B

def satCount {m B : ℕ} (Φ : E3CNF m B) (assign : ℕ → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter
    (fun c => ∃ j : Fin 3, assign (Φ.clauses c j).1 = (Φ.clauses c j).2)).card

def usedVars {m B : ℕ} (Φ : E3CNF m B) : Finset ℕ :=
  (Finset.univ : Finset (Fin m × Fin 3)).image (fun p => (Φ.clauses p.1 p.2).1)

def maxSat {m B : ℕ} (Φ : E3CNF m B) : ℕ :=
  (usedVars Φ).powerset.sup (fun T => satCount Φ (fun x => decide (x ∈ T)))

lemma satCount_le_maxSat {m B : ℕ} (Φ : E3CNF m B) (assign : ℕ → Bool) :
    satCount Φ assign ≤ maxSat Φ := by
  let T : Finset ℕ := (usedVars Φ).filter (fun x => assign x = true)
  have hT_sub : T ∈ (usedVars Φ).powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have heq : satCount Φ assign = satCount Φ (fun x => decide (x ∈ T)) := by
    unfold satCount
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr fun j => ?_
    have hmem_u : (Φ.clauses c j).1 ∈ usedVars Φ :=
      Finset.mem_image.2 ⟨(c, j), Finset.mem_univ _, rfl⟩
    have hval : decide ((Φ.clauses c j).1 ∈ T) = assign (Φ.clauses c j).1 := by
      cases ha : assign (Φ.clauses c j).1 <;> simp [T, hmem_u, ha]
    rw [hval]
  rw [heq]
  exact Finset.le_sup (f := fun T => satCount Φ (fun x => decide (x ∈ T))) hT_sub

lemma exists_assign_eq_maxSat {m B : ℕ} (Φ : E3CNF m B) :
    ∃ assign : ℕ → Bool, satCount Φ assign = maxSat Φ := by
  unfold maxSat
  have hne : (usedVars Φ).powerset.Nonempty := ⟨∅, Finset.mem_powerset.2 (Finset.empty_subset _)⟩
  obtain ⟨T, _, hTeq⟩ := Finset.exists_mem_eq_sup _ hne (fun T => satCount Φ (fun x => decide (x ∈ T)))
  exact ⟨fun x => decide (x ∈ T), hTeq.symm⟩

/-! ### Step 1 of Proposition 5: Conflict Graph `H(Φ)` -/

def conflictAdj {m B : ℕ} (Φ : E3CNF m B) (p₁ p₂ : Fin m × Fin 3) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2) ∨
  (p₁.1 ≠ p₂.1 ∧ (Φ.clauses p₁.1 p₁.2).1 = (Φ.clauses p₂.1 p₂.2).1 ∧
    (Φ.clauses p₁.1 p₁.2).2 ≠ (Φ.clauses p₂.1 p₂.2).2)

def conflictGraph {m B : ℕ} (Φ : E3CNF m B) : SGraph (Fin m × Fin 3) where
  Adj := conflictAdj Φ
  symm := by
    intro p₁ p₂ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm, h3.symm⟩
  loopless := by
    intro p h
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩
    · exact h2 rfl
    · exact h1 rfl

instance instDecidableConflictAdj {m B : ℕ} (Φ : E3CNF m B) :
    DecidableRel (conflictGraph Φ).Adj := fun p₁ p₂ => by
  change Decidable (conflictAdj Φ p₁ p₂)
  unfold conflictAdj
  infer_instance

lemma conflictGraph_degree_bounds {m B : ℕ} (Φ : E3CNF m B) (hB : 1 ≤ B) (p : Fin m × Fin 3) :
    2 ≤ (conflictGraph Φ).degree p ∧ (conflictGraph Φ).degree p ≤ B + 1 := by
  let clauseMates : Finset (Fin m × Fin 3) :=
    (Finset.univ.filter (fun j : Fin 3 => j ≠ p.2)).image (fun j => (p.1, j))
  let otherOccs : Finset (Fin m × Fin 3) :=
    ((Finset.univ : Finset (Fin m × Fin 3)).filter
      (fun q => (Φ.clauses q.1 q.2).1 = (Φ.clauses p.1 p.2).1)).erase p
  have hcm_card : clauseMates.card = 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hfilt : (Finset.univ.filter (fun j : Fin 3 => j ≠ p.2)) = Finset.univ.erase p.2 := by
      ext j; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcm_sub : clauseMates ⊆ (conflictGraph Φ).neighborFinset p := by
    intro q hq
    simp only [clauseMates, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨j, hj, rfl⟩
    rw [SGraph.mem_neighborFinset]
    exact Or.inl ⟨rfl, hj.symm⟩
  have hnb_sub : (conflictGraph Φ).neighborFinset p ⊆ clauseMates ∪ otherOccs := by
    intro q hq
    rw [SGraph.mem_neighborFinset] at hq
    simp only [Finset.mem_union]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · left
      refine Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.symm⟩, ?_⟩
      exact Prod.ext h1 rfl
    · right
      refine Finset.mem_erase.2 ⟨fun h => h1 (congrArg Prod.fst h).symm,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.symm⟩⟩
  have hocc_le : otherOccs.card ≤ B - 1 := by
    have hp_mem : p ∈ (Finset.univ : Finset (Fin m × Fin 3)).filter
        (fun q => (Φ.clauses q.1 q.2).1 = (Φ.clauses p.1 p.2).1) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hcard_eq : otherOccs.card =
        ((Finset.univ : Finset (Fin m × Fin 3)).filter
          (fun q => (Φ.clauses q.1 q.2).1 = (Φ.clauses p.1 p.2).1)).card - 1 :=
      Finset.card_erase_of_mem hp_mem
    have hleB := Φ.bounded_occ (Φ.clauses p.1 p.2).1
    omega
  constructor
  · exact le_trans (le_of_eq hcm_card.symm) (Finset.card_le_card hcm_sub)
  · calc (conflictGraph Φ).degree p
        ≤ (clauseMates ∪ otherOccs).card := Finset.card_le_card hnb_sub
      _ ≤ clauseMates.card + otherOccs.card := Finset.card_union_le _ _
      _ ≤ 2 + (B - 1) := Nat.add_le_add (le_of_eq hcm_card) hocc_le
      _ = B + 1 := by omega

lemma conflictGraph_alphaIS_eq_maxSat {m B : ℕ} (Φ : E3CNF m B) :
    (conflictGraph Φ).alphaIS = maxSat Φ := by
  apply le_antisymm
  · obtain ⟨I, hI, hIcard⟩ := (conflictGraph Φ).exists_isIndepSet_card_eq_alphaIS
    let assign : ℕ → Bool := fun x =>
      decide (∃ p ∈ I, (Φ.clauses p.1 p.2).1 = x ∧ (Φ.clauses p.1 p.2).2 = true)
    have hle : I.card ≤ satCount Φ assign := by
      unfold satCount
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        have hpI : p ∈ I := hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨p.2, ?_⟩
        cases hpol : (Φ.clauses p.1 p.2).2
        · -- Negative literal: `assign x = false` because no positive occurrence lies in `I`
          simp only [assign, decide_eq_false_iff_not, not_exists, not_and]
          intro q hqI hvar htrue
          by_cases hcl : p.1 = q.1
          · have hneq : p.2 ≠ q.2 := by
              intro hj
              have hcl2 : Φ.clauses p.1 p.2 = Φ.clauses q.1 q.2 := by rw [hcl, hj]
              have := congrArg Prod.snd hcl2
              rw [hpol, htrue] at this; cases this
            exact hI p hpI q hqI (Or.inl ⟨hcl, hneq⟩)
          · exact hI p hpI q hqI (Or.inr ⟨hcl, hvar.symm, by rw [hpol, htrue]; decide⟩)
        · -- Positive literal: witnessed by `p ∈ I` itself
          simp only [assign, decide_eq_true_eq]
          exact ⟨p, hpI, rfl, hpol⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        by_contra hne
        have hj : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hEq h)
        exact hI p₁ hp₁ p₂ hp₂ (Or.inl ⟨hEq, hj⟩)
    rw [← hIcard]
    exact le_trans hle (satCount_le_maxSat Φ assign)
  · obtain ⟨assign, hassign⟩ := exists_assign_eq_maxSat Φ
    rw [← hassign]
    let satClauses := (Finset.univ : Finset (Fin m)).filter
      (fun c => ∃ j : Fin 3, assign (Φ.clauses c j).1 = (Φ.clauses c j).2)
    let pick (c : Fin m) : Fin 3 :=
      if h : ∃ j : Fin 3, assign (Φ.clauses c j).1 = (Φ.clauses c j).2 then
        Classical.choose h
      else 0
    have hpick : ∀ c ∈ satClauses,
        assign (Φ.clauses c (pick c)).1 = (Φ.clauses c (pick c)).2 := by
      intro c hc
      have hex : ∃ j : Fin 3, assign (Φ.clauses c j).1 = (Φ.clauses c j).2 :=
        (Finset.mem_filter.1 hc).2
      simp only [pick, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    let I : Finset (Fin m × Fin 3) := satClauses.image (fun c => (c, pick c))
    have hI_indep : (conflictGraph Φ).IsIndepSet I := by
      intro p₁ hp₁ p₂ hp₂ hadj
      rcases Finset.mem_image.1 hp₁ with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.1 hp₂ with ⟨c₂, hc₂, rfl⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨_, hvar, hpol⟩
      · subst h1; exact h2 rfl
      · have h1 := hpick c₁ hc₁
        have h2 := hpick c₂ hc₂
        rw [hvar] at h1
        exact hpol (h1.symm.trans h2)
    have hI_card : I.card = satClauses.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    change satClauses.card ≤ (conflictGraph Φ).alphaIS
    rw [← hI_card]
    exact (conflictGraph Φ).card_le_alphaIS hI_indep

/-! ### Step 2 of Proposition 5: Vertex Splitting (`Δ|V| = +2, Δexcess = -1, Δα = +1`) -/

def splitAdj {V : Type} [DecidableEq V] (G : SGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) (N₁ : Finset V) : V ⊕ Fin 2 → V ⊕ Fin 2 → Prop
  | .inl x, .inl y =>
      if x = v then y ∈ N₁
      else if y = v then x ∈ N₁
      else G.Adj x y
  | .inl x, .inr i =>
      if i = 0 then x = v else x ∈ G.neighborFinset v \ N₁
  | .inr i, .inl x =>
      if i = 0 then x = v else x ∈ G.neighborFinset v \ N₁
  | .inr i, .inr j => i ≠ j

def splitGraph {V : Type} [Fintype V] [DecidableEq V] (G : SGraph V) [DecidableRel G.Adj]
    (v : V) (N₁ : Finset V) (hN₁ : N₁ ⊆ G.neighborFinset v) : SGraph (V ⊕ Fin 2) where
  Adj := splitAdj G v N₁
  symm := by
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        simp only [splitAdj] at h ⊢
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx; subst hy
          simp only [↓reduceIte] at h
          exact (G.loopless _ ((G.mem_neighborFinset).1 (hN₁ h))).elim
        · simp only [hx, hy, ↓reduceIte] at h ⊢; exact h
        · simp only [hx, hy, ↓reduceIte] at h ⊢; exact h
        · simp only [hx, hy, ↓reduceIte] at h ⊢; exact G.symm h
      | inr i => simpa [splitAdj] using h
    | inr i =>
      cases b with
      | inl x => simpa [splitAdj] using h
      | inr j => exact Ne.symm h
  loopless := by
    intro a h
    cases a with
    | inl x =>
      simp only [splitAdj] at h
      split_ifs at h with hx
      · subst hx; exact G.loopless _ ((G.mem_neighborFinset).1 (hN₁ h))
      · exact G.loopless x h
    | inr i => exact h rfl

instance instDecidableSplitAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SGraph V) [DecidableRel G.Adj] (v : V) (N₁ : Finset V) (hN₁ : N₁ ⊆ G.neighborFinset v) :
    DecidableRel (splitGraph G v N₁ hN₁).Adj := fun a b => by
  change Decidable (splitAdj G v N₁ a b)
  cases a <;> cases b <;> unfold splitAdj <;> infer_instance

lemma splitGraph_degrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SGraph V) [DecidableRel G.Adj] (v : V) (N₁ : Finset V)
    (hN₁ : N₁ ⊆ G.neighborFinset v) (hcard1 : N₁.card = 2) :
    let G' := splitGraph G v N₁ hN₁
    G'.degree (.inl v) = 3 ∧
    G'.degree (.inr 0) = 2 ∧
    G'.degree (.inr 1) = G.degree v - 1 ∧
    ∀ w : V, w ≠ v → G'.degree (.inl w) = G.degree w := by
  intro G'
  have hv_not_nb : v ∉ G.neighborFinset v := by rw [G.mem_neighborFinset]; exact G.loopless v
  have hv_not_N1 : v ∉ N₁ := fun h => hv_not_nb (hN₁ h)
  -- Degree of `inl v`: `N₁.image inl ∪ {inr 0}` -> `2 + 1 = 3`
  have hdeg_v : G'.degree (.inl v) = 3 := by
    have hnb : G'.neighborFinset (.inl v) = insert (.inr 0) (N₁.image Sum.inl) := by
      ext u
      simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      cases u with
      | inl y => simp [G', splitGraph, splitAdj]
      | inr i => fin_cases i <;> simp [G', splitGraph, splitAdj, hv_not_N1, hv_not_nb]
    have hnot : (Sum.inr 0 : V ⊕ Fin 2) ∉ N₁.image Sum.inl := by simp
    rw [SGraph.degree, hnb, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ Sum.inl_injective, hcard1]
  -- Degree of `inr 0`: `{inl v, inr 1}` -> `2`
  have hdeg_0 : G'.degree (.inr 0) = 2 := by
    have hnb : G'.neighborFinset (.inr 0) = {.inl v, .inr 1} := by
      ext u
      simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases u with
      | inl y => simp [G', splitGraph, splitAdj]
      | inr i => fin_cases i <;> simp [G', splitGraph, splitAdj]
    rw [SGraph.degree, hnb, Finset.card_pair (by simp)]
  -- Degree of `inr 1`: `(N(v) \ N₁).image inl ∪ {inr 0}` -> `(deg v - 2) + 1 = deg v - 1`
  have hdeg_1 : G'.degree (.inr 1) = G.degree v - 1 := by
    have hnb : G'.neighborFinset (.inr 1) = insert (.inr 0) ((G.neighborFinset v \ N₁).image Sum.inl) := by
      ext u
      simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      cases u with
      | inl y => simp [G', splitGraph, splitAdj]
      | inr i => fin_cases i <;> simp [G', splitGraph, splitAdj]
    have hnot : (Sum.inr 0 : V ⊕ Fin 2) ∉ (G.neighborFinset v \ N₁).image Sum.inl := by simp
    have hcard_sd : (G.neighborFinset v \ N₁).card = G.degree v - 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hN₁, hcard1]; rfl
    have h2le : 2 ≤ G.degree v := by
      rw [← hcard1]; exact Finset.card_le_card hN₁
    rw [SGraph.degree, hnb, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ Sum.inl_injective, hcard_sd]
    omega
  -- Degree of `inl w` (`w ≠ v`): unchanged!
  have hdeg_w : ∀ w : V, w ≠ v → G'.degree (.inl w) = G.degree w := by
    intro w hne
    have hnb_bij : G'.degree (.inl w) = G.degree w := by
      unfold SGraph.degree
      refine Finset.card_bij
        (fun (u : V ⊕ Fin 2) _ => match u with | .inl y => y | .inr _ => v)
        ?_ ?_ ?_
      · intro u hu
        have hadj : G'.Adj (.inl w) u := (G'.mem_neighborFinset).1 hu
        rw [G.mem_neighborFinset]
        cases u with
        | inl y =>
          simp only [G', splitGraph, splitAdj, hne, ↓reduceIte] at hadj
          split_ifs at hadj with hyv
          · subst hyv; exact G.symm ((G.mem_neighborFinset).1 (hN₁ hadj))
          · exact hadj
        | inr i =>
          simp only [G', splitGraph, splitAdj] at hadj
          fin_cases i
          · simp [hne] at hadj
          · simp only [Finset.mem_sdiff, G.mem_neighborFinset] at hadj
            exact G.symm hadj.1
      · intro u₁ h₁ u₂ h₂ hEq
        have ha₁ : G'.Adj (.inl w) u₁ := (G'.mem_neighborFinset).1 h₁
        have ha₂ : G'.Adj (.inl w) u₂ := (G'.mem_neighborFinset).1 h₂
        cases u₁ with
        | inl y₁ =>
          cases u₂ with
          | inl y₂ => dsimp at hEq; subst hEq; rfl
          | inr i₂ =>
            dsimp at hEq; subst hEq
            simp only [G', splitGraph, splitAdj, hne, ↓reduceIte] at ha₁
            simp only [G', splitGraph, splitAdj] at ha₂
            fin_cases i₂
            · simp [hne] at ha₂
            · simp only [Finset.mem_sdiff] at ha₂
              exact (ha₂.2 ha₁).elim
        | inr i₁ =>
          cases u₂ with
          | inl y₂ =>
            dsimp at hEq; subst hEq
            simp only [G', splitGraph, splitAdj, hne, ↓reduceIte] at ha₂
            simp only [G', splitGraph, splitAdj] at ha₁
            fin_cases i₁
            · simp [hne] at ha₁
            · simp only [Finset.mem_sdiff] at ha₁
              exact (ha₁.2 ha₂).elim
          | inr i₂ =>
            simp only [G', splitGraph, splitAdj] at ha₁ ha₂
            fin_cases i₁ <;> fin_cases i₂ <;> simp [hne] at ha₁ ha₂ ⊢
      · intro y hy
        rw [G.mem_neighborFinset] at hy
        by_cases hyv : y = v
        · subst hyv
          by_cases hwN1 : w ∈ N₁
          · exact ⟨.inl y, by rw [SGraph.mem_neighborFinset]; simp [G', splitGraph, splitAdj, hne, hwN1], rfl⟩
          · refine ⟨.inr 1, ?_, rfl⟩
            rw [SGraph.mem_neighborFinset]
            simp [G', splitGraph, splitAdj, G.mem_neighborFinset, G.symm hy, hwN1]
        · exact ⟨.inl y, by rw [SGraph.mem_neighborFinset]; simp [G', splitGraph, splitAdj, hne, hyv, hy], rfl⟩
    exact hnb_bij
  exact ⟨hdeg_v, hdeg_0, hdeg_1, hdeg_w⟩

lemma splitGraph_alphaIS {V : Type} [Fintype V] [DecidableEq V]
    (G : SGraph V) [DecidableRel G.Adj] (v : V) (N₁ : Finset V)
    (hN₁ : N₁ ⊆ G.neighborFinset v) :
    (splitGraph G v N₁ hN₁).alphaIS = G.alphaIS + 1 := by
  let G' := splitGraph G v N₁ hN₁
  apply le_antisymm
  · obtain ⟨J, hJ, hJcard⟩ := G'.exists_isIndepSet_card_eq_alphaIS
    rw [← hJcard]
    let Jrest : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ Sum.inl w ∈ J)
    let Jtri : Finset (V ⊕ Fin 2) := J.filter (fun u => u = .inl v ∨ u = .inr 0 ∨ u = .inr 1)
    have hcard_split : J.card = Jrest.card + Jtri.card := by
      have hpart : J = Jrest.image Sum.inl ∪ Jtri := by
        ext u
        simp only [Finset.mem_union, Finset.mem_image, Jrest, Jtri, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases u with
        | inl w =>
          by_cases hwv : w = v
          · subst hwv; simp
          · simp [hwv]
        | inr i =>
          fin_cases i <;> simp
      have hdisj : Disjoint (Jrest.image Sum.inl) Jtri := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        rcases Finset.mem_image.1 h1 with ⟨w, hw, rfl⟩
        have hne : w ≠ v := (Finset.mem_filter.1 hw).2.1
        have htri := (Finset.mem_filter.1 h2).2
        simp [hne] at htri
      rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective]
    have hJrest_indep : G.IsIndepSet Jrest := by
      intro x hx y hy hadj
      simp only [Jrest, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hJ (.inl x) hx.2 (.inl y) hy.2 (by simp [G', splitGraph, splitAdj, hx.1, hy.1, hadj])
    have htri_sub : Jtri ⊆ {.inl v, .inr 0, .inr 1} := by
      intro u hu
      have h := (Finset.mem_filter.1 hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h
    by_cases h0 : (Sum.inr 0 : V ⊕ Fin 2) ∈ Jtri
    · have htri_eq : Jtri ⊆ {.inr 0} := by
        intro u hu
        have huJ : u ∈ J := (Finset.mem_filter.1 hu).1
        have h0J : (Sum.inr 0 : V ⊕ Fin 2) ∈ J := (Finset.mem_filter.1 h0).1
        rcases (Finset.mem_filter.1 hu).2 with rfl | rfl | rfl
        · exact (hJ (.inl v) huJ (.inr 0) h0J (by simp [G', splitGraph, splitAdj])).elim
        · exact Finset.mem_singleton_self _
        · exact (hJ (.inr 1) huJ (.inr 0) h0J (by simp [G', splitGraph, splitAdj])).elim
      have htri_le1 : Jtri.card ≤ 1 :=
        le_trans (Finset.card_le_card htri_eq) (by simp)
      have hrest_le : Jrest.card ≤ G.alphaIS := G.card_le_alphaIS hJrest_indep
      omega
    · have htri_sub2 : Jtri ⊆ {.inl v, .inr 1} := by
        intro u hu
        rcases (Finset.mem_filter.1 hu).2 with rfl | rfl | rfl
        · simp
        · exact (h0 hu).elim
        · simp
      have htri_le2 : Jtri.card ≤ 2 :=
        le_trans (Finset.card_le_card htri_sub2) (by rw [Finset.card_pair (by simp)])
      by_cases hboth : (Sum.inl v : V ⊕ Fin 2) ∈ Jtri ∧ (Sum.inr 1 : V ⊕ Fin 2) ∈ Jtri
      · -- Both `inl v` and `inr 1` are in `J`, so `v` is non-adjacent to all of `Jrest`!
        have hv_not : v ∉ Jrest := by simp [Jrest]
        have hins_indep : G.IsIndepSet (insert v Jrest) := by
          intro x hx y hy hadj
          simp only [Finset.mem_insert] at hx hy
          have hno_nb : ∀ w ∈ Jrest, ¬ G.Adj v w := by
            intro w hw hadjv
            simp only [Jrest, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            by_cases hwN1 : w ∈ N₁
            · exact hJ (.inl v) (Finset.mem_filter.1 hboth.1).1 (.inl w) hw.2
                (by simp [G', splitGraph, splitAdj, hwN1])
            · exact hJ (.inr 1) (Finset.mem_filter.1 hboth.2).1 (.inl w) hw.2
                (by simp [G', splitGraph, splitAdj, G.mem_neighborFinset, hadjv, hwN1])
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.loopless _ hadj
          · exact hno_nb y hy hadj
          · exact hno_nb x hx (G.symm hadj)
          · exact hJrest_indep x hx y hy hadj
        have hle := G.card_le_alphaIS hins_indep
        rw [Finset.card_insert_of_notMem hv_not] at hle
        omega
      · have htri_le1 : Jtri.card ≤ 1 := by
          by_cases h1 : (Sum.inl v : V ⊕ Fin 2) ∈ Jtri
          · have h2 : (Sum.inr 1 : V ⊕ Fin 2) ∉ Jtri := fun h => hboth ⟨h1, h⟩
            have hsub1 : Jtri ⊆ {.inl v} := by
              intro u hu
              rcases (Finset.mem_filter.1 hu).2 with rfl | rfl | rfl
              · simp
              · exact (h0 hu).elim
              · exact (h2 hu).elim
            exact le_trans (Finset.card_le_card hsub1) (by simp)
          · have hsub1 : Jtri ⊆ {.inr 1} := by
              intro u hu
              rcases (Finset.mem_filter.1 hu).2 with rfl | rfl | rfl
              · exact (h1 hu).elim
              · exact (h0 hu).elim
              · simp
            exact le_trans (Finset.card_le_card hsub1) (by simp)
        have hrest_le : Jrest.card ≤ G.alphaIS := G.card_le_alphaIS hJrest_indep
        omega
  · obtain ⟨I, hI, hIcard⟩ := G.exists_isIndepSet_card_eq_alphaIS
    rw [← hIcard]
    by_cases hv : v ∈ I
    · let J : Finset (V ⊕ Fin 2) := insert (.inr 1) (I.image Sum.inl)
      have hJ_indep : G'.IsIndepSet J := by
        intro a ha b hb hadj
        simp only [J, Finset.mem_insert, Finset.mem_image] at ha hb
        rcases ha with rfl | ⟨x, hxI, rfl⟩ <;> rcases hb with rfl | ⟨y, hyI, rfl⟩
        · exact G'.loopless _ hadj
        · simp only [G', splitGraph, splitAdj, Fin.reduceEq, ↓reduceIte, Finset.mem_sdiff,
            G.mem_neighborFinset] at hadj
          exact hI v hv y hyI hadj.1
        · simp only [G', splitGraph, splitAdj, Fin.reduceEq, ↓reduceIte, Finset.mem_sdiff,
            G.mem_neighborFinset] at hadj
          exact hI v hv x hxI hadj.1
        · simp only [G', splitGraph, splitAdj] at hadj
          split_ifs at hadj with hxv hyv
          · subst hxv; exact hI x hxI y hyI ((G.mem_neighborFinset).1 (hN₁ hadj))
          · subst hyv; exact hI y hyI x hxI ((G.mem_neighborFinset).1 (hN₁ hadj))
          · exact hI x hxI y hyI hadj
      have hnot : (Sum.inr 1 : V ⊕ Fin 2) ∉ I.image Sum.inl := by simp
      have hcard : J.card = I.card + 1 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective]
      rw [← hcard]
      exact G'.card_le_alphaIS hJ_indep
    · let J : Finset (V ⊕ Fin 2) := insert (.inr 0) (I.image Sum.inl)
      have hJ_indep : G'.IsIndepSet J := by
        intro a ha b hb hadj
        simp only [J, Finset.mem_insert, Finset.mem_image] at ha hb
        rcases ha with rfl | ⟨x, hxI, rfl⟩ <;> rcases hb with rfl | ⟨y, hyI, rfl⟩
        · exact G'.loopless _ hadj
        · simp only [G', splitGraph, splitAdj, ↓reduceIte] at hadj; exact hv (hadj ▸ hyI)
        · simp only [G', splitGraph, splitAdj, ↓reduceIte] at hadj; exact hv (hadj ▸ hxI)
        · have hxv : x ≠ v := fun h => hv (h ▸ hxI)
          have hyv : y ≠ v := fun h => hv (h ▸ hyI)
          simp only [G', splitGraph, splitAdj, hxv, hyv, ↓reduceIte] at hadj
          exact hI x hxI y hyI hadj
      have hnot : (Sum.inr 0 : V ⊕ Fin 2) ∉ I.image Sum.inl := by simp
      have hcard : J.card = I.card + 1 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective]
      rw [← hcard]
      exact G'.card_le_alphaIS hJ_indep

/-- Degree excess above 3: `∑ v, (deg v - 3)`. -/
def degExcess {V : Type} [Fintype V] (G : SGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, (G.degree v - 3)

lemma exists_subcubic_by_splitting :
    ∀ (s : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SGraph V) [DecidableRel G.Adj],
      degExcess G = s → (∀ v : V, 2 ≤ G.degree v) →
      ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (G' : SGraph V') (_ : DecidableRel G'.Adj),
        Fintype.card V' = Fintype.card V + 2 * s ∧
        (∀ v : V', G'.degree v = 2 ∨ G'.degree v = 3) ∧
        G'.alphaIS = G.alphaIS + s := by
  intro s
  induction s with
  | zero =>
    intro V _ _ G _ hex hge2
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, by simp, ?_, by simp⟩
    intro v
    have h0 : G.degree v - 3 = 0 := by
      have hle : G.degree v - 3 ≤ ∑ w : V, (G.degree w - 3) :=
        Finset.single_le_sum (f := fun w : V => G.degree w - 3)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      change degExcess G = 0 at hex
      unfold degExcess at hex
      omega
    have h2 := hge2 v
    omega
  | succ s ih =>
    intro V _ _ G _ hex hge2
    have hex_pos : 0 < ∑ v : V, (G.degree v - 3) := by rw [← degExcess]; omega
    obtain ⟨v, _, hvpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hex_pos)
    have hv4 : 4 ≤ G.degree v := by omega
    obtain ⟨N₁, hN₁_sub, hN₁_card⟩ :=
      Finset.exists_subset_card_eq (s := G.neighborFinset v) (n := 2) (by change 2 ≤ G.degree v; omega)
    let G₁ := splitGraph G v N₁ hN₁_sub
    obtain ⟨hdv, hd0, hd1, hdw⟩ := splitGraph_degrees G v N₁ hN₁_sub hN₁_card
    have hex1 : degExcess G₁ = s := by
      unfold degExcess
      rw [Fintype.sum_sum_type]
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hsum2 : ∑ i : Fin 2, (G₁.degree (.inr i) - 3) =
          (G₁.degree (.inr 0) - 3) + (G₁.degree (.inr 1) - 3) := by
        rw [huniv2, Finset.sum_pair (by decide)]
      rw [hsum2]
      change (∑ w : V, (G₁.degree (.inl w) - 3)) + ((G₁.degree (.inr 0) - 3) + (G₁.degree (.inr 1) - 3)) = s
      rw [hd0, hd1]
      have hsum_v : ∑ w : V, (G₁.degree (.inl w) - 3) =
          (∑ w ∈ Finset.univ.erase v, (G.degree w - 3)) + (G₁.degree (.inl v) - 3) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
        congr 1
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hdw w (Finset.mem_erase.1 hw).1]
      have hsum_orig : ∑ w : V, (G.degree w - 3) =
          (∑ w ∈ Finset.univ.erase v, (G.degree w - 3)) + (G.degree v - 3) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
      rw [hsum_v, hdv]
      unfold degExcess at hex
      omega
    have hge2_1 : ∀ u : V ⊕ Fin 2, 2 ≤ G₁.degree u := by
      intro u
      cases u with
      | inl w =>
        by_cases hwv : w = v
        · subst hwv; rw [hdv]; omega
        · rw [hdw w hwv]; exact hge2 w
      | inr i =>
        fin_cases i
        · change 2 ≤ G₁.degree (.inr 0); rw [hd0]
        · change 2 ≤ G₁.degree (.inr 1); rw [hd1]; omega
    obtain ⟨V', _, _, G', _, hcard', hdeg', halpha'⟩ := ih (V ⊕ Fin 2) G₁ hex1 hge2_1
    refine ⟨V', inferInstance, inferInstance, G', inferInstance, ?_, hdeg', ?_⟩
    · rw [hcard', Fintype.card_sum, Fintype.card_fin]; omega
    · rw [halpha', splitGraph_alphaIS G v N₁ hN₁_sub]; omega

/-! ### Step 3 of Proposition 5: 5-Vertex Padding Graph `P` -/

def padAdj (i j : Fin 5) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
  (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
  (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
  (j = 1 ∧ (i = 2 ∨ i = 3)) ∨
  (i = 4 ∧ (j = 2 ∨ j = 3)) ∨
  (j = 4 ∧ (i = 2 ∨ i = 3))

def padGraph : SGraph (Fin 5) where
  Adj := padAdj
  symm := by intro i j; fin_cases i <;> fin_cases j <;> simp [padAdj]
  loopless := by intro i; fin_cases i <;> simp [padAdj]

instance instDecidablePadAdj : DecidableRel padGraph.Adj := fun i j => by
  change Decidable (padAdj i j); unfold padAdj; infer_instance

lemma padGraph_degrees :
    padGraph.degree 0 = 3 ∧ padGraph.degree 1 = 3 ∧ padGraph.degree 2 = 3 ∧
    padGraph.degree 3 = 3 ∧ padGraph.degree 4 = 2 := by
  decide

lemma padGraph_indep_le_two (I : Finset (Fin 5)) (hI : padGraph.IsIndepSet I) : I.card ≤ 2 := by
  by_cases h0 : (0 : Fin 5) ∈ I
  · have hsub : I ⊆ {0, 4} := by
      intro x hx; fin_cases x
      · simp
      · exact (hI 0 h0 1 hx (by decide)).elim
      · exact (hI 0 h0 2 hx (by decide)).elim
      · exact (hI 0 h0 3 hx (by decide)).elim
      · simp
    exact le_trans (Finset.card_le_card hsub) (by decide)
  · by_cases h1 : (1 : Fin 5) ∈ I
    · have hsub : I ⊆ {1, 4} := by
        intro x hx; fin_cases x
        · exact (h0 hx).elim
        · simp
        · exact (hI 1 h1 2 hx (by decide)).elim
        · exact (hI 1 h1 3 hx (by decide)).elim
        · simp
      exact le_trans (Finset.card_le_card hsub) (by decide)
    · by_cases h4 : (4 : Fin 5) ∈ I
      · have hsub : I ⊆ {4} := by
          intro x hx; fin_cases x
          · exact (h0 hx).elim
          · exact (h1 hx).elim
          · exact (hI 4 h4 2 hx (by decide)).elim
          · exact (hI 4 h4 3 hx (by decide)).elim
          · simp
        exact le_trans (Finset.card_le_card hsub) (by decide)
      · have hsub : I ⊆ {2, 3} := by
          intro x hx; fin_cases x
          · exact (h0 hx).elim
          · exact (h1 hx).elim
          · simp
          · simp
          · exact (h4 hx).elim
        exact le_trans (Finset.card_le_card hsub) (by decide)

lemma padGraph_pair_indep : padGraph.IsIndepSet {2, 3} := by
  intro u hu v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Attach a disjoint copy of `padGraph` (at vertex `4`) to every degree-2 vertex of `H`. -/
def padAdjAll {V : Type} [Fintype V] [DecidableEq V] (H : SGraph V) [DecidableRel H.Adj] :
    V ⊕ ({v : V // H.degree v = 2} × Fin 5) →
    V ⊕ ({v : V // H.degree v = 2} × Fin 5) → Prop
  | .inl u, .inl v => H.Adj u v
  | .inl u, .inr (d, i) => u = d.1 ∧ i = 4
  | .inr (d, i), .inl u => u = d.1 ∧ i = 4
  | .inr (d₁, i₁), .inr (d₂, i₂) => d₁ = d₂ ∧ padGraph.Adj i₁ i₂

def padAllGraph {V : Type} [Fintype V] [DecidableEq V] (H : SGraph V) [DecidableRel H.Adj] :
    SGraph (V ⊕ ({v : V // H.degree v = 2} × Fin 5)) where
  Adj := padAdjAll H
  symm := by
    intro a b h
    cases a with
    | inl u => cases b with
      | inl v => exact H.symm h
      | inr p => exact h
    | inr p => cases b with
      | inl u => exact h
      | inr q => exact ⟨h.1.symm, padGraph.symm h.2⟩
  loopless := by
    intro a h
    cases a with
    | inl u => exact H.loopless u h
    | inr p => exact padGraph.loopless p.2 h.2

instance instDecidablePadAllAdj {V : Type} [Fintype V] [DecidableEq V]
    (H : SGraph V) [DecidableRel H.Adj] : DecidableRel (padAllGraph H).Adj := fun a b => by
  change Decidable (padAdjAll H a b)
  cases a <;> cases b <;> unfold padAdjAll <;> infer_instance

lemma padAllGraph_cubic {V : Type} [Fintype V] [DecidableEq V]
    (H : SGraph V) [DecidableRel H.Adj] (hdeg : ∀ v : V, H.degree v = 2 ∨ H.degree v = 3) :
    ∀ u, (padAllGraph H).degree u = 3 := by
  intro u
  cases u with
  | inl v =>
    rcases hdeg v with hv2 | hv3
    · let d : {w : V // H.degree w = 2} := ⟨v, hv2⟩
      have hnb : (padAllGraph H).neighborFinset (.inl v) =
          insert (.inr (d, 4)) ((H.neighborFinset v).image Sum.inl) := by
        ext z
        simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
        cases z with
        | inl w => simp [padAllGraph, padAdjAll]
        | inr p =>
          rcases p with ⟨d', i⟩
          simp only [padAllGraph, padAdjAll, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
            and_false, exists_false, or_false]
          constructor
          · rintro ⟨h1, rfl⟩; exact ⟨Subtype.ext h1.symm, rfl⟩
          · rintro ⟨h1, rfl⟩; exact ⟨congrArg Subtype.val h1.symm, rfl⟩
      have hnot : (Sum.inr (d, (4 : Fin 5)) : V ⊕ ({v : V // H.degree v = 2} × Fin 5)) ∉
          (H.neighborFinset v).image Sum.inl := by simp
      rw [SGraph.degree, hnb, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ Sum.inl_injective]
      change H.degree v + 1 = 3; omega
    · have hnb : (padAllGraph H).neighborFinset (.inl v) = (H.neighborFinset v).image Sum.inl := by
        ext z
        simp only [SGraph.mem_neighborFinset, Finset.mem_image]
        cases z with
        | inl w => simp [padAllGraph, padAdjAll]
        | inr p =>
          rcases p with ⟨d', i⟩
          simp only [padAllGraph, padAdjAll, reduceCtorEq, and_false, exists_false, iff_false, not_and]
          intro h1; have h2 := d'.2; rw [← h1, hv3] at h2; omega
      rw [SGraph.degree, hnb, Finset.card_image_of_injective _ Sum.inl_injective]
      exact hv3
  | inr p =>
    rcases p with ⟨d, i⟩
    by_cases hi4 : i = 4
    · subst hi4
      have hnb : (padAllGraph H).neighborFinset (.inr (d, 4)) =
          insert (.inl d.1) ((padGraph.neighborFinset 4).image (fun j => Sum.inr (d, j))) := by
        ext z
        simp only [SGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
        cases z with
        | inl w => simp [padAllGraph, padAdjAll]
        | inr q =>
          rcases q with ⟨d', j⟩
          simp only [padAllGraph, padAdjAll, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
          constructor
          · rintro ⟨rfl, hj⟩; exact ⟨j, hj, rfl, rfl⟩
          · rintro ⟨j', hj', rfl, rfl⟩; exact ⟨rfl, hj'⟩
      have hnot : (Sum.inl d.1 : V ⊕ _) ∉ (padGraph.neighborFinset 4).image (fun j => Sum.inr (d, j)) := by simp
      rw [SGraph.degree, hnb, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr_injective h)).2)]
      change padGraph.degree 4 + 1 = 3
      rw [padGraph_degrees.2.2.2.2]
    · have hnb : (padAllGraph H).neighborFinset (.inr (d, i)) =
          (padGraph.neighborFinset i).image (fun j => Sum.inr (d, j)) := by
        ext z
        simp only [SGraph.mem_neighborFinset, Finset.mem_image]
        cases z with
        | inl w => simp [padAllGraph, padAdjAll, hi4]
        | inr q =>
          rcases q with ⟨d', j⟩
          simp only [padAllGraph, padAdjAll, Sum.inr.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, hj⟩; exact ⟨j, hj, rfl, rfl⟩
          · rintro ⟨j', hj', rfl, rfl⟩; exact ⟨rfl, hj'⟩
      rw [SGraph.degree, hnb,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr_injective h)).2)]
      change padGraph.degree i = 3
      fin_cases i
      · exact padGraph_degrees.1
      · exact padGraph_degrees.2.1
      · exact padGraph_degrees.2.2.1
      · exact padGraph_degrees.2.2.2.1
      · exact (hi4 rfl).elim

lemma padAllGraph_alphaIS {V : Type} [Fintype V] [DecidableEq V]
    (H : SGraph V) [DecidableRel H.Adj] :
    (padAllGraph H).alphaIS = H.alphaIS + 2 * Fintype.card {v : V // H.degree v = 2} := by
  let D := {v : V // H.degree v = 2}
  apply le_antisymm
  · obtain ⟨J, hJ, hJcard⟩ := (padAllGraph H).exists_isIndepSet_card_eq_alphaIS
    rw [← hJcard]
    let Jleft : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ J)
    let Jpad (d : D) : Finset (Fin 5) := Finset.univ.filter (fun i => Sum.inr (d, i) ∈ J)
    have hcard : J.card = Jleft.card + ∑ d : D, (Jpad d).card := by
      have hpart : J = Jleft.image Sum.inl ∪
          (Finset.univ : Finset D).biUnion (fun d => (Jpad d).image (fun i => Sum.inr (d, i))) := by
        ext u
        cases u with
        | inl v => simp [Jleft]
        | inr p => rcases p with ⟨d, i⟩; simp [Jpad]
      have hdisj : Disjoint (Jleft.image Sum.inl)
          ((Finset.univ : Finset D).biUnion (fun d => (Jpad d).image (fun i => Sum.inr (d, i)))) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩; simp at h2
      rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_biUnion]
      · congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr_injective h)).2)
      · intro d₁ _ d₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u h1 h2
        rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj (Sum.inr_injective hEq)).1.symm
    have hJL_indep : H.IsIndepSet Jleft := by
      intro u hu v hv hadj
      simp only [Jleft, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hJ (.inl u) hu (.inl v) hv hadj
    have hpad_le : ∀ d : D, (Jpad d).card ≤ 2 := by
      intro d
      refine padGraph_indep_le_two (Jpad d) ?_
      intro i hi j hj hadj
      simp only [Jpad, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hJ (.inr (d, i)) hi (.inr (d, j)) hj ⟨rfl, hadj⟩
    have hsum_le : ∑ d : D, (Jpad d).card ≤ 2 * Fintype.card D := by
      calc ∑ d : D, (Jpad d).card ≤ ∑ _d : D, 2 := Finset.sum_le_sum fun d _ => hpad_le d
        _ = 2 * Fintype.card D := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [hcard]
    exact Nat.add_le_add (H.card_le_alphaIS hJL_indep) hsum_le
  · obtain ⟨I, hI, hIcard⟩ := H.exists_isIndepSet_card_eq_alphaIS
    let J : Finset (V ⊕ (D × Fin 5)) :=
      I.image Sum.inl ∪ (Finset.univ : Finset D).biUnion (fun d => ({2, 3} : Finset (Fin 5)).image (fun i => Sum.inr (d, i)))
    have hJ_indep : (padAllGraph H).IsIndepSet J := by
      intro a ha b hb hadj
      simp only [J, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at ha hb
      rcases ha with ⟨u, hu, rfl⟩ | ⟨d₁, i₁, hi₁, rfl⟩ <;>
      rcases hb with ⟨v, hv, rfl⟩ | ⟨d₂, i₂, hi₂, rfl⟩
      · exact hI u hu v hv hadj
      · simp only [padAllGraph, padAdjAll] at hadj
        have h4 := hadj.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi₂
        rcases hi₂ with rfl | rfl <;> revert h4 <;> decide
      · simp only [padAllGraph, padAdjAll] at hadj
        have h4 := hadj.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁
        rcases hi₁ with rfl | rfl <;> revert h4 <;> decide
      · simp only [padAllGraph, padAdjAll] at hadj
        exact padGraph_pair_indep i₁ hi₁ i₂ hi₂ hadj.2
    have hdisj : Disjoint (I.image Sum.inl)
        ((Finset.univ : Finset D).biUnion (fun d => ({2, 3} : Finset (Fin 5)).image (fun i => Sum.inr (d, i)))) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
      simp at h2
    have hJcard : J.card = I.card + 2 * Fintype.card D := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_biUnion]
      · congr 1
        have h2 : ∀ d : D,
            (({2, 3} : Finset (Fin 5)).image (fun i : Fin 5 => (Sum.inr (d, i) : V ⊕ (D × Fin 5)))).card = 2 := by
          intro d
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr_injective h)).2)]
          decide
        rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      · intro d₁ _ d₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u h1 h2
        rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj (Sum.inr_injective hEq)).1.symm
    rw [← hIcard, ← hJcard]
    exact (padAllGraph H).card_le_alphaIS hJ_indep

/-! ### Step 4 of Proposition 5: Exact Normalization via `K₄`, `K₃,₃`, and `3-Prism` -/

def K4Graph : SGraph (Fin 4) where
  Adj u v := u ≠ v
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance instDecidableK4 : DecidableRel K4Graph.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v))

lemma K4Graph_cubic : ∀ v : Fin 4, K4Graph.degree v = 3 := by decide

lemma K4Graph_alphaIS : K4Graph.alphaIS = 1 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := K4Graph.exists_isIndepSet_card_eq_alphaIS
    rw [← hcard]
    refine Finset.card_le_one.2 fun u hu v hv => ?_
    by_contra hne; exact hI u hu v hv hne
  · exact K4Graph.card_le_alphaIS (S := {0}) (by intro u hu v hv; simp at hu hv; subst hu; subst hv; decide)

def K33Graph : SGraph (Fin 6) where
  Adj u v := (u.val < 3) ≠ (v.val < 3)
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance instDecidableK33 : DecidableRel K33Graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val < 3) ≠ (v.val < 3)))

lemma K33Graph_cubic : ∀ v : Fin 6, K33Graph.degree v = 3 := by decide

lemma K33Graph_alphaIS : K33Graph.alphaIS = 3 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := K33Graph.exists_isIndepSet_card_eq_alphaIS
    rw [← hcard]
    by_cases hex : ∃ u ∈ I, u.val < 3
    · obtain ⟨u, hu, hlt⟩ := hex
      have hsub : I ⊆ {0, 1, 2} := by
        intro v hv
        have hltv : v.val < 3 := by
          by_contra hge; exact hI u hu v hv (by simp [K33Graph, hlt, hge])
        fin_cases v <;> simp at hltv ⊢
      exact le_trans (Finset.card_le_card hsub) (by decide)
    · push Not at hex
      have hsub : I ⊆ {3, 4, 5} := by
        intro v hv
        have hge := hex v hv
        fin_cases v <;> simp at hge ⊢
      exact le_trans (Finset.card_le_card hsub) (by decide)
  · have h3 : K33Graph.IsIndepSet {0, 1, 2} := by
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
    have hcard : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
    rw [← hcard]; exact K33Graph.card_le_alphaIS h3

def prismAdj (u v : Fin 6) : Prop :=
  (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
  (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
  (u.val + 3 = v.val) ∨
  (v.val + 3 = u.val)

def Prism3Graph : SGraph (Fin 6) where
  Adj := prismAdj
  symm := by intro u v; fin_cases u <;> fin_cases v <;> simp [prismAdj]
  loopless := by intro u; fin_cases u <;> simp [prismAdj]

instance instDecidablePrism3 : DecidableRel Prism3Graph.Adj := fun u v => by
  change Decidable (prismAdj u v); unfold prismAdj; infer_instance

lemma Prism3Graph_cubic : ∀ v : Fin 6, Prism3Graph.degree v = 3 := by decide

lemma Prism3Graph_alphaIS : Prism3Graph.alphaIS = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := Prism3Graph.exists_isIndepSet_card_eq_alphaIS
    rw [← hcard]
    let I₁ := I.filter (fun u : Fin 6 => u.val < 3)
    let I₂ := I.filter (fun u : Fin 6 => 3 ≤ u.val)
    have hpart : I = I₁ ∪ I₂ := by
      ext u; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu; by_cases h : u.val < 3; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, by omega⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have h1 : I₁.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
      by_contra hne
      simp only [I₁, Finset.mem_filter] at hu hv
      exact hI u hu.1 v hv.1 (Or.inl ⟨hu.2, hv.2, hne⟩)
    have h2 : I₂.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
      by_contra hne
      simp only [I₂, Finset.mem_filter] at hu hv
      exact hI u hu.1 v hv.1 (Or.inr (Or.inl ⟨hu.2, hv.2, hne⟩))
    calc I.card = (I₁ ∪ I₂).card := by rw [hpart]
      _ ≤ I₁.card + I₂.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  · have h2 : Prism3Graph.IsIndepSet {0, 4} := by
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    have hcard : ({0, 4} : Finset (Fin 6)).card = 2 := by decide
    rw [← hcard]; exact Prism3Graph.card_le_alphaIS h2

/-- Disjoint union of two finite simple graphs. -/
def disjointUnion {V₁ V₂ : Type} (G₁ : SGraph V₁) (G₂ : SGraph V₂) : SGraph (V₁ ⊕ V₂) where
  Adj
    | .inl u, .inl v => G₁.Adj u v
    | .inr u, .inr v => G₂.Adj u v
    | _, _ => False
  symm := by
    intro a b h
    cases a <;> cases b <;> first | exact G₁.symm h | exact G₂.symm h | exact h.elim
  loopless := by
    intro a h
    cases a with
    | inl u => exact G₁.loopless u h
    | inr v => exact G₂.loopless v h

instance instDecidableDisjointUnion {V₁ V₂ : Type} (G₁ : SGraph V₁) (G₂ : SGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (disjointUnion G₁ G₂).Adj := fun a b => by
  cases a <;> cases b <;> dsimp [disjointUnion] <;> infer_instance

lemma disjointUnion_degrees {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SGraph V₁) (G₂ : SGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (∀ u, (disjointUnion G₁ G₂).degree (.inl u) = G₁.degree u) ∧
    (∀ v, (disjointUnion G₁ G₂).degree (.inr v) = G₂.degree v) := by
  constructor
  · intro u
    have hnb : (disjointUnion G₁ G₂).neighborFinset (.inl u) = (G₁.neighborFinset u).image Sum.inl := by
      ext z
      simp only [SGraph.mem_neighborFinset, Finset.mem_image]
      cases z <;> simp [disjointUnion]
    rw [SGraph.degree, hnb, Finset.card_image_of_injective _ Sum.inl_injective]; rfl
  · intro v
    have hnb : (disjointUnion G₁ G₂).neighborFinset (.inr v) = (G₂.neighborFinset v).image Sum.inr := by
      ext z
      simp only [SGraph.mem_neighborFinset, Finset.mem_image]
      cases z <;> simp [disjointUnion]
    rw [SGraph.degree, hnb, Finset.card_image_of_injective _ Sum.inr_injective]; rfl

lemma disjointUnion_alphaIS {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SGraph V₁) (G₂ : SGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (disjointUnion G₁ G₂).alphaIS = G₁.alphaIS + G₂.alphaIS := by
  apply le_antisymm
  · obtain ⟨J, hJ, hcard⟩ := (disjointUnion G₁ G₂).exists_isIndepSet_card_eq_alphaIS
    rw [← hcard]
    let J₁ := Finset.univ.filter (fun u : V₁ => Sum.inl u ∈ J)
    let J₂ := Finset.univ.filter (fun v : V₂ => Sum.inr v ∈ J)
    have hpart : J = J₁.image Sum.inl ∪ J₂.image Sum.inr := by
      ext z; cases z <;> simp [J₁, J₂]
    have hdisj : Disjoint (J₁.image Sum.inl) (J₂.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩; simp at h2
    have hJcard : J.card = J₁.card + J₂.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
    have hI₁ : G₁.IsIndepSet J₁ := fun u hu v hv hadj =>
      hJ (.inl u) (Finset.mem_filter.1 hu).2 (.inl v) (Finset.mem_filter.1 hv).2 hadj
    have hI₂ : G₂.IsIndepSet J₂ := fun u hu v hv hadj =>
      hJ (.inr u) (Finset.mem_filter.1 hu).2 (.inr v) (Finset.mem_filter.1 hv).2 hadj
    rw [hJcard]
    exact Nat.add_le_add (G₁.card_le_alphaIS hI₁) (G₂.card_le_alphaIS hI₂)
  · obtain ⟨I₁, hI₁, hc₁⟩ := G₁.exists_isIndepSet_card_eq_alphaIS
    obtain ⟨I₂, hI₂, hc₂⟩ := G₂.exists_isIndepSet_card_eq_alphaIS
    let J := I₁.image Sum.inl ∪ I₂.image Sum.inr
    have hJ : (disjointUnion G₁ G₂).IsIndepSet J := by
      intro a ha b hb hadj
      simp only [J, Finset.mem_union, Finset.mem_image] at ha hb
      rcases ha with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hb with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact hI₁ u hu v hv hadj
      · exact hadj
      · exact hadj
      · exact hI₂ u hu v hv hadj
    have hdisj : Disjoint (I₁.image Sum.inl) (I₂.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩; simp at h2
    have hJcard : J.card = I₁.card + I₂.card := by
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
    rw [← hc₁, ← hc₂, ← hJcard]
    exact (disjointUnion G₁ G₂).card_le_alphaIS hJ

/-- Disjoint union of `t` identical copies of `G`. -/
def replicateGraph (t : ℕ) {V : Type} (G : SGraph V) : SGraph (Fin t × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm _ _ h := ⟨h.1.symm, G.symm h.2⟩
  loopless p h := G.loopless p.2 h.2

instance instDecidableReplicate {t : ℕ} {V : Type} (G : SGraph V) [DecidableRel G.Adj] :
    DecidableRel (replicateGraph t G).Adj := fun p q => by
  dsimp [replicateGraph]; infer_instance

lemma replicateGraph_degree (t : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SGraph V) [DecidableRel G.Adj]
    (p : Fin t × V) : (replicateGraph t G).degree p = G.degree p.2 := by
  have hnb : (replicateGraph t G).neighborFinset p = (G.neighborFinset p.2).image (fun w => (p.1, w)) := by
    ext q
    simp only [SGraph.mem_neighborFinset, Finset.mem_image]
    simp only [replicateGraph]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨q.2, h2, Prod.ext h1 rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨rfl, hw⟩
  rw [SGraph.degree, hnb, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; rfl

lemma replicateGraph_alphaIS (t : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SGraph V) [DecidableRel G.Adj] :
    (replicateGraph t G).alphaIS = t * G.alphaIS := by
  apply le_antisymm
  · obtain ⟨J, hJ, hcard⟩ := (replicateGraph t G).exists_isIndepSet_card_eq_alphaIS
    rw [← hcard]
    let slice (i : Fin t) : Finset V := Finset.univ.filter (fun v => (i, v) ∈ J)
    have hpart : J = (Finset.univ : Finset (Fin t)).biUnion (fun i => (slice i).image (fun v => (i, v))) := by
      ext p; rcases p with ⟨i, v⟩; simp [slice]
    have hJcard : J.card = ∑ i : Fin t, (slice i).card := by
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hJcard]
    calc ∑ i : Fin t, (slice i).card
        ≤ ∑ _i : Fin t, G.alphaIS := by
          refine Finset.sum_le_sum fun i _ => G.card_le_alphaIS ?_
          intro u hu v hv hadj
          exact hJ (i, u) (Finset.mem_filter.1 hu).2 (i, v) (Finset.mem_filter.1 hv).2 ⟨rfl, hadj⟩
      _ = t * G.alphaIS := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · obtain ⟨I, hI, hcard⟩ := G.exists_isIndepSet_card_eq_alphaIS
    let J : Finset (Fin t × V) := Finset.univ ×ˢ I
    have hJ : (replicateGraph t G).IsIndepSet J := by
      intro p hp q hq hadj
      exact hI p.2 (Finset.mem_product.1 hp).2 q.2 (Finset.mem_product.1 hq).2 hadj.2
    have hJcard : J.card = t * I.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hcard, ← hJcard]
    exact (replicateGraph t G).card_le_alphaIS hJ

/-- **Proposition 5 (Self-Contained Derivation of Cubic MAX-IS from `Gap-MAX-E3SAT(B)`):**
    Every `E3CNF m B` (`m ≥ 1`, `B ≥ 3`) transforms into a simple `3`-regular graph `K`
    with exactly `60 * B * m` vertices and `alphaIS K = maxSat Φ + 24 * B * m`. -/
theorem proposition5_e3sat_to_cubic_is {m B : ℕ} (hm : 1 ≤ m) (hB : 3 ≤ B) (Φ : E3CNF m B) :
    ∃ (V_K : Type) (_ : Fintype V_K) (_ : DecidableEq V_K) (K : SGraph V_K) (_ : DecidableRel K.Adj),
      Fintype.card V_K = 60 * B * m ∧
      (∀ v : V_K, K.degree v = 3) ∧
      K.alphaIS = maxSat Φ + 24 * B * m := by
  let H := conflictGraph Φ
  let s₁ := degExcess H
  have hH_deg : ∀ p, 2 ≤ H.degree p ∧ H.degree p ≤ B + 1 :=
    conflictGraph_degree_bounds Φ (by omega)
  have hs₁_le : s₁ ≤ 3 * (B - 2) * m := by
    unfold s₁ degExcess
    calc ∑ p : Fin m × Fin 3, (H.degree p - 3)
        ≤ ∑ _p : Fin m × Fin 3, (B - 2) :=
          Finset.sum_le_sum fun p _ => by have := (hH_deg p).2; omega
      _ = (3 * m) * (B - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]; ring
      _ = 3 * (B - 2) * m := by ring
  obtain ⟨V₁, _, _, H₁, _, hcard1, hdeg1, halpha1⟩ :=
    exists_subcubic_by_splitting s₁ (Fin m × Fin 3) H rfl (fun p => (hH_deg p).1)
  have hcard1' : Fintype.card V₁ = 3 * m + 2 * s₁ := by
    rw [hcard1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  let K₀ := padAllGraph H₁
  let s₂ := Fintype.card {v : V₁ // H₁.degree v = 2}
  have hs₂_le : s₂ ≤ 3 * m + 2 * s₁ := by
    rw [← hcard1']
    exact Fintype.card_subtype_le _
  let N₀ := Fintype.card (V₁ ⊕ ({v : V₁ // H₁.degree v = 2} × Fin 5))
  have hN₀_eq : N₀ = 3 * m + 2 * s₁ + 5 * s₂ := by
    simp only [N₀, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard1', s₂]
    ring
  have hK₀_cubic : ∀ u, K₀.degree u = 3 := padAllGraph_cubic H₁ hdeg1
  have hN₀_even : N₀ % 2 = 0 := by
    have hhand := K₀.sum_degrees_eq_two_mul_card_edgeFinset
    have hsum3 : ∑ u, K₀.degree u = 3 * N₀ := by
      have : ∑ u, K₀.degree u = ∑ _u, 3 := Finset.sum_congr rfl fun u _ => hK₀_cubic u
      rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  let A₀ := s₁ + 2 * s₂
  have hK₀_alpha : K₀.alphaIS = maxSat Φ + A₀ := by
    rw [padAllGraph_alphaIS, halpha1, conflictGraph_alphaIS_eq_maxSat Φ]; omega
  -- Exact normalization counts `(t₁, t₂, t₃)` for `(K₄, K₃,₃, 3-prism)`
  let M := B * m
  have hM : 3 ≤ M := by
    calc 3 = 3 * 1 := by ring
      _ ≤ B * m := Nat.mul_le_mul hB hm
  have hs₁_bound : s₁ + 6 * m ≤ 3 * M := by
    have h1 : 3 * (B - 2) * m + 6 * m = 3 * M := by
      have : B - 2 + 2 = B := Nat.sub_add_cancel (by omega)
      calc 3 * (B - 2) * m + 6 * m = 3 * (B - 2 + 2) * m := by ring
        _ = 3 * B * m := by rw [this]
        _ = 3 * M := by ring
    omega
  have hN₀_lt : N₀ ≤ 60 * M := by omega
  have hA₀_lt : A₀ ≤ 24 * M := by omega
  let ΔN := 60 * M - N₀
  let ΔA := 24 * M - A₀
  have hΔN_even : ΔN % 2 = 0 := by omega
  have h4A_ge_N : ΔN + 20 ≤ 4 * ΔA := by omega
  have h2A_le_N : 2 * ΔA + 4 ≤ ΔN := by omega
  let q := (4 * ΔA - ΔN) / 2
  let t₃ := q % 3
  let ΔN' := ΔN - 6 * t₃
  let ΔA' := ΔA - 2 * t₃
  let t₁ := ΔN' / 2 - ΔA'
  let t₂ := (4 * ΔA' - ΔN') / 6
  have hnorm_V : N₀ + 4 * t₁ + 6 * t₂ + 6 * t₃ = 60 * M := by omega
  have hnorm_A : A₀ + t₁ + 3 * t₂ + 2 * t₃ = 24 * M := by omega
  have h60 : 60 * M = 60 * B * m := by dsimp [M]; ring
  have h24 : 24 * M = 24 * B * m := by dsimp [M]; ring
  -- Assemble disjoint union `K₀ ⊕ (t₁ × K₄) ⊕ (t₂ × K₃,₃) ⊕ (t₃ × Prism3)`
  let G1 := disjointUnion K₀ (replicateGraph t₁ K4Graph)
  let G2 := disjointUnion (replicateGraph t₂ K33Graph) (replicateGraph t₃ Prism3Graph)
  let K := disjointUnion G1 G2
  let V_K := ((V₁ ⊕ ({v : V₁ // H₁.degree v = 2} × Fin 5)) ⊕ (Fin t₁ × Fin 4)) ⊕
             ((Fin t₂ × Fin 6) ⊕ (Fin t₃ × Fin 6))
  refine ⟨V_K, inferInstance, fun a b => inferInstance, K, inferInstance, ?_, ?_, ?_⟩
  · simp only [V_K, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hcard1']
    change 3 * m + 2 * s₁ + s₂ * 5 + t₁ * 4 + (t₂ * 6 + t₃ * 6) = 60 * B * m
    omega
  · intro u
    rcases u with (u₀ | ⟨i₁, v₁⟩) | (⟨i₂, v₂⟩ | ⟨i₃, v₃⟩)
    · rw [(disjointUnion_degrees G1 G2).1, (disjointUnion_degrees K₀ _).1]; exact hK₀_cubic u₀
    · rw [(disjointUnion_degrees G1 G2).1, (disjointUnion_degrees K₀ _).2, replicateGraph_degree]
      exact K4Graph_cubic v₁
    · rw [(disjointUnion_degrees G1 G2).2, (disjointUnion_degrees _ _).1, replicateGraph_degree]
      exact K33Graph_cubic v₂
    · rw [(disjointUnion_degrees G1 G2).2, (disjointUnion_degrees _ _).2, replicateGraph_degree]
      exact Prism3Graph_cubic v₃
  · rw [disjointUnion_alphaIS G1 G2, disjointUnion_alphaIS K₀ _, disjointUnion_alphaIS _ _,
        replicateGraph_alphaIS, replicateGraph_alphaIS, replicateGraph_alphaIS,
        K4Graph_alphaIS, K33Graph_alphaIS, Prism3Graph_alphaIS, hK₀_alpha]
    omega

end Proposition5

/-! ## Section 5B: Dyadic Parameters, Pure-`ℚ` Amplification, and Main Theorems (Theorem 1) -/

section MainTheorem

lemma probGoodSetGt_le_one {V_K : Type} [Fintype V_K] [DecidableEq V_K]
    (K : SGraph V_K) [DecidableRel K.Adj]
    (δ : ℚ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (t : ℚ)
    (π : RandQCPolicy (GK K) ∅ ∅) :
    probGoodSetGt K δ hδ0 hδ4 t π ≤ 1 := by
  unfold probGoodSetGt
  calc expectedTraceLeaf K δ hδ0 hδ4
        (fun _ st => if t < ((goodSet st).card : ℚ) then 1 else 0) π (initTraceState)
      ≤ expectedTraceLeaf K δ hδ0 hδ4 (fun _ _ => 1) π (initTraceState) := by
        refine expectedTraceLeaf_mono_inv K δ hδ0 hδ4 ?_ π (initTraceState) (traceInv_init K)
        intro _ _ _ _
        split_ifs <;> norm_num
    _ = 1 := expectedTraceLeaf_const K δ hδ0 hδ4 1 π _

lemma half_pow_le_eighth : ∀ k : ℕ, 3 ≤ k → (1 / 2 : ℚ) ^ k ≤ 1 / 8 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : 3 ≤ k
    · have h1 := ih hk3
      rw [pow_succ]
      linarith
    · have hk2 : k = 2 := by omega
      subst hk2
      norm_num

lemma two_pow_mul_half_pow (k : ℕ) : (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

lemma nat_cast_lt_two_pow (k : ℕ) : (k : ℚ) < (2 : ℚ) ^ k := by
  have h : k < 2 ^ k := Nat.lt_two_pow_self
  exact_mod_cast h

lemma one_add_pow_ge_quad {q : ℚ} (hq0 : 0 ≤ q) :
    ∀ n : ℕ, 2 ≤ n → 1 + (n : ℚ) * q + q ^ 2 ≤ (1 + q) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn2 : 2 ≤ n
    · have h1 := ih hn2
      have hq1 : 0 ≤ 1 + q := by linarith
      have hmul : (1 + (n : ℚ) * q + q ^ 2) * (1 + q) ≤ (1 + q) ^ n * (1 + q) :=
        mul_le_mul_of_nonneg_right h1 hq1
      have hnn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      have hextra : 0 ≤ (n : ℚ) * q ^ 2 + q ^ 3 := by positivity
      have hexp : (1 + (n : ℚ) * q + q ^ 2) * (1 + q) =
          1 + ((n : ℚ) + 1) * q + q ^ 2 + ((n : ℚ) * q ^ 2 + q ^ 3) := by ring
      rw [pow_succ (1 + q) n, Nat.cast_succ]
      linarith
    · have hn1 : n = 1 := by omega
      subst hn1
      norm_num
      ring_nf
      exact le_rfl

/-- Pure-`ℚ` RP amplification: if `T ≥ 2`, `0 < q ≤ 1`, and `T * q ≥ 1`, then `1 - (1 - q)^T > 1/2`. -/
lemma amplification_gt_half {T : ℕ} (hT : 2 ≤ T) {q : ℚ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hTq : 1 ≤ (T : ℚ) * q) :
    1 / 2 < 1 - (1 - q) ^ T := by
  have hgt2 : 2 < (1 + q) ^ T := by
    have h1 := one_add_pow_ge_quad (le_of_lt hq0) T hT
    have hq2 : 0 < q ^ 2 := by positivity
    linarith
  have hprod_le1 : (1 - q) ^ T * (1 + q) ^ T ≤ 1 := by
    rw [← mul_pow]
    have hbase0 : 0 ≤ (1 - q) * (1 + q) := by nlinarith
    have hbase1 : (1 - q) * (1 + q) ≤ 1 := by nlinarith
    exact pow_le_one₀ hbase0 hbase1
  have hlt_half : (1 - q) ^ T < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hmul : (1 / 2 : ℚ) * 2 < (1 - q) ^ T * (1 + q) ^ T := by nlinarith
    linarith
  linarith

/-- **Main Theorem (FE-285 Disproof — Gap-Preserving Reduction and One-Sided RP Extraction):**
    For every rational Cubic MAX-IS gap `0 < β < γ ≤ 1 / 2`, there exist explicit rational
    inapproximability constant `ε₀ ∈ (0, 1)`, dyadic parameter `k ≥ 3` (`δ = (1/2)^k`),
    normalized threshold `uYES > 0`, and constant repetition count `T ≥ 2` such that for
    every nonempty finite simple 3-regular graph `K`, the constructed one-sided nonnegative
    Bernoulli FE-285 instance `I = gkFE K δ` on `G(K)` (with `|V| = 10|V_K|`, `|E| = 12|V_K|`,
    max degree `≤ 5`, and scaling `η = gkEta K δ ∈ (0, 1)`) satisfies:
    1. Exact welfare equivalence `OPT_FE285 I = η * OPT_QC (gkQC K δ)`.
    2. YES completeness: `α(K) ≥ γ|V_K| → OPT_FE285 I ≥ η * uYES * |V_K|`.
    3. NO soundness: `α(K) ≤ β|V_K| → OPT_FE285 I < (1 - ε₀) * (η * uYES * |V_K|)`.
    4. One-sided-error RP policy extraction: for EVERY behavioral randomized adaptive FE-285
       policy `π : RandFEPolicy I ∅`, the online extracted QC policy `π' = feToQCRoot π`
       outputs an independent set `𝒢'(π')` on every sample path such that:
       - NO zero false positives: `α(K) ≤ β|V_K| → Pr[|𝒢'(π')| > β|V_K|] = 0`.
       - YES constant detection and `T`-run amplification: if `α(K) ≥ γ|V_K|` and
         `Val(π) ≥ (1 - ε₀) * OPT_FE285 I`, then `Pr[|𝒢'(π')| > β|V_K|] ≥ (γ - β) / 4` and
         `1 - (1 - Pr[|𝒢'(π')| > β|V_K|]) ^ T > 1 / 2`. -/
theorem fe285_disproof (β γ : ℚ) (hβ0 : 0 < β) (hβγ : β < γ) (hγhalf : γ ≤ 1 / 2) :
    ∃ (ε₀ : ℚ) (k : ℕ) (uYES : ℚ) (T : ℕ),
      0 < ε₀ ∧ ε₀ < 1 ∧ 3 ≤ k ∧ 0 < uYES ∧ 2 ≤ T ∧
      ∀ (hδ0 : 0 < (1 / 2 : ℚ) ^ k) (hδ4 : (1 / 2 : ℚ) ^ k < 1 / 4),
      ∀ {V_K : Type} [Fintype V_K] [DecidableEq V_K]
        (K : SGraph V_K) [DecidableRel K.Adj]
        (hn : Nonempty V_K), (∀ v : V_K, K.degree v = 3) →
        let δ : ℚ := (1 / 2 : ℚ) ^ k
        let I := gkFE K δ hδ0 hδ4 hn
        let η := gkEta K δ
        let U := η * uYES * (Fintype.card V_K : ℚ)
        -- (a) Bounded-degree graph dimensions, scaling, one-sidedness, and nonnegative prizes
        Fintype.card (GV K) = 10 * Fintype.card V_K ∧
        (GK K).edgeFinset.card = 12 * Fintype.card V_K ∧
        (∀ u : GV K, (GK K).degree u ≤ 5) ∧
        0 < η ∧ η < 1 ∧ 0 < U ∧
        (∀ d : (GK K).Dart, (gkOri K).primary d = false →
          I.cost d = 0 ∧ I.prize d = FinRatDist.dirac 0) ∧
        (∀ d : (GK K).Dart, ∀ x ∈ (I.prize d).support, 0 ≤ x) ∧
        -- (b) Exact Stage-1 equivalence
        OPT_FE285 I = η * OPT_QC (gkQC K δ hδ0 hδ4) ∧
        -- (c) Scalar OPT gap separation (YES / NO)
        (γ * (Fintype.card V_K : ℚ) ≤ (K.alphaIS : ℚ) → U ≤ OPT_FE285 I) ∧
        ((K.alphaIS : ℚ) ≤ β * (Fintype.card V_K : ℚ) → OPT_FE285 I < (1 - ε₀) * U) ∧
        -- (d) One-sided-error RP extraction for every behavioral randomized adaptive FE-285 policy
        (∀ π : RandFEPolicy I ∅,
          let π' := feToQCRoot (gkQC K δ hδ0 hδ4) (gkOri K) (gkEmbedParam K δ hδ0 hδ4 hn) π
          let q := probGoodSetGt K δ hδ0 hδ4 (β * (Fintype.card V_K : ℚ)) π'
          ((K.alphaIS : ℚ) ≤ β * (Fintype.card V_K : ℚ) → q = 0) ∧
          (γ * (Fintype.card V_K : ℚ) ≤ (K.alphaIS : ℚ) →
            (1 - ε₀) * OPT_FE285 I ≤ expectedPayoff I (fun _ => 0) π →
            (γ - β) / 4 ≤ q ∧ 1 / 2 < 1 - (1 - q) ^ T)) := by
  let k : ℕ := max 3 (Nat.ceil (14 * γ / (γ - β)))
  have hk3 : 3 ≤ k := le_max_left _ _
  let δ : ℚ := (1 / 2 : ℚ) ^ k
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ8 : δ ≤ 1 / 8 := half_pow_le_eighth k hk3
  have hδ4 : δ < 1 / 4 := by linarith
  have hCpos : 0 < cParam δ := cParam_pos hδ0 hδ4
  have hγpos : 0 < γ := lt_trans hβ0 hβγ
  have hgap_pos : 0 < γ - β := sub_pos.2 hβγ
  -- Key dyadic bound: `7 * δ * γ < (γ - β) / 2`, hence `(1 - 6δ)(1 - δ)γ > (γ + β) / 2`
  have h14_lt : 14 * γ / (γ - β) < (2 : ℚ) ^ k := by
    have hceil : 14 * γ / (γ - β) ≤ (Nat.ceil (14 * γ / (γ - β)) : ℚ) := Nat.le_ceil _
    have hle_k : (Nat.ceil (14 * γ / (γ - β)) : ℚ) ≤ (k : ℚ) := by
      exact_mod_cast le_max_right 3 (Nat.ceil (14 * γ / (γ - β)))
    exact lt_of_le_of_lt (le_trans hceil hle_k) (nat_cast_lt_two_pow k)
  have h7δγ : 7 * δ * γ < (γ - β) / 2 := by
    have hmul : (14 * γ / (γ - β)) * ((γ - β) * δ) < (2 : ℚ) ^ k * ((γ - β) * δ) :=
      mul_lt_mul_of_pos_right h14_lt (mul_pos hgap_pos hδ0)
    have hlhs : (14 * γ / (γ - β)) * ((γ - β) * δ) = 14 * δ * γ := by
      have hne : γ - β ≠ 0 := ne_of_gt hgap_pos
      field_simp [hne]
    have hrhs : (2 : ℚ) ^ k * ((γ - β) * δ) = γ - β := by
      have h1 : (2 : ℚ) ^ k * δ = 1 := two_pow_mul_half_pow k
      calc (2 : ℚ) ^ k * ((γ - β) * δ) = ((2 : ℚ) ^ k * δ) * (γ - β) := by ring
        _ = γ - β := by rw [h1, one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hcomp_coeff : (γ + β) / 2 < (1 - 6 * δ) * (1 - δ) * γ := by
    have hsq : 0 ≤ 6 * δ ^ 2 * γ := by positivity
    have hid : (1 - 6 * δ) * (1 - δ) * γ = γ - 7 * δ * γ + 6 * δ ^ 2 * γ := by ring
    linarith
  -- Gap threshold `uYES`, `uNO`, and `ε₀ ∈ (0, 1)`
  let uYES : ℚ := 4 + ((γ + β) / 2) * cParam δ
  have huYES_pos : 0 < uYES := by
    have h1 : 0 < ((γ + β) / 2) * cParam δ := by positivity
    dsimp [uYES]; linarith
  let ε₀ : ℚ := (((γ - β) / 4) * cParam δ) / uYES
  have hε0 : 0 < ε₀ := by
    dsimp [ε₀]
    have hnum : 0 < ((γ - β) / 4) * cParam δ := by positivity
    exact div_pos hnum huYES_pos
  have hε1 : ε₀ < 1 := by
    dsimp [ε₀]
    rw [div_lt_one huYES_pos]
    dsimp [uYES]
    have h1 : ((γ - β) / 4) * cParam δ < ((γ + β) / 2) * cParam δ :=
      mul_lt_mul_of_pos_right (by linarith) hCpos
    linarith
  have h1mε_uYES : (1 - ε₀) * uYES = 4 + ((γ + 3 * β) / 4) * cParam δ := by
    have hne : uYES ≠ 0 := ne_of_gt huYES_pos
    dsimp [ε₀]
    field_simp [hne]
    dsimp [uYES]
    ring
  -- Constant repetition count `T ≥ 2`
  let T : ℕ := Nat.ceil (4 / (γ - β))
  have hT2 : 2 ≤ T := by
    have hlt : (8 : ℚ) < 4 / (γ - β) := by
      rw [lt_div_iff₀ hgap_pos]
      linarith
    have hceil : 4 / (γ - β) ≤ (T : ℚ) := Nat.le_ceil _
    have hTgt : (2 : ℚ) ≤ (T : ℚ) := by linarith
    exact_mod_cast hTgt
  refine ⟨ε₀, k, uYES, T, hε0, hε1, hk3, huYES_pos, hT2, ?_⟩
  intro hδ0' hδ4' V_K _ _ K _ hn h_cubic
  dsimp only
  set I := gkFE K δ hδ0' hδ4' hn
  set η := gkEta K δ
  set U := η * uYES * (Fintype.card V_K : ℚ)
  have hn_pos_nat : 0 < Fintype.card V_K := Fintype.card_pos_iff.2 hn
  have hn_pos : (0 : ℚ) < (Fintype.card V_K : ℚ) := by exact_mod_cast hn_pos_nat
  have hη_pos : 0 < η := (gkEmbedParam K δ hδ0' hδ4' hn).hη_pos
  have hη_lt1 : η < 1 := (gkEmbedParam K δ hδ0' hδ4' hn).hη_lt_one
  have hU_pos : 0 < U := by positivity
  have hopt_eq : OPT_FE285 I = η * OPT_QC (gkQC K δ hδ0' hδ4') :=
    opt_fe285_embed_eq (gkQC K δ hδ0' hδ4') (gkOri K) (gkEmbedParam K δ hδ0' hδ4' hn)
  -- YES scalar OPT bound
  have hYES_opt : γ * (Fintype.card V_K : ℚ) ≤ (K.alphaIS : ℚ) → U ≤ OPT_FE285 I := by
    intro hα
    have hcomp := completeness_opt_qc K h_cubic δ hδ0' hδ4'
    have hcoeff_pos : 0 < (1 - 6 * δ) * (1 - δ) * cParam δ := by
      have h1 : 0 < 1 - 6 * δ := by linarith
      have h2 : 0 < 1 - δ := by linarith
      positivity
    have hstep1 : (1 - 6 * δ) * (1 - δ) * cParam δ * (γ * (Fintype.card V_K : ℚ)) ≤
        (1 - 6 * δ) * (1 - δ) * cParam δ * (K.alphaIS : ℚ) :=
      mul_le_mul_of_nonneg_left hα (le_of_lt hcoeff_pos)
    have hstep2 : ((γ + β) / 2) * cParam δ * (Fintype.card V_K : ℚ) ≤
        (1 - 6 * δ) * (1 - δ) * cParam δ * (γ * (Fintype.card V_K : ℚ)) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_of_lt hcomp_coeff) (le_of_lt hCpos))
        (le_of_lt hn_pos)
      linarith
    have hqc_ge : uYES * (Fintype.card V_K : ℚ) ≤ OPT_QC (gkQC K δ hδ0' hδ4') := by
      have hu_exp : uYES * (Fintype.card V_K : ℚ) =
          4 * (Fintype.card V_K : ℚ) + ((γ + β) / 2) * cParam δ * (Fintype.card V_K : ℚ) := by
        dsimp [uYES]; ring
      linarith
    rw [hopt_eq]
    have hmul := mul_le_mul_of_nonneg_left hqc_ge (le_of_lt hη_pos)
    simpa [U, mul_assoc] using hmul
  -- NO scalar OPT bound
  have hNO_opt : (K.alphaIS : ℚ) ≤ β * (Fintype.card V_K : ℚ) → OPT_FE285 I < (1 - ε₀) * U := by
    intro hα
    have hsnd := opt_qc_le_soundness K h_cubic δ hδ0' hδ4'
    have h1 : cParam δ * (K.alphaIS : ℚ) ≤ cParam δ * (β * (Fintype.card V_K : ℚ)) :=
      mul_le_mul_of_nonneg_left hα (le_of_lt hCpos)
    have hlt_u : 4 + β * cParam δ < (1 - ε₀) * uYES := by
      rw [h1mε_uYES]
      have : β * cParam δ < ((γ + 3 * β) / 4) * cParam δ :=
        mul_lt_mul_of_pos_right (by linarith) hCpos
      linarith
    have hqc_lt : OPT_QC (gkQC K δ hδ0' hδ4') < (1 - ε₀) * uYES * (Fintype.card V_K : ℚ) := by
      have hmul := mul_lt_mul_of_pos_right hlt_u hn_pos
      linarith
    rw [hopt_eq]
    have hmul := mul_lt_mul_of_pos_left hqc_lt hη_pos
    have hrhs : η * ((1 - ε₀) * uYES * (Fintype.card V_K : ℚ)) = (1 - ε₀) * U := by
      dsimp [U]; ring
    linarith
  refine ⟨card_GV K h_cubic, card_edges_GK K h_cubic, max_deg_GK K h_cubic,
          hη_pos, hη_lt1, hU_pos, ?_, ?_, hopt_eq, hYES_opt, hNO_opt, ?_⟩
  · -- One-sided inspection: secondary darts have zero cost and deterministic 0 prize
    intro d hpf
    simp [gkFE, embedInstance, hpf]
  · -- Nonnegative prizes on every dart
    intro d x hx
    by_cases hp : (gkOri K).primary d = true
    · simp only [gkFE, embedInstance, hp, ↓reduceIte, FinRatDist.twoPoint,
        Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact le_of_lt ((gkQC K δ hδ0' hδ4').weight_pos d.edge
          ((GK K).mem_edgeFinset_iff.2 ⟨d, rfl⟩))
    · have hpf : (gkOri K).primary d = false := Bool.eq_false_iff.2 hp
      simp only [gkFE, embedInstance, hpf, Bool.false_eq_true, ↓reduceIte, FinRatDist.dirac,
        Finset.mem_singleton] at hx
      subst hx; exact le_rfl
  · -- One-sided-error RP extraction for every behavioral randomized FE-285 policy `π`
    intro π
    set π' := feToQCRoot (gkQC K δ hδ0' hδ4') (gkOri K) (gkEmbedParam K δ hδ0' hδ4' hn) π
    set q := probGoodSetGt K δ hδ0' hδ4' (β * (Fintype.card V_K : ℚ)) π'
    constructor
    · intro hα
      exact probGoodSetGt_eq_zero_of_alphaIS_le K δ hδ0' hδ4' hα π'
    · intro hα hval
      have hU_le : U ≤ OPT_FE285 I := hYES_opt hα
      have h1mε_pos : 0 < 1 - ε₀ := sub_pos.2 hε1
      have hpay_ge : (1 - ε₀) * U ≤ expectedPayoff I (fun _ => 0) π :=
        le_trans (mul_le_mul_of_nonneg_left hU_le (le_of_lt h1mε_pos)) hval
      have hpay_le : expectedPayoff I (fun _ => 0) π ≤ η * expectedQC (gkQC K δ hδ0' hδ4') π' :=
        expectedPayoff_le_eta_expectedQC (gkQC K δ hδ0' hδ4') (gkOri K)
          (gkEmbedParam K δ hδ0' hδ4' hn) π
      have hqc_ge : (1 - ε₀) * uYES * (Fintype.card V_K : ℚ) ≤
          expectedQC (gkQC K δ hδ0' hδ4') π' := by
        have hmul : η * ((1 - ε₀) * uYES * (Fintype.card V_K : ℚ)) ≤
            η * expectedQC (gkQC K δ hδ0' hδ4') π' := by
          have hl : η * ((1 - ε₀) * uYES * (Fintype.card V_K : ℚ)) = (1 - ε₀) * U := by
            dsimp [U]; ring
          linarith
        exact le_of_mul_le_mul_left hmul hη_pos
      have hsnd := soundness_bound K h_cubic δ hδ0' hδ4' π'
      have hgood_ge : ((γ + 3 * β) / 4) * (Fintype.card V_K : ℚ) ≤
          expectedGoodSetSize K δ hδ0' hδ4' π' := by
        rw [h1mε_uYES] at hqc_ge
        have hmul : cParam δ * (((γ + 3 * β) / 4) * (Fintype.card V_K : ℚ)) ≤
            cParam δ * expectedGoodSetSize K δ hδ0' hδ4' π' := by
          linarith
        exact le_of_mul_le_mul_left hmul hCpos
      have hmarkov := expectedGoodSetSize_le_markov K δ hδ0' hδ4' β π'
      have hq_mul : ((γ - β) / 4) * (Fintype.card V_K : ℚ) ≤
          (1 - β) * (Fintype.card V_K : ℚ) * q := by
        linarith
      have h1mβ_pos : 0 < 1 - β := by linarith
      have h1mβ_lt1 : 1 - β < 1 := by linarith
      have hq_ge_1mβ : (γ - β) / 4 ≤ (1 - β) * q := by
        have hmul : (Fintype.card V_K : ℚ) * ((γ - β) / 4) ≤
            (Fintype.card V_K : ℚ) * ((1 - β) * q) := by linarith
        exact le_of_mul_le_mul_left hmul hn_pos
      have hq_pos : 0 < q := by
        have hpos : 0 < (1 - β) * q := lt_of_lt_of_le (by linarith) hq_ge_1mβ
        by_contra hle
        push Not at hle
        have : (1 - β) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1mβ_pos) hle
        linarith
      have hq_ge : (γ - β) / 4 ≤ q := by nlinarith
      have hq_le1 : q ≤ 1 := probGoodSetGt_le_one K δ hδ0' hδ4' (β * (Fintype.card V_K : ℚ)) π'
      have hTq : 1 ≤ (T : ℚ) * q := by
        have hceil : 4 / (γ - β) ≤ (T : ℚ) := Nat.le_ceil _
        have hmul := mul_le_mul hceil hq_ge (by linarith) (by positivity)
        have h1 : (4 / (γ - β)) * ((γ - β) / 4) = 1 := by
          have hne : γ - β ≠ 0 := ne_of_gt hgap_pos
          field_simp [hne]
        linarith
      exact ⟨hq_ge, amplification_gt_half hT2 hq_pos hq_le1 hTq⟩

/-- **End-to-End Corollary from `Gap-MAX-E3SAT(B)` (Proposition 5 + Theorem 1):**
    For every `B ≥ 3` and rational `Gap-MAX-E3SAT(B)` parameters `0 < ρ < c ≤ 1`,
    there exist explicit rational constants `ε₀ ∈ (0, 1)`, dyadic `k ≥ 3` (`δ = (1/2)^k`),
    normalized threshold `uYES > 0`, and constant repetition count `T ≥ 2` such that every
    `E3CNF m B` (`m ≥ 1`) transforms into a bounded-degree (`Δ ≤ 5`), one-sided nonnegative
    Bernoulli FE-285 instance on `600 * B * m` vertices and `720 * B * m` edges separating
    `maxSat Φ ≥ c * m` from `maxSat Φ ≤ (c - ρ) * m` both in scalar `OPT_FE285` and via
    one-sided-error RP extraction for every behavioral randomized adaptive policy. -/
theorem fe285_disproof_from_e3sat {B : ℕ} (hB : 3 ≤ B) (c ρ : ℚ)
    (hρ0 : 0 < ρ) (hρc : ρ < c) (hc1 : c ≤ 1) :
    ∃ (ε₀ : ℚ) (k : ℕ) (uYES : ℚ) (T : ℕ),
      0 < ε₀ ∧ ε₀ < 1 ∧ 3 ≤ k ∧ 0 < uYES ∧ 2 ≤ T ∧
      ∀ (hδ0 : 0 < (1 / 2 : ℚ) ^ k) (hδ4 : (1 / 2 : ℚ) ^ k < 1 / 4),
      ∀ {m : ℕ}, 1 ≤ m → ∀ (Φ : E3CNF m B),
        ∃ (V_K : Type) (_ : Fintype V_K) (_ : DecidableEq V_K)
          (K : SGraph V_K) (_ : DecidableRel K.Adj) (hn : Nonempty V_K),
          let δ : ℚ := (1 / 2 : ℚ) ^ k
          let I := gkFE K δ hδ0 hδ4 hn
          let η := gkEta K δ
          let U := η * uYES * (60 * (B : ℚ) * (m : ℚ))
          let β : ℚ := (24 * (B : ℚ) + (c - ρ)) / (60 * (B : ℚ))
          Fintype.card (GV K) = 600 * B * m ∧
          (GK K).edgeFinset.card = 720 * B * m ∧
          (∀ u : GV K, (GK K).degree u ≤ 5) ∧
          OPT_FE285 I = η * OPT_QC (gkQC K δ hδ0 hδ4) ∧
          (c * (m : ℚ) ≤ (maxSat Φ : ℚ) → U ≤ OPT_FE285 I) ∧
          ((maxSat Φ : ℚ) ≤ (c - ρ) * (m : ℚ) → OPT_FE285 I < (1 - ε₀) * U) ∧
          (∀ π : RandFEPolicy I ∅,
            let π' := feToQCRoot (gkQC K δ hδ0 hδ4) (gkOri K) (gkEmbedParam K δ hδ0 hδ4 hn) π
            let q := probGoodSetGt K δ hδ0 hδ4 (β * (Fintype.card V_K : ℚ)) π'
            ((maxSat Φ : ℚ) ≤ (c - ρ) * (m : ℚ) → q = 0) ∧
            (c * (m : ℚ) ≤ (maxSat Φ : ℚ) →
              (1 - ε₀) * OPT_FE285 I ≤ expectedPayoff I (fun _ => 0) π →
              ρ / (240 * (B : ℚ)) ≤ q ∧ 1 / 2 < 1 - (1 - q) ^ T)) := by
  have hBpos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
  have hB3 : (3 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  let γ : ℚ := (24 * (B : ℚ) + c) / (60 * (B : ℚ))
  let β : ℚ := (24 * (B : ℚ) + (c - ρ)) / (60 * (B : ℚ))
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβγ : β < γ := by
    dsimp [β, γ]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hγhalf : γ ≤ 1 / 2 := by
    dsimp [γ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨ε₀, k, uYES, T, hε0, hε1, hk3, huYES, hT2, hmain⟩ :=
    fe285_disproof β γ hβ0 hβγ hγhalf
  refine ⟨ε₀, k, uYES, T, hε0, hε1, hk3, huYES, hT2, ?_⟩
  intro hδ0 hδ4 m hm Φ
  obtain ⟨V_K, _, _, K, _, hcardK, hcubic, halphaK⟩ :=
    proposition5_e3sat_to_cubic_is hm hB Φ
  have hn_pos : 0 < Fintype.card V_K := by
    rw [hcardK]
    have hBm : 1 ≤ B * m := Nat.mul_le_mul (show 1 ≤ B by omega) hm
    have : 60 * B * m = 60 * (B * m) := by ring
    omega
  have hn : Nonempty V_K := Fintype.card_pos_iff.1 hn_pos
  have hres := hmain hδ0 hδ4 K hn hcubic
  dsimp only at hres
  rcases hres with ⟨hV, hE, hdeg, _, _, _, _, _, hopt, hYES, hNO, hRP⟩
  have hcardK_q : (Fintype.card V_K : ℚ) = 60 * (B : ℚ) * (m : ℚ) := by
    exact_mod_cast hcardK
  have halphaK_q : (K.alphaIS : ℚ) = (maxSat Φ : ℚ) + 24 * (B : ℚ) * (m : ℚ) := by
    exact_mod_cast halphaK
  have hγ_card : γ * (Fintype.card V_K : ℚ) = (24 * (B : ℚ) + c) * (m : ℚ) := by
    rw [hcardK_q]; dsimp [γ]
    have hne : (60 * (B : ℚ)) ≠ 0 := by positivity
    field_simp [hne]
  have hβ_card : β * (Fintype.card V_K : ℚ) = (24 * (B : ℚ) + (c - ρ)) * (m : ℚ) := by
    rw [hcardK_q]; dsimp [β]
    have hne : (60 * (B : ℚ)) ≠ 0 := by positivity
    field_simp [hne]
  have hgap_eq : (γ - β) / 4 = ρ / (240 * (B : ℚ)) := by
    dsimp [γ, β]
    have hne : (B : ℚ) ≠ 0 := ne_of_gt hBpos
    field_simp [hne]
    ring
  refine ⟨V_K, inferInstance, fun a b => inferInstance, K, inferInstance, hn, ?_⟩
  dsimp only
  refine ⟨by rw [hV, hcardK]; ring, by rw [hE, hcardK]; ring, hdeg, hopt, ?_, ?_, ?_⟩
  · intro hsat
    rw [← hcardK_q]
    exact hYES (by rw [hγ_card, halphaK_q]; linarith)
  · intro hsat
    rw [← hcardK_q]
    exact hNO (by rw [hβ_card, halphaK_q]; linarith)
  · intro π
    rcases hRP π with ⟨hRP_no, hRP_yes⟩
    refine ⟨fun hsat => hRP_no (by rw [hβ_card, halphaK_q]; linarith), fun hsat hval => ?_⟩
    rw [← hgap_eq]
    exact hRP_yes (by rw [hγ_card, halphaK_q]; linarith) hval

end MainTheorem

end FE285

#print axioms FE285.fe285_disproof
#print axioms FE285.fe285_disproof_from_e3sat



