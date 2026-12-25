import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option Elab.async false
set_option linter.all false

open scoped BigOperators

namespace FE309

noncomputable section

/-!
FE-309: Disproof of Global Roberts' Theorem on the Full Monotone Combinatorial Domain

This file formalizes the unconditional disproof of FE-309 (Mechanism `Delta_n` on feasible
allocations `Alloc n m` for all `n >= 2, m >= 1`, and Mechanism `Gamma_n` on complete
allocations `FullAlloc n m` for all `n >= 2, m >= 2`).

In particular, `fe309_disproof` refutes the conjecture in `specs/309.md` for every `n >= 2`
and `m >= 3`, simultaneously satisfying exact DSIC, IR, NPT, zero payment for the empty
bundle, strong interior surjectivity on `IntVMon^n`, exact Allocation Non-Bossiness (ANB),
exact Monotone Weak-IIA, full Player Decisiveness, and globally continuous menus.
-/

/-! ## Section 1: Combinatorial Auction Model (`specs/309.md`) -/

/-- A valuation assigns a real value to every bundle of items `S ⊆ {0, ..., m - 1}`. -/
abbrev Val (m : ℕ) := Finset (Fin m) → ℝ

/-- A valuation profile assigns a valuation to each of the `n` bidders. -/
abbrev Profile (n m : ℕ) := Fin n → Val m

/-- Full domain `V_mon` of normalized, monotone nondecreasing valuations. -/
def VMon (m : ℕ) (v : Val m) : Prop :=
  v ∅ = 0 ∧ ∀ S T : Finset (Fin m), S ⊆ T → v S ≤ v T

/-- Strictly monotone interior `int(V_mon)`. -/
def IntVMon (m : ℕ) (v : Val m) : Prop :=
  v ∅ = 0 ∧ ∀ S T : Finset (Fin m), S ⊂ T → v S < v T

/-- Every bidder in the profile has a valuation in `V_mon`. -/
def ProfileVMon {n m : ℕ} (v : Profile n m) : Prop :=
  ∀ i : Fin n, VMon m (v i)

/-- Every bidder in the profile has a valuation in `int(V_mon)`. -/
def ProfileIntVMon {n m : ℕ} (v : Profile n m) : Prop :=
  ∀ i : Fin n, IntVMon m (v i)

lemma VMon.nonneg {m : ℕ} {v : Val m} (hv : VMon m v) (S : Finset (Fin m)) : 0 ≤ v S := by
  have h := hv.2 ∅ S (Finset.empty_subset S)
  linarith [hv.1]

lemma IntVMon.toVMon {m : ℕ} {v : Val m} (hv : IntVMon m v) : VMon m v := by
  refine ⟨hv.1, fun S T hST => ?_⟩
  by_cases hEq : S = T
  · subst hEq; exact le_rfl
  · exact le_of_lt (hv.2 S T (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hEq⟩))

lemma ProfileIntVMon.toProfileVMon {n m : ℕ} {v : Profile n m} (hv : ProfileIntVMon v) :
    ProfileVMon v := fun i => (hv i).toVMon

lemma ProfileVMon.update {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    (i : Fin n) {v' : Val m} (hv' : VMon m v') : ProfileVMon (Function.update v i v') := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hv'
  · simpa [hj] using hv j

/-- Feasible combinatorial allocations: pairwise disjoint bundles (items may remain unallocated). -/
structure Alloc (n m : ℕ) where
  bundle : Fin n → Finset (Fin m)
  disjoint : ∀ i j : Fin n, i ≠ j → Disjoint (bundle i) (bundle j)

@[ext]
lemma Alloc.ext {n m : ℕ} {a b : Alloc n m} (h : a.bundle = b.bundle) : a = b := by
  cases a; cases b; cases h; rfl

instance (n m : ℕ) : DecidableEq (Alloc n m) := fun a b =>
  if h : a.bundle = b.bundle then isTrue (Alloc.ext h)
  else isFalse (fun hab => h (congrArg Alloc.bundle hab))

instance (n m : ℕ) : Fintype (Alloc n m) :=
  Fintype.ofEquiv { f : Fin n → Finset (Fin m) // ∀ i j : Fin n, i ≠ j → Disjoint (f i) (f j) }
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun a => ⟨a.bundle, a.disjoint⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Complete combinatorial allocations: pairwise disjoint bundles covering all items. -/
structure FullAlloc (n m : ℕ) where
  toAlloc : Alloc n m
  cover : ∀ t : Fin m, ∃ i : Fin n, t ∈ toAlloc.bundle i

@[ext]
lemma FullAlloc.ext {n m : ℕ} {a b : FullAlloc n m} (h : a.toAlloc = b.toAlloc) : a = b := by
  cases a; cases b; cases h; rfl

instance (n m : ℕ) : DecidableEq (FullAlloc n m) := fun a b =>
  if h : a.toAlloc = b.toAlloc then isTrue (FullAlloc.ext h)
  else isFalse (fun hab => h (congrArg FullAlloc.toAlloc hab))

instance (n m : ℕ) : Fintype (FullAlloc n m) :=
  Fintype.ofEquiv { a : Alloc n m // ∀ t : Fin m, ∃ i : Fin n, t ∈ a.bundle i }
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun a => ⟨a.toAlloc, a.cover⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma FullAlloc.cover_iff_biUnion_eq_univ {n m : ℕ} (a : Alloc n m) :
    (∀ t : Fin m, ∃ i : Fin n, t ∈ a.bundle i) ↔
      Finset.univ.biUnion a.bundle = Finset.univ := by
  constructor
  · intro h
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact h t
  · intro h t
    have ht : t ∈ Finset.univ.biUnion a.bundle := by rw [h]; exact Finset.mem_univ t
    simpa using ht

/-! ### Mechanism Properties (Uniformly Parameterized by Allocation Space `α`) -/

section Properties

variable {n m : ℕ} {α : Type} (bundleOf : α → Fin n → Finset (Fin m))

/-- Dominant-Strategy Incentive Compatibility (DSIC) on `V_mon^n`. -/
def IsDSIC (f : Profile n m → α) (p : Profile n m → Fin n → ℝ) : Prop :=
  ∀ (v : Profile n m), ProfileVMon v →
  ∀ (i : Fin n) (v' : Val m), VMon m v' →
    v i (bundleOf (f v) i) - p v i ≥
      v i (bundleOf (f (Function.update v i v')) i) - p (Function.update v i v') i

/-- Ex-post Individual Rationality (IR) on `V_mon^n`. -/
def IsIR (f : Profile n m → α) (p : Profile n m → Fin n → ℝ) : Prop :=
  ∀ (v : Profile n m), ProfileVMon v → ∀ i : Fin n,
    0 ≤ v i (bundleOf (f v) i) - p v i

/-- No Positive Transfers (NPT) on `V_mon^n`. -/
def IsNPT (p : Profile n m → Fin n → ℝ) : Prop :=
  ∀ (v : Profile n m), ProfileVMon v → ∀ i : Fin n, 0 ≤ p v i

/-- Zero payment whenever a bidder receives the empty bundle. -/
def ZeroEmptyPay (f : Profile n m → α) (p : Profile n m → Fin n → ℝ) : Prop :=
  ∀ (v : Profile n m), ProfileVMon v → ∀ i : Fin n,
    bundleOf (f v) i = ∅ → p v i = 0

/-- Sup-norm open ball around `v₀` in valuation-profile space. -/
def InOpenBall (v₀ : Profile n m) (ε : ℝ) (v : Profile n m) : Prop :=
  ∀ (i : Fin n) (S : Finset (Fin m)), |v i S - v₀ i S| < ε

/-- Onto `α` on `V_mon^n`. -/
def IsOnto (f : Profile n m → α) : Prop :=
  ∀ a : α, ∃ v : Profile n m, ProfileVMon v ∧ f v = a

/-- Strongly onto `α` on `int(V_mon)^n`: every allocation is constant on an open ball in `int(V_mon)^n`. -/
def StronglyOntoInt (f : Profile n m → α) : Prop :=
  ∀ a : α, ∃ (v₀ : Profile n m) (ε : ℝ),
    0 < ε ∧ ProfileIntVMon v₀ ∧
    ∀ v : Profile n m, ProfileVMon v → InOpenBall v₀ ε v → ProfileIntVMon v ∧ f v = a

lemma StronglyOntoInt.toIsOnto {f : Profile n m → α} (h : StronglyOntoInt f) : IsOnto f := by
  intro a
  rcases h a with ⟨v₀, ε, hε, hv₀, hball⟩
  have hmem : InOpenBall v₀ ε v₀ := fun i S => by simpa using hε
  exact ⟨v₀, hv₀.toProfileVMon, (hball v₀ hv₀.toProfileVMon hmem).2⟩

/-- Exact Allocation Non-Bossiness (ANB) on `V_mon^n`. -/
def IsANB (f : Profile n m → α) : Prop :=
  ∀ (v : Profile n m), ProfileVMon v →
  ∀ (i : Fin n) (v' : Val m), VMon m v' →
    bundleOf (f v) i = bundleOf (f (Function.update v i v')) i →
    f v = f (Function.update v i v')

/-- Exact Monotone Weak-IIA on `V_mon^n`. -/
def IsMonotoneWeakIIA (f : Profile n m → α) : Prop :=
  ∀ (v v' : Profile n m), ProfileVMon v → ProfileVMon v' →
  ∀ (a b : α), a ≠ b → f v = a →
    (∀ i : Fin n, v' i (bundleOf a i) - v' i (bundleOf b i) ≥
                  v i (bundleOf a i) - v i (bundleOf b i)) →
    f v' ≠ b

/-- Full Player Decisiveness (consumer sovereignty) on `V_mon^n`. -/
def IsPlayerDecisive (f : Profile n m → α) : Prop :=
  ∀ (i : Fin n) (v : Profile n m), ProfileVMon v →
  ∀ (S : Finset (Fin m)),
    ∃ v' : Val m, IntVMon m v' ∧ bundleOf (f (Function.update v i v')) i = S

/-- A menu function is independent of bidder `i`'s own valuation. -/
def MenuIndep (menu : Profile n m → Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ (v v' : Profile n m) (i : Fin n) (S : Finset (Fin m)),
    (∀ j : Fin n, j ≠ i → v j = v' j) → menu v i S = menu v' i S

/-- Global ε-δ continuity of the menu price `v_{-i} ↦ menu(v_{-i}; S)` on `V_mon^{n-1}`. -/
def MenuContinuousAt (menu : Profile n m → Fin n → Finset (Fin m) → ℝ)
    (i : Fin n) (S : Finset (Fin m)) : Prop :=
  ∀ (v : Profile n m), ProfileVMon v →
  ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (v' : Profile n m), ProfileVMon v' →
    (∀ j : Fin n, j ≠ i → ∀ T : Finset (Fin m), |v' j T - v j T| < δ) →
    |menu v' i S - menu v i S| < ε

/-- Global Affine Maximizer on `int(V_mon)^n` (exact definition from `specs/309.md`). -/
def IsGlobalAffineMaximizer (f : Profile n m → α) : Prop :=
  ∃ (w : Fin n → ℝ) (c : α → ℝ),
    (∀ i : Fin n, 0 ≤ w i) ∧ (∃ i : Fin n, 0 < w i) ∧
    ∀ v : Profile n m, ProfileIntVMon v →
    ∀ a : α,
      (∑ i : Fin n, w i * v i (bundleOf a i)) + c a ≤
      (∑ i : Fin n, w i * v i (bundleOf (f v) i)) + c (f v)

end Properties

/-! ## Section 2: Finite Maximum, Deterministic Tie-Breaking, and Bitmask/Lex Orders -/

private lemma exists_max_on_finset {α : Type*} (s : Finset α) (hs : s.Nonempty) (score : α → ℝ) :
    ∃ x ∈ s, ∀ y ∈ s, score y ≤ score x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨x, hxt, hx⟩
      by_cases hax : score a ≤ score x
      · refine ⟨x, Finset.mem_insert_of_mem hxt, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hax
        · exact hx y hyt
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hx y hyt) (le_of_not_ge hax)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => by
        rw [Finset.mem_singleton.mp hy]⟩

/-- Maximum value of a real-valued function on a nonempty `Finset`. -/
noncomputable def maxVal {α : Type*} (s : Finset α) (hs : s.Nonempty) (score : α → ℝ) : ℝ :=
  score (Classical.choose (exists_max_on_finset s hs score))

private lemma exists_eq_maxVal {α : Type*} (s : Finset α) (hs : s.Nonempty) (score : α → ℝ) :
    ∃ x ∈ s, score x = maxVal s hs score :=
  ⟨Classical.choose (exists_max_on_finset s hs score),
   (Classical.choose_spec (exists_max_on_finset s hs score)).1, rfl⟩

private lemma le_maxVal {α : Type*} {s : Finset α} {hs : s.Nonempty} {score : α → ℝ}
    {y : α} (hy : y ∈ s) : score y ≤ maxVal s hs score :=
  (Classical.choose_spec (exists_max_on_finset s hs score)).2 y hy

private lemma maxVal_le {α : Type*} {s : Finset α} {hs : s.Nonempty} {score : α → ℝ}
    {c : ℝ} (h : ∀ y ∈ s, score y ≤ c) : maxVal s hs score ≤ c := by
  rcases exists_eq_maxVal s hs score with ⟨x, hx, hEq⟩
  rw [← hEq]
  exact h x hx

private lemma maxVal_congr {α : Type*} {s : Finset α} {hs : s.Nonempty} {f g : α → ℝ}
    (h : ∀ y ∈ s, f y = g y) : maxVal s hs f = maxVal s hs g := by
  apply le_antisymm
  · exact maxVal_le (fun y hy => by rw [h y hy]; exact le_maxVal hy)
  · exact maxVal_le (fun y hy => by rw [← h y hy]; exact le_maxVal hy)

private lemma maxVal_abs_sub_le {α : Type*} {s : Finset α} {hs : s.Nonempty}
    {f g : α → ℝ} {δ : ℝ} (h : ∀ y ∈ s, |f y - g y| ≤ δ) :
    |maxVal s hs f - maxVal s hs g| ≤ δ := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : maxVal s hs f ≤ maxVal s hs g + δ := maxVal_le fun y hy => by
      have hfg := (abs_sub_le_iff.mp (h y hy)).1
      linarith [le_maxVal (hs := hs) (score := g) hy]
    linarith
  · have h2 : maxVal s hs g ≤ maxVal s hs f + δ := maxVal_le fun y hy => by
      have hgf := (abs_sub_le_iff.mp (h y hy)).2
      linarith [le_maxVal (hs := hs) (score := f) hy]
    linarith

private lemma maxVal_abs_sub_lt {α : Type*} {s : Finset α} {hs : s.Nonempty}
    {f g : α → ℝ} {δ : ℝ} (h : ∀ y ∈ s, |f y - g y| < δ) :
    |maxVal s hs f - maxVal s hs g| < δ := by
  rw [abs_sub_lt_iff]
  constructor
  · rcases exists_eq_maxVal s hs f with ⟨x, hx, hEq⟩
    have hfg := (abs_sub_lt_iff.mp (h x hx)).1
    linarith [le_maxVal (hs := hs) (score := g) hx]
  · rcases exists_eq_maxVal s hs g with ⟨x, hx, hEq⟩
    have hgf := (abs_sub_lt_iff.mp (h x hx)).2
    linarith [le_maxVal (hs := hs) (score := f) hx]

/-- Strict linear order structure for deterministic tie-breaking. -/
structure StrictLinOrd (α : Type*) where
  lt : α → α → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  trich : ∀ {x y}, x ≠ y → lt x y ∨ lt y x

private lemma exists_min_on_finset {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, y ≠ x → ord.lt x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨x, hxt, hx⟩
      have hax_ne : a ≠ x := fun h => hat (h ▸ hxt)
      rcases ord.trich hax_ne with hlt | hgt
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy hya => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact (hya rfl).elim
        · by_cases hyx : y = x
          · exact hyx ▸ hlt
          · exact ord.trans hlt (hx y hyt hyx)
      · refine ⟨x, Finset.mem_insert_of_mem hxt, fun y hy hyx => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hgt
        · exact hx y hyt hyx
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun y hy hya =>
        (hya (Finset.mem_singleton.mp hy)).elim⟩

private lemma exists_firstArgmax {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) :
    ∃ x ∈ s, (∀ y ∈ s, score y ≤ score x) ∧
      (∀ y ∈ s, score y = score x → y ≠ x → ord.lt x y) := by
  classical
  let M := maxVal s hs score
  let opt := s.filter (fun y => score y = M)
  have hopt : opt.Nonempty := by
    rcases exists_eq_maxVal s hs score with ⟨x, hxs, hxM⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxs, hxM⟩⟩
  rcases exists_min_on_finset ord opt hopt with ⟨x, hxopt, hxmin⟩
  rcases Finset.mem_filter.mp hxopt with ⟨hxs, hxM⟩
  refine ⟨x, hxs, fun y hy => ?_, fun y hy hEq hne => ?_⟩
  · rw [hxM]; exact le_maxVal hy
  · exact hxmin y (Finset.mem_filter.mpr ⟨hy, hEq.trans hxM⟩) hne

/-- The `ord`-first maximizer of `score` on a nonempty `Finset`. -/
noncomputable def firstArgmax {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) : α :=
  Classical.choose (exists_firstArgmax ord s hs score)

private lemma firstArgmax_mem {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) : firstArgmax ord s hs score ∈ s :=
  (Classical.choose_spec (exists_firstArgmax ord s hs score)).1

private lemma firstArgmax_ge {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) {y : α} (hy : y ∈ s) :
    score y ≤ score (firstArgmax ord s hs score) :=
  (Classical.choose_spec (exists_firstArgmax ord s hs score)).2.1 y hy

private lemma firstArgmax_lt {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) {y : α} (hy : y ∈ s)
    (hEq : score y = score (firstArgmax ord s hs score))
    (hne : y ≠ firstArgmax ord s hs score) :
    ord.lt (firstArgmax ord s hs score) y :=
  (Classical.choose_spec (exists_firstArgmax ord s hs score)).2.2 y hy hEq hne

private lemma score_firstArgmax_eq_maxVal {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) :
    score (firstArgmax ord s hs score) = maxVal s hs score := by
  apply le_antisymm
  · exact le_maxVal (firstArgmax_mem ord s hs score)
  · exact maxVal_le (fun y hy => firstArgmax_ge ord s hs score hy)

private lemma firstArgmax_eq_of_spec {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) {x : α} (hxs : x ∈ s)
    (hge : ∀ y ∈ s, score y ≤ score x)
    (hlt : ∀ y ∈ s, score y = score x → y ≠ x → ord.lt x y) :
    firstArgmax ord s hs score = x := by
  set a := firstArgmax ord s hs score
  by_contra hne
  have ha_mem : a ∈ s := firstArgmax_mem ord s hs score
  have h1 : score a ≤ score x := hge a ha_mem
  have h2 : score x ≤ score a := firstArgmax_ge ord s hs score hxs
  have hEq : score a = score x := le_antisymm h1 h2
  have hxa : ord.lt x a := hlt a ha_mem hEq hne
  have hax : ord.lt a x := firstArgmax_lt ord s hs score hxs hEq.symm (Ne.symm hne)
  exact ord.irrefl x (ord.trans hxa hax)

private lemma firstArgmax_eq_of_strict {α : Type*} (ord : StrictLinOrd α) (s : Finset α)
    (hs : s.Nonempty) (score : α → ℝ) {x : α} (hxs : x ∈ s)
    (hgt : ∀ y ∈ s, y ≠ x → score y < score x) :
    firstArgmax ord s hs score = x :=
  firstArgmax_eq_of_spec ord s hs score hxs
    (fun y hy => by
      by_cases h : y = x
      · exact h ▸ le_rfl
      · exact le_of_lt (hgt y hy h))
    (fun y hy hEq hne => absurd hEq (ne_of_lt (hgt y hy hne)))

/-! ### Bitmask Order on Bundles and Lexicographic Order on Allocations -/

private lemma sum_pow_two_range_lt (k : ℕ) :
    ∑ j ∈ Finset.range k, 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Bitmask encoding `∑_{t ∈ S} 2^t` of a bundle `S ⊆ Fin m`. -/
def bitmask {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ t ∈ S, 2 ^ (t : ℕ)

private lemma bitmask_empty {m : ℕ} : bitmask (∅ : Finset (Fin m)) = 0 := by
  simp [bitmask]

private lemma bitmask_pos_of_nonempty {m : ℕ} {S : Finset (Fin m)} (hS : S ≠ ∅) :
    0 < bitmask S := by
  rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨t, ht⟩
  have hle : 2 ^ (t : ℕ) ≤ bitmask S :=
    Finset.single_le_sum (f := fun x : Fin m => 2 ^ (x : ℕ)) (fun _ _ => Nat.zero_le _) ht
  have hpos : 0 < 2 ^ (t : ℕ) := Nat.pos_of_ne_zero (by positivity)
  omega

private lemma bitmask_sum_lt_pow {m : ℕ} (S : Finset (Fin m)) (k : ℕ)
    (hS : ∀ t ∈ S, (t : ℕ) < k) : bitmask S < 2 ^ k := by
  unfold bitmask
  have hinj : ∀ a ∈ S, ∀ b ∈ S, (a : ℕ) = (b : ℕ) → a = b := fun _ _ _ _ h => Fin.ext h
  have hsub : S.image (fun t : Fin m => (t : ℕ)) ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    exact Finset.mem_range.mpr (hS t ht)
  have h1 : ∑ t ∈ S, 2 ^ (t : ℕ) = ∑ j ∈ S.image (fun t : Fin m => (t : ℕ)), 2 ^ j :=
    (Finset.sum_image hinj).symm
  rw [h1]
  have h2 : ∑ j ∈ S.image (fun t : Fin m => (t : ℕ)), 2 ^ j ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
    Finset.sum_le_sum_of_subset hsub
  exact lt_of_le_of_lt h2 (sum_pow_two_range_lt k)

private lemma bitmask_injective {m : ℕ} : Function.Injective (bitmask (m := m)) := by
  intro S T hEq
  by_contra hne
  let D : Finset (Fin m) := (S \ T) ∪ (T \ S)
  have hD : D.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hne
    ext t
    have h1 : t ∉ S \ T := fun ht => by
      have : t ∈ D := Finset.mem_union_left _ ht
      rw [hEmpty] at this; exact Finset.notMem_empty t this
    have h2 : t ∉ T \ S := fun ht => by
      have : t ∈ D := Finset.mem_union_right _ ht
      rw [hEmpty] at this; exact Finset.notMem_empty t this
    simp only [Finset.mem_sdiff, not_and, not_not] at h1 h2
    exact ⟨h1, h2⟩
  let k : Fin m := D.max' hD
  have hk_mem : k ∈ D := Finset.max'_mem D hD
  have hlt_split : ∀ U : Finset (Fin m),
      bitmask U = bitmask (U.filter (fun t => (t : ℕ) < (k : ℕ))) +
                  bitmask (U.filter (fun t => (k : ℕ) ≤ (t : ℕ))) := by
    intro U
    unfold bitmask
    rw [← Finset.sum_filter_add_sum_filter_not U (fun t => (t : ℕ) < (k : ℕ))]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t; simp [not_lt]
  have hhi_eq : ∀ t : Fin m, (k : ℕ) < (t : ℕ) → (t ∈ S ↔ t ∈ T) := by
    intro t hkt
    by_contra hiff
    have htD : t ∈ D := by
      by_cases htS : t ∈ S
      · have htT : t ∉ T := fun h => hiff ⟨fun _ => h, fun _ => htS⟩
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨htS, htT⟩)
      · have htT : t ∈ T := by
          by_contra htT
          exact hiff ⟨fun h => absurd h htS, fun h => absurd h htT⟩
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨htT, htS⟩)
    have hle : t ≤ k := Finset.le_max' D t htD
    exact absurd hkt (not_lt.mpr hle)
  have hS_lo : bitmask (S.filter (fun t => (t : ℕ) < (k : ℕ))) < 2 ^ (k : ℕ) :=
    bitmask_sum_lt_pow _ _ (fun t ht => (Finset.mem_filter.mp ht).2)
  have hT_lo : bitmask (T.filter (fun t => (t : ℕ) < (k : ℕ))) < 2 ^ (k : ℕ) :=
    bitmask_sum_lt_pow _ _ (fun t ht => (Finset.mem_filter.mp ht).2)
  have hhi_S_T :
      S.filter (fun t : Fin m => (k : ℕ) < (t : ℕ)) =
      T.filter (fun t : Fin m => (k : ℕ) < (t : ℕ)) := by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨htS, hkt⟩; exact ⟨(hhi_eq t hkt).mp htS, hkt⟩
    · rintro ⟨htT, hkt⟩; exact ⟨(hhi_eq t hkt).mpr htT, hkt⟩
  have hsplit_ge : ∀ U : Finset (Fin m),
      bitmask (U.filter (fun t : Fin m => (k : ℕ) ≤ (t : ℕ))) =
      (if k ∈ U then 2 ^ (k : ℕ) else 0) +
        bitmask (U.filter (fun t : Fin m => (k : ℕ) < (t : ℕ))) := by
    intro U
    by_cases hkU : k ∈ U
    · simp only [hkU, ↓reduceIte]
      have hU : U.filter (fun t : Fin m => (k : ℕ) ≤ (t : ℕ)) =
          insert k (U.filter (fun t : Fin m => (k : ℕ) < (t : ℕ))) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨htU, hle⟩
          rcases Nat.eq_or_lt_of_le hle with hEq' | hlt'
          · left; exact Fin.ext hEq'.symm
          · right; exact ⟨htU, hlt'⟩
        · rintro (rfl | ⟨htU, hlt'⟩)
          · exact ⟨hkU, le_rfl⟩
          · exact ⟨htU, le_of_lt hlt'⟩
      have hnotmem : k ∉ U.filter (fun t : Fin m => (k : ℕ) < (t : ℕ)) := by simp
      unfold bitmask; rw [hU, Finset.sum_insert hnotmem]
    · simp only [hkU, ↓reduceIte, zero_add]
      congr 1
      ext t; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨htU, hle⟩
        refine ⟨htU, lt_of_le_of_ne hle ?_⟩
        intro hEq'; exact hkU (Fin.ext hEq' ▸ htU)
      · rintro ⟨htU, hlt'⟩; exact ⟨htU, le_of_lt hlt'⟩
  rw [hlt_split S, hlt_split T, hsplit_ge S, hsplit_ge T, hhi_S_T] at hEq
  rcases Finset.mem_union.mp hk_mem with hkST | hkTS
  · rcases Finset.mem_sdiff.mp hkST with ⟨hkS, hkT⟩
    simp only [hkS, hkT, ↓reduceIte] at hEq
    omega
  · rcases Finset.mem_sdiff.mp hkTS with ⟨hkT, hkS⟩
    simp only [hkS, hkT, ↓reduceIte] at hEq
    omega

/-- Strict linear order on bundles `Finset (Fin m)` via bitmask, with `∅` strictly smallest. -/
def bundleOrd (m : ℕ) : StrictLinOrd (Finset (Fin m)) where
  lt S T := bitmask S < bitmask T
  irrefl _ := lt_irrefl _
  trans h1 h2 := lt_trans h1 h2
  trich hne := by
    have hne' : bitmask _ ≠ bitmask _ := fun h => hne (bitmask_injective h)
    exact lt_or_gt_of_ne hne'

/-- Reverse index order on `Fin n` (largest bidder index breaks ties first). -/
def revFinOrd (n : ℕ) : StrictLinOrd (Fin n) where
  lt i j := j < i
  irrefl _ := lt_irrefl _
  trans h1 h2 := lt_trans h2 h1
  trich hne := (lt_or_gt_of_ne hne).symm

/-- Lexicographic order on tuple functions `Fin n → Finset (Fin m)`. -/
def lexBundleLT {n m : ℕ} (a b : Fin n → Finset (Fin m)) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧ bitmask (a i) < bitmask (b i)

private lemma lexBundleLT_irrefl {n m : ℕ} (a : Fin n → Finset (Fin m)) : ¬ lexBundleLT a a := by
  rintro ⟨i, _, hlt⟩; exact lt_irrefl _ hlt

private lemma lexBundleLT_trans {n m : ℕ} {a b c : Fin n → Finset (Fin m)}
    (hab : lexBundleLT a b) (hbc : lexBundleLT b c) : lexBundleLT a c := by
  rcases hab with ⟨i, hi_eq, hi_lt⟩
  rcases hbc with ⟨j, hj_eq, hj_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)), ?_⟩
    rw [← hj_eq i hij]; exact hi_lt
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), lt_trans hi_lt hj_lt⟩
  · refine ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk), ?_⟩
    rw [hi_eq j hji]; exact hj_lt

private lemma lexBundleLT_trich {n m : ℕ} {a b : Fin n → Finset (Fin m)} (hne : a ≠ b) :
    lexBundleLT a b ∨ lexBundleLT b a := by
  let D : Finset (Fin n) := Finset.univ.filter (fun i => a i ≠ b i)
  have hD : D.Nonempty := by
    by_contra hE
    apply hne
    funext i
    by_contra h
    have hmem : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hE] at hmem
    exact Finset.notMem_empty i hmem
  let i := D.min' hD
  have hiD : i ∈ D := Finset.min'_mem D hD
  have hine : a i ≠ b i := (Finset.mem_filter.mp hiD).2
  have heq : ∀ j : Fin n, j < i → a j = b j := by
    intro j hj
    by_contra hjne
    have hle : i ≤ j := Finset.min'_le D j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)
    exact not_lt.mpr hle hj
  rcases (bundleOrd m).trich hine with hlt | hgt
  · exact Or.inl ⟨i, heq, hlt⟩
  · exact Or.inr ⟨i, fun j hj => (heq j hj).symm, hgt⟩

/-- Lexicographic strict linear order on `Alloc n m`. -/
def allocOrd (n m : ℕ) : StrictLinOrd (Alloc n m) where
  lt a b := lexBundleLT a.bundle b.bundle
  irrefl a := lexBundleLT_irrefl a.bundle
  trans h1 h2 := lexBundleLT_trans h1 h2
  trich hne := lexBundleLT_trich (fun h => hne (Alloc.ext h))

/-- Lexicographic strict linear order on `FullAlloc n m`. -/
def fullAllocOrd (n m : ℕ) : StrictLinOrd (FullAlloc n m) where
  lt a b := lexBundleLT a.toAlloc.bundle b.toAlloc.bundle
  irrefl a := lexBundleLT_irrefl a.toAlloc.bundle
  trans h1 h2 := lexBundleLT_trans h1 h2
  trich hne := lexBundleLT_trich (fun h => hne (FullAlloc.ext (Alloc.ext h)))

/-- Coordinate separability of lexicographic order (for ANB). -/
private lemma lexBundleLT_iff_of_eq_at {n m : ℕ}
    {a b a' b' : Fin n → Finset (Fin m)} {i : Fin n}
    (hab_i : a i = b i) (ha'b'_i : a' i = b' i)
    (ha : ∀ j : Fin n, j ≠ i → a' j = a j)
    (hb : ∀ j : Fin n, j ≠ i → b' j = b j) :
    lexBundleLT a b ↔ lexBundleLT a' b' := by
  have heq_coord : ∀ j : Fin n, a j = b j ↔ a' j = b' j := fun j => by
    by_cases hj : j = i
    · subst hj; simp [hab_i, ha'b'_i]
    · rw [ha j hj, hb j hj]
  constructor
  · rintro ⟨k, hkeq, hklt⟩
    have hki : k ≠ i := fun h => by subst h; exact lt_irrefl _ (hab_i ▸ hklt)
    exact ⟨k, fun j hj => (heq_coord j).mp (hkeq j hj), by rw [ha k hki, hb k hki]; exact hklt⟩
  · rintro ⟨k, hkeq, hklt⟩
    have hki : k ≠ i := fun h => by subst h; exact lt_irrefl _ (ha'b'_i ▸ hklt)
    exact ⟨k, fun j hj => (heq_coord j).mpr (hkeq j hj), by rw [← ha k hki, ← hb k hki]; exact hklt⟩

/-! ## Section 3: Piecewise-Linear Score Transform `φ_PL` and `g_i` -/

/-- Extended piecewise-linear bijection `φ̃_PL : ℝ → ℝ` from `research.md`. -/
def phiPL (t : ℝ) : ℝ :=
  if t ≤ 4 then (1 / 2 : ℝ) * t
  else if t ≤ 10 then 2 + (4 / 3 : ℝ) * (t - 4)
  else t

/-- Exact inverse `φ̃_PL⁻¹ : ℝ → ℝ`. -/
def phiPLInv (u : ℝ) : ℝ :=
  if u ≤ 2 then 2 * u
  else if u ≤ 10 then 4 + (3 / 4 : ℝ) * (u - 2)
  else u

private lemma phiPL_zero : phiPL 0 = 0 := by unfold phiPL; norm_num
private lemma phiPL_two : phiPL 2 = 1 := by unfold phiPL; norm_num
private lemma phiPL_four : phiPL 4 = 2 := by unfold phiPL; norm_num
private lemma phiPL_seven : phiPL 7 = 6 := by unfold phiPL; norm_num
private lemma phiPL_ten : phiPL 10 = 10 := by unfold phiPL; norm_num

private lemma phiPL_eq_id_of_ge_ten {t : ℝ} (ht : 10 ≤ t) : phiPL t = t := by
  unfold phiPL
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private lemma phiPL_strictMono {s t : ℝ} (h : s < t) : phiPL s < phiPL t := by
  unfold phiPL
  split_ifs <;> linarith

private lemma phiPL_mono {s t : ℝ} (h : s ≤ t) : phiPL s ≤ phiPL t := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (phiPL_strictMono hlt)

private lemma phiPLInv_phiPL (t : ℝ) : phiPLInv (phiPL t) = t := by
  unfold phiPLInv phiPL
  split_ifs <;> linarith

private lemma phiPL_phiPLInv (u : ℝ) : phiPL (phiPLInv u) = u := by
  unfold phiPL phiPLInv
  split_ifs <;> linarith

private lemma phiPL_lipschitz (s t : ℝ) : |phiPL s - phiPL t| ≤ (4 / 3 : ℝ) * |s - t| := by
  unfold phiPL
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    split_ifs <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith

private lemma phiPLInv_lipschitz (s t : ℝ) : |phiPLInv s - phiPLInv t| ≤ 2 * |s - t| := by
  unfold phiPLInv
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    split_ifs <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith

/-- Bidder-specific score transform `g_i`: identity for bidder `0`, `phiPL` for `i ≠ 0`. -/
def gScore {n : ℕ} (i : Fin n) (t : ℝ) : ℝ :=
  if i.val = 0 then t else phiPL t

/-- Inverse score transform `g_i⁻¹`. -/
def gInv {n : ℕ} (i : Fin n) (u : ℝ) : ℝ :=
  if i.val = 0 then u else phiPLInv u

private lemma gScore_zero {n : ℕ} (i : Fin n) : gScore i 0 = 0 := by
  unfold gScore
  split_ifs
  · rfl
  · exact phiPL_zero

private lemma gScore_ten {n : ℕ} (i : Fin n) : gScore i 10 = 10 := by
  unfold gScore
  split_ifs
  · rfl
  · exact phiPL_ten

private lemma gInv_ten {n : ℕ} (i : Fin n) : gInv i 10 = 10 := by
  unfold gInv
  split_ifs
  · rfl
  · unfold phiPLInv; norm_num

private lemma gScore_eq_id_of_ge_ten {n : ℕ} (i : Fin n) {t : ℝ} (ht : 10 ≤ t) :
    gScore i t = t := by
  unfold gScore
  split_ifs
  · rfl
  · exact phiPL_eq_id_of_ge_ten ht

private lemma gInv_gScore {n : ℕ} (i : Fin n) (t : ℝ) : gInv i (gScore i t) = t := by
  unfold gInv gScore
  split_ifs
  · rfl
  · exact phiPLInv_phiPL t

private lemma gInv_zero {n : ℕ} (i : Fin n) : gInv i 0 = 0 := by
  conv_lhs => rw [← gScore_zero i]
  exact gInv_gScore i 0

private lemma gScore_gInv {n : ℕ} (i : Fin n) (u : ℝ) : gScore i (gInv i u) = u := by
  unfold gScore gInv
  split_ifs
  · rfl
  · exact phiPL_phiPLInv u

private lemma gScore_strictMono {n : ℕ} (i : Fin n) {s t : ℝ} (h : s < t) :
    gScore i s < gScore i t := by
  unfold gScore
  split_ifs
  · exact h
  · exact phiPL_strictMono h

private lemma gScore_mono {n : ℕ} (i : Fin n) {s t : ℝ} (h : s ≤ t) :
    gScore i s ≤ gScore i t := by
  unfold gScore
  split_ifs
  · exact h
  · exact phiPL_mono h

private lemma gScore_lt_iff {n : ℕ} (i : Fin n) {s t : ℝ} :
    gScore i s < gScore i t ↔ s < t := by
  constructor
  · intro h; by_contra hle; exact not_lt.mpr (gScore_mono i (not_lt.mp hle)) h
  · exact gScore_strictMono i

private lemma gScore_le_iff {n : ℕ} (i : Fin n) {s t : ℝ} :
    gScore i s ≤ gScore i t ↔ s ≤ t := by
  constructor
  · intro h; by_contra hlt; exact not_le.mpr (gScore_strictMono i (not_le.mp hlt)) h
  · exact gScore_mono i

private lemma gInv_lt_iff {n : ℕ} (i : Fin n) {u v : ℝ} :
    gInv i u < gInv i v ↔ u < v := by
  rw [← gScore_lt_iff i, gScore_gInv, gScore_gInv]

private lemma gInv_le_iff {n : ℕ} (i : Fin n) {u v : ℝ} :
    gInv i u ≤ gInv i v ↔ u ≤ v := by
  rw [← gScore_le_iff i, gScore_gInv, gScore_gInv]

private lemma gScore_lt_ten_iff {n : ℕ} (i : Fin n) {t : ℝ} :
    gScore i t < 10 ↔ t < 10 := by
  conv_lhs => rw [← gScore_ten i]
  exact gScore_lt_iff i

private lemma gScore_pos_iff {n : ℕ} (i : Fin n) {t : ℝ} :
    0 < gScore i t ↔ 0 < t := by
  conv_lhs => rw [← gScore_zero i]
  exact gScore_lt_iff i

private lemma gScore_lipschitz {n : ℕ} (i : Fin n) (s t : ℝ) :
    |gScore i s - gScore i t| ≤ (4 / 3 : ℝ) * |s - t| := by
  unfold gScore
  split_ifs
  · have h0 : 0 ≤ |s - t| := abs_nonneg _
    linarith
  · exact phiPL_lipschitz s t

private lemma gInv_lipschitz {n : ℕ} (i : Fin n) (s t : ℝ) :
    |gInv i s - gInv i t| ≤ 2 * |s - t| := by
  unfold gInv
  split_ifs
  · have h0 : 0 ≤ |s - t| := abs_nonneg _
    linarith
  · exact phiPLInv_lipschitz s t

/-! ## Section 4: Helper Constructors for Allocations and Additive Valuations -/

/-- Empty allocation giving `∅` to every bidder. -/
def emptyAlloc (n m : ℕ) : Alloc n m where
  bundle _ := ∅
  disjoint _ _ _ := Finset.disjoint_empty_left _

/-- Single-bidder allocation giving `S` to bidder `i` and `∅` to all `j ≠ i`. -/
def singleAlloc {n m : ℕ} (i : Fin n) (S : Finset (Fin m)) : Alloc n m where
  bundle j := if j = i then S else ∅
  disjoint j k hjk := by
    by_cases hj : j = i
    · subst hj
      have hk : k ≠ j := Ne.symm hjk
      simp [hk]
    · simp [hj]

private lemma singleAlloc_empty {n m : ℕ} (i : Fin n) :
    singleAlloc i (∅ : Finset (Fin m)) = emptyAlloc n m := by
  ext j; simp [singleAlloc, emptyAlloc]

private lemma allocOrd_single_of_lt {n m : ℕ} {i j : Fin n} (hij : i < j)
    {S T : Finset (Fin m)} (hS : S ≠ ∅) :
    (allocOrd n m).lt (singleAlloc j T) (singleAlloc i S) := by
  refine ⟨i, fun k hk => ?_, ?_⟩
  · have hki : k ≠ i := ne_of_lt hk
    have hkj : k ≠ j := ne_of_lt (lt_trans hk hij)
    simp [singleAlloc, hki, hkj]
  · have hij' : i ≠ j := ne_of_lt hij
    simp only [singleAlloc, hij', ↓reduceIte, bitmask_empty]
    exact bitmask_pos_of_nonempty hS

private lemma allocOrd_single_same {n m : ℕ} {i : Fin n} {S T : Finset (Fin m)}
    (h : bitmask S < bitmask T) :
    (allocOrd n m).lt (singleAlloc i S) (singleAlloc i T) := by
  refine ⟨i, fun k hk => ?_, ?_⟩
  · have hki : k ≠ i := ne_of_lt hk
    simp [singleAlloc, hki]
  · simp [singleAlloc, h]

/-- Drop bidder `i` from allocation `a` (replace `a.bundle i` with `∅`). -/
def dropBidder {n m : ℕ} (a : Alloc n m) (i : Fin n) : Alloc n m where
  bundle j := if j = i then ∅ else a.bundle j
  disjoint j k hjk := by
    by_cases hj : j = i
    · simp [hj]
    · by_cases hk : k = i
      · simp [hk]
      · simp [hj, hk, a.disjoint j k hjk]

private lemma emptyAlloc_bundle {n m : ℕ} (i : Fin n) :
    (emptyAlloc n m).bundle i = ∅ := rfl

private lemma singleAlloc_bundle_self {n m : ℕ} (i : Fin n) (S : Finset (Fin m)) :
    (singleAlloc i S).bundle i = S := if_pos rfl

private lemma singleAlloc_bundle_ne {n m : ℕ} {i j : Fin n} (hji : j ≠ i) (S : Finset (Fin m)) :
    (singleAlloc i S).bundle j = ∅ := if_neg hji

private lemma dropBidder_bundle_self {n m : ℕ} (a : Alloc n m) (i : Fin n) :
    (dropBidder a i).bundle i = ∅ := if_pos rfl

private lemma dropBidder_bundle_ne {n m : ℕ} (a : Alloc n m) {i j : Fin n} (hji : j ≠ i) :
    (dropBidder a i).bundle j = a.bundle j := if_neg hji

private lemma finset_inter_union_sdiff {α : Type*} [DecidableEq α] (S A : Finset α) :
    (S ∩ A) ∪ (S \ A) = S := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases hx : x ∈ A <;> simp [hx]

private lemma finset_disjoint_inter_sdiff {α : Type*} [DecidableEq α] (S A : Finset α) :
    Disjoint (S ∩ A) (S \ A) :=
  Finset.disjoint_left.mpr (fun _ hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)

/-- Active bidders in an allocation `a`. -/
def actSet {n m : ℕ} (a : Alloc n m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a.bundle i ≠ ∅)

/-- Number of active bidders `act(a)`. -/
def act {n m : ℕ} (a : Alloc n m) : ℕ := (actSet a).card

/-- Pairwise active-bidder penalty `10 * C(r, 2) = 5 * r * (r - 1)`. -/
def pen (r : ℕ) : ℝ := 5 * (r : ℝ) * ((r : ℝ) - 1)

private lemma pen_zero : pen 0 = 0 := by unfold pen; norm_num
private lemma pen_one : pen 1 = 0 := by unfold pen; norm_num

private lemma pen_succ (r : ℕ) : pen (r + 1) - pen r = 10 * (r : ℝ) := by
  unfold pen; push_cast; ring

private lemma pen_mono {r s : ℕ} (h : r ≤ s) : pen r ≤ pen s := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hdiff := pen_succ k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith

private lemma pen_sub_le (r d : ℕ) (hd : d ≤ r) :
    pen r - pen (r - d) ≤ 10 * (r : ℝ) * (d : ℝ) := by
  unfold pen
  have hcast : ((r - d : ℕ) : ℝ) = (r : ℝ) - (d : ℝ) := Nat.cast_sub hd
  rw [hcast]
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

private lemma linear_minus_pen_bound (r : ℕ) (hr : 1 ≤ r) (δ : ℝ) (hδ : 0 ≤ δ) :
    (r : ℝ) * (10 + δ) - pen r ≤ 10 + (r : ℝ) * δ := by
  unfold pen
  have h1 : 0 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
    by_cases hr1 : r = 1
    · subst hr1; norm_num
    · have hr2 : 2 ≤ r := by omega
      have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      nlinarith
  linarith

private lemma act_empty {n m : ℕ} : act (emptyAlloc n m) = 0 := by
  simp [act, actSet, emptyAlloc]

private lemma act_single {n m : ℕ} (i : Fin n) {S : Finset (Fin m)} (hS : S ≠ ∅) :
    act (singleAlloc i S) = 1 := by
  have hset : actSet (singleAlloc i S) = {i} := by
    ext j; simp [actSet, singleAlloc, hS]
  rw [act, hset, Finset.card_singleton]

private lemma actSet_dropBidder {n m : ℕ} (a : Alloc n m) (i : Fin n) :
    actSet (dropBidder a i) = (actSet a).erase i := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [actSet, dropBidder]
  · simp [actSet, dropBidder, hj]

private lemma act_eq_act_dropBidder_succ {n m : ℕ} {a : Alloc n m} {i : Fin n}
    (hi : a.bundle i ≠ ∅) : act a = act (dropBidder a i) + 1 := by
  rw [act, act, actSet_dropBidder]
  have hmem : i ∈ actSet a := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact (Finset.card_erase_add_one hmem).symm

/-- Additive valuation generated by item weights `c : Fin m → ℝ`. -/
def addVal {m : ℕ} (c : Fin m → ℝ) : Val m := fun S => ∑ t ∈ S, c t

private lemma intVMon_addVal {m : ℕ} {c : Fin m → ℝ} (hc : ∀ t : Fin m, 0 < c t) :
    IntVMon m (addVal c) := by
  refine ⟨by simp [addVal], fun S T hST => ?_⟩
  have hdiff_ne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hST)
  rcases hdiff_ne with ⟨t₀, ht₀⟩
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset (le_of_lt hST)
  have hsum : addVal c T = addVal c S + ∑ t ∈ T \ S, c t := by
    unfold addVal
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
  have hpos : c t₀ ≤ ∑ t ∈ T \ S, c t :=
    Finset.single_le_sum (fun t _ => le_of_lt (hc t)) ht₀
  linarith [hc t₀]

private lemma intVMon_of_near_addVal {m : ℕ} {c : Fin m → ℝ} {cmin ε : ℝ}
    (hmin : ∀ t : Fin m, cmin ≤ c t) (hε : 2 * ε < cmin)
    {v : Val m} (hv : VMon m v) (hball : ∀ S : Finset (Fin m), |v S - addVal c S| < ε) :
    IntVMon m v := by
  refine ⟨hv.1, fun S T hST => ?_⟩
  have hdiff_ne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hST)
  rcases hdiff_ne with ⟨t₀, ht₀⟩
  have hunion : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset (le_of_lt hST)
  have hsum : addVal c T = addVal c S + ∑ t ∈ T \ S, c t := by
    unfold addVal
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union Finset.disjoint_sdiff]
  have hcpos : ∀ t : Fin m, 0 ≤ c t := fun t => by
    have h0 : 0 ≤ ε := by
      have := hball ∅
      exact lt_of_le_of_lt (abs_nonneg _) this |>.le
    linarith [hmin t]
  have hge : cmin ≤ ∑ t ∈ T \ S, c t :=
    le_trans (hmin t₀) (Finset.single_le_sum (fun t _ => hcpos t) ht₀)
  have hS := (abs_sub_lt_iff.mp (hball S)).1
  have hT := (abs_sub_lt_iff.mp (hball T)).2
  linarith

private lemma erase_univ_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (Finset.univ.erase i).Nonempty := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega

/-! ## Section 5: Construction of Mechanism `Δ_n` and Lemma 1 (Origin-Shielding) -/

/-- Net standalone surplus of bundle `S` at unit item prices. -/
def surplus {m : ℕ} (v : Val m) (S : Finset (Fin m)) : ℝ :=
  v S - (S.card : ℝ)

/-- The `bundleOrd`-first surplus-maximizing bundle for valuation `v`. -/
noncomputable def bestBundle {m : ℕ} (v : Val m) : Finset (Fin m) :=
  firstArgmax (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus v)

/-- Maximum standalone surplus `U(v) = max_{S ⊆ M} (v(S) - |S|)`. -/
noncomputable def U {m : ℕ} (v : Val m) : ℝ :=
  surplus v (bestBundle v)

private lemma surplus_le_U {m : ℕ} (v : Val m) (S : Finset (Fin m)) :
    surplus v S ≤ U v :=
  firstArgmax_ge (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus v) (Finset.mem_univ S)

private lemma U_nonneg {m : ℕ} {v : Val m} (hv : VMon m v) : 0 ≤ U v := by
  have h := surplus_le_U v ∅
  simp only [surplus, hv.1, Finset.card_empty, Nat.cast_zero, sub_zero] at h
  exact h

private lemma U_eq_maxVal {m : ℕ} (v : Val m) :
    U v = maxVal Finset.univ Finset.univ_nonempty (surplus v) :=
  score_firstArgmax_eq_maxVal (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus v)

private lemma bestBundle_ne_empty_of_U_pos {m : ℕ} {v : Val m} (hv : VMon m v) (hpos : 0 < U v) :
    bestBundle v ≠ ∅ := by
  intro h
  have h0 : U v = 0 := by unfold U; rw [h]; simp [surplus, hv.1]
  linarith

private lemma bestBundle_lt {m : ℕ} (v : Val m) {T : Finset (Fin m)}
    (hEq : surplus v T = surplus v (bestBundle v)) (hne : T ≠ bestBundle v) :
    bitmask (bestBundle v) < bitmask T :=
  firstArgmax_lt (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus v)
    (Finset.mem_univ T) hEq hne

private lemma U_abs_sub_lt {m : ℕ} {v v' : Val m} {δ : ℝ}
    (h : ∀ S : Finset (Fin m), |v' S - v S| < δ) : |U v' - U v| < δ := by
  rw [U_eq_maxVal, U_eq_maxVal]
  apply maxVal_abs_sub_lt
  intro S _
  have heq : surplus v' S - surplus v S = v' S - v S := by unfold surplus; ring
  rw [heq]
  exact h S

/-- Pairwise-penalized VCG objective `Φ(a; v)`. -/
def Phi {n m : ℕ} (v : Profile n m) (a : Alloc n m) : ℝ :=
  (∑ i : Fin n, surplus (v i) (a.bundle i)) - pen (act a)

/-- Objective `Φ(a; v) - v_i(a_i)`, manifestly independent of `v_i`. -/
def PhiWithout {n m : ℕ} (v : Profile n m) (i : Fin n) (a : Alloc n m) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, surplus (v j) (a.bundle j)) - (a.bundle i).card - pen (act a)

private lemma Phi_eq_add_PhiWithout {n m : ℕ} (v : Profile n m) (i : Fin n) (a : Alloc n m) :
    Phi v a = v i (a.bundle i) + PhiWithout v i a := by
  unfold Phi PhiWithout surplus
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

private lemma PhiWithout_congr {n m : ℕ} {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) (a : Alloc n m) :
    PhiWithout v i a = PhiWithout v' i a := by
  unfold PhiWithout
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_erase.mp hj).1]

private lemma Phi_singleAlloc {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    (i : Fin n) {S : Finset (Fin m)} (hS : S ≠ ∅) :
    Phi v (singleAlloc i S) = surplus (v i) S := by
  unfold Phi
  rw [act_single i hS, pen_one, sub_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hzero : ∑ j ∈ Finset.univ.erase i, surplus (v j) ((singleAlloc i S).bundle j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [singleAlloc, hji, surplus, (hv j).1]
  rw [hzero, add_zero]
  simp [singleAlloc]

private lemma Phi_emptyAlloc {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v) :
    Phi v (emptyAlloc n m) = 0 := by
  unfold Phi
  rw [act_empty, pen_zero, sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  simp [emptyAlloc, surplus, (hv i).1]

private lemma PhiWithout_singleAlloc {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    (i : Fin n) {S : Finset (Fin m)} (hS : S ≠ ∅) :
    PhiWithout v i (singleAlloc i S) = - (S.card : ℝ) := by
  have h1 := Phi_eq_add_PhiWithout v i (singleAlloc i S)
  have h2 := Phi_singleAlloc hv i hS
  rw [singleAlloc_bundle_self] at h1
  unfold surplus at h2
  linarith

private lemma Phi_dropBidder {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    (a : Alloc n m) {i : Fin n} (hi : a.bundle i ≠ ∅) :
    Phi v (dropBidder a i) - Phi v a =
      10 * (act (dropBidder a i) : ℝ) - surplus (v i) (a.bundle i) := by
  unfold Phi
  have hact := act_eq_act_dropBidder_succ hi
  have hpen : pen (act a) - pen (act (dropBidder a i)) = 10 * (act (dropBidder a i) : ℝ) := by
    rw [hact]; exact pen_succ (act (dropBidder a i))
  have hsum :
      (∑ j : Fin n, surplus (v j) ((dropBidder a i).bundle j)) -
        (∑ j : Fin n, surplus (v j) (a.bundle j)) = - surplus (v i) (a.bundle i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hother :
        ∑ j ∈ Finset.univ.erase i, surplus (v j) ((dropBidder a i).bundle j) =
        ∑ j ∈ Finset.univ.erase i, surplus (v j) (a.bundle j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [dropBidder, (Finset.mem_erase.mp hj).1]
    rw [hother]
    simp [dropBidder, surplus, (hv i).1]
  linarith

private lemma PhiWithout_dropBidder {n m : ℕ} {v : Profile n m}
    (a : Alloc n m) {i : Fin n} (hi : a.bundle i ≠ ∅) :
    PhiWithout v i (dropBidder a i) - PhiWithout v i a =
      (a.bundle i).card + 10 * (act (dropBidder a i) : ℝ) := by
  unfold PhiWithout
  have hact := act_eq_act_dropBidder_succ hi
  have hpen : pen (act a) - pen (act (dropBidder a i)) = 10 * (act (dropBidder a i) : ℝ) := by
    rw [hact]; exact pen_succ (act (dropBidder a i))
  have hother :
      ∑ j ∈ Finset.univ.erase i, surplus (v j) ((dropBidder a i).bundle j) =
      ∑ j ∈ Finset.univ.erase i, surplus (v j) (a.bundle j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [dropBidder, (Finset.mem_erase.mp hj).1]
  rw [hother, dropBidder_bundle_self, Finset.card_empty, Nat.cast_zero]
  linarith

/-- Set of bidders with standalone surplus `U(v_i) >= 10`. -/
def highSet {n m : ℕ} (v : Profile n m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 10 ≤ U (v i))

/-- Count `k(v) = |{i : U(v_i) >= 10}|`. -/
def kCount {n m : ℕ} (v : Profile n m) : ℕ := (highSet v).card

/-- Count `k_{-i}(v) = |{j != i : U(v_j) >= 10}|`. -/
def kOther {n m : ℕ} (v : Profile n m) (i : Fin n) : ℕ := ((highSet v).erase i).card

private lemma kCount_eq_kOther_add {n m : ℕ} (v : Profile n m) (i : Fin n) :
    kCount v = kOther v i + if 10 ≤ U (v i) then 1 else 0 := by
  unfold kCount kOther
  by_cases hi : 10 ≤ U (v i)
  · have hmem : i ∈ highSet v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simp only [hi, ↓reduceIte]
    exact (Finset.card_erase_add_one hmem).symm
  · have hnot : i ∉ highSet v := by simp [highSet, hi]
    simp only [hi, ↓reduceIte, add_zero]
    rw [Finset.erase_eq_of_notMem hnot]

private lemma kOther_congr {n m : ℕ} {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) : kOther v i = kOther v' i := by
  unfold kOther
  congr 1
  ext j
  simp only [Finset.mem_erase, highSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [← h j hji]; exact hj⟩
  · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [h j hji]; exact hj⟩

/-- Feasible allocations assigning bundle `S` to bidder `i`. -/
def allocsWith {n m : ℕ} (i : Fin n) (S : Finset (Fin m)) : Finset (Alloc n m) :=
  Finset.univ.filter (fun b => b.bundle i = S)

private lemma allocsWith_nonempty {n m : ℕ} (i : Fin n) (S : Finset (Fin m)) :
    (allocsWith i S).Nonempty :=
  ⟨singleAlloc i S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [singleAlloc]⟩⟩

/-- Baseline VCG value `H_i(v_{-i}) = max_{b : b_i = ∅} Φ(b; v_{-i})`. -/
noncomputable def HDelta {n m : ℕ} (v : Profile n m) (i : Fin n) : ℝ :=
  maxVal (allocsWith i ∅) (allocsWith_nonempty i ∅) (PhiWithout v i)

/-- Region II VCG menu price `p_i^{II}(v_{-i}; S)`. -/
noncomputable def pDeltaII {n m : ℕ} (v : Profile n m) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  HDelta v i - maxVal (allocsWith i S) (allocsWith_nonempty i S) (PhiWithout v i)

private lemma pDeltaII_empty {n m : ℕ} (v : Profile n m) (i : Fin n) :
    pDeltaII v i ∅ = 0 := by
  unfold pDeltaII HDelta; ring

private lemma HDelta_congr {n m : ℕ} {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) : HDelta v i = HDelta v' i :=
  maxVal_congr (fun a _ => PhiWithout_congr h a)

private lemma pDeltaII_congr {n m : ℕ} {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) (S : Finset (Fin m)) :
    pDeltaII v i S = pDeltaII v' i S := by
  unfold pDeltaII
  rw [HDelta_congr h, maxVal_congr (fun a _ => PhiWithout_congr h a)]

/-- **Lemma 1(1)–(2) (Origin-Shielding for `Φ`):** Any active bidder in an optimal multi-bidder
allocation must have standalone surplus at least `10 * (r - 1) >= 10`. -/
lemma lemma1_origin_shielding {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    {a : Alloc n m} (ha : ∀ b : Alloc n m, Phi v b ≤ Phi v a)
    (hr : 2 ≤ act a) {i : Fin n} (hi : a.bundle i ≠ ∅) :
    10 * ((act a : ℝ) - 1) ≤ surplus (v i) (a.bundle i) ∧ 10 ≤ U (v i) := by
  have hdrop := Phi_dropBidder hv a hi
  have hle : Phi v (dropBidder a i) ≤ Phi v a := ha (dropBidder a i)
  have hact := act_eq_act_dropBidder_succ hi
  have hcast : (act (dropBidder a i) : ℝ) = (act a : ℝ) - 1 := by
    have : (act a : ℝ) = (act (dropBidder a i) : ℝ) + 1 := by exact_mod_cast hact
    linarith
  have h1 : 10 * ((act a : ℝ) - 1) ≤ surplus (v i) (a.bundle i) := by linarith
  have h2 : (2 : ℝ) ≤ (act a : ℝ) := by exact_mod_cast hr
  have h3 : 10 ≤ U (v i) := by linarith [surplus_le_U (v i) (a.bundle i)]
  exact ⟨h1, h3⟩

/-- **Lemma 1(3a):** When `k_{-i}(v) = 1` with unique `j₀ ≠ i` having `U(v_{j₀}) >= 10`,
`H_i(v_{-i}) = U(v_{j₀})` and every maximizer of `Φ` with `b_i = ∅` gives `j₀` a best bundle
and `∅` to everyone else. -/
lemma lemma1_kOther_one_H {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    {i j₀ : Fin n} (hj₀i : j₀ ≠ i) (hhigh : (highSet v).erase i = {j₀}) :
    10 ≤ U (v j₀) ∧
    HDelta v i = U (v j₀) ∧
    ∀ b : Alloc n m, b.bundle i = ∅ → PhiWithout v i b = U (v j₀) →
      ∃ T : Finset (Fin m), T ≠ ∅ ∧ surplus (v j₀) T = U (v j₀) ∧ b = singleAlloc j₀ T := by
  have hj₀_mem : j₀ ∈ (highSet v).erase i := by rw [hhigh]; exact Finset.mem_singleton_self j₀
  have hj₀_ge : 10 ≤ U (v j₀) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀_mem).2).2
  have hother_lt : ∀ r : Fin n, r ≠ i → r ≠ j₀ → U (v r) < 10 := by
    intro r hri hrj
    by_contra hge
    have hr_mem : r ∈ (highSet v).erase i :=
      Finset.mem_erase.mpr ⟨hri, Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_lt.mp hge⟩⟩
    rw [hhigh, Finset.mem_singleton] at hr_mem
    exact hrj hr_mem
  have hPhi_eq : ∀ b : Alloc n m, b.bundle i = ∅ → PhiWithout v i b = Phi v b := fun b hb => by
    have h1 := Phi_eq_add_PhiWithout v i b
    rw [hb, (hv i).1, zero_add] at h1
    exact h1.symm
  have hbound : ∀ b : Alloc n m, b.bundle i = ∅ →
      PhiWithout v i b ≤ U (v j₀) ∧
      (PhiWithout v i b = U (v j₀) →
        ∃ T : Finset (Fin m), T ≠ ∅ ∧ surplus (v j₀) T = U (v j₀) ∧ b = singleAlloc j₀ T) := by
    intro b hbi
    -- Strong induction on `act b`
    suffices ∀ k : ℕ, ∀ c : Alloc n m, act c = k → c.bundle i = ∅ →
        PhiWithout v i c ≤ U (v j₀) ∧
        (PhiWithout v i c = U (v j₀) →
          ∃ T : Finset (Fin m), T ≠ ∅ ∧ surplus (v j₀) T = U (v j₀) ∧ c = singleAlloc j₀ T) by
      exact this (act b) b rfl hbi
    intro k
    induction k with
    | zero =>
      intro c hc hci
      have hc_empty : c = emptyAlloc n m := by
        apply Alloc.ext; funext r
        by_contra hne
        have hmem : r ∈ actSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
        have hpos : 0 < act c := Finset.card_pos.mpr ⟨r, hmem⟩
        omega
      rw [hPhi_eq c hci, hc_empty, Phi_emptyAlloc hv]
      exact ⟨by linarith, fun h => by linarith⟩
    | succ k ih =>
      intro c hc hci
      by_cases hk : k = 0
      · -- `act c = 1`
        subst hk
        have hcard1 : (actSet c).card = 1 := hc
        rcases Finset.card_eq_one.mp hcard1 with ⟨r, hrset⟩
        have hr_mem : r ∈ actSet c := by rw [hrset]; exact Finset.mem_singleton_self r
        have hr_ne : c.bundle r ≠ ∅ := (Finset.mem_filter.mp hr_mem).2
        have hri : r ≠ i := fun h => hr_ne (h ▸ hci)
        have hc_eq : c = singleAlloc r (c.bundle r) := by
          apply Alloc.ext; funext s
          by_cases hsr : s = r
          · subst hsr; exact (singleAlloc_bundle_self s _).symm
          · rw [singleAlloc_bundle_ne hsr]
            by_contra hsne
            have hs_mem : s ∈ actSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsne⟩
            rw [hrset, Finset.mem_singleton] at hs_mem
            exact hsr hs_mem
        rw [hPhi_eq c hci, hc_eq, Phi_singleAlloc hv r hr_ne]
        by_cases hrj : r = j₀
        · subst hrj
          exact ⟨surplus_le_U (v r) (c.bundle r),
            fun hEq => ⟨c.bundle r, hr_ne, hEq, rfl⟩⟩
        · have hlt : surplus (v r) (c.bundle r) < U (v j₀) := by
            linarith [surplus_le_U (v r) (c.bundle r), hother_lt r hri hrj]
          exact ⟨le_of_lt hlt, fun hEq => absurd hEq (ne_of_lt hlt)⟩
      · -- `act c >= 2`: pick an active bidder `r ≠ j₀` (hence `r ≠ i` too) and drop it
        have hc_card : (actSet c).card = k + 1 := hc
        have hge2 : 2 ≤ (actSet c).card := by omega
        have hex : ∃ r ∈ actSet c, r ≠ j₀ := by
          by_contra hall
          push Not at hall
          have hsub : actSet c ⊆ {j₀} := fun r hr => Finset.mem_singleton.mpr (hall r hr)
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        rcases hex with ⟨r, hr_mem, hrj⟩
        have hr_ne : c.bundle r ≠ ∅ := (Finset.mem_filter.mp hr_mem).2
        have hri : r ≠ i := fun h => hr_ne (h ▸ hci)
        have hact_drop : act (dropBidder c r) = k := by
          have := act_eq_act_dropBidder_succ hr_ne; omega
        have hdrop_i : (dropBidder c r).bundle i = ∅ := by simp [dropBidder, Ne.symm hri, hci]
        have hstep := Phi_dropBidder hv c hr_ne
        have hkpos : (1 : ℝ) ≤ (act (dropBidder c r) : ℝ) := by
          rw [hact_drop]; exact_mod_cast (Nat.pos_of_ne_zero hk)
        have hstrict : Phi v c < Phi v (dropBidder c r) := by
          linarith [surplus_le_U (v r) (c.bundle r), hother_lt r hri hrj]
        have hih := (ih (dropBidder c r) hact_drop hdrop_i).1
        rw [hPhi_eq c hci]
        rw [hPhi_eq (dropBidder c r) hdrop_i] at hih
        exact ⟨le_of_lt (lt_of_lt_of_le hstrict hih), fun hEq => by linarith⟩
  have hH_le : HDelta v i ≤ U (v j₀) := maxVal_le fun b hb =>
    (hbound b (Finset.mem_filter.mp hb).2).1
  have hT_ne : bestBundle (v j₀) ≠ ∅ := bestBundle_ne_empty_of_U_pos (hv j₀) (by linarith)
  have hsingle_mem : singleAlloc j₀ (bestBundle (v j₀)) ∈ allocsWith i ∅ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [singleAlloc, Ne.symm hj₀i]⟩
  have hH_ge : U (v j₀) ≤ HDelta v i := by
    have hle := le_maxVal (hs := allocsWith_nonempty i ∅) (score := PhiWithout v i) hsingle_mem
    rw [hPhi_eq _ (by simp [singleAlloc, Ne.symm hj₀i]), Phi_singleAlloc hv j₀ hT_ne] at hle
    exact hle
  exact ⟨hj₀_ge, le_antisymm hH_le hH_ge, fun b hbi hEq => (hbound b hbi).2 hEq⟩

/-- **Lemma 1(3b) (extended to all `k_{-i} >= 1`):** Whenever at least one bidder `j != i` has
`U(v_j) >= 10`, every nonempty bundle `S` has Region II VCG menu price at least `|S| + 10`. -/
lemma lemma1_pDeltaII_ge_card_add_ten {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    {i : Fin n} (hk : 1 ≤ kOther v i) {S : Finset (Fin m)} (hS : S ≠ ∅) :
    (S.card : ℝ) + 10 ≤ pDeltaII v i S := by
  have hne : ((highSet v).erase i).Nonempty := Finset.card_pos.mp hk
  rcases hne with ⟨j₀, hj₀⟩
  have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
  have hj₀_ge : 10 ≤ U (v j₀) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀).2).2
  have hH_ge : 10 ≤ HDelta v i := by
    have hT_ne : bestBundle (v j₀) ≠ ∅ := bestBundle_ne_empty_of_U_pos (hv j₀) (by linarith)
    have hmem : singleAlloc j₀ (bestBundle (v j₀)) ∈ allocsWith i ∅ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [singleAlloc, Ne.symm hj₀i]⟩
    have hle : PhiWithout v i (singleAlloc j₀ (bestBundle (v j₀))) ≤ HDelta v i :=
      le_maxVal (hs := allocsWith_nonempty i ∅) (score := PhiWithout v i) hmem
    have h1 := Phi_eq_add_PhiWithout v i (singleAlloc j₀ (bestBundle (v j₀)))
    have h2 := Phi_singleAlloc hv j₀ hT_ne
    rw [singleAlloc_bundle_ne (Ne.symm hj₀i), (hv i).1, zero_add] at h1
    have h3 : PhiWithout v i (singleAlloc j₀ (bestBundle (v j₀))) = U (v j₀) := by
      unfold U; linarith
    linarith
  unfold pDeltaII
  have hmax_le :
      maxVal (allocsWith i S) (allocsWith_nonempty i S) (PhiWithout v i) ≤
        HDelta v i - ((S.card : ℝ) + 10) := by
    apply maxVal_le
    intro b hb
    have hbi : b.bundle i = S := (Finset.mem_filter.mp hb).2
    have hbi_ne : b.bundle i ≠ ∅ := hbi ▸ hS
    have hdrop_mem : dropBidder b i ∈ allocsWith i ∅ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dropBidder]⟩
    have hdrop_le : PhiWithout v i (dropBidder b i) ≤ HDelta v i := le_maxVal hdrop_mem
    have hstep := PhiWithout_dropBidder (v := v) b hbi_ne
    rw [hbi] at hstep
    by_cases hact0 : act (dropBidder b i) = 0
    · have hdb_empty : dropBidder b i = emptyAlloc n m := by
        apply Alloc.ext; funext r
        by_contra hr
        have hpos : 0 < act (dropBidder b i) :=
          Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
        omega
      have hdb0 : PhiWithout v i (dropBidder b i) = 0 := by
        have h1 := Phi_eq_add_PhiWithout v i (dropBidder b i)
        rw [hdb_empty, Phi_emptyAlloc hv, emptyAlloc_bundle, (hv i).1, zero_add] at h1
        rw [hdb_empty]; linarith
      rw [hdb0, hact0, Nat.cast_zero, mul_zero, add_zero] at hstep
      linarith
    · have hact1 : (1 : ℝ) ≤ (act (dropBidder b i) : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hact0)
      linarith
  linarith

/-- Nonnegativity of `pDeltaII`: for all `S ≠ ∅`, `|S| <= pDeltaII v i S`. -/
lemma pDeltaII_ge_card {n m : ℕ} {v : Profile n m} (i : Fin n)
    {S : Finset (Fin m)} (hS : S ≠ ∅) :
    (S.card : ℝ) ≤ pDeltaII v i S := by
  unfold pDeltaII
  have hmax_le :
      maxVal (allocsWith i S) (allocsWith_nonempty i S) (PhiWithout v i) ≤
        HDelta v i - (S.card : ℝ) := by
    apply maxVal_le
    intro b hb
    have hbi : b.bundle i = S := (Finset.mem_filter.mp hb).2
    have hbi_ne : b.bundle i ≠ ∅ := hbi ▸ hS
    have hdrop_mem : dropBidder b i ∈ allocsWith i ∅ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dropBidder]⟩
    have hdrop_le : PhiWithout v i (dropBidder b i) ≤ HDelta v i := le_maxVal hdrop_mem
    have hstep := PhiWithout_dropBidder (v := v) b hbi_ne
    rw [hbi] at hstep
    have h0 : (0 : ℝ) ≤ (act (dropBidder b i) : ℝ) := Nat.cast_nonneg _
    linarith
  linarith

/-! ### Definition 1: Mechanism `Δ_n = (fDelta, pDelta)` -/

/-- Region I winning bidder (largest index breaks ties). -/
noncomputable def bestBidderDelta {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) : Fin n :=
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  firstArgmax (revFinOrd n) Finset.univ Finset.univ_nonempty (fun i => gScore i (U (v i)))

private lemma bestBidderDelta_ge {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (j : Fin n) :
    gScore j (U (v j)) ≤ gScore (bestBidderDelta hn v) (U (v (bestBidderDelta hn v))) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact firstArgmax_ge (revFinOrd n) Finset.univ Finset.univ_nonempty
    (fun r => gScore r (U (v r))) (Finset.mem_univ j)

private lemma bestBidderDelta_lt {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) {j : Fin n}
    (hEq : gScore j (U (v j)) = gScore (bestBidderDelta hn v) (U (v (bestBidderDelta hn v))))
    (hne : j ≠ bestBidderDelta hn v) : j < bestBidderDelta hn v := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact firstArgmax_lt (revFinOrd n) Finset.univ Finset.univ_nonempty
    (fun r => gScore r (U (v r))) (Finset.mem_univ j) hEq hne

/-- Allocation rule `f^Δ` of Mechanism `Δ_n` on `Alloc n m`. -/
noncomputable def fDelta {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) : Alloc n m :=
  if kCount v ≤ 1 then
    let iStar := bestBidderDelta hn v
    if U (v iStar) ≤ 0 then emptyAlloc n m
    else singleAlloc iStar (bestBundle (v iStar))
  else
    firstArgmax (allocOrd n m) Finset.univ
      ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi v)

/-- Payment rule `p^Δ` of Mechanism `Δ_n`. -/
noncomputable def pDelta {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (i : Fin n) : ℝ :=
  if kCount v ≤ 1 then
    let iStar := bestBidderDelta hn v
    if U (v iStar) ≤ 0 then 0
    else if i = iStar then
      ((bestBundle (v iStar)).card : ℝ) +
        gInv iStar (maxVal (Finset.univ.erase iStar) (erase_univ_nonempty hn iStar)
          (fun j => gScore j (U (v j))))
    else 0
  else
    HDelta v i - PhiWithout v i (fDelta hn v)

/-- Induced menu price `p_i^Δ(v_{-i}; S)` of Mechanism `Δ_n`. -/
noncomputable def menuDelta {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (i : Fin n)
    (S : Finset (Fin m)) : ℝ :=
  if S = ∅ then 0
  else if kOther v i = 0 then
    (S.card : ℝ) + gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
      (fun j => gScore j (U (v j))))
  else
    pDeltaII v i S

private lemma menuDelta_indep {n m : ℕ} (hn : 2 ≤ n) :
    MenuIndep (menuDelta (m := m) hn) := by
  intro v v' i S h
  unfold menuDelta
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [hS, ↓reduceIte]
    rw [kOther_congr h]
    split_ifs
    · congr 2
      exact maxVal_congr (fun j hj => by rw [h j (Finset.mem_erase.mp hj).1])
    · exact pDeltaII_congr h S

/-! ## Section 6: Proof of Theorem 1 (All 7 Parts for Mechanism `Δ_n`) -/

/-- Exact Taxation Principle characterization of `Δ_n` via `menuDelta`. -/
lemma delta_menu_rationalizes {n m : ℕ} (hn : 2 ≤ n) {v : Profile n m} (hv : ProfileVMon v)
    (i : Fin n) :
    menuDelta hn v i ∅ = 0 ∧
    (∀ S : Finset (Fin m), 0 ≤ menuDelta hn v i S) ∧
    pDelta hn v i = menuDelta hn v i ((fDelta hn v).bundle i) ∧
    (∀ S : Finset (Fin m),
      v i S - menuDelta hn v i S ≤ v i ((fDelta hn v).bundle i) - pDelta hn v i) := by
  have hmenu0 : menuDelta hn v i ∅ = 0 := by simp [menuDelta]
  have hmenu_nonneg : ∀ S : Finset (Fin m), 0 ≤ menuDelta hn v i S := by
    intro S
    unfold menuDelta
    by_cases hS : S = ∅
    · simp [hS]
    · simp only [hS, ↓reduceIte]
      split_ifs
      · have hM_nonneg : 0 ≤ maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v j))) := by
          rcases erase_univ_nonempty hn i with ⟨j, hj⟩
          have h0 : 0 ≤ gScore j (U (v j)) := by
            rw [← gScore_zero j]; exact gScore_mono j (U_nonneg (hv j))
          exact le_trans h0 (le_maxVal (hs := erase_univ_nonempty hn i)
            (score := fun r => gScore r (U (v r))) hj)
        have htau : 0 ≤ gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v j)))) := by
          rw [← gInv_zero i, gInv_le_iff]; exact hM_nonneg
        have hc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        linarith
      · have hc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        linarith [pDeltaII_ge_card (v := v) i hS]
  refine ⟨hmenu0, hmenu_nonneg, ?_⟩
  -- Split on `kOther v i = 0`, `kOther v i = 1`, `kOther v i >= 2`
  have hk_rel := kCount_eq_kOther_add v i
  by_cases hk0 : kOther v i = 0
  · -- Case 1: `k_{-i} = 0`, always Region I
    have hk1 : kCount v ≤ 1 := by split_ifs at hk_rel <;> omega
    set iStar := bestBidderDelta hn v
    set M_other := maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
      (fun j => gScore j (U (v j)))
    set tau := gInv i M_other
    have hgtau : gScore i tau = M_other := gScore_gInv i M_other
    have hmenu_ne : ∀ S : Finset (Fin m), S ≠ ∅ → menuDelta hn v i S = (S.card : ℝ) + tau :=
      fun S hS => by simp [menuDelta, hS, hk0, tau, M_other]
    have hiStar_ge : ∀ j : Fin n, gScore j (U (v j)) ≤ gScore iStar (U (v iStar)) :=
      bestBidderDelta_ge hn v
    by_cases hU0 : U (v iStar) ≤ 0
    · -- Everyone has `U = 0`, so `fDelta = emptyAlloc`, `pDelta = 0`
      have hf : (fDelta hn v).bundle i = ∅ := by simp [fDelta, hk1, iStar, hU0, emptyAlloc]
      have hp : pDelta hn v i = 0 := by simp [pDelta, hk1, iStar, hU0]
      refine ⟨by rw [hf, hp, hmenu0], fun S => ?_⟩
      rw [hf, hp, (hv i).1, sub_zero]
      by_cases hS : S = ∅
      · rw [hS, hmenu0, (hv i).1, sub_zero]
      · rw [hmenu_ne S hS]
        have hUi : U (v i) ≤ 0 := by
          have h1 : gScore i (U (v i)) ≤ gScore iStar (U (v iStar)) := hiStar_ge i
          have h2 : gScore iStar (U (v iStar)) ≤ 0 := by
            rw [← gScore_zero iStar]; exact gScore_mono iStar hU0
          have h3 : gScore i (U (v i)) ≤ gScore i 0 := by rw [gScore_zero]; linarith
          exact (gScore_le_iff i).mp h3
        have htau0 : 0 ≤ tau := by
          rw [← gInv_zero i, gInv_le_iff]
          rcases erase_univ_nonempty hn i with ⟨j, hj⟩
          exact le_trans (by rw [← gScore_zero j]; exact gScore_mono j (U_nonneg (hv j)))
            (le_maxVal (hs := erase_univ_nonempty hn i) (score := fun r => gScore r (U (v r))) hj)
        have hs : v i S - (S.card : ℝ) ≤ U (v i) := surplus_le_U (v i) S
        linarith
    · -- `U (v iStar) > 0`
      have hUpos : 0 < U (v iStar) := lt_of_not_ge hU0
      have hS_ne : bestBundle (v iStar) ≠ ∅ := bestBundle_ne_empty_of_U_pos (hv iStar) hUpos
      by_cases hi_eq : i = iStar
      · -- Bidder `i` wins `bestBundle (v i)` at price `|S^*| + tau`
        have hf : (fDelta hn v).bundle i = bestBundle (v i) := by
          unfold fDelta
          rw [if_pos hk1, if_neg hU0, hi_eq, singleAlloc_bundle_self]
        have hp : pDelta hn v i = ((bestBundle (v i)).card : ℝ) + tau := by
          unfold pDelta
          rw [if_pos hk1, if_neg hU0, if_pos hi_eq]
          simp only [tau, M_other, hi_eq, iStar]
        have hUi_ge_tau : tau ≤ U (v i) := by
          rw [← gScore_le_iff i, hgtau]
          exact maxVal_le (fun j _ => by rw [hi_eq]; exact hiStar_ge j)
        refine ⟨by rw [hf, hp, hmenu_ne _ (hi_eq ▸ hS_ne)], fun S => ?_⟩
        rw [hf, hp]
        by_cases hS : S = ∅
        · rw [hS, hmenu0, (hv i).1, sub_zero]
          have : v i (bestBundle (v i)) - ((bestBundle (v i)).card : ℝ) = U (v i) := rfl
          linarith
        · rw [hmenu_ne S hS]
          have hs : v i S - (S.card : ℝ) ≤ U (v i) := surplus_le_U (v i) S
          have : v i (bestBundle (v i)) - ((bestBundle (v i)).card : ℝ) = U (v i) := rfl
          linarith
      · -- Bidder `i ≠ iStar` loses, gets `∅`, pays `0`, and `U (v i) ≤ tau`
        have hf : (fDelta hn v).bundle i = ∅ := by
          unfold fDelta
          rw [if_pos hk1, if_neg hU0, singleAlloc_bundle_ne hi_eq]
        have hp : pDelta hn v i = 0 := by
          unfold pDelta
          rw [if_pos hk1, if_neg hU0, if_neg hi_eq]
        have hUi_le_tau : U (v i) ≤ tau := by
          rw [← gScore_le_iff i, hgtau]
          have hiStar_in : iStar ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hi_eq, Finset.mem_univ _⟩
          exact le_trans (hiStar_ge i)
            (le_maxVal (hs := erase_univ_nonempty hn i) (score := fun r => gScore r (U (v r))) hiStar_in)
        refine ⟨by rw [hf, hp, hmenu0], fun S => ?_⟩
        rw [hf, hp, (hv i).1, sub_zero]
        by_cases hS : S = ∅
        · rw [hS, hmenu0, (hv i).1, sub_zero]
        · rw [hmenu_ne S hS]
          have hs : v i S - (S.card : ℝ) ≤ U (v i) := surplus_le_U (v i) S
          linarith
  · -- Case 2 & 3: `k_{-i} >= 1`, menu is `pDeltaII`
    have hk_pos : 1 ≤ kOther v i := Nat.pos_of_ne_zero hk0
    have hmenu_eq : ∀ S : Finset (Fin m), menuDelta hn v i S = pDeltaII v i S := fun S => by
      by_cases hS : S = ∅
      · rw [hS, hmenu0, pDeltaII_empty]
      · simp [menuDelta, hS, hk0]
    by_cases hReg1 : kCount v ≤ 1
    · -- Must have `kOther v i = 1` and `U (v i) < 10`, so Region I gives `i` bundle `∅` and pay `0`
      have hUi_lt : U (v i) < 10 := by
        by_contra hge
        have h10 : 10 ≤ U (v i) := not_lt.mp hge
        simp only [h10, ↓reduceIte] at hk_rel
        omega
      rcases Finset.card_pos.mp hk_pos with ⟨j₀, hj₀⟩
      have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
      have hj₀_ge : 10 ≤ U (v j₀) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀).2).2
      set iStar := bestBidderDelta hn v
      have hiStar_ge : ∀ j : Fin n, gScore j (U (v j)) ≤ gScore iStar (U (v iStar)) :=
        bestBidderDelta_ge hn v
      have hgt10 : 10 ≤ gScore iStar (U (v iStar)) := by
        have h1 := hiStar_ge j₀
        rw [gScore_eq_id_of_ge_ten j₀ hj₀_ge] at h1
        linarith
      have hU_gt : ¬ U (v iStar) ≤ 0 := by
        intro h0
        have h1 : gScore iStar (U (v iStar)) ≤ 0 := by
          rw [← gScore_zero iStar]; exact gScore_mono iStar h0
        linarith
      have hi_ne_iStar : i ≠ iStar := by
        intro hEq
        have hlt := (gScore_lt_ten_iff i).mpr hUi_lt
        rw [← hEq] at hgt10
        linarith
      have hf : (fDelta hn v).bundle i = ∅ := by
        simp [fDelta, hReg1, iStar, hU_gt, singleAlloc, hi_ne_iStar]
      have hp : pDelta hn v i = 0 := by
        simp [pDelta, hReg1, iStar, hU_gt, hi_ne_iStar]
      refine ⟨by rw [hf, hp, hmenu0], fun S => ?_⟩
      rw [hf, hp, (hv i).1, sub_zero, hmenu_eq S]
      by_cases hS : S = ∅
      · rw [hS, pDeltaII_empty, (hv i).1, sub_zero]
      · have hp_ge := lemma1_pDeltaII_ge_card_add_ten hv hk_pos hS
        have hs : v i S - (S.card : ℝ) ≤ U (v i) := surplus_le_U (v i) S
        linarith
    · -- Region II (`kCount v >= 2`): standard VCG on `Phi`
      set a := fDelta hn v
      have ha_opt : ∀ b : Alloc n m, Phi v b ≤ Phi v a := by
        intro b
        have hdef : a = firstArgmax (allocOrd n m) Finset.univ ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi v) := by
          simp [a, fDelta, hReg1]
        rw [hdef]
        exact firstArgmax_ge (allocOrd n m) Finset.univ _ (Phi v) (Finset.mem_univ b)
      have hp_eq : pDelta hn v i = HDelta v i - PhiWithout v i a := by
        simp [pDelta, hReg1, a]
      have hmax_ai :
          maxVal (allocsWith i (a.bundle i)) (allocsWith_nonempty i (a.bundle i)) (PhiWithout v i) =
            PhiWithout v i a := by
        apply le_antisymm
        · apply maxVal_le
          intro b hb
          have hbi : b.bundle i = a.bundle i := (Finset.mem_filter.mp hb).2
          have hle := ha_opt b
          rw [Phi_eq_add_PhiWithout v i b, Phi_eq_add_PhiWithout v i a, hbi] at hle
          linarith
        · exact le_maxVal (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
      have hp_menu : pDelta hn v i = menuDelta hn v i (a.bundle i) := by
        rw [hp_eq, hmenu_eq (a.bundle i), pDeltaII, hmax_ai]
      refine ⟨hp_menu, fun S => ?_⟩
      rw [hmenu_eq S, hp_eq]
      rcases exists_eq_maxVal (allocsWith i S) (allocsWith_nonempty i S) (PhiWithout v i) with
        ⟨b, hb_mem, hb_eq⟩
      have hbi : b.bundle i = S := (Finset.mem_filter.mp hb_mem).2
      have hle := ha_opt b
      rw [Phi_eq_add_PhiWithout v i b, Phi_eq_add_PhiWithout v i a, hbi] at hle
      unfold pDeltaII
      rw [← hb_eq]
      linarith

/-- **Theorem 1(1):** Mechanism `Δ_n` satisfies exact DSIC, IR, NPT, and zero payment for `∅`. -/
theorem theorem1_part1_dsic_ir_npt {n m : ℕ} (hn : 2 ≤ n) :
    IsDSIC Alloc.bundle (fDelta (m := m) hn) (pDelta hn) ∧
    IsIR Alloc.bundle (fDelta (m := m) hn) (pDelta hn) ∧
    IsNPT (pDelta (m := m) hn) ∧
    ZeroEmptyPay Alloc.bundle (fDelta (m := m) hn) (pDelta hn) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv i v' hv'
    have h1 := delta_menu_rationalizes hn hv i
    have h2 := delta_menu_rationalizes hn (hv.update i hv') i
    have hindep : menuDelta hn (Function.update v i v') i ((fDelta hn (Function.update v i v')).bundle i) =
        menuDelta hn v i ((fDelta hn (Function.update v i v')).bundle i) :=
      menuDelta_indep hn _ _ i _ (fun j hj => by simp [hj])
    rw [h2.2.2.1, hindep]
    exact h1.2.2.2 ((fDelta hn (Function.update v i v')).bundle i)
  · intro v hv i
    have h1 := delta_menu_rationalizes hn hv i
    have h0 := h1.2.2.2 ∅
    rw [h1.1, (hv i).1, sub_zero] at h0
    exact h0
  · intro v hv i
    have h1 := delta_menu_rationalizes hn hv i
    rw [h1.2.2.1]
    exact h1.2.1 _
  · intro v hv i hempty
    have h1 := delta_menu_rationalizes hn hv i
    rw [h1.2.2.1, hempty, h1.1]

/-- **Theorem 1(2):** Mechanism `Δ_n` is strongly onto `Alloc n m` on `int(V_mon)^n`. -/
theorem theorem1_part2_strongly_onto {n m : ℕ} (hn : 2 ≤ n) :
    StronglyOntoInt (fDelta (m := m) hn) := by
  intro a
  by_cases hr0 : act a = 0
  · -- `a = emptyAlloc`
    have ha_eq : a = emptyAlloc n m := by
      apply Alloc.ext; funext i
      by_contra hi
      have hpos : 0 < act a := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
    let v₀ : Profile n m := fun _ => addVal (fun _ => (1 / 2 : ℝ))
    refine ⟨v₀, 1 / 8, by norm_num, fun _ => intVMon_addVal (fun _ => by norm_num),
      fun v hv hball => ?_⟩
    have hv_int : ProfileIntVMon v := fun i =>
      intVMon_of_near_addVal (cmin := 1 / 2) (fun _ => le_rfl) (by norm_num) (hv i) (hball i)
    have hU0 : ∀ i : Fin n, U (v i) = 0 := by
      intro i
      apply le_antisymm _ (U_nonneg (hv i))
      by_cases hS : bestBundle (v i) = ∅
      · unfold U; rw [hS]; simp [surplus, (hv i).1]
      · have hcard : (1 : ℝ) ≤ ((bestBundle (v i)).card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
        have hlt := (abs_sub_lt_iff.mp (hball i (bestBundle (v i)))).1
        have hadd : addVal (fun _ : Fin m => (1 / 2 : ℝ)) (bestBundle (v i)) =
            (1 / 2 : ℝ) * ((bestBundle (v i)).card : ℝ) := by
          simp [addVal, mul_comm]
        unfold U surplus
        linarith
    have hk0 : kCount v = 0 := by
      rw [kCount, highSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; rw [hU0 i]; norm_num
    refine ⟨hv_int, ?_⟩
    rw [ha_eq]; unfold fDelta
    simp [hk0, hU0]
  · by_cases hr1 : act a = 1
    · -- Unique active bidder `i₀`
      rcases Finset.card_eq_one.mp hr1 with ⟨i₀, hi₀set⟩
      have hi₀_mem : i₀ ∈ actSet a := by rw [hi₀set]; exact Finset.mem_singleton_self i₀
      have hi₀_ne : a.bundle i₀ ≠ ∅ := (Finset.mem_filter.mp hi₀_mem).2
      have ha_eq : a = singleAlloc i₀ (a.bundle i₀) := by
        apply Alloc.ext; funext j
        by_cases hj : j = i₀
        · subst hj; exact (singleAlloc_bundle_self j _).symm
        · rw [singleAlloc_bundle_ne hj]
          by_contra hjne
          have hmem : j ∈ actSet a := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
          rw [hi₀set, Finset.mem_singleton] at hmem
          exact hj hmem
      let c : Fin n → Fin m → ℝ := fun i t =>
        if i = i₀ then (if t ∈ a.bundle i₀ then 5 else 1 / 2) else 1 / 2
      let v₀ : Profile n m := fun i => addVal (c i)
      have hc_min : ∀ i t, (1 / 2 : ℝ) ≤ c i t := fun i t => by
        dsimp [c]; split_ifs <;> norm_num
      refine ⟨v₀, 1 / 8, by norm_num,
        fun i => intVMon_addVal (fun t => lt_of_lt_of_le (by norm_num) (hc_min i t)),
        fun v hv hball => ?_⟩
      have hv_int : ProfileIntVMon v := fun i =>
        intVMon_of_near_addVal (cmin := 1 / 2) (hc_min i) (by norm_num) (hv i) (hball i)
      have hU_other : ∀ j : Fin n, j ≠ i₀ → U (v j) = 0 := by
        intro j hji
        apply le_antisymm _ (U_nonneg (hv j))
        by_cases hS : bestBundle (v j) = ∅
        · unfold U; rw [hS]; simp [surplus, (hv j).1]
        · have hcard : (1 : ℝ) ≤ ((bestBundle (v j)).card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
          have hlt := (abs_sub_lt_iff.mp (hball j (bestBundle (v j)))).1
          have hadd : v₀ j (bestBundle (v j)) = (1 / 2 : ℝ) * ((bestBundle (v j)).card : ℝ) := by
            simp [v₀, addVal, c, hji, mul_comm]
          unfold U surplus
          linarith
      have hk1 : kCount v ≤ 1 := by
        have hsub : highSet v ⊆ {i₀} := by
          intro j hj
          rw [Finset.mem_singleton]
          by_contra hji
          have h10 : 10 ≤ U (v j) := (Finset.mem_filter.mp hj).2
          rw [hU_other j hji] at h10; linarith
        exact le_trans (Finset.card_le_card hsub) (by simp)
      -- Show `bestBundle (v i₀) = a.bundle i₀` and `U (v i₀) > 0`
      have hsurp_v0 : ∀ S : Finset (Fin m),
          surplus (v₀ i₀) (a.bundle i₀) - surplus (v₀ i₀) S =
            4 * (((a.bundle i₀) \ S).card : ℝ) + (1 / 2 : ℝ) * ((S \ (a.bundle i₀)).card : ℝ) := by
        intro S
        have hA : surplus (v₀ i₀) (a.bundle i₀) = 4 * ((a.bundle i₀).card : ℝ) := by
          unfold surplus v₀ addVal
          have hsum : ∑ t ∈ a.bundle i₀, c i₀ t = ∑ _t ∈ a.bundle i₀, (5 : ℝ) :=
            Finset.sum_congr rfl (fun t ht => by simp [c, ht])
          rw [hsum, Finset.sum_const, nsmul_eq_mul]; ring
        have hS_split : S = (S ∩ a.bundle i₀) ∪ (S \ a.bundle i₀) :=
          (finset_inter_union_sdiff S (a.bundle i₀)).symm
        have hS_disj : Disjoint (S ∩ a.bundle i₀) (S \ a.bundle i₀) :=
          finset_disjoint_inter_sdiff S (a.bundle i₀)
        have hS_surp : surplus (v₀ i₀) S =
            4 * ((S ∩ a.bundle i₀).card : ℝ) - (1 / 2 : ℝ) * ((S \ a.bundle i₀).card : ℝ) := by
          unfold surplus v₀ addVal
          conv_lhs => rw [hS_split]
          rw [Finset.sum_union hS_disj, Finset.card_union_of_disjoint hS_disj, Nat.cast_add]
          have h1 : ∑ t ∈ S ∩ a.bundle i₀, c i₀ t = ∑ _t ∈ S ∩ a.bundle i₀, (5 : ℝ) :=
            Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_inter.mp ht).2])
          have h2 : ∑ t ∈ S \ a.bundle i₀, c i₀ t = ∑ _t ∈ S \ a.bundle i₀, (1 / 2 : ℝ) :=
            Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_sdiff.mp ht).2])
          rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
        have hA_card : ((a.bundle i₀).card : ℝ) =
            ((S ∩ a.bundle i₀).card : ℝ) + (((a.bundle i₀) \ S).card : ℝ) := by
          have h := Finset.card_inter_add_card_sdiff (a.bundle i₀) S
          rw [Finset.inter_comm] at h
          exact_mod_cast h.symm
        rw [hA, hS_surp, hA_card]; ring
      have hbest : bestBundle (v i₀) = a.bundle i₀ := by
        apply firstArgmax_eq_of_strict (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus (v i₀))
          (Finset.mem_univ _)
        intro S _ hSne
        have hgap : (1 / 2 : ℝ) ≤ surplus (v₀ i₀) (a.bundle i₀) - surplus (v₀ i₀) S := by
          rw [hsurp_v0 S]
          by_cases h1 : ((a.bundle i₀) \ S).Nonempty
          · have h1c : (1 : ℝ) ≤ (((a.bundle i₀) \ S).card : ℝ) :=
              by exact_mod_cast (Finset.card_pos.mpr h1)
            have h2c : (0 : ℝ) ≤ ((S \ (a.bundle i₀)).card : ℝ) := Nat.cast_nonneg _
            linarith
          · have hsub : a.bundle i₀ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
              (Finset.not_nonempty_iff_eq_empty.mp h1)
            have h2 : (S \ a.bundle i₀).Nonempty := by
              by_contra hE
              have hsub2 : S ⊆ a.bundle i₀ := Finset.sdiff_eq_empty_iff_subset.mp
                (Finset.not_nonempty_iff_eq_empty.mp hE)
              exact hSne (Finset.Subset.antisymm hsub2 hsub)
            have h2c : (1 : ℝ) ≤ ((S \ (a.bundle i₀)).card : ℝ) :=
              by exact_mod_cast (Finset.card_pos.mpr h2)
            have h1c : (0 : ℝ) ≤ (((a.bundle i₀) \ S).card : ℝ) := Nat.cast_nonneg _
            linarith
        have hA_lt := (abs_sub_lt_iff.mp (hball i₀ (a.bundle i₀))).2
        have hS_lt := (abs_sub_lt_iff.mp (hball i₀ S)).1
        unfold surplus at hgap ⊢
        linarith
      have hU_i0_pos : 0 < U (v i₀) := by
        have hA_card : (1 : ℝ) ≤ ((a.bundle i₀).card : ℝ) :=
          by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi₀_ne))
        have h0 := hsurp_v0 ∅
        simp only [Finset.sdiff_empty, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero,
          mul_zero, add_zero] at h0
        have hsurp0 : surplus (v₀ i₀) ∅ = 0 := by simp [surplus, v₀, addVal]
        have hA_lt := (abs_sub_lt_iff.mp (hball i₀ (a.bundle i₀))).2
        unfold U; rw [hbest]; unfold surplus at h0 hsurp0 ⊢
        linarith
      have hwin : bestBidderDelta hn v = i₀ := by
        haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
          (fun j => gScore j (U (v j))) (Finset.mem_univ i₀)
        intro j _ hji
        rw [hU_other j hji, gScore_zero]
        exact (gScore_pos_iff i₀).mpr hU_i0_pos
      refine ⟨hv_int, ?_⟩
      rw [ha_eq]
      unfold fDelta
      simp only [hk1, ↓reduceIte, hwin, not_le.mpr hU_i0_pos, hbest]
    · -- `act a >= 2`: Region II strict unique maximizer
      have hr2 : 2 ≤ act a := by omega
      let M0 : ℝ := 100 * (n : ℝ)
      let c : Fin n → Fin m → ℝ := fun i t => if t ∈ a.bundle i then M0 else 1 / 4
      let v₀ : Profile n m := fun i => addVal (c i)
      let ε : ℝ := 1 / (8 * (n : ℝ))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hε_pos : 0 < ε := by unfold ε; positivity
      have hc_min : ∀ i t, (1 / 4 : ℝ) ≤ c i t := fun i t => by
        dsimp [c]
        split_ifs
        · dsimp [M0]; linarith
        · norm_num
      have h2ε : 2 * ε < 1 / 4 := by
        unfold ε
        rw [div_eq_mul_inv]
        have : 8 * (n : ℝ) ≥ 16 := by linarith
        have hinv : (8 * (n : ℝ))⁻¹ ≤ 1 / 16 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        linarith
      refine ⟨v₀, ε, hε_pos,
        fun i => intVMon_addVal (fun t => lt_of_lt_of_le (by norm_num) (hc_min i t)),
        fun v hv hball => ?_⟩
      have hv_int : ProfileIntVMon v := fun i =>
        intVMon_of_near_addVal (cmin := 1 / 4) (hc_min i) h2ε (hv i) (hball i)
      -- Every active bidder of `a` has `U (v i) >= 10`
      have hact_high : actSet a ⊆ highSet v := by
        intro i hi
        have hine : a.bundle i ≠ ∅ := (Finset.mem_filter.mp hi).2
        have hcard : (1 : ℝ) ≤ ((a.bundle i).card : ℝ) :=
          by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hine))
        have hA : surplus (v₀ i) (a.bundle i) = (M0 - 1) * ((a.bundle i).card : ℝ) := by
          unfold surplus v₀ addVal
          have hsum : ∑ t ∈ a.bundle i, c i t = ∑ _t ∈ a.bundle i, M0 :=
            Finset.sum_congr rfl (fun t ht => by simp [c, ht])
          rw [hsum, Finset.sum_const, nsmul_eq_mul]; ring
        have hlt := (abs_sub_lt_iff.mp (hball i (a.bundle i))).2
        have hle := surplus_le_U (v i) (a.bundle i)
        have hM0 : 200 ≤ M0 := by dsimp [M0]; linarith
        have hge10 : 10 ≤ U (v i) := by
          unfold surplus at hA hle
          nlinarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge10⟩
      have hk2 : 2 ≤ kCount v := le_trans hr2 (Finset.card_le_card hact_high)
      -- Surplus difference formula for `v₀`
      have hsurp_diff : ∀ i : Fin n, ∀ S : Finset (Fin m),
          surplus (v₀ i) (a.bundle i) - surplus (v₀ i) S =
            (M0 - 1) * (((a.bundle i) \ S).card : ℝ) +
              (3 / 4 : ℝ) * ((S \ (a.bundle i)).card : ℝ) := by
        intro i S
        have hA : surplus (v₀ i) (a.bundle i) = (M0 - 1) * ((a.bundle i).card : ℝ) := by
          unfold surplus v₀ addVal
          have hsum : ∑ t ∈ a.bundle i, c i t = ∑ _t ∈ a.bundle i, M0 :=
            Finset.sum_congr rfl (fun t ht => by simp [c, ht])
          rw [hsum, Finset.sum_const, nsmul_eq_mul]; ring
        have hS_split : S = (S ∩ a.bundle i) ∪ (S \ a.bundle i) :=
          (finset_inter_union_sdiff S (a.bundle i)).symm
        have hS_disj : Disjoint (S ∩ a.bundle i) (S \ a.bundle i) :=
          finset_disjoint_inter_sdiff S (a.bundle i)
        have hS_surp : surplus (v₀ i) S =
            (M0 - 1) * ((S ∩ a.bundle i).card : ℝ) - (3 / 4 : ℝ) * ((S \ a.bundle i).card : ℝ) := by
          unfold surplus v₀ addVal
          conv_lhs => rw [hS_split]
          rw [Finset.sum_union hS_disj, Finset.card_union_of_disjoint hS_disj, Nat.cast_add]
          have h1 : ∑ t ∈ S ∩ a.bundle i, c i t = ∑ _t ∈ S ∩ a.bundle i, M0 :=
            Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_inter.mp ht).2])
          have h2 : ∑ t ∈ S \ a.bundle i, c i t = ∑ _t ∈ S \ a.bundle i, (1 / 4 : ℝ) :=
            Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_sdiff.mp ht).2])
          rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
        have hA_card : ((a.bundle i).card : ℝ) =
            ((S ∩ a.bundle i).card : ℝ) + (((a.bundle i) \ S).card : ℝ) := by
          have h := Finset.card_inter_add_card_sdiff (a.bundle i) S
          rw [Finset.inter_comm] at h
          exact_mod_cast h.symm
        rw [hA, hS_surp, hA_card]; ring
      -- Gap `Phi v₀ a - Phi v₀ b >= 3/4` for all `b ≠ a`
      have hgap : ∀ b : Alloc n m, b ≠ a → (3 / 4 : ℝ) ≤ Phi v₀ a - Phi v₀ b := by
        intro b hba
        let d := (actSet a \ actSet b).card
        have hd_le : d ≤ act a := Finset.card_le_card Finset.sdiff_subset
        have hact_b : act a - d ≤ act b := by
          have h1 : (actSet a ∩ actSet b).card + d = act a :=
            Finset.card_inter_add_card_sdiff (actSet a) (actSet b)
          have h2 : (actSet a ∩ actSet b).card ≤ act b :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        have hpen_diff : pen (act a) - pen (act b) ≤ 10 * (n : ℝ) * (d : ℝ) := by
          have h1 : pen (act a) - pen (act b) ≤ pen (act a) - pen (act a - d) := by
            linarith [pen_mono hact_b]
          have h2 := pen_sub_le (act a) d hd_le
          have hrn : (act a : ℝ) ≤ (n : ℝ) := by
            have : act a ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            simpa using (Nat.cast_le (α := ℝ)).mpr this
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith
        have hsum_eq :
            (∑ i : Fin n, surplus (v₀ i) (a.bundle i)) -
              (∑ i : Fin n, surplus (v₀ i) (b.bundle i)) =
            ∑ i : Fin n, ((M0 - 1) * (((a.bundle i) \ (b.bundle i)).card : ℝ) +
              (3 / 4 : ℝ) * (((b.bundle i) \ (a.bundle i)).card : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun i _ => hsurp_diff i (b.bundle i))
        have hPhi_eq : Phi v₀ a - Phi v₀ b =
            (∑ i : Fin n, ((M0 - 1) * (((a.bundle i) \ (b.bundle i)).card : ℝ) +
              (3 / 4 : ℝ) * (((b.bundle i) \ (a.bundle i)).card : ℝ))) -
            (pen (act a) - pen (act b)) := by
          unfold Phi; linarith
        rw [hPhi_eq]
        by_cases hd0 : d = 0
        · have hd0' : (d : ℝ) = 0 := by exact_mod_cast hd0
          have hpen0 : pen (act a) - pen (act b) ≤ 0 := by rw [hd0', mul_zero] at hpen_diff; exact hpen_diff
          -- Pick `i₀` with `b.bundle i₀ ≠ a.bundle i₀`
          have hex : ∃ i₀ : Fin n, b.bundle i₀ ≠ a.bundle i₀ := by
            by_contra hall; push Not at hall
            exact hba (Alloc.ext (funext hall))
          rcases hex with ⟨i₀, hi₀⟩
          have hterm_nonneg : ∀ i : Fin n,
              0 ≤ (M0 - 1) * (((a.bundle i) \ (b.bundle i)).card : ℝ) +
                (3 / 4 : ℝ) * (((b.bundle i) \ (a.bundle i)).card : ℝ) := fun i => by
            have hM1 : 0 ≤ M0 - 1 := by dsimp [M0]; linarith
            positivity
          have hterm_i0 : (3 / 4 : ℝ) ≤
              (M0 - 1) * (((a.bundle i₀) \ (b.bundle i₀)).card : ℝ) +
                (3 / 4 : ℝ) * (((b.bundle i₀) \ (a.bundle i₀)).card : ℝ) := by
            have hM1 : 199 ≤ M0 - 1 := by dsimp [M0]; linarith
            by_cases h1 : ((a.bundle i₀) \ (b.bundle i₀)).Nonempty
            · have hc1 : (1 : ℝ) ≤ (((a.bundle i₀) \ (b.bundle i₀)).card : ℝ) :=
                by exact_mod_cast (Finset.card_pos.mpr h1)
              have hc2 : (0 : ℝ) ≤ (((b.bundle i₀) \ (a.bundle i₀)).card : ℝ) := Nat.cast_nonneg _
              nlinarith
            · have hsub : a.bundle i₀ ⊆ b.bundle i₀ :=
                Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h1)
              have h2 : ((b.bundle i₀) \ (a.bundle i₀)).Nonempty := by
                by_contra hE
                exact hi₀ (Finset.Subset.antisymm
                  (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hE)) hsub)
              have hc2 : (1 : ℝ) ≤ (((b.bundle i₀) \ (a.bundle i₀)).card : ℝ) :=
                by exact_mod_cast (Finset.card_pos.mpr h2)
              have hc1 : (0 : ℝ) ≤ (((a.bundle i₀) \ (b.bundle i₀)).card : ℝ) := Nat.cast_nonneg _
              nlinarith
          have hle := Finset.single_le_sum (fun i _ => hterm_nonneg i) (Finset.mem_univ i₀)
          linarith
        · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
          have hsum_ge : (M0 - 1) * (d : ℝ) ≤
              ∑ i : Fin n, ((M0 - 1) * (((a.bundle i) \ (b.bundle i)).card : ℝ) +
                (3 / 4 : ℝ) * (((b.bundle i) \ (a.bundle i)).card : ℝ)) := by
            have hsub : actSet a \ actSet b ⊆ Finset.univ := Finset.subset_univ _
            have hnonneg : ∀ i : Fin n,
                0 ≤ (M0 - 1) * (((a.bundle i) \ (b.bundle i)).card : ℝ) +
                  (3 / 4 : ℝ) * (((b.bundle i) \ (a.bundle i)).card : ℝ) := fun i => by
              have hM1 : 0 ≤ M0 - 1 := by dsimp [M0]; linarith
              positivity
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnonneg i)
            have h2 : ∑ _i ∈ actSet a \ actSet b, (M0 - 1) ≤
                ∑ i ∈ actSet a \ actSet b,
                  ((M0 - 1) * (((a.bundle i) \ (b.bundle i)).card : ℝ) +
                    (3 / 4 : ℝ) * (((b.bundle i) \ (a.bundle i)).card : ℝ)) := by
              apply Finset.sum_le_sum
              intro i hi
              rcases Finset.mem_sdiff.mp hi with ⟨hia, hib⟩
              have ha_ne : a.bundle i ≠ ∅ := (Finset.mem_filter.mp hia).2
              have hb_eq : b.bundle i = ∅ := by
                by_contra hne
                exact hib (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
              rw [hb_eq, Finset.sdiff_empty, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero,
                mul_zero, add_zero]
              have hc : (1 : ℝ) ≤ ((a.bundle i).card : ℝ) :=
                by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ha_ne))
              have hM1 : 0 ≤ M0 - 1 := by dsimp [M0]; linarith
              nlinarith
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h2
            exact le_trans h2 h1
          have hM0_def : M0 = 100 * (n : ℝ) := rfl
          nlinarith
      -- Perturbation bound `|Phi v x - Phi v₀ x| <= n * ε = 1 / 8`
      have hpert : ∀ x : Alloc n m, |Phi v x - Phi v₀ x| ≤ 1 / 8 := by
        intro x
        have heq : Phi v x - Phi v₀ x = ∑ i : Fin n, (v i (x.bundle i) - v₀ i (x.bundle i)) := by
          unfold Phi surplus
          have h1 : (∑ i : Fin n, (v i (x.bundle i) - (x.bundle i).card)) -
              (∑ i : Fin n, (v₀ i (x.bundle i) - (x.bundle i).card)) =
              ∑ i : Fin n, (v i (x.bundle i) - v₀ i (x.bundle i)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
          linarith
        rw [heq]
        have h1 : |∑ i : Fin n, (v i (x.bundle i) - v₀ i (x.bundle i))| ≤
            ∑ i : Fin n, |v i (x.bundle i) - v₀ i (x.bundle i)| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ i : Fin n, |v i (x.bundle i) - v₀ i (x.bundle i)| ≤ ∑ _i : Fin n, ε :=
          Finset.sum_le_sum (fun i _ => le_of_lt (hball i (x.bundle i)))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hcalc : (n : ℝ) * ε = 1 / 8 := by unfold ε; field_simp
        linarith
      refine ⟨hv_int, ?_⟩
      have hnot1 : ¬ kCount v ≤ 1 := by omega
      unfold fDelta
      simp only [hnot1, ↓reduceIte]
      apply firstArgmax_eq_of_strict (allocOrd n m) Finset.univ _ (Phi v) (Finset.mem_univ a)
      intro b _ hba
      have hg := hgap b hba
      have hpa := (abs_sub_le_iff.mp (hpert a)).2
      have hpb := (abs_sub_le_iff.mp (hpert b)).1
      linarith

/-- **Theorem 1(3):** Mechanism `Δ_n` satisfies exact Allocation Non-Bossiness on `V_mon^n`. -/
theorem theorem1_part3_anb {n m : ℕ} (hn : 2 ≤ n) :
    IsANB Alloc.bundle (fDelta (m := m) hn) := by
  intro v hv i v' hv' hsame
  let v2 := Function.update v i v'
  have hv2 : ProfileVMon v2 := hv.update i hv'
  have hother_eq : ∀ j : Fin n, j ≠ i → v j = v2 j := fun j hj => by simp [v2, hj]
  have hk_eq : kOther v i = kOther v2 i := kOther_congr hother_eq
  -- Helper for Region II lexicographic separability
  have hReg2_same : ¬ kCount v ≤ 1 → ¬ kCount v2 ≤ 1 → fDelta hn v = fDelta hn v2 := by
    intro hR1 hR2
    set a := fDelta hn v
    set b := fDelta hn v2
    have ha_def : a = firstArgmax (allocOrd n m) Finset.univ ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi v) := by
      simp [a, fDelta, hR1]
    have hb_def : b = firstArgmax (allocOrd n m) Finset.univ ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi v2) := by
      simp [b, fDelta, hR2]
    have ha_ge : ∀ x : Alloc n m, Phi v x ≤ Phi v a := fun x => by
      rw [ha_def]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ x)
    have hb_ge : ∀ x : Alloc n m, Phi v2 x ≤ Phi v2 b := fun x => by
      rw [hb_def]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ x)
    have hPhi_eq_a : PhiWithout v i a = PhiWithout v2 i a := PhiWithout_congr hother_eq a
    have hPhi_eq_b : PhiWithout v i b = PhiWithout v2 i b := PhiWithout_congr hother_eq b
    have h1 : PhiWithout v i b ≤ PhiWithout v i a := by
      have h := ha_ge b
      rw [Phi_eq_add_PhiWithout v i b, Phi_eq_add_PhiWithout v i a, ← hsame] at h
      linarith
    have h2 : PhiWithout v2 i a ≤ PhiWithout v2 i b := by
      have h := hb_ge a
      rw [Phi_eq_add_PhiWithout v2 i a, Phi_eq_add_PhiWithout v2 i b, hsame] at h
      linarith
    have hEq_wo : PhiWithout v i a = PhiWithout v i b := by linarith
    by_contra hne
    have hEq_v : Phi v b = Phi v a := by
      rw [Phi_eq_add_PhiWithout v i b, Phi_eq_add_PhiWithout v i a, ← hsame, hEq_wo]
    have hEq_v2 : Phi v2 a = Phi v2 b := by
      rw [Phi_eq_add_PhiWithout v2 i a, Phi_eq_add_PhiWithout v2 i b, hsame, ← hPhi_eq_a, ← hPhi_eq_b, hEq_wo]
    have hab : (allocOrd n m).lt a b := by
      rw [ha_def]
      exact firstArgmax_lt (allocOrd n m) Finset.univ _ (Phi v) (Finset.mem_univ b)
        (by rw [← ha_def]; exact hEq_v) (by rw [← ha_def]; exact Ne.symm hne)
    have hba : (allocOrd n m).lt b a := by
      rw [hb_def]
      exact firstArgmax_lt (allocOrd n m) Finset.univ _ (Phi v2) (Finset.mem_univ a)
        (by rw [← hb_def]; exact hEq_v2) (by rw [← hb_def]; exact hne)
    exact (allocOrd n m).irrefl a ((allocOrd n m).trans hab hba)
  by_cases hk0 : kOther v i = 0
  · -- Case 1: `k_{-i} = 0`, both in Region I
    have hk0' : kOther v2 i = 0 := hk_eq ▸ hk0
    have hR1 : kCount v ≤ 1 := by
      have := kCount_eq_kOther_add v i; rw [hk0] at this; split_ifs at this <;> omega
    have hR2 : kCount v2 ≤ 1 := by
      have := kCount_eq_kOther_add v2 i; rw [hk0'] at this; split_ifs at this <;> omega
    by_cases hS : (fDelta hn v).bundle i = ∅
    · -- Neither profile allocates to `i`, so both pick the same winner from `univ.erase i`
      have hS2 : (fDelta hn v2).bundle i = ∅ := hsame ▸ hS
      have hreg_nonwin : ∀ (u : Profile n m), ProfileVMon u → kCount u ≤ 1 →
          (fDelta hn u).bundle i = ∅ →
          (∀ j : Fin n, j ≠ i → U (u j) = 0) ∧ fDelta hn u = emptyAlloc n m ∨
          ∃ jStar : Fin n, jStar ≠ i ∧ 0 < U (u jStar) ∧
            (∀ j : Fin n, j ≠ i → gScore j (U (u j)) ≤ gScore jStar (U (u jStar))) ∧
            (∀ j : Fin n, j ≠ i → gScore j (U (u j)) = gScore jStar (U (u jStar)) →
              j ≠ jStar → j < jStar) ∧
            fDelta hn u = singleAlloc jStar (bestBundle (u jStar)) := by
        intro u hu hRu hu_empty
        set iStar := bestBidderDelta hn u
        by_cases hU0 : U (u iStar) ≤ 0
        · left
          refine ⟨fun j _ => ?_, by simp [fDelta, hRu, iStar, hU0]⟩
          apply le_antisymm _ (U_nonneg (hu j))
          have h1 := bestBidderDelta_ge hn u j
          have h2 : gScore iStar (U (u iStar)) ≤ 0 := by
            rw [← gScore_zero iStar]; exact gScore_mono iStar hU0
          exact (gScore_le_iff j).mp (by rw [gScore_zero]; linarith)
        · right
          have hUpos : 0 < U (u iStar) := lt_of_not_ge hU0
          have hne_i : iStar ≠ i := by
            intro hEq
            have hf : (fDelta hn u).bundle i = bestBundle (u iStar) := by
              unfold fDelta
              rw [if_pos hRu, if_neg hU0, ← hEq, singleAlloc_bundle_self]
            exact bestBundle_ne_empty_of_U_pos (hu iStar) hUpos (hf ▸ hu_empty)
          refine ⟨iStar, hne_i, hUpos,
            fun j _ => bestBidderDelta_ge hn u j,
            fun j _ hEq hjne => bestBidderDelta_lt hn u hEq hjne,
            by simp [fDelta, hRu, iStar, hU0]⟩
      rcases hreg_nonwin v hv hR1 hS with ⟨hzero1, hf1⟩ | ⟨j1, hj1i, hj1pos, hj1ge, hj1lt, hf1⟩
      · rcases hreg_nonwin v2 hv2 hR2 hS2 with ⟨_, hf2⟩ | ⟨j2, hj2i, hj2pos, _, _, _⟩
        · rw [hf1, hf2]
        · rw [← hother_eq j2 hj2i] at hj2pos
          linarith [hzero1 j2 hj2i]
      · rcases hreg_nonwin v2 hv2 hR2 hS2 with ⟨hzero2, _⟩ | ⟨j2, hj2i, hj2pos, hj2ge, hj2lt, hf2⟩
        · have h0 := hzero2 j1 hj1i
          rw [← hother_eq j1 hj1i] at h0; linarith
        · have hj12 : j1 = j2 := by
            by_contra hne
            have hle1 : gScore j2 (U (v j2)) ≤ gScore j1 (U (v j1)) := hj1ge j2 hj2i
            have hle2 : gScore j1 (U (v j1)) ≤ gScore j2 (U (v j2)) := by
              rw [hother_eq j1 hj1i, hother_eq j2 hj2i]; exact hj2ge j1 hj1i
            have hEq : gScore j2 (U (v j2)) = gScore j1 (U (v j1)) := le_antisymm hle1 hle2
            have hlt1 : j2 < j1 := hj1lt j2 hj2i hEq (Ne.symm hne)
            have hlt2 : j1 < j2 := by
              apply hj2lt j1 hj1i
              · rw [← hother_eq j1 hj1i, ← hother_eq j2 hj2i]; exact hEq.symm
              · exact hne
            exact lt_asymm hlt1 hlt2
          subst hj12
          rw [hf1, hf2, hother_eq j1 hj1i]
    · -- Bidder `i` wins a nonempty bundle `S` in both Region I profiles
      have hS2 : (fDelta hn v2).bundle i ≠ ∅ := hsame ▸ hS
      have hreg_win : ∀ (u : Profile n m), kCount u ≤ 1 → (fDelta hn u).bundle i ≠ ∅ →
          fDelta hn u = singleAlloc i ((fDelta hn u).bundle i) := by
        intro u hRu hne
        unfold fDelta at hne ⊢
        simp only [hRu, ↓reduceIte] at hne ⊢
        split_ifs at hne ⊢ with hU0
        · simp [emptyAlloc] at hne
        · by_cases hi : i = bestBidderDelta hn u
          · subst hi; simp [singleAlloc]
          · simp [singleAlloc, hi] at hne
      rw [hreg_win v hR1 hS, hreg_win v2 hR2 hS2, hsame]
  · -- `k_{-i} >= 1`
    by_cases hk1 : kOther v i = 1
    · -- Case 2: `k_{-i} = 1`
      have hk1' : kOther v2 i = 1 := hk_eq ▸ hk1
      rcases Finset.card_eq_one.mp hk1 with ⟨j₀, hj₀_eq⟩
      have hj₀_mem : j₀ ∈ (highSet v).erase i := by rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
      have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀_mem).1
      have hj₀_eq2 : (highSet v2).erase i = {j₀} := by
        have : (highSet v).erase i = (highSet v2).erase i := by
          ext j; simp only [Finset.mem_erase, highSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [← hother_eq j hji]; exact hj⟩
          · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [hother_eq j hji]; exact hj⟩
        rw [← this, hj₀_eq]
      by_cases hS : (fDelta hn v).bundle i = ∅
      · -- Both profiles give `i` bundle `∅`; show BOTH output `singleAlloc j₀ (bestBundle (v j₀))`!
        have hS2 : (fDelta hn v2).bundle i = ∅ := hsame ▸ hS
        have hchar : ∀ (u : Profile n m), ProfileVMon u →
            (highSet u).erase i = {j₀} → (fDelta hn u).bundle i = ∅ →
            fDelta hn u = singleAlloc j₀ (bestBundle (u j₀)) := by
          intro u hu hset hu_empty
          have hL := lemma1_kOther_one_H hu hj₀i hset
          have hj₀_ge : 10 ≤ U (u j₀) := hL.1
          have hT_ne : bestBundle (u j₀) ≠ ∅ :=
            bestBundle_ne_empty_of_U_pos (hu j₀) (by linarith)
          by_cases hRu : kCount u ≤ 1
          · -- Region I: `j₀` uniquely has `U >= 10` (since `kCount u <= 1` and `j₀` has `U >= 10`)
            have hother_lt : ∀ r : Fin n, r ≠ j₀ → U (u r) < 10 := by
              intro r hrj
              by_contra hge
              have hmem1 : j₀ ∈ highSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ge⟩
              have hmem2 : r ∈ highSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_lt.mp hge⟩
              have hcard2 : 2 ≤ kCount u := by
                have hsub : ({j₀, r} : Finset (Fin n)) ⊆ highSet u := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx2
                  · exact hmem1
                  · rw [Finset.mem_singleton.mp hx2]; exact hmem2
                have := Finset.card_le_card hsub
                rw [Finset.card_pair (Ne.symm hrj)] at this
                exact this
              omega
            have hwin : bestBidderDelta hn u = j₀ := by
              haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
              apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
                (fun r => gScore r (U (u r))) (Finset.mem_univ j₀)
              intro r _ hrj
              rw [gScore_eq_id_of_ge_ten j₀ hj₀_ge]
              exact lt_of_lt_of_le ((gScore_lt_ten_iff r).mpr (hother_lt r hrj)) hj₀_ge
            have hUpos : ¬ U (u j₀) ≤ 0 := by linarith
            unfold fDelta
            simp only [hRu, ↓reduceIte, hwin, hUpos]
          · -- Region II: `a = fDelta hn u` has `a.bundle i = ∅` and maximizes `Phi u`
            set a := fDelta hn u
            have ha_def : a = firstArgmax (allocOrd n m) Finset.univ ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi u) := by
              simp [a, fDelta, hRu]
            have ha_opt : ∀ b : Alloc n m, Phi u b ≤ Phi u a := fun b => by
              rw [ha_def]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ b)
            have hsingle_le := ha_opt (singleAlloc j₀ (bestBundle (u j₀)))
            rw [Phi_singleAlloc hu j₀ hT_ne] at hsingle_le
            have ha_wo_eq : PhiWithout u i a = Phi u a := by
              have := Phi_eq_add_PhiWithout u i a
              rw [hu_empty, (hu i).1, zero_add] at this; exact this.symm
            have ha_le_H : PhiWithout u i a ≤ HDelta u i :=
              le_maxVal (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hu_empty⟩)
            have ha_eq_U : PhiWithout u i a = U (u j₀) := by
              have hU_def : surplus (u j₀) (bestBundle (u j₀)) = U (u j₀) := rfl
              linarith [hL.2.1]
            rcases hL.2.2 a hu_empty ha_eq_U with ⟨T, hTne, hTsurp, ha_single⟩
            have hT_eq : T = bestBundle (u j₀) := by
              by_contra hTdiff
              have h1 : bitmask (bestBundle (u j₀)) < bitmask T :=
                firstArgmax_lt (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus (u j₀))
                  (Finset.mem_univ T) hTsurp hTdiff
              have h2 : (allocOrd n m).lt (singleAlloc j₀ (bestBundle (u j₀))) a := by
                rw [ha_single]; exact allocOrd_single_same h1
              have h3 : Phi u (singleAlloc j₀ (bestBundle (u j₀))) = Phi u a := by
                rw [Phi_singleAlloc hu j₀ hT_ne, ← ha_wo_eq, ha_eq_U]; rfl
              have h4 : (allocOrd n m).lt a (singleAlloc j₀ (bestBundle (u j₀))) := by
                rw [ha_def]
                exact firstArgmax_lt (allocOrd n m) Finset.univ _ (Phi u)
                  (Finset.mem_univ _) (by rw [← ha_def]; exact h3)
                  (by rw [← ha_def, ha_single]; intro hEq
                      exact hTdiff (by have := congrArg (fun x => x.bundle j₀) hEq; simpa [singleAlloc] using this.symm))
              exact (allocOrd n m).irrefl a ((allocOrd n m).trans h4 h2)
            rw [ha_single, hT_eq]
        rw [hchar v hv hj₀_eq hS, hchar v2 hv2 hj₀_eq2 hS2, hother_eq j₀ hj₀i]
      · -- Both profiles give `i` a nonempty bundle, so BOTH must be in Region II!
        have hnotReg1 : ∀ (u : Profile n m), ProfileVMon u → kOther u i = 1 →
            (fDelta hn u).bundle i ≠ ∅ → ¬ kCount u ≤ 1 := by
          intro u hu hk1u hne hRu
          have hUi_lt : U (u i) < 10 := by
            by_contra hge
            have := kCount_eq_kOther_add u i
            have h10 : 10 ≤ U (u i) := not_lt.mp hge
            simp only [hk1u, h10, ↓reduceIte] at this; omega
          rcases Finset.card_pos.mp (by omega : 0 < kOther u i) with ⟨j1, hj1⟩
          have hj1_ge : 10 ≤ U (u j1) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2
          set iStar := bestBidderDelta hn u
          have hiStar_ge := bestBidderDelta_ge hn u j1
          rw [gScore_eq_id_of_ge_ten j1 hj1_ge] at hiStar_ge
          have hU_gt : ¬ U (u iStar) ≤ 0 := by
            intro h0
            have : gScore iStar (U (u iStar)) ≤ 0 := by rw [← gScore_zero iStar]; exact gScore_mono iStar h0
            linarith
          have hi_ne : i ≠ iStar := by
            intro hEq
            have hlt := (gScore_lt_ten_iff i).mpr hUi_lt
            dsimp only [iStar] at hEq
            rw [← hEq] at hiStar_ge
            linarith
          have hf0 : (fDelta hn u).bundle i = ∅ := by
            simp [fDelta, hRu, iStar, hU_gt, singleAlloc, hi_ne]
          exact hne hf0
        exact hReg2_same (hnotReg1 v hv hk1 hS) (hnotReg1 v2 hv2 hk1' (hsame ▸ hS))
    · -- Case 3: `k_{-i} >= 2`, both profiles are in Region II
      have hR1 : ¬ kCount v ≤ 1 := by
        have := kCount_eq_kOther_add v i; split_ifs at this <;> omega
      have hR2 : ¬ kCount v2 ≤ 1 := by
        have := kCount_eq_kOther_add v2 i; rw [← hk_eq] at this; split_ifs at this <;> omega
      exact hReg2_same hR1 hR2

/-- **Theorem 1(4):** Mechanism `Δ_n` satisfies exact Monotone Weak-IIA on `V_mon^n`. -/
theorem theorem1_part4_monotone_weak_iia {n m : ℕ} (hn : 2 ≤ n) :
    IsMonotoneWeakIIA Alloc.bundle (fDelta (m := m) hn) := by
  intro v v' hv hv' a b hab hfa hdiff hfb
  -- Helper: in Region I, characterize `fDelta hn u`
  have hReg1_single : ∀ (u : Profile n m), ProfileVMon u → kCount u ≤ 1 →
      ∀ (i : Fin n) (S : Finset (Fin m)), S ≠ ∅ → fDelta hn u = singleAlloc i S →
        0 < U (u i) ∧ surplus (u i) S = U (u i) ∧ S = bestBundle (u i) ∧
        (∀ j : Fin n, gScore j (U (u j)) ≤ gScore i (U (u i))) ∧
        (∀ j : Fin n, gScore j (U (u j)) = gScore i (U (u i)) → j ≠ i → j < i) := by
    intro u hu hRu i S hS hfu
    unfold fDelta at hfu
    simp only [hRu, ↓reduceIte] at hfu
    split_ifs at hfu with hU0
    · have : S = ∅ := by
        have := congrArg (fun x => x.bundle i) hfu
        simpa [emptyAlloc, singleAlloc] using this.symm
      exact (hS this).elim
    · set iStar := bestBidderDelta hn u
      have hi_eq : i = iStar := by
        by_contra hne
        have := congrArg (fun x => x.bundle i) hfu
        rw [singleAlloc_bundle_ne hne, singleAlloc_bundle_self] at this
        exact hS this.symm
      have hS_eq : S = bestBundle (u i) := by
        have := congrArg (fun x => x.bundle i) hfu
        rw [hi_eq, singleAlloc_bundle_self, singleAlloc_bundle_self] at this
        rw [hi_eq]; exact this.symm
      refine ⟨by rw [hi_eq]; exact lt_of_not_ge hU0, by rw [hS_eq]; rfl, hS_eq,
        fun j => by rw [hi_eq]; exact bestBidderDelta_ge hn u j,
        fun j hEq hjne => by
          rw [hi_eq] at hEq hjne ⊢
          exact bestBidderDelta_lt hn u hEq hjne⟩
  have hReg1_empty : ∀ (u : Profile n m), ProfileVMon u → kCount u ≤ 1 →
      fDelta hn u = emptyAlloc n m → ∀ i : Fin n, U (u i) = 0 := by
    intro u hu hRu hfu i
    unfold fDelta at hfu
    simp only [hRu, ↓reduceIte] at hfu
    split_ifs at hfu with hU0
    · apply le_antisymm _ (U_nonneg (hu i))
      have h1 := bestBidderDelta_ge hn u i
      have h2 : gScore (bestBidderDelta hn u) (U (u (bestBidderDelta hn u))) ≤ 0 := by
        rw [← gScore_zero]; exact gScore_mono _ hU0
      exact (gScore_le_iff i).mp (by rw [gScore_zero]; linarith)
    · have hne := bestBundle_ne_empty_of_U_pos (hu (bestBidderDelta hn u)) (lt_of_not_ge hU0)
      have := congrArg (fun x => x.bundle (bestBidderDelta hn u)) hfu
      simp [singleAlloc, emptyAlloc] at this
      exact (hne this).elim
  have hReg1_shape : ∀ (u : Profile n m), ProfileVMon u → kCount u ≤ 1 →
      fDelta hn u = emptyAlloc n m ∨
      ∃ (i : Fin n) (S : Finset (Fin m)), S ≠ ∅ ∧ fDelta hn u = singleAlloc i S := by
    intro u hu hRu
    unfold fDelta
    simp only [hRu, ↓reduceIte]
    split_ifs with hU0
    · exact Or.inl rfl
    · exact Or.inr ⟨bestBidderDelta hn u, bestBundle (u (bestBidderDelta hn u)),
        bestBundle_ne_empty_of_U_pos (hu _) (lt_of_not_ge hU0), rfl⟩
  -- Helper: in Region II, if `fDelta hn u = x`, properties of `x`
  have hReg2_opt : ∀ (u : Profile n m), ¬ kCount u ≤ 1 →
      ∀ x : Alloc n m, fDelta hn u = x →
        (∀ y : Alloc n m, Phi u y ≤ Phi u x) ∧
        (∀ y : Alloc n m, Phi u y = Phi u x → y ≠ x → (allocOrd n m).lt x y) := by
    intro u hRu x hfu
    have hdef : x = firstArgmax (allocOrd n m) Finset.univ ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi u) := by
      rw [← hfu]; simp [fDelta, hRu]
    rw [hdef]
    exact ⟨fun y => firstArgmax_ge _ _ _ _ (Finset.mem_univ y),
           fun y hEq hne => firstArgmax_lt _ _ _ _ (Finset.mem_univ y) hEq hne⟩
  -- Helper: in Region II, if `act x <= 1`, then `x = singleAlloc i S` with `U >= 10`
  have hReg2_act_le_one : ∀ (u : Profile n m), ProfileVMon u → ¬ kCount u ≤ 1 →
      ∀ x : Alloc n m, fDelta hn u = x → act x ≤ 1 →
      ∃ (i : Fin n) (S : Finset (Fin m)), S ≠ ∅ ∧ x = singleAlloc i S ∧
        surplus (u i) S = U (u i) ∧ 10 ≤ U (u i) ∧ S = bestBundle (u i) ∧
        (∀ j : Fin n, U (u j) ≤ U (u i)) ∧
        (∀ j : Fin n, U (u j) = U (u i) → j ≠ i → j < i) := by
    intro u hu hRu x hfu hact1
    have hopt := hReg2_opt u hRu x hfu
    have hge10_ex : ∃ j₀ : Fin n, 10 ≤ U (u j₀) := by
      have hpos : 0 < (highSet u).card := by unfold kCount at hRu; omega
      rcases Finset.card_pos.mp hpos with ⟨j₀, hj₀⟩
      exact ⟨j₀, (Finset.mem_filter.mp hj₀).2⟩
    rcases hge10_ex with ⟨j₀, hj₀⟩
    have hPhi_ge10 : 10 ≤ Phi u x := by
      have hT_ne := bestBundle_ne_empty_of_U_pos (hu j₀) (by linarith)
      have hle := hopt.1 (singleAlloc j₀ (bestBundle (u j₀)))
      rw [Phi_singleAlloc hu j₀ hT_ne] at hle
      exact le_trans hj₀ hle
    have hact_eq1 : act x = 1 := by
      by_contra hne1
      have hact0 : act x = 0 := by omega
      have hx0 : x = emptyAlloc n m := by
        apply Alloc.ext; funext r; by_contra hr
        have hr' : x.bundle r ≠ ∅ := hr
        have : 0 < (actSet x).card :=
          Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr'⟩⟩
        unfold act at hact0; omega
      rw [hx0, Phi_emptyAlloc hu] at hPhi_ge10
      linarith
    rcases Finset.card_eq_one.mp hact_eq1 with ⟨i, hiset⟩
    have hi_mem : i ∈ actSet x := by rw [hiset]; exact Finset.mem_singleton_self i
    have hi_ne : x.bundle i ≠ ∅ := (Finset.mem_filter.mp hi_mem).2
    have hx_eq : x = singleAlloc i (x.bundle i) := by
      apply Alloc.ext; funext r
      by_cases hri : r = i
      · subst hri; exact (singleAlloc_bundle_self r _).symm
      · rw [singleAlloc_bundle_ne hri]
        by_contra hrne
        have hmem : r ∈ actSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩
        rw [hiset, Finset.mem_singleton] at hmem; exact hri hmem
    have hPhi_x : Phi u x = surplus (u i) (x.bundle i) := by
      conv_lhs => rw [hx_eq]
      exact Phi_singleAlloc hu i hi_ne
    have hUi_ge10 : 10 ≤ U (u i) := by linarith [surplus_le_U (u i) (x.bundle i)]
    have hBi_ne : bestBundle (u i) ≠ ∅ := bestBundle_ne_empty_of_U_pos (hu i) (by linarith)
    have hsurp_eq : surplus (u i) (x.bundle i) = U (u i) := by
      apply le_antisymm (surplus_le_U (u i) (x.bundle i))
      have hle := hopt.1 (singleAlloc i (bestBundle (u i)))
      rw [Phi_singleAlloc hu i hBi_ne, hPhi_x] at hle
      exact hle
    have hS_best : x.bundle i = bestBundle (u i) := by
      by_contra hne
      have h1 : bitmask (bestBundle (u i)) < bitmask (x.bundle i) :=
        firstArgmax_lt (bundleOrd m) Finset.univ _ (surplus (u i)) (Finset.mem_univ _) hsurp_eq hne
      have h2 : (allocOrd n m).lt (singleAlloc i (bestBundle (u i))) x := by
        rw [hx_eq]; exact allocOrd_single_same h1
      have h3 : Phi u (singleAlloc i (bestBundle (u i))) = Phi u x := by
        rw [Phi_singleAlloc hu i hBi_ne, hPhi_x, hsurp_eq]; rfl
      have h4 : (allocOrd n m).lt x (singleAlloc i (bestBundle (u i))) := by
        apply hopt.2 _ h3
        rw [hx_eq]; intro hEq
        have hbi : bestBundle (u i) = x.bundle i := by
          have := congrArg (fun z => z.bundle i) hEq
          simpa [singleAlloc] using this
        exact hne hbi.symm
      exact (allocOrd n m).irrefl x ((allocOrd n m).trans h4 h2)
    refine ⟨i, x.bundle i, hi_ne, hx_eq, hsurp_eq, hUi_ge10, hS_best, ?_, ?_⟩
    · intro j
      by_cases hUj0 : U (u j) = 0
      · linarith
      · have hUj_pos : 0 < U (u j) := lt_of_le_of_ne (U_nonneg (hu j)) (Ne.symm hUj0)
        have hBj_ne := bestBundle_ne_empty_of_U_pos (hu j) hUj_pos
        have hle := hopt.1 (singleAlloc j (bestBundle (u j)))
        rw [Phi_singleAlloc hu j hBj_ne, hPhi_x, hsurp_eq] at hle
        exact hle
    · intro j hEq hji
      have hBj_ne := bestBundle_ne_empty_of_U_pos (hu j) (by linarith)
      have hPhi_eq : Phi u (singleAlloc j (bestBundle (u j))) = Phi u x := by
        rw [Phi_singleAlloc hu j hBj_ne, hPhi_x, hsurp_eq]; exact hEq
      have hne_alloc : singleAlloc j (bestBundle (u j)) ≠ x := by
        intro hE
        have := congrArg (fun z => z.bundle j) hE
        rw [hx_eq] at this; simp [singleAlloc, hji] at this
        exact hBj_ne this
      have hlt := hopt.2 _ hPhi_eq hne_alloc
      by_contra hnotlt
      have hij : i < j := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hji)
      have hrev : (allocOrd n m).lt (singleAlloc j (bestBundle (u j))) x := by
        rw [hx_eq]; exact allocOrd_single_of_lt hij hi_ne
      exact (allocOrd n m).irrefl x ((allocOrd n m).trans hlt hrev)
  -- Helper for same-bidder tie-breaking contradiction
  have hsame_bidder_contra : ∀ (i : Fin n) (S T : Finset (Fin m)),
      S ≠ T → S = bestBundle (v i) → T = bestBundle (v' i) →
      v' i S - v' i T ≥ v i S - v i T → False := by
    intro i S T hST hS hT hd
    have h1 : surplus (v i) T ≤ surplus (v i) S := by
      rw [hS]; exact surplus_le_U (v i) T
    have h2 : surplus (v' i) S ≤ surplus (v' i) T := by
      rw [hT]; exact surplus_le_U (v' i) S
    unfold surplus at h1 h2
    have hEq1 : surplus (v i) T = surplus (v i) S := by unfold surplus; linarith
    have hEq2 : surplus (v' i) S = surplus (v' i) T := by unfold surplus; linarith
    have hlt1 : bitmask S < bitmask T := by
      rw [hS]
      exact bestBundle_lt (v i) (by rw [← hS]; exact hEq1) (by rw [← hS]; exact Ne.symm hST)
    have hlt2 : bitmask T < bitmask S := by
      rw [hT]
      exact bestBundle_lt (v' i) (by rw [← hT]; exact hEq2) (by rw [← hT]; exact hST)
    exact lt_asymm hlt1 hlt2
  -- Now split into the 4 region pairs!
  by_cases hR1 : kCount v ≤ 1 <;> by_cases hR2 : kCount v' ≤ 1
  · -- Case 2: Both Region I
    rcases hReg1_shape v hv hR1 with ha0 | ⟨i, S, hS, haS⟩
    · rcases hReg1_shape v' hv' hR2 with hb0 | ⟨j, T, hT, hbT⟩
      · exact hab (hfa.symm.trans (ha0.trans (hb0.symm.trans hfb)))
      · have hU0 := hReg1_empty v hv hR1 ha0 j
        have hjb := hReg1_single v' hv' hR2 j T hT hbT
        have hd := hdiff j
        rw [← hfa, ha0, ← hfb, hbT] at hd
        simp only [emptyAlloc, singleAlloc, ↓reduceIte, (hv j).1, (hv' j).1, zero_sub] at hd
        have h1 : surplus (v j) T ≤ 0 := by linarith [surplus_le_U (v j) T]
        unfold surplus at h1
        have h2 : surplus (v' j) T = U (v' j) := hjb.2.1
        unfold surplus at h2
        linarith [hjb.1]
    · rcases hReg1_shape v' hv' hR2 with hb0 | ⟨j, T, hT, hbT⟩
      · have hia := hReg1_single v hv hR1 i S hS haS
        have hU0 := hReg1_empty v' hv' hR2 hb0 i
        have hd := hdiff i
        rw [← hfa, haS, ← hfb, hb0] at hd
        simp only [emptyAlloc, singleAlloc, ↓reduceIte, (hv i).1, (hv' i).1, sub_zero] at hd
        have h1 : surplus (v' i) S ≤ 0 := by linarith [surplus_le_U (v' i) S]
        have h2 : surplus (v i) S = U (v i) := hia.2.1
        unfold surplus at h1 h2
        linarith [hia.1]
      · have hia := hReg1_single v hv hR1 i S hS haS
        have hjb := hReg1_single v' hv' hR2 j T hT hbT
        by_cases hij : i = j
        · subst hij
          have hST : S ≠ T := fun h => hab (hfa.symm.trans (haS.trans (h ▸ hbT.symm.trans hfb)))
          have hd := hdiff i
          rw [← hfa, haS, ← hfb, hbT] at hd
          simp only [singleAlloc, ↓reduceIte] at hd
          exact hsame_bidder_contra i S T hST hia.2.2.1 hjb.2.2.1 hd
        · have hdi := hdiff i
          have hdj := hdiff j
          rw [← hfa, haS, ← hfb, hbT] at hdi hdj
          simp only [singleAlloc, ↓reduceIte, hij, Ne.symm hij, (hv i).1, (hv' i).1,
            (hv j).1, (hv' j).1, sub_zero, zero_sub] at hdi hdj
          have hUi_le : U (v i) ≤ U (v' i) := by
            have h1 := surplus_le_U (v' i) S
            have h2 := hia.2.1
            unfold surplus at h1 h2; linarith
          have hUj_le : U (v' j) ≤ U (v j) := by
            have h1 := surplus_le_U (v j) T
            have h2 := hjb.2.1
            unfold surplus at h1 h2; linarith
          have hg1 : gScore i (U (v i)) ≤ gScore i (U (v' i)) := gScore_mono i hUi_le
          have hg2 : gScore j (U (v' j)) ≤ gScore j (U (v j)) := gScore_mono j hUj_le
          have hg3 : gScore j (U (v j)) ≤ gScore i (U (v i)) := hia.2.2.2.1 j
          have hg4 : gScore i (U (v' i)) ≤ gScore j (U (v' j)) := hjb.2.2.2.1 i
          have hEq1 : gScore j (U (v j)) = gScore i (U (v i)) := by linarith
          have hEq2 : gScore i (U (v' i)) = gScore j (U (v' j)) := by linarith
          have hlt1 : j < i := hia.2.2.2.2 j hEq1 (Ne.symm hij)
          have hlt2 : i < j := hjb.2.2.2.2 i hEq2 hij
          exact lt_asymm hlt1 hlt2
  · -- Case 4: `v` in Region I, `v'` in Region II
    by_cases hactb : act b ≤ 1
    · -- Subcase 4a: `act b <= 1`
      rcases hReg2_act_le_one v' hv' hR2 b hfb hactb with
        ⟨j, T, hT, hbT, hTsurp, hUj10, hTbest, _, _⟩
      rcases hReg1_shape v hv hR1 with ha0 | ⟨i, S, hS, haS⟩
      · have hU0 := hReg1_empty v hv hR1 ha0 j
        have hdj := hdiff j
        rw [← hfa, ha0, hbT] at hdj
        simp only [emptyAlloc, singleAlloc, ↓reduceIte, (hv j).1, (hv' j).1, zero_sub] at hdj
        have h1 : surplus (v j) T ≤ 0 := by linarith [surplus_le_U (v j) T]
        unfold surplus at h1 hTsurp
        linarith
      · have hia := hReg1_single v hv hR1 i S hS haS
        by_cases hij : i = j
        · subst hij
          have hST : S ≠ T := fun h => hab (hfa.symm.trans (haS.trans (h ▸ hbT.symm)))
          have hd := hdiff i
          rw [← hfa, haS, hbT] at hd
          simp only [singleAlloc, ↓reduceIte] at hd
          exact hsame_bidder_contra i S T hST hia.2.2.1 hTbest hd
        · have hdj := hdiff j
          rw [← hfa, haS, hbT] at hdj
          simp only [singleAlloc, ↓reduceIte, Ne.symm hij, (hv j).1, (hv' j).1, zero_sub] at hdj
          have hUj_ge10 : 10 ≤ U (v j) := by
            have h1 := surplus_le_U (v j) T
            unfold surplus at h1 hTsurp; linarith
          -- Since `kCount v <= 1` and `j ∈ highSet v`, `i ∉ highSet v`, so `U (v i) < 10`
          have hUi_lt10 : U (v i) < 10 := by
            by_contra hge
            have hsub : ({i, j} : Finset (Fin n)) ⊆ highSet v := by
              intro r hr
              rcases Finset.mem_insert.mp hr with hri | hr2
              · rw [hri]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩
              · rw [Finset.mem_singleton.mp hr2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hUj_ge10⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair hij] at h2
            unfold kCount at hR1; omega
          have hgi_lt : gScore i (U (v i)) < 10 := (gScore_lt_ten_iff i).mpr hUi_lt10
          have hgj_ge : 10 ≤ gScore j (U (v j)) := by
            rw [gScore_eq_id_of_ge_ten j hUj_ge10]; exact hUj_ge10
          linarith [hia.2.2.2.1 j]
    · -- Subcase 4b: `act b >= 2`
      have hactb2 : 2 ≤ act b := by omega
      have hb_opt := (hReg2_opt v' hR2 b hfb).1
      -- Every active bidder `j` of `b` with `a.bundle j = ∅` has `U (v j) >= 10`
      have hact_to_high : ∀ j : Fin n, j ∈ actSet b → a.bundle j = ∅ → j ∈ highSet v := by
        intro j hj haj
        have hbj_ne : b.bundle j ≠ ∅ := (Finset.mem_filter.mp hj).2
        have hshield := (lemma1_origin_shielding hv' hb_opt hactb2 hbj_ne).1
        have hdj := hdiff j
        rw [haj, (hv j).1, (hv' j).1, zero_sub, zero_sub] at hdj
        have h1 := surplus_le_U (v j) (b.bundle j)
        have hb2r : (2 : ℝ) ≤ (act b : ℝ) := by exact_mod_cast hactb2
        unfold surplus at h1 hshield
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith⟩
      rcases hReg1_shape v hv hR1 with ha0 | ⟨i, S, hS, haS⟩
      · have hsub : actSet b ⊆ highSet v := fun j hj =>
          hact_to_high j hj (by rw [← hfa, ha0]; rfl)
        have := Finset.card_le_card hsub
        unfold act at hactb2; unfold kCount at hR1; omega
      · have hia := hReg1_single v hv hR1 i S hS haS
        have hsub : (actSet b).erase i ⊆ highSet v := fun j hj =>
          hact_to_high j (Finset.mem_erase.mp hj).2 (by
            rw [← hfa, haS]; simp [singleAlloc, (Finset.mem_erase.mp hj).1])
        have hcard_er := Finset.card_le_card hsub
        by_cases hcard_ge2 : 2 ≤ ((actSet b).erase i).card
        · unfold kCount at hR1; omega
        · -- Then `((actSet b).erase i).card = 1`, so there is `j ∈ (actSet b).erase i ⊆ highSet v`
          have hcard_pos : 0 < ((actSet b).erase i).card := by
            have := Finset.card_erase_le (s := actSet b) (a := i)
            have h1 : (actSet b).card - 1 ≤ ((actSet b).erase i).card := Finset.pred_card_le_card_erase
            unfold act at hactb2; omega
          rcases Finset.card_pos.mp hcard_pos with ⟨j, hj⟩
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj_high : j ∈ highSet v := hsub hj
          have hUj_ge10 : 10 ≤ U (v j) := (Finset.mem_filter.mp hj_high).2
          have hUi_lt10 : U (v i) < 10 := by
            by_contra hge
            have hsub2 : ({i, j} : Finset (Fin n)) ⊆ highSet v := by
              intro r hr
              rcases Finset.mem_insert.mp hr with hri | hr2
              · rw [hri]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩
              · rw [Finset.mem_singleton.mp hr2]; exact hj_high
            have h2 := Finset.card_le_card hsub2
            rw [Finset.card_pair (Ne.symm hji)] at h2
            unfold kCount at hR1; omega
          have hgi_lt : gScore i (U (v i)) < 10 := (gScore_lt_ten_iff i).mpr hUi_lt10
          have hgj_ge : 10 ≤ gScore j (U (v j)) := by
            rw [gScore_eq_id_of_ge_ten j hUj_ge10]; exact hUj_ge10
          linarith [hia.2.2.2.1 j]
  · -- Case 3: `v` in Region II, `v'` in Region I
    by_cases hacta : act a ≤ 1
    · -- Subcase 3a: `act a <= 1`
      rcases hReg2_act_le_one v hv hR1 a hfa hacta with
        ⟨i, S, hS, haS, hSsurp, hUi10, hSbest, hUi_max, hUi_tie⟩
      rcases hReg1_shape v' hv' hR2 with hb0 | ⟨j, T, hT, hbT⟩
      · have hU0 := hReg1_empty v' hv' hR2 hb0 i
        have hdi := hdiff i
        rw [haS, ← hfb, hb0] at hdi
        simp only [emptyAlloc, singleAlloc, ↓reduceIte, (hv i).1, (hv' i).1, sub_zero] at hdi
        have h1 : surplus (v' i) S ≤ 0 := by linarith [surplus_le_U (v' i) S]
        unfold surplus at h1 hSsurp
        linarith
      · have hjb := hReg1_single v' hv' hR2 j T hT hbT
        by_cases hij : i = j
        · subst hij
          have hST : S ≠ T := fun h => hab (haS.trans (h ▸ hbT.symm.trans hfb))
          have hd := hdiff i
          rw [haS, ← hfb, hbT] at hd
          simp only [singleAlloc, ↓reduceIte] at hd
          exact hsame_bidder_contra i S T hST hSbest hjb.2.2.1 hd
        · have hdi := hdiff i
          have hdj := hdiff j
          rw [haS, ← hfb, hbT] at hdi hdj
          simp only [singleAlloc, ↓reduceIte, hij, Ne.symm hij, (hv i).1, (hv' i).1,
            (hv j).1, (hv' j).1, sub_zero, zero_sub] at hdi hdj
          have hUi_le : U (v i) ≤ U (v' i) := by
            have h1 := surplus_le_U (v' i) S
            unfold surplus at h1 hSsurp; linarith
          have hUj_le : U (v' j) ≤ U (v j) := by
            have h1 := surplus_le_U (v j) T
            have h2 := hjb.2.1
            unfold surplus at h1 h2; linarith
          have hgi' : gScore i (U (v' i)) = U (v' i) :=
            gScore_eq_id_of_ge_ten i (le_trans hUi10 hUi_le)
          have hgj_le : gScore j (U (v' j)) ≤ gScore j (U (v j)) := gScore_mono j hUj_le
          have hgj_vs_ui : gScore j (U (v j)) ≤ U (v i) ∧
              (gScore j (U (v j)) = U (v i) → j < i) := by
            by_cases hUj10 : U (v j) < 10
            · have hlt : gScore j (U (v j)) < 10 := (gScore_lt_ten_iff j).mpr hUj10
              exact ⟨by linarith, fun hEq => by linarith⟩
            · rw [gScore_eq_id_of_ge_ten j (not_lt.mp hUj10)]
              exact ⟨hUi_max j, fun hEq => hUi_tie j hEq (Ne.symm hij)⟩
          have hjb_ge : gScore i (U (v' i)) ≤ gScore j (U (v' j)) := hjb.2.2.2.1 i
          have hEq1 : gScore j (U (v j)) = U (v i) := by linarith [hgj_vs_ui.1]
          have hEq2 : gScore i (U (v' i)) = gScore j (U (v' j)) := by linarith [hgj_vs_ui.1]
          have hlt1 : j < i := hgj_vs_ui.2 hEq1
          have hlt2 : i < j := hjb.2.2.2.2 i hEq2 hij
          exact lt_asymm hlt1 hlt2
    · -- Subcase 3b: `act a >= 2`
      have hacta2 : 2 ≤ act a := by omega
      have ha_opt := (hReg2_opt v hR1 a hfa).1
      have hact_to_high : ∀ i : Fin n, i ∈ actSet a → b.bundle i = ∅ → i ∈ highSet v' := by
        intro i hi hbi
        have hai_ne : a.bundle i ≠ ∅ := (Finset.mem_filter.mp hi).2
        have hshield := (lemma1_origin_shielding hv ha_opt hacta2 hai_ne).1
        have hdi := hdiff i
        rw [hbi, (hv i).1, (hv' i).1, sub_zero, sub_zero] at hdi
        have h1 := surplus_le_U (v' i) (a.bundle i)
        have ha2r : (2 : ℝ) ≤ (act a : ℝ) := by exact_mod_cast hacta2
        unfold surplus at h1 hshield
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩
      rcases hReg1_shape v' hv' hR2 with hb0 | ⟨j, T, hT, hbT⟩
      · have hsub : actSet a ⊆ highSet v' := fun i hi =>
          hact_to_high i hi (by rw [← hfb, hb0]; rfl)
        have := Finset.card_le_card hsub
        unfold act at hacta2; unfold kCount at hR2; omega
      · have hjb := hReg1_single v' hv' hR2 j T hT hbT
        have hsub : (actSet a).erase j ⊆ highSet v' := fun i hi =>
          hact_to_high i (Finset.mem_erase.mp hi).2 (by
            rw [← hfb, hbT]; simp [singleAlloc, (Finset.mem_erase.mp hi).1])
        have hcard_er := Finset.card_le_card hsub
        by_cases hcard_ge2 : 2 ≤ ((actSet a).erase j).card
        · unfold kCount at hR2; omega
        · have hcard_pos : 0 < ((actSet a).erase j).card := by
            have h1 : (actSet a).card - 1 ≤ ((actSet a).erase j).card := Finset.pred_card_le_card_erase
            unfold act at hacta2; omega
          rcases Finset.card_pos.mp hcard_pos with ⟨i, hi⟩
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hi_high : i ∈ highSet v' := hsub hi
          have hUi_ge10 : 10 ≤ U (v' i) := (Finset.mem_filter.mp hi_high).2
          have hUj_lt10 : U (v' j) < 10 := by
            by_contra hge
            have hsub2 : ({i, j} : Finset (Fin n)) ⊆ highSet v' := by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr2
              · exact hi_high
              · rw [Finset.mem_singleton.mp hr2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩
            have h2 := Finset.card_le_card hsub2
            rw [Finset.card_pair hij] at h2
            unfold kCount at hR2; omega
          have hgj_lt : gScore j (U (v' j)) < 10 := (gScore_lt_ten_iff j).mpr hUj_lt10
          have hgi_ge : 10 ≤ gScore i (U (v' i)) := by
            rw [gScore_eq_id_of_ge_ten i hUi_ge10]; exact hUi_ge10
          linarith [hjb.2.2.2.1 i]
  · -- Case 1: Both Region II
    have hopt1 := hReg2_opt v hR1 a hfa
    have hopt2 := hReg2_opt v' hR2 b hfb
    have hsum : ∑ i : Fin n, (v i (a.bundle i) - v i (b.bundle i)) ≤
        ∑ i : Fin n, (v' i (a.bundle i) - v' i (b.bundle i)) :=
      Finset.sum_le_sum (fun i _ => hdiff i)
    have hPhi_diff : Phi v a - Phi v b ≤ Phi v' a - Phi v' b := by
      unfold Phi surplus
      have h1 : (∑ i : Fin n, (v i (a.bundle i) - (a.bundle i).card)) -
          (∑ i : Fin n, (v i (b.bundle i) - (b.bundle i).card)) =
          (∑ i : Fin n, (v i (a.bundle i) - v i (b.bundle i))) -
          (∑ i : Fin n, ((a.bundle i).card : ℝ)) + (∑ i : Fin n, ((b.bundle i).card : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
      have h2 : (∑ i : Fin n, (v' i (a.bundle i) - (a.bundle i).card)) -
          (∑ i : Fin n, (v' i (b.bundle i) - (b.bundle i).card)) =
          (∑ i : Fin n, (v' i (a.bundle i) - v' i (b.bundle i))) -
          (∑ i : Fin n, ((a.bundle i).card : ℝ)) + (∑ i : Fin n, ((b.bundle i).card : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
      linarith
    have hge0 : 0 ≤ Phi v a - Phi v b := by linarith [hopt1.1 b]
    have hle0 : Phi v' a - Phi v' b ≤ 0 := by linarith [hopt2.1 a]
    have hEq1 : Phi v b = Phi v a := by linarith
    have hEq2 : Phi v' a = Phi v' b := by linarith
    have hlt1 : (allocOrd n m).lt a b := hopt1.2 b hEq1 (Ne.symm hab)
    have hlt2 : (allocOrd n m).lt b a := hopt2.2 a hEq2 hab
    exact (allocOrd n m).irrefl a ((allocOrd n m).trans hlt1 hlt2)

/-- **Theorem 1(5):** Mechanism `Δ_n` satisfies full Player Decisiveness on `V_mon^n`. -/
theorem theorem1_part5_player_decisive {n m : ℕ} (hn : 2 ≤ n) :
    IsPlayerDecisive Alloc.bundle (fDelta (m := m) hn) := by
  intro i v hv S
  by_cases hS : S = ∅
  · -- Witness `v'_i({t}) = 1/2`: gives `surplus < 0` on all nonempty bundles, so `f_i = ∅`
    let v' : Val m := addVal (fun _ => (1 / 2 : ℝ))
    have hv' : IntVMon m v' := intVMon_addVal (fun _ => by norm_num)
    refine ⟨v', hv', ?_⟩
    rw [hS]
    let u := Function.update v i v'
    have hu : ProfileVMon u := hv.update i hv'.toVMon
    have hneg : ∀ T : Finset (Fin m), T ≠ ∅ → surplus v' T < 0 := by
      intro T hT
      have hc : (1 : ℝ) ≤ (T.card : ℝ) :=
        by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
      have hadd : v' T = (1 / 2 : ℝ) * (T.card : ℝ) := by simp [v', addVal, mul_comm]
      unfold surplus; linarith
    have hUi0 : U (u i) = 0 := by
      have hui : u i = v' := by simp [u]
      rw [hui]
      apply le_antisymm _ (U_nonneg hv'.toVMon)
      by_cases hB : bestBundle v' = ∅
      · unfold U; rw [hB]; simp [surplus, hv'.1]
      · exact le_of_lt (hneg _ hB)
    by_cases hR1 : kCount u ≤ 1
    · change (fDelta hn u).bundle i = ∅
      unfold fDelta
      rw [if_pos hR1]
      dsimp only
      split_ifs with hU0
      · rfl
      · by_cases hi : i = bestBidderDelta hn u
        · rw [← hi, hUi0] at hU0; linarith
        · exact singleAlloc_bundle_ne hi _
    · -- Region II: dropping `i` strictly increases `Phi u` if `(fDelta hn u).bundle i ≠ ∅`
      by_contra hne
      set a := fDelta hn u
      have ha_opt : ∀ b : Alloc n m, Phi u b ≤ Phi u a := fun b => by
        have hdef : a = firstArgmax (allocOrd n m) Finset.univ ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi u) := by
          simp [a, fDelta, hR1]
        rw [hdef]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ b)
      have hdrop := Phi_dropBidder hu a hne
      have hle := ha_opt (dropBidder a i)
      have h0 : (0 : ℝ) ≤ (act (dropBidder a i) : ℝ) := Nat.cast_nonneg _
      have hui : u i = v' := by simp [u]
      rw [hui] at hdrop
      linarith [hneg (a.bundle i) hne]
  · -- `S ≠ ∅`: take additive `v'_i` with weight `K` on `S` and `1/4` outside `S`
    let K : ℝ := 10 * (n : ℝ) + (m : ℝ) + 12 + ∑ r ∈ Finset.univ.erase i, v r Finset.univ
    have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.univ.erase i, v r Finset.univ :=
      Finset.sum_nonneg (fun r _ => (hv r).nonneg Finset.univ)
    have hK_ge : 12 ≤ K := by
      dsimp [K]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    let c : Fin m → ℝ := fun t => if t ∈ S then K else 1 / 4
    let v' : Val m := addVal c
    have hv' : IntVMon m v' := intVMon_addVal (fun t => by dsimp [c]; split_ifs <;> linarith)
    refine ⟨v', hv', ?_⟩
    let u := Function.update v i v'
    have hu : ProfileVMon u := hv.update i hv'.toVMon
    have hui : u i = v' := by simp [u]
    have hsurp_diff : ∀ T : Finset (Fin m),
        surplus v' S - surplus v' T =
          (K - 1) * ((S \ T).card : ℝ) + (3 / 4 : ℝ) * ((T \ S).card : ℝ) := by
      intro T
      have hS_val : surplus v' S = (K - 1) * (S.card : ℝ) := by
        unfold surplus v' addVal
        have hs : ∑ t ∈ S, c t = ∑ _t ∈ S, K := Finset.sum_congr rfl (fun t ht => by simp [c, ht])
        rw [hs, Finset.sum_const, nsmul_eq_mul]; ring
      have hT_split : T = (T ∩ S) ∪ (T \ S) := (finset_inter_union_sdiff T S).symm
      have hT_disj : Disjoint (T ∩ S) (T \ S) := finset_disjoint_inter_sdiff T S
      have hT_val : surplus v' T =
          (K - 1) * ((T ∩ S).card : ℝ) - (3 / 4 : ℝ) * ((T \ S).card : ℝ) := by
        unfold surplus v' addVal
        conv_lhs => rw [hT_split]
        rw [Finset.sum_union hT_disj, Finset.card_union_of_disjoint hT_disj, Nat.cast_add]
        have h1 : ∑ t ∈ T ∩ S, c t = ∑ _t ∈ T ∩ S, K :=
          Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_inter.mp ht).2])
        have h2 : ∑ t ∈ T \ S, c t = ∑ _t ∈ T \ S, (1 / 4 : ℝ) :=
          Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_sdiff.mp ht).2])
        rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      have hS_card : (S.card : ℝ) = ((T ∩ S).card : ℝ) + ((S \ T).card : ℝ) := by
        have h := Finset.card_inter_add_card_sdiff S T
        rw [Finset.inter_comm] at h
        exact_mod_cast h.symm
      rw [hS_val, hT_val, hS_card]; ring
    have hbest : bestBundle v' = S := by
      apply firstArgmax_eq_of_strict (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus v')
        (Finset.mem_univ S)
      intro T _ hTS
      have hd := hsurp_diff T
      by_cases h1 : (S \ T).Nonempty
      · have hc1 : (1 : ℝ) ≤ ((S \ T).card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr h1)
        have hc2 : (0 : ℝ) ≤ ((T \ S).card : ℝ) := Nat.cast_nonneg _
        nlinarith
      · have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h1)
        have h2 : (T \ S).Nonempty := by
          by_contra hE
          exact hTS (Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hE)) hsub)
        have hc2 : (1 : ℝ) ≤ ((T \ S).card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr h2)
        have hc1 : (0 : ℝ) ≤ ((S \ T).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hUi_ge10 : 10 < U (u i) := by
      rw [hui]; unfold U; rw [hbest]
      have hS_card : (1 : ℝ) ≤ (S.card : ℝ) :=
        by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
      have h0 := hsurp_diff ∅
      simp only [Finset.sdiff_empty, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero,
        mul_zero, add_zero] at h0
      have hs0 : surplus v' ∅ = 0 := by simp [surplus, hv'.1]
      nlinarith
    by_cases hR1 : kCount u ≤ 1
    · -- Region I: since `U (u i) > 10` and `kCount u <= 1`, every `j != i` has `U (u j) < 10`
      have hother_lt : ∀ j : Fin n, j ≠ i → U (u j) < 10 := by
        intro j hji
        by_contra hge
        have hsub : ({i, j} : Finset (Fin n)) ⊆ highSet u := by
          intro r hr
          rcases Finset.mem_insert.mp hr with hri | hr2
          · rw [hri]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_lt hUi_ge10⟩
          · rw [Finset.mem_singleton.mp hr2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hji)] at h2
        unfold kCount at hR1; omega
      have hwin : bestBidderDelta hn u = i := by
        haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
          (fun j => gScore j (U (u j))) (Finset.mem_univ i)
        intro j _ hji
        rw [gScore_eq_id_of_ge_ten i (le_of_lt hUi_ge10)]
        exact lt_trans ((gScore_lt_ten_iff j).mpr (hother_lt j hji)) hUi_ge10
      have hnot0 : ¬ U (u i) ≤ 0 := by linarith
      change (fDelta hn u).bundle i = S
      unfold fDelta
      rw [if_pos hR1, hwin, if_neg hnot0, singleAlloc_bundle_self, hui, hbest]
    · -- Region II: show `(fDelta hn u).bundle i = S` by contradiction
      set a := fDelta hn u
      have ha_opt : ∀ b : Alloc n m, Phi u b ≤ Phi u a := fun b => by
        have hdef : a = firstArgmax (allocOrd n m) Finset.univ ⟨emptyAlloc n m, Finset.mem_univ _⟩ (Phi u) := by
          simp [a, fDelta, hR1]
        rw [hdef]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ b)
      by_contra hne
      by_cases hsub : S ⊆ a.bundle i
      · -- `a.bundle i ⊃ S`: trim `a.bundle i` down to `S`, keeping all other bundles fixed!
        let b : Alloc n m := {
          bundle := fun r => if r = i then S else a.bundle r
          disjoint := fun r s hrs => by
            by_cases hr : r = i
            · subst hr; simp only [↓reduceIte, Ne.symm hrs]
              exact Disjoint.mono_left hsub (a.disjoint r s hrs)
            · by_cases hs : s = i
              · subst hs; simp only [hr, ↓reduceIte]
                exact Disjoint.mono_right hsub (a.disjoint r s hrs)
              · simp only [hr, hs, ↓reduceIte]; exact a.disjoint r s hrs
        }
        have hact_eq : act b = act a := by
          unfold act; congr 1; ext r
          by_cases hr : r = i
          · subst hr
            have hai_ne : a.bundle r ≠ ∅ := fun h => hS (Finset.subset_empty.mp (h ▸ hsub))
            simp [actSet, b, hS, hai_ne]
          · simp [actSet, b, hr]
        have hPhi_diff : Phi u b - Phi u a = surplus v' S - surplus v' (a.bundle i) := by
          rw [Phi_eq_add_PhiWithout u i b, Phi_eq_add_PhiWithout u i a]
          have hwo : PhiWithout u i b - PhiWithout u i a =
              ((a.bundle i).card : ℝ) - (S.card : ℝ) := by
            unfold PhiWithout
            have hsum_eq : ∑ j ∈ Finset.univ.erase i, surplus (u j) (b.bundle j) =
                ∑ j ∈ Finset.univ.erase i, surplus (u j) (a.bundle j) :=
              Finset.sum_congr rfl (fun j hj => by simp [b, (Finset.mem_erase.mp hj).1])
            rw [hsum_eq, hact_eq]; simp [b]
          simp only [b, ↓reduceIte, hui, surplus]; linarith
        have hdiff_ne : (a.bundle i \ S).Nonempty := by
          by_contra hE
          exact hne (Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hE)) hsub)
        have hcard_pos : (1 : ℝ) ≤ ((a.bundle i \ S).card : ℝ) :=
          by exact_mod_cast (Finset.card_pos.mpr hdiff_ne)
        have hs0 : (S \ a.bundle i).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact hsub
        have hgain := hsurp_diff (a.bundle i)
        rw [hs0, Nat.cast_zero, mul_zero, zero_add] at hgain
        linarith [ha_opt b]
      · -- `S ⊈ a.bundle i`: give `S` to `i` and remove `S` from every other bidder
        let b : Alloc n m := {
          bundle := fun r => if r = i then S else a.bundle r \ S
          disjoint := fun r s hrs => by
            by_cases hr : r = i
            · subst hr; simp only [↓reduceIte, Ne.symm hrs]
              exact Finset.disjoint_sdiff
            · by_cases hs : s = i
              · subst hs; simp only [hr, ↓reduceIte]
                exact Finset.disjoint_sdiff.symm
              · simp only [hr, hs, ↓reduceIte]
                exact (a.disjoint r s hrs).mono Finset.sdiff_subset Finset.sdiff_subset
        }
        -- Bound `act b <= act a + 1`, so `pen (act b) - pen (act a) <= 10 * n`
        have hact_le : act b ≤ act a + 1 := by
          have hsub_act : actSet b ⊆ insert i (actSet a) := by
            intro r hr
            by_cases hri : r = i
            · exact Finset.mem_insert.mpr (Or.inl hri)
            · apply Finset.mem_insert_of_mem
              have hbr_ne : a.bundle r \ S ≠ ∅ := by simpa [actSet, b, hri] using hr
              have har_ne : a.bundle r ≠ ∅ := fun h => hbr_ne (by simp [h])
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, har_ne⟩
          have h1 := Finset.card_le_card hsub_act
          have h2 := Finset.card_insert_le i (actSet a)
          exact le_trans h1 h2
        have hpen_diff : pen (act b) - pen (act a) ≤ 10 * (n : ℝ) := by
          have h1 : pen (act b) ≤ pen (act a + 1) := pen_mono hact_le
          have h2 := pen_succ (act a)
          have hrn : (act a : ℝ) ≤ (n : ℝ) := by
            have : act a ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            simpa using (Nat.cast_le (α := ℝ)).mpr this
          linarith
        -- Other bidders lose at most `∑_{r ≠ i} v r univ` in surplus (actually losing items saves `|b_r|`, so even less)
        have hother_loss :
            ∑ r ∈ Finset.univ.erase i, surplus (u r) (a.bundle r) -
              ∑ r ∈ Finset.univ.erase i, surplus (u r) (b.bundle r) ≤
            (∑ r ∈ Finset.univ.erase i, v r Finset.univ) + (m : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          have hle1 : ∑ r ∈ Finset.univ.erase i, (surplus (u r) (a.bundle r) - surplus (u r) (b.bundle r)) ≤
              ∑ r ∈ Finset.univ.erase i, v r Finset.univ := by
            apply Finset.sum_le_sum
            intro r hr
            have hri : r ≠ i := (Finset.mem_erase.mp hr).1
            have hur : u r = v r := by simp [u, hri]
            have hbr : b.bundle r = a.bundle r \ S := by simp [b, hri]
            rw [hur, hbr]
            have hv1 : v r (a.bundle r) ≤ v r Finset.univ := (hv r).2 _ _ (Finset.subset_univ _)
            have hv2 : 0 ≤ v r (a.bundle r \ S) := (hv r).nonneg _
            have hcard : ((a.bundle r \ S).card : ℝ) ≤ ((a.bundle r).card : ℝ) :=
              by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset)
            unfold surplus; linarith
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        -- Bidder `i` gains at least `K - 1`
        have hdiff_ne : (S \ a.bundle i).Nonempty := Finset.sdiff_nonempty.mpr hsub
        have hcard_pos : (1 : ℝ) ≤ ((S \ a.bundle i).card : ℝ) :=
          by exact_mod_cast (Finset.card_pos.mpr hdiff_ne)
        have hi_gain : K - 1 ≤ surplus (u i) (b.bundle i) - surplus (u i) (a.bundle i) := by
          simp only [b, ↓reduceIte, hui]
          rw [hsurp_diff (a.bundle i)]
          have hc2 : (0 : ℝ) ≤ ((a.bundle i \ S).card : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hPhi_gain : Phi u b - Phi u a =
            (surplus (u i) (b.bundle i) - surplus (u i) (a.bundle i)) -
            (∑ r ∈ Finset.univ.erase i, surplus (u r) (a.bundle r) -
              ∑ r ∈ Finset.univ.erase i, surplus (u r) (b.bundle r)) -
            (pen (act b) - pen (act a)) := by
          unfold Phi
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          ring
        have hK_def : K = 10 * (n : ℝ) + (m : ℝ) + 12 + ∑ r ∈ Finset.univ.erase i, v r Finset.univ := rfl
        linarith [ha_opt b]

/-- **Theorem 1(6):** Every menu price `v_{-i} ↦ menuDelta(v_{-i}; S)` of `Δ_n` is globally
continuous on `V_mon^{n-1}`. -/
theorem theorem1_part6_menu_continuous {n m : ℕ} (hn : 2 ≤ n) (i : Fin n) (S : Finset (Fin m)) :
    MenuContinuousAt (menuDelta (m := m) hn) i S := by
  intro v hv ε hε
  by_cases hS : S = ∅
  · refine ⟨1, by norm_num, fun v' _ _ => ?_⟩
    simp [menuDelta, hS, hε]
  · -- `S ≠ ∅`: split on `M = max_{j ≠ i} U (v j)` relative to `10`
    let M := maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => U (v j))
    have hk_zero_iff : ∀ u : Profile n m,
        kOther u i = 0 ↔ ∀ j : Fin n, j ≠ i → U (u j) < 10 := by
      intro u
      rw [kOther, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h j hji
        by_contra hge
        exact h j (Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩⟩)
      · intro h j hj
        have hji := (Finset.mem_erase.mp hj).1
        have hge := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        linarith [h j hji]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    -- Helper: upper bound on `HDelta u i` when `∀ j ≠ i, U (u j) ≤ 10 + δ` (`δ ≥ 0`)
    have hH_upper : ∀ (u : Profile n m) (δ : ℝ), ProfileVMon u → 0 ≤ δ →
        (∀ j : Fin n, j ≠ i → U (u j) ≤ 10 + δ) →
        HDelta u i ≤ 10 + (n : ℝ) * δ := by
      intro u δ hu hδ hub
      apply maxVal_le
      intro b hb
      have hbi : b.bundle i = ∅ := (Finset.mem_filter.mp hb).2
      have hsum_le : ∑ j ∈ Finset.univ.erase i, surplus (u j) (b.bundle j) ≤
          (act b : ℝ) * (10 + δ) := by
        have hsub : actSet b ⊆ Finset.univ.erase i := by
          intro j hj
          have hne : b.bundle j ≠ ∅ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_erase.mpr ⟨fun h => hne (h ▸ hbi), Finset.mem_univ j⟩
        have hsplit : ∑ j ∈ Finset.univ.erase i, surplus (u j) (b.bundle j) =
            ∑ j ∈ actSet b, surplus (u j) (b.bundle j) := by
          symm
          apply Finset.sum_subset hsub
          intro j _ hjnot
          have hbe : b.bundle j = ∅ := by
            by_contra hne
            exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hbe, surplus, (hu j).1]
        rw [hsplit]
        have h1 : ∑ j ∈ actSet b, surplus (u j) (b.bundle j) ≤ ∑ _j ∈ actSet b, (10 + δ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp (hsub hj)).1
          exact le_trans (surplus_le_U (u j) (b.bundle j)) (hub j hji)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        exact h1
      have hPhi_le : PhiWithout u i b ≤ (act b : ℝ) * (10 + δ) - pen (act b) := by
        unfold PhiWithout
        rw [hbi, Finset.card_empty, Nat.cast_zero, sub_zero]
        linarith
      by_cases hact0 : act b = 0
      · rw [hact0, Nat.cast_zero, zero_mul, pen_zero, sub_zero] at hPhi_le
        nlinarith
      · have hact1 : 1 ≤ act b := Nat.pos_of_ne_zero hact0
        have hlin := linear_minus_pen_bound (act b) hact1 δ hδ
        have hrn : (act b : ℝ) ≤ (n : ℝ) := by
          have : act b ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        nlinarith
    -- Helper: `pDeltaII u i S ≤ |S| + HDelta u i`
    have hpII_le : ∀ (u : Profile n m), ProfileVMon u →
        pDeltaII u i S ≤ (S.card : ℝ) + HDelta u i := by
      intro u hu
      unfold pDeltaII
      have hmem : singleAlloc i S ∈ allocsWith i S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [singleAlloc]⟩
      have hle := le_maxVal (hs := allocsWith_nonempty i S) (score := PhiWithout u i) hmem
      rw [PhiWithout_singleAlloc hu i hS] at hle
      linarith
    rcases lt_trichotomy M 10 with hMlt | hMeq | hMgt
    · -- Case 1: `M < 10` (strictly inside `k_{-i} = 0`)
      let δ := min ((10 - M) / 2) (ε / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨δ, hδ_pos, fun v' hv' hclose => ?_⟩
      have hk0_v : kOther v i = 0 := (hk_zero_iff v).mpr (fun j hji =>
        lt_of_le_of_lt (le_maxVal (hs := erase_univ_nonempty hn i) (score := fun r => U (v r))
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) hMlt)
      have hk0_v' : kOther v' i = 0 := (hk_zero_iff v').mpr (fun j hji => by
        have hU := (abs_sub_lt_iff.mp (U_abs_sub_lt (hclose j hji))).1
        have hle : U (v j) ≤ M := le_maxVal (hs := erase_univ_nonempty hn i)
          (score := fun r => U (v r)) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        have hδ1 : δ ≤ (10 - M) / 2 := min_le_left _ _
        linarith)
      simp only [menuDelta, hS, ↓reduceIte, hk0_v, hk0_v']
      have hdiff_eq :
          ((S.card : ℝ) + gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v' j))))) -
          ((S.card : ℝ) + gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v j))))) =
          gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v' j)))) -
          gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v j)))) := by ring
      rw [hdiff_eq]
      have h1 := gInv_lipschitz i
        (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (U (v' j))))
        (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (U (v j))))
      have h2 : |maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (U (v' j))) -
          maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (U (v j)))| ≤
          (4 / 3 : ℝ) * δ := by
        apply maxVal_abs_sub_le
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        have hU := U_abs_sub_lt (hclose j hji)
        have hg := gScore_lipschitz j (U (v' j)) (U (v j))
        linarith
      have hδ2 : δ ≤ ε / 4 := min_le_right _ _
      linarith
    · -- Case 2: `M = 10` (THE BOUNDARY!)
      rcases exists_eq_maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => U (v j)) with
        ⟨j₀, hj₀, hj₀_eq⟩
      have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
      have hkv_pos : 1 ≤ kOther v i := by
        apply Finset.card_pos.mpr
        exact ⟨j₀, Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩⟩⟩
      have hkv_ne : kOther v i ≠ 0 := by omega
      have hmenu_v : menuDelta hn v i S = (S.card : ℝ) + 10 := by
        simp only [menuDelta, hS, ↓reduceIte, hkv_ne]
        apply le_antisymm
        · have hHu := hH_upper v 0 hv le_rfl (fun j hji => by
            have := le_maxVal (hs := erase_univ_nonempty hn i) (score := fun r => U (v r))
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            linarith)
          linarith [hpII_le v hv]
        · exact lemma1_pDeltaII_ge_card_add_ten hv hkv_pos hS
      let δ := ε / (4 * (n : ℝ))
      have hδ_pos : 0 < δ := by unfold δ; positivity
      refine ⟨δ, hδ_pos, fun v' hv' hclose => ?_⟩
      rw [hmenu_v]
      have hU_ub : ∀ j : Fin n, j ≠ i → U (v' j) ≤ 10 + δ := fun j hji => by
        have hU := (abs_sub_lt_iff.mp (U_abs_sub_lt (hclose j hji))).1
        have hle : U (v j) ≤ 10 := by
          rw [← hMeq]; exact le_maxVal (hs := erase_univ_nonempty hn i)
            (score := fun r => U (v r)) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        linarith
      by_cases hkv' : kOther v' i = 0
      · -- `v'` is on the `k_{-i} = 0` side
        simp only [menuDelta, hS, ↓reduceIte, hkv']
        have hdiff_eq :
            ((S.card : ℝ) + gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
              (fun j => gScore j (U (v' j))))) - ((S.card : ℝ) + 10) =
            gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
              (fun j => gScore j (U (v' j)))) - gInv i 10 := by rw [gInv_ten]; ring
        rw [hdiff_eq]
        have hM_le10 : maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v' j))) ≤ 10 := by
          apply maxVal_le
          intro j hj
          have hji := (Finset.mem_erase.mp hj).1
          exact le_of_lt ((gScore_lt_ten_iff j).mpr ((hk_zero_iff v').mp hkv' j hji))
        have hM_ge : 10 - (4 / 3 : ℝ) * δ ≤
            maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
              (fun j => gScore j (U (v' j))) := by
          have h1 := le_maxVal (hs := erase_univ_nonempty hn i)
            (score := fun j => gScore j (U (v' j))) hj₀
          have hU0 := U_abs_sub_lt (hclose j₀ hj₀i)
          have hlip := gScore_lipschitz j₀ (U (v' j₀)) (U (v j₀))
          have hval : gScore j₀ (U (v j₀)) = 10 := by
            rw [show U (v j₀) = 10 by linarith, gScore_ten]
          rw [hval] at hlip
          have h2 := (abs_sub_le_iff.mp hlip).2
          linarith
        have hM_abs : |maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v' j))) - 10| ≤ (4 / 3 : ℝ) * δ := by
          rw [abs_sub_le_iff]; constructor <;> linarith
        have hlip := gInv_lipschitz i
          (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (U (v' j)))) 10
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h4nδ : 4 * (n : ℝ) * δ = ε := by unfold δ; field_simp
        nlinarith
      · -- `v'` is on the `k_{-i} >= 1` side
        simp only [menuDelta, hS, ↓reduceIte, hkv']
        have hpos : 1 ≤ kOther v' i := Nat.pos_of_ne_zero hkv'
        have hlo := lemma1_pDeltaII_ge_card_add_ten hv' hpos hS
        have hhi := hpII_le v' hv'
        have hHu := hH_upper v' δ hv' (le_of_lt hδ_pos) hU_ub
        have h4nδ : 4 * (n : ℝ) * δ = ε := by unfold δ; field_simp
        rw [abs_sub_lt_iff]
        constructor <;> nlinarith
    · -- Case 3: `M > 10` (strictly inside `k_{-i} >= 1`)
      rcases exists_eq_maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => U (v j)) with
        ⟨j₀, hj₀, hj₀_eq⟩
      have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
      have hkv_ne : kOther v i ≠ 0 := by
        have hpos : 0 < kOther v i := Finset.card_pos.mpr
          ⟨j₀, Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩⟩⟩
        omega
      let δ := min ((M - 10) / 2) (ε / (3 * (n : ℝ)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      refine ⟨δ, hδ_pos, fun v' hv' hclose => ?_⟩
      have hkv'_ne : kOther v' i ≠ 0 := by
        have hU0 := (abs_sub_lt_iff.mp (U_abs_sub_lt (hclose j₀ hj₀i))).2
        have hδ1 : δ ≤ (M - 10) / 2 := min_le_left _ _
        have h10 : 10 ≤ U (v' j₀) := by linarith
        have hpos : 0 < kOther v' i := Finset.card_pos.mpr
          ⟨j₀, Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h10⟩⟩⟩
        omega
      simp only [menuDelta, hS, ↓reduceIte, hkv_ne, hkv'_ne]
      have hPhi_diff : ∀ b : Alloc n m, |PhiWithout v' i b - PhiWithout v i b| ≤ (n : ℝ) * δ := by
        intro b
        have heq : PhiWithout v' i b - PhiWithout v i b =
            ∑ j ∈ Finset.univ.erase i, (v' j (b.bundle j) - v j (b.bundle j)) := by
          unfold PhiWithout surplus
          have h1 : (∑ j ∈ Finset.univ.erase i, (v' j (b.bundle j) - (b.bundle j).card)) -
              (∑ j ∈ Finset.univ.erase i, (v j (b.bundle j) - (b.bundle j).card)) =
              ∑ j ∈ Finset.univ.erase i, (v' j (b.bundle j) - v j (b.bundle j)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)
          linarith
        rw [heq]
        have h1 : |∑ j ∈ Finset.univ.erase i, (v' j (b.bundle j) - v j (b.bundle j))| ≤
            ∑ j ∈ Finset.univ.erase i, |v' j (b.bundle j) - v j (b.bundle j)| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ j ∈ Finset.univ.erase i, |v' j (b.bundle j) - v j (b.bundle j)| ≤
            ∑ _j ∈ Finset.univ.erase i, δ :=
          Finset.sum_le_sum (fun j hj => le_of_lt (hclose j (Finset.mem_erase.mp hj).1 (b.bundle j)))
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := by
          have : (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        nlinarith
      have hH_diff : |HDelta v' i - HDelta v i| ≤ (n : ℝ) * δ :=
        maxVal_abs_sub_le (fun b _ => hPhi_diff b)
      have hS_diff : |maxVal (allocsWith i S) (allocsWith_nonempty i S) (PhiWithout v' i) -
          maxVal (allocsWith i S) (allocsWith_nonempty i S) (PhiWithout v i)| ≤ (n : ℝ) * δ :=
        maxVal_abs_sub_le (fun b _ => hPhi_diff b)
      have hp_abs : |pDeltaII v' i S - pDeltaII v i S| ≤ 2 * (n : ℝ) * δ := by
        unfold pDeltaII
        have h1 := abs_sub_le_iff.mp hH_diff
        have h2 := abs_sub_le_iff.mp hS_diff
        rw [abs_sub_le_iff]; constructor <;> linarith
      have hδ2 : δ ≤ ε / (3 * (n : ℝ)) := min_le_right _ _
      have h3n : 3 * (n : ℝ) * δ ≤ ε := by
        have hpos3 : 0 < 3 * (n : ℝ) := by positivity
        exact (le_div_iff₀' hpos3).mp hδ2
      nlinarith

/-- **Theorem 1(7):** Mechanism `Δ_n` is NOT a global affine maximizer on `int(V_mon)^n`
(exact Farkas certificate on `4(n - 1)` strictly monotone additive profiles). -/
theorem theorem1_part7_not_affine {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ¬ IsGlobalAffineMaximizer Alloc.bundle (fDelta (m := m) hn) := by
  rintro ⟨w, c, hw_nonneg, ⟨i_pos, hi_pos⟩, haff⟩
  let b0 : Fin n := ⟨0, by omega⟩
  let t0 : Fin m := ⟨0, by omega⟩
  -- For any `j != b0` and `(x, y) ∈ (0, 10)^2`, define the strictly monotone test profile `vTest j x y`
  let vTest : Fin n → ℝ → ℝ → Profile n m := fun j x y r =>
    if r = b0 then addVal (fun t => if t = t0 then 1 + x else 1 / 4)
    else if r = j then addVal (fun t => if t = t0 then 1 + y else 1 / 4)
    else addVal (fun _ => 1 / 4)
  have hTest_eval : ∀ (j : Fin n) (hj : j ≠ b0) (x y : ℝ),
      0 < x → x < 10 → 0 < y → y < 10 →
      ProfileIntVMon (vTest j x y) ∧
      (phiPL y < x → fDelta hn (vTest j x y) = singleAlloc b0 {t0}) ∧
      (x < phiPL y → fDelta hn (vTest j x y) = singleAlloc j {t0}) := by
    intro j hj x y hx0 hx10 hy0 hy10
    have hint : ProfileIntVMon (vTest j x y) := by
      intro r; dsimp [vTest]
      split_ifs
      · exact intVMon_addVal (fun t => by split_ifs <;> linarith)
      · exact intVMon_addVal (fun t => by split_ifs <;> linarith)
      · exact intVMon_addVal (fun _ => by norm_num)
    -- Helper: compute `bestBundle` and `U` for additive valuation with weight `1 + z` on `t0` and `1/4` elsewhere
    have hU_spike : ∀ z : ℝ, 0 < z →
        bestBundle (addVal (fun t : Fin m => if t = t0 then 1 + z else 1 / 4)) = {t0} ∧
        U (addVal (fun t : Fin m => if t = t0 then 1 + z else 1 / 4)) = z := by
      intro z hz
      let vz : Val m := addVal (fun t : Fin m => if t = t0 then 1 + z else 1 / 4)
      have hsurp_t0 : surplus vz {t0} = z := by simp [surplus, vz, addVal]
      have hstrict : ∀ S : Finset (Fin m), S ≠ {t0} → surplus vz S < surplus vz {t0} := by
        intro S hSne
        rw [hsurp_t0]
        by_cases ht0 : t0 ∈ S
        · have hS_eq : S = insert t0 (S.erase t0) := (Finset.insert_erase ht0).symm
          have hnot : t0 ∉ S.erase t0 := Finset.notMem_erase t0 S
          have her_ne : (S.erase t0).Nonempty := by
            by_contra hE
            rw [Finset.not_nonempty_iff_eq_empty] at hE
            rw [hE] at hS_eq
            exact hSne hS_eq
          have hcard_er : (1 : ℝ) ≤ ((S.erase t0).card : ℝ) :=
            by exact_mod_cast (Finset.card_pos.mpr her_ne)
          have hval : vz S = (1 + z) + (1 / 4 : ℝ) * ((S.erase t0).card : ℝ) := by
            unfold vz addVal
            conv_lhs => rw [hS_eq]
            rw [Finset.sum_insert hnot]
            simp only [↓reduceIte]
            have hs : ∑ t ∈ S.erase t0, (if t = t0 then 1 + z else (1 / 4 : ℝ)) =
                ∑ _t ∈ S.erase t0, (1 / 4 : ℝ) :=
              Finset.sum_congr rfl (fun t ht => by simp [(Finset.mem_erase.mp ht).1])
            rw [hs, Finset.sum_const, nsmul_eq_mul]; ring
          have hcard_S : (S.card : ℝ) = 1 + ((S.erase t0).card : ℝ) := by
            have h := Finset.card_erase_add_one ht0
            exact_mod_cast (by omega : S.card = 1 + (S.erase t0).card)
          unfold surplus; rw [hval, hcard_S]; linarith
        · have hval : vz S = (1 / 4 : ℝ) * (S.card : ℝ) := by
            unfold vz addVal
            have hs : ∑ t ∈ S, (if t = t0 then 1 + z else (1 / 4 : ℝ)) =
                ∑ _t ∈ S, (1 / 4 : ℝ) :=
              Finset.sum_congr rfl (fun t ht => by
                have hne : t ≠ t0 := fun h => ht0 (h ▸ ht)
                simp [hne])
            rw [hs, Finset.sum_const, nsmul_eq_mul]; ring
          have hc0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
          unfold surplus; rw [hval]; linarith
      have hbest : bestBundle vz = {t0} :=
        firstArgmax_eq_of_strict (bundleOrd m) Finset.univ Finset.univ_nonempty (surplus vz)
          (Finset.mem_univ {t0}) (fun S _ hSne => hstrict S hSne)
      exact ⟨hbest, by unfold U; rw [hbest, hsurp_t0]⟩
    have hU_flat : U (addVal (fun _ : Fin m => (1 / 4 : ℝ))) = 0 := by
      apply le_antisymm _ (U_nonneg (intVMon_addVal (fun _ => by norm_num)).toVMon)
      have hval : ∀ S : Finset (Fin m), surplus (addVal (fun _ : Fin m => (1 / 4 : ℝ))) S ≤ 0 := by
        intro S
        have hv : addVal (fun _ : Fin m => (1 / 4 : ℝ)) S = (1 / 4 : ℝ) * (S.card : ℝ) := by
          simp [addVal, mul_comm]
        have hc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        unfold surplus; linarith
      exact hval _
    have hUb0 : U (vTest j x y b0) = x := by
      simp only [vTest, ↓reduceIte]; exact (hU_spike x hx0).2
    have hBb0 : bestBundle (vTest j x y b0) = {t0} := by
      simp only [vTest, ↓reduceIte]; exact (hU_spike x hx0).1
    have hUj : U (vTest j x y j) = y := by
      simp only [vTest, hj, ↓reduceIte]; exact (hU_spike y hy0).2
    have hBj : bestBundle (vTest j x y j) = {t0} := by
      simp only [vTest, hj, ↓reduceIte]; exact (hU_spike y hy0).1
    have hUr : ∀ r : Fin n, r ≠ b0 → r ≠ j → U (vTest j x y r) = 0 := fun r hr0 hrj => by
      simp only [vTest, hr0, hrj, ↓reduceIte]; exact hU_flat
    have hk0 : kCount (vTest j x y) = 0 := by
      rw [kCount, highSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      by_cases hr0 : r = b0
      · subst hr0; rw [hUb0]; linarith
      · by_cases hrj : r = j
        · subst hrj; rw [hUj]; linarith
        · rw [hUr r hr0 hrj]; norm_num
    have hj_val : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hgb0 : gScore b0 (U (vTest j x y b0)) = x := by simp [gScore, b0, hUb0]
    have hgj : gScore j (U (vTest j x y j)) = phiPL y := by simp [gScore, hj_val, hUj]
    have hgr : ∀ r : Fin n, r ≠ b0 → r ≠ j → gScore r (U (vTest j x y r)) = 0 := fun r hr0 hrj => by
      rw [hUr r hr0 hrj, gScore_zero]
    have hphi_pos : 0 < phiPL y := by rw [← phiPL_zero]; exact phiPL_strictMono hy0
    refine ⟨hint, ?_, ?_⟩
    · intro hlt
      have hwin : bestBidderDelta hn (vTest j x y) = b0 := by
        haveI : Nonempty (Fin n) := ⟨b0⟩
        apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
          (fun r => gScore r (U (vTest j x y r))) (Finset.mem_univ b0)
        intro r _ hrb0
        rw [hgb0]
        by_cases hrj : r = j
        · subst hrj; rw [hgj]; exact hlt
        · rw [hgr r hrb0 hrj]; exact hx0
      unfold fDelta
      simp only [hk0, Nat.zero_le, ↓reduceIte, hwin, hUb0, not_le.mpr hx0, hBb0]
    · intro hlt
      have hwin : bestBidderDelta hn (vTest j x y) = j := by
        haveI : Nonempty (Fin n) := ⟨b0⟩
        apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
          (fun r => gScore r (U (vTest j x y r))) (Finset.mem_univ j)
        intro r _ hrj
        rw [hgj]
        by_cases hrb0 : r = b0
        · subst hrb0; rw [hgb0]; exact hlt
        · rw [hgr r hrb0 hrj]; exact hphi_pos
      unfold fDelta
      simp only [hk0, Nat.zero_le, ↓reduceIte, hwin, hUj, not_le.mpr hy0, hBj]
  -- Helper: evaluate affine score of `singleAlloc k {t0}` on any profile
  have haff_single : ∀ (v : Profile n m) (hv : ProfileIntVMon v) (k : Fin n),
      (∑ r : Fin n, w r * v r ((singleAlloc k {t0}).bundle r)) + c (singleAlloc k {t0}) =
        w k * v k {t0} + c (singleAlloc k {t0}) := by
    intro v hv k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hzero : ∑ r ∈ Finset.univ.erase k, w r * v r ((singleAlloc k {t0}).bundle r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      simp [singleAlloc, hrk, (hv r).1]
    rw [hzero, add_zero]; simp [singleAlloc]
  -- Farkas elimination for every `j ≠ b0`: forces `w b0 = 0` and `w j = 0`
  have hzero_pair : ∀ j : Fin n, j ≠ b0 → w b0 = 0 ∧ w j = 0 := by
    intro j hj
    let e0 := singleAlloc b0 {t0}
    let ej := singleAlloc j {t0}
    have h4 : ∀ (x y : ℝ), 0 < x → x < 10 → 0 < y → y < 10 →
        (phiPL y < x → w j * (1 + y) + c ej ≤ w b0 * (1 + x) + c e0) ∧
        (x < phiPL y → w b0 * (1 + x) + c e0 ≤ w j * (1 + y) + c ej) := by
      intro x y hx0 hx10 hy0 hy10
      rcases hTest_eval j hj x y hx0 hx10 hy0 hy10 with ⟨hint, hwin0, hwinj⟩
      have hvb0 : vTest j x y b0 {t0} = 1 + x := by simp [vTest, addVal]
      have hvj : vTest j x y j {t0} = 1 + y := by simp [vTest, hj, addVal]
      constructor
      · intro hlt
        have h := haff (vTest j x y) hint ej
        rw [hwin0 hlt, haff_single _ hint b0, haff_single _ hint j, hvb0, hvj] at h
        exact h
      · intro hlt
        have h := haff (vTest j x y) hint e0
        rw [hwinj hlt, haff_single _ hint b0, haff_single _ hint j, hvb0, hvj] at h
        exact h
    have hi1 : w j * 3 + c ej ≤ w b0 * (21 / 10 : ℝ) + c e0 := by
      have := (h4 (11 / 10) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
        (by rw [phiPL_two]; norm_num)
      linarith
    have hi2 : w b0 * (19 / 10 : ℝ) + c e0 ≤ w j * 3 + c ej := by
      have := (h4 (9 / 10) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
        (by rw [phiPL_two]; norm_num)
      linarith
    have hi3 : w j * 5 + c ej ≤ w b0 * (31 / 10 : ℝ) + c e0 := by
      have := (h4 (21 / 10) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
        (by rw [phiPL_four]; norm_num)
      linarith
    have hi4 : w b0 * (69 / 10 : ℝ) + c e0 ≤ w j * 8 + c ej := by
      have := (h4 (59 / 10) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
        (by rw [phiPL_seven]; norm_num)
      linarith
    have hwb0_nonneg : 0 ≤ w b0 := hw_nonneg b0
    have hwj_nonneg : 0 ≤ w j := hw_nonneg j
    constructor <;> linarith
  -- Contradict `0 < w i_pos`
  by_cases hi0 : i_pos = b0
  · let b1 : Fin n := ⟨1, by omega⟩
    have hb1 : b1 ≠ b0 := fun h => by
      have := congrArg Fin.val h; dsimp [b1, b0] at this; omega
    have hz := (hzero_pair b1 hb1).1
    rw [hi0] at hi_pos; linarith
  · have hz := (hzero_pair i_pos hi0).2
    linarith

/-- **Main Disproof of FE-309 (`specs/309.md`):** For every `n >= 2` and `m >= 3`
(indeed every `m >= 1`), there exists an explicit deterministic combinatorial auction `(f, p)`
on `V_mon^n` that is NOT a global affine maximizer on `int(V_mon)^n`, while simultaneously
satisfying DSIC, IR, NPT, zero payment for `∅`, onto `Alloc n m`, strong interior surjectivity
on `int(V_mon)^n`, exact ANB, exact Monotone Weak-IIA, full Player Decisiveness, and globally
continuous menus. -/
theorem fe309_disproof {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    ∃ (f : Profile n m → Alloc n m) (p : Profile n m → Fin n → ℝ)
      (menu : Profile n m → Fin n → Finset (Fin m) → ℝ),
      IsDSIC Alloc.bundle f p ∧
      IsIR Alloc.bundle f p ∧
      IsNPT p ∧
      ZeroEmptyPay Alloc.bundle f p ∧
      IsOnto f ∧
      StronglyOntoInt f ∧
      IsANB Alloc.bundle f ∧
      IsMonotoneWeakIIA Alloc.bundle f ∧
      IsPlayerDecisive Alloc.bundle f ∧
      MenuIndep menu ∧
      (∀ v, ProfileVMon v → ∀ i, p v i = menu v i ((f v).bundle i)) ∧
      (∀ v, ProfileVMon v → ∀ i S, v i S - menu v i S ≤ v i ((f v).bundle i) - p v i) ∧
      (∀ i S, MenuContinuousAt menu i S) ∧
      ¬ IsGlobalAffineMaximizer Alloc.bundle f := by
  have hm1 : 1 ≤ m := by omega
  rcases theorem1_part1_dsic_ir_npt (m := m) hn with ⟨hdsic, hir, hnpt, hzero⟩
  have hstrong := theorem1_part2_strongly_onto (m := m) hn
  exact ⟨fDelta hn, pDelta hn, menuDelta hn,
    hdsic, hir, hnpt, hzero, hstrong.toIsOnto, hstrong,
    theorem1_part3_anb hn,
    theorem1_part4_monotone_weak_iia hn,
    theorem1_part5_player_decisive hn,
    menuDelta_indep hn,
    fun v hv i => (delta_menu_rationalizes hn hv i).2.2.1,
    fun v hv i S => (delta_menu_rationalizes hn hv i).2.2.2 S,
    theorem1_part6_menu_continuous hn,
    theorem1_part7_not_affine hn hm1⟩

/-! ## Section 7: Mechanism `Γ_n` on Complete Allocations `FullAlloc n m` and Lemma 2 -/

/-- Bundle projection for `FullAlloc n m`. -/
def fullBundle {n m : ℕ} (a : FullAlloc n m) : Fin n → Finset (Fin m) :=
  a.toAlloc.bundle

/-- Single-winner complete allocation giving all items `Finset.univ` to bidder `i`. -/
def singleFullAlloc {n m : ℕ} (i : Fin n) : FullAlloc n m where
  toAlloc := singleAlloc i Finset.univ
  cover t := ⟨i, by simp [singleAlloc]⟩

private lemma singleFullAlloc_bundle_self {n m : ℕ} (i : Fin n) :
    (singleFullAlloc (m := m) i).toAlloc.bundle i = Finset.univ :=
  singleAlloc_bundle_self i Finset.univ

private lemma singleFullAlloc_bundle_ne {n m : ℕ} {i j : Fin n} (hji : j ≠ i) :
    (singleFullAlloc (m := m) i).toAlloc.bundle j = ∅ :=
  singleAlloc_bundle_ne hji Finset.univ

private lemma fullAlloc_nonempty {n m : ℕ} (hn : 2 ≤ n) :
    (Finset.univ : Finset (FullAlloc n m)).Nonempty :=
  ⟨singleFullAlloc ⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma act_singleFullAlloc {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    act (singleFullAlloc (m := m) i).toAlloc = 1 := by
  have huniv : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have hm0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [h] at hm0; exact Finset.notMem_empty _ hm0
  exact act_single i huniv

private lemma fullAlloc_act_pos {n m : ℕ} (hm : 1 ≤ m) (a : FullAlloc n m) :
    1 ≤ act a.toAlloc := by
  rcases a.cover ⟨0, by omega⟩ with ⟨i, hi⟩
  have hine : a.toAlloc.bundle i ≠ ∅ := fun h => by rw [h] at hi; exact Finset.notMem_empty _ hi
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hine⟩⟩

private lemma fullAlloc_eq_singleFullAlloc_of_act_one {n m : ℕ} {a : FullAlloc n m}
    (hact : act a.toAlloc = 1) :
    ∃ i : Fin n, a = singleFullAlloc i := by
  rcases Finset.card_eq_one.mp hact with ⟨i, hiset⟩
  refine ⟨i, FullAlloc.ext (Alloc.ext (funext fun r => ?_))⟩
  by_cases hri : r = i
  · subst hri
    rw [singleFullAlloc_bundle_self]
    ext t
    simp only [Finset.mem_univ, iff_true]
    rcases a.cover t with ⟨k, hkt⟩
    have hkne : a.toAlloc.bundle k ≠ ∅ := fun h => by rw [h] at hkt; exact Finset.notMem_empty _ hkt
    have hk_mem : k ∈ actSet a.toAlloc := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
    rw [hiset, Finset.mem_singleton] at hk_mem
    exact hk_mem ▸ hkt
  · rw [singleFullAlloc_bundle_ne hri]
    by_contra hrne
    have hr_mem : r ∈ actSet a.toAlloc := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩
    rw [hiset, Finset.mem_singleton] at hr_mem
    exact hri hr_mem

/-- Transfer bidder `i`'s bundle in `a` to bidder `j ≠ i`, preserving completeness. -/
def transferBidder {n m : ℕ} (a : FullAlloc n m) (i j : Fin n) (hij : i ≠ j) : FullAlloc n m where
  toAlloc := {
    bundle := fun k =>
      if k = i then ∅
      else if k = j then a.toAlloc.bundle j ∪ a.toAlloc.bundle i
      else a.toAlloc.bundle k
    disjoint := fun r s hrs => by
      by_cases hr : r = i
      · simp [hr]
      · by_cases hs : s = i
        · simp [hs]
        · by_cases hrj : r = j
          · subst hrj
            have hsj : s ≠ r := Ne.symm hrs
            simp only [hr, hs, ↓reduceIte, hsj]
            exact Finset.disjoint_union_left.mpr
              ⟨a.toAlloc.disjoint r s hrs, a.toAlloc.disjoint i s (Ne.symm hs)⟩
          · by_cases hsj : s = j
            · subst hsj
              simp only [hr, hs, hrj, ↓reduceIte]
              exact Finset.disjoint_union_right.mpr
                ⟨a.toAlloc.disjoint r s hrs, a.toAlloc.disjoint r i hr⟩
            · simp only [hr, hs, hrj, hsj, ↓reduceIte]
              exact a.toAlloc.disjoint r s hrs
  }
  cover t := by
    rcases a.cover t with ⟨k, hkt⟩
    by_cases hki : k = i
    · refine ⟨j, ?_⟩
      simp only [Ne.symm hij, ↓reduceIte, Finset.mem_union]
      exact Or.inr (hki ▸ hkt)
    · by_cases hkj : k = j
      · refine ⟨j, ?_⟩
        simp only [Ne.symm hij, ↓reduceIte, Finset.mem_union]
        exact Or.inl (hkj ▸ hkt)
      · exact ⟨k, by simp [hki, hkj, hkt]⟩

private lemma transferBidder_bundle_i {n m : ℕ} (a : FullAlloc n m) {i j : Fin n} (hij : i ≠ j) :
    (transferBidder a i j hij).toAlloc.bundle i = ∅ := if_pos rfl

private lemma transferBidder_bundle_j {n m : ℕ} (a : FullAlloc n m) {i j : Fin n} (hij : i ≠ j) :
    (transferBidder a i j hij).toAlloc.bundle j = a.toAlloc.bundle j ∪ a.toAlloc.bundle i := by
  simp [transferBidder, Ne.symm hij]

private lemma transferBidder_bundle_other {n m : ℕ} (a : FullAlloc n m) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    (transferBidder a i j hij).toAlloc.bundle k = a.toAlloc.bundle k := by
  simp [transferBidder, hki, hkj]

private lemma actSet_transferBidder {n m : ℕ} {a : FullAlloc n m} {i j : Fin n} (hij : i ≠ j)
    (hj : a.toAlloc.bundle j ≠ ∅) :
    actSet (transferBidder a i j hij).toAlloc = (actSet a.toAlloc).erase i := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [actSet, transferBidder_bundle_i]
  · by_cases hkj : k = j
    · subst hkj
      have hunion_ne : a.toAlloc.bundle k ∪ a.toAlloc.bundle i ≠ ∅ := by
        intro h
        exact hj (Finset.union_eq_empty.mp h).1
      simp [actSet, hki, transferBidder_bundle_j, hj, hunion_ne]
    · simp [actSet, hki, transferBidder_bundle_other a hij hki hkj]

private lemma act_eq_act_transferBidder_succ {n m : ℕ} {a : FullAlloc n m} {i j : Fin n}
    (hij : i ≠ j) (hi : a.toAlloc.bundle i ≠ ∅) (hj : a.toAlloc.bundle j ≠ ∅) :
    act a.toAlloc = act (transferBidder a i j hij).toAlloc + 1 := by
  rw [act, act, actSet_transferBidder hij hj]
  have hmem : i ∈ actSet a.toAlloc := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact (Finset.card_erase_add_one hmem).symm

/-- Pairwise-penalized complete-allocation VCG objective `Φ_full(a; v)`. -/
def PhiFull {n m : ℕ} (v : Profile n m) (a : FullAlloc n m) : ℝ :=
  (∑ i : Fin n, v i (a.toAlloc.bundle i)) - pen (act a.toAlloc)

/-- Objective `Φ_full(a; v) - v_i(a_i)`, manifestly independent of `v_i`. -/
def PhiFullWithout {n m : ℕ} (v : Profile n m) (i : Fin n) (a : FullAlloc n m) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, v j (a.toAlloc.bundle j)) - pen (act a.toAlloc)

private lemma PhiFull_eq_add_without {n m : ℕ} (v : Profile n m) (i : Fin n) (a : FullAlloc n m) :
    PhiFull v a = v i (a.toAlloc.bundle i) + PhiFullWithout v i a := by
  unfold PhiFull PhiFullWithout
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

private lemma PhiFullWithout_congr {n m : ℕ} {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) (a : FullAlloc n m) :
    PhiFullWithout v i a = PhiFullWithout v' i a := by
  unfold PhiFullWithout
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_erase.mp hj).1])

private lemma PhiFull_singleFullAlloc {n m : ℕ} (hm : 1 ≤ m) {v : Profile n m} (hv : ProfileVMon v)
    (i : Fin n) : PhiFull v (singleFullAlloc i) = v i Finset.univ := by
  unfold PhiFull
  rw [act_singleFullAlloc hm i, pen_one, sub_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hzero : ∑ j ∈ Finset.univ.erase i, v j ((singleFullAlloc i).toAlloc.bundle j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [singleFullAlloc_bundle_ne (Finset.mem_erase.mp hj).1, (hv j).1]
  rw [hzero, add_zero, singleFullAlloc_bundle_self]

private lemma PhiFullWithout_singleFullAlloc_self {n m : ℕ} (hm : 1 ≤ m) {v : Profile n m}
    (hv : ProfileVMon v) (i : Fin n) :
    PhiFullWithout v i (singleFullAlloc i) = 0 := by
  have h1 := PhiFull_eq_add_without v i (singleFullAlloc i)
  have h2 := PhiFull_singleFullAlloc hm hv i
  rw [singleFullAlloc_bundle_self] at h1
  linarith

private lemma PhiFull_transferBidder_ge {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    {a : FullAlloc n m} {i j : Fin n} (hij : i ≠ j)
    (hi : a.toAlloc.bundle i ≠ ∅) (hj : a.toAlloc.bundle j ≠ ∅) :
    10 * (act (transferBidder a i j hij).toAlloc : ℝ) - v i (a.toAlloc.bundle i) ≤
      PhiFull v (transferBidder a i j hij) - PhiFull v a := by
  unfold PhiFull
  have hact := act_eq_act_transferBidder_succ hij hi hj
  have hpen : pen (act a.toAlloc) - pen (act (transferBidder a i j hij).toAlloc) =
      10 * (act (transferBidder a i j hij).toAlloc : ℝ) := by
    rw [hact]; exact pen_succ _
  have hj_mono : v j (a.toAlloc.bundle j) ≤ v j (a.toAlloc.bundle j ∪ a.toAlloc.bundle i) :=
    (hv j).2 _ _ Finset.subset_union_left
  have hsum_diff :
      (∑ k : Fin n, v k ((transferBidder a i j hij).toAlloc.bundle k)) -
        (∑ k : Fin n, v k (a.toAlloc.bundle k)) =
      (v j (a.toAlloc.bundle j ∪ a.toAlloc.bundle i) - v j (a.toAlloc.bundle j)) -
        v i (a.toAlloc.bundle i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_in, ← Finset.add_sum_erase _ _ hj_in]
    have hrest :
        ∑ k ∈ (Finset.univ.erase i).erase j, v k ((transferBidder a i j hij).toAlloc.bundle k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, v k (a.toAlloc.bundle k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [transferBidder_bundle_other a hij hki hkj]
    rw [hrest, transferBidder_bundle_i, transferBidder_bundle_j, (hv i).1]
    ring
  linarith

private lemma PhiFullWithout_transferBidder_ge {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    {a : FullAlloc n m} {i j : Fin n} (hij : i ≠ j)
    (hi : a.toAlloc.bundle i ≠ ∅) (hj : a.toAlloc.bundle j ≠ ∅) :
    10 * (act (transferBidder a i j hij).toAlloc : ℝ) ≤
      PhiFullWithout v i (transferBidder a i j hij) - PhiFullWithout v i a := by
  have h1 := PhiFull_transferBidder_ge hv hij hi hj
  rw [PhiFull_eq_add_without v i (transferBidder a i j hij), PhiFull_eq_add_without v i a,
      transferBidder_bundle_i, (hv i).1, zero_add] at h1
  linarith

/-- Set of bidders with grand-bundle valuation `v_i(M) >= 10`. -/
def highSetFull {n m : ℕ} (v : Profile n m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 10 ≤ v i Finset.univ)

/-- Count `k_full(v) = |{i : v_i(M) >= 10}|`. -/
def kFull {n m : ℕ} (v : Profile n m) : ℕ := (highSetFull v).card

/-- Count `k_full_{-i}(v) = |{j != i : v_j(M) >= 10}|`. -/
def kFullOther {n m : ℕ} (v : Profile n m) (i : Fin n) : ℕ := ((highSetFull v).erase i).card

private lemma kFull_eq_kFullOther_add {n m : ℕ} (v : Profile n m) (i : Fin n) :
    kFull v = kFullOther v i + if 10 ≤ v i Finset.univ then 1 else 0 := by
  unfold kFull kFullOther
  by_cases hi : 10 ≤ v i Finset.univ
  · have hmem : i ∈ highSetFull v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simp only [hi, ↓reduceIte]
    exact (Finset.card_erase_add_one hmem).symm
  · have hnot : i ∉ highSetFull v := by simp [highSetFull, hi]
    simp only [hi, ↓reduceIte, add_zero]
    rw [Finset.erase_eq_of_notMem hnot]

private lemma kFullOther_congr {n m : ℕ} {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) : kFullOther v i = kFullOther v' i := by
  unfold kFullOther
  congr 1; ext j
  simp only [Finset.mem_erase, highSetFull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [← h j hji]; exact hj⟩
  · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [h j hji]; exact hj⟩

/-- Complete allocations assigning bundle `S` to bidder `i`. -/
def fullAllocsWith {n m : ℕ} (i : Fin n) (S : Finset (Fin m)) : Finset (FullAlloc n m) :=
  Finset.univ.filter (fun b => b.toAlloc.bundle i = S)

private lemma fullAllocsWith_nonempty {n m : ℕ} (hn : 2 ≤ n) (i : Fin n) (S : Finset (Fin m)) :
    (fullAllocsWith i S).Nonempty := by
  rcases erase_univ_nonempty hn i with ⟨j, hj⟩
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  let b : FullAlloc n m := {
    toAlloc := {
      bundle := fun k => if k = i then S else if k = j then Finset.univ \ S else ∅
      disjoint := fun r s hrs => by
        by_cases hr : r = i
        · subst hr
          have hsr : s ≠ r := Ne.symm hrs
          by_cases hsj : s = j
          · subst hsj; simp only [↓reduceIte, hsr]; exact Finset.disjoint_sdiff
          · simp [hsr, hsj]
        · by_cases hs : s = i
          · subst hs
            by_cases hrj : r = j
            · subst hrj; simp only [hr, ↓reduceIte]; exact Finset.disjoint_sdiff.symm
            · simp [hr, hrj]
          · by_cases hrj : r = j
            · subst hrj
              have hsr : s ≠ r := Ne.symm hrs
              simp [hr, hs, hsr]
            · simp [hr, hrj]
    }
    cover t := by
      by_cases ht : t ∈ S
      · exact ⟨i, by simp [ht]⟩
      · exact ⟨j, by simp [hji, ht]⟩
  }
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, by simp [b]⟩⟩

/-- Baseline VCG value `H_i^{full}(v_{-i}) = max_{b ∈ FullAlloc : b_i = ∅} Φ_full(b; v_{-i})`. -/
def HGamma {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (i : Fin n) : ℝ :=
  maxVal (fullAllocsWith i ∅) (fullAllocsWith_nonempty hn i ∅) (PhiFullWithout v i)

/-- Region II complete-allocation VCG menu price `p_i^{Γ,II}(v_{-i}; S)`. -/
def pGammaII {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  HGamma hn v i - maxVal (fullAllocsWith i S) (fullAllocsWith_nonempty hn i S) (PhiFullWithout v i)

private lemma pGammaII_empty {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (i : Fin n) :
    pGammaII hn v i ∅ = 0 := by
  unfold pGammaII HGamma; ring

private lemma HGamma_congr {n m : ℕ} (hn : 2 ≤ n) {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) : HGamma hn v i = HGamma hn v' i :=
  maxVal_congr (fun a _ => PhiFullWithout_congr h a)

private lemma pGammaII_congr {n m : ℕ} (hn : 2 ≤ n) {v v' : Profile n m} {i : Fin n}
    (h : ∀ j : Fin n, j ≠ i → v j = v' j) (S : Finset (Fin m)) :
    pGammaII hn v i S = pGammaII hn v' i S := by
  unfold pGammaII
  rw [HGamma_congr hn h, maxVal_congr (fun a _ => PhiFullWithout_congr h a)]

private lemma pGammaII_univ {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {v : Profile n m}
    (hv : ProfileVMon v) (i : Fin n) :
    pGammaII hn v i Finset.univ = HGamma hn v i := by
  have huniq : ∀ b : FullAlloc n m, b ∈ fullAllocsWith i Finset.univ → b = singleFullAlloc i := by
    intro b hb
    have hbi : b.toAlloc.bundle i = Finset.univ := (Finset.mem_filter.mp hb).2
    apply FullAlloc.ext; apply Alloc.ext; funext r
    by_cases hri : r = i
    · subst hri; rw [hbi, singleFullAlloc_bundle_self]
    · rw [singleFullAlloc_bundle_ne hri]
      have hdisj := b.toAlloc.disjoint r i hri
      rw [hbi] at hdisj
      exact Finset.disjoint_right.mp hdisj |> fun h => by
        ext t; simp only [Finset.notMem_empty, iff_false]
        exact fun ht => h (Finset.mem_univ t) ht
  have hmax0 : maxVal (fullAllocsWith i Finset.univ) (fullAllocsWith_nonempty hn i Finset.univ)
      (PhiFullWithout v i) = 0 := by
    apply le_antisymm
    · apply maxVal_le; intro b hb
      rw [huniq b hb, PhiFullWithout_singleFullAlloc_self hm hv i]
    · have hmem : singleFullAlloc (m := m) i ∈ fullAllocsWith i Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleFullAlloc_bundle_self i⟩
      have hle := le_maxVal (hs := fullAllocsWith_nonempty hn i Finset.univ)
        (score := PhiFullWithout v i) hmem
      rw [PhiFullWithout_singleFullAlloc_self hm hv i] at hle
      exact hle
  unfold pGammaII; rw [hmax0, sub_zero]

/-- **Lemma 2(1)–(2) (Complete-Allocation Origin-Shielding):** Every active bidder in an optimal
multi-bidder complete allocation satisfies `v_i(a_i) >= 10 * (r - 1) >= 10`. -/
lemma lemma2_origin_shielding {n m : ℕ} {v : Profile n m} (hv : ProfileVMon v)
    {a : FullAlloc n m} (ha : ∀ b : FullAlloc n m, PhiFull v b ≤ PhiFull v a)
    (hr : 2 ≤ act a.toAlloc) {i : Fin n} (hi : a.toAlloc.bundle i ≠ ∅) :
    10 * ((act a.toAlloc : ℝ) - 1) ≤ v i (a.toAlloc.bundle i) ∧ 10 ≤ v i Finset.univ := by
  have hex : ∃ j ∈ actSet a.toAlloc, j ≠ i := by
    by_contra hall; push Not at hall
    have hsub : actSet a.toAlloc ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (hall j hj)
    have hle := Finset.card_le_card hsub
    simp at hle; unfold act at hr; omega
  rcases hex with ⟨j, hj_mem, hji⟩
  have hj : a.toAlloc.bundle j ≠ ∅ := (Finset.mem_filter.mp hj_mem).2
  have hstep := PhiFull_transferBidder_ge hv (Ne.symm hji) hi hj
  have hle := ha (transferBidder a i j (Ne.symm hji))
  have hact := act_eq_act_transferBidder_succ (Ne.symm hji) hi hj
  have hcast : (act (transferBidder a i j (Ne.symm hji)).toAlloc : ℝ) = (act a.toAlloc : ℝ) - 1 := by
    have : (act a.toAlloc : ℝ) = (act (transferBidder a i j (Ne.symm hji)).toAlloc : ℝ) + 1 :=
      by exact_mod_cast hact
    linarith
  have h1 : 10 * ((act a.toAlloc : ℝ) - 1) ≤ v i (a.toAlloc.bundle i) := by linarith
  have hr2 : (2 : ℝ) ≤ (act a.toAlloc : ℝ) := by exact_mod_cast hr
  have hmono : v i (a.toAlloc.bundle i) ≤ v i Finset.univ := (hv i).2 _ _ (Finset.subset_univ _)
  exact ⟨h1, by linarith⟩

/-- **Lemma 2(3a):** When `k_full_{-i}(v) = 1` with unique `j₀ ≠ i` having `v_{j₀}(M) >= 10`,
`H_i^{full}(v_{-i}) = v_{j₀}(M)` and `singleFullAlloc j₀` is the unique maximizer with `b_i = ∅`. -/
lemma lemma2_kFullOther_one_H {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {v : Profile n m}
    (hv : ProfileVMon v) {i j₀ : Fin n} (hj₀i : j₀ ≠ i)
    (hhigh : (highSetFull v).erase i = {j₀}) :
    10 ≤ v j₀ Finset.univ ∧
    HGamma hn v i = v j₀ Finset.univ ∧
    ∀ b : FullAlloc n m, b.toAlloc.bundle i = ∅ → PhiFullWithout v i b = v j₀ Finset.univ →
      b = singleFullAlloc j₀ := by
  have hj₀_mem : j₀ ∈ (highSetFull v).erase i := by rw [hhigh]; exact Finset.mem_singleton_self j₀
  have hj₀_ge : 10 ≤ v j₀ Finset.univ := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀_mem).2).2
  have hother_lt : ∀ r : Fin n, r ≠ i → r ≠ j₀ → v r Finset.univ < 10 := by
    intro r hri hrj
    by_contra hge
    have hr_mem : r ∈ (highSetFull v).erase i :=
      Finset.mem_erase.mpr ⟨hri, Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_lt.mp hge⟩⟩
    rw [hhigh, Finset.mem_singleton] at hr_mem
    exact hrj hr_mem
  have hPhi_eq : ∀ b : FullAlloc n m, b.toAlloc.bundle i = ∅ → PhiFullWithout v i b = PhiFull v b :=
    fun b hb => by
      have h1 := PhiFull_eq_add_without v i b
      rw [hb, (hv i).1, zero_add] at h1; exact h1.symm
  have hbound : ∀ b : FullAlloc n m, b.toAlloc.bundle i = ∅ →
      PhiFullWithout v i b ≤ v j₀ Finset.univ ∧
      (PhiFullWithout v i b = v j₀ Finset.univ → b = singleFullAlloc j₀) := by
    intro b hbi
    suffices ∀ k : ℕ, ∀ c : FullAlloc n m, act c.toAlloc = k → c.toAlloc.bundle i = ∅ →
        PhiFullWithout v i c ≤ v j₀ Finset.univ ∧
        (PhiFullWithout v i c = v j₀ Finset.univ → c = singleFullAlloc j₀) by
      exact this (act b.toAlloc) b rfl hbi
    intro k
    induction k with
    | zero =>
      intro c hc _
      have := fullAlloc_act_pos hm c; omega
    | succ k ih =>
      intro c hc hci
      by_cases hk : k = 0
      · subst hk
        rcases fullAlloc_eq_singleFullAlloc_of_act_one hc with ⟨r, rfl⟩
        have hri : r ≠ i := by
          intro hEq; subst hEq
          have huniv : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
            intro h
            have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
            rw [h] at h0; exact Finset.notMem_empty _ h0
          rw [singleFullAlloc_bundle_self] at hci; exact huniv hci
        rw [hPhi_eq _ hci, PhiFull_singleFullAlloc hm hv r]
        by_cases hrj : r = j₀
        · subst hrj; exact ⟨le_rfl, fun _ => rfl⟩
        · have hlt : v r Finset.univ < v j₀ Finset.univ := by linarith [hother_lt r hri hrj]
          exact ⟨le_of_lt hlt, fun hEq => absurd hEq (ne_of_lt hlt)⟩
      · have hc_card : (actSet c.toAlloc).card = k + 1 := hc
        have hge2 : 2 ≤ (actSet c.toAlloc).card := by omega
        have hex1 : ∃ r ∈ actSet c.toAlloc, r ≠ j₀ := by
          by_contra hall; push Not at hall
          have hsub : actSet c.toAlloc ⊆ {j₀} := fun r hr => Finset.mem_singleton.mpr (hall r hr)
          have := Finset.card_le_card hsub; simp at this; omega
        rcases hex1 with ⟨r, hr_mem, hrj⟩
        have hex2 : ∃ s ∈ actSet c.toAlloc, s ≠ r := by
          by_contra hall; push Not at hall
          have hsub : actSet c.toAlloc ⊆ {r} := fun s hs => Finset.mem_singleton.mpr (hall s hs)
          have := Finset.card_le_card hsub; simp at this; omega
        rcases hex2 with ⟨s, hs_mem, hsr⟩
        have hr_ne : c.toAlloc.bundle r ≠ ∅ := (Finset.mem_filter.mp hr_mem).2
        have hs_ne : c.toAlloc.bundle s ≠ ∅ := (Finset.mem_filter.mp hs_mem).2
        have hri : r ≠ i := fun h => hr_ne (h ▸ hci)
        have hsi : s ≠ i := fun h => hs_ne (h ▸ hci)
        let c' := transferBidder c r s (Ne.symm hsr)
        have hact' : act c'.toAlloc = k := by
          have := act_eq_act_transferBidder_succ (Ne.symm hsr) hr_ne hs_ne
          dsimp only [c']; omega
        have hc'_i : c'.toAlloc.bundle i = ∅ := by
          rw [transferBidder_bundle_other c (Ne.symm hsr) (Ne.symm hri) (Ne.symm hsi)]; exact hci
        have hstep := PhiFull_transferBidder_ge hv (Ne.symm hsr) hr_ne hs_ne
        have hkpos : (1 : ℝ) ≤ (act c'.toAlloc : ℝ) := by
          rw [hact']; exact_mod_cast (Nat.pos_of_ne_zero hk)
        have hvr_le : v r (c.toAlloc.bundle r) ≤ v r Finset.univ := (hv r).2 _ _ (Finset.subset_univ _)
        have hstrict : PhiFull v c < PhiFull v c' := by linarith [hother_lt r hri hrj]
        have hih := (ih c' hact' hc'_i).1
        rw [hPhi_eq c hci]
        rw [hPhi_eq c' hc'_i] at hih
        exact ⟨le_of_lt (lt_of_lt_of_le hstrict hih), fun hEq => by linarith⟩
  have hH_le : HGamma hn v i ≤ v j₀ Finset.univ :=
    maxVal_le (fun b hb => (hbound b (Finset.mem_filter.mp hb).2).1)
  have hmem : singleFullAlloc (m := m) j₀ ∈ fullAllocsWith i ∅ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleFullAlloc_bundle_ne (Ne.symm hj₀i)⟩
  have hH_ge : v j₀ Finset.univ ≤ HGamma hn v i := by
    have hle : PhiFullWithout v i (singleFullAlloc j₀) ≤ HGamma hn v i :=
      le_maxVal (hs := fullAllocsWith_nonempty hn i ∅) (score := PhiFullWithout v i) hmem
    rw [hPhi_eq _ (singleFullAlloc_bundle_ne (Ne.symm hj₀i)), PhiFull_singleFullAlloc hm hv j₀] at hle
    exact hle
  exact ⟨hj₀_ge, le_antisymm hH_le hH_ge, fun b hbi hEq => (hbound b hbi).2 hEq⟩

/-- **Lemma 2(3b) (extended to all `k_full_{-i} >= 1`):** Every nonempty bundle `S` has
Region II complete-allocation VCG price `p_i^{Γ,II}(v_{-i}; S) >= 10`. -/
lemma lemma2_pGammaII_ge_ten {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {v : Profile n m}
    (hv : ProfileVMon v) {i : Fin n} (hk : 1 ≤ kFullOther v i)
    {S : Finset (Fin m)} (hS : S ≠ ∅) :
    10 ≤ pGammaII hn v i S := by
  rcases Finset.card_pos.mp hk with ⟨j₀, hj₀⟩
  have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
  have hj₀_ge : 10 ≤ v j₀ Finset.univ := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀).2).2
  have hH_ge : 10 ≤ HGamma hn v i := by
    have hmem : singleFullAlloc (m := m) j₀ ∈ fullAllocsWith i ∅ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleFullAlloc_bundle_ne (Ne.symm hj₀i)⟩
    have hle : PhiFullWithout v i (singleFullAlloc j₀) ≤ HGamma hn v i :=
      le_maxVal (hs := fullAllocsWith_nonempty hn i ∅) (score := PhiFullWithout v i) hmem
    have h1 := PhiFull_eq_add_without v i (singleFullAlloc j₀)
    have h2 := PhiFull_singleFullAlloc hm hv j₀
    rw [singleFullAlloc_bundle_ne (Ne.symm hj₀i), (hv i).1, zero_add] at h1
    linarith
  by_cases hSuniv : S = Finset.univ
  · rw [hSuniv, pGammaII_univ hn hm hv i]; exact hH_ge
  · unfold pGammaII
    have hmax_le : maxVal (fullAllocsWith i S) (fullAllocsWith_nonempty hn i S)
        (PhiFullWithout v i) ≤ HGamma hn v i - 10 := by
      apply maxVal_le
      intro b hb
      have hbi : b.toAlloc.bundle i = S := (Finset.mem_filter.mp hb).2
      have hbi_ne : b.toAlloc.bundle i ≠ ∅ := hbi ▸ hS
      -- Since `S ≠ Finset.univ`, some item `t ∉ S` belongs to another active bidder `j ≠ i`
      have hex_t : ∃ t : Fin m, t ∉ S := by
        by_contra hall; push Not at hall
        exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
      rcases hex_t with ⟨t, htS⟩
      rcases b.cover t with ⟨j, hjt⟩
      have hji : j ≠ i := fun h => htS (hbi ▸ h ▸ hjt)
      have hbj_ne : b.toAlloc.bundle j ≠ ∅ := fun h => by rw [h] at hjt; exact Finset.notMem_empty _ hjt
      let b' := transferBidder b i j (Ne.symm hji)
      have hb'_mem : b' ∈ fullAllocsWith i ∅ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b', transferBidder_bundle_i b (Ne.symm hji)⟩
      have hb'_le : PhiFullWithout v i b' ≤ HGamma hn v i := le_maxVal hb'_mem
      have hstep := PhiFullWithout_transferBidder_ge hv (Ne.symm hji) hbi_ne hbj_ne
      have hact_pos : (1 : ℝ) ≤ (act b'.toAlloc : ℝ) := by
        exact_mod_cast (fullAlloc_act_pos hm b')
      linarith
    linarith

private lemma pGammaII_nonneg {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {v : Profile n m}
    (hv : ProfileVMon v) (i : Fin n) (S : Finset (Fin m)) :
    0 ≤ pGammaII hn v i S := by
  by_cases hS : S = ∅
  · rw [hS, pGammaII_empty]
  · by_cases hSuniv : S = Finset.univ
    · rw [hSuniv, pGammaII_univ hn hm hv i]
      rcases erase_univ_nonempty hn i with ⟨j, hj⟩
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hmem : singleFullAlloc (m := m) j ∈ fullAllocsWith i ∅ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleFullAlloc_bundle_ne (Ne.symm hji)⟩
      have hle : PhiFullWithout v i (singleFullAlloc j) ≤ HGamma hn v i :=
        le_maxVal (hs := fullAllocsWith_nonempty hn i ∅) (score := PhiFullWithout v i) hmem
      have h1 := PhiFull_eq_add_without v i (singleFullAlloc j)
      have h2 := PhiFull_singleFullAlloc hm hv j
      rw [singleFullAlloc_bundle_ne (Ne.symm hji), (hv i).1, zero_add] at h1
      linarith [(hv j).nonneg Finset.univ]
    · unfold pGammaII
      have hmax_le : maxVal (fullAllocsWith i S) (fullAllocsWith_nonempty hn i S)
          (PhiFullWithout v i) ≤ HGamma hn v i - 10 := by
        apply maxVal_le
        intro b hb
        have hbi : b.toAlloc.bundle i = S := (Finset.mem_filter.mp hb).2
        have hbi_ne : b.toAlloc.bundle i ≠ ∅ := hbi ▸ hS
        have hex_t : ∃ t : Fin m, t ∉ S := by
          by_contra hall; push Not at hall
          exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
        rcases hex_t with ⟨t, htS⟩
        rcases b.cover t with ⟨j, hjt⟩
        have hji : j ≠ i := fun h => htS (hbi ▸ h ▸ hjt)
        have hbj_ne : b.toAlloc.bundle j ≠ ∅ := fun h => by rw [h] at hjt; exact Finset.notMem_empty _ hjt
        let b' := transferBidder b i j (Ne.symm hji)
        have hb'_mem : b' ∈ fullAllocsWith i ∅ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b', transferBidder_bundle_i b (Ne.symm hji)⟩
        have hb'_le : PhiFullWithout v i b' ≤ HGamma hn v i := le_maxVal hb'_mem
        have hstep := PhiFullWithout_transferBidder_ge hv (Ne.symm hji) hbi_ne hbj_ne
        have hact_pos : (1 : ℝ) ≤ (act b'.toAlloc : ℝ) := by
          exact_mod_cast (fullAlloc_act_pos hm b')
        linarith
      linarith

/-! ### Definition of Mechanism `Γ_n = (fGamma, pGamma)` on `FullAlloc n m` -/

/-- Region I winning bidder of `Γ_n` (largest index breaks ties). -/
def bestBidderGamma {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) : Fin n :=
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  firstArgmax (revFinOrd n) Finset.univ Finset.univ_nonempty (fun i => gScore i (v i Finset.univ))

private lemma bestBidderGamma_ge {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (j : Fin n) :
    gScore j (v j Finset.univ) ≤
      gScore (bestBidderGamma hn v) (v (bestBidderGamma hn v) Finset.univ) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact firstArgmax_ge (revFinOrd n) Finset.univ Finset.univ_nonempty
    (fun r => gScore r (v r Finset.univ)) (Finset.mem_univ j)

private lemma bestBidderGamma_lt {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) {j : Fin n}
    (hEq : gScore j (v j Finset.univ) =
      gScore (bestBidderGamma hn v) (v (bestBidderGamma hn v) Finset.univ))
    (hne : j ≠ bestBidderGamma hn v) : j < bestBidderGamma hn v := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact firstArgmax_lt (revFinOrd n) Finset.univ Finset.univ_nonempty
    (fun r => gScore r (v r Finset.univ)) (Finset.mem_univ j) hEq hne

/-- Allocation rule `f^Γ` of Mechanism `Γ_n` on `FullAlloc n m`. -/
def fGamma {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) : FullAlloc n m :=
  if kFull v ≤ 1 then
    singleFullAlloc (bestBidderGamma hn v)
  else
    firstArgmax (fullAllocOrd n m) Finset.univ (fullAlloc_nonempty hn) (PhiFull v)

/-- Payment rule `p^Γ` of Mechanism `Γ_n` on `FullAlloc n m`. -/
def pGamma {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (i : Fin n) : ℝ :=
  if kFull v ≤ 1 then
    let iStar := bestBidderGamma hn v
    if i = iStar then
      gInv iStar (maxVal (Finset.univ.erase iStar) (erase_univ_nonempty hn iStar)
        (fun j => gScore j (v j Finset.univ)))
    else 0
  else
    HGamma hn v i - PhiFullWithout v i (fGamma hn v)

/-- Menu price `p_i^Γ(v_{-i}; S)` of Mechanism `Γ_n` (finite on `{∅, M}` globally, and on all `S`
for `k_{-i} >= 1`). -/
def menuGamma {n m : ℕ} (hn : 2 ≤ n) (v : Profile n m) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  if S = ∅ then 0
  else if kFullOther v i = 0 then
    gInv i (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
      (fun j => gScore j (v j Finset.univ)))
  else
    pGammaII hn v i S

private lemma menuGamma_indep {n m : ℕ} (hn : 2 ≤ n) :
    MenuIndep (menuGamma (m := m) hn) := by
  intro v v' i S h
  unfold menuGamma
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [hS, ↓reduceIte]
    rw [kFullOther_congr h]
    split_ifs
    · congr 1
      exact maxVal_congr (fun j hj => by rw [h j (Finset.mem_erase.mp hj).1])
    · exact pGammaII_congr hn h S

/-! ## Section 8: Proof of Theorem 2 (Mechanism `Γ_n` on `FullAlloc n m`) -/

/-- Exact Taxation Principle characterization of `Γ_n`. -/
lemma gamma_menu_rationalizes {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {v : Profile n m}
    (hv : ProfileVMon v) (i : Fin n) :
    menuGamma hn v i ∅ = 0 ∧
    (∀ S : Finset (Fin m), 0 ≤ menuGamma hn v i S) ∧
    pGamma hn v i = menuGamma hn v i ((fGamma hn v).toAlloc.bundle i) ∧
    (∀ S : Finset (Fin m), (kFullOther v i = 0 → S = ∅ ∨ S = Finset.univ) →
      v i S - menuGamma hn v i S ≤ v i ((fGamma hn v).toAlloc.bundle i) - pGamma hn v i) := by
  have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [h] at h0; exact Finset.notMem_empty _ h0
  have hmenu0 : menuGamma hn v i ∅ = 0 := by simp [menuGamma]
  have hmenu_nonneg : ∀ S : Finset (Fin m), 0 ≤ menuGamma hn v i S := by
    intro S; unfold menuGamma
    by_cases hS : S = ∅
    · simp [hS]
    · simp only [hS, ↓reduceIte]
      split_ifs
      · rw [← gInv_zero i, gInv_le_iff]
        rcases erase_univ_nonempty hn i with ⟨j, hj⟩
        have h0 : 0 ≤ gScore j (v j Finset.univ) := by
          rw [← gScore_zero j]; exact gScore_mono j ((hv j).nonneg _)
        exact le_trans h0 (le_maxVal (hs := erase_univ_nonempty hn i)
          (score := fun r => gScore r (v r Finset.univ)) hj)
      · exact pGammaII_nonneg hn hm hv i S
  refine ⟨hmenu0, hmenu_nonneg, ?_⟩
  have hk_rel := kFull_eq_kFullOther_add v i
  by_cases hk0 : kFullOther v i = 0
  · have hk1 : kFull v ≤ 1 := by split_ifs at hk_rel <;> omega
    set iStar := bestBidderGamma hn v
    set M_other := maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
      (fun j => gScore j (v j Finset.univ))
    set tau := gInv i M_other
    have hgtau : gScore i tau = M_other := gScore_gInv i M_other
    have hmenu_univ : menuGamma hn v i Finset.univ = tau := by
      simp [menuGamma, huniv_ne, hk0, tau, M_other]
    have hiStar_ge : ∀ j : Fin n, gScore j (v j Finset.univ) ≤ gScore iStar (v iStar Finset.univ) :=
      bestBidderGamma_ge hn v
    by_cases hi_eq : i = iStar
    · have hf : (fGamma hn v).toAlloc.bundle i = Finset.univ := by
        unfold fGamma; rw [if_pos hk1, hi_eq, singleFullAlloc_bundle_self]
      have hp : pGamma hn v i = tau := by
        unfold pGamma; rw [if_pos hk1, if_pos hi_eq]
        simp only [tau, M_other, hi_eq, iStar]
      have hge_tau : tau ≤ v i Finset.univ := by
        rw [← gScore_le_iff i, hgtau]
        exact maxVal_le (fun j _ => by rw [hi_eq]; exact hiStar_ge j)
      refine ⟨by rw [hf, hp, hmenu_univ], fun S hS => ?_⟩
      rw [hf, hp]
      rcases hS hk0 with rfl | rfl
      · rw [hmenu0, (hv i).1, sub_zero]; linarith
      · rw [hmenu_univ]
    · have hf : (fGamma hn v).toAlloc.bundle i = ∅ := by
        unfold fGamma; rw [if_pos hk1, singleFullAlloc_bundle_ne hi_eq]
      have hp : pGamma hn v i = 0 := by
        unfold pGamma; rw [if_pos hk1, if_neg hi_eq]
      have hle_tau : v i Finset.univ ≤ tau := by
        rw [← gScore_le_iff i, hgtau]
        have hmem : iStar ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hi_eq, Finset.mem_univ _⟩
        exact le_trans (hiStar_ge i)
          (le_maxVal (hs := erase_univ_nonempty hn i)
            (score := fun r => gScore r (v r Finset.univ)) hmem)
      refine ⟨by rw [hf, hp, hmenu0], fun S hS => ?_⟩
      rw [hf, hp, (hv i).1, sub_zero]
      rcases hS hk0 with rfl | rfl
      · rw [hmenu0, (hv i).1, sub_zero]
      · rw [hmenu_univ]; linarith
  · have hk_pos : 1 ≤ kFullOther v i := Nat.pos_of_ne_zero hk0
    have hmenu_eq : ∀ S : Finset (Fin m), menuGamma hn v i S = pGammaII hn v i S := fun S => by
      by_cases hS : S = ∅
      · rw [hS, hmenu0, pGammaII_empty]
      · simp [menuGamma, hS, hk0]
    by_cases hReg1 : kFull v ≤ 1
    · have hvi_lt : v i Finset.univ < 10 := by
        by_contra hge
        have h10 : 10 ≤ v i Finset.univ := not_lt.mp hge
        simp only [h10, ↓reduceIte] at hk_rel; omega
      rcases Finset.card_pos.mp hk_pos with ⟨j₀, hj₀⟩
      have hj₀_ge : 10 ≤ v j₀ Finset.univ := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀).2).2
      set iStar := bestBidderGamma hn v
      have hiStar_ge := bestBidderGamma_ge hn v j₀
      rw [gScore_eq_id_of_ge_ten j₀ hj₀_ge] at hiStar_ge
      have hi_ne : i ≠ iStar := by
        intro hEq
        have hlt := (gScore_lt_ten_iff i).mpr hvi_lt
        dsimp only [iStar] at hEq; rw [← hEq] at hiStar_ge; linarith
      have hf : (fGamma hn v).toAlloc.bundle i = ∅ := by
        unfold fGamma; rw [if_pos hReg1, singleFullAlloc_bundle_ne hi_ne]
      have hp : pGamma hn v i = 0 := by
        unfold pGamma; rw [if_pos hReg1, if_neg hi_ne]
      refine ⟨by rw [hf, hp, hmenu0], fun S _ => ?_⟩
      rw [hf, hp, (hv i).1, sub_zero, hmenu_eq S]
      by_cases hS : S = ∅
      · rw [hS, pGammaII_empty, (hv i).1, sub_zero]
      · have hp10 := lemma2_pGammaII_ge_ten hn hm hv hk_pos hS
        have hmono : v i S ≤ v i Finset.univ := (hv i).2 _ _ (Finset.subset_univ _)
        linarith
    · set a := fGamma hn v
      have ha_opt : ∀ b : FullAlloc n m, PhiFull v b ≤ PhiFull v a := fun b => by
        have hdef : a = firstArgmax (fullAllocOrd n m) Finset.univ (fullAlloc_nonempty hn) (PhiFull v) := by
          simp [a, fGamma, hReg1]
        rw [hdef]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ b)
      have hp_eq : pGamma hn v i = HGamma hn v i - PhiFullWithout v i a := by
        simp [pGamma, hReg1, a]
      have hmax_ai :
          maxVal (fullAllocsWith i (a.toAlloc.bundle i))
            (fullAllocsWith_nonempty hn i (a.toAlloc.bundle i)) (PhiFullWithout v i) =
            PhiFullWithout v i a := by
        apply le_antisymm
        · apply maxVal_le
          intro b hb
          have hbi : b.toAlloc.bundle i = a.toAlloc.bundle i := (Finset.mem_filter.mp hb).2
          have hle := ha_opt b
          rw [PhiFull_eq_add_without v i b, PhiFull_eq_add_without v i a, hbi] at hle
          linarith
        · exact le_maxVal (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
      have hp_menu : pGamma hn v i = menuGamma hn v i (a.toAlloc.bundle i) := by
        rw [hp_eq, hmenu_eq (a.toAlloc.bundle i), pGammaII, hmax_ai]
      refine ⟨hp_menu, fun S _ => ?_⟩
      rw [hmenu_eq S, hp_eq]
      rcases exists_eq_maxVal (fullAllocsWith i S) (fullAllocsWith_nonempty hn i S) (PhiFullWithout v i) with
        ⟨b, hb_mem, hb_eq⟩
      have hbi : b.toAlloc.bundle i = S := (Finset.mem_filter.mp hb_mem).2
      have hle := ha_opt b
      rw [PhiFull_eq_add_without v i b, PhiFull_eq_add_without v i a, hbi] at hle
      unfold pGammaII; rw [← hb_eq]; linarith

/-- **Theorem 2(1):** Mechanism `Γ_n` satisfies exact DSIC, IR, NPT, and zero payment for `∅` on `V_mon^n`. -/
theorem theorem2_part1_dsic_ir_npt {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsDSIC fullBundle (fGamma (m := m) hn) (pGamma hn) ∧
    IsIR fullBundle (fGamma (m := m) hn) (pGamma hn) ∧
    IsNPT (pGamma (m := m) hn) ∧
    ZeroEmptyPay fullBundle (fGamma (m := m) hn) (pGamma hn) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv i v' hv'
    have h1 := gamma_menu_rationalizes hn hm hv i
    have h2 := gamma_menu_rationalizes hn hm (hv.update i hv') i
    have hindep : menuGamma hn (Function.update v i v') i
        ((fGamma hn (Function.update v i v')).toAlloc.bundle i) =
        menuGamma hn v i ((fGamma hn (Function.update v i v')).toAlloc.bundle i) :=
      menuGamma_indep hn _ _ i _ (fun j hj => by simp [hj])
    have hreach : kFullOther v i = 0 →
        (fGamma hn (Function.update v i v')).toAlloc.bundle i = ∅ ∨
        (fGamma hn (Function.update v i v')).toAlloc.bundle i = Finset.univ := by
      intro hk0
      have hk0' : kFullOther (Function.update v i v') i = 0 := by
        rw [← kFullOther_congr (v := v) (fun j hj => by simp [hj])]; exact hk0
      have hk1' : kFull (Function.update v i v') ≤ 1 := by
        have := kFull_eq_kFullOther_add (Function.update v i v') i
        rw [hk0'] at this; split_ifs at this <;> omega
      unfold fGamma; rw [if_pos hk1']
      set wStar := bestBidderGamma hn (Function.update v i v')
      by_cases hi : i = wStar
      · right; rw [hi, singleFullAlloc_bundle_self]
      · left; exact singleFullAlloc_bundle_ne hi
    change v i ((fGamma hn v).toAlloc.bundle i) - pGamma hn v i ≥
      v i ((fGamma hn (Function.update v i v')).toAlloc.bundle i) - pGamma hn (Function.update v i v') i
    rw [h2.2.2.1, hindep]
    exact h1.2.2.2 _ hreach
  · intro v hv i
    have h1 := gamma_menu_rationalizes hn hm hv i
    have h0 := h1.2.2.2 ∅ (fun _ => Or.inl rfl)
    rw [h1.1, (hv i).1, sub_zero] at h0
    exact h0
  · intro v hv i
    have h1 := gamma_menu_rationalizes hn hm hv i
    rw [h1.2.2.1]; exact h1.2.1 _
  · intro v hv i hempty
    have h1 := gamma_menu_rationalizes hn hm hv i
    change (fGamma hn v).toAlloc.bundle i = ∅ at hempty
    rw [h1.2.2.1, hempty, h1.1]

/-- **Theorem 2(2):** Mechanism `Γ_n` is strongly onto `FullAlloc n m` on `int(V_mon)^n`. -/
theorem theorem2_part2_strongly_onto {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    StronglyOntoInt (fGamma (m := m) hn) := by
  intro a
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hact_pos : 1 ≤ act a.toAlloc := fullAlloc_act_pos hm a
  by_cases hr1 : act a.toAlloc = 1
  · rcases fullAlloc_eq_singleFullAlloc_of_act_one hr1 with ⟨i₀, rfl⟩
    let c : Fin n → Fin m → ℝ := fun i _ => if i = i₀ then 5 / (m : ℝ) else 1 / (m : ℝ)
    let v₀ : Profile n m := fun i => addVal (c i)
    let ε : ℝ := 1 / (4 * (m : ℝ))
    have hε_pos : 0 < ε := by unfold ε; positivity
    have hc_min : ∀ i t, (1 / (m : ℝ)) ≤ c i t := fun i t => by
      dsimp [c]; split_ifs
      · exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hm_pos)
      · exact le_rfl
    have h2ε : 2 * ε < 1 / (m : ℝ) := by
      unfold ε
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have : 2 * (1 / (4 * (m : ℝ))) = (1 / 2 : ℝ) * (1 / (m : ℝ)) := by field_simp; ring
      rw [this]
      have hpos1 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      linarith
    refine ⟨v₀, ε, hε_pos,
      fun i => intVMon_addVal (fun t => lt_of_lt_of_le (by positivity) (hc_min i t)),
      fun v hv hball => ?_⟩
    have hv_int : ProfileIntVMon v := fun i =>
      intVMon_of_near_addVal (cmin := 1 / (m : ℝ)) (hc_min i) h2ε (hv i) (hball i)
    have hε_le : ε ≤ 1 / 4 := by
      unfold ε
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hv0_i0 : v₀ i₀ Finset.univ = 5 := by
      unfold v₀ addVal; simp only [c, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp
    have hv0_other : ∀ j : Fin n, j ≠ i₀ → v₀ j Finset.univ = 1 := fun j hji => by
      unfold v₀ addVal; simp only [c, hji, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp
    have hvi0_gt4 : 4 < v i₀ Finset.univ := by
      have h1 := (abs_sub_lt_iff.mp (hball i₀ Finset.univ)).2; linarith
    have hvi0_lt10 : v i₀ Finset.univ < 10 := by
      have h1 := (abs_sub_lt_iff.mp (hball i₀ Finset.univ)).1; linarith
    have hvj_lt2 : ∀ j : Fin n, j ≠ i₀ → v j Finset.univ < 2 := fun j hji => by
      have h1 := (abs_sub_lt_iff.mp (hball j Finset.univ)).1
      rw [hv0_other j hji] at h1; linarith
    have hk0 : kFull v = 0 := by
      rw [kFull, highSetFull, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      by_cases hj : j = i₀
      · subst hj; linarith
      · linarith [hvj_lt2 j hj]
    have hwin : bestBidderGamma hn v = i₀ := by
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
        (fun j => gScore j (v j Finset.univ)) (Finset.mem_univ i₀)
      intro j _ hji
      have hgt2 : 2 < gScore i₀ (v i₀ Finset.univ) := by
        unfold gScore; split_ifs
        · linarith
        · rw [← phiPL_four]; exact phiPL_strictMono hvi0_gt4
      have hlt2 : gScore j (v j Finset.univ) < 2 := by
        unfold gScore; split_ifs
        · exact hvj_lt2 j hji
        · have h1 := phiPL_strictMono (hvj_lt2 j hji)
          rw [phiPL_two] at h1; linarith
      linarith
    refine ⟨hv_int, ?_⟩
    unfold fGamma; simp only [hk0, Nat.zero_le, ↓reduceIte, hwin]
  · -- `act a.toAlloc >= 2`: Region II strict unique maximizer
    have hr2 : 2 ≤ act a.toAlloc := by omega
    let M0 : ℝ := 100 * (n : ℝ)
    let c : Fin n → Fin m → ℝ := fun i t => if t ∈ a.toAlloc.bundle i then M0 else 1
    let v₀ : Profile n m := fun i => addVal (c i)
    let ε : ℝ := 1 / (4 * (n : ℝ))
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hε_pos : 0 < ε := by unfold ε; positivity
    have hc_min : ∀ i t, (1 : ℝ) ≤ c i t := fun i t => by
      dsimp [c]; split_ifs
      · dsimp [M0]; linarith
      · exact le_rfl
    have h2ε : 2 * ε < 1 := by
      unfold ε
      have : 4 * (n : ℝ) ≥ 8 := by linarith
      have hinv : (4 * (n : ℝ))⁻¹ ≤ 1 / 8 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      rw [div_eq_mul_inv]; linarith
    refine ⟨v₀, ε, hε_pos,
      fun i => intVMon_addVal (fun t => lt_of_lt_of_le (by norm_num) (hc_min i t)),
      fun v hv hball => ?_⟩
    have hv_int : ProfileIntVMon v := fun i =>
      intVMon_of_near_addVal (cmin := 1) (hc_min i) h2ε (hv i) (hball i)
    -- Every active bidder of `a` has `v i univ >= 10`
    have hact_high : actSet a.toAlloc ⊆ highSetFull v := by
      intro i hi
      have hine : a.toAlloc.bundle i ≠ ∅ := (Finset.mem_filter.mp hi).2
      have hcard : (1 : ℝ) ≤ ((a.toAlloc.bundle i).card : ℝ) :=
        by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hine))
      have hA : v₀ i (a.toAlloc.bundle i) = M0 * ((a.toAlloc.bundle i).card : ℝ) := by
        unfold v₀ addVal
        have hs : ∑ t ∈ a.toAlloc.bundle i, c i t = ∑ _t ∈ a.toAlloc.bundle i, M0 :=
          Finset.sum_congr rfl (fun t ht => by simp [c, ht])
        rw [hs, Finset.sum_const, nsmul_eq_mul]; ring
      have hlt := (abs_sub_lt_iff.mp (hball i (a.toAlloc.bundle i))).2
      have hmono : v i (a.toAlloc.bundle i) ≤ v i Finset.univ := (hv i).2 _ _ (Finset.subset_univ _)
      have hM0 : 200 ≤ M0 := by dsimp [M0]; linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by nlinarith⟩
    have hk2 : 2 ≤ kFull v := le_trans hr2 (Finset.card_le_card hact_high)
    -- Sum of bundle sizes equals `m` for every `FullAlloc`
    have hsum_card : ∀ b : FullAlloc n m, (∑ i : Fin n, ((b.toAlloc.bundle i).card : ℝ)) = (m : ℝ) := by
      intro b
      have hnat : ∑ i : Fin n, (b.toAlloc.bundle i).card = m := by
        have h1 : (Finset.univ.biUnion b.toAlloc.bundle).card = ∑ i : Fin n, (b.toAlloc.bundle i).card :=
          Finset.card_biUnion (fun i _ j _ hij => b.toAlloc.disjoint i j hij)
        have h2 : Finset.univ.biUnion b.toAlloc.bundle = Finset.univ :=
          (FullAlloc.cover_iff_biUnion_eq_univ b.toAlloc).mp b.cover
        rw [h2, Finset.card_univ, Fintype.card_fin] at h1
        exact h1.symm
      have hcast : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ),
          ((∑ i ∈ s, f i : ℕ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Nat.cast_add, ih, Finset.sum_insert hxt]
      rw [← hcast Finset.univ (fun i => (b.toAlloc.bundle i).card), hnat]
    -- Valuation difference for `v₀`: `∑ i, (v₀ i (a_i) - v₀ i (b_i)) = (M0 - 1) * ∑ i, |a_i \ b_i|`
    have hgap : ∀ b : FullAlloc n m, b ≠ a → (10 : ℝ) ≤ PhiFull v₀ a - PhiFull v₀ b := by
      intro b hba
      have hval_diff : ∀ i : Fin n,
          v₀ i (a.toAlloc.bundle i) - v₀ i (b.toAlloc.bundle i) =
            M0 * (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) -
              (((b.toAlloc.bundle i) \ (a.toAlloc.bundle i)).card : ℝ) := by
        intro i
        have hA : v₀ i (a.toAlloc.bundle i) = M0 * ((a.toAlloc.bundle i).card : ℝ) := by
          unfold v₀ addVal
          have hs : ∑ t ∈ a.toAlloc.bundle i, c i t = ∑ _t ∈ a.toAlloc.bundle i, M0 :=
            Finset.sum_congr rfl (fun t ht => by simp [c, ht])
          rw [hs, Finset.sum_const, nsmul_eq_mul]; ring
        have hB_split : b.toAlloc.bundle i =
            (b.toAlloc.bundle i ∩ a.toAlloc.bundle i) ∪ (b.toAlloc.bundle i \ a.toAlloc.bundle i) :=
          (finset_inter_union_sdiff _ _).symm
        have hB_disj := finset_disjoint_inter_sdiff (b.toAlloc.bundle i) (a.toAlloc.bundle i)
        have hB : v₀ i (b.toAlloc.bundle i) =
            M0 * ((b.toAlloc.bundle i ∩ a.toAlloc.bundle i).card : ℝ) +
              ((b.toAlloc.bundle i \ a.toAlloc.bundle i).card : ℝ) := by
          unfold v₀ addVal
          conv_lhs => rw [hB_split]
          rw [Finset.sum_union hB_disj]
          have h1 : ∑ t ∈ b.toAlloc.bundle i ∩ a.toAlloc.bundle i, c i t =
              ∑ _t ∈ b.toAlloc.bundle i ∩ a.toAlloc.bundle i, M0 :=
            Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_inter.mp ht).2])
          have h2 : ∑ t ∈ b.toAlloc.bundle i \ a.toAlloc.bundle i, c i t =
              ∑ _t ∈ b.toAlloc.bundle i \ a.toAlloc.bundle i, (1 : ℝ) :=
            Finset.sum_congr rfl (fun t ht => by simp [c, (Finset.mem_sdiff.mp ht).2])
          rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
        have hA_card : ((a.toAlloc.bundle i).card : ℝ) =
            ((b.toAlloc.bundle i ∩ a.toAlloc.bundle i).card : ℝ) +
              (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) := by
          have h := Finset.card_inter_add_card_sdiff (a.toAlloc.bundle i) (b.toAlloc.bundle i)
          rw [Finset.inter_comm] at h; exact_mod_cast h.symm
        rw [hA, hB, hA_card]; ring
      have hcard_sdiff_eq :
          ∑ i : Fin n, (((b.toAlloc.bundle i) \ (a.toAlloc.bundle i)).card : ℝ) =
          ∑ i : Fin n, (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) := by
        have h1 : ∀ i : Fin n,
            ((a.toAlloc.bundle i).card : ℝ) - ((b.toAlloc.bundle i).card : ℝ) =
            (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) -
              (((b.toAlloc.bundle i) \ (a.toAlloc.bundle i)).card : ℝ) := by
          intro i
          have hA := Finset.card_inter_add_card_sdiff (a.toAlloc.bundle i) (b.toAlloc.bundle i)
          have hB := Finset.card_inter_add_card_sdiff (b.toAlloc.bundle i) (a.toAlloc.bundle i)
          rw [Finset.inter_comm] at hB
          have hA' : ((a.toAlloc.bundle i ∩ b.toAlloc.bundle i).card : ℝ) +
              (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) = ((a.toAlloc.bundle i).card : ℝ) :=
            by exact_mod_cast hA
          have hB' : ((a.toAlloc.bundle i ∩ b.toAlloc.bundle i).card : ℝ) +
              (((b.toAlloc.bundle i) \ (a.toAlloc.bundle i)).card : ℝ) = ((b.toAlloc.bundle i).card : ℝ) :=
            by exact_mod_cast hB
          linarith
        have hsum0 : (∑ i : Fin n, ((a.toAlloc.bundle i).card : ℝ)) -
            (∑ i : Fin n, ((b.toAlloc.bundle i).card : ℝ)) = 0 := by
          rw [hsum_card a, hsum_card b, sub_self]
        rw [← Finset.sum_sub_distrib] at hsum0
        have hsum1 : ∑ i : Fin n, ((((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) -
            (((b.toAlloc.bundle i) \ (a.toAlloc.bundle i)).card : ℝ)) = 0 := by
          rw [← hsum0]; exact Finset.sum_congr rfl (fun i _ => (h1 i).symm)
        rw [Finset.sum_sub_distrib] at hsum1; linarith
      have hsum_val_eq :
          (∑ i : Fin n, v₀ i (a.toAlloc.bundle i)) - (∑ i : Fin n, v₀ i (b.toAlloc.bundle i)) =
          (M0 - 1) * ∑ i : Fin n, (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        have hmul : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
            M0 * ∑ i ∈ s, f i = ∑ i ∈ s, M0 * f i := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x t hxt ih => rw [Finset.sum_insert hxt, mul_add, ih, Finset.sum_insert hxt]
        have h1 : ∑ i : Fin n, (v₀ i (a.toAlloc.bundle i) - v₀ i (b.toAlloc.bundle i)) =
            M0 * (∑ i : Fin n, (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ)) -
            (∑ i : Fin n, (((b.toAlloc.bundle i) \ (a.toAlloc.bundle i)).card : ℝ)) := by
          rw [hmul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun i _ => hval_diff i)
        rw [h1, hcard_sdiff_eq]; ring
      let d := (actSet a.toAlloc \ actSet b.toAlloc).card
      have hd_le : d ≤ act a.toAlloc := Finset.card_le_card Finset.sdiff_subset
      have hact_b : act a.toAlloc - d ≤ act b.toAlloc := by
        have h1 := Finset.card_inter_add_card_sdiff (actSet a.toAlloc) (actSet b.toAlloc)
        have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := actSet a.toAlloc) (s₂ := actSet b.toAlloc))
        unfold act; omega
      have hpen_diff : pen (act a.toAlloc) - pen (act b.toAlloc) ≤ 10 * (n : ℝ) * (d : ℝ) := by
        have h1 : pen (act a.toAlloc) - pen (act b.toAlloc) ≤
            pen (act a.toAlloc) - pen (act a.toAlloc - d) := by linarith [pen_mono hact_b]
        have h2 := pen_sub_le (act a.toAlloc) d hd_le
        have hrn : (act a.toAlloc : ℝ) ≤ (n : ℝ) := by
          have : act a.toAlloc ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      have hPhi_eq : PhiFull v₀ a - PhiFull v₀ b =
          (M0 - 1) * (∑ i : Fin n, (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ)) -
          (pen (act a.toAlloc) - pen (act b.toAlloc)) := by unfold PhiFull; linarith
      rw [hPhi_eq]
      by_cases hd0 : d = 0
      · have hd0' : (d : ℝ) = 0 := by exact_mod_cast hd0
        have hpen0 : pen (act a.toAlloc) - pen (act b.toAlloc) ≤ 0 := by
          rw [hd0', mul_zero] at hpen_diff; exact hpen_diff
        have hex : ∃ i₀ : Fin n, ((a.toAlloc.bundle i₀) \ (b.toAlloc.bundle i₀)).Nonempty := by
          by_contra hall; push Not at hall
          have hsub_all : ∀ i : Fin n, a.toAlloc.bundle i ⊆ b.toAlloc.bundle i := fun i =>
            Finset.sdiff_eq_empty_iff_subset.mp (hall i)
          apply hba; apply FullAlloc.ext; apply Alloc.ext; funext i
          symm
          have hle_all : ∀ j : Fin n, ((a.toAlloc.bundle j).card : ℝ) ≤ ((b.toAlloc.bundle j).card : ℝ) :=
            fun j => by exact_mod_cast (Finset.card_le_card (hsub_all j))
          have hcard_eq : (a.toAlloc.bundle i).card = (b.toAlloc.bundle i).card := by
            by_contra hne
            have hlt : ((a.toAlloc.bundle i).card : ℝ) < ((b.toAlloc.bundle i).card : ℝ) :=
              lt_of_le_of_ne (hle_all i) (by exact_mod_cast hne)
            have hsum_lt := Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ i, hlt⟩
            linarith [hsum_card a, hsum_card b]
          exact Finset.eq_of_subset_of_card_le (hsub_all i) (le_of_eq hcard_eq.symm)
        rcases hex with ⟨i₀, hi₀⟩
        have hc1 : (1 : ℝ) ≤ (((a.toAlloc.bundle i₀) \ (b.toAlloc.bundle i₀)).card : ℝ) :=
          by exact_mod_cast (Finset.card_pos.mpr hi₀)
        have hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin n, (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) :=
          le_trans hc1 (Finset.single_le_sum
            (f := fun i : Fin n => (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ))
            (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i₀))
        have hM1 : 199 ≤ M0 - 1 := by dsimp [M0]; linarith
        nlinarith
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
        have hsum_ge : (d : ℝ) ≤ ∑ i : Fin n, (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun i : Fin n => (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ))
            (Finset.subset_univ (actSet a.toAlloc \ actSet b.toAlloc))
            (fun i _ _ => Nat.cast_nonneg _)
          have h2 : ∑ _i ∈ actSet a.toAlloc \ actSet b.toAlloc, (1 : ℝ) ≤
              ∑ i ∈ actSet a.toAlloc \ actSet b.toAlloc,
                (((a.toAlloc.bundle i) \ (b.toAlloc.bundle i)).card : ℝ) := by
            apply Finset.sum_le_sum
            intro i hi
            rcases Finset.mem_sdiff.mp hi with ⟨hia, hib⟩
            have ha_ne : a.toAlloc.bundle i ≠ ∅ := (Finset.mem_filter.mp hia).2
            have hb_eq : b.toAlloc.bundle i = ∅ := by
              by_contra hne; exact hib (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            rw [hb_eq, Finset.sdiff_empty]
            exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ha_ne))
          rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
          exact le_trans h2 h1
        have hM0_def : M0 = 100 * (n : ℝ) := rfl
        nlinarith
    have hpert : ∀ x : FullAlloc n m, |PhiFull v x - PhiFull v₀ x| ≤ 1 / 4 := by
      intro x
      have heq : PhiFull v x - PhiFull v₀ x =
          ∑ i : Fin n, (v i (x.toAlloc.bundle i) - v₀ i (x.toAlloc.bundle i)) := by
        unfold PhiFull
        rw [show (∑ i : Fin n, v i (x.toAlloc.bundle i)) - pen (act x.toAlloc) -
            ((∑ i : Fin n, v₀ i (x.toAlloc.bundle i)) - pen (act x.toAlloc)) =
            (∑ i : Fin n, v i (x.toAlloc.bundle i)) - (∑ i : Fin n, v₀ i (x.toAlloc.bundle i)) by ring]
        rw [← Finset.sum_sub_distrib]
      rw [heq]
      have h1 := Finset.abs_sum_le_sum_abs (fun i : Fin n => v i (x.toAlloc.bundle i) - v₀ i (x.toAlloc.bundle i)) Finset.univ
      have h2 : ∑ i : Fin n, |v i (x.toAlloc.bundle i) - v₀ i (x.toAlloc.bundle i)| ≤ ∑ _i : Fin n, ε :=
        Finset.sum_le_sum (fun i _ => le_of_lt (hball i (x.toAlloc.bundle i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hcalc : (n : ℝ) * ε = 1 / 4 := by unfold ε; field_simp
      linarith
    refine ⟨hv_int, ?_⟩
    have hnot1 : ¬ kFull v ≤ 1 := by omega
    unfold fGamma; rw [if_neg hnot1]
    apply firstArgmax_eq_of_strict (fullAllocOrd n m) Finset.univ (fullAlloc_nonempty hn) (PhiFull v)
      (Finset.mem_univ a)
    intro b _ hba
    have hg := hgap b hba
    have hpa := (abs_sub_le_iff.mp (hpert a)).2
    have hpb := (abs_sub_le_iff.mp (hpert b)).1
    linarith

/-- **Theorem 2(3):** Mechanism `Γ_n` satisfies exact Allocation Non-Bossiness on `V_mon^n`. -/
theorem theorem2_part3_anb {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsANB fullBundle (fGamma (m := m) hn) := by
  intro v hv i v' hv' hsame
  let v2 := Function.update v i v'
  have hv2 : ProfileVMon v2 := hv.update i hv'
  have hother_eq : ∀ j : Fin n, j ≠ i → v j = v2 j := fun j hj => by simp [v2, hj]
  have hk_eq : kFullOther v i = kFullOther v2 i := kFullOther_congr hother_eq
  have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [h] at h0; exact Finset.notMem_empty _ h0
  have hReg2_same : ¬ kFull v ≤ 1 → ¬ kFull v2 ≤ 1 → fGamma hn v = fGamma hn v2 := by
    intro hR1 hR2
    set a := fGamma hn v
    set b := fGamma hn v2
    have ha_def : a = firstArgmax (fullAllocOrd n m) Finset.univ (fullAlloc_nonempty hn) (PhiFull v) := by
      simp [a, fGamma, hR1]
    have hb_def : b = firstArgmax (fullAllocOrd n m) Finset.univ (fullAlloc_nonempty hn) (PhiFull v2) := by
      simp [b, fGamma, hR2]
    have ha_ge : ∀ x : FullAlloc n m, PhiFull v x ≤ PhiFull v a := fun x => by
      rw [ha_def]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ x)
    have hb_ge : ∀ x : FullAlloc n m, PhiFull v2 x ≤ PhiFull v2 b := fun x => by
      rw [hb_def]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ x)
    have hwo_a : PhiFullWithout v i a = PhiFullWithout v2 i a := PhiFullWithout_congr hother_eq a
    have hwo_b : PhiFullWithout v i b = PhiFullWithout v2 i b := PhiFullWithout_congr hother_eq b
    have hsame' : a.toAlloc.bundle i = b.toAlloc.bundle i := hsame
    have h1 : PhiFullWithout v i b ≤ PhiFullWithout v i a := by
      have h := ha_ge b
      rw [PhiFull_eq_add_without v i b, PhiFull_eq_add_without v i a, ← hsame'] at h; linarith
    have h2 : PhiFullWithout v2 i a ≤ PhiFullWithout v2 i b := by
      have h := hb_ge a
      rw [PhiFull_eq_add_without v2 i a, PhiFull_eq_add_without v2 i b, hsame'] at h; linarith
    have hEq_wo : PhiFullWithout v i a = PhiFullWithout v i b := by linarith
    by_contra hne
    have hEq_v : PhiFull v b = PhiFull v a := by
      rw [PhiFull_eq_add_without v i b, PhiFull_eq_add_without v i a, ← hsame', hEq_wo]
    have hEq_v2 : PhiFull v2 a = PhiFull v2 b := by
      rw [PhiFull_eq_add_without v2 i a, PhiFull_eq_add_without v2 i b, hsame', ← hwo_a, ← hwo_b, hEq_wo]
    have hab : (fullAllocOrd n m).lt a b := by
      rw [ha_def]; exact firstArgmax_lt (fullAllocOrd n m) Finset.univ _ (PhiFull v)
        (Finset.mem_univ b) (by rw [← ha_def]; exact hEq_v) (by rw [← ha_def]; exact Ne.symm hne)
    have hba : (fullAllocOrd n m).lt b a := by
      rw [hb_def]; exact firstArgmax_lt (fullAllocOrd n m) Finset.univ _ (PhiFull v2)
        (Finset.mem_univ a) (by rw [← hb_def]; exact hEq_v2) (by rw [← hb_def]; exact hne)
    exact (fullAllocOrd n m).irrefl a ((fullAllocOrd n m).trans hab hba)
  by_cases hk0 : kFullOther v i = 0
  · have hk0' : kFullOther v2 i = 0 := hk_eq ▸ hk0
    have hR1 : kFull v ≤ 1 := by
      have := kFull_eq_kFullOther_add v i; rw [hk0] at this; split_ifs at this <;> omega
    have hR2 : kFull v2 ≤ 1 := by
      have := kFull_eq_kFullOther_add v2 i; rw [hk0'] at this; split_ifs at this <;> omega
    set j1 := bestBidderGamma hn v
    set j2 := bestBidderGamma hn v2
    have hf1 : fGamma hn v = singleFullAlloc j1 := by unfold fGamma; rw [if_pos hR1]
    have hf2 : fGamma hn v2 = singleFullAlloc j2 := by unfold fGamma; rw [if_pos hR2]
    rw [hf1, hf2]
    by_cases hj1i : j1 = i
    · have hj2i : j2 = i := by
        by_contra hne
        have hs' : (singleFullAlloc (m := m) j1).toAlloc.bundle i =
            (singleFullAlloc (m := m) j2).toAlloc.bundle i := by
          rw [← hf1, ← hf2]; exact hsame
        rw [hj1i, singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne (Ne.symm hne)] at hs'
        exact huniv_ne hs'
      rw [hj1i, hj2i]
    · have hj2i : j2 ≠ i := by
        intro hEq
        have hs' : (singleFullAlloc (m := m) j1).toAlloc.bundle i =
            (singleFullAlloc (m := m) j2).toAlloc.bundle i := by
          rw [← hf1, ← hf2]; exact hsame
        rw [hEq, singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne (Ne.symm hj1i)] at hs'
        exact huniv_ne hs'.symm
      have hj12 : j1 = j2 := by
        by_contra hne
        have hle1 : gScore j2 (v j2 Finset.univ) ≤ gScore j1 (v j1 Finset.univ) :=
          bestBidderGamma_ge hn v j2
        have hle2 : gScore j1 (v j1 Finset.univ) ≤ gScore j2 (v j2 Finset.univ) := by
          rw [hother_eq j1 hj1i, hother_eq j2 hj2i]; exact bestBidderGamma_ge hn v2 j1
        have hEq : gScore j2 (v j2 Finset.univ) = gScore j1 (v j1 Finset.univ) := le_antisymm hle1 hle2
        have hlt1 : j2 < j1 := bestBidderGamma_lt hn v hEq (Ne.symm hne)
        have hlt2 : j1 < j2 := bestBidderGamma_lt hn v2
          (by rw [← hother_eq j1 hj1i, ← hother_eq j2 hj2i]; exact hEq.symm) hne
        exact lt_asymm hlt1 hlt2
      rw [hj12]
  · by_cases hk1 : kFullOther v i = 1
    · have hk1' : kFullOther v2 i = 1 := hk_eq ▸ hk1
      rcases Finset.card_eq_one.mp hk1 with ⟨j₀, hj₀_eq⟩
      have hj₀_mem : j₀ ∈ (highSetFull v).erase i := by rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
      have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀_mem).1
      have hj₀_eq2 : (highSetFull v2).erase i = {j₀} := by
        have : (highSetFull v).erase i = (highSetFull v2).erase i := by
          ext j; simp only [Finset.mem_erase, highSetFull, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [← hother_eq j hji]; exact hj⟩
          · rintro ⟨hji, hj⟩; exact ⟨hji, by rw [hother_eq j hji]; exact hj⟩
        rw [← this, hj₀_eq]
      have hsame_b : (fGamma hn v).toAlloc.bundle i = (fGamma hn v2).toAlloc.bundle i := hsame
      by_cases hS : (fGamma hn v).toAlloc.bundle i = ∅
      · have hS2 : (fGamma hn v2).toAlloc.bundle i = ∅ := hsame_b ▸ hS
        have hchar : ∀ (u : Profile n m), ProfileVMon u → (highSetFull u).erase i = {j₀} →
            (fGamma hn u).toAlloc.bundle i = ∅ → fGamma hn u = singleFullAlloc j₀ := by
          intro u hu hset hu_empty
          have hL := lemma2_kFullOther_one_H hn hm hu hj₀i hset
          have hj₀_ge : 10 ≤ u j₀ Finset.univ := hL.1
          by_cases hRu : kFull u ≤ 1
          · have hother_lt : ∀ r : Fin n, r ≠ j₀ → u r Finset.univ < 10 := by
              intro r hrj; by_contra hge
              have hsub : ({j₀, r} : Finset (Fin n)) ⊆ highSetFull u := by
                intro x hx
                rcases Finset.mem_insert.mp hx with hxj | hx2
                · rw [hxj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ge⟩
                · rw [Finset.mem_singleton.mp hx2]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_lt.mp hge⟩
              have := Finset.card_le_card hsub
              rw [Finset.card_pair (Ne.symm hrj)] at this; unfold kFull at hRu; omega
            have hwin : bestBidderGamma hn u = j₀ := by
              haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
              apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
                (fun r => gScore r (u r Finset.univ)) (Finset.mem_univ j₀)
              intro r _ hrj
              rw [gScore_eq_id_of_ge_ten j₀ hj₀_ge]
              exact lt_of_lt_of_le ((gScore_lt_ten_iff r).mpr (hother_lt r hrj)) hj₀_ge
            unfold fGamma; rw [if_pos hRu, hwin]
          · set a := fGamma hn u
            have ha_opt : ∀ b : FullAlloc n m, PhiFull u b ≤ PhiFull u a := fun b => by
              have hdef : a = firstArgmax (fullAllocOrd n m) Finset.univ (fullAlloc_nonempty hn) (PhiFull u) := by
                simp [a, fGamma, hRu]
              rw [hdef]; exact firstArgmax_ge _ _ _ _ (Finset.mem_univ b)
            have h1 := ha_opt (singleFullAlloc j₀)
            rw [PhiFull_singleFullAlloc hm hu j₀] at h1
            have ha_wo : PhiFullWithout u i a = PhiFull u a := by
              have := PhiFull_eq_add_without u i a
              rw [hu_empty, (hu i).1, zero_add] at this; exact this.symm
            have hle_H : PhiFullWithout u i a ≤ HGamma hn u i :=
              le_maxVal (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hu_empty⟩)
            have hEq : PhiFullWithout u i a = u j₀ Finset.univ := by linarith [hL.2.1]
            exact hL.2.2 a hu_empty hEq
        rw [hchar v hv hj₀_eq hS, hchar v2 hv2 hj₀_eq2 hS2]
      · have hnotReg1 : ∀ (u : Profile n m), ProfileVMon u → kFullOther u i = 1 →
            (fGamma hn u).toAlloc.bundle i ≠ ∅ → ¬ kFull u ≤ 1 := by
          intro u hu hk1u hne hRu
          have hui_lt : u i Finset.univ < 10 := by
            by_contra hge
            have := kFull_eq_kFullOther_add u i
            have h10 : 10 ≤ u i Finset.univ := not_lt.mp hge
            simp only [hk1u, h10, ↓reduceIte] at this; omega
          rcases Finset.card_pos.mp (by omega : 0 < kFullOther u i) with ⟨j1, hj1⟩
          have hj1_ge : 10 ≤ u j1 Finset.univ := (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2
          set iStar := bestBidderGamma hn u
          have hiStar_ge := bestBidderGamma_ge hn u j1
          rw [gScore_eq_id_of_ge_ten j1 hj1_ge] at hiStar_ge
          have hi_ne : i ≠ iStar := by
            intro hEq
            have hlt := (gScore_lt_ten_iff i).mpr hui_lt
            dsimp only [iStar] at hEq; rw [← hEq] at hiStar_ge; linarith
          have hf0 : (fGamma hn u).toAlloc.bundle i = ∅ := by
            unfold fGamma; rw [if_pos hRu, singleFullAlloc_bundle_ne hi_ne]
          exact hne hf0
        exact hReg2_same (hnotReg1 v hv hk1 hS) (hnotReg1 v2 hv2 hk1' (hsame_b ▸ hS))
    · have hR1 : ¬ kFull v ≤ 1 := by
        have := kFull_eq_kFullOther_add v i; split_ifs at this <;> omega
      have hR2 : ¬ kFull v2 ≤ 1 := by
        have := kFull_eq_kFullOther_add v2 i; rw [← hk_eq] at this; split_ifs at this <;> omega
      exact hReg2_same hR1 hR2

/-- **Theorem 2(4):** Mechanism `Γ_n` satisfies exact Monotone Weak-IIA on `V_mon^n`. -/
theorem theorem2_part4_monotone_weak_iia {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsMonotoneWeakIIA fullBundle (fGamma (m := m) hn) := by
  intro v v' hv hv' a b hab hfa hdiff hfb
  have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [h] at h0; exact Finset.notMem_empty _ h0
  have hReg1_char : ∀ (u : Profile n m), kFull u ≤ 1 →
      ∀ x : FullAlloc n m, fGamma hn u = x →
      ∃ i : Fin n, x = singleFullAlloc i ∧
        (∀ j : Fin n, gScore j (u j Finset.univ) ≤ gScore i (u i Finset.univ)) ∧
        (∀ j : Fin n, gScore j (u j Finset.univ) = gScore i (u i Finset.univ) → j ≠ i → j < i) := by
    intro u hRu x hfu
    refine ⟨bestBidderGamma hn u, by rw [← hfu]; unfold fGamma; rw [if_pos hRu],
      bestBidderGamma_ge hn u, fun j hEq hne => bestBidderGamma_lt hn u hEq hne⟩
  have hReg2_opt : ∀ (u : Profile n m), ¬ kFull u ≤ 1 →
      ∀ x : FullAlloc n m, fGamma hn u = x →
        (∀ y : FullAlloc n m, PhiFull u y ≤ PhiFull u x) ∧
        (∀ y : FullAlloc n m, PhiFull u y = PhiFull u x → y ≠ x → (fullAllocOrd n m).lt x y) := by
    intro u hRu x hfu
    have hdef : x = firstArgmax (fullAllocOrd n m) Finset.univ (fullAlloc_nonempty hn) (PhiFull u) := by
      rw [← hfu]; simp [fGamma, hRu]
    rw [hdef]
    exact ⟨fun y => firstArgmax_ge _ _ _ _ (Finset.mem_univ y),
           fun y hEq hne => firstArgmax_lt _ _ _ _ (Finset.mem_univ y) hEq hne⟩
  have hReg2_act1 : ∀ (u : Profile n m), ProfileVMon u → ¬ kFull u ≤ 1 →
      ∀ x : FullAlloc n m, fGamma hn u = x → act x.toAlloc ≤ 1 →
      ∃ i : Fin n, x = singleFullAlloc i ∧ 10 ≤ u i Finset.univ ∧
        (∀ j : Fin n, u j Finset.univ ≤ u i Finset.univ) ∧
        (∀ j : Fin n, u j Finset.univ = u i Finset.univ → j ≠ i → j < i) := by
    intro u hu hRu x hfu hact1
    have hopt := hReg2_opt u hRu x hfu
    have hact_eq1 : act x.toAlloc = 1 := le_antisymm hact1 (fullAlloc_act_pos hm x)
    rcases fullAlloc_eq_singleFullAlloc_of_act_one hact_eq1 with ⟨i, rfl⟩
    have hPhi_x : PhiFull u (singleFullAlloc i) = u i Finset.univ := PhiFull_singleFullAlloc hm hu i
    have hmax : ∀ j : Fin n, u j Finset.univ ≤ u i Finset.univ := fun j => by
      have h := hopt.1 (singleFullAlloc j)
      rw [PhiFull_singleFullAlloc hm hu j, hPhi_x] at h; exact h
    have hi10 : 10 ≤ u i Finset.univ := by
      have hpos : 0 < (highSetFull u).card := by unfold kFull at hRu; omega
      rcases Finset.card_pos.mp hpos with ⟨j₀, hj₀⟩
      exact le_trans (Finset.mem_filter.mp hj₀).2 (hmax j₀)
    refine ⟨i, rfl, hi10, hmax, fun j hEq hji => ?_⟩
    have hPhi_eq : PhiFull u (singleFullAlloc j) = PhiFull u (singleFullAlloc i) := by
      rw [PhiFull_singleFullAlloc hm hu j, hPhi_x, hEq]
    have hne : singleFullAlloc (m := m) j ≠ singleFullAlloc i := by
      intro hE
      have := congrArg (fun z => z.toAlloc.bundle j) hE
      rw [singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne hji] at this
      exact huniv_ne this
    have hlt := hopt.2 (singleFullAlloc j) hPhi_eq hne
    by_contra hnotlt
    have hij : i < j := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hji)
    have hrev : (fullAllocOrd n m).lt (singleFullAlloc j) (singleFullAlloc i) :=
      allocOrd_single_of_lt hij huniv_ne
    exact (fullAllocOrd n m).irrefl _ ((fullAllocOrd n m).trans hlt hrev)
  by_cases hR1 : kFull v ≤ 1 <;> by_cases hR2 : kFull v' ≤ 1
  · -- Both Region I
    rcases hReg1_char v hR1 a hfa with ⟨i, ha_eq, hi_ge, hi_lt⟩
    rcases hReg1_char v' hR2 b hfb with ⟨j, hb_eq, hj_ge, hj_lt⟩
    have hij : i ≠ j := fun h => hab (ha_eq.trans (h ▸ hb_eq.symm))
    have hdi := hdiff i
    have hdj := hdiff j
    change v' i (a.toAlloc.bundle i) - v' i (b.toAlloc.bundle i) ≥
      v i (a.toAlloc.bundle i) - v i (b.toAlloc.bundle i) at hdi
    change v' j (a.toAlloc.bundle j) - v' j (b.toAlloc.bundle j) ≥
      v j (a.toAlloc.bundle j) - v j (b.toAlloc.bundle j) at hdj
    rw [ha_eq, hb_eq, singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne hij,
        (hv i).1, (hv' i).1, sub_zero, sub_zero] at hdi
    rw [ha_eq, hb_eq, singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne (Ne.symm hij),
        (hv j).1, (hv' j).1, zero_sub, zero_sub] at hdj
    have hg1 : gScore i (v i Finset.univ) ≤ gScore i (v' i Finset.univ) := gScore_mono i (by linarith)
    have hg2 : gScore j (v' j Finset.univ) ≤ gScore j (v j Finset.univ) := gScore_mono j (by linarith)
    have hEq1 : gScore j (v j Finset.univ) = gScore i (v i Finset.univ) := by linarith [hi_ge j, hj_ge i]
    have hEq2 : gScore i (v' i Finset.univ) = gScore j (v' j Finset.univ) := by linarith [hi_ge j, hj_ge i]
    exact lt_asymm (hi_lt j hEq1 (Ne.symm hij)) (hj_lt i hEq2 hij)
  · -- `v` Region I, `v'` Region II
    rcases hReg1_char v hR1 a hfa with ⟨i, ha_eq, hi_ge, _⟩
    by_cases hactb : act b.toAlloc ≤ 1
    · rcases hReg2_act1 v' hv' hR2 b hfb hactb with ⟨j, hb_eq, hj10, _, _⟩
      have hij : i ≠ j := fun h => hab (ha_eq.trans (h ▸ hb_eq.symm))
      have hdj := hdiff j
      change v' j (a.toAlloc.bundle j) - v' j (b.toAlloc.bundle j) ≥
        v j (a.toAlloc.bundle j) - v j (b.toAlloc.bundle j) at hdj
      rw [ha_eq, hb_eq, singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne (Ne.symm hij),
          (hv j).1, (hv' j).1, zero_sub, zero_sub] at hdj
      have hvj10 : 10 ≤ v j Finset.univ := by linarith
      have hvi_lt10 : v i Finset.univ < 10 := by
        by_contra hge
        have hsub : ({i, j} : Finset (Fin n)) ⊆ highSetFull v := by
          intro r hr
          rcases Finset.mem_insert.mp hr with hri | hr2
          · rw [hri]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩
          · rw [Finset.mem_singleton.mp hr2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj10⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hij] at this; unfold kFull at hR1; omega
      have h1 : gScore i (v i Finset.univ) < 10 := (gScore_lt_ten_iff i).mpr hvi_lt10
      have h2 : 10 ≤ gScore j (v j Finset.univ) := by rw [gScore_eq_id_of_ge_ten j hvj10]; exact hvj10
      linarith [hi_ge j]
    · have hactb2 : 2 ≤ act b.toAlloc := by omega
      have hb_opt := (hReg2_opt v' hR2 b hfb).1
      have hsub : (actSet b.toAlloc).erase i ⊆ highSetFull v := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hbj_ne : b.toAlloc.bundle j ≠ ∅ := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        have hsh := (lemma2_origin_shielding hv' hb_opt hactb2 hbj_ne).1
        have hdj := hdiff j
        change v' j (a.toAlloc.bundle j) - v' j (b.toAlloc.bundle j) ≥
          v j (a.toAlloc.bundle j) - v j (b.toAlloc.bundle j) at hdj
        rw [ha_eq, singleFullAlloc_bundle_ne hji, (hv j).1, (hv' j).1, zero_sub, zero_sub] at hdj
        have hmono : v j (b.toAlloc.bundle j) ≤ v j Finset.univ := (hv j).2 _ _ (Finset.subset_univ _)
        have h2r : (2 : ℝ) ≤ (act b.toAlloc : ℝ) := by exact_mod_cast hactb2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith⟩
      have hcard_er := Finset.card_le_card hsub
      by_cases hge2 : 2 ≤ ((actSet b.toAlloc).erase i).card
      · unfold kFull at hR1; omega
      · have hpos : 0 < ((actSet b.toAlloc).erase i).card := by
          have := Finset.pred_card_le_card_erase (s := actSet b.toAlloc) (a := i)
          unfold act at hactb2; omega
        rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj_high : j ∈ highSetFull v := hsub hj
        have hvj10 : 10 ≤ v j Finset.univ := (Finset.mem_filter.mp hj_high).2
        have hvi_lt10 : v i Finset.univ < 10 := by
          by_contra hge
          have hsub2 : ({i, j} : Finset (Fin n)) ⊆ highSetFull v := by
            intro r hr
            rcases Finset.mem_insert.mp hr with hri | hr2
            · rw [hri]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩
            · rw [Finset.mem_singleton.mp hr2]; exact hj_high
          have := Finset.card_le_card hsub2; rw [Finset.card_pair (Ne.symm hji)] at this
          unfold kFull at hR1; omega
        have h1 : gScore i (v i Finset.univ) < 10 := (gScore_lt_ten_iff i).mpr hvi_lt10
        have h2 : 10 ≤ gScore j (v j Finset.univ) := by rw [gScore_eq_id_of_ge_ten j hvj10]; exact hvj10
        linarith [hi_ge j]
  · -- `v` Region II, `v'` Region I
    rcases hReg1_char v' hR2 b hfb with ⟨j, hb_eq, hj_ge, hj_lt⟩
    by_cases hacta : act a.toAlloc ≤ 1
    · rcases hReg2_act1 v hv hR1 a hfa hacta with ⟨i, ha_eq, hi10, hi_max, hi_tie⟩
      have hij : i ≠ j := fun h => hab (ha_eq.trans (h ▸ hb_eq.symm))
      have hdi := hdiff i
      have hdj := hdiff j
      change v' i (a.toAlloc.bundle i) - v' i (b.toAlloc.bundle i) ≥
        v i (a.toAlloc.bundle i) - v i (b.toAlloc.bundle i) at hdi
      change v' j (a.toAlloc.bundle j) - v' j (b.toAlloc.bundle j) ≥
        v j (a.toAlloc.bundle j) - v j (b.toAlloc.bundle j) at hdj
      rw [ha_eq, hb_eq, singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne hij,
          (hv i).1, (hv' i).1, sub_zero, sub_zero] at hdi
      rw [ha_eq, hb_eq, singleFullAlloc_bundle_self, singleFullAlloc_bundle_ne (Ne.symm hij),
          (hv j).1, (hv' j).1, zero_sub, zero_sub] at hdj
      have hgi' : gScore i (v' i Finset.univ) = v' i Finset.univ :=
        gScore_eq_id_of_ge_ten i (by linarith)
      have hgj_le : gScore j (v' j Finset.univ) ≤ gScore j (v j Finset.univ) :=
        gScore_mono j (by linarith)
      have hgj_vs : gScore j (v j Finset.univ) ≤ v i Finset.univ ∧
          (gScore j (v j Finset.univ) = v i Finset.univ → j < i) := by
        by_cases hvj10 : v j Finset.univ < 10
        · have hlt := (gScore_lt_ten_iff j).mpr hvj10
          exact ⟨by linarith, fun hEq => by linarith⟩
        · rw [gScore_eq_id_of_ge_ten j (not_lt.mp hvj10)]
          exact ⟨hi_max j, fun hEq => hi_tie j hEq (Ne.symm hij)⟩
      have hEq1 : gScore j (v j Finset.univ) = v i Finset.univ := by linarith [hgj_vs.1, hj_ge i]
      have hEq2 : gScore i (v' i Finset.univ) = gScore j (v' j Finset.univ) := by linarith [hgj_vs.1, hj_ge i]
      exact lt_asymm (hgj_vs.2 hEq1) (hj_lt i hEq2 hij)
    · have hacta2 : 2 ≤ act a.toAlloc := by omega
      have ha_opt := (hReg2_opt v hR1 a hfa).1
      have hsub : (actSet a.toAlloc).erase j ⊆ highSetFull v' := by
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hai_ne : a.toAlloc.bundle i ≠ ∅ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        have hsh := (lemma2_origin_shielding hv ha_opt hacta2 hai_ne).1
        have hdi := hdiff i
        change v' i (a.toAlloc.bundle i) - v' i (b.toAlloc.bundle i) ≥
          v i (a.toAlloc.bundle i) - v i (b.toAlloc.bundle i) at hdi
        rw [hb_eq, singleFullAlloc_bundle_ne hij, (hv i).1, (hv' i).1, sub_zero, sub_zero] at hdi
        have hmono : v' i (a.toAlloc.bundle i) ≤ v' i Finset.univ := (hv' i).2 _ _ (Finset.subset_univ _)
        have h2r : (2 : ℝ) ≤ (act a.toAlloc : ℝ) := by exact_mod_cast hacta2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩
      have hcard_er := Finset.card_le_card hsub
      by_cases hge2 : 2 ≤ ((actSet a.toAlloc).erase j).card
      · unfold kFull at hR2; omega
      · have hpos : 0 < ((actSet a.toAlloc).erase j).card := by
          have := Finset.pred_card_le_card_erase (s := actSet a.toAlloc) (a := j)
          unfold act at hacta2; omega
        rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hi_high : i ∈ highSetFull v' := hsub hi
        have hvi10 : 10 ≤ v' i Finset.univ := (Finset.mem_filter.mp hi_high).2
        have hvj_lt10 : v' j Finset.univ < 10 := by
          by_contra hge
          have hsub2 : ({i, j} : Finset (Fin n)) ⊆ highSetFull v' := by
            intro r hr
            rcases Finset.mem_insert.mp hr with hri | hr2
            · rw [hri]; exact hi_high
            · rw [Finset.mem_singleton.mp hr2]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩
          have := Finset.card_le_card hsub2; rw [Finset.card_pair hij] at this
          unfold kFull at hR2; omega
        have h1 : gScore j (v' j Finset.univ) < 10 := (gScore_lt_ten_iff j).mpr hvj_lt10
        have h2 : 10 ≤ gScore i (v' i Finset.univ) := by rw [gScore_eq_id_of_ge_ten i hvi10]; exact hvi10
        linarith [hj_ge i]
  · -- Both Region II
    have hopt1 := hReg2_opt v hR1 a hfa
    have hopt2 := hReg2_opt v' hR2 b hfb
    have hsum : ∑ i : Fin n, (v i (a.toAlloc.bundle i) - v i (b.toAlloc.bundle i)) ≤
        ∑ i : Fin n, (v' i (a.toAlloc.bundle i) - v' i (b.toAlloc.bundle i)) :=
      Finset.sum_le_sum (fun i _ => hdiff i)
    have hPhi_diff : PhiFull v a - PhiFull v b ≤ PhiFull v' a - PhiFull v' b := by
      unfold PhiFull
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
      linarith
    have hEq1 : PhiFull v b = PhiFull v a := by linarith [hopt1.1 b, hopt2.1 a]
    have hEq2 : PhiFull v' a = PhiFull v' b := by linarith [hopt1.1 b, hopt2.1 a]
    exact (fullAllocOrd n m).irrefl a
      ((fullAllocOrd n m).trans (hopt1.2 b hEq1 (Ne.symm hab)) (hopt2.2 a hEq2 hab))

/-- **Theorem 2(5):** Menu prices of `Γ_n` are globally continuous on `V_mon^{n-1}` for `S ∈ {∅, M}`. -/
theorem theorem2_part5_menu_continuous {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (i : Fin n)
    (S : Finset (Fin m)) (hS_end : S = ∅ ∨ S = Finset.univ) :
    MenuContinuousAt (menuGamma (m := m) hn) i S := by
  intro v hv ε hε
  rcases hS_end with rfl | rfl
  · refine ⟨1, by norm_num, fun v' _ _ => ?_⟩
    simp [menuGamma, hε]
  · have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
      intro h
      have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      rw [h] at h0; exact Finset.notMem_empty _ h0
    let M := maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => v j Finset.univ)
    have hk_zero_iff : ∀ u : Profile n m,
        kFullOther u i = 0 ↔ ∀ j : Fin n, j ≠ i → u j Finset.univ < 10 := by
      intro u
      rw [kFullOther, highSetFull, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h j hji; by_contra hge
        exact h j (Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩⟩)
      · intro h j hj
        linarith [h j (Finset.mem_erase.mp hj).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hH_upper : ∀ (u : Profile n m) (δ : ℝ), ProfileVMon u → 0 ≤ δ →
        (∀ j : Fin n, j ≠ i → u j Finset.univ ≤ 10 + δ) →
        HGamma hn u i ≤ 10 + (n : ℝ) * δ := by
      intro u δ hu hδ hub
      apply maxVal_le
      intro b hb
      have hbi : b.toAlloc.bundle i = ∅ := (Finset.mem_filter.mp hb).2
      have hsub : actSet b.toAlloc ⊆ Finset.univ.erase i := by
        intro j hj
        have hne : b.toAlloc.bundle j ≠ ∅ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_erase.mpr ⟨fun h => hne (h ▸ hbi), Finset.mem_univ j⟩
      have hsum_le : ∑ j ∈ Finset.univ.erase i, u j (b.toAlloc.bundle j) ≤
          (act b.toAlloc : ℝ) * (10 + δ) := by
        have hsplit : ∑ j ∈ Finset.univ.erase i, u j (b.toAlloc.bundle j) =
            ∑ j ∈ actSet b.toAlloc, u j (b.toAlloc.bundle j) := by
          symm; apply Finset.sum_subset hsub
          intro j _ hjnot
          have hbe : b.toAlloc.bundle j = ∅ := by
            by_contra hne; exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          rw [hbe, (hu j).1]
        rw [hsplit]
        have h1 : ∑ j ∈ actSet b.toAlloc, u j (b.toAlloc.bundle j) ≤ ∑ _j ∈ actSet b.toAlloc, (10 + δ) :=
          Finset.sum_le_sum (fun j hj => le_trans ((hu j).2 _ _ (Finset.subset_univ _))
            (hub j (Finset.mem_erase.mp (hsub hj)).1))
        rw [Finset.sum_const, nsmul_eq_mul] at h1; exact h1
      have hlin := linear_minus_pen_bound (act b.toAlloc) (fullAlloc_act_pos hm b) δ hδ
      have hrn : (act b.toAlloc : ℝ) ≤ (n : ℝ) := by
        have : act b.toAlloc ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        simpa using (Nat.cast_le (α := ℝ)).mpr this
      unfold PhiFullWithout; nlinarith
    rcases lt_trichotomy M 10 with hMlt | hMeq | hMgt
    · let δ := min ((10 - M) / 2) (ε / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨δ, hδ_pos, fun v' hv' hclose => ?_⟩
      have hk0_v : kFullOther v i = 0 := (hk_zero_iff v).mpr (fun j hji =>
        lt_of_le_of_lt (le_maxVal (hs := erase_univ_nonempty hn i) (score := fun r => v r Finset.univ)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) hMlt)
      have hk0_v' : kFullOther v' i = 0 := (hk_zero_iff v').mpr (fun j hji => by
        have h1 := (abs_sub_lt_iff.mp (hclose j hji Finset.univ)).1
        have hle : v j Finset.univ ≤ M := le_maxVal (hs := erase_univ_nonempty hn i)
          (score := fun r => v r Finset.univ) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        have hδ1 : δ ≤ (10 - M) / 2 := min_le_left _ _
        linarith)
      simp only [menuGamma, huniv_ne, ↓reduceIte, hk0_v, hk0_v']
      have h1 := gInv_lipschitz i
        (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (v' j Finset.univ)))
        (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (v j Finset.univ)))
      have h2 : |maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (v' j Finset.univ)) -
          maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i) (fun j => gScore j (v j Finset.univ))| ≤
          (4 / 3 : ℝ) * δ := by
        apply maxVal_abs_sub_le; intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        have hg := gScore_lipschitz j (v' j Finset.univ) (v j Finset.univ)
        linarith [hclose j hji Finset.univ]
      have hδ2 : δ ≤ ε / 4 := min_le_right _ _
      linarith
    · rcases exists_eq_maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
        (fun j => v j Finset.univ) with ⟨j₀, hj₀, hj₀_eq⟩
      have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
      have hkv_pos : 1 ≤ kFullOther v i := Finset.card_pos.mpr
        ⟨j₀, Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩⟩⟩
      have hkv_ne : kFullOther v i ≠ 0 := by omega
      have hmenu_v : menuGamma hn v i Finset.univ = 10 := by
        simp only [menuGamma, huniv_ne, ↓reduceIte, hkv_ne]
        apply le_antisymm
        · rw [pGammaII_univ hn hm hv i]
          have := hH_upper v 0 hv le_rfl (fun j hji => by
            have := le_maxVal (hs := erase_univ_nonempty hn i) (score := fun r => v r Finset.univ)
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            linarith)
          linarith
        · exact lemma2_pGammaII_ge_ten hn hm hv hkv_pos huniv_ne
      let δ := ε / (4 * (n : ℝ))
      have hδ_pos : 0 < δ := by unfold δ; positivity
      refine ⟨δ, hδ_pos, fun v' hv' hclose => ?_⟩
      rw [hmenu_v]
      have hub : ∀ j : Fin n, j ≠ i → v' j Finset.univ ≤ 10 + δ := fun j hji => by
        have h1 := (abs_sub_lt_iff.mp (hclose j hji Finset.univ)).1
        have hle : v j Finset.univ ≤ 10 := by
          rw [← hMeq]; exact le_maxVal (hs := erase_univ_nonempty hn i)
            (score := fun r => v r Finset.univ) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        linarith
      by_cases hkv' : kFullOther v' i = 0
      · simp only [menuGamma, huniv_ne, ↓reduceIte, hkv']
        have hM_le10 : maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (v' j Finset.univ)) ≤ 10 :=
          maxVal_le (fun j hj => le_of_lt ((gScore_lt_ten_iff j).mpr
            ((hk_zero_iff v').mp hkv' j (Finset.mem_erase.mp hj).1)))
        have hM_ge : 10 - (4 / 3 : ℝ) * δ ≤
            maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
              (fun j => gScore j (v' j Finset.univ)) := by
          have h1 := le_maxVal (hs := erase_univ_nonempty hn i)
            (score := fun j => gScore j (v' j Finset.univ)) hj₀
          have hlip := gScore_lipschitz j₀ (v' j₀ Finset.univ) (v j₀ Finset.univ)
          have hval : gScore j₀ (v j₀ Finset.univ) = 10 := by
            rw [show v j₀ Finset.univ = 10 by linarith, gScore_ten]
          rw [hval] at hlip
          linarith [(abs_sub_le_iff.mp hlip).2, hclose j₀ hj₀i Finset.univ]
        have hM_abs : |maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (v' j Finset.univ)) - 10| ≤ (4 / 3 : ℝ) * δ := by
          rw [abs_sub_le_iff]; constructor <;> linarith
        have hlip := gInv_lipschitz i
          (maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
            (fun j => gScore j (v' j Finset.univ))) 10
        rw [gInv_ten] at hlip
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h4nδ : 4 * (n : ℝ) * δ = ε := by unfold δ; field_simp
        nlinarith
      · simp only [menuGamma, huniv_ne, ↓reduceIte, hkv']
        have hpos : 1 ≤ kFullOther v' i := Nat.pos_of_ne_zero hkv'
        have hlo := lemma2_pGammaII_ge_ten hn hm hv' hpos huniv_ne
        have hhi : pGammaII hn v' i Finset.univ ≤ 10 + (n : ℝ) * δ := by
          rw [pGammaII_univ hn hm hv' i]; exact hH_upper v' δ hv' (le_of_lt hδ_pos) hub
        have h4nδ : 4 * (n : ℝ) * δ = ε := by unfold δ; field_simp
        rw [abs_sub_lt_iff]; constructor <;> nlinarith
    · rcases exists_eq_maxVal (Finset.univ.erase i) (erase_univ_nonempty hn i)
        (fun j => v j Finset.univ) with ⟨j₀, hj₀, hj₀_eq⟩
      have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
      have hkv_ne : kFullOther v i ≠ 0 := by
        have hpos : 0 < kFullOther v i := Finset.card_pos.mpr
          ⟨j₀, Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩⟩⟩
        omega
      let δ := min ((M - 10) / 2) (ε / (2 * (n : ℝ)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      refine ⟨δ, hδ_pos, fun v' hv' hclose => ?_⟩
      have hkv'_ne : kFullOther v' i ≠ 0 := by
        have h1 := (abs_sub_lt_iff.mp (hclose j₀ hj₀i Finset.univ)).2
        have hδ1 : δ ≤ (M - 10) / 2 := min_le_left _ _
        have hpos : 0 < kFullOther v' i := Finset.card_pos.mpr
          ⟨j₀, Finset.mem_erase.mpr ⟨hj₀i, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩⟩⟩
        omega
      simp only [menuGamma, huniv_ne, ↓reduceIte, hkv_ne, hkv'_ne, pGammaII_univ hn hm hv i,
        pGammaII_univ hn hm hv' i]
      have hPhi_diff : ∀ b : FullAlloc n m, |PhiFullWithout v' i b - PhiFullWithout v i b| ≤ (n : ℝ) * δ := by
        intro b
        have heq : PhiFullWithout v' i b - PhiFullWithout v i b =
            ∑ j ∈ Finset.univ.erase i, (v' j (b.toAlloc.bundle j) - v j (b.toAlloc.bundle j)) := by
          unfold PhiFullWithout
          rw [show (∑ j ∈ Finset.univ.erase i, v' j (b.toAlloc.bundle j)) - pen (act b.toAlloc) -
              ((∑ j ∈ Finset.univ.erase i, v j (b.toAlloc.bundle j)) - pen (act b.toAlloc)) =
              (∑ j ∈ Finset.univ.erase i, v' j (b.toAlloc.bundle j)) -
              (∑ j ∈ Finset.univ.erase i, v j (b.toAlloc.bundle j)) by ring]
          rw [← Finset.sum_sub_distrib]
        rw [heq]
        have h1 := Finset.abs_sum_le_sum_abs
          (fun j : Fin n => v' j (b.toAlloc.bundle j) - v j (b.toAlloc.bundle j)) (Finset.univ.erase i)
        have h2 : ∑ j ∈ Finset.univ.erase i, |v' j (b.toAlloc.bundle j) - v j (b.toAlloc.bundle j)| ≤
            ∑ _j ∈ Finset.univ.erase i, δ :=
          Finset.sum_le_sum (fun j hj => le_of_lt (hclose j (Finset.mem_erase.mp hj).1 (b.toAlloc.bundle j)))
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := by
          have : (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        nlinarith
      have hH_diff : |HGamma hn v' i - HGamma hn v i| ≤ (n : ℝ) * δ :=
        maxVal_abs_sub_le (fun b _ => hPhi_diff b)
      have hδ2 : δ ≤ ε / (2 * (n : ℝ)) := min_le_right _ _
      have h2n : 2 * (n : ℝ) * δ ≤ ε := (le_div_iff₀' (by positivity)).mp hδ2
      nlinarith

/-- **Theorem 2(6):** Mechanism `Γ_n` is NOT a global affine maximizer on `int(V_mon)^n`
(exact Farkas certificate on `4(n - 1)` strictly monotone additive profiles). -/
theorem theorem2_part6_not_affine {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ¬ IsGlobalAffineMaximizer fullBundle (fGamma (m := m) hn) := by
  rintro ⟨w, c, hw_nonneg, ⟨i_pos, hi_pos⟩, haff⟩
  let b0 : Fin n := ⟨0, by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  let vTest : Fin n → ℝ → ℝ → Profile n m := fun j x y r =>
    if r = b0 then addVal (fun _ => x / (m : ℝ))
    else if r = j then addVal (fun _ => y / (m : ℝ))
    else addVal (fun _ => 1 / (10 * (m : ℝ)))
  have hconst_univ : ∀ z : ℝ, addVal (fun _ : Fin m => z / (m : ℝ)) Finset.univ = z := fun z => by
    unfold addVal
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hTest_eval : ∀ (j : Fin n) (hj : j ≠ b0) (x y : ℝ),
      1 / 2 < x → x < 10 → 1 < y → y < 10 →
      ProfileIntVMon (vTest j x y) ∧
      (phiPL y < x → fGamma hn (vTest j x y) = singleFullAlloc b0) ∧
      (x < phiPL y → fGamma hn (vTest j x y) = singleFullAlloc j) := by
    intro j hj x y hx0 hx10 hy0 hy10
    have hint : ProfileIntVMon (vTest j x y) := by
      intro r; dsimp [vTest]; split_ifs
      · exact intVMon_addVal (fun _ => by positivity)
      · exact intVMon_addVal (fun _ => by positivity)
      · exact intVMon_addVal (fun _ => by positivity)
    have hvb0 : vTest j x y b0 Finset.univ = x := by simp only [vTest, ↓reduceIte]; exact hconst_univ x
    have hvj : vTest j x y j Finset.univ = y := by simp only [vTest, hj, ↓reduceIte]; exact hconst_univ y
    have hvr : ∀ r : Fin n, r ≠ b0 → r ≠ j → vTest j x y r Finset.univ = 1 / 10 := fun r hr0 hrj => by
      simp only [vTest, hr0, hrj, ↓reduceIte]
      have h1 : (fun _ : Fin m => 1 / (10 * (m : ℝ))) = (fun _ : Fin m => (1 / 10 : ℝ) / (m : ℝ)) := by
        funext _; field_simp
      rw [h1]; exact hconst_univ (1 / 10)
    have hk0 : kFull (vTest j x y) = 0 := by
      rw [kFull, highSetFull, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      by_cases hr0 : r = b0
      · subst hr0; rw [hvb0]; linarith
      · by_cases hrj : r = j
        · subst hrj; rw [hvj]; linarith
        · rw [hvr r hr0 hrj]; norm_num
    have hj_val : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hgb0 : gScore b0 (vTest j x y b0 Finset.univ) = x := by simp [gScore, b0, hvb0]
    have hgj : gScore j (vTest j x y j Finset.univ) = phiPL y := by simp [gScore, hj_val, hvj]
    have hgr_lt : ∀ r : Fin n, r ≠ b0 → r ≠ j → gScore r (vTest j x y r Finset.univ) < 1 / 2 := by
      intro r hr0 hrj
      rw [hvr r hr0 hrj]; unfold gScore; split_ifs
      · norm_num
      · unfold phiPL; norm_num
    have hphi_gt : 1 / 2 < phiPL y := by
      have h1 : phiPL 1 < phiPL y := phiPL_strictMono hy0
      have h2 : phiPL 1 = 1 / 2 := by unfold phiPL; norm_num
      linarith
    refine ⟨hint, ?_, ?_⟩
    · intro hlt
      have hwin : bestBidderGamma hn (vTest j x y) = b0 := by
        haveI : Nonempty (Fin n) := ⟨b0⟩
        apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
          (fun r => gScore r (vTest j x y r Finset.univ)) (Finset.mem_univ b0)
        intro r _ hrb0; rw [hgb0]
        by_cases hrj : r = j
        · subst hrj; rw [hgj]; exact hlt
        · linarith [hgr_lt r hrb0 hrj]
      unfold fGamma; simp only [hk0, Nat.zero_le, ↓reduceIte, hwin]
    · intro hlt
      have hwin : bestBidderGamma hn (vTest j x y) = j := by
        haveI : Nonempty (Fin n) := ⟨b0⟩
        apply firstArgmax_eq_of_strict (revFinOrd n) Finset.univ Finset.univ_nonempty
          (fun r => gScore r (vTest j x y r Finset.univ)) (Finset.mem_univ j)
        intro r _ hrj; rw [hgj]
        by_cases hrb0 : r = b0
        · subst hrb0; rw [hgb0]; exact hlt
        · linarith [hgr_lt r hrb0 hrj]
      unfold fGamma; simp only [hk0, Nat.zero_le, ↓reduceIte, hwin]
  have haff_single : ∀ (v : Profile n m) (hv : ProfileIntVMon v) (k : Fin n),
      (∑ r : Fin n, w r * v r (fullBundle (singleFullAlloc k) r)) + c (singleFullAlloc k) =
        w k * v k Finset.univ + c (singleFullAlloc k) := by
    intro v hv k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hzero : ∑ r ∈ Finset.univ.erase k, w r * v r (fullBundle (singleFullAlloc k) r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      change w r * v r ((singleFullAlloc k).toAlloc.bundle r) = 0
      rw [singleFullAlloc_bundle_ne hrk, (hv r).1, mul_zero]
    rw [hzero, add_zero]
    change w k * v k ((singleFullAlloc k).toAlloc.bundle k) + c (singleFullAlloc k) = _
    rw [singleFullAlloc_bundle_self]
  have hzero_pair : ∀ j : Fin n, j ≠ b0 → w b0 = 0 ∧ w j = 0 := by
    intro j hj
    let e0 := singleFullAlloc (m := m) b0
    let ej := singleFullAlloc (m := m) j
    have h4 : ∀ (x y : ℝ), 1 / 2 < x → x < 10 → 1 < y → y < 10 →
        (phiPL y < x → w j * y + c ej ≤ w b0 * x + c e0) ∧
        (x < phiPL y → w b0 * x + c e0 ≤ w j * y + c ej) := by
      intro x y hx0 hx10 hy0 hy10
      rcases hTest_eval j hj x y hx0 hx10 hy0 hy10 with ⟨hint, hwin0, hwinj⟩
      have hvb0 : vTest j x y b0 Finset.univ = x := by simp only [vTest, ↓reduceIte]; exact hconst_univ x
      have hvj : vTest j x y j Finset.univ = y := by simp only [vTest, hj, ↓reduceIte]; exact hconst_univ y
      constructor
      · intro hlt
        have h := haff (vTest j x y) hint ej
        rw [hwin0 hlt, haff_single _ hint b0, haff_single _ hint j, hvb0, hvj] at h; exact h
      · intro hlt
        have h := haff (vTest j x y) hint e0
        rw [hwinj hlt, haff_single _ hint b0, haff_single _ hint j, hvb0, hvj] at h; exact h
    have hi1 : w j * 2 + c ej ≤ w b0 * (11 / 10 : ℝ) + c e0 :=
      (h4 (11 / 10) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
        (by rw [phiPL_two]; norm_num)
    have hi2 : w b0 * (9 / 10 : ℝ) + c e0 ≤ w j * 2 + c ej :=
      (h4 (9 / 10) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
        (by rw [phiPL_two]; norm_num)
    have hi3 : w j * 4 + c ej ≤ w b0 * (21 / 10 : ℝ) + c e0 :=
      (h4 (21 / 10) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
        (by rw [phiPL_four]; norm_num)
    have hi4 : w b0 * (59 / 10 : ℝ) + c e0 ≤ w j * 7 + c ej :=
      (h4 (59 / 10) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
        (by rw [phiPL_seven]; norm_num)
    have hwb0_nonneg : 0 ≤ w b0 := hw_nonneg b0
    have hwj_nonneg : 0 ≤ w j := hw_nonneg j
    constructor <;> linarith
  by_cases hi0 : i_pos = b0
  · let b1 : Fin n := ⟨1, by omega⟩
    have hb1 : b1 ≠ b0 := fun h => by
      have := congrArg Fin.val h; dsimp [b1, b0] at this; omega
    have hz := (hzero_pair b1 hb1).1
    rw [hi0] at hi_pos; linarith
  · exact absurd hi_pos (not_lt.mpr (le_of_eq (hzero_pair i_pos hi0).2))

/-- **Theorem 2 (Complete-Allocation Disproof via Mechanism `Γ_n`):** For every `n >= 2` and
`m >= 2`, there exists an explicit deterministic complete-allocation combinatorial auction
`(f, p)` on `V_mon^n → FullAlloc n m` that is NOT a global affine maximizer on `int(V_mon)^n`,
while simultaneously satisfying DSIC, IR, NPT, zero payment for `∅`, onto `FullAlloc n m`,
strong interior surjectivity on `int(V_mon)^n`, exact ANB, exact Monotone Weak-IIA, and
globally continuous menus on `S ∈ {∅, univ}`. -/
theorem theorem2_gamma_disproof {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (f : Profile n m → FullAlloc n m) (p : Profile n m → Fin n → ℝ)
      (menu : Profile n m → Fin n → Finset (Fin m) → ℝ),
      IsDSIC fullBundle f p ∧
      IsIR fullBundle f p ∧
      IsNPT p ∧
      ZeroEmptyPay fullBundle f p ∧
      IsOnto f ∧
      StronglyOntoInt f ∧
      IsANB fullBundle f ∧
      IsMonotoneWeakIIA fullBundle f ∧
      MenuIndep menu ∧
      (∀ v, ProfileVMon v → ∀ i, p v i = menu v i (fullBundle (f v) i)) ∧
      (∀ v, ProfileVMon v → ∀ i S, (S = ∅ ∨ S = Finset.univ) →
        v i S - menu v i S ≤ v i (fullBundle (f v) i) - p v i) ∧
      (∀ i S, S = ∅ ∨ S = Finset.univ → MenuContinuousAt menu i S) ∧
      ¬ IsGlobalAffineMaximizer fullBundle f := by
  have hm1 : 1 ≤ m := by omega
  rcases theorem2_part1_dsic_ir_npt (m := m) hn hm1 with ⟨hdsic, hir, hnpt, hzero⟩
  have hstrong := theorem2_part2_strongly_onto (m := m) hn hm1
  exact ⟨fGamma hn, pGamma hn, menuGamma hn,
    hdsic, hir, hnpt, hzero, hstrong.toIsOnto, hstrong,
    theorem2_part3_anb hn hm1,
    theorem2_part4_monotone_weak_iia hn hm1,
    menuGamma_indep hn,
    fun v hv i => (gamma_menu_rationalizes hn hm1 hv i).2.2.1,
    fun v hv i S hS => (gamma_menu_rationalizes hn hm1 hv i).2.2.2 S (fun _ => hS),
    theorem2_part5_menu_continuous hn hm1,
    theorem2_part6_not_affine hn hm1⟩

end

#print axioms fe309_disproof
#print axioms theorem1_part1_dsic_ir_npt
#print axioms theorem1_part2_strongly_onto
#print axioms theorem1_part3_anb
#print axioms theorem1_part4_monotone_weak_iia
#print axioms theorem1_part5_player_decisive
#print axioms theorem1_part6_menu_continuous
#print axioms theorem1_part7_not_affine
#print axioms theorem2_gamma_disproof

end FE309
