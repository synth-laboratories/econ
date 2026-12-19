
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

noncomputable section

namespace FE190

/-- Each bidder values receiving at least one acceptable good. -/
structure Market (I G : Type) where
  value : I → ℝ
  positive : ∀ i, 0 < value i
  accepts : I → Set G

/-- An allocation can leave goods unassigned. -/
abbrev Allocation (I G : Type) := G → Option I

def bundleValue {I G : Type} (M : Market I G) (a : Allocation I G) (i : I) : ℝ := by
  classical
  exact if ∃ g, g ∈ M.accepts i ∧ a g = some i then M.value i else 0

def welfare {I G : Type} [Fintype I] (M : Market I G) (a : Allocation I G) : ℝ :=
  ∑ i, bundleValue M a i

def excludes {I G : Type} (a : Allocation I G) (i : I) : Prop :=
  ∀ g, a g ≠ some i

/-- The allocation maximizes welfare. For each winner the payment is the
    externality, witnessed by an optimal allocation excluding that winner. -/
def IsVCG {I G : Type} [Fintype I] (M : Market I G) (a : Allocation I G)
    (pay : I → ℝ) : Prop :=
  (∀ a' : Allocation I G, welfare M a' ≤ welfare M a) ∧
  ∀ i, (∃ g, a g = some i) →
    ∃ b : Allocation I G, excludes b i ∧
      (∀ c : Allocation I G, excludes c i → welfare M c ≤ welfare M b) ∧
      pay i = welfare M b - (welfare M a - bundleValue M a i)

/-- Both bidders accept the unique good and value it at one. -/
def twins : Market Bool Unit where
  value := fun _ => 1
  positive := fun _ => zero_lt_one
  accepts := fun _ => Set.univ

def award (w : Bool) : Allocation Bool Unit := fun _ => some w

theorem twins_bundle (a : Allocation Bool Unit) (i : Bool) :
    bundleValue twins a i = if a () = some i then (1 : ℝ) else 0 := by
  classical
  by_cases h : a () = some i <;> simp [bundleValue, twins, h]

theorem twins_welfare_le (a : Allocation Bool Unit) : welfare twins a ≤ 1 := by
  cases h : a () with
  | none => simp [welfare, twins_bundle, h]
  | some i => cases i <;> simp [welfare, twins_bundle, h]

theorem award_welfare (w : Bool) : welfare twins (award w) = 1 := by
  cases w <;> simp [welfare, twins_bundle, award]

theorem winner_pays_one (w : Bool) (pay : Bool → ℝ)
    (h : IsVCG twins (award w) pay) : pay w = 1 := by
  obtain ⟨b, _, hmax, hp⟩ := h.2 w ⟨(), rfl⟩
  have hout : excludes (award (!w)) w := by
    cases w <;> simp [excludes, award]
  have hw : welfare twins b = 1 := by
    apply le_antisymm (twins_welfare_le b)
    simpa only [award_welfare] using hmax (award (!w)) hout
  rw [hp, hw, award_welfare, twins_bundle]
  simp [award]

/-- A common bid domain, without an imposed upper bound. -/
structure BidDomain where
  allowed : Set ℝ
  nonneg : ∀ x ∈ allowed, 0 ≤ x
  zero_mem : (0 : ℝ) ∈ allowed

abbrev BidDomain.Bid (d : BidDomain) := {x : ℝ // x ∈ d.allowed}

def realBids : BidDomain where
  allowed := {x | 0 ≤ x}
  nonneg := fun _ h => h
  zero_mem := by simp

/-- With two bidders there is only one nonsingleton tied set. -/
structure TieRule where
  prob : Bool → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : prob true + prob false = 1

def winProb (d : BidDomain) (t : TieRule) (p : Bool → d.Bid) (i : Bool) : ℝ :=
  if (p (!i)).val < (p i).val then 1
  else if (p i).val < (p (!i)).val then 0
  else t.prob i

theorem winProb_nonneg (d : BidDomain) (t : TieRule) (p : Bool → d.Bid) (i : Bool) :
    0 ≤ winProb d t p i := by
  unfold winProb
  split
  · exact zero_le_one
  · split
    · exact le_rfl
    · exact t.nonneg i

def firstPrice (d : BidDomain) (p : Bool → d.Bid) (w i : Bool) : ℝ :=
  if i = w then (p i).val else 0

/-- Losing gives zero. Winning gives the bundle value less the bid. -/
def expected (M : Market Bool Unit) (d : BidDomain) (t : TieRule)
    (p : Bool → d.Bid) (i : Bool) : ℝ :=
  winProb d t p i * (bundleValue M (award i) i - (p i).val)

/-- Pure-plan dominance against every surviving opposing pure profile,
    with a strict improvement against at least one such profile. -/
def WeaklyDominates {I A : Type} [DecidableEq I] (u : (I → A) → I → ℝ)
    (S : I → Set A) (i : I) (a b : A) : Prop :=
  (∀ p : I → A, (∀ j, j ≠ i → p j ∈ S j) →
    u (Function.update p i b) i ≤ u (Function.update p i a) i) ∧
  (∃ p : I → A, (∀ j, j ≠ i → p j ∈ S j) ∧
    u (Function.update p i b) i < u (Function.update p i a) i)

/-- One simultaneous deletion round. All comparisons use the old sets. -/
def deleteRound {I A : Type} [DecidableEq I] (u : (I → A) → I → ℝ)
    (S : I → Set A) (i : I) : Set A :=
  {b | b ∈ S i ∧ ¬ ∃ a, a ∈ S i ∧ WeaklyDominates u S i a b}

/-- In a one-good game a complete pure plan is just the initial bid. -/
theorem interior_dominates_ge_one (d : BidDomain) (t : TieRule) (i : Bool)
    (a b : d.Bid) (ha0 : 0 < a.val) (ha1 : a.val < 1) (hb : 1 ≤ b.val) :
    WeaklyDominates (expected twins d t) (fun _ => Set.univ) i a b := by
  have hz (p : Bool → d.Bid) :
      expected twins d t (Function.update p i b) i ≤ 0 := by
    unfold expected
    apply mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg d t _ i)
    simpa [twins_bundle, award] using sub_nonpos.mpr hb
  constructor
  · intro p _
    refine le_trans (hz p) ?_
    unfold expected
    apply mul_nonneg (winProb_nonneg d t _ i)
    simpa [twins_bundle, award] using sub_nonneg.mpr ha1.le
  · let p : Bool → d.Bid := fun _ => ⟨0, d.zero_mem⟩
    refine ⟨p, fun _ _ => Set.mem_univ _, ?_⟩
    have hne : (!i) ≠ i := by cases i <;> decide
    have hw : winProb d t (Function.update p i a) i = 1 := by
      unfold winProb
      apply ite_eq_left
      rw [Function.update_of_ne hne, Function.update_self]
      exact ha0
    refine lt_of_le_of_lt (hz p) ?_
    rw [expected, hw, one_mul]
    simpa [twins_bundle, award] using sub_pos.mpr ha1

theorem interior_dominates_one (d : BidDomain) (t : TieRule) (i : Bool)
    (a b : d.Bid) (ha0 : 0 < a.val) (ha1 : a.val < 1) (hb : b.val = 1) :
    WeaklyDominates (expected twins d t) (fun _ => Set.univ) i a b :=
  interior_dominates_ge_one d t i a b ha0 ha1 hb.ge

/-- Even allowing either winner, no profile surviving the first round can
    deliver the pivot payments. This argument does not require Nash play. -/
theorem no_first_round_profile (d : BidDomain) (t : TieRule)
    (a : d.Bid) (ha0 : 0 < a.val) (ha1 : a.val < 1)
    (p : Bool → d.Bid) (w : Bool)
    (hs : ∀ i, p i ∈ deleteRound (expected twins d t) (fun _ => Set.univ) i) :
    ¬ IsVCG twins (award w) (firstPrice d p w) := by
  intro h
  have hp : (p w).val = 1 := by
    simpa [firstPrice] using winner_pays_one w (firstPrice d p w) h
  exact (hs w).2 ⟨a, Set.mem_univ _, interior_dominates_one d t w a (p w) ha0 ha1 hp⟩

theorem real_first_round_obstruction (t : TieRule) (p : Bool → realBids.Bid) (w : Bool)
    (hs : ∀ i, p i ∈ deleteRound (expected twins realBids t) (fun _ => Set.univ) i) :
    ¬ IsVCG twins (award w) (firstPrice realBids p w) := by
  let a : realBids.Bid := ⟨1 / 2, by norm_num [realBids]⟩
  apply no_first_round_profile realBids t a _ _ p w hs
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 : ℝ) / 2 < 1
    norm_num




/-! Simultaneous iterated deletion, including intersections at limit rounds. -/

section Iteration

variable {I A : Type} [DecidableEq I] (u : (I → A) → I → ℝ)

/-- The initial menus, their simultaneous successors, and intersections of
    earlier menus. The comparability lemma below verifies that these form a
    chain even though the deletion operator need not be monotone. -/
inductive Stage : (I → Set A) → Prop where
  | start : Stage (fun _ => Set.univ)
  | step {S : I → Set A} : Stage S → Stage (deleteRound u S)
  | limit (C : (I → Set A) → Prop) : (∀ T, C T → Stage T) →
      Stage (fun i => {a | ∀ T, C T → a ∈ T i})

theorem round_le (S : I → Set A) : deleteRound u S ≤ S := by
  intro i a ha
  exact ha.1

private theorem stage_cut (S : I → Set A)
    (h : ∀ T, Stage u T → T ≤ S ∨ S ≤ deleteRound u T) :
    ∀ T, Stage u T → S ≤ T ∨ T ≤ deleteRound u S := by
  intro T ht
  induction ht with
  | start =>
    left
    intro i a _
    exact Set.mem_univ _
  | @step T ht ih =>
    rcases h T ht with hts | hst
    · right
      rcases ih with hst | htd
      · exact (congrArg (deleteRound u) (le_antisymm hts hst)).le
      · exact le_trans (round_le u T) htd
    · exact Or.inl hst
  | limit C _ ih =>
    by_cases he : ∃ T, C T ∧ T ≤ deleteRound u S
    · obtain ⟨T, hT, hle⟩ := he
      right
      intro i a ha
      exact hle i (ha T hT)
    · left
      intro i a ha T hT
      exact ((ih T hT).resolve_right (fun hle => he ⟨T, hT, hle⟩)) i ha

theorem stage_position {S : I → Set A} (hs : Stage u S) :
    ∀ T, Stage u T → T ≤ S ∨ S ≤ deleteRound u T := by
  induction hs with
  | start =>
    intro T _
    left
    intro i a _
    exact Set.mem_univ _
  | @step S _ ih =>
    intro T ht
    rcases stage_cut u S ih T ht with hst | htd
    · right
      rcases ih T ht with hts | hsd
      · exact (congrArg (deleteRound u) (le_antisymm hst hts)).le
      · exact le_trans (round_le u S) hsd
    · exact Or.inl htd
  | limit C _ ih =>
    intro T ht
    by_cases he : ∃ S, C S ∧ S ≤ deleteRound u T
    · obtain ⟨S, hS, hle⟩ := he
      right
      intro i a ha
      exact hle i (ha S hS)
    · left
      intro i a ha S hS
      exact ((ih S hS T ht).resolve_right (fun hle => he ⟨S, hS, hle⟩)) i ha

theorem stage_comparable {S T : I → Set A} (hs : Stage u S) (ht : Stage u T) :
    T ≤ S ∨ S ≤ T := by
  rcases stage_position u hs T ht with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans h (round_le u T))

/-- Plans surviving every simultaneous round. -/
def surviving (i : I) : Set A := {a | ∀ S, Stage u S → a ∈ S i}

theorem surviving_is_stage : Stage u (surviving u) := by
  exact Stage.limit (u := u) (Stage u) (fun _ h => h)

theorem surviving_fixed : deleteRound u (surviving u) = surviving u := by
  apply le_antisymm (round_le u (surviving u))
  intro i a ha
  exact ha _ (Stage.step (surviving_is_stage u))

theorem survives_round_one (i : I) {a : A} (ha : a ∈ surviving u i) :
    a ∈ deleteRound u (fun _ => Set.univ) i := by
  exact ha _ (Stage.step Stage.start)

end Iteration

/-! A public sequential first-price game for arbitrary finite markets. -/

structure SaleOrder (G : Type) where
  items : List G
  once : items.Nodup
  covers : ∀ g : G, g ∈ items

theorem singleton_order (o : SaleOrder Unit) : o.items = [()] := by
  have hc := o.covers ()
  have hn := o.once
  cases e : o.items with
  | nil => simp [e] at hc
  | cons g gs =>
    cases g
    cases gs with
    | nil => rfl
    | cons x xs =>
      cases x
      simp [e] at hn

def Highest {I : Type} (d : BidDomain) (p : I → d.Bid) (i : I) : Prop :=
  ∀ j, (p j).val ≤ (p i).val

/-- A fixed lottery for each good and tied set. Its support is contained
    in the highest bidders. Degenerate lotteries give deterministic priority. -/
structure AuctionRule (I G : Type) [Fintype I] (d : BidDomain) where
  prob : G → (I → d.Bid) → I → ℝ
  nonneg : ∀ g p i, 0 ≤ prob g p i
  total : ∀ g p, ∑ i, prob g p i = 1
  support : ∀ g p i, 0 < prob g p i → Highest d p i
  fixed : ∀ g p q, (∀ i, Highest d p i ↔ Highest d q i) → prob g p = prob g q

/-- Full public records, stored with the most recent sale first. -/
abbrev History (I G : Type) (d : BidDomain) := List (G × (I → d.Bid) × I)

/-- A complete pure plan specifies a bid after every public record. -/
abbrev Plan (I G : Type) (d : BidDomain) := History I G d → d.Bid

structure PublicState (I G : Type) (d : BidDomain) where
  history : History I G d
  alloc : Allocation I G
  paid : I → ℝ

def initial (I G : Type) (d : BidDomain) : PublicState I G d :=
  ⟨[], fun _ => none, fun _ => 0⟩

def PublicState.advance {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : BidDomain} (s : PublicState I G d) (g : G) (p : I → d.Bid) (w : I) :
    PublicState I G d :=
  ⟨(g, p, w) :: s.history,
    fun k => if k = g then some w else s.alloc k,
    fun i => s.paid i + (if i = w then (p i).val else 0)⟩

def rootBids {I G : Type} {d : BidDomain} (P : I → Plan I G d) : I → d.Bid :=
  fun i => P i []

section Game

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G] {d : BidDomain}

/-- Expected final utility against a pure opposing profile, integrating
    fresh tie lotteries at each sale. Payments accumulate across all goods. -/
def playValue (M : Market I G) (r : AuctionRule I G d)
    (P : I → Plan I G d) (i : I) : List G → PublicState I G d → ℝ
  | [], s => bundleValue M s.alloc i - s.paid i
  | g :: gs, s =>
    let p := fun j => P j s.history
    ∑ w : I, r.prob g p w * playValue M r P i gs (s.advance g p w)

def strategic (M : Market I G) (o : SaleOrder G) (r : AuctionRule I G d)
    (P : I → Plan I G d) (i : I) : ℝ :=
  playValue M r P i o.items (initial I G d)

/-- Every branch with positive conditional probability must have a VCG
    outcome. There are only finitely many tie draws along a play. -/
def ReplicatesFrom (M : Market I G) (r : AuctionRule I G d)
    (P : I → Plan I G d) : List G → PublicState I G d → Prop
  | [], s => IsVCG M s.alloc s.paid
  | g :: gs, s =>
    let p := fun j => P j s.history
    ∀ w, 0 < r.prob g p w → ReplicatesFrom M r P gs (s.advance g p w)

def Replicates (M : Market I G) (o : SaleOrder G) (r : AuctionRule I G d)
    (P : I → Plan I G d) : Prop :=
  ReplicatesFrom M r P o.items (initial I G d)

omit [DecidableEq I] [DecidableEq G] in
theorem AuctionRule.some_winner (r : AuctionRule I G d) (g : G) (p : I → d.Bid) :
    ∃ w, 0 < r.prob g p w := by
  by_contra h
  have hz (w : I) : r.prob g p w = 0 :=
    le_antisymm (le_of_not_gt (fun hw => h ⟨w, hw⟩)) (r.nonneg g p w)
  have he := r.total g p
  simp [hz] at he

end Game

/-! Reduction of complete plans to their initial bids in the witness market. -/

section SingleSale

variable {d : BidDomain}

def AuctionRule.two (r : AuctionRule Bool Unit d) : TieRule where
  prob := r.prob () (fun _ => ⟨0, d.zero_mem⟩)
  nonneg := r.nonneg () _
  total := by
    simpa using r.total () (fun _ => ⟨0, d.zero_mem⟩)

theorem AuctionRule.chance_two (r : AuctionRule Bool Unit d) (p : Bool → d.Bid)
    (i : Bool) : r.prob () p i = winProb d r.two p i := by
  have loss (k j : Bool) (h : (p k).val < (p j).val) : r.prob () p k = 0 := by
    apply le_antisymm _ (r.nonneg () p k)
    apply le_of_not_gt
    intro hp
    exact (not_le.mpr h) (r.support () p k hp j)
  unfold winProb
  split
  next h =>
    have ht : r.prob () p i + r.prob () p (!i) = 1 := by
      cases i <;> simpa [add_comm] using r.total () p
    rwa [loss (!i) i h, add_zero] at ht
  next h =>
    split
    next h' => exact loss i (!i) h'
    next h' =>
      have e : (p (!i)).val = (p i).val :=
        le_antisymm (le_of_not_gt h') (le_of_not_gt h)
      have he : (p false).val = (p true).val := by
        cases i
        · exact e.symm
        · exact e
      let z : Bool → d.Bid := fun _ => ⟨0, d.zero_mem⟩
      have hset : ∀ k, Highest d p k ↔ Highest d z k := by
        intro k
        constructor
        · intro _ j
          exact le_refl (0 : ℝ)
        · intro _ j
          cases j <;> cases k <;> simp [he]
      exact congrFun (r.fixed () p z hset) i

theorem initial_award (p : Bool → d.Bid) (w : Bool) :
    ((initial Bool Unit d).advance () p w).alloc = award w := by
  funext g
  cases g
  simp [PublicState.advance, award]

theorem initial_prices (p : Bool → d.Bid) (w : Bool) :
    ((initial Bool Unit d).advance () p w).paid = firstPrice d p w := by
  funext i
  simp [PublicState.advance, initial, firstPrice]

theorem strategic_single (o : SaleOrder Unit) (r : AuctionRule Bool Unit d)
    (P : Bool → Plan Bool Unit d) (i : Bool) :
    strategic twins o r P i = expected twins d r.two (rootBids P) i := by
  unfold strategic
  rw [singleton_order o]
  simp only [playValue]
  change (∑ w : Bool, r.prob () (rootBids P) w *
    (bundleValue twins ((initial Bool Unit d).advance () (rootBids P) w).alloc i -
      ((initial Bool Unit d).advance () (rootBids P) w).paid i)) = _
  simp only [initial_award, initial_prices, AuctionRule.chance_two, Fintype.sum_bool]
  cases i <;> simp [expected, twins_bundle, award, firstPrice]

theorem root_update (P : Bool → Plan Bool Unit d) (i : Bool)
    (q : Plan Bool Unit d) :
    rootBids (Function.update P i q) = Function.update (rootBids P) i (q []) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rootBids]
  · simp [rootBids, h]

/-- Dominating an opening bid lifts to dominating the complete plan.
    Every opposing opening profile has a constant-plan extension. -/
theorem root_survives_first (o : SaleOrder Unit) (r : AuctionRule Bool Unit d)
    (P : Bool → Plan Bool Unit d) (i : Bool)
    (hs : P i ∈ surviving (strategic twins o r) i) :
    rootBids P i ∈ deleteRound (expected twins d r.two) (fun _ => Set.univ) i := by
  have hfirst := survives_round_one (strategic twins o r) i hs
  refine ⟨Set.mem_univ _, ?_⟩
  rintro ⟨a, _, hdom⟩
  apply hfirst.2
  refine ⟨fun _ => a, Set.mem_univ _, ?_⟩
  constructor
  · intro Q _
    simp only [strategic_single, root_update]
    exact hdom.1 (rootBids Q) (fun _ _ => Set.mem_univ _)
  · obtain ⟨p, _, hp⟩ := hdom.2
    refine ⟨fun j _ => p j, fun _ _ => Set.mem_univ _, ?_⟩
    simp only [strategic_single, root_update]
    exact hp

theorem exact_single (o : SaleOrder Unit) (r : AuctionRule Bool Unit d)
    (P : Bool → Plan Bool Unit d) (h : Replicates twins o r P) (w : Bool)
    (hw : 0 < r.prob () (rootBids P) w) :
    IsVCG twins (award w) (firstPrice d (rootBids P) w) := by
  unfold Replicates at h
  rw [singleton_order o] at h
  simp only [ReplicatesFrom] at h
  have h' : IsVCG twins ((initial Bool Unit d).advance () (rootBids P) w).alloc
      ((initial Bool Unit d).advance () (rootBids P) w).paid := h w hw
  rw [initial_award, initial_prices] at h'
  exact h'

theorem no_exact_plan (a : d.Bid) (ha0 : 0 < a.val) (ha1 : a.val < 1)
    (o : SaleOrder Unit) (r : AuctionRule Bool Unit d)
    (P : Bool → Plan Bool Unit d)
    (hs : ∀ i, P i ∈ surviving (strategic twins o r) i) :
    ¬ Replicates twins o r P := by
  intro h
  obtain ⟨w, hw⟩ := r.some_winner () (rootBids P)
  exact no_first_round_profile d r.two a ha0 ha1 (rootBids P) w
    (fun i => root_survives_first o r P i (hs i)) (exact_single o r P h w hw)

end SingleSale

open MeasureTheory

section RandomPlay

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
  {d : BidDomain} {Ω : Type*} [MeasurableSpace Ω]

/-- Each bidder's realized pure plan survives almost surely. This condition
    can be imposed even on a joint randomization with dependent coordinates. -/
def SurvivingPlay (M : Market I G) (o : SaleOrder G) (r : AuctionRule I G d)
    (μ : Measure Ω) (P : Ω → I → Plan I G d) : Prop :=
  ∀ i, ∀ᵐ ω ∂μ, P ω i ∈ surviving (strategic M o r) i

def ExactPlay (M : Market I G) (o : SaleOrder G) (r : AuctionRule I G d)
    (μ : Measure Ω) (P : Ω → I → Plan I G d) : Prop :=
  ∀ᵐ ω ∂μ, Replicates M o r (P ω)

/-- The obstruction holds for every joint law of plans, hence also for
    independent mixed strategies. No best-response assumption is needed. -/
theorem no_exact_lottery (a : d.Bid) (ha0 : 0 < a.val) (ha1 : a.val < 1)
    (o : SaleOrder Unit) (r : AuctionRule Bool Unit d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → Bool → Plan Bool Unit d)
    (hs : SurvivingPlay twins o r μ P) : ¬ ExactPlay twins o r μ P := by
  intro he
  have hx : ∀ᵐ ω ∂μ, Replicates twins o r (P ω) := he
  obtain ⟨ω, ht, hf, hv⟩ := ((hs true).and ((hs false).and hx)).exists
  apply no_exact_plan a ha0 ha1 o r (P ω) _ hv
  intro i
  cases i
  · exact hf
  · exact ht

end RandomPlay

end FE190


namespace FE190

open MeasureTheory

universe u

/-! Both assignments of the single good really are efficient VCG assignments. -/

theorem twins_vcg_iff (w : Bool) (pay : Bool → ℝ) :
    IsVCG twins (award w) pay ↔ pay w = 1 := by
  refine ⟨winner_pays_one w pay, ?_⟩
  intro hp
  constructor
  · intro a
    rw [award_welfare]
    exact twins_welfare_le a
  · rintro i ⟨g, hg⟩
    have hw : w = i := by simpa [award] using hg
    subst i
    refine ⟨award (!w), ?_, ?_, ?_⟩
    · cases w <;> simp [excludes, award]
    · intro c _
      rw [award_welfare]
      exact twins_welfare_le c
    · simp only [hp, award_welfare, twins_bundle]
      simp [award]

/-! Every two-bidder lottery can be used as an auction rule. -/

theorem highest_two (d : BidDomain) (p : Bool → d.Bid) (i : Bool) :
    Highest d p i ↔ (p (!i)).val ≤ (p i).val := by
  constructor
  · intro h
    exact h (!i)
  · intro h j
    cases i <;> cases j <;> simp_all

/-- The endpoints give both deterministic priorities. -/
def tieShare (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : TieRule where
  prob := fun i => if i = true then q else 1 - q
  nonneg := by
    intro i
    cases i
    · exact sub_nonneg.mpr hq1
    · exact hq0
  total := by
    change q + (1 - q) = 1
    rw [add_comm, sub_add_cancel]

def TieRule.asAuction (t : TieRule) (d : BidDomain) : AuctionRule Bool Unit d where
  prob := fun _ p i => winProb d t p i
  nonneg := fun _ p i => winProb_nonneg d t p i
  total := by
    intro _ p
    rw [Fintype.sum_bool]
    rcases lt_trichotomy (p false).val (p true).val with h | h | h
    · simp [winProb, h, not_lt.mpr h.le]
    · simpa [winProb, h] using t.total
    · simp [winProb, h, not_lt.mpr h.le]
  support := by
    intro _ p i hp
    apply (highest_two d p i).2
    apply le_of_not_gt
    intro h
    simp [winProb, h, not_lt.mpr h.le] at hp
  fixed := by
    intro _ p q h
    funext i
    have hlt (j : Bool) :
        (p j).val < (p (!j)).val ↔ (q j).val < (q (!j)).val := by
      simpa [highest_two] using not_congr (h j)
    have hlt' : (p (!i)).val < (p i).val ↔ (q (!i)).val < (q i).val := by
      simpa using hlt (!i)
    simp only [winProb, hlt', hlt i]

theorem TieRule.recover (t : TieRule) (d : BidDomain) :
    (t.asAuction d).two.prob = t.prob := by
  funext i
  simp [AuctionRule.two, TieRule.asAuction, winProb]

/-! Subgame perfection in the original game. -/

theorem bundle_le_value {I G : Type} (M : Market I G) (a : Allocation I G) (i : I) :
    bundleValue M a i ≤ M.value i := by
  classical
  unfold bundleValue
  split
  · exact le_rfl
  · exact (M.positive i).le

section Subgames

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G] {d : BidDomain}

/-- Feasible public histories include all bid profiles in the original game,
    independently of the proposed equilibrium and the deletion process. -/
inductive PublicSubgame (o : SaleOrder G) (r : AuctionRule I G d) :
    List G → PublicState I G d → Prop where
  | root : PublicSubgame o r o.items (initial I G d)
  | sale {g : G} {gs : List G} {s : PublicState I G d}
      (prior : PublicSubgame o r (g :: gs) s) (p : I → d.Bid) (w : I)
      (hw : 0 < r.prob g p w) : PublicSubgame o r gs (s.advance g p w)

/-- An upper bound on continuation utility, accounting for sunk payments. -/
theorem playValue_upper (M : Market I G) (r : AuctionRule I G d)
    (P : I → Plan I G d) (i : I) (gs : List G) (s : PublicState I G d) :
    playValue M r P i gs s ≤ M.value i - s.paid i := by
  induction gs generalizing s with
  | nil =>
    rw [playValue]
    exact sub_le_sub (bundle_le_value M s.alloc i) le_rfl
  | cons g gs ih =>
    let p : I → d.Bid := fun j => P j s.history
    rw [playValue]
    change (∑ w : I, r.prob g p w * playValue M r P i gs (s.advance g p w)) ≤ _
    calc
      _ ≤ ∑ w : I, r.prob g p w * (M.value i - s.paid i) := by
        apply Finset.sum_le_sum
        intro w _
        apply mul_le_mul_of_nonneg_left _ (r.nonneg g p w)
        refine (ih (s.advance g p w)).trans (sub_le_sub le_rfl ?_)
        change s.paid i ≤ s.paid i + (if i = w then (p i).val else 0)
        apply le_add_of_nonneg_right
        split
        · exact d.nonneg _ (p i).property
        · exact le_rfl
      _ = M.value i - s.paid i := by
        rw [← Finset.sum_mul, r.total, one_mul]

/-- Minimizing this nonnegative loss maximizes continuation utility. Its
    extended expectation accommodates unbounded bids and infinite losses. -/
def loss (M : Market I G) (r : AuctionRule I G d) (P : I → Plan I G d)
    (i : I) (gs : List G) (s : PublicState I G d) : ENNReal :=
  ENNReal.ofReal ((M.value i - s.paid i) - playValue M r P i gs s)

theorem loss_toReal (M : Market I G) (r : AuctionRule I G d)
    (P : I → Plan I G d) (i : I) (gs : List G) (s : PublicState I G d) :
    (loss M r P i gs s).toReal = (M.value i - s.paid i) - playValue M r P i gs s := by
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (playValue_upper M r P i gs s))

/-- Restrict the mixed complete plans to each public subgame. A deviation
    may use an independent private draw and any original contingent plan.
    Constant draws include pure deviations. Expected losses must be defined. -/
def SubgamePerfect (M : Market I G) (o : SaleOrder G) (r : AuctionRule I G d)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Ω → I → Plan I G d) : Prop :=
  ∀ (gs : List G) (s : PublicState I G d), PublicSubgame o r gs s →
    ∀ i : I,
      let cost : Ω → ENNReal := fun ω => loss M r (P ω) i gs s
      AEMeasurable cost μ ∧
        ∀ (Δ : Type u) [MeasurableSpace Δ] (ν : Measure Δ) [IsProbabilityMeasure ν]
          (q : Δ → Plan I G d),
          let alt : Ω × Δ → ENNReal := fun z =>
            loss M r (Function.update (P z.1) i (q z.2)) i gs s
          AEMeasurable alt (μ.prod ν) →
            lintegral μ cost ≤ lintegral (μ.prod ν) alt

end Subgames

/-- Each bidder has a private probability space and draws a complete plan.
    The joint law used for play is the product of these private laws. -/
structure MixedProfile (I G : Type) (d : BidDomain) where
  Seed : I → Type u
  events : ∀ i, MeasurableSpace (Seed i)
  law : ∀ i, @Measure (Seed i) (events i)
  probability : ∀ i, @IsProbabilityMeasure (Seed i) (events i) (law i)
  choose : ∀ i, Seed i → Plan I G d

def MixedProfile.draw {I G : Type} {d : BidDomain} (σ : MixedProfile.{u} I G d)
    (ω : ∀ i, σ.Seed i) : I → Plan I G d := fun i => σ.choose i (ω i)

/-- Exact implementation by a subgame-perfect equilibrium surviving
    simultaneous iterated weak deletion of complete pure plans. -/
def Implements {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
    {d : BidDomain} (M : Market I G) (o : SaleOrder G) (r : AuctionRule I G d)
    (σ : MixedProfile.{u} I G d) : Prop :=
  letI : ∀ i, MeasurableSpace (σ.Seed i) := σ.events
  letI : ∀ i, IsProbabilityMeasure (σ.law i) := σ.probability
  let μ := Measure.pi σ.law
  SurvivingPlay M o r μ σ.draw ∧ ExactPlay M o r μ σ.draw ∧
    SubgamePerfect M o r μ σ.draw

/-- The bidder and good types, values and acceptability sets are arbitrary.
    The order, tie rule and independent mixed profile may all be chosen
    favorably. Exact play permits every efficient assignment. -/
def UniversalVCGImplementation (d : BidDomain) : Prop :=
  ∀ (I G : Type) [Fintype I] [Fintype G] [Nonempty I] [Nonempty G]
    [DecidableEq I] [DecidableEq G] (M : Market I G),
    ∃ (o : SaleOrder G) (r : AuctionRule I G d) (σ : MixedProfile.{u} I G d),
      Implements M o r σ

/-- No equilibrium condition is used in the contradiction. Even allowing
    dependent draws cannot reconcile survival and exact replication. -/
theorem no_twins_implementation {d : BidDomain} (a : d.Bid)
    (ha0 : 0 < a.val) (ha1 : a.val < 1) (o : SaleOrder Unit)
    (r : AuctionRule Bool Unit d) (σ : MixedProfile.{u} Bool Unit d) :
    ¬ Implements twins o r σ := by
  intro h
  let instSeed : ∀ i, MeasurableSpace (σ.Seed i) := σ.events
  let instLaw : ∀ i, IsProbabilityMeasure (σ.law i) := σ.probability
  exact no_exact_lottery a ha0 ha1 o r (Measure.pi σ.law) σ.draw h.1 h.2.1

theorem not_universal_of_interior {d : BidDomain} (a : d.Bid)
    (ha0 : 0 < a.val) (ha1 : a.val < 1) : ¬ UniversalVCGImplementation.{u} d := by
  intro hall
  obtain ⟨o, r, σ, h⟩ := hall Bool Unit twins
  exact no_twins_implementation a ha0 ha1 o r σ h

/-- All nonnegative integer multiples of one tick. -/
def tickBids (n : ℕ) : BidDomain where
  allowed := {x | ∃ k : ℕ, x = (k : ℝ) / (n : ℝ)}
  nonneg := by
    rintro x ⟨k, hk⟩
    rw [hk]
    exact div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)
  zero_mem := ⟨0, by simp⟩

theorem grid_obstruction (n : ℕ) (hn : 1 < n) :
    ¬ UniversalVCGImplementation.{u} (tickBids n) := by
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn'
  let a : (tickBids n).Bid := ⟨1 / (n : ℝ), ⟨1, by simp⟩⟩
  apply not_universal_of_interior a
  · exact div_pos zero_lt_one hpos
  · change (1 : ℝ) / (n : ℝ) < 1
    exact (div_lt_iff₀ hpos).2 (by simpa using hn')

/-! The obstruction is a strict payment shortfall. The surviving menus
    nevertheless contain every strictly interior bid on the real domain. -/

theorem surviving_price_lt_one {d : BidDomain} (a : d.Bid)
    (ha0 : 0 < a.val) (ha1 : a.val < 1) (o : SaleOrder Unit)
    (r : AuctionRule Bool Unit d) (P : Bool → Plan Bool Unit d) (w : Bool)
    (hs : P w ∈ surviving (strategic twins o r) w) :
    firstPrice d (rootBids P) w w < 1 := by
  have hr := root_survives_first o r P w hs
  have hlt : (rootBids P w).val < 1 := by
    apply lt_of_not_ge
    intro hge
    exact hr.2 ⟨a, Set.mem_univ _,
      interior_dominates_ge_one d r.two w a (rootBids P w) ha0 ha1 hge⟩
  simpa [firstPrice] using hlt

/-- The conclusion holds simultaneously for either possible realized winner,
    under any joint randomization of the complete plans. -/
theorem ae_payment_shortfall {d : BidDomain} (a : d.Bid)
    (ha0 : 0 < a.val) (ha1 : a.val < 1) (o : SaleOrder Unit)
    (r : AuctionRule Bool Unit d) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → Bool → Plan Bool Unit d)
    (hs : SurvivingPlay twins o r μ P) :
    ∀ᵐ ω ∂μ, ∀ w : Bool, firstPrice d (rootBids (P ω)) w w < 1 ∧
      ¬ IsVCG twins (award w) (firstPrice d (rootBids (P ω)) w) := by
  refine ((hs true).and (hs false)).mono ?_
  intro ω hω w
  have hw : P ω w ∈ surviving (strategic twins o r) w := by
    cases w
    · exact hω.2
    · exact hω.1
  have hp := surviving_price_lt_one a ha0 ha1 o r (P ω) w hw
  exact ⟨hp, fun he => (ne_of_lt hp) (winner_pays_one w _ he)⟩

section InteriorSurvival

variable (o : SaleOrder Unit) (r : AuctionRule Bool Unit realBids)

private theorem beats_constant (i : Bool) (p : Plan Bool Unit realBids)
    (x : realBids.Bid) (h : x.val < (p []).val) :
    strategic twins o r (Function.update (fun _ _ => x) i p) i =
      1 - (p []).val := by
  rw [strategic_single, root_update]
  cases i <;> simp [expected, winProb, rootBids, h, twins_bundle, award]

private theorem loses_to_constant (i : Bool) (p : Plan Bool Unit realBids)
    (x : realBids.Bid) (h : (p []).val < x.val) :
    strategic twins o r (Function.update (fun _ _ => x) i p) i = 0 := by
  rw [strategic_single, root_update]
  cases i <;> simp [expected, winProb, rootBids, h, not_lt.mpr h.le]

/-- A lower replacement loses against an intermediate opposing bid.
    A higher replacement costs more against a sufficiently low opposing bid.
    Both tests use strictly interior opposing bids, so they remain available
    throughout the simultaneous deletion process. -/
private theorem interior_in_stage {S : Bool → Set (Plan Bool Unit realBids)}
    (hs : Stage (strategic twins o r) S) :
    ∀ (i : Bool) (p : Plan Bool Unit realBids),
      0 < (p []).val → (p []).val < 1 → p ∈ S i := by
  induction hs with
  | start =>
    intro i p _ _
    exact Set.mem_univ _
  | @step S _ ih =>
    intro i p hp0 hp1
    refine ⟨ih i p hp0 hp1, ?_⟩
    rintro ⟨q, _, hd⟩
    have test (x : realBids.Bid) (hx0 : 0 < x.val) (hx1 : x.val < 1) :
        strategic twins o r (Function.update (fun _ _ => x) i p) i ≤
          strategic twins o r (Function.update (fun _ _ => x) i q) i :=
      hd.1 (fun _ _ => x) (fun j _ => ih j (fun _ => x) hx0 hx1)
    rcases lt_trichotomy (q []).val (p []).val with h | h | h
    · obtain ⟨y, hy, hy'⟩ := exists_between h
      have hy0 : 0 < y := lt_of_le_of_lt (realBids.nonneg _ (q []).property) hy
      let x : realBids.Bid := ⟨y, hy0.le⟩
      have ht := test x hy0 (hy'.trans hp1)
      rw [beats_constant o r i p x hy', loses_to_constant o r i q x hy] at ht
      exact (not_le.mpr (sub_pos.mpr hp1)) ht
    · have he : q [] = p [] := Subtype.ext h
      obtain ⟨P, _, hstrict⟩ := hd.2
      simp only [strategic_single, root_update, he] at hstrict
      exact (lt_irrefl _) hstrict
    · obtain ⟨y, hy, hy'⟩ := exists_between hp0
      let x : realBids.Bid := ⟨y, hy.le⟩
      have ht := test x hy (hy'.trans hp1)
      rw [beats_constant o r i p x hy',
        beats_constant o r i q x (hy'.trans h)] at ht
      exact (not_le.mpr (sub_lt_sub_left h (1 : ℝ))) ht
  | limit C _ ih =>
    intro i p hp0 hp1 T hT
    exact ih T hT i p hp0 hp1

theorem interior_plan_survives (i : Bool) (p : Plan Bool Unit realBids)
    (hp0 : 0 < (p []).val) (hp1 : (p []).val < 1) :
    p ∈ surviving (strategic twins o r) i := by
  intro S hs
  exact interior_in_stage o r hs i p hp0 hp1

/-- The failure of implementation is independent of any concern about
    the surviving strategy sets being empty. -/
theorem surviving_profiles_nonempty :
    ∃ P : Bool → Plan Bool Unit realBids,
      ∀ i, P i ∈ surviving (strategic twins o r) i := by
  let a : realBids.Bid := ⟨1 / 2, by norm_num [realBids]⟩
  refine ⟨fun _ _ => a, ?_⟩
  intro i
  apply interior_plan_survives o r i (fun _ => a)
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 : ℝ) / 2 < 1
    norm_num

end InteriorSurvival

/-- The unrestricted exact-payment conjecture is false with nonnegative
    real bids, including equal values, under simultaneous weak deletion.
    The two bidders both accept the only good and value it at one. -/
theorem resolution : ¬ UniversalVCGImplementation.{u} realBids := by
  let a : realBids.Bid := ⟨1 / 2, by norm_num [realBids]⟩
  apply not_universal_of_interior a
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 : ℝ) / 2 < 1
    norm_num

#print axioms resolution

end FE190

