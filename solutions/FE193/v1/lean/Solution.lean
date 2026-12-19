
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

namespace BundleTTC

open scoped Classical

universe u v

/-- An object of each type is identified by its initial owner. -/
abbrev Bundle (A : Type u) (T : Type v) := T → A

variable {A : Type u} {T : Type v}

/-- The endowment of agent a. -/
def whole (a : A) : Bundle A T := fun _ => a

def IsWhole (x : Bundle A T) : Prop := ∃ a : A, x = whole a

/-- The weak relation of a strict total ranking. Separability compares
    two changes of the same object against possibly different backgrounds. -/
structure Ranking (A : Type u) (T : Type v) where
  weak : Bundle A T → Bundle A T → Prop
  total : ∀ x y, weak x y ∨ weak y x
  antisymm : ∀ {x y}, weak x y → weak y x → x = y
  trans : ∀ {x y z}, weak x y → weak y z → weak x z
  separable : ∀ (t : T) (x y z w : Bundle A T),
    x t = z t → y t = w t →
    (∀ s, s ≠ t → x s = y s) →
    (∀ s, s ≠ t → z s = w s) →
    (weak x y ↔ weak z w)

def Ranking.strict (r : Ranking A T) (x y : Bundle A T) : Prop :=
  r.weak x y ∧ ¬ r.weak y x

theorem Ranking.refl (r : Ranking A T) (x : Bundle A T) : r.weak x x :=
  (r.total x x).elim id id

abbrev Profile (A : Type u) (T : Type v) := A → Ranking A T
abbrev Allocation (A : Type u) (T : Type v) := A → Bundle A T
abbrev Rule (A : Type u) (T : Type v) := Profile A T → Allocation A T

/-- Each type separately is allocated by a permutation of its objects. -/
def Feasible (x : Allocation A T) : Prop :=
  ∀ t : T, Function.Bijective (fun i : A => x i t)

def FeasibleRule (F : Rule A T) : Prop := ∀ p, Feasible (F p)

def StrategyProof (F : Rule A T) : Prop :=
  ∀ (p q : Profile A T) (i : A),
    (∀ j, j ≠ i → p j = q j) → (p i).weak (F p i) (F q i)

def WeaklyImproves (F G : Rule A T) : Prop :=
  ∀ (p : Profile A T) (i : A), (p i).weak (F p i) (G p i)

def Dominates (F G : Rule A T) : Prop :=
  WeaklyImproves F G ∧
    ∃ (p : Profile A T) (i : A), (p i).strict (F p i) (G p i)

def Top (r : Ranking A T) (x : Bundle A T) : Prop :=
  ∀ y, r.weak x y

def BestWhole (r : Ranking A T) (d : A) : Prop :=
  ∀ b : A, r.weak (whole d) (whole b)

theorem Top.bestWhole {r : Ranking A T} {d : A}
    (h : Top r (whole d)) : BestWhole r d :=
  fun b => h (whole b)

theorem Top.forced {r : Ranking A T} {x y : Bundle A T}
    (h : Top r x) (hy : r.weak y x) : y = x :=
  r.antisymm hy (h y)

theorem BestWhole.forced {r : Ranking A T} {d : A} {y : Bundle A T}
    (h : BestWhole r d) (hw : IsWhole y) (hy : r.weak y (whole d)) :
    y = whole d := by
  obtain ⟨b, rfl⟩ := hw
  exact r.antisymm hy (h b)

/-- The report space is the full product of the separable ranking spaces. -/
theorem changeReport (p : Profile A T) (i : A) (r : Ranking A T) :
    ∃ q : Profile A T, q i = r ∧ ∀ j, j ≠ i → q j = p j := by
  refine ⟨fun j => if j = i then r else p j, ?_, ?_⟩
  · simp
  · intro j hj
    simp [hj]

/-- A report that makes a mixed bundle globally best and a given
    endowment best among endowments. The base ranking can break ties. -/
def MixedReports (A : Type u) (T : Type v) : Prop :=
  ∀ (_base : Ranking A T) (x : Bundle A T) (d : A), ¬ IsWhole x →
    ∃ r : Ranking A T, Top r x ∧ BestWhole r d

/-- A report that makes d's endowment best and gives absolute priority
    to retaining its object of type t. -/
def PriorityReports (A : Type u) (T : Type v) : Prop :=
  ∀ (_base : Ranking A T) (d : A) (t : T),
    ∃ r : Ranking A T, Top r (whole d) ∧
      ∀ x y : Bundle A T, x t = d → r.weak y x → y t = d

/-- A benchmark property used only for the menu argument. On a finite
    set whose favorite endowments stay inside and cover the set, every
    member receives her favorite endowment in the first round. -/
def FirstCycles (G : Rule A T) : Prop :=
  ∀ (p : Profile A T) (s : Finset A),
    (∀ j ∈ s, ∃ b ∈ s, BestWhole (p j) b) →
    (∀ b ∈ s, ∃ j ∈ s, BestWhole (p j) b) →
    ∀ j ∈ s, ∀ b : A, BestWhole (p j) b → G p j = whole b

/-- The predecessor conditions needed from a chain with start i and
    endpoint d. They also allow disjoint closed cycles inside s. -/
structure Chain (p : Profile A T) (i d : A) (s : Finset A) : Prop where
  startMem : i ∈ s
  endMem : d ∈ s
  points : ∀ j ∈ s, j ≠ i → ∃ b ∈ s, b ≠ d ∧ Top (p j) (whole b)
  covers : ∀ b ∈ s, b ≠ d → ∃ j ∈ s, j ≠ i ∧ Top (p j) (whole b)

variable {p q : Profile A T} {i d k : A} {s : Finset A}
variable {F G : Rule A T}

theorem Chain.transfer (h : Chain p i d s)
    (ha : ∀ j ∈ s, j ≠ i → q j = p j) : Chain q i d s := by
  refine ⟨h.startMem, h.endMem, ?_, ?_⟩
  · intro j hj hji
    rw [ha j hj hji]
    exact h.points j hj hji
  · intro b hb hbd
    obtain ⟨j, hj, hji, ht⟩ := h.covers b hb hbd
    refine ⟨j, hj, hji, ?_⟩
    rw [ha j hj hji]
    exact ht

theorem Chain.extend (h : Chain p i d s) (hk : k ∉ s)
    (ht : Top (p k) (whole d)) : Chain p i k (insert k s) := by
  have hout : ∀ z ∈ s, z ≠ k := by
    intro z hz he
    exact hk (he ▸ hz)
  refine ⟨Finset.mem_insert.mpr (Or.inr h.startMem),
    Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro j hj hji
    rcases Finset.mem_insert.mp hj with he | hj'
    · subst j
      exact ⟨d, Finset.mem_insert.mpr (Or.inr h.endMem), hout d h.endMem, ht⟩
    · obtain ⟨b, hb, _, htop⟩ := h.points j hj' hji
      exact ⟨b, Finset.mem_insert.mpr (Or.inr hb), hout b hb, htop⟩
  · intro b hb hbk
    have hb' : b ∈ s := (Finset.mem_insert.mp hb).resolve_left hbk
    by_cases hbd : b = d
    · subst b
      exact ⟨k, Finset.mem_insert_self _ _, (hout i h.startMem).symm, ht⟩
    · obtain ⟨j, hj, hji, htop⟩ := h.covers b hb' hbd
      exact ⟨j, Finset.mem_insert.mpr (Or.inr hj), hji, htop⟩

theorem Chain.close (h : Chain p i d s) (hG : FirstCycles G)
    (hb : BestWhole (p i) d) :
    ∀ j ∈ s, ∀ b : A, BestWhole (p j) b → G p j = whole b := by
  apply hG p s
  · intro j hj
    by_cases he : j = i
    · subst j
      exact ⟨d, h.endMem, hb⟩
    · obtain ⟨b, hmem, _, ht⟩ := h.points j hj he
      exact ⟨b, hmem, ht.bestWhole⟩
  · intro b hmem
    by_cases he : b = d
    · subst b
      exact ⟨i, h.startMem, hb⟩
    · obtain ⟨j, hj, _, ht⟩ := h.covers b hmem he
      exact ⟨j, hj, ht.bestWhole⟩

/-- If extending the chain rules out mixed assignments to i, feasibility
    and the outsider's incentive constraint protect every object of d. -/
theorem chainStep (hp : PriorityReports A T) (hG : FirstCycles G)
    (hf : FeasibleRule F) (hsp : StrategyProof F) (hw : WeaklyImproves F G)
    (ih : ∀ k : A, k ∉ s → ∀ q : Profile A T,
      Chain q i k (insert k s) → IsWhole (F q i))
    (hc : Chain p i d s) (hb : BestWhole (p i) d) :
    F p i = whole d := by
  funext t
  obtain ⟨k, hk⟩ := (hf p t).2 d
  change F p k t = d at hk
  by_cases hki : k = i
  · subst k
    exact hk
  exfalso
  by_cases hks : k ∈ s
  · obtain ⟨b, _, hbd, ht⟩ := hc.points k hks hki
    have hwk := hw p k
    rw [hc.close hG hb k hks b ht.bestWhole] at hwk
    have hfk : F p k = whole b := ht.forced hwk
    rw [hfk] at hk
    exact hbd hk
  · obtain ⟨r, htop, hretain⟩ := hp (p k) d t
    obtain ⟨q, hqk, hagree⟩ := changeReport p k r
    have hinc := hsp q p k hagree
    rw [hqk] at hinc
    have hobj : F q k t = d := hretain (F p k) (F q k) hk hinc
    have hcq : Chain q i d s := by
      apply hc.transfer
      intro j hj _
      apply hagree
      intro he
      exact hks (he ▸ hj)
    have htq : Top (q k) (whole d) := by
      rw [hqk]
      exact htop
    have hwhole := ih k hks q (hcq.extend hks htq)
    have hbq : BestWhole (q i) d := by
      rw [hagree i (Ne.symm hki)]
      exact hb
    have hwi := hw q i
    rw [hcq.close hG hbq i hcq.startMem d hbq] at hwi
    have hi : F q i = whole d := hbq.forced hwhole hwi
    apply hki
    apply (hf q t).1
    change F q k t = F q i t
    exact hobj.trans (congrFun hi t).symm

/-- Induction on a strict upper bound for the number of outsiders.
    Its conclusion holds for every report of i, including reports that
    do not close the longer chain into a cycle. -/
theorem chainMenu [Fintype A] (hp : PriorityReports A T) (hm : MixedReports A T)
    (hG : FirstCycles G) (hf : FeasibleRule F) (hsp : StrategyProof F)
    (hw : WeaklyImproves F G) (i : A) (n : ℕ) :
    ∀ s : Finset A, Fintype.card A < s.card + n →
      ∀ (d : A) (p : Profile A T), Chain p i d s → IsWhole (F p i) := by
  induction n with
  | zero =>
    intro s hn
    exact ((Nat.not_lt_of_ge (Finset.card_le_univ s)) hn).elim
  | succ n ih =>
    intro s hn d p hc
    have hnext : ∀ k : A, k ∉ s → ∀ q : Profile A T,
        Chain q i k (insert k s) → IsWhole (F q i) := by
      intro k hk q hq
      refine ih (insert k s) ?_ k q hq
      rw [Finset.card_insert_of_notMem hk, Nat.add_right_comm]
      exact hn
    by_contra hmix
    obtain ⟨r, htop, hbest⟩ := hm (p i) (F p i) d hmix
    obtain ⟨q, hqi, hagree⟩ := changeReport p i r
    have hcq : Chain q i d s := hc.transfer (fun j _ hj => hagree j hj)
    have hbq : BestWhole (q i) d := by
      rw [hqi]
      exact hbest
    have he : F q i = whole d := chainStep hp hG hf hsp hw hnext hcq hbq
    have hinc := hsp q p i hagree
    rw [hqi] at hinc
    exact hmix ⟨d, (htop.forced hinc).symm.trans he⟩

/-- The singleton chain imposes no restrictions on the other reports. -/
theorem onlyWhole [Fintype A] (hp : PriorityReports A T) (hm : MixedReports A T)
    (hG : FirstCycles G) (hf : FeasibleRule F) (hsp : StrategyProof F)
    (hw : WeaklyImproves F G) (p : Profile A T) (i : A) : IsWhole (F p i) := by
  have hc : Chain p i i {i} := by
    refine ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _, ?_, ?_⟩
    · intro j hj hji
      exact (hji (Finset.mem_singleton.mp hj)).elim
    · intro b hb hbi
      exact (hbi (Finset.mem_singleton.mp hb)).elim
  refine chainMenu hp hm hG hf hsp hw i (Fintype.card A + 1) {i} ?_ i p hc
  rw [← Nat.add_assoc]
  exact Nat.lt_succ_of_le (Nat.le_add_left _ _)




/-- Give one binary object test priority over the original ranking.
    If the test ties, the original ranking decides. -/
def Ranking.promote (r : Ranking A T) (t : T) (P : A → Prop) : Ranking A T where
  weak x y := (P (y t) → P (x t)) ∧ ((P (x t) → P (y t)) → r.weak x y)
  total := by
    intro x y
    by_cases hx : P (x t) <;> by_cases hy : P (y t) <;>
      simp [hx, hy] <;> exact r.total x y
  antisymm := by
    intro x y hxy hyx
    exact r.antisymm (hxy.2 hyx.1) (hyx.2 hxy.1)
  trans := by
    intro x y z hxy hyz
    refine ⟨fun hz => hxy.1 (hyz.1 hz), ?_⟩
    intro hxz
    exact r.trans (hxy.2 (fun hx => hyz.1 (hxz hx)))
      (hyz.2 (fun hy => hxz (hxy.1 hy)))
  separable := by
    intro s x y z w hx hy hxy hzw
    have hr := r.separable s x y z w hx hy hxy hzw
    by_cases he : t = s
    · subst t
      simp only [hx, hy, hr]
    · simp [hxy t he, hzw t he, hr]

/-- Promote one test for each type in a finite set. A bundle satisfying
    all tests can only be beaten by another satisfying all tests and
    weakly beating it in the original ranking. -/
theorem promoteSatisfied (base : Ranking A T) (P : T → A → Prop)
    (s : Finset T) :
    ∃ r : Ranking A T, ∀ x y : Bundle A T,
      (∀ t ∈ s, P t (x t)) → r.weak y x →
      (∀ t ∈ s, P t (y t)) ∧ base.weak y x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨base, ?_⟩
    intro x y _ h
    exact ⟨by simp, h⟩
  | @insert t s _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r.promote t (P t), ?_⟩
    intro x y hx hy
    have hyt : P t (y t) := hy.1 (hx t (Finset.mem_insert_self _ _))
    have hrest := hr x y
      (fun a ha => hx a (Finset.mem_insert.mpr (Or.inr ha)))
      (hy.2 (fun _ => hx t (Finset.mem_insert_self _ _)))
    refine ⟨?_, hrest.2⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with he | hm
    · subst a
      exact hyt
    · exact hrest.1 a hm

theorem top_of_reverse {r : Ranking A T} {x : Bundle A T}
    (h : ∀ y, r.weak y x → y = x) : Top r x := by
  intro y
  rcases r.total x y with hxy | hyx
  · exact hxy
  · rw [h y hyx]
    exact r.refl x

/-- Every consumption bundle can be made the unique global favorite. -/
theorem topReport [Fintype T] (base : Ranking A T) (x : Bundle A T) :
    ∃ r : Ranking A T, Top r x := by
  obtain ⟨r, hr⟩ := promoteSatisfied base (fun t a => a = x t) Finset.univ
  refine ⟨r, top_of_reverse ?_⟩
  intro y hy
  have h := (hr x y (fun _ _ => rfl) hy).1
  exact funext (fun t => h t (Finset.mem_univ t))

/-- First make x globally best. Then promote, type by type, the test
    that the object belongs to x or to d. Both x and d pass every test.
    Any other whole bundle passing every test would equal x. -/
theorem mixedReports [Fintype T] : MixedReports A T := by
  intro base x d hmix
  obtain ⟨r₀, ht⟩ := topReport base x
  obtain ⟨r, hr⟩ := promoteSatisfied r₀
    (fun t a => a = x t ∨ a = d) Finset.univ
  refine ⟨r, ?_, ?_⟩
  · apply top_of_reverse
    intro y hy
    exact ht.forced (hr x y (fun _ _ => Or.inl rfl) hy).2
  · intro b
    rcases r.total (whole d) (whole b) with hdb | hbd
    · exact hdb
    · by_cases he : b = d
      · subst b
        exact r.refl _
      · have hpass := (hr (whole d) (whole b)
          (fun _ _ => Or.inr rfl) hbd).1
        have hx : x = whole b := by
          funext t
          have h : b = x t ∨ b = d := hpass t (Finset.mem_univ t)
          exact (h.resolve_right he).symm
        exact (hmix ⟨b, hx⟩).elim

/-- Give the specified object absolute priority while keeping the whole
    endowment globally best. -/
theorem priorityReports [Fintype T] : PriorityReports A T := by
  intro base d t
  obtain ⟨r, ht⟩ := topReport base (whole d)
  refine ⟨r.promote t (fun a => a = d), ?_, ?_⟩
  · apply top_of_reverse
    intro y hy
    exact ht.forced (hy.2 (fun _ => rfl))
  · intro x y hx hy
    exact hy.1 hx

/-- The owner pointed to by i when exactly the owners in s remain. -/
def Favorite (p : Profile A T) (s : Finset A) (i b : A) : Prop :=
  b ∈ s ∧ ∀ a ∈ s, (p i).weak (whole b) (whole a)

variable {a b : A} {c e : Finset A}

theorem Favorite.unique [Nonempty T] (ha : Favorite p s i a)
    (hb : Favorite p s i b) : a = b := by
  have he := (p i).antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  exact congrFun he (Classical.choice ‹Nonempty T›)

theorem Favorite.restrict (h : Favorite p s i b) (hsub : c ⊆ s)
    (hb : b ∈ c) : Favorite p c i b :=
  ⟨hb, fun a ha => h.2 a (hsub ha)⟩

theorem favorite_exists (p : Profile A T) (s : Finset A) (i : A) :
    s.Nonempty → ∃ b : A, Favorite p s i b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hbest⟩ := ih hs
      rcases (p i).total (whole a) (whole b) with hab | hba
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with he | hm
        · subst j
          exact (p i).refl _
        · exact (p i).trans hab (hbest j hm)
      · refine ⟨b, Finset.mem_insert.mpr (Or.inr hb), ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with he | hm
        · subst j
          exact hba
        · exact hbest j hm
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro j hj
      have he : j = a := (Finset.mem_insert.mp hj).resolve_right
        (fun hm => hs ⟨j, hm⟩)
      subst j
      exact (p i).refl _

/-- A collection of current cycles. Every owner in the collection has
    an incoming favorite arrow from within the collection. Finiteness
    and uniqueness of arrows imply that these arrows form a permutation. -/
structure Block (p : Profile A T) (s c : Finset A) : Prop where
  sub : c ⊆ s
  covers : ∀ b ∈ c, ∃ j ∈ c, Favorite p s j b

theorem Block.permutation [Nonempty T] (hc : Block p s c) :
    ∃ σ : ↥c ≃ ↥c, ∀ j : ↥c, Favorite p s j.val (σ j).val := by
  have pre : ∀ b : ↥c, ∃ j : ↥c, Favorite p s j.val b.val := by
    intro b
    obtain ⟨j, hj, h⟩ := hc.covers b.val b.property
    exact ⟨⟨j, hj⟩, h⟩
  let g : ↥c → ↥c := fun b => Classical.choose (pre b)
  have hg : ∀ b : ↥c, Favorite p s (g b).val b.val :=
    fun b => Classical.choose_spec (pre b)
  have hinj : Function.Injective g := by
    intro a b he
    have ha := hg a
    rw [he] at ha
    exact Subtype.ext (ha.unique (hg b))
  let σ : ↥c ≃ ↥c := Equiv.ofBijective g
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨σ.symm, ?_⟩
  intro j
  have he : g (σ.symm j) = j := σ.apply_symm_apply j
  have h := hg (σ.symm j)
  rw [he] at h
  exact h

theorem Block.points [Nonempty T] (hc : Block p s c) (j : A) (hj : j ∈ c) :
    ∃ b ∈ c, Favorite p s j b := by
  obtain ⟨σ, hσ⟩ := hc.permutation
  exact ⟨(σ ⟨j, hj⟩).val, (σ ⟨j, hj⟩).property, hσ ⟨j, hj⟩⟩

/-- Successively discard vertices with no incoming arrow. Each discard
    preserves nonemptiness and closure under the original arrows. -/
theorem block_of_closed (p : Profile A T) (s : Finset A) (n : ℕ) :
    ∀ c : Finset A, c.card < n → c.Nonempty → c ⊆ s →
      (∀ j ∈ c, ∃ b ∈ c, Favorite p s j b) →
      ∃ e : Finset A, e.Nonempty ∧ Block p s e := by
  induction n with
  | zero =>
    intro c hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro c hn hne hsub hclosed
    by_cases hex : ∃ b ∈ c, ¬ ∃ j ∈ c, Favorite p s j b
    · obtain ⟨b, hb, hnone⟩ := hex
      have hkeep : ∀ j ∈ c, ∃ a ∈ c.erase b, Favorite p s j a := by
        intro j hj
        obtain ⟨a, ha, h⟩ := hclosed j hj
        have hab : a ≠ b := by
          intro he
          subst a
          exact hnone ⟨j, hj, h⟩
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, h⟩
      have hlt : (c.erase b).card < c.card := by
        apply Finset.card_lt_card
        refine ⟨fun _ hm => (Finset.mem_erase.mp hm).2, ?_⟩
        intro h
        exact (Finset.mem_erase.mp (h hb)).1 rfl
      obtain ⟨j, hj⟩ := hne
      obtain ⟨a, ha, _⟩ := hkeep j hj
      exact ih (c.erase b) (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn))
        ⟨a, ha⟩ (fun _ hm => hsub (Finset.mem_erase.mp hm).2)
        (fun j hj' => hkeep j (Finset.mem_erase.mp hj').2)
    · refine ⟨c, hne, hsub, ?_⟩
      intro b hb
      by_contra h
      exact hex ⟨b, hb, h⟩

/-- The simultaneous round consists of the union of all current cycles. -/
noncomputable def roundSet (p : Profile A T) (s : Finset A) : Finset A :=
  s.filter (fun j => ∃ c : Finset A, Block p s c ∧ j ∈ c)

theorem Block.in_round (hc : Block p s c) : c ⊆ roundSet p s := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨hc.sub hj, c, hc, hj⟩

theorem roundSet_block (p : Profile A T) (s : Finset A) :
    Block p s (roundSet p s) := by
  refine ⟨fun _ h => (Finset.mem_filter.mp h).1, ?_⟩
  intro b hb
  obtain ⟨c, hc, hbc⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨j, hj, h⟩ := hc.covers b hbc
  exact ⟨j, hc.in_round hj, h⟩

theorem roundSet_nonempty (p : Profile A T) (s : Finset A) (hs : s.Nonempty) :
    (roundSet p s).Nonempty := by
  have hclosed : ∀ j ∈ s, ∃ b ∈ s, Favorite p s j b := by
    intro j _
    obtain ⟨b, h⟩ := favorite_exists p s j hs
    exact ⟨b, h.1, h⟩
  obtain ⟨c, hne, hc⟩ := block_of_closed p s (s.card + 1) s
    (Nat.lt_succ_self _) hs (fun _ hm => hm) hclosed
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, hc.in_round ha⟩

/-- An execution assigning owner f j to agent j. With sync true every
    round must take the entire simultaneous round. With sync false a
    nonempty collection of current cycles may be taken at each step. -/
inductive Trades (p : Profile A T) (f : A → A) (sync : Bool) : Finset A → Prop where
  | done : Trades p f sync ∅
  | step {s c : Finset A} (ne : c.Nonempty) (block : Block p s c)
      (maximal : sync = true → c = roundSet p s)
      (take : ∀ j ∈ c, Favorite p s j (f j))
      (tail : Trades p f sync (s \ c)) : Trades p f sync s

variable {f g : A → A} {sync : Bool}

theorem Trades.congr (h : Trades p f sync s) :
    (∀ j ∈ s, f j = g j) → Trades p g sync s := by
  induction h with
  | done =>
    intro _
    exact .done
  | @step s c ne hc hm ht _ ih =>
    intro he
    refine .step ne hc hm ?_ (ih ?_)
    · intro j hj
      rw [← he j (hc.sub hj)]
      exact ht j hj
    · intro j hj
      exact he j (Finset.mem_sdiff.mp hj).1

/-- Every nonempty round strictly decreases the remaining population.
    The initial reports are used without alteration in every round. -/
theorem trades_exist (p : Profile A T) (n : ℕ) :
    ∀ s : Finset A, s.card < n → ∃ f : A → A, Trades p f true s := by
  induction n with
  | zero =>
    intro s hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro s hn
    by_cases hs : s.Nonempty
    · let c := roundSet p s
      have hc : Block p s c := roundSet_block p s
      have hne : c.Nonempty := roundSet_nonempty p s hs
      have hlt : (s \ c).card < s.card := by
        obtain ⟨a, ha⟩ := hne
        apply Finset.card_lt_card
        refine ⟨fun _ hm => (Finset.mem_sdiff.mp hm).1, ?_⟩
        intro h
        exact (Finset.mem_sdiff.mp (h (hc.sub ha))).2 ha
      obtain ⟨f, hf⟩ := ih (s \ c)
        (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn))
      let g : A → A := fun j => if j ∈ c then
        Classical.choose (favorite_exists p s j hs) else f j
      refine ⟨g, .step hne hc (fun _ => rfl) ?_ ?_⟩
      · intro j hj
        simp only [g, ite_eq_left hj]
        exact Classical.choose_spec (favorite_exists p s j hs)
      · apply hf.congr
        intro j hj
        simp [g, (Finset.mem_sdiff.mp hj).2]
    · have hem : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨id, .done⟩

theorem full_execution [Fintype A] (p : Profile A T) :
    ∃ f : A → A, Trades p f true Finset.univ :=
  trades_exist p ((Finset.univ : Finset A).card + 1) Finset.univ (Nat.lt_succ_self _)

noncomputable def owners [Fintype A] (p : Profile A T) : A → A :=
  Classical.choose (full_execution p)

theorem owners_run [Fintype A] (p : Profile A T) :
    Trades p (owners p) true Finset.univ :=
  Classical.choose_spec (full_execution p)

/-- Whole-bundle TTC, using simultaneous removal of all cycles. -/
noncomputable def ttc [Fintype A] : Rule A T :=
  fun p j => whole (owners p j)

theorem Trades.initial (h : Trades p f true s) :
    ∀ j ∈ roundSet p s, Favorite p s j (f j) := by
  cases h with
  | done =>
    intro j hj
    have hem : j ∈ (∅ : Finset A) := (roundSet_block p ∅).sub hj
    simp at hem
  | step _ _ hm ht _ =>
    rw [← hm rfl]
    exact ht

theorem Trades.maps (h : Trades p f sync s) : ∀ j ∈ s, f j ∈ s := by
  induction h with
  | done => simp
  | @step s c _ _ _ ht _ ih =>
    intro j hj
    by_cases hjc : j ∈ c
    · exact (ht j hjc).1
    · exact (Finset.mem_sdiff.mp (ih j (Finset.mem_sdiff.mpr ⟨hj, hjc⟩))).1

theorem Trades.onto [Nonempty T] (h : Trades p f sync s) :
    ∀ b ∈ s, ∃ j ∈ s, f j = b := by
  induction h with
  | done => simp
  | @step s c _ hc _ ht _ ih =>
    intro b hb
    by_cases hbc : b ∈ c
    · obtain ⟨j, hj, hbest⟩ := hc.covers b hbc
      exact ⟨j, hc.sub hj, (ht j hj).unique hbest⟩
    · obtain ⟨j, hj, he⟩ := ih b (Finset.mem_sdiff.mpr ⟨hb, hbc⟩)
      exact ⟨j, (Finset.mem_sdiff.mp hj).1, he⟩

theorem feasible_ttc [Fintype A] [Nonempty T] :
    FeasibleRule (ttc (A := A) (T := T)) := by
  intro p t
  change Function.Bijective (owners p)
  have hsurj : Function.Surjective (owners p) := by
    intro b
    obtain ⟨j, _, he⟩ := (owners_run p).onto b (Finset.mem_univ b)
    exact ⟨j, he⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

theorem firstCycles_ttc [Fintype A] [Nonempty T] :
    FirstCycles (ttc (A := A) (T := T)) := by
  intro p s _ hcov j hj b hb
  have hc : Block p Finset.univ s := by
    refine ⟨fun a _ => Finset.mem_univ a, ?_⟩
    intro a ha
    obtain ⟨k, hk, hbest⟩ := hcov a ha
    exact ⟨k, hk, Finset.mem_univ a, fun z _ => hbest z⟩
  have htop := (owners_run p).initial j (hc.in_round hj)
  have hb' : Favorite p Finset.univ j b :=
    ⟨Finset.mem_univ b, fun a _ => hb a⟩
  have he := htop.unique hb'
  unfold ttc
  rw [he]

/-- The incentive and feasibility argument now applies to the actual
    simultaneous TTC rule on the full separable domain. -/
theorem menu_whole [Fintype A] [Fintype T] [Nonempty T]
    (hf : FeasibleRule F) (hsp : StrategyProof F)
    (hw : WeaklyImproves F ttc) :
    ∀ p i, IsWhole (F p i) :=
  onlyWhole priorityReports mixedReports firstCycles_ttc hf hsp hw




/-- Removing a collection of current cycles from another collection
    leaves a collection of cycles with the original arrows. -/
theorem Block.remainder [Nonempty T] (hc : Block p s c) (he : Block p s e) :
    Block p s (c \ e) := by
  refine ⟨fun _ hm => hc.sub (Finset.mem_sdiff.mp hm).1, ?_⟩
  intro b hb
  obtain ⟨hbc, hbe⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨j, hj, hf⟩ := hc.covers b hbc
  have hje : j ∉ e := by
    intro hm
    obtain ⟨a, ha, h⟩ := he.points j hm
    have heq : a = b := h.unique hf
    exact hbe (heq ▸ ha)
  exact ⟨j, Finset.mem_sdiff.mpr ⟨hj, hje⟩, hf⟩

/-- The surviving cycles persist when favorites are recomputed after
    the other cycles have been removed. -/
theorem Block.afterDeletion [Nonempty T] (hc : Block p s c)
    (he : Block p s e) : Block p (s \ e) (c \ e) := by
  have hsub : c \ e ⊆ s \ e := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨hc.sub h1, h2⟩
  refine ⟨hsub, ?_⟩
  intro b hb
  obtain ⟨j, hj, h⟩ := (hc.remainder he).covers b hb
  exact ⟨j, hj, h.restrict (fun _ ha => (Finset.mem_sdiff.mp ha).1) (hsub hb)⟩

/-- A current collection of cycles can be deleted before following an
    existing execution. All surviving agents retain the same trades.
    The resulting execution may choose a subset of the available cycles. -/
theorem Trades.deleteBlock [Nonempty T] (h : Trades p f sync s) :
    ∀ e : Finset A, Block p s e → Trades p f false (s \ e) := by
  induction h with
  | done =>
    intro e _
    have hem : (∅ : Finset A) \ e = ∅ := by simp
    rw [hem]
    exact .done
  | @step s c _ hc _ ht _ ih =>
    intro e he
    have htail := ih (e \ c) (he.afterDeletion hc)
    have hsets : (s \ c) \ (e \ c) = (s \ e) \ (c \ e) := by
      apply Finset.ext
      intro j
      by_cases hjc : j ∈ c <;> by_cases hje : j ∈ e <;>
        simp [Finset.mem_sdiff, hjc, hje]
    rw [hsets] at htail
    by_cases hne : (c \ e).Nonempty
    · have hce := hc.afterDeletion he
      refine .step hne hce (by simp) ?_ htail
      intro j hj
      obtain ⟨b, hb, hf⟩ := (hc.remainder he).points j hj
      have hfj := ht j (Finset.mem_sdiff.mp hj).1
      have hfb : f j = b := hfj.unique hf
      rw [hfb]
      exact hf.restrict (fun _ ha => (Finset.mem_sdiff.mp ha).1) (hce.sub hb)
    · have hem : c \ e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [hem] using htail

/-- Compare a truthful execution to any execution after a unilateral
    report change. Until i trades, each truthful block can also be
    deleted from the alternative execution. Its eventual assignment
    to i must therefore be available when i trades truthfully. -/
theorem Trades.deviation [Nonempty T] (h : Trades p f sync s)
    (hag : ∀ j, j ≠ i → p j = q j) :
    i ∈ s → ∀ mode : Bool, Trades q g mode s →
      (p i).weak (whole (f i)) (whole (g i)) := by
  induction h with
  | done => simp
  | @step s c _ hc _ ht _ ih =>
    intro hi mode hq
    by_cases hic : i ∈ c
    · exact (ht i hic).2 (g i) (hq.maps i hi)
    · have hcq : Block q s c := by
        refine ⟨hc.sub, ?_⟩
        intro b hb
        obtain ⟨j, hj, hbest⟩ := hc.covers b hb
        have hji : j ≠ i := by
          intro he
          exact hic (he ▸ hj)
        refine ⟨j, hj, hbest.1, ?_⟩
        intro a ha
        rw [← hag j hji]
        exact hbest.2 a ha
      exact ih (Finset.mem_sdiff.mpr ⟨hi, hic⟩) false (hq.deleteBlock c hcq)

/-- Executions at the same profile agree even if they choose different
    collections of current cycles at their successive steps. -/
theorem Trades.sameOwner [Nonempty T] {mode : Bool}
    (h : Trades p f sync s) (h' : Trades p g mode s) (hi : i ∈ s) :
    f i = g i := by
  have ha : ∀ j : A, j ≠ i → p j = p j := fun _ _ => rfl
  have hfg := h.deviation ha hi mode h'
  have hgf := h'.deviation ha hi sync h
  exact congrFun ((p i).antisymm hfg hgf) (Classical.choice ‹Nonempty T›)

/-- Truth is weakly dominant in simultaneous whole-bundle TTC. -/
theorem strategyProof_ttc [Fintype A] [Nonempty T] :
    StrategyProof (ttc (A := A) (T := T)) := by
  intro p q i hag
  exact (owners_run p).deviation hag (Finset.mem_univ i) true (owners_run q)

/-- At each step, an injective assignment of remaining endowments
    weakly improving every agent's trade must agree on the current
    cycles. Those endowments are then unavailable to the survivors. -/
theorem Trades.efficient [Nonempty T] (h : Trades p f sync s)
    (hinj : Function.Injective g)
    (hw : ∀ j, (p j).weak (whole (g j)) (whole (f j))) :
    (∀ j ∈ s, g j ∈ s) → ∀ j ∈ s, g j = f j := by
  induction h with
  | done => simp
  | @step s c _ hc _ ht _ ih =>
    intro hmap
    have agree : ∀ j ∈ c, g j = f j := by
      intro j hj
      have he := (p j).antisymm (hw j)
        ((ht j hj).2 (g j) (hmap j (hc.sub hj)))
      exact congrFun he (Classical.choice ‹Nonempty T›)
    have hrem : ∀ j ∈ s \ c, g j ∈ s \ c := by
      intro j hj
      obtain ⟨hjs, hjc⟩ := Finset.mem_sdiff.mp hj
      refine Finset.mem_sdiff.mpr ⟨hmap j hjs, ?_⟩
      intro hgc
      obtain ⟨k, hk, hbest⟩ := hc.covers (g j) hgc
      have hek : g k = g j := (agree k hk).trans ((ht k hk).unique hbest)
      have hkj : k = j := hinj hek
      exact hjc (hkj ▸ hk)
    intro j hj
    by_cases hjc : j ∈ c
    · exact agree j hjc
    · exact ih hrem j (Finset.mem_sdiff.mpr ⟨hj, hjc⟩)

/-- Efficiency among allocations consisting entirely of endowments.
    An arbitrary type identifies the owner of each assigned endowment. -/
theorem whole_efficiency [Fintype A] [Nonempty T]
    (p : Profile A T) (x : Allocation A T) (hf : Feasible x)
    (hwhole : ∀ j, IsWhole (x j))
    (hw : ∀ j, (p j).weak (x j) (ttc p j)) : x = ttc p := by
  let t : T := Classical.choice ‹Nonempty T›
  let g : A → A := fun j => x j t
  have hg : ∀ j, x j = whole (g j) := by
    intro j
    obtain ⟨b, hb⟩ := hwhole j
    simp only [g, hb, whole]
  have hinj : Function.Injective g := (hf t).1
  have hbetter : ∀ j, (p j).weak (whole (g j)) (whole (owners p j)) := by
    intro j
    have h := hw j
    rw [hg j] at h
    exact h
  funext i
  have he : g i = owners p i :=
    (owners_run p).efficient hinj hbetter
      (fun j _ => Finset.mem_univ (g j)) i (Finset.mem_univ i)
  exact (hg i).trans (congrArg (whole (T := T)) he)

/-- The competitor can split endowments freely. Its own incentive
    constraints and all-profile welfare comparisons force whole
    assignments, and whole-assignment efficiency then forces equality. -/
theorem equals_ttc [Fintype A] [Fintype T] [Nonempty T]
    (hf : FeasibleRule F) (hsp : StrategyProof F)
    (hw : WeaklyImproves F ttc) : F = ttc := by
  funext p
  exact whole_efficiency p (F p) (hf p) (menu_whole hf hsp hw p) (hw p)

end BundleTTC

open BundleTTC

universe uA vT

/-- Whole-bundle TTC is feasible, strategy-proof and undominated on
    the full product of strict separable bundle rankings. Every feasible
    strategy-proof weak improvement coincides with it everywhere. -/
theorem resolution (A : Type uA) (T : Type vT)
    [Fintype A] [Nonempty A] [Fintype T] [Nonempty T] :
    FeasibleRule (ttc (A := A) (T := T)) ∧
    StrategyProof (ttc (A := A) (T := T)) ∧
    (∀ F : Rule A T, FeasibleRule F → StrategyProof F →
      WeaklyImproves F ttc → F = ttc) ∧
    ¬ ∃ F : Rule A T, FeasibleRule F ∧ StrategyProof F ∧ Dominates F ttc := by
  refine ⟨feasible_ttc, strategyProof_ttc, ?_, ?_⟩
  · intro F hf hsp hw
    exact equals_ttc hf hsp hw
  · intro hex
    obtain ⟨F, hf, hsp, hd⟩ := hex
    obtain ⟨p, i, hs⟩ := hd.2
    have he := equals_ttc hf hsp hd.1
    rw [he] at hs
    exact hs.2 ((p i).refl _)

#print axioms resolution
