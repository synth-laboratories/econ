
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Zorn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
FE-073. Behavioral axioms in restricted games.
Question attributed to Sandomirskiy, Sung, Tamuz and Wincelberg,
Monotonicity and Bracketing in Games, p. 25.

The scalar comparison argument for the expected-payoff interpretation.
An observation R x p q means that a pair of actions has expected payoff
 difference x and respective choice probabilities p and q. A single R
will collect observations across games, selections and players.
-/

namespace FE073

/-- The three properties required of the pooled observations. -/
structure ComparisonRules (R : ℝ → ℝ → ℝ → Prop) : Prop where
  swap : ∀ {x p q : ℝ}, R x p q → R (-x) q p
  pair : ∀ {x p q y r s : ℝ}, R x p q → R y r s →
    R (x + y) (p * r) (q * s)
  mono : ∀ {x p q : ℝ}, R x p q → 0 < x → q ≤ p

/-- Log odds are used only for comparisons with two positive probabilities. -/
def LogPair (R : ℝ → ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  ∃ p q : ℝ, R x p q ∧ 0 < p ∧ 0 < q ∧ Real.log p - Real.log q = y

namespace ComparisonRules

variable {R : ℝ → ℝ → ℝ → Prop}

/-- Append n independent copies of another comparison. -/
theorem appendCopies (C : ComparisonRules R) {x p q d a b : ℝ}
    (h : R x p q) (w : R d a b) (n : ℕ) :
    R (x + (n : ℝ) * d) (p * a ^ n) (q * b ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc, pow_succ, mul_assoc]
      using C.pair ih w

/-- A supported inferior action anywhere forces every action compared
against a supported action to have positive probability. -/
theorem positiveOfWitness (C : ComparisonRules R) {d a b x p q : ℝ}
    (w : R d a b) (hd : 0 < d) (hb : 0 < b)
    (h : R x p q) (hq : 0 < q) : 0 < p := by
  have ha : 0 < a := lt_of_lt_of_le hb (C.mono w hd)
  obtain ⟨n, hn⟩ := exists_nat_gt ((-x) / d)
  have hn' : -x < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
  have hx : 0 < x + (n : ℝ) * d := by linarith only [hn']
  have ht : 0 < p * a ^ n :=
    lt_of_lt_of_le (mul_pos hq (pow_pos hb n)) (C.mono (C.appendCopies h w n) hx)
  by_contra hp
  exact (not_le_of_gt ht)
    (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (pow_pos ha n).le)

theorem reverseLog (C : ComparisonRules R) {x y : ℝ}
    (h : LogPair R x y) : LogPair R (-x) (-y) := by
  obtain ⟨p, q, hpq, hp, hq, rfl⟩ := h
  exact ⟨q, p, C.swap hpq, hq, hp, by ring⟩

theorem sumLog (C : ComparisonRules R) {x y u v : ℝ}
    (h : LogPair R x y) (k : LogPair R u v) : LogPair R (x + u) (y + v) := by
  obtain ⟨p, q, hpq, hp, hq, rfl⟩ := h
  obtain ⟨a, b, hab, ha, hb, rfl⟩ := k
  refine ⟨p * a, q * b, C.pair hpq hab, mul_pos hp ha, mul_pos hq hb, ?_⟩
  rw [Real.log_mul hp.ne' ha.ne', Real.log_mul hq.ne' hb.ne']
  ring

theorem logNonneg (C : ComparisonRules R) {x y : ℝ}
    (h : LogPair R x y) (hx : 0 < x) : 0 ≤ y := by
  obtain ⟨p, q, hpq, _, hq, rfl⟩ := h
  exact sub_nonneg.mpr (Real.log_le_log hq (C.mono hpq hx))

/-- Zero copies in log coordinates can be realized by a comparison
paired with its reverse. No extra observation is postulated. -/
theorem scaleNat (C : ComparisonRules R) {x y : ℝ}
    (h : LogPair R x y) (n : ℕ) : LogPair R ((n : ℝ) * x) ((n : ℝ) * y) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, add_neg_cancel]
      using C.sumLog h (C.reverseLog h)
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul] using C.sumLog ih h

theorem scaleInt (C : ComparisonRules R) {x y : ℝ}
    (h : LogPair R x y) (k : ℤ) : LogPair R ((k : ℝ) * x) ((k : ℝ) * y) := by
  have nonnegPart (j : ℤ) (hj : 0 ≤ j) :
      LogPair R ((j : ℝ) * x) ((j : ℝ) * y) := by
    have he : (j.toNat : ℝ) = (j : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
    simpa only [he] using C.scaleNat h j.toNat
  rcases le_total 0 k with hk | hk
  · exact nonnegPart k hk
  · simpa only [Int.cast_neg, neg_mul, neg_neg]
      using C.reverseLog (nonnegPart (-k) (neg_nonneg.mpr hk))

/-- Archimedean comparison of two observations. The reference gap d is
positive. Its log odds s may be zero, so uniform choice is included. -/
theorem logBound (C : ComparisonRules R) {d s x y : ℝ}
    (w : LogPair R d s) (hd : 0 < d) (hs : 0 ≤ s)
    (h : LogPair R x y) : s * x ≤ d * y := by
  apply le_of_not_gt
  intro hlt
  have hgap : 0 < s * x - d * y := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (s * d / (s * x - d * y))
  have hn' : s * d < (n : ℝ) * (s * x - d * y) := (div_lt_iff₀ hgap).mp hn
  let z : ℝ := (n : ℝ) * x / d
  let k : ℤ := ⌈z⌉ - 1
  have hk₁ : (k : ℝ) < z := by
    dsimp only [k]
    rw [Int.cast_sub, Int.cast_one]
    linarith only [Int.ceil_lt_add_one z]
  have hk₂ : z ≤ (k : ℝ) + 1 := by
    dsimp only [k]
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact Int.le_ceil z
  have h₁ : (k : ℝ) * d < (n : ℝ) * x := (lt_div_iff₀ hd).mp hk₁
  have h₂ : (n : ℝ) * x ≤ ((k : ℝ) + 1) * d := (div_le_iff₀ hd).mp hk₂
  have hdiff := C.sumLog (C.scaleNat h n) (C.reverseLog (C.scaleInt w k))
  have hy := C.logNonneg hdiff (by linarith only [h₁])
  linarith only [hn', mul_le_mul_of_nonneg_left h₂ hs, mul_nonneg hd.le hy]

/-- The scalar dichotomy has one precision for the entire relation.
The first branch allows arbitrary probabilities among maximizing actions.
The second branch includes the case of precision zero. -/
theorem dichotomy (C : ComparisonRules R) :
    (∀ x p q : ℝ, R x p q → 0 < q → x ≤ 0) ∨
    (∃ β : ℝ, 0 ≤ β ∧ ∀ x p q : ℝ, R x p q → 0 < q →
      p = Real.exp (β * x) * q) := by
  by_cases hw : ∃ d a b : ℝ, R d a b ∧ 0 < d ∧ 0 < b
  · right
    obtain ⟨d, a, b, w, hd, hb⟩ := hw
    have ha := lt_of_lt_of_le hb (C.mono w hd)
    let s := Real.log a - Real.log b
    have ws : LogPair R d s := ⟨a, b, w, ha, hb, rfl⟩
    have hs := C.logNonneg ws hd
    refine ⟨s / d, div_nonneg hs hd.le, ?_⟩
    intro x p q h hq
    have hp := C.positiveOfWitness w hd hb h hq
    let y := Real.log p - Real.log q
    have hy : LogPair R x y := ⟨p, q, h, hp, hq, rfl⟩
    have h₁ := C.logBound ws hd hs hy
    have h₂ := C.logBound ws hd hs (C.reverseLog hy)
    have he : Real.log p - Real.log q = s / d * x := by
      change y = s / d * x
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hd.ne').mpr
      linarith only [h₁, h₂]
    have hexp := congrArg Real.exp he
    rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq] at hexp
    exact (div_eq_iff hq.ne').mp hexp
  · left
    intro x p q h hq
    exact le_of_not_gt (fun hx => hw ⟨x, p, q, h, hx, hq⟩)

end ComparisonRules

/-- The odds conclusion gives the normalized logit formula on any finite
menu, including menus containing actions initially assigned probability zero. -/
theorem normalizeLogit {A : Type*} [Fintype A] (p U : A → ℝ) (β : ℝ)
    (ht : (∑ a, p a) = 1)
    (hodds : ∀ a b : A, 0 < p b → p a = Real.exp (β * (U a - U b)) * p b)
    (a : A) : p a = Real.exp (β * U a) / (∑ t, Real.exp (β * U t)) := by
  have hex : ∃ b, 0 < p b := by
    by_contra h
    have hz : (∑ t, p t) ≤ 0 :=
      Finset.sum_nonpos (fun t _ => le_of_not_gt (fun hp => h ⟨t, hp⟩))
    rw [ht] at hz
    exact (not_le_of_gt zero_lt_one) hz
  obtain ⟨b, hb⟩ := hex
  let c : ℝ := p b / Real.exp (β * U b)
  have factor (t : A) : p t = Real.exp (β * U t) * c := by
    calc
      p t = Real.exp (β * (U t - U b)) * p b := hodds t b hb
      _ = Real.exp (β * U t) * c := by
        dsimp only [c]
        rw [mul_sub, Real.exp_sub]
        ring
  have hsum : (∑ t, Real.exp (β * U t)) * c = 1 := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ t, p t := Finset.sum_congr rfl (fun t _ => (factor t).symm)
      _ = 1 := ht
  have hn : (∑ t, Real.exp (β * U t)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hsum
    exact zero_ne_one hsum
  apply (eq_div_iff hn).mpr
  rw [factor a, mul_assoc, mul_comm c, hsum, mul_one]

end FE073



namespace FE073
noncomputable section

/-- A finite normal-form game with potentially different menus by player. -/
structure Game (I : Type) where
  A : I → Type
  fin : ∀ i, Fintype (A i)
  live : ∀ i, Nonempty (A i)
  pay : ((i : I) → A i) → I → ℝ

attribute [instance] Game.fin Game.live

variable {I : Type}

namespace Game

abbrev Pure (G : Game I) := (i : I) → G.A i

/-- The permutation takes a new player name to the old name. -/
def reindex (G : Game I) (σ : Equiv.Perm I) :
    G.Pure ≃ ((i : I) → G.A (σ i)) where
  toFun x i := x (σ i)
  invFun y i := cast (congrArg G.A (σ.apply_symm_apply i)) (y (σ.symm i))
  left_inv := by
    intro x
    funext i
    have aux (j : I) (e : j = i) : cast (congrArg G.A e) (x j) = x i := by
      subst j
      rfl
    exact aux _ (σ.apply_symm_apply i)
  right_inv := by
    intro y
    funext i
    have aux (j : I) (hj : j = i) (e : σ j = σ i) :
        cast (congrArg G.A e) (y j) = y i := by
      subst j
      rfl
    exact aux _ (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i))

def rename (G : Game I) (σ : Equiv.Perm I) : Game I where
  A i := G.A (σ i)
  fin i := G.fin (σ i)
  live i := G.live (σ i)
  pay x i := G.pay ((G.reindex σ).symm x) (σ i)

theorem renamed_pay (G : Game I) (σ : Equiv.Perm I) (x : G.Pure) (i : I) :
    (G.rename σ).pay (G.reindex σ x) i = G.pay x (σ i) := by
  change G.pay ((G.reindex σ).symm (G.reindex σ x)) (σ i) = _
  rw [Equiv.symm_apply_apply]

/-- All pairs of actions are available and payoffs add. -/
def combine (G H : Game I) : Game I where
  A i := G.A i × H.A i
  fin _ := inferInstance
  live _ := inferInstance
  pay x i := G.pay (fun j => (x j).1) i + H.pay (fun j => (x j).2) i

def pairEquiv (G H : Game I) : G.Pure × H.Pure ≃ (G.combine H).Pure where
  toFun z i := (z.1 i, z.2 i)
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv := by intro z; cases z; rfl
  right_inv := by intro x; rfl

def common (B : Type) (f : Fintype B) (d : Nonempty B)
    (u : (I → B) → I → ℝ) : Game I where
  A _ := B
  fin _ := f
  live _ := d
  pay := u

/-- A common menu and an equivariant payoff vector. -/
def Symmetric (G : Game I) : Prop :=
  ∃ (B : Type) (f : Fintype B) (d : Nonempty B) (u : (I → B) → I → ℝ),
    G = common B f d u ∧
    ∀ (σ : Equiv.Perm I) (x : I → B) (i : I),
      u (fun j => x (σ j)) i = u x (σ i)

theorem Symmetric.fixed {G : Game I} (h : G.Symmetric) (σ : Equiv.Perm I) :
    G.rename σ = G := by
  obtain ⟨B, f, d, u, rfl, hu⟩ := h
  let K : Game I := common B f d u
  have he : (K.rename σ).pay = K.pay := by
    funext y i
    obtain ⟨x, rfl⟩ := (K.reindex σ).surjective y
    exact (K.renamed_pay σ x i).trans (hu σ x i).symm
  exact congrArg (common (I := I) B f d) he

theorem Symmetric.combine {G H : Game I} (hg : G.Symmetric) (hh : H.Symmetric) :
    (G.combine H).Symmetric := by
  obtain ⟨B, f, d, u, rfl, hu⟩ := hg
  obtain ⟨C, k, e, v, rfl, hv⟩ := hh
  let _ : Fintype B := f
  let _ : Fintype C := k
  let _ : Nonempty B := d
  let _ : Nonempty C := e
  refine ⟨B × C, inferInstance, inferInstance,
    fun x i => u (fun j => (x j).1) i + v (fun j => (x j).2) i, rfl, ?_⟩
  intro σ x i
  exact congrArg₂ (fun a b : ℝ => a + b)
    (hu σ (fun j => (x j).1) i) (hv σ (fun j => (x j).2) i)

def ZeroSum [Fintype I] (G : Game I) : Prop :=
  ∀ x : G.Pure, (∑ i, G.pay x i) = 0

theorem ZeroSum.rename [Fintype I] {G : Game I} (h : G.ZeroSum)
    (σ : Equiv.Perm I) : (G.rename σ).ZeroSum := by
  intro x
  exact (Equiv.sum_comp σ (G.pay ((G.reindex σ).symm x))).trans (h _)

theorem ZeroSum.combine [Fintype I] {G H : Game I}
    (hg : G.ZeroSum) (hh : H.ZeroSum) : (G.combine H).ZeroSum := by
  intro x
  change (∑ i, (G.pay (fun j => (x j).1) i + H.pay (fun j => (x j).2) i)) = 0
  rw [Finset.sum_add_distrib, hg _, hh _, add_zero]

variable [DecidableEq I]

/-- A pure deviation replaces the player's coordinate even off support. -/
def outcome (G : Game I) (i : I) (a : G.A i) (x : G.Pure) : ℝ :=
  G.pay (Function.update x i a) i

theorem outcome_rename (G : Game I) (σ : Equiv.Perm I) (i : I)
    (a : G.A (σ i)) (x : G.Pure) :
    (G.rename σ).outcome i a (G.reindex σ x) = G.outcome (σ i) a x := by
  have hu : Function.update (G.reindex σ x) i a =
      G.reindex σ (Function.update x (σ i) a) := by
    funext j
    change Function.update (G.reindex σ x) i a j =
      Function.update x (σ i) a (σ j)
    by_cases hj : j = i
    · subst j
      simp
    · have he : σ j ≠ σ i := fun e => hj (σ.injective e)
      rw [Function.update_of_ne hj, Function.update_of_ne he]
      rfl
  exact (congrArg (fun z : (G.rename σ).Pure => (G.rename σ).pay z i) hu).trans
    (G.renamed_pay σ (Function.update x (σ i) a) i)

theorem outcome_combine (G H : Game I) (i : I) (a : G.A i) (b : H.A i)
    (x : G.Pure) (y : H.Pure) :
    (G.combine H).outcome i (a, b) (G.pairEquiv H (x, y)) =
      G.outcome i a x + H.outcome i b y := by
  have hu : Function.update (G.pairEquiv H (x, y)) i (a, b) =
      G.pairEquiv H (Function.update x i a, Function.update y i b) := by
    let z : (k : I) → G.A k × H.A k := fun k => (x k, y k)
    have hz : Function.update z i (a, b) =
        (fun j => (Function.update x i a j, Function.update y i b j)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp only [Function.update_of_ne hj, z]
    exact hz
  exact congrArg (fun z : (G.combine H).Pure => (G.combine H).pay z i) hu

end Game

/-- Domains on which both the renaming and the product stay available. -/
structure Domain (I : Type) where
  mem : Game I → Prop
  permute : ∀ {G}, mem G → ∀ σ : Equiv.Perm I, mem (G.rename σ)
  paired : ∀ {G H}, mem G → mem H → mem (G.combine H)

def symmetricDomain (I : Type) : Domain I where
  mem := Game.Symmetric
  permute := by
    intro G h σ
    rw [Game.Symmetric.fixed h σ]
    exact h
  paired := by
    intro G H hg hh
    exact Game.Symmetric.combine hg hh

def zeroSumDomain (I : Type) [Fintype I] : Domain I where
  mem := Game.ZeroSum
  permute := by
    intro G h σ
    exact Game.ZeroSum.rename h σ
  paired := by
    intro G H hg hh
    exact Game.ZeroSum.combine hg hh

def Domain.inter (D E : Domain I) : Domain I where
  mem G := D.mem G ∧ E.mem G
  permute := by
    intro G h σ
    exact ⟨D.permute h.1 σ, E.permute h.2 σ⟩
  paired := by
    intro G H hg hh
    exact ⟨D.paired hg.1 hh.1, E.paired hg.2 hh.2⟩

/-- A mixed strategy for each player, with no full-support condition. -/
structure Mixed (G : Game I) where
  prob : ∀ i, G.A i → ℝ
  nonneg : ∀ i a, 0 ≤ prob i a
  total : ∀ i, (∑ a, prob i a) = 1

namespace Mixed

variable {G H : Game I}

def rename (p : Mixed G) (σ : Equiv.Perm I) : Mixed (G.rename σ) where
  prob i := p.prob (σ i)
  nonneg i := p.nonneg (σ i)
  total i := p.total (σ i)

def tensor (p : Mixed G) (q : Mixed H) : Mixed (G.combine H) where
  prob i z := p.prob i z.1 * q.prob i z.2
  nonneg i z := mul_nonneg (p.nonneg i z.1) (q.nonneg i z.2)
  total i := by
    change (∑ z : G.A i × H.A i, p.prob i z.1 * q.prob i z.2) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, q.total, mul_one, p.total]

variable [Fintype I]

/-- Independent player randomizations give the full-profile mass. -/
def mass (p : Mixed G) (x : G.Pure) : ℝ := ∏ i, p.prob i (x i)

theorem mass_nonneg (p : Mixed G) (x : G.Pure) : 0 ≤ p.mass x := by
  exact Finset.prod_nonneg (fun i _ => p.nonneg i (x i))

theorem mass_rename (p : Mixed G) (σ : Equiv.Perm I) (x : G.Pure) :
    (p.rename σ).mass (G.reindex σ x) = p.mass x := by
  exact Equiv.prod_comp σ (fun i => p.prob i (x i))

theorem mass_tensor (p : Mixed G) (q : Mixed H) (x : G.Pure) (y : H.Pure) :
    (p.tensor q).mass (G.pairEquiv H (x, y)) = p.mass x * q.mass y := by
  change (∏ i, p.prob i (x i) * q.prob i (y i)) = _
  rw [Finset.prod_mul_distrib]
  rfl

variable [DecidableEq I]

theorem mass_total (p : Mixed G) : (∑ x : G.Pure, p.mass x) = 1 := by
  calc
    _ = ∏ i, ∑ a, p.prob i a := (Fintype.prod_sum p.prob).symm
    _ = 1 := by simp [p.total]

/-- The deviation law is represented by its integrals against all real
functions. The player's own random draw is overwritten before evaluation. -/
def law (p : Mixed G) (i : I) (a : G.A i) (f : ℝ → ℝ) : ℝ :=
  ∑ x : G.Pure, p.mass x * f (G.outcome i a x)

def expected (p : Mixed G) (i : I) (a : G.A i) : ℝ := p.law i a id

def tail (p : Mixed G) (i : I) (a : G.A i) (t : ℝ) : ℝ :=
  p.law i a (fun z => if t ≤ z then 1 else 0)

def StrictFOSD (p : Mixed G) (i : I) (a b : G.A i) : Prop :=
  (∀ t : ℝ, p.tail i b t ≤ p.tail i a t) ∧
  ∃ t : ℝ, p.tail i b t < p.tail i a t

theorem law_rename (p : Mixed G) (σ : Equiv.Perm I) (i : I)
    (a : G.A (σ i)) (f : ℝ → ℝ) :
    (p.rename σ).law i a f = p.law (σ i) a f := by
  unfold law
  refine ((G.reindex σ).sum_comp (fun z =>
    (p.rename σ).mass z * f ((G.rename σ).outcome i a z))).symm.trans ?_
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [mass_rename, Game.outcome_rename]

theorem expected_rename (p : Mixed G) (σ : Equiv.Perm I) (i : I)
    (a : G.A (σ i)) :
    (p.rename σ).expected i a = p.expected (σ i) a := by
  exact p.law_rename σ i a id

/-- The product deviation law is the independent convolution, including
when one or both of the chosen deviation actions have zero probability. -/
theorem law_tensor (p : Mixed G) (q : Mixed H) (i : I)
    (a : G.A i) (b : H.A i) (f : ℝ → ℝ) :
    (p.tensor q).law i (a, b) f =
      ∑ x : G.Pure, ∑ y : H.Pure,
        (p.mass x * q.mass y) * f (G.outcome i a x + H.outcome i b y) := by
  unfold law
  refine ((G.pairEquiv H).sum_comp (fun z =>
    (p.tensor q).mass z * f ((G.combine H).outcome i (a, b) z))).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [mass_tensor, Game.outcome_combine]

theorem expected_tensor (p : Mixed G) (q : Mixed H) (i : I)
    (a : G.A i) (b : H.A i) :
    (p.tensor q).expected i (a, b) = p.expected i a + q.expected i b := by
  unfold expected
  rw [law_tensor]
  calc
    _ = ∑ x : G.Pure,
        ((p.mass x * G.outcome i a x) * (∑ y : H.Pure, q.mass y) +
          p.mass x * q.law i b id) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      unfold law
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro y _
      dsimp only [id]
      ring
    _ = _ := by
      simp only [q.mass_total, mul_one, Finset.sum_add_distrib,
        ← Finset.sum_mul, p.mass_total, one_mul]
      rfl

def NashAt (p : Mixed G) (i : I) : Prop :=
  ∀ a b : G.A i, 0 < p.prob i b → p.expected i a ≤ p.expected i b

def Nash (p : Mixed G) : Prop := ∀ i, p.NashAt i

def LogitAt (p : Mixed G) (i : I) (β : ℝ) : Prop :=
  ∀ a : G.A i, p.prob i a =
    Real.exp (β * p.expected i a) / (∑ b, Real.exp (β * p.expected i b))

def Logit (p : Mixed G) (β : ℝ) : Prop := ∀ i, p.LogitAt i β

/-- Maximization on support rules out every profitable mixed deviation. -/
theorem noMixedGain (p : Mixed G) (h : p.Nash) (i : I) (q : G.A i → ℝ)
    (hq : ∀ a, 0 ≤ q a) (ht : (∑ a, q a) = 1) :
    (∑ a, q a * p.expected i a) ≤ ∑ b, p.prob i b * p.expected i b := by
  have bound (a : G.A i) :
      p.expected i a ≤ ∑ b, p.prob i b * p.expected i b := by
    calc
      p.expected i a = ∑ b, p.prob i b * p.expected i a := by
        rw [← Finset.sum_mul, p.total, one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum ?_
        intro b _
        rcases (p.nonneg i b).eq_or_lt with hb | hb
        · simp only [← hb, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (h i a b hb) hb.le
  calc
    _ ≤ ∑ a, q a * (∑ b, p.prob i b * p.expected i b) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (bound a) (hq a))
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

end Mixed

/-- A nonempty set of selections at every game in the specified domain. -/
structure Correspondence (D : Domain I) where
  select : ∀ G : Game I, D.mem G → Set (Mixed G)
  inhabited : ∀ G (g : D.mem G), (select G g).Nonempty

namespace Correspondence

variable {D : Domain I}

/-- Membership is preserved in both directions under renaming. Individual
selections in symmetric games are allowed to be asymmetric. -/
def Anonymous (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (σ : Equiv.Perm I) (p : Mixed G),
    p ∈ S.select G g ↔ p.rename σ ∈ S.select (G.rename σ) (D.permute g σ)

/-- Only the forward product inclusion is required. -/
def Brackets (S : Correspondence D) : Prop :=
  ∀ (G H : Game I) (g : D.mem G) (h : D.mem H) (p : Mixed G) (q : Mixed H),
    p ∈ S.select G g → q ∈ S.select H h →
    p.tensor q ∈ S.select (G.combine H) (D.paired g h)

variable [Fintype I] [DecidableEq I]

def PayoffMonotone (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g →
    ∀ (i : I) (a b : G.A i), p.expected i b < p.expected i a →
      p.prob i b ≤ p.prob i a

def LotteryMonotone (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g →
    ∀ (i : I) (a b : G.A i), p.StrictFOSD i a b → p.prob i b ≤ p.prob i a

/-- The observations are generated from actual selected mixed profiles. -/
def SeenAt (S : Correspondence D) (i : I) (x r s : ℝ) : Prop :=
  ∃ (G : Game I) (g : D.mem G) (p : Mixed G) (a b : G.A i),
    p ∈ S.select G g ∧ p.expected i a - p.expected i b = x ∧
    p.prob i a = r ∧ p.prob i b = s

def Seen (S : Correspondence D) (x r s : ℝ) : Prop :=
  ∃ i : I, S.SeenAt i x r s

theorem localRules (S : Correspondence D) (B : S.Brackets)
    (M : S.PayoffMonotone) (i : I) : ComparisonRules (S.SeenAt i) where
  swap := by
    rintro x r s ⟨G, g, p, a, b, hp, hx, hr, hs⟩
    refine ⟨G, g, p, b, a, hp, ?_, hs, hr⟩
    linarith only [hx]
  pair := by
    rintro x r s y t u ⟨G, g, p, a, b, hp, hx, hr, hs⟩
      ⟨H, h, q, c, d, hq, hy, ht, hu⟩
    refine ⟨G.combine H, D.paired g h, p.tensor q, (a, c), (b, d),
      B G H g h p q hp hq, ?_, ?_, ?_⟩
    · rw [Mixed.expected_tensor, Mixed.expected_tensor]
      linarith only [hx, hy]
    · exact congrArg₂ (fun v w : ℝ => v * w) hr ht
    · exact congrArg₂ (fun v w : ℝ => v * w) hs hu
  mono := by
    rintro x r s ⟨G, g, p, a, b, hp, hx, hr, hs⟩ hpos
    rw [← hr, ← hs]
    exact M G g p hp i a b (by linarith only [hx, hpos])

/-- Without anonymity the dichotomy is already valid separately for each
player. There is no claim here that the same branch holds for every player. -/
theorem playerRestriction (S : Correspondence D) (B : S.Brackets)
    (M : S.PayoffMonotone) (i : I) :
    (∀ (G : Game I) (g : D.mem G) (p : Mixed G),
      p ∈ S.select G g → p.NashAt i) ∨
    (∃ β : ℝ, 0 ≤ β ∧ ∀ (G : Game I) (g : D.mem G) (p : Mixed G),
      p ∈ S.select G g → p.LogitAt i β) := by
  rcases (S.localRules B M i).dichotomy with hn | ⟨β, hβ, hl⟩
  · left
    intro G g p hp a b hb
    exact sub_nonpos.mp (hn _ _ _ ⟨G, g, p, a, b, hp, rfl, rfl, rfl⟩ hb)
  · right
    refine ⟨β, hβ, ?_⟩
    intro G g p hp a
    refine normalizeLogit (p.prob i) (p.expected i) β (p.total i) ?_ a
    intro b c hc
    exact hl _ _ _ ⟨G, g, p, b, c, hp, rfl, rfl, rfl⟩ hc

/-- A comparison by any player can be realized by a specified player. -/
theorem move (S : Correspondence D) (A : S.Anonymous) (i : I)
    {x r s : ℝ} (h : S.Seen x r s) : S.SeenAt i x r s := by
  obtain ⟨j, G, g, p, a, b, hp, hx, hr, hs⟩ := h
  obtain ⟨σ, he⟩ : ∃ σ : Equiv.Perm I, σ i = j :=
    ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩
  subst j
  refine ⟨G.rename σ, D.permute g σ, p.rename σ, a, b,
    (A G g σ p).mp hp, ?_, hr, hs⟩
  rw [Mixed.expected_rename, Mixed.expected_rename]
  exact hx

theorem pooledRules (S : Correspondence D) (A : S.Anonymous)
    (B : S.Brackets) (M : S.PayoffMonotone) : ComparisonRules S.Seen where
  swap := by
    rintro x r s ⟨i, h⟩
    exact ⟨i, (S.localRules B M i).swap h⟩
  pair := by
    rintro x r s y t u ⟨i, h⟩ k
    exact ⟨i, (S.localRules B M i).pair h (S.move A i k)⟩
  mono := by
    rintro x r s ⟨i, h⟩ hx
    exact (S.localRules B M i).mono h hx

/-- One branch for the domain, and one finite nonnegative precision in the
logit branch, outside all game, selection and player quantifiers. -/
def ExpectedRestriction (S : Correspondence D) : Prop :=
  (∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g → p.Nash) ∨
  (∃ β : ℝ, 0 ≤ β ∧ ∀ (G : Game I) (g : D.mem G) (p : Mixed G),
    p ∈ S.select G g → p.Logit β)

theorem expectedRestriction (S : Correspondence D) (A : S.Anonymous)
    (B : S.Brackets) (M : S.PayoffMonotone) : S.ExpectedRestriction := by
  rcases (S.pooledRules A B M).dichotomy with hn | ⟨β, hβ, hl⟩
  · left
    intro G g p hp i a b hb
    exact sub_nonpos.mp (hn _ _ _ ⟨i, G, g, p, a, b, hp, rfl, rfl, rfl⟩ hb)
  · right
    refine ⟨β, hβ, ?_⟩
    intro G g p hp i a
    refine normalizeLogit (p.prob i) (p.expected i) β (p.total i) ?_ a
    intro b c hc
    exact hl _ _ _ ⟨i, G, g, p, b, c, hp, rfl, rfl, rfl⟩ hc

end Correspondence

/-- Expected-payoff necessity on the entire symmetric domain. -/
theorem expected_symmetric (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence (symmetricDomain I)) (A : S.Anonymous)
    (B : S.Brackets) (M : S.PayoffMonotone) : S.ExpectedRestriction :=
  S.expectedRestriction A B M

/-- Expected-payoff necessity on the entire zero-sum domain. -/
theorem expected_zeroSum (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence (zeroSumDomain I)) (A : S.Anonymous)
    (B : S.Brackets) (M : S.PayoffMonotone) : S.ExpectedRestriction :=
  S.expectedRestriction A B M

/-- The same necessity holds on the intersection of the two domains. -/
theorem expected_intersection (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence ((symmetricDomain I).inter (zeroSumDomain I)))
    (A : S.Anonymous) (B : S.Brackets) (M : S.PayoffMonotone) :
    S.ExpectedRestriction := S.expectedRestriction A B M

end
end FE073



namespace FE073
noncomputable section

variable {I : Type}

namespace Game

/-- A common pairwise payoff rule. Skew symmetry makes the diagonal
zero, so summing over all players then amounts to summing over opponents. -/
def duel (I : Type) [Fintype I] {B : Type} [Fintype B] [Nonempty B]
    (r : B → B → ℝ) : Game I :=
  common B inferInstance inferInstance (fun x i => ∑ j, r (x i) (x j))

variable [Fintype I]

theorem duel_symmetric {B : Type} [Fintype B] [Nonempty B]
    (r : B → B → ℝ) : (duel I r).Symmetric := by
  refine ⟨B, inferInstance, inferInstance,
    fun x i => ∑ j, r (x i) (x j), rfl, ?_⟩
  intro σ x i
  exact Equiv.sum_comp σ (fun j => r (x (σ i)) (x j))

theorem duel_zeroSum {B : Type} [Fintype B] [Nonempty B]
    (r : B → B → ℝ) (hr : ∀ a b, r a b = -r b a) :
    (duel I r).ZeroSum := by
  intro x
  change (∑ i : I, ∑ j : I, r (x i) (x j)) = 0
  have hn : (∑ i : I, ∑ j : I, r (x i) (x j)) =
      -(∑ i : I, ∑ j : I, r (x i) (x j)) := by
    calc
      _ = ∑ i : I, ∑ j : I, -(r (x j) (x i)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Finset.sum_congr rfl (fun j _ => hr (x i) (x j))
      _ = _ := by
        simp only [Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
  linarith only [hn]

def bitValue (b : Bool) : ℝ := if b then 1 else 0

def bitRow (I : Type) [Fintype I] (a b : Bool) : ℝ :=
  (bitValue a - bitValue b) / ((Fintype.card I : ℝ) - 1)

/-- The calibration game pays one's bit less the average opposing bit. -/
def bits (I : Type) [Fintype I] : Game I := duel I (bitRow I)

theorem bits_symmetric (I : Type) [Fintype I] : (bits I).Symmetric :=
  duel_symmetric (bitRow I)

theorem bits_zeroSum (I : Type) [Fintype I] : (bits I).ZeroSum := by
  apply duel_zeroSum (bitRow I)
  intro a b
  unfold bitRow
  ring

variable [DecidableEq I]

/-- A unit payoff shift at every opposing profile, independently of
which action the player's original random draw specified. -/
theorem bit_outcome [Nontrivial I] (i : I) (x : (bits I).Pure) :
    (bits I).outcome i true x = (bits I).outcome i false x + 1 := by
  let y : I → Bool := x
  have hc : 1 < Fintype.card I := Fintype.one_lt_card_iff.mpr (exists_pair_ne I)
  have hc' : (1 : ℝ) < (Fintype.card I : ℝ) := by
    have h : ((1 : ℕ) : ℝ) < (Fintype.card I : ℝ) := Nat.cast_lt.mpr hc
    simpa only [Nat.cast_one] using h
  have hd : (Fintype.card I : ℝ) - 1 ≠ 0 := (sub_pos.mpr hc').ne'
  have hdiff : (bits I).outcome i true x - (bits I).outcome i false x = 1 := by
    change (∑ j : I, bitRow I (Function.update y i true i)
      (Function.update y i true j)) -
      (∑ j : I, bitRow I (Function.update y i false i)
      (Function.update y i false j)) = 1
    simp only [Function.update_self]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j : I, ((1 : ℝ) - (if j = i then 1 else 0)) /
          ((Fintype.card I : ℝ) - 1) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hj : j = i
        · subst j
          simp [bitRow, bitValue]
        · simp [hj, bitRow, bitValue]
          ring
      _ = 1 := by
        have hu : (∑ _j : I, (1 : ℝ)) = (Fintype.card I : ℝ) := by simp
        have he : (∑ j : I, if j = i then (1 : ℝ) else 0) = 1 := by simp
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hu, he, mul_inv_cancel₀ hd]
  linarith only [hdiff]

/-- Exchange the two draws of one player's coordinate. -/
def exchange (G : Game I) (i : I) : G.Pure × G.Pure ≃ G.Pure × G.Pure := by
  let s : G.Pure × G.Pure → G.Pure × G.Pure := fun z =>
    (Function.update z.1 i (z.2 i), Function.update z.2 i (z.1 i))
  have restore (x y : G.Pure) :
      Function.update (Function.update x i (y i)) i
        (Function.update y i (x i) i) = x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  have hs : Function.Involutive s := by
    rintro ⟨x, y⟩
    exact Prod.ext (restore x y) (restore y x)
  exact ⟨s, s, hs, hs⟩

end Game

namespace Mixed

variable {G H : Game I} [Fintype I] [DecidableEq I]

theorem exists_mass_pos (p : Mixed G) : ∃ x : G.Pure, 0 < p.mass x := by
  by_contra h
  have hz : (∑ x : G.Pure, p.mass x) ≤ 0 :=
    Finset.sum_nonpos (fun x _ => le_of_not_gt (fun hx => h ⟨x, hx⟩))
  rw [p.mass_total] at hz
  exact (not_le_of_gt zero_lt_one) hz

/-- Introduce an independent auxiliary profile draw of total mass one. -/
theorem law_expand (p q : Mixed G) (i : I) (a : G.A i) (f : ℝ → ℝ) :
    p.law i a f = ∑ z : G.Pure × G.Pure,
      p.mass z.1 * q.mass z.2 * f (G.outcome i a z.1) := by
  rw [Fintype.sum_prod_type]
  unfold law
  refine Finset.sum_congr rfl ?_
  intro x _
  change p.mass x * f (G.outcome i a x) =
    ∑ y : G.Pure, p.mass x * q.mass y * f (G.outcome i a x)
  rw [← Finset.sum_mul, ← Finset.mul_sum, q.mass_total, mul_one]

/-- Changing one's own randomization leaves every pure deviation law
unchanged, even if the two randomizations have disjoint supports. -/
theorem law_congr_opponents (p q : Mixed G) (i : I)
    (he : ∀ j, j ≠ i → p.prob j = q.prob j) (a : G.A i) (f : ℝ → ℝ) :
    p.law i a f = q.law i a f := by
  rw [p.law_expand q i a f, q.law_expand p i a f]
  refine Eq.trans ?_ ((G.exchange i).sum_comp (fun z =>
    q.mass z.1 * p.mass z.2 * f (G.outcome i a z.1)))
  refine Finset.sum_congr rfl ?_
  rintro ⟨x, y⟩ _
  change p.mass x * q.mass y * f (G.outcome i a x) =
    q.mass (Function.update x i (y i)) * p.mass (Function.update y i (x i)) *
      f (G.outcome i a (Function.update x i (y i)))
  have hm : p.mass x * q.mass y =
      q.mass (Function.update x i (y i)) * p.mass (Function.update y i (x i)) := by
    unfold mass
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact mul_comm _ _
    · simp only [Function.update_of_ne hj, he j hj]
  have hu : Function.update (Function.update x i (y i)) i a =
      Function.update x i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  unfold Game.outcome
  rw [hm, hu]

theorem bit_expected_gap [Nontrivial I] (p : Mixed (Game.bits I)) (i : I) :
    p.expected i true = p.expected i false + 1 := by
  simp only [expected, law, id, Game.bit_outcome, mul_add, mul_one,
    Finset.sum_add_distrib, p.mass_total]

/-- Strict pointwise improvement implies the strict upper-tail comparison.
A positive-mass realization supplies a threshold witnessing strictness. -/
theorem strictFOSD_of_pointwise (p : Mixed G) (i : I) (a b : G.A i)
    (h : ∀ x : G.Pure, G.outcome i b x < G.outcome i a x) :
    p.StrictFOSD i a b := by
  have ht (t : ℝ) (x : G.Pure) :
      p.mass x * (if t ≤ G.outcome i b x then 1 else 0) ≤
      p.mass x * (if t ≤ G.outcome i a x then 1 else 0) := by
    apply mul_le_mul_of_nonneg_left _ (p.mass_nonneg x)
    by_cases hb : t ≤ G.outcome i b x
    · simp only [ite_eq_left hb, ite_eq_left (hb.trans (h x).le), le_refl]
    · rw [ite_eq_right hb]
      split <;> simp
  constructor
  · intro t
    unfold tail law
    exact Finset.sum_le_sum (fun x _ => ht t x)
  · obtain ⟨x, hx⟩ := p.exists_mass_pos
    refine ⟨G.outcome i a x, ?_⟩
    unfold tail law
    refine Finset.sum_lt_sum (fun y _ => ht _ y) ⟨x, Finset.mem_univ x, ?_⟩
    simp only [ite_eq_right (not_le_of_gt (h x)), ite_eq_left le_rfl, mul_zero, mul_one]
    exact hx

theorem bit_strictFOSD [Nontrivial I] (p : Mixed (Game.bits I)) (i : I) :
    p.StrictFOSD i true false := by
  apply p.strictFOSD_of_pointwise i true false
  intro x
  linarith only [Game.bit_outcome i x]

theorem expSum_pos {A : Type} [Fintype A] [Nonempty A] (U : A → ℝ) :
    0 < ∑ a, Real.exp (U a) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

def softmax (G : Game I) (U : ∀ i, G.A i → ℝ) : Mixed G where
  prob i a := Real.exp (U i a) / (∑ b, Real.exp (U i b))
  nonneg i a := (div_pos (Real.exp_pos _) (expSum_pos (U i))).le
  total i := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (expSum_pos (U i)).ne'

/-- An explicit equilibrium for arbitrary games when at most one player
has nonzero precision. All other players randomize uniformly. -/
theorem exists_single_logit (G : Game I) (k : I) (β : I → ℝ)
    (hz : ∀ j, j ≠ k → β j = 0) :
    ∃ p : Mixed G, ∀ i, p.LogitAt i (β i) := by
  let u : Mixed G := softmax G (fun _ _ => 0)
  let p : Mixed G := softmax G (fun i a => β i * u.expected i a)
  have hu (j : I) (hj : j ≠ k) : p.prob j = u.prob j := by
    funext a
    change Real.exp (β j * u.expected j a) /
        (∑ b, Real.exp (β j * u.expected j b)) =
      Real.exp 0 / (∑ _b : G.A j, Real.exp 0)
    simp only [hz j hj, zero_mul]
  refine ⟨p, ?_⟩
  intro i a
  change Real.exp (β i * u.expected i a) /
      (∑ b, Real.exp (β i * u.expected i b)) =
    Real.exp (β i * p.expected i a) /
      (∑ b, Real.exp (β i * p.expected i b))
  by_cases hi : i = k
  · subst i
    have he : p.expected k = u.expected k := by
      funext b
      exact p.law_congr_opponents u k hu b id
    rw [he]
  · simp only [hz i hi, zero_mul]

variable {p : Mixed G} {q : Mixed H} {i : I} {β : ℝ}

theorem LogitAt.positive (hp : p.LogitAt i β) (a : G.A i) :
    0 < p.prob i a := by
  rw [hp a]
  exact div_pos (Real.exp_pos _) (expSum_pos (fun b => β * p.expected i b))

theorem LogitAt.odds (hp : p.LogitAt i β) (a b : G.A i) :
    p.prob i a = Real.exp (β * (p.expected i a - p.expected i b)) * p.prob i b := by
  rw [hp a, hp b, mul_sub, Real.exp_sub, ← mul_div_assoc,
    div_mul_cancel₀ _ (Real.exp_pos _).ne']

theorem LogitAt.monotone (hp : p.LogitAt i β) (hβ : 0 ≤ β)
    (a b : G.A i) (hab : p.expected i b < p.expected i a) :
    p.prob i b ≤ p.prob i a := by
  rw [hp b, hp a]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab.le hβ))
    (expSum_pos (fun c => β * p.expected i c)).le

theorem LogitAt.strict_monotone (hp : p.LogitAt i β) (hβ : 0 < β)
    (a b : G.A i) (hab : p.expected i b < p.expected i a) :
    p.prob i b < p.prob i a := by
  rw [hp b, hp a]
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hβ))
    (expSum_pos (fun c => β * p.expected i c))

theorem LogitAt.tensor (hp : p.LogitAt i β) (hq : q.LogitAt i β) :
    (p.tensor q).LogitAt i β := by
  intro z
  refine normalizeLogit ((p.tensor q).prob i) ((p.tensor q).expected i) β
    ((p.tensor q).total i) ?_ z
  rintro ⟨a, c⟩ ⟨b, d⟩ _
  rw [expected_tensor, expected_tensor]
  change p.prob i a * q.prob i c =
    Real.exp (β * (p.expected i a + q.expected i c -
      (p.expected i b + q.expected i d))) * (p.prob i b * q.prob i d)
  have he : β * (p.expected i a + q.expected i c -
      (p.expected i b + q.expected i d)) =
      β * (p.expected i a - p.expected i b) + β * (q.expected i c - q.expected i d) := by
    ring
  rw [hp.odds a b, hq.odds c d, he, Real.exp_add]
  ring

theorem NashAt.monotone (hp : p.NashAt i) (a b : G.A i)
    (hab : p.expected i b < p.expected i a) : p.prob i b ≤ p.prob i a := by
  have hb : p.prob i b ≤ 0 :=
    le_of_not_gt (fun h => (not_le_of_gt hab) (hp a b h))
  exact hb.trans (p.nonneg i a)

theorem NashAt.tensor (hp : p.NashAt i) (hq : q.NashAt i) :
    (p.tensor q).NashAt i := by
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  change 0 < p.prob i b * q.prob i d at h
  have hb : 0 < p.prob i b := pos_of_mul_pos_left h (q.nonneg i d)
  have hd : 0 < q.prob i d := pos_of_mul_pos_right h (p.nonneg i b)
  rw [expected_tensor, expected_tensor]
  exact add_le_add (hp a b hb) (hq c d hd)

theorem Logit.tensor (hp : p.Logit β) (hq : q.Logit β) :
    (p.tensor q).Logit β := fun j => (hp j).tensor (hq j)

theorem Nash.tensor (hp : p.Nash) (hq : q.Nash) :
    (p.tensor q).Nash := fun j => (hp j).tensor (hq j)

theorem logit_rename_iff (p : Mixed G) (σ : Equiv.Perm I) (β : ℝ) :
    (p.rename σ).Logit β ↔ p.Logit β := by
  have h (j : I) : (p.rename σ).LogitAt j β ↔ p.LogitAt (σ j) β := by
    have he : (p.rename σ).expected j = p.expected (σ j) :=
      funext (fun a => p.expected_rename σ j a)
    unfold LogitAt
    rw [he]
    rfl
  constructor
  · intro hs j
    obtain ⟨k, rfl⟩ := σ.surjective j
    exact (h k).mp (hs k)
  · intro hs j
    exact (h j).mpr (hs (σ j))

theorem nash_rename_iff (p : Mixed G) (σ : Equiv.Perm I) :
    (p.rename σ).Nash ↔ p.Nash := by
  have h (j : I) : (p.rename σ).NashAt j ↔ p.NashAt (σ j) := by
    have he : (p.rename σ).expected j = p.expected (σ j) :=
      funext (fun a => p.expected_rename σ j a)
    unfold NashAt
    rw [he]
    rfl
  constructor
  · intro hs j
    obtain ⟨k, rfl⟩ := σ.surjective j
    exact (h k).mp (hs k)
  · intro hs j
    exact (h j).mpr (hs (σ j))

/-- A single player's probabilities in the calibration game identify
that player's finite logit precision uniquely. -/
theorem bit_precision_unique [Nontrivial I] {s : Mixed (Game.bits I)}
    {α γ : ℝ} (ha : s.LogitAt i α) (hg : s.LogitAt i γ) : α = γ := by
  have he := (ha.odds true false).symm.trans (hg.odds true false)
  have hd : s.expected i true - s.expected i false = 1 := by
    linarith only [s.bit_expected_gap i]
  rw [hd, mul_one, mul_one] at he
  exact Real.exp_injective (mul_right_cancel₀ (ha.positive false).ne' he)

end Mixed

namespace Correspondence

variable [Fintype I] [DecidableEq I]

/-- One designated player has precision one. Every other player has
precision zero. The same designation is used in every game. -/
def focusPrecision (k i : I) : ℝ := if i = k then 1 else 0

def focused (D : Domain I) (k : I) : Correspondence D where
  select G _ := {p : Mixed G | ∀ i, p.LogitAt i (focusPrecision k i)}
  inhabited G _ := Mixed.exists_single_logit G k (focusPrecision k) (by
    intro j hj
    simp [focusPrecision, hj])

theorem focused_brackets (D : Domain I) (k : I) : (focused D k).Brackets := by
  intro G H g h p q hp hq
  change ∀ i, p.LogitAt i (focusPrecision k i) at hp
  change ∀ i, q.LogitAt i (focusPrecision k i) at hq
  intro i
  exact (hp i).tensor (hq i)

theorem focused_monotone (D : Domain I) (k : I) :
    (focused D k).PayoffMonotone := by
  intro G g p hp i a b hab
  change ∀ j, p.LogitAt j (focusPrecision k j) at hp
  have hβ : 0 ≤ focusPrecision k i := by
    unfold focusPrecision
    split <;> simp
  exact (hp i).monotone hβ a b hab

def FailsWithoutAnonymity (D : Domain I) : Prop :=
  ∃ S : Correspondence D, S.Brackets ∧ S.PayoffMonotone ∧
    ¬ S.ExpectedRestriction ∧ ¬ S.Anonymous

/-- This counterexample is nonempty on every game. Only the bit game
is needed to refute both branches of the common-parameter conclusion. -/
theorem fails_of_bits [Nontrivial I] (D : Domain I)
    (g : D.mem (Game.bits I)) : FailsWithoutAnonymity D := by
  obtain ⟨k, j, hkj⟩ := exists_pair_ne I
  let S := focused D k
  have B : S.Brackets := focused_brackets D k
  have M : S.PayoffMonotone := focused_monotone D k
  have hf : ¬ S.ExpectedRestriction := by
    obtain ⟨p, hp⟩ := S.inhabited _ g
    have hs : ∀ i, p.LogitAt i (focusPrecision k i) := hp
    rintro (hn | ⟨β, _, hl⟩)
    · have hle := hn _ g p hp k true false ((hs k).positive false)
      linarith only [hle, p.bit_expected_gap k]
    · have force (i : I) : focusPrecision k i = β :=
        Mixed.bit_precision_unique (hs i) (hl _ g p hp i)
      have he := (force j).trans (force k).symm
      simp [focusPrecision, Ne.symm hkj] at he
  exact ⟨S, B, M, hf, fun A => hf (S.expectedRestriction A B M)⟩

variable {D : Domain I}

/-- The alternative convention requiring a strict probability increase. -/
def StrictPayoffMonotone (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g →
    ∀ (i : I) (a b : G.A i), p.expected i b < p.expected i a →
      p.prob i b < p.prob i a

/-- Two copies of the calibration game exclude zero probability on the
low bit. The strict comparison in one copy then excludes precision zero. -/
theorem strict_expected [Nontrivial I] (S : Correspondence D)
    (g : D.mem (Game.bits I)) (A : S.Anonymous) (B : S.Brackets)
    (M : S.StrictPayoffMonotone) :
    ∃ β : ℝ, 0 < β ∧ ∀ (G : Game I) (h : D.mem G) (p : Mixed G),
      p ∈ S.select G h → p.Logit β := by
  have Mw : S.PayoffMonotone := by
    intro G h p hp i a b hab
    exact (M G h p hp i a b hab).le
  obtain ⟨p, hp⟩ := S.inhabited _ g
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  have gap : p.expected i false < p.expected i true := by
    linarith only [p.bit_expected_gap i]
  have hs := M _ g p hp i true false gap
  have gap₂ : (p.tensor p).expected i (false, false) <
      (p.tensor p).expected i (true, false) := by
    calc
      _ = p.expected i false + p.expected i false := p.expected_tensor p i false false
      _ < p.expected i true + p.expected i false := by linarith only [gap]
      _ = _ := (p.expected_tensor p i true false).symm
  have hs₂ := M _ (D.paired g g) (p.tensor p) (B _ _ g g p p hp hp)
    i (true, false) (false, false) gap₂
  change p.prob i false * p.prob i false < p.prob i true * p.prob i false at hs₂
  have hpos : 0 < p.prob i false := by
    rcases (p.nonneg i false).eq_or_lt with hz | hlt
    · rw [← hz, mul_zero, mul_zero] at hs₂
      exact (lt_irrefl _ hs₂).elim
    · exact hlt
  rcases S.expectedRestriction A B Mw with hn | ⟨β, hβ, hl⟩
  · exact ((not_le_of_gt gap) (hn _ g p hp i true false hpos)).elim
  · have hnz : β ≠ 0 := by
      intro he
      have ho := (hl _ g p hp i).odds true false
      rw [he, zero_mul, Real.exp_zero, one_mul] at ho
      exact (ne_of_lt hs) ho.symm
    exact ⟨β, lt_of_le_of_ne hβ hnz.symm, hl⟩

end Correspondence

theorem symmetric_withoutAnonymity (I : Type) [Fintype I] [DecidableEq I]
    [Nontrivial I] : Correspondence.FailsWithoutAnonymity (symmetricDomain I) :=
  Correspondence.fails_of_bits _ (Game.bits_symmetric I)

theorem zeroSum_withoutAnonymity (I : Type) [Fintype I] [DecidableEq I]
    [Nontrivial I] : Correspondence.FailsWithoutAnonymity (zeroSumDomain I) :=
  Correspondence.fails_of_bits _ (Game.bits_zeroSum I)

theorem intersection_withoutAnonymity (I : Type) [Fintype I] [DecidableEq I]
    [Nontrivial I] : Correspondence.FailsWithoutAnonymity
      ((symmetricDomain I).inter (zeroSumDomain I)) :=
  Correspondence.fails_of_bits _ ⟨Game.bits_symmetric I, Game.bits_zeroSum I⟩

end
end FE073



namespace FE073
noncomputable section

/-! Finite payoff lotteries. The finite realization is a proof of finite
support. The lottery itself is identified by its expectations against all
real functions, independently of the choice of realization. -/

structure Represents {A : Type} (s : Finset A) (w v : A → ℝ)
    (E : (ℝ → ℝ) → ℝ) : Prop where
  live : s.Nonempty
  pos : ∀ a ∈ s, 0 < w a
  total : (∑ a ∈ s, w a) = 1
  formula : ∀ f : ℝ → ℝ, E f = ∑ a ∈ s, w a * f (v a)

namespace Represents

variable {A B : Type} {s : Finset A} {t : Finset B}
    {w v : A → ℝ} {u r : B → ℝ} {E F : (ℝ → ℝ) → ℝ}

/-- Positive probability is equivalent to occurrence in the positive-weight
realization. Repeated values in that realization are allowed. -/
theorem hit_iff (h : Represents s w v E) (z : ℝ) :
    0 < E (fun x => if x = z then 1 else 0) ↔ ∃ a ∈ s, v a = z := by
  rw [h.formula]
  constructor
  · intro hp
    by_contra hn
    apply hp.ne'
    refine Finset.sum_eq_zero ?_
    intro a ha
    have hne : v a ≠ z := fun e => hn ⟨a, ha, e⟩
    simp only [ite_eq_right hne, mul_zero]
  · rintro ⟨a, ha, haz⟩
    refine Finset.sum_pos' ?_ ⟨a, ha, ?_⟩
    · intro b hb
      apply mul_nonneg (h.pos b hb).le
      split <;> simp
    · simp only [ite_eq_left haz, mul_one]
      exact h.pos a ha

theorem push (h : Represents s w v E) (f : ℝ → ℝ) :
    Represents s w (fun a => f (v a)) (fun g => E (fun x => g (f x))) :=
  ⟨h.live, h.pos, h.total, fun g => h.formula (fun x => g (f x))⟩

/-- Independent addition uses product weights even when the two
realizations have different underlying finite sample spaces. -/
theorem conv (h : Represents s w v E) (k : Represents t u r F) :
    Represents (s ×ˢ t) (fun z => w z.1 * u z.2)
      (fun z => v z.1 + r z.2) (fun f => E (fun x => F (fun y => f (x + y)))) := by
  constructor
  · obtain ⟨a, ha⟩ := h.live
    obtain ⟨b, hb⟩ := k.live
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
  · intro z hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
    exact mul_pos (h.pos _ ha) (k.pos _ hb)
  · rw [Finset.sum_product]
    change (∑ a ∈ s, ∑ b ∈ t, w a * u b) = 1
    simp only [← Finset.mul_sum, k.total, mul_one, h.total]
  · intro f
    rw [h.formula, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [k.formula, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => (mul_assoc (w a) (u b) (f (v a + r b))).symm)

end Represents

structure Lottery where
  ev : (ℝ → ℝ) → ℝ
  rep : ∃ (A : Type) (s : Finset A) (w v : A → ℝ), Represents s w v ev

namespace Lottery

theorem ext {X Y : Lottery} (h : ∀ f, X.ev f = Y.ev f) : X = Y := by
  obtain ⟨E, he⟩ := X
  obtain ⟨F, hf⟩ := Y
  change ∀ f, E f = F f at h
  have e : E = F := funext h
  subst F
  rfl

def Hit (X : Lottery) (z : ℝ) : Prop :=
  0 < X.ev (fun x => if x = z then 1 else 0)

def mean (X : Lottery) : ℝ := X.ev id

def tail (X : Lottery) (t : ℝ) : ℝ := X.ev (fun x => if t ≤ x then 1 else 0)

def Dominates (X Y : Lottery) : Prop :=
  (∀ t : ℝ, Y.tail t ≤ X.tail t) ∧ ∃ t : ℝ, Y.tail t < X.tail t

def push (X : Lottery) (g : ℝ → ℝ) : Lottery where
  ev f := X.ev (fun x => f (g x))
  rep := by
    obtain ⟨A, s, w, v, h⟩ := X.rep
    exact ⟨A, s, w, fun a => g (v a), h.push g⟩

def shift (X : Lottery) (c : ℝ) : Lottery := X.push (fun x => x + c)

def reflect (X : Lottery) : Lottery := X.push (fun x => -x)

def conv (X Y : Lottery) : Lottery where
  ev f := X.ev (fun x => Y.ev (fun y => f (x + y)))
  rep := by
    obtain ⟨A, s, w, v, h⟩ := X.rep
    obtain ⟨B, t, u, r, k⟩ := Y.rep
    exact ⟨A × B, s ×ˢ t, fun z => w z.1 * u z.2,
      fun z => v z.1 + r z.2, h.conv k⟩

theorem ev_const (X : Lottery) (c : ℝ) : X.ev (fun _ => c) = c := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  rw [h.formula, ← Finset.sum_mul, h.total, one_mul]

theorem ev_add (X : Lottery) (f g : ℝ → ℝ) :
    X.ev (fun x => f x + g x) = X.ev f + X.ev g := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  simp only [h.formula, mul_add, Finset.sum_add_distrib]

theorem ev_sub (X : Lottery) (f g : ℝ → ℝ) :
    X.ev (fun x => f x - g x) = X.ev f - X.ev g := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  simp only [h.formula, mul_sub, Finset.sum_sub_distrib]

theorem ev_const_mul (X : Lottery) (c : ℝ) (f : ℝ → ℝ) :
    X.ev (fun x => c * f x) = c * X.ev f := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  rw [h.formula, h.formula, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => mul_left_comm (w a) c (f (v a)))

theorem ev_mul_const (X : Lottery) (f : ℝ → ℝ) (c : ℝ) :
    X.ev (fun x => f x * c) = X.ev f * c := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  rw [h.formula, h.formula, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => (mul_assoc (w a) (f (v a)) c).symm)

theorem ev_mono (X : Lottery) {f g : ℝ → ℝ}
    (hle : ∀ x, X.Hit x → f x ≤ g x) : X.ev f ≤ X.ev g := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  rw [h.formula, h.formula]
  refine Finset.sum_le_sum ?_
  intro a ha
  exact mul_le_mul_of_nonneg_left
    (hle (v a) ((h.hit_iff _).mpr ⟨a, ha, rfl⟩)) (h.pos a ha).le

theorem ev_strict (X : Lottery) {f g : ℝ → ℝ}
    (hle : ∀ x, X.Hit x → f x ≤ g x)
    (hlt : ∃ x, X.Hit x ∧ f x < g x) : X.ev f < X.ev g := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  obtain ⟨z, hz, hfg⟩ := hlt
  obtain ⟨a, ha, rfl⟩ := (h.hit_iff z).mp hz
  rw [h.formula, h.formula]
  refine Finset.sum_lt_sum ?_ ⟨a, ha, mul_lt_mul_of_pos_left hfg (h.pos a ha)⟩
  intro b hb
  exact mul_le_mul_of_nonneg_left
    (hle (v b) ((h.hit_iff _).mpr ⟨b, hb, rfl⟩)) (h.pos b hb).le

theorem hit_push (X : Lottery) (g : ℝ → ℝ) (z : ℝ) :
    (X.push g).Hit z ↔ ∃ x, X.Hit x ∧ g x = z := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  refine ((h.push g).hit_iff z).trans ?_
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨v a, (h.hit_iff _).mpr ⟨a, ha, rfl⟩, he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨a, ha, rfl⟩ := (h.hit_iff x).mp hx
    exact ⟨a, ha, he⟩

theorem hit_conv (X Y : Lottery) (z : ℝ) :
    (X.conv Y).Hit z ↔ ∃ x y, X.Hit x ∧ Y.Hit y ∧ x + y = z := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  obtain ⟨B, t, u, r, k⟩ := Y.rep
  refine ((h.conv k).hit_iff z).trans ?_
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨v a, r b, (h.hit_iff _).mpr ⟨a, ha, rfl⟩,
      (k.hit_iff _).mpr ⟨b, hb, rfl⟩, he⟩
  · rintro ⟨x, y, hx, hy, he⟩
    obtain ⟨a, ha, rfl⟩ := (h.hit_iff x).mp hx
    obtain ⟨b, hb, rfl⟩ := (k.hit_iff y).mp hy
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, he⟩

/-- The extremum is taken over actual positive-probability values. -/
theorem exists_high (X : Lottery) :
    ∃ m : ℝ, X.Hit m ∧ ∀ z : ℝ, X.Hit z → z ≤ m := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s v h.live
  refine ⟨v a, (h.hit_iff _).mpr ⟨a, ha, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨b, hb, rfl⟩ := (h.hit_iff z).mp hz
  exact hmax b hb

def high (X : Lottery) : ℝ := Classical.choose X.exists_high

def low (X : Lottery) : ℝ := -X.reflect.high

theorem high_hit (X : Lottery) : X.Hit X.high :=
  (Classical.choose_spec X.exists_high).1

theorem le_high (X : Lottery) {z : ℝ} (hz : X.Hit z) : z ≤ X.high :=
  (Classical.choose_spec X.exists_high).2 z hz

theorem low_hit (X : Lottery) : X.Hit X.low := by
  obtain ⟨x, hx, he⟩ := (X.hit_push (fun x => -x) _).mp X.reflect.high_hit
  have e : X.low = x := by
    unfold low
    linarith only [he]
  rw [e]
  exact hx

theorem low_le (X : Lottery) {z : ℝ} (hz : X.Hit z) : X.low ≤ z := by
  have h : X.reflect.Hit (-z) :=
    (X.hit_push (fun x => -x) _).mpr ⟨z, hz, rfl⟩
  unfold low
  linarith only [X.reflect.le_high h]

theorem high_conv (X Y : Lottery) : (X.conv Y).high = X.high + Y.high := by
  apply le_antisymm
  · obtain ⟨x, y, hx, hy, he⟩ := (X.hit_conv Y _).mp (X.conv Y).high_hit
    rw [← he]
    exact add_le_add (X.le_high hx) (Y.le_high hy)
  · exact (X.conv Y).le_high ((X.hit_conv Y _).mpr
      ⟨X.high, Y.high, X.high_hit, Y.high_hit, rfl⟩)

theorem low_conv (X Y : Lottery) : (X.conv Y).low = X.low + Y.low := by
  apply le_antisymm
  · exact (X.conv Y).low_le ((X.hit_conv Y _).mpr
      ⟨X.low, Y.low, X.low_hit, Y.low_hit, rfl⟩)
  · obtain ⟨x, y, hx, hy, he⟩ := (X.hit_conv Y _).mp (X.conv Y).low_hit
    rw [← he]
    exact add_le_add (X.low_le hx) (Y.low_le hy)

theorem high_shift (X : Lottery) (c : ℝ) : (X.shift c).high = X.high + c := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := (X.hit_push (fun x => x + c) _).mp (X.shift c).high_hit
    linarith only [he, X.le_high hx]
  · exact (X.shift c).le_high ((X.hit_push (fun x => x + c) _).mpr
      ⟨X.high, X.high_hit, rfl⟩)

theorem low_shift (X : Lottery) (c : ℝ) : (X.shift c).low = X.low + c := by
  apply le_antisymm
  · exact (X.shift c).low_le ((X.hit_push (fun x => x + c) _).mpr
      ⟨X.low, X.low_hit, rfl⟩)
  · obtain ⟨x, hx, he⟩ := (X.hit_push (fun x => x + c) _).mp (X.shift c).low_hit
    linarith only [he, X.low_le hx]

theorem mean_shift (X : Lottery) (c : ℝ) : (X.shift c).mean = X.mean + c := by
  exact (X.ev_add id (fun _ => c)).trans
    (congrArg (fun r => X.mean + r) (X.ev_const c))

theorem mean_conv (X Y : Lottery) : (X.conv Y).mean = X.mean + Y.mean := by
  have he (x : ℝ) : Y.ev (fun y => x + y) = x + Y.mean :=
    (Y.ev_add (fun _ => x) id).trans
      (congrArg (fun r => r + Y.mean) (Y.ev_const x))
  change X.ev (fun x => Y.ev (fun y => x + y)) = X.mean + Y.mean
  simp only [he]
  exact X.mean_shift Y.mean

def mgf (X : Lottery) (t : ℝ) : ℝ := X.ev (fun x => Real.exp (t * x))

/-- The finite-parameter entropic evaluation, explicitly including zero. -/
def kReal (X : Lottery) (t : ℝ) : ℝ :=
  if t = 0 then X.mean else Real.log (X.mgf t) / t

theorem mgf_pos (X : Lottery) (t : ℝ) : 0 < X.mgf t := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  unfold mgf
  rw [h.formula]
  exact Finset.sum_pos (fun a ha => mul_pos (h.pos a ha) (Real.exp_pos _)) h.live

theorem mgf_conv (X Y : Lottery) (t : ℝ) :
    (X.conv Y).mgf t = X.mgf t * Y.mgf t := by
  change X.ev (fun x => Y.ev (fun y => Real.exp (t * (x + y)))) =
    X.ev (fun x => Real.exp (t * x)) * Y.ev (fun y => Real.exp (t * y))
  simp only [mul_add, Real.exp_add, Y.ev_const_mul, X.ev_mul_const]

theorem mgf_shift (X : Lottery) (t c : ℝ) :
    (X.shift c).mgf t = X.mgf t * Real.exp (t * c) := by
  change X.ev (fun x => Real.exp (t * (x + c))) =
    X.ev (fun x => Real.exp (t * x)) * Real.exp (t * c)
  simp only [mul_add, Real.exp_add, X.ev_mul_const]

theorem kReal_conv (X Y : Lottery) (t : ℝ) :
    (X.conv Y).kReal t = X.kReal t + Y.kReal t := by
  by_cases ht : t = 0
  · simp only [kReal, ite_eq_left ht, mean_conv]
  · simp only [kReal, ite_eq_right ht, mgf_conv,
      Real.log_mul (X.mgf_pos t).ne' (Y.mgf_pos t).ne', add_div]

theorem kReal_shift (X : Lottery) (t c : ℝ) :
    (X.shift c).kReal t = X.kReal t + c := by
  by_cases ht : t = 0
  · simp only [kReal, ite_eq_left ht, mean_shift]
  · have hc : t * c / t = c := (div_eq_iff ht).mpr (mul_comm t c)
    simp only [kReal, ite_eq_right ht, mgf_shift,
      Real.log_mul (X.mgf_pos t).ne' (Real.exp_pos (t * c)).ne',
      Real.log_exp, add_div, hc]

/-- The law of a sum of independent copies. Zero copies give a constant
zero lottery. Only positive numbers of copies are used for observations. -/
def copies (X : Lottery) : ℕ → Lottery
  | 0 => X.push (fun _ => 0)
  | n + 1 => (copies X n).conv X

theorem copies_one (X : Lottery) : X.copies 1 = X := by
  apply ext
  intro f
  change X.ev (fun _ => X.ev (fun y => f (0 + y))) = X.ev f
  rw [X.ev_const]
  simp only [zero_add]

theorem mgf_copies (X : Lottery) (n : ℕ) (t : ℝ) :
    (X.copies n).mgf t = X.mgf t ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change X.ev (fun _ => Real.exp (t * 0)) = 1
    rw [X.ev_const, mul_zero, Real.exp_zero]
  | succ n ih => rw [copies, mgf_conv, ih, pow_succ]

theorem mean_copies (X : Lottery) (n : ℕ) :
    (X.copies n).mean = (n : ℝ) * X.mean := by
  induction n with
  | zero =>
    change X.ev (fun _ => 0) = ((0 : ℕ) : ℝ) * X.mean
    rw [X.ev_const, Nat.cast_zero, zero_mul]
  | succ n ih => rw [copies, mean_conv, ih, Nat.cast_succ, add_mul, one_mul]

end Lottery

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Mixed

variable {G H : Game I}

/-- Remove precisely the zero-mass pure profiles from a realization.
The deviation itself need not have positive choice probability. -/
theorem law_rep (p : Mixed G) (i : I) (a : G.A i) :
    Represents (Finset.univ.filter (fun x : G.Pure => 0 < p.mass x))
      p.mass (G.outcome i a) (p.law i a) := by
  let s : Finset G.Pure := Finset.univ.filter (fun x => 0 < p.mass x)
  have hs : s ⊆ Finset.univ := Finset.subset_univ _
  have hz (x : G.Pure) (_ : x ∈ Finset.univ) (hn : x ∉ s) : p.mass x = 0 := by
    apply le_antisymm _ (p.mass_nonneg x)
    exact le_of_not_gt (fun hx => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
  constructor
  · obtain ⟨x, hx⟩ := p.exists_mass_pos
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · calc
      _ = ∑ x : G.Pure, p.mass x := Finset.sum_subset hs hz
      _ = 1 := p.mass_total
  · intro f
    unfold law
    symm
    refine Finset.sum_subset hs ?_
    intro x hx hn
    rw [hz x hx hn, zero_mul]

def draw (p : Mixed G) (i : I) (a : G.A i) : Lottery where
  ev := p.law i a
  rep := ⟨G.Pure, Finset.univ.filter (fun x => 0 < p.mass x),
    p.mass, G.outcome i a, p.law_rep i a⟩

theorem draw_hit (p : Mixed G) (i : I) (a : G.A i) (z : ℝ) :
    (p.draw i a).Hit z ↔ ∃ x : G.Pure, 0 < p.mass x ∧ G.outcome i a x = z := by
  refine ((p.law_rep i a).hit_iff z).trans ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem draw_mean (p : Mixed G) (i : I) (a : G.A i) :
    (p.draw i a).mean = p.expected i a := rfl

theorem draw_dominates (p : Mixed G) (i : I) (a b : G.A i) :
    (p.draw i a).Dominates (p.draw i b) ↔ p.StrictFOSD i a b := Iff.rfl

theorem draw_rename (p : Mixed G) (σ : Equiv.Perm I) (i : I) (a : G.A (σ i)) :
    (p.rename σ).draw i a = p.draw (σ i) a := by
  exact Lottery.ext (fun f => p.law_rename σ i a f)

theorem draw_tensor (p : Mixed G) (q : Mixed H) (i : I) (a : G.A i) (b : H.A i) :
    (p.tensor q).draw i (a, b) = (p.draw i a).conv (q.draw i b) := by
  apply Lottery.ext
  intro f
  change (p.tensor q).law i (a, b) f =
    p.law i a (fun x => q.law i b (fun y => f (x + y)))
  rw [law_tensor]
  unfold law
  simp only [Finset.mul_sum, mul_assoc]

theorem draw_bits [Nontrivial I] (p : Mixed (Game.bits I)) (i : I) :
    p.draw i true = (p.draw i false).shift 1 := by
  apply Lottery.ext
  intro f
  change p.law i true f = p.law i false (fun x => f (x + 1))
  simp only [law, Game.bit_outcome]

end Mixed

namespace Correspondence

variable {D : Domain I}

/-- An actual lottery comparison at a named player in a selected profile. -/
def RiskAt (S : Correspondence D) (i : I) (X Y : Lottery) (r s : ℝ) : Prop :=
  ∃ (G : Game I) (g : D.mem G) (p : Mixed G) (a b : G.A i),
    p ∈ S.select G g ∧ p.draw i a = X ∧ p.draw i b = Y ∧
    p.prob i a = r ∧ p.prob i b = s

namespace RiskAt

variable {S : Correspondence D} {i j : I} {X Y U V : Lottery} {r s u v : ℝ}

theorem transport (h : S.RiskAt j X Y r s) (A : S.Anonymous) (i : I) :
    S.RiskAt i X Y r s := by
  obtain ⟨G, g, p, a, b, hp, ha, hb, hr, hs⟩ := h
  obtain ⟨σ, he⟩ : ∃ σ : Equiv.Perm I, σ i = j :=
    ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩
  subst j
  exact ⟨G.rename σ, D.permute g σ, p.rename σ, a, b,
    (A G g σ p).mp hp, (p.draw_rename σ i a).trans ha,
    (p.draw_rename σ i b).trans hb, hr, hs⟩

theorem swap (h : S.RiskAt i X Y r s) : S.RiskAt i Y X s r := by
  obtain ⟨G, g, p, a, b, hp, ha, hb, hr, hs⟩ := h
  exact ⟨G, g, p, b, a, hp, hb, ha, hs, hr⟩

theorem pair (h : S.RiskAt i X Y r s) (k : S.RiskAt i U V u v)
    (B : S.Brackets) : S.RiskAt i (X.conv U) (Y.conv V) (r * u) (s * v) := by
  obtain ⟨G, g, p, a, b, hp, ha, hb, hr, hs⟩ := h
  obtain ⟨H, m, q, c, d, hq, hc, hd, hu, hv⟩ := k
  exact ⟨G.combine H, D.paired g m, p.tensor q, (a, c), (b, d),
    B G H g m p q hp hq,
    (p.draw_tensor q i a c).trans (congrArg₂ Lottery.conv ha hc),
    (p.draw_tensor q i b d).trans (congrArg₂ Lottery.conv hb hd),
    congrArg₂ (fun x y : ℝ => x * y) hr hu,
    congrArg₂ (fun x y : ℝ => x * y) hs hv⟩

theorem nonneg (h : S.RiskAt i X Y r s) : 0 ≤ r := by
  obtain ⟨G, g, p, a, b, _, _, _, hr, _⟩ := h
  rw [← hr]
  exact p.nonneg i a

theorem mono (h : S.RiskAt i X Y r s) (M : S.LotteryMonotone)
    (hd : X.Dominates Y) : s ≤ r := by
  obtain ⟨G, g, p, a, b, hp, ha, hb, hr, hs⟩ := h
  rw [← ha, ← hb] at hd
  rw [← hr, ← hs]
  exact M G g p hp i a b ((p.draw_dominates i a b).mp hd)

/-- Every positive repetition count is economically realized by bracketing.
No empty product game is required. -/
theorem copies (h : S.RiskAt i X Y r s) (B : S.Brackets) (n : ℕ) :
    S.RiskAt i (X.copies (n + 1)) (Y.copies (n + 1)) (r ^ (n + 1)) (s ^ (n + 1)) := by
  induction n with
  | zero => simpa only [Nat.zero_add, Lottery.copies_one, pow_one] using h
  | succ n ih =>
    change S.RiskAt i ((X.copies (n + 1)).conv X) ((Y.copies (n + 1)).conv Y)
      (r ^ (n + 1 + 1)) (s ^ (n + 1 + 1))
    rw [pow_succ r (n + 1), pow_succ s (n + 1)]
    exact ih.pair h B

/-- Dominance of any positive repetition suffices for the probability
ordering in the original observation. This does not postulate that such
a repetition exists for a given pair of lotteries. -/
theorem order_of_repetition (h : S.RiskAt i X Y r s) (B : S.Brackets)
    (M : S.LotteryMonotone)
    (hd : ∃ n : ℕ, (X.copies (n + 1)).Dominates (Y.copies (n + 1))) : s ≤ r := by
  obtain ⟨n, hn⟩ := hd
  have hp := (h.copies B n).mono M hn
  apply le_of_not_gt
  intro hrs
  exact (not_le_of_gt (pow_lt_pow_left₀ hrs h.nonneg (Nat.succ_ne_zero n))) hp

end RiskAt

/-- Calibration for lottery monotonicity uses a genuine selected profile,
with its actual opposing randomizations retained in the baseline law. -/
theorem risk_bit [Nontrivial I] (S : Correspondence D)
    (g : D.mem (Game.bits I)) (M : S.LotteryMonotone) (i : I) :
    ∃ (Z : Lottery) (r s : ℝ), S.RiskAt i (Z.shift 1) Z r s ∧
      0 ≤ s ∧ s ≤ r ∧ r + s = 1 := by
  obtain ⟨p, hp⟩ := S.inhabited _ g
  refine ⟨p.draw i false, p.prob i true, p.prob i false,
    ⟨Game.bits I, g, p, true, false, hp, p.draw_bits i, rfl, rfl, rfl⟩,
    p.nonneg i false, M _ g p hp i true false (p.bit_strictFOSD i), ?_⟩
  let f : Bool → ℝ := p.prob i
  have ht : (∑ b : Bool, f b) = 1 := p.total i
  rw [Fintype.sum_bool] at ht
  change f true + f false = 1
  linarith only [ht]

end Correspondence
end
end FE073



namespace FE073
noncomputable section
namespace Lottery

open Filter

/-! Exponential tilting and concentration for finite lotteries. All
probabilities are computed using the original finite-law expectations. -/

theorem ev_div_const (X : Lottery) (f : ℝ → ℝ) (c : ℝ) :
    X.ev (fun x => f x / c) = X.ev f / c := by
  simp only [div_eq_mul_inv, ev_mul_const]

theorem ev_center (X : Lottery) : X.ev (fun x => x - X.mean) = 0 := by
  have h := X.ev_sub id (fun _ => X.mean)
  rw [X.ev_const] at h
  exact h.trans (sub_self X.mean)

theorem ev_nonneg (X : Lottery) (f : ℝ → ℝ)
    (h : ∀ x, X.Hit x → 0 ≤ f x) : 0 ≤ X.ev f := by
  exact (X.ev_const 0).symm.le.trans (X.ev_mono h)

theorem high_copies (X : Lottery) (n : ℕ) :
    (X.copies n).high = (n : ℝ) * X.high := by
  induction n with
  | zero =>
    obtain ⟨x, _, hx⟩ := (X.hit_push (fun _ => (0 : ℝ)) _).mp (X.copies 0).high_hit
    rw [Nat.cast_zero, zero_mul]
    exact hx.symm
  | succ n ih =>
    rw [copies, high_conv, ih, Nat.cast_succ, add_mul, one_mul]

theorem mean_reflect (X : Lottery) : X.reflect.mean = -X.mean := by
  change X.ev (fun x => -x) = -X.ev id
  simpa only [neg_one_mul, id] using X.ev_const_mul (-1) id

theorem mgf_reflect (X : Lottery) (t : ℝ) :
    X.reflect.mgf t = X.mgf (-t) := by
  change X.ev (fun x => Real.exp (t * -x)) = X.ev (fun x => Real.exp (-t * x))
  simp only [mul_neg, neg_mul]

theorem kReal_reflect (X : Lottery) (t : ℝ) :
    X.reflect.kReal t = -X.kReal (-t) := by
  by_cases ht : t = 0
  · subst t
    simp only [kReal, neg_zero, ite_true, mean_reflect]
  · simp only [kReal, ite_eq_right ht, ite_eq_right (neg_ne_zero.mpr ht),
      mgf_reflect, div_neg, neg_neg]

theorem reflect_conv (X Y : Lottery) :
    (X.conv Y).reflect = X.reflect.conv Y.reflect := by
  apply ext
  intro f
  change X.ev (fun x => Y.ev (fun y => f (-(x + y)))) =
    X.ev (fun x => Y.ev (fun y => f (-x + -y)))
  simp only [neg_add]

theorem reflect_copies (X : Lottery) (n : ℕ) :
    X.reflect.copies n = (X.copies n).reflect := by
  induction n with
  | zero =>
    apply ext
    intro f
    change X.ev (fun _ => f 0) = X.ev (fun _ => f (-0))
    rw [neg_zero]
  | succ n ih => rw [copies, copies, ih, reflect_conv]

/-- The strict upper tail is useful for controlling atoms when reflecting
an inequality at the threshold. -/
def openTail (X : Lottery) (s : ℝ) : ℝ :=
  X.ev (fun x => if s < x then 1 else 0)

theorem openTail_nonneg (X : Lottery) (s : ℝ) : 0 ≤ X.openTail s := by
  unfold openTail
  apply X.ev_nonneg
  intro x _
  split <;> simp

theorem openTail_le_tail (X : Lottery) (s : ℝ) : X.openTail s ≤ X.tail s := by
  unfold openTail tail
  apply X.ev_mono
  intro x _
  by_cases hs : s < x
  · simp only [ite_eq_left hs, ite_eq_left hs.le, le_refl]
  · rw [ite_eq_right hs]
    split <;> simp

theorem tail_reflect (X : Lottery) (s : ℝ) :
    X.reflect.tail (-s) = 1 - X.openTail s := by
  have he : (fun x : ℝ => if -s ≤ -x then (1 : ℝ) else 0) =
      (fun x => 1 - (if s < x then 1 else 0)) := by
    funext x
    simp only [neg_le_neg_iff]
    by_cases h : s < x
    · simp [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  change X.ev (fun x => if -s ≤ -x then 1 else 0) =
    1 - X.ev (fun x => if s < x then 1 else 0)
  rw [he, X.ev_sub, X.ev_const]

theorem openTail_reflect (X : Lottery) (s : ℝ) :
    X.reflect.openTail (-s) = 1 - X.tail s := by
  have he : (fun x : ℝ => if -s < -x then (1 : ℝ) else 0) =
      (fun x => 1 - (if s ≤ x then 1 else 0)) := by
    funext x
    simp only [neg_lt_neg_iff]
    by_cases h : s ≤ x
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  change X.ev (fun x => if -s < -x then 1 else 0) =
    1 - X.ev (fun x => if s ≤ x then 1 else 0)
  rw [he, X.ev_sub, X.ev_const]

theorem tail_zero_of_high_lt (X : Lottery) {s : ℝ} (hs : X.high < s) :
    X.tail s = 0 := by
  obtain ⟨A, u, w, v, h⟩ := X.rep
  unfold tail
  rw [h.formula]
  refine Finset.sum_eq_zero ?_
  intro a ha
  have hx : X.Hit (v a) := (h.hit_iff _).mpr ⟨a, ha, rfl⟩
  have hlt := lt_of_le_of_lt (X.le_high hx) hs
  rw [ite_eq_right (not_le_of_gt hlt), mul_zero]

theorem tail_high_pos (X : Lottery) : 0 < X.tail X.high := by
  refine lt_of_lt_of_le X.high_hit ?_
  unfold tail
  apply X.ev_mono
  intro x _
  by_cases h : x = X.high
  · subst x
    simp
  · rw [ite_eq_right h]
    split <;> simp

/-- Variance is defined directly on the payoff law. -/
def variance (X : Lottery) : ℝ := X.ev (fun x => (x - X.mean) ^ 2)

theorem variance_conv (X Y : Lottery) :
    (X.conv Y).variance = X.variance + Y.variance := by
  have inner (x : ℝ) : Y.ev (fun y => (x + y - (X.mean + Y.mean)) ^ 2) =
      (x - X.mean) ^ 2 + Y.variance := by
    have he : (fun y => (x + y - (X.mean + Y.mean)) ^ 2) =
        (fun y => ((x - X.mean) ^ 2 + (2 * (x - X.mean)) * (y - Y.mean)) +
          (y - Y.mean) ^ 2) := by
      funext y
      ring
    rw [he, Y.ev_add, Y.ev_add, Y.ev_const, Y.ev_const_mul,
      Y.ev_center, mul_zero, add_zero]
    rfl
  rw [variance, mean_conv]
  change X.ev (fun x => Y.ev (fun y => (x + y - (X.mean + Y.mean)) ^ 2)) =
    X.variance + Y.variance
  simp only [inner, X.ev_add, X.ev_const]
  rfl

theorem variance_copies (X : Lottery) (n : ℕ) :
    (X.copies n).variance = (n : ℝ) * X.variance := by
  induction n with
  | zero =>
    rw [variance, mean_copies, Nat.cast_zero, zero_mul, zero_mul]
    change X.ev (fun _ => ((0 : ℝ) - 0) ^ 2) = 0
    rw [X.ev_const]
    ring
  | succ n ih =>
    rw [copies, variance_conv, ih, Nat.cast_succ, add_mul, one_mul]

theorem variance_bound (X : Lottery) {l h : ℝ}
    (hb : ∀ x, X.Hit x → l ≤ x ∧ x ≤ h) : X.variance ≤ (h - l) ^ 2 := by
  have hl : l ≤ X.mean := by
    calc
      l = X.ev (fun _ => l) := (X.ev_const l).symm
      _ ≤ X.ev id := X.ev_mono (fun x hx => (hb x hx).1)
  have hh : X.mean ≤ h := by
    calc
      X.ev id ≤ X.ev (fun _ => h) := X.ev_mono (fun x hx => (hb x hx).2)
      _ = h := X.ev_const h
  calc
    X.variance ≤ X.ev (fun _ => (h - l) ^ 2) := by
      unfold variance
      apply X.ev_mono
      intro x hx
      obtain ⟨h₁, h₂⟩ := hb x hx
      have ha : |x - X.mean| ≤ h - l := abs_le.mpr
        ⟨by linarith only [h₁, hh], by linarith only [h₂, hl]⟩
      exact sq_le_sq.mpr (ha.trans (le_abs_self _))
    _ = _ := X.ev_const _

/-- A finite-law Chebyshev bound. The test function need only dominate
one inside the open concentration interval and zero everywhere else. -/
theorem half_mass (X : Lottery) (n : ℕ) {e : ℝ}
    (hn : 0 < (n : ℝ)) (he : 0 < e)
    (hv : 2 * X.variance ≤ (n : ℝ) * e ^ 2)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, |x - (n : ℝ) * X.mean| < (n : ℝ) * e → 1 ≤ f x) :
    1 / 2 ≤ (X.copies n).ev f := by
  let R := (n : ℝ) * e
  have hR : 0 < R := mul_pos hn he
  have hbound : (X.copies n).ev (fun x => (1 - f x) * R ^ 2) ≤
      (X.copies n).variance := by
    unfold variance
    rw [mean_copies]
    apply ev_mono
    intro x _
    by_cases hx : |x - (n : ℝ) * X.mean| < R
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg x hx))
        (sq_nonneg R)).trans (sq_nonneg _)
    · have hs : R ^ 2 ≤ (x - (n : ℝ) * X.mean) ^ 2 := by
        apply sq_le_sq.mpr
        rw [abs_of_pos hR]
        exact le_of_not_gt hx
      exact (mul_le_of_le_one_left (sq_nonneg R) (sub_le_self 1 (hf x))).trans hs
  rw [ev_mul_const, ev_sub, ev_const, variance_copies] at hbound
  have hc : (n : ℝ) * X.variance ≤ (1 / 2 : ℝ) * R ^ 2 := by
    dsimp only [R]
    linarith only [mul_le_mul_of_nonneg_left hv hn.le]
  have h := le_of_mul_le_mul_right (hbound.trans hc) (pow_pos hR 2)
  linarith only [h]

/-- Exponentially tilted law on the original finite realization. -/
def tilt (X : Lottery) (t : ℝ) : Lottery where
  ev f := X.ev (fun x => Real.exp (t * x) * f x) / X.mgf t
  rep := by
    obtain ⟨A, s, w, v, h⟩ := X.rep
    refine ⟨A, s, fun a => w a * Real.exp (t * v a) / X.mgf t, v,
      h.live, ?_, ?_, ?_⟩
    · intro a ha
      exact div_pos (mul_pos (h.pos a ha) (Real.exp_pos _)) (X.mgf_pos t)
    · have he : (∑ a ∈ s, w a * Real.exp (t * v a)) = X.mgf t :=
        (h.formula (fun x => Real.exp (t * x))).symm
      simp only [div_eq_mul_inv, ← Finset.sum_mul, he]
      exact mul_inv_cancel₀ (X.mgf_pos t).ne'
    · intro f
      rw [h.formula]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by ring)

theorem hit_of_tilt_hit (X : Lottery) (t : ℝ) {z : ℝ}
    (hz : (X.tilt t).Hit z) : X.Hit z := by
  let f : ℝ → ℝ := fun y => if y = z then 1 else 0
  change 0 < X.ev (fun y => Real.exp (t * y) * f y) / X.mgf t at hz
  have he : (fun y => Real.exp (t * y) * f y) =
      (fun y => Real.exp (t * z) * f y) := by
    funext y
    by_cases h : y = z
    · subst y
      rfl
    · simp [f, h]
  rw [he, X.ev_const_mul] at hz
  have hp := (lt_div_iff₀ (X.mgf_pos t)).mp hz
  rw [zero_mul] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

theorem variance_tilt_le (X : Lottery) (t : ℝ) :
    (X.tilt t).variance ≤ (X.high - X.low) ^ 2 := by
  apply variance_bound
  intro x hx
  have h := X.hit_of_tilt_hit t hx
  exact ⟨X.low_le h, X.le_high h⟩

theorem tilt_conv (X Y : Lottery) (t : ℝ) :
    (X.conv Y).tilt t = (X.tilt t).conv (Y.tilt t) := by
  apply ext
  intro f
  have inner (x : ℝ) :
      Y.ev (fun y => Real.exp (t * (x + y)) * f (x + y)) =
      Real.exp (t * x) * Y.ev (fun y => Real.exp (t * y) * f (x + y)) := by
    simp only [mul_add, Real.exp_add, mul_assoc, Y.ev_const_mul]
  change X.ev (fun x => Y.ev (fun y => Real.exp (t * (x + y)) * f (x + y))) /
      (X.conv Y).mgf t =
    X.ev (fun x => Real.exp (t * x) *
      (Y.ev (fun y => Real.exp (t * y) * f (x + y)) / Y.mgf t)) / X.mgf t
  rw [mgf_conv]
  simp only [inner, ← mul_div_assoc, X.ev_div_const]
  symm
  apply (eq_div_iff (mul_pos (X.mgf_pos t) (Y.mgf_pos t)).ne').mpr
  rw [← mul_assoc _ (X.mgf t) (Y.mgf t), div_mul_cancel₀ _ (X.mgf_pos t).ne',
    div_mul_cancel₀ _ (Y.mgf_pos t).ne']

theorem tilt_copies (X : Lottery) (t : ℝ) (n : ℕ) :
    (X.copies n).tilt t = (X.tilt t).copies n := by
  induction n with
  | zero =>
    apply ext
    intro f
    change X.ev (fun _ => Real.exp (t * 0) * f 0) / (X.copies 0).mgf t =
      (X.tilt t).ev (fun _ => f 0)
    rw [X.ev_const, mgf_copies, pow_zero, mul_zero, Real.exp_zero,
      one_mul, div_one, ev_const]
  | succ n ih => rw [copies, tilt_conv, ih, copies]

theorem continuous_ev (X : Lottery) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x, Continuous (fun t => f t x)) :
    Continuous (fun t => X.ev (f t)) := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  simp only [h.formula]
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul (hf (v a)))

theorem continuous_mgf (X : Lottery) : Continuous X.mgf := by
  apply X.continuous_ev (fun t x => Real.exp (t * x))
  intro x
  exact Real.continuous_exp.comp (continuous_id.mul continuous_const)

theorem continuous_tilt_mean (X : Lottery) :
    Continuous (fun t => (X.tilt t).mean) := by
  have h : Continuous (fun t => X.ev (fun x => Real.exp (t * x) * x)) := by
    apply X.continuous_ev (fun t x => Real.exp (t * x) * x)
    intro x
    exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      continuous_const
  exact h.div X.continuous_mgf (fun t => (X.mgf_pos t).ne')

theorem tilt_mean_zero (X : Lottery) : (X.tilt 0).mean = X.mean := by
  change X.ev (fun x => Real.exp (0 * x) * x) / X.mgf 0 = X.ev (fun x => x)
  simp only [mgf, zero_mul, Real.exp_zero, one_mul, X.ev_const, div_one]

/-- Every target below the support maximum is eventually exceeded by some
tilt above any prescribed lower bound. The top atom gives an explicit
linear lower bound on the centered, unnormalized tilted expectation. -/
theorem tilt_above (X : Lottery) (r c : ℝ) (hc : c < X.high) :
    ∃ t : ℝ, r ≤ t ∧ c ≤ (X.tilt t).mean := by
  let a := X.high - c
  let f : ℝ → ℝ := fun x => if x = X.high then 1 else 0
  have ha : 0 < a := sub_pos.mpr hc
  have hp : 0 < X.ev f := X.high_hit
  have hd := mul_pos (pow_pos ha 2) hp
  let t := max r (max 0 ((c - X.mean) / (a ^ 2 * X.ev f)))
  have hr : r ≤ t := le_max_left _ _
  have ht : 0 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hbig : c - X.mean ≤ t * (a ^ 2 * X.ev f) := by
    apply (div_le_iff₀ hd).mp
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hpt (x : ℝ) : (x - c) + (t * a ^ 2) * f x ≤
      Real.exp (t * (x - c)) * (x - c) := by
    by_cases hx : x = X.high
    · subst x
      have hf : f X.high = 1 := ite_eq_left rfl
      rw [hf, mul_one]
      change a + t * a ^ 2 ≤ Real.exp (t * a) * a
      calc
        _ = (t * a + 1) * a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) ha.le
    · have hf : f x = 0 := ite_eq_right hx
      rw [hf, mul_zero, add_zero]
      rcases le_total 0 (x - c) with h | h
      · have he := Real.exp_le_exp.mpr (mul_nonneg ht h)
        rw [Real.exp_zero] at he
        simpa only [one_mul] using mul_le_mul_of_nonneg_right he h
      · have he := Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht h)
        rw [Real.exp_zero] at he
        simpa only [one_mul] using mul_le_mul_of_nonpos_right he h
  have hmean : X.ev (fun x => x - c) = X.mean - c := by
    exact (X.ev_sub id (fun _ => c)).trans
      (congrArg (fun b => X.mean - b) (X.ev_const c))
  have hcenter : 0 ≤ X.ev (fun x => Real.exp (t * (x - c)) * (x - c)) := by
    calc
      0 ≤ X.ev (fun x => (x - c) + (t * a ^ 2) * f x) := by
        rw [X.ev_add, hmean, X.ev_const_mul]
        linarith only [hbig]
      _ ≤ _ := X.ev_mono (fun x _ => hpt x)
  have hnum : 0 ≤ X.ev (fun x => Real.exp (t * x) * x) - X.mgf t * c := by
    calc
      0 ≤ Real.exp (t * c) *
          X.ev (fun x => Real.exp (t * (x - c)) * (x - c)) :=
        mul_nonneg (Real.exp_pos _).le hcenter
      _ = X.ev (fun x => Real.exp (t * x) * (x - c)) := by
        rw [← X.ev_const_mul]
        apply congrArg X.ev
        funext x
        rw [← mul_assoc, ← Real.exp_add, show t * c + t * (x - c) = t * x by ring]
      _ = _ := by
        unfold mgf
        simp only [mul_sub, X.ev_sub, X.ev_mul_const]
  refine ⟨t, hr, ?_⟩
  change c ≤ X.ev (fun x => Real.exp (t * x) * x) / X.mgf t
  apply (le_div_iff₀ (X.mgf_pos t)).mpr
  rw [mul_comm]
  exact sub_nonneg.mp hnum

theorem tilt_reaches (X : Lottery) {r c : ℝ}
    (hr : (X.tilt r).mean ≤ c) (hc : c < X.high) :
    ∃ t : ℝ, r ≤ t ∧ (X.tilt t).mean = c := by
  obtain ⟨u, hu, hcu⟩ := X.tilt_above r c hc
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu
    X.continuous_tilt_mean.continuousOn (show c ∈
      Set.Icc (X.tilt r).mean (X.tilt u).mean from ⟨hr, hcu⟩)
  exact ⟨t, ht.1, he⟩

/-- The lower bound on tilt is uniform over all target means separated
from the untilted mean by at least e. This includes the degenerate case. -/
theorem uniform_tilt (X : Lottery) {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, X.mean + e ≤ c → c < X.high →
      ∃ t : ℝ, r ≤ t ∧ (X.tilt t).mean = c := by
  by_cases h : X.mean + e < X.high
  · have h0 : (X.tilt 0).mean ≤ X.mean + e := by
      rw [tilt_mean_zero]
      linarith only [he]
    obtain ⟨r, hr, hm⟩ := X.tilt_reaches h0 h
    have hp : 0 < r := by
      rcases hr.eq_or_lt with hz | hp
      · rw [← hz, tilt_mean_zero] at hm
        linarith only [he, hm]
      · exact hp
    refine ⟨r, hp, ?_⟩
    intro c hmc hc
    exact X.tilt_reaches (hm.le.trans hmc) hc
  · refine ⟨1, zero_lt_one, ?_⟩
    intro c hmc hc
    exact (h (lt_of_le_of_lt hmc hc)).elim

/-- Markov's exponential upper bound on a closed upper tail. -/
theorem exp_tail_bound (X : Lottery) (s t : ℝ) (ht : 0 ≤ t) :
    Real.exp (t * s) * X.tail s ≤ X.mgf t := by
  unfold tail mgf
  rw [← X.ev_const_mul]
  apply X.ev_mono
  intro x _
  by_cases h : s ≤ x
  · rw [ite_eq_left h, mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
  · rw [ite_eq_right h, mul_zero]
    exact (Real.exp_pos _).le

/-- Undoing a tilt on an interval of probability at least one half gives
a lower bound on the original open upper tail. -/
theorem tilted_tail_bound (X : Lottery) (n : ℕ) {s t e : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 0 < t) (he : 0 < e)
    (hm : (X.tilt t).mean = s + 2 * e)
    (hv : 2 * (X.high - X.low) ^ 2 ≤ (n : ℝ) * e ^ 2) :
    (X.copies n).mgf t ≤
      (2 * Real.exp (t * ((n : ℝ) * (s + 3 * e)))) *
        (X.copies n).openTail ((n : ℝ) * s) := by
  let U := (n : ℝ) * s
  let V := (n : ℝ) * (s + 3 * e)
  let f : ℝ → ℝ := fun x => if U < x ∧ x < V then 1 else 0
  have hvar : 2 * (X.tilt t).variance ≤ (n : ℝ) * e ^ 2 := by
    linarith only [X.variance_tilt_le t, hv]
  have hhalf : 1 / 2 ≤ ((X.copies n).tilt t).ev f := by
    rw [tilt_copies]
    refine (X.tilt t).half_mass n hn he hvar f ?_ ?_
    · intro x
      unfold f
      split <;> simp
    · intro x hx
      rw [hm] at hx
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hx
      have hl : U < x := by
        dsimp only [U]
        linarith only [h₁, mul_pos hn he]
      have hu : x < V := by
        dsimp only [V]
        linarith only [h₂]
      simp only [f, ite_eq_left (And.intro hl hu), le_refl]
  change 1 / 2 ≤ (X.copies n).ev (fun x => Real.exp (t * x) * f x) /
    (X.copies n).mgf t at hhalf
  have hlow := (le_div_iff₀ ((X.copies n).mgf_pos t)).mp hhalf
  have hupp : (X.copies n).ev (fun x => Real.exp (t * x) * f x) ≤
      Real.exp (t * V) * (X.copies n).openTail U := by
    unfold openTail
    rw [← ev_const_mul]
    apply ev_mono
    intro x _
    by_cases hx : U < x ∧ x < V
    · simp only [f, ite_eq_left hx, ite_eq_left hx.1, mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le ht.le)
    · simp only [f, ite_eq_right hx, mul_zero]
      apply mul_nonneg (Real.exp_pos _).le
      split <;> simp
  change (X.copies n).mgf t ≤ (2 * Real.exp (t * V)) * (X.copies n).openTail U
  linarith only [hlow, hupp]

/-- A gap of four e in the entropic evaluations pays for the width of
the tilted interval and the factor two in the concentration estimate. -/
theorem mgf_gap_copies (X Y : Lottery) (n : ℕ) {t e : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 0 < t)
    (hbig : 1 ≤ t * ((n : ℝ) * e))
    (hk : Y.kReal t + 4 * e ≤ X.kReal t) :
    (2 * Real.exp (t * ((n : ℝ) * (3 * e)))) * (Y.copies n).mgf t ≤
      (X.copies n).mgf t := by
  simp only [kReal, ite_eq_right ht.ne'] at hk
  have hlog := mul_le_mul_of_nonneg_right hk ht.le
  rw [add_mul, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne'] at hlog
  have htwo : (2 : ℝ) ≤ Real.exp (t * ((n : ℝ) * e)) := by
    linarith only [hbig, Real.add_one_le_exp (t * ((n : ℝ) * e))]
  calc
    _ ≤ (Real.exp (t * ((n : ℝ) * e)) * Real.exp (t * ((n : ℝ) * (3 * e)))) *
        (Y.copies n).mgf t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le)
        ((Y.copies n).mgf_pos t).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_log ((Y.copies n).mgf_pos t),
        ← Real.exp_add, ← Real.exp_log ((X.copies n).mgf_pos t)]
      apply Real.exp_le_exp.mpr
      rw [mgf_copies, mgf_copies, Real.log_pow, Real.log_pow]
      linarith only [mul_le_mul_of_nonneg_left hlog hn.le]

theorem upper_order_tilt (X Y : Lottery) (n : ℕ) {s t e : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 0 < t) (he : 0 < e)
    (hbig : 1 ≤ t * ((n : ℝ) * e))
    (hk : Y.kReal t + 4 * e ≤ X.kReal t)
    (hm : (X.tilt t).mean = s + 2 * e)
    (hv : 2 * (X.high - X.low) ^ 2 ≤ (n : ℝ) * e ^ 2) :
    (Y.copies n).tail ((n : ℝ) * s) ≤ (X.copies n).openTail ((n : ℝ) * s) := by
  let U := (n : ℝ) * s
  let V := (n : ℝ) * (s + 3 * e)
  let W := (n : ℝ) * (3 * e)
  have hfac : t * V = t * W + t * U := by
    dsimp only [V, W, U]
    ring
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two (Real.exp_pos (t * V)))
  calc
    _ = (2 * Real.exp (t * W)) *
        (Real.exp (t * U) * (Y.copies n).tail U) := by
      change (2 * Real.exp (t * V)) * (Y.copies n).tail U = _
      rw [hfac, Real.exp_add]
      ring
    _ ≤ (2 * Real.exp (t * W)) * (Y.copies n).mgf t :=
      mul_le_mul_of_nonneg_left ((Y.copies n).exp_tail_bound U t ht.le)
        (mul_pos zero_lt_two (Real.exp_pos _)).le
    _ ≤ (X.copies n).mgf t := X.mgf_gap_copies Y n hn ht hbig hk
    _ ≤ _ := X.tilted_tail_bound n hn ht he hm hv

/-- The central case uses concentration under the original laws. -/
theorem upper_order_central (X Y : Lottery) (n : ℕ) {s e : ℝ}
    (hn : 0 < (n : ℝ)) (he : 0 < e)
    (hx : s + e ≤ X.mean) (hy : Y.mean + e ≤ s)
    (hvx : 2 * X.variance ≤ (n : ℝ) * e ^ 2)
    (hvy : 2 * Y.variance ≤ (n : ℝ) * e ^ 2) :
    (Y.copies n).tail ((n : ℝ) * s) ≤ (X.copies n).openTail ((n : ℝ) * s) := by
  have hX : 1 / 2 ≤ (X.copies n).openTail ((n : ℝ) * s) := by
    unfold openTail
    apply X.half_mass n hn he hvx
    · intro x
      split <;> simp
    · intro x h
      have hlt : (n : ℝ) * s < x := by
        linarith only [(abs_lt.mp h).1, mul_le_mul_of_nonneg_left hx hn.le]
      simp only [ite_eq_left hlt, le_refl]
  have hY : 1 / 2 ≤ (Y.copies n).ev
      (fun x => 1 - (if (n : ℝ) * s ≤ x then 1 else 0)) := by
    apply Y.half_mass n hn he hvy
    · intro x
      split <;> simp
    · intro x h
      have hlt : x < (n : ℝ) * s := by
        linarith only [(abs_lt.mp h).2, mul_le_mul_of_nonneg_left hy hn.le]
      simp only [ite_eq_right (not_le_of_gt hlt), sub_zero, le_refl]
  rw [ev_sub, ev_const] at hY
  change 1 / 2 ≤ 1 - (Y.copies n).tail ((n : ℝ) * s) at hY
  linarith only [hX, hY]

theorem eventually_scale {d : ℝ} (hd : 0 < d) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * d := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / d)
  apply eventually_atTop.2
  refine ⟨N, ?_⟩
  intro n hn
  exact (div_le_iff₀ hd).mp (hN.le.trans (Nat.cast_le.mpr hn))

/-- A single eventual bound works for every threshold in the upper
region. The constants controlling concentration do not depend on the tilt. -/
theorem eventually_upper_order (X Y : Lottery) {e : ℝ} (he : 0 < e)
    (hh : Y.high + 4 * e ≤ X.high)
    (hk : ∀ t : ℝ, 0 < t → Y.kReal t + 4 * e ≤ X.kReal t) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, Y.mean + e ≤ s →
      (Y.copies n).tail ((n : ℝ) * s) ≤ (X.copies n).openTail ((n : ℝ) * s) := by
  obtain ⟨r, hr, hreach⟩ := X.uniform_tilt he
  have he₂ := pow_pos he 2
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_scale he₂ (2 * X.variance),
    eventually_scale he₂ (2 * Y.variance),
    eventually_scale he₂ (2 * (X.high - X.low) ^ 2),
    eventually_scale (mul_pos hr he) 1] with n hn hvx hvy hv hsize
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  intro s hs
  by_cases htop : Y.high < s
  · have hhigh : (Y.copies n).high < (n : ℝ) * s := by
      rw [high_copies]
      exact mul_lt_mul_of_pos_left htop hn'
    rw [tail_zero_of_high_lt _ hhigh]
    exact openTail_nonneg _ _
  by_cases hcentral : s + e ≤ X.mean
  · exact X.upper_order_central Y n hn' he hcentral hs hvx hvy
  have h₁ : X.mean + e ≤ s + 2 * e := by
    linarith only [lt_of_not_ge hcentral]
  have h₂ : s + 2 * e < X.high := by
    linarith only [le_of_not_gt htop, hh, he]
  obtain ⟨t, ht, hm⟩ := hreach (s + 2 * e) h₁ h₂
  have ht' := lt_of_lt_of_le hr ht
  have hbig : 1 ≤ t * ((n : ℝ) * e) := by
    calc
      1 ≤ (n : ℝ) * (r * e) := hsize
      _ = r * ((n : ℝ) * e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (mul_pos hn' he).le
  exact X.upper_order_tilt Y n hn' ht' he hbig (hk t ht') hm hv

/-- Uniform strict comparison on the full entropic parameter space,
including the two support endpoints and the expectation at zero. -/
def UniformGap (X Y : Lottery) : Prop :=
  ∃ g : ℝ, 0 < g ∧ Y.low + g ≤ X.low ∧ Y.high + g ≤ X.high ∧
    ∀ t : ℝ, Y.kReal t + g ≤ X.kReal t

/-- Independent repetition converts a uniform entropic gap into strict
first-order dominance. Both tails use the same repetition count. -/
theorem eventually_dominates {X Y : Lottery} (h : X.UniformGap Y) :
    ∀ᶠ n : ℕ in atTop, (X.copies n).Dominates (Y.copies n) := by
  obtain ⟨g, hg, hl, hh, hk⟩ := h
  let e := g / 4
  have he : 0 < e := by dsimp only [e]; linarith only [hg]
  have h4 : 4 * e = g := by dsimp only [e]; ring
  have hm : Y.mean + g ≤ X.mean := by
    simpa only [kReal, ite_true] using hk 0
  have hU := X.eventually_upper_order Y he
    (by rw [h4]; exact hh) (by intro t _; rw [h4]; exact hk t)
  have hl' : X.reflect.high + 4 * e ≤ Y.reflect.high := by
    unfold low at hl
    linarith only [hl, h4]
  have hk' (t : ℝ) (_ : 0 < t) :
      X.reflect.kReal t + 4 * e ≤ Y.reflect.kReal t := by
    rw [kReal_reflect, kReal_reflect]
    linarith only [hk (-t), h4]
  have hL := Y.reflect.eventually_upper_order X.reflect he hl' hk'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hU, hL] with n hn hu hd
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro z
    let s := z / (n : ℝ)
    have hz : z = (n : ℝ) * s := by
      dsimp only [s]
      rw [mul_div_cancel₀ _ hn'.ne']
    rw [hz]
    by_cases hs : Y.mean + e ≤ s
    · exact (hu s hs).trans (openTail_le_tail _ _)
    · have hsr : X.reflect.mean + e ≤ -s := by
        rw [mean_reflect]
        linarith only [lt_of_not_ge hs, hm, h4, he]
      have hrev := hd (-s) hsr
      rw [reflect_copies, reflect_copies, mul_neg, tail_reflect,
        openTail_reflect] at hrev
      linarith only [hrev, (X.copies n).openTail_le_tail ((n : ℝ) * s)]
  · have hgt : (Y.copies n).high < (X.copies n).high := by
      rw [high_copies, high_copies]
      exact mul_lt_mul_of_pos_left (by linarith only [hh, hg]) hn'
    refine ⟨(X.copies n).high, ?_⟩
    rw [tail_zero_of_high_lt _ hgt]
    exact tail_high_pos _

end Lottery

namespace Correspondence.RiskAt

variable {I : Type} [Fintype I] [DecidableEq I] {D : Domain I}
    {S : Correspondence D} {i : I} {X Y : Lottery} {r s : ℝ}

/-- The entropic comparison is derived from stochastic monotonicity and
actual repeated product games. No monotonicity in an entropic score is
assumed as an economic primitive. -/
theorem order_of_uniformGap (h : S.RiskAt i X Y r s) (B : S.Brackets)
    (M : S.LotteryMonotone) (hg : X.UniformGap Y) : s ≤ r := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Lottery.eventually_dominates hg)
  exact h.order_of_repetition B M ⟨N, hN (N + 1) (Nat.le_succ N)⟩

end Correspondence.RiskAt
end
end FE073



namespace FE073
noncomputable section

/-! Separation of bounded payoff comparisons. We first construct an
additive order-preserving normalized evaluation. This step uses neither
a topology on the parameter set nor a measure representation theorem. -/

variable {T : Type}

def ScoreBounded (f : T → ℝ) : Prop :=
  ∃ l u : ℝ, ∀ t, l ≤ f t ∧ f t ≤ u

def UniformlyPositive (f : T → ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ f t

namespace ScoreBounded

variable {f g : T → ℝ}

theorem const (c : ℝ) : ScoreBounded (fun _ : T => c) :=
  ⟨c, c, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem add (hf : ScoreBounded f) (hg : ScoreBounded g) :
    ScoreBounded (fun t => f t + g t) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, k⟩ := hg
  exact ⟨a + c, b + d, fun t =>
    ⟨add_le_add (h t).1 (k t).1, add_le_add (h t).2 (k t).2⟩⟩

theorem sub (hf : ScoreBounded f) (hg : ScoreBounded g) :
    ScoreBounded (fun t => f t - g t) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, k⟩ := hg
  exact ⟨a - d, b - c, fun t =>
    ⟨sub_le_sub (h t).1 (k t).2, sub_le_sub (h t).2 (k t).1⟩⟩

end ScoreBounded

/-- The evaluation is constrained only on bounded functions. All payoff
scores in the application are bounded by their actual support extrema. -/
structure ScorePrice (T : Type) where
  eval : (T → ℝ) → ℝ
  on_const : ∀ c : ℝ, eval (fun _ => c) = c
  on_add : ∀ {f g : T → ℝ}, ScoreBounded f → ScoreBounded g →
    eval (fun t => f t + g t) = eval f + eval g
  on_mono : ∀ {f g : T → ℝ}, ScoreBounded f → ScoreBounded g →
    (∀ t, f t ≤ g t) → eval f ≤ eval g

namespace ScorePrice

def point (a : T) : ScorePrice T where
  eval f := f a
  on_const _ := rfl
  on_add := by intro f g _ _; rfl
  on_mono := by intro f g _ _ h; exact h a

theorem on_sub (P : ScorePrice T) {f g : T → ℝ}
    (hf : ScoreBounded f) (hg : ScoreBounded g) :
    P.eval (fun t => f t - g t) = P.eval f - P.eval g := by
  have h := P.on_add (hf.sub hg) hg
  simp only [sub_add_cancel] at h
  exact (eq_sub_iff_add_eq).mpr h.symm

theorem on_neg (P : ScorePrice T) {f : T → ℝ} (hf : ScoreBounded f) :
    P.eval (fun t => -f t) = -P.eval f := by
  simpa only [zero_sub, P.on_const] using P.on_sub (ScoreBounded.const 0) hf

theorem bounds (P : ScorePrice T) {f : T → ℝ} {l u : ℝ}
    (h : ∀ t, l ≤ f t ∧ f t ≤ u) : l ≤ P.eval f ∧ P.eval f ≤ u := by
  have hb : ScoreBounded f := ⟨l, u, h⟩
  have hl := P.on_mono (ScoreBounded.const l) hb (fun t => (h t).1)
  have hu := P.on_mono hb (ScoreBounded.const u) (fun t => (h t).2)
  rw [P.on_const] at hl hu
  exact ⟨hl, hu⟩

end ScorePrice

/-- A set of comparisons which must receive nonpositive evaluation.
Only addition is required, with no closure under real scaling assumed. -/
structure SafeScores (C : Set (T → ℝ)) : Prop where
  zero : (fun _ => 0) ∈ C
  add : ∀ {f g : T → ℝ}, f ∈ C → g ∈ C → (fun t => f t + g t) ∈ C
  avoid : ∀ {f : T → ℝ}, f ∈ C → ¬ UniformlyPositive f

namespace SafeScores

variable {C : Set (T → ℝ)}

def Total (C : Set (T → ℝ)) : Prop :=
  ∀ f : T → ℝ, f ∈ C ∨ (fun t => -f t) ∈ C

theorem multiples (h : SafeScores C) {f : T → ℝ} (hf : f ∈ C) (n : ℕ) :
    (fun t => (n : ℝ) * f t) ∈ C := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul] using h.zero
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul] using h.add ih hf

/-- If an orientation is missing from a maximal set, adjoining it must
produce a uniformly positive comparison with a positive number of copies. -/
theorem obstruction (h : SafeScores C)
    (hm : ∀ E : Set (T → ℝ), SafeScores E → C ⊆ E → E ⊆ C)
    {f : T → ℝ} (hf : f ∉ C) :
    ∃ d ∈ C, ∃ n : ℕ, 0 < (n : ℝ) ∧
      UniformlyPositive (fun t => d t + (n : ℝ) * f t) := by
  let E : Set (T → ℝ) := {g | ∃ d ∈ C, ∃ n : ℕ,
    ∀ t, g t = d t + (n : ℝ) * f t}
  have sub : C ⊆ E := by
    intro d hd
    refine ⟨d, hd, 0, ?_⟩
    intro t
    simp only [Nat.cast_zero, zero_mul, add_zero]
  have mem : f ∈ E := by
    refine ⟨fun _ => 0, h.zero, 1, ?_⟩
    intro t
    simp only [Nat.cast_one, one_mul, zero_add]
  by_contra hn
  have he : SafeScores E := by
    constructor
    · exact sub h.zero
    · rintro g k ⟨d, hd, n, hg⟩ ⟨a, ha, m, hk⟩
      refine ⟨_, h.add hd ha, n + m, ?_⟩
      intro t
      change g t + k t = d t + a t + ((n + m : ℕ) : ℝ) * f t
      rw [hg t, hk t, Nat.cast_add]
      ring
    · rintro g ⟨d, hd, n, hg⟩ ⟨e, he, hp⟩
      have hp' (t : T) : e ≤ d t + (n : ℝ) * f t := by
        rw [← hg t]
        exact hp t
      by_cases hz : (n : ℝ) = 0
      · refine h.avoid hd ⟨e, he, ?_⟩
        intro t
        simpa only [hz, zero_mul, add_zero] using hp' t
      · exact hn ⟨d, hd, n, lt_of_le_of_ne (Nat.cast_nonneg n) (fun h0 => hz h0.symm),
          e, he, hp'⟩
  exact hf (hm E he sub mem)

/-- Integer cross-multiplication eliminates the new comparison if both
orientations were missing. Thus a maximal extension compares every pair. -/
theorem maximal_total (h : SafeScores C)
    (hm : ∀ E : Set (T → ℝ), SafeScores E → C ⊆ E → E ⊆ C) : Total C := by
  intro f
  by_cases hf : f ∈ C
  · exact Or.inl hf
  right
  by_contra hn
  obtain ⟨d, hd, n, hn', e, he, hd'⟩ := h.obstruction hm hf
  obtain ⟨a, ha, m, hm', b, hb, ha'⟩ := h.obstruction hm hn
  refine h.avoid (h.add (h.multiples hd m) (h.multiples ha n))
    ⟨(m : ℝ) * e + (n : ℝ) * b, add_pos (mul_pos hm' he) (mul_pos hn' hb), ?_⟩
  intro t
  linarith only [mul_le_mul_of_nonneg_left (hd' t) hm'.le,
    mul_le_mul_of_nonneg_left (ha' t) hn'.le]

theorem extend (h : SafeScores C) :
    ∃ D : Set (T → ℝ), C ⊆ D ∧ SafeScores D ∧ Total D := by
  let K : Set (Set (T → ℝ)) := {D | SafeScores D}
  have upper : ∀ c ⊆ K, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ D ∈ K, ∀ A ∈ c, A ⊆ D := by
    intro c hc ht hne
    refine ⟨⋃₀ c, ?_, ?_⟩
    · change SafeScores (⋃₀ c)
      constructor
      · obtain ⟨A, hA⟩ := hne
        have hsafe : SafeScores A := hc hA
        exact Set.mem_sUnion.mpr ⟨A, hA, hsafe.zero⟩
      · intro f g hf hg
        obtain ⟨A, hA, ha⟩ := Set.mem_sUnion.mp hf
        obtain ⟨B, hB, hb⟩ := Set.mem_sUnion.mp hg
        have hsa : SafeScores A := hc hA
        have hsb : SafeScores B := hc hB
        by_cases he : A = B
        · subst B
          exact Set.mem_sUnion.mpr ⟨A, hA, hsa.add ha hb⟩
        rcases ht hA hB he with hab | hba
        · exact Set.mem_sUnion.mpr ⟨B, hB, hsb.add (hab ha) hb⟩
        · exact Set.mem_sUnion.mpr ⟨A, hA, hsa.add ha (hba hb)⟩
      · intro f hf
        obtain ⟨A, hA, ha⟩ := Set.mem_sUnion.mp hf
        have hsa : SafeScores A := hc hA
        exact hsa.avoid ha
    · intro A hA f hf
      exact Set.mem_sUnion.mpr ⟨A, hA, hf⟩
  obtain ⟨D, hsub, hmax⟩ := zorn_subset_nonempty K upper C h
  have hd : SafeScores D := hmax.1
  refine ⟨D, hsub, hd, hd.maximal_total ?_⟩
  intro E he hs
  exact hmax.2 he hs

/-- The lower cut consists of constant amounts no better than f. -/
def cut (C : Set (T → ℝ)) (f : T → ℝ) : ℝ :=
  sSup {a : ℝ | (fun t => a - f t) ∈ C}

theorem alternatives (ht : Total C) (f : T → ℝ) (a : ℝ) :
    (fun t => a - f t) ∈ C ∨ (fun t => f t - a) ∈ C := by
  simpa only [neg_sub] using ht (fun t => a - f t)

theorem compare (h : SafeScores C) {f : T → ℝ} {a b : ℝ}
    (ha : (fun t => a - f t) ∈ C) (hb : (fun t => f t - b) ∈ C) : a ≤ b := by
  apply le_of_not_gt
  intro hab
  refine h.avoid (h.add ha hb) ⟨a - b, sub_pos.mpr hab, ?_⟩
  intro t
  linarith

theorem cut_bounds (h : SafeScores C) (ht : Total C) {f : T → ℝ}
    (hf : ScoreBounded f) :
    (∃ a : ℝ, (fun t => a - f t) ∈ C) ∧
    (∃ b : ℝ, (fun t => f t - b) ∈ C) := by
  obtain ⟨l, u, hb⟩ := hf
  constructor
  · refine ⟨l - 1, ?_⟩
    rcases alternatives ht f (l - 1) with ha | ha
    · exact ha
    · exact (h.avoid ha ⟨1, zero_lt_one, fun t => by linarith only [(hb t).1]⟩).elim
  · refine ⟨u + 1, ?_⟩
    rcases alternatives ht f (u + 1) with ha | ha
    · exact (h.avoid ha ⟨1, zero_lt_one, fun t => by linarith only [(hb t).2]⟩).elim
    · exact ha

theorem le_cut (h : SafeScores C) (ht : Total C) {f : T → ℝ}
    (hf : ScoreBounded f) {a : ℝ} (ha : (fun t => a - f t) ∈ C) :
    a ≤ cut C f := by
  obtain ⟨b, hb⟩ := (h.cut_bounds ht hf).2
  unfold cut
  refine le_csSup ?_ ha
  exact ⟨b, fun _ hx => h.compare hx hb⟩

theorem cut_le (h : SafeScores C) (ht : Total C) {f : T → ℝ}
    (hf : ScoreBounded f) {b : ℝ} (hb : (fun t => f t - b) ∈ C) :
    cut C f ≤ b := by
  obtain ⟨a, ha⟩ := (h.cut_bounds ht hf).1
  unfold cut
  refine csSup_le ⟨a, ha⟩ ?_
  intro x hx
  exact h.compare hx hb

theorem below (h : SafeScores C) (ht : Total C) {f : T → ℝ}
    (hf : ScoreBounded f) {a : ℝ} (ha : a < cut C f) :
    (fun t => a - f t) ∈ C := by
  rcases alternatives ht f a with k | k
  · exact k
  · exact ((not_le_of_gt ha) (h.cut_le ht hf k)).elim

theorem above (h : SafeScores C) (ht : Total C) {f : T → ℝ}
    (hf : ScoreBounded f) {a : ℝ} (ha : cut C f < a) :
    (fun t => f t - a) ∈ C := by
  rcases alternatives ht f a with k | k
  · exact ((not_le_of_gt ha) (h.le_cut ht hf k)).elim
  · exact k

theorem cut_const (h : SafeScores C) (ht : Total C) (c : ℝ) :
    cut C (fun _ => c) = c := by
  have hz : (fun _ : T => c - c) ∈ C := by
    simpa only [sub_self] using h.zero
  exact le_antisymm (h.cut_le ht (ScoreBounded.const c) hz)
    (h.le_cut ht (ScoreBounded.const c) hz)

theorem cut_add (h : SafeScores C) (ht : Total C) {f g : T → ℝ}
    (hf : ScoreBounded f) (hg : ScoreBounded g) :
    cut C (fun t => f t + g t) = cut C f + cut C g := by
  have upper (a b : ℝ) (ha : cut C f < a) (hb : cut C g < b) :
      cut C (fun t => f t + g t) ≤ a + b := by
    apply h.cut_le ht (hf.add hg)
    rw [show (fun t => f t + g t - (a + b)) =
      (fun t => (f t - a) + (g t - b)) by funext t; ring]
    exact h.add (h.above ht hf ha) (h.above ht hg hb)
  have lower (a b : ℝ) (ha : a < cut C f) (hb : b < cut C g) :
      a + b ≤ cut C (fun t => f t + g t) := by
    apply h.le_cut ht (hf.add hg)
    rw [show (fun t => a + b - (f t + g t)) =
      (fun t => (a - f t) + (b - g t)) by funext t; ring]
    exact h.add (h.below ht hf ha) (h.below ht hg hb)
  apply le_antisymm
  · apply le_of_not_gt
    intro hh
    let e := (cut C (fun t => f t + g t) - (cut C f + cut C g)) / 3
    have he : 0 < e := by dsimp only [e]; linarith only [hh]
    have hu := upper (cut C f + e) (cut C g + e)
      (by linarith only [he]) (by linarith only [he])
    dsimp only [e] at hu
    linarith only [hu, hh]
  · apply le_of_not_gt
    intro hh
    let e := (cut C f + cut C g - cut C (fun t => f t + g t)) / 3
    have he : 0 < e := by dsimp only [e]; linarith only [hh]
    have hl := lower (cut C f - e) (cut C g - e)
      (by linarith only [he]) (by linarith only [he])
    dsimp only [e] at hl
    linarith only [hl, hh]

theorem cut_mono (h : SafeScores C) (ht : Total C) {f g : T → ℝ}
    (hf : ScoreBounded f) (hg : ScoreBounded g) (hle : ∀ t, f t ≤ g t) :
    cut C f ≤ cut C g := by
  apply le_of_not_gt
  intro hgt
  let e := (cut C f - cut C g) / 3
  have he : 0 < e := by dsimp only [e]; linarith only [hgt]
  have ha : cut C f - e < cut C f := by linarith only [he]
  have hb : cut C g < cut C g + e := by linarith only [he]
  refine h.avoid (h.add (h.below ht hf ha) (h.above ht hg hb)) ⟨e, he, ?_⟩
  intro t
  dsimp only [e]
  linarith only [hle t]

/-- Separation without presupposing real-cone closure. Integer repetition
and an order extension suffice for an additive price on bounded functions. -/
theorem price (h : SafeScores C) :
    ∃ P : ScorePrice T, ∀ f ∈ C, ScoreBounded f → P.eval f ≤ 0 := by
  obtain ⟨D, hsub, hd, ht⟩ := h.extend
  let P : ScorePrice T := {
    eval := cut D
    on_const := hd.cut_const ht
    on_add := by intro f g hf hg; exact hd.cut_add ht hf hg
    on_mono := by intro f g hf hg he; exact hd.cut_mono ht hf hg he }
  refine ⟨P, ?_⟩
  intro f hf hb
  change cut D f ≤ 0
  apply hd.cut_le ht hb
  simpa only [sub_zero] using hsub hf

end SafeScores

namespace Lottery

/-- The score on the extended real parameter interval. The endpoint
values use support extrema, including when some opposing actions are unused. -/
def score (X : Lottery) (t : EReal) : ℝ :=
  if t = ⊥ then X.low else if t = ⊤ then X.high else X.kReal t.toReal

theorem score_bot (X : Lottery) : X.score ⊥ = X.low := by simp [score]

theorem score_top (X : Lottery) : X.score ⊤ = X.high := by simp [score]

theorem score_coe (X : Lottery) (t : ℝ) : X.score (t : EReal) = X.kReal t := by
  simp [score]

theorem score_conv (X Y : Lottery) (t : EReal) :
    (X.conv Y).score t = X.score t + Y.score t := by
  unfold score
  by_cases hb : t = ⊥
  · simp only [ite_eq_left hb, low_conv]
  by_cases ht : t = ⊤
  · simp only [ite_eq_right hb, ite_eq_left ht, high_conv]
  · simp only [ite_eq_right hb, ite_eq_right ht, kReal_conv]

theorem score_shift (X : Lottery) (c : ℝ) (t : EReal) :
    (X.shift c).score t = X.score t + c := by
  unfold score
  by_cases hb : t = ⊥
  · simp only [ite_eq_left hb, low_shift]
  by_cases ht : t = ⊤
  · simp only [ite_eq_right hb, ite_eq_left ht, high_shift]
  · simp only [ite_eq_right hb, ite_eq_right ht, kReal_shift]

theorem kReal_le_high (X : Lottery) (t : ℝ) : X.kReal t ≤ X.high := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [kReal, ite_eq_right ht.ne]
    have he : Real.exp (t * X.high) ≤ X.mgf t := by
      calc
        _ = X.ev (fun _ => Real.exp (t * X.high)) := (X.ev_const _).symm
        _ ≤ _ := X.ev_mono (fun x hx => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (X.le_high hx) ht.le))
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    apply le_of_not_gt
    intro hgt
    have hc := mul_lt_mul_of_neg_right hgt ht
    rw [div_mul_cancel₀ _ ht.ne] at hc
    linarith only [hl, hc]
  · subst t
    rw [kReal, ite_eq_left rfl]
    calc
      X.ev id ≤ X.ev (fun _ => X.high) := X.ev_mono (fun _ hx => X.le_high hx)
      _ = _ := X.ev_const _
  · rw [kReal, ite_eq_right ht.ne']
    have he : X.mgf t ≤ Real.exp (t * X.high) := by
      calc
        _ ≤ X.ev (fun _ => Real.exp (t * X.high)) :=
          X.ev_mono (fun x hx => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (X.le_high hx) ht.le))
        _ = _ := X.ev_const _
    have hl := Real.log_le_log (X.mgf_pos t) he
    rw [Real.log_exp] at hl
    apply (div_le_iff₀ ht).mpr
    rw [mul_comm]
    exact hl

theorem low_le_kReal (X : Lottery) (t : ℝ) : X.low ≤ X.kReal t := by
  have hl := X.reflect.kReal_le_high (-t)
  rw [kReal_reflect, neg_neg] at hl
  unfold low
  linarith only [hl]

theorem score_bounds (X : Lottery) (t : EReal) :
    X.low ≤ X.score t ∧ X.score t ≤ X.high := by
  have h := X.low_le X.high_hit
  unfold score
  by_cases hb : t = ⊥
  · rw [ite_eq_left hb]
    exact ⟨le_rfl, h⟩
  rw [ite_eq_right hb]
  by_cases ht : t = ⊤
  · rw [ite_eq_left ht]
    exact ⟨h, le_rfl⟩
  rw [ite_eq_right ht]
  exact ⟨X.low_le_kReal _, X.kReal_le_high _⟩

theorem score_bounded (X : Lottery) : ScoreBounded X.score :=
  ⟨X.low, X.high, X.score_bounds⟩

theorem gap_of_scores {X Y : Lottery}
    (h : UniformlyPositive (fun t => X.score t - Y.score t)) : X.UniformGap Y := by
  obtain ⟨e, he, hp⟩ := h
  have hle (t : EReal) : Y.score t + e ≤ X.score t := by
    linarith only [hp t]
  refine ⟨e, he, ?_, ?_, ?_⟩
  · simpa only [score_bot] using hle ⊥
  · simpa only [score_top] using hle ⊤
  · intro t
    simpa only [score_coe] using hle (t : EReal)

theorem score_diff_copies (X Y : Lottery) (n : ℕ) (t : EReal) :
    (X.copies (n + 1)).score t - (Y.copies (n + 1)).score t =
      ((n + 1 : ℕ) : ℝ) * (X.score t - Y.score t) := by
  induction n with
  | zero => simp only [Nat.zero_add, copies_one, Nat.cast_one, one_mul]
  | succ n ih =>
    change ((X.copies (n + 1)).conv X).score t -
      ((Y.copies (n + 1)).conv Y).score t =
      ((n + 1 + 1 : ℕ) : ℝ) * (X.score t - Y.score t)
    rw [score_conv, score_conv, Nat.cast_succ (n + 1)]
    linarith only [ih]

/-- The evaluation obtained from an additive normalized price. -/
def priced (P : ScorePrice EReal) (X : Lottery) : ℝ := P.eval X.score

theorem priced_bounds (P : ScorePrice EReal) (X : Lottery) :
    X.low ≤ priced P X ∧ priced P X ≤ X.high := P.bounds X.score_bounds

theorem priced_conv (P : ScorePrice EReal) (X Y : Lottery) :
    priced P (X.conv Y) = priced P X + priced P Y := by
  unfold priced
  rw [show (X.conv Y).score = (fun t => X.score t + Y.score t) from
    funext (X.score_conv Y)]
  exact P.on_add X.score_bounded Y.score_bounded

theorem priced_shift (P : ScorePrice EReal) (X : Lottery) (c : ℝ) :
    priced P (X.shift c) = priced P X + c := by
  unfold priced
  rw [show (X.shift c).score = (fun t => X.score t + c) from
    funext (X.score_shift c)]
  rw [P.on_add X.score_bounded (ScoreBounded.const c), P.on_const]

end Lottery

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Correspondence

variable {D : Domain I} {S : Correspondence D} {i : I}

namespace RiskAt

variable {X Y Z : Lottery} {r s a b : ℝ}

theorem order_of_scores (h : S.RiskAt i X Y r s) (B : S.Brackets)
    (M : S.LotteryMonotone)
    (hp : UniformlyPositive (fun t => X.score t - Y.score t)) : s ≤ r :=
  h.order_of_uniformGap B M (Lottery.gap_of_scores hp)

theorem self_left (h : S.RiskAt i X Y r s) : S.RiskAt i X X r r := by
  obtain ⟨G, g, p, c, d, hp, hc, _, hr, _⟩ := h
  exact ⟨G, g, p, c, c, hp, hc, hc, hr, hr⟩

/-- A positive probability on the low calibration bit enforces full
support in every comparison against a supported action. -/
theorem positive_of_bit (h : S.RiskAt i X Y r s) (B : S.Brackets)
    (M : S.LotteryMonotone) (w : S.RiskAt i (Z.shift 1) Z a b)
    (hb : 0 < b) (hs : 0 < s) : 0 < r := by
  obtain ⟨l, _, hl⟩ := X.score_bounded.sub Y.score_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt (-l)
  have hc := h.pair (w.copies B n) B
  have hp : UniformlyPositive (fun t =>
      (X.conv ((Z.shift 1).copies (n + 1))).score t -
      (Y.conv (Z.copies (n + 1))).score t) := by
    refine ⟨1, zero_lt_one, ?_⟩
    intro t
    simp only [Lottery.score_conv]
    have hd := (Z.shift 1).score_diff_copies Z n t
    rw [Lottery.score_shift, Nat.cast_succ] at hd
    linarith only [hd, hn, (hl t).1]
  have hpos := lt_of_lt_of_le (mul_pos hs (pow_pos hb (n + 1)))
    (hc.order_of_scores B M hp)
  exact pos_of_mul_pos_left hpos (pow_nonneg w.nonneg _)

/-- A pure high bit rules out every uniformly positive score advantage
against a supported action, regardless of the probability on the deviation. -/
theorem no_gain_of_pure_bit (h : S.RiskAt i X Y r s) (B : S.Brackets)
    (M : S.LotteryMonotone) (w : S.RiskAt i (Z.shift 1) Z a 0)
    (ha : 0 < a) (hs : 0 < s) :
    ¬ UniformlyPositive (fun t => X.score t - Y.score t) := by
  rintro ⟨e, he, hp⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / e)
  have hn' : 1 < (n : ℝ) * e := (div_lt_iff₀ he).mp hn
  have hc := (h.copies B n).pair w.swap B
  have hg : UniformlyPositive (fun t =>
      ((X.copies (n + 1)).conv Z).score t -
      ((Y.copies (n + 1)).conv (Z.shift 1)).score t) := by
    refine ⟨e, he, ?_⟩
    intro t
    simp only [Lottery.score_conv, Lottery.score_shift]
    have hd := X.score_diff_copies Y n t
    rw [Nat.cast_succ] at hd
    have hm := mul_le_mul_of_nonneg_left (hp t) (Nat.cast_nonneg n)
    linarith only [hd, hn', hm, hp t]
  have hle := hc.order_of_scores B M hg
  rw [mul_zero] at hle
  exact (not_le_of_gt (mul_pos (pow_pos hs _) ha)) hle

end RiskAt

/-- A positive-probability observation in score and log-odds coordinates. -/
def LogRisk (S : Correspondence D) (i : I) (d : EReal → ℝ) (l : ℝ) : Prop :=
  ∃ (X Y : Lottery) (r s : ℝ), S.RiskAt i X Y r s ∧ 0 < r ∧ 0 < s ∧
    (∀ t, X.score t - Y.score t = d t) ∧ Real.log r - Real.log s = l

namespace LogRisk

variable {d f : EReal → ℝ} {l k β : ℝ}

theorem bounded (h : S.LogRisk i d l) : ScoreBounded d := by
  obtain ⟨X, Y, _, _, _, _, _, hd, _⟩ := h
  have he : (fun t => X.score t - Y.score t) = d := funext hd
  rw [← he]
  exact X.score_bounded.sub Y.score_bounded

theorem swap (h : S.LogRisk i d l) : S.LogRisk i (fun t => -d t) (-l) := by
  obtain ⟨X, Y, r, s, h, hr, hs, hd, hl⟩ := h
  refine ⟨Y, X, s, r, h.swap, hs, hr, ?_, ?_⟩
  · intro t
    linarith only [hd t]
  · linarith only [hl]

theorem pair (h : S.LogRisk i d l) (w : S.LogRisk i f k) (B : S.Brackets) :
    S.LogRisk i (fun t => d t + f t) (l + k) := by
  obtain ⟨X, Y, r, s, h, hr, hs, hd, hl⟩ := h
  obtain ⟨U, V, a, b, w, ha, hb, hf, hk⟩ := w
  refine ⟨_, _, _, _, h.pair w B, mul_pos hr ha, mul_pos hs hb, ?_, ?_⟩
  · intro t
    rw [Lottery.score_conv, Lottery.score_conv]
    linarith only [hd t, hf t]
  · rw [Real.log_mul hr.ne' ha.ne', Real.log_mul hs.ne' hb.ne']
    linarith only [hl, hk]

theorem scaleNat (h : S.LogRisk i d l) (B : S.Brackets) (n : ℕ) :
    S.LogRisk i (fun t => (n : ℝ) * d t) ((n : ℝ) * l) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, add_neg_cancel] using h.pair h.swap B
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul] using ih.pair h B

theorem scaleInt (h : S.LogRisk i d l) (B : S.Brackets) (z : ℤ) :
    S.LogRisk i (fun t => (z : ℝ) * d t) ((z : ℝ) * l) := by
  have posPart (j : ℤ) (hj : 0 ≤ j) :
      S.LogRisk i (fun t => (j : ℝ) * d t) ((j : ℝ) * l) := by
    have he : (j.toNat : ℝ) = (j : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
    simpa only [he] using h.scaleNat B j.toNat
  rcases le_total 0 z with hz | hz
  · exact posPart z hz
  · simpa only [Int.cast_neg, neg_mul, neg_neg] using
      (posPart (-z) (neg_nonneg.mpr hz)).swap

theorem nonnegative (h : S.LogRisk i d l) (B : S.Brackets)
    (M : S.LotteryMonotone) (hp : UniformlyPositive d) : 0 ≤ l := by
  obtain ⟨X, Y, r, s, h, hr, hs, hd, hl⟩ := h
  have he : (fun t => X.score t - Y.score t) = d := funext hd
  have hle := h.order_of_scores B M (he.symm ▸ hp)
  rw [← hl]
  exact sub_nonneg.mpr (Real.log_le_log hs hle)

/-- A constant lower bound on the entropic difference bounds the log
odds from below. The calibration slope may be zero. -/
theorem lower_bound (h : S.LogRisk i d l) (B : S.Brackets)
    (M : S.LotteryMonotone) (w : S.LogRisk i (fun _ => 1) β)
    (hβ : 0 ≤ β) {c : ℝ} (hc : ∀ t, c ≤ d t) : β * c ≤ l := by
  apply le_of_not_gt
  intro hlt
  have hgap : 0 < β * c - l := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (β / (β * c - l))
  have hn' : β < (n : ℝ) * (β * c - l) := (div_lt_iff₀ hgap).mp hn
  let z := (n : ℝ) * c
  let j : ℤ := ⌈z⌉ - 1
  have hj₁ : (j : ℝ) < z := by
    dsimp only [j]
    rw [Int.cast_sub, Int.cast_one]
    linarith only [Int.ceil_lt_add_one z]
  have hj₂ : z ≤ (j : ℝ) + 1 := by
    dsimp only [j]
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact Int.le_ceil z
  have hdiff := (h.scaleNat B n).pair (w.scaleInt B j).swap B
  have hp : UniformlyPositive (fun t => (n : ℝ) * d t + -((j : ℝ) * 1)) := by
    refine ⟨z - (j : ℝ), sub_pos.mpr hj₁, ?_⟩
    intro t
    dsimp only [z]
    linarith only [mul_le_mul_of_nonneg_left (hc t) (Nat.cast_nonneg n)]
  have hgood := hdiff.nonnegative B M hp
  dsimp only [z] at hj₂
  linarith only [hn', hgood, mul_le_mul_of_nonneg_left hj₂ hβ]

end LogRisk

/-- Score comparisons against actions that are actually supported. -/
def supportScores (S : Correspondence D) (i : I) : Set (EReal → ℝ) :=
  {f | ∃ (X Y : Lottery) (r s : ℝ), S.RiskAt i X Y r s ∧ 0 < s ∧
    ∀ t, X.score t - Y.score t = f t}

theorem support_safe (B : S.Brackets) (M : S.LotteryMonotone)
    {Z : Lottery} {a : ℝ} (w : S.RiskAt i (Z.shift 1) Z a 0) (ha : 0 < a) :
    SafeScores (S.supportScores i) := by
  constructor
  · exact ⟨_, _, _, _, w.self_left, ha, fun _ => sub_self _⟩
  · rintro f g ⟨X, Y, r, s, h, hs, hf⟩ ⟨U, V, a', b, k, hb, hg⟩
    refine ⟨_, _, _, _, h.pair k B, mul_pos hs hb, ?_⟩
    intro t
    rw [Lottery.score_conv, Lottery.score_conv]
    linarith only [hf t, hg t]
  · rintro f ⟨X, Y, r, s, h, hs, hf⟩ hp
    have he : (fun t => X.score t - Y.score t) = f := funext hf
    exact h.no_gain_of_pure_bit B M w ha hs (he.symm ▸ hp)

/-- The probability correction is constant across the risk parameter. -/
def adjustedScores (S : Correspondence D) (i : I) (β : ℝ) : Set (EReal → ℝ) :=
  {f | ∃ (d : EReal → ℝ) (l : ℝ), S.LogRisk i d l ∧
    ∀ t, d t - l / β = f t}

theorem adjusted_safe (B : S.Brackets) (M : S.LotteryMonotone)
    {β : ℝ} (w : S.LogRisk i (fun _ => 1) β) (hβ : 0 < β) :
    SafeScores (S.adjustedScores i β) := by
  constructor
  · refine ⟨_, _, w.pair w.swap B, ?_⟩
    intro t
    simp only [add_neg_cancel, zero_div, sub_zero]
  · rintro f g ⟨d, l, h, hf⟩ ⟨a, b, k, hg⟩
    refine ⟨_, _, h.pair k B, ?_⟩
    intro t
    change d t + a t - (l + b) / β = f t + g t
    rw [add_div, ← hf t, ← hg t]
    ring
  · rintro f ⟨d, l, h, hf⟩ ⟨e, he, hp⟩
    have hc (t : EReal) : e + l / β ≤ d t := by
      linarith only [hf t, hp t]
    have hl := h.lower_bound B M w hβ.le hc
    rw [mul_add, mul_div_cancel₀ _ hβ.ne'] at hl
    linarith only [hl, mul_pos hβ he]

/-- The same price evaluates all observations, including comparisons
from different games and different selections. At precision zero the
choice of price is immaterial. -/
theorem log_price (B : S.Brackets) (M : S.LotteryMonotone)
    {β : ℝ} (w : S.LogRisk i (fun _ => 1) β) (hβ : 0 ≤ β) :
    ∃ P : ScorePrice EReal, ∀ (d : EReal → ℝ) (l : ℝ), S.LogRisk i d l →
      β * P.eval d = l := by
  have weak : ∃ P : ScorePrice EReal, ∀ (d : EReal → ℝ) (l : ℝ),
      S.LogRisk i d l → β * P.eval d ≤ l := by
    rcases hβ.eq_or_lt with hz | hp
    · refine ⟨ScorePrice.point 0, ?_⟩
      intro d l h
      obtain ⟨a, _, ha⟩ := h.bounded
      have hle := h.lower_bound B M w hβ (fun t => (ha t).1)
      rw [← hz, zero_mul] at hle ⊢
      exact hle
    · obtain ⟨P, hP⟩ := (adjusted_safe B M w hp).price
      refine ⟨P, ?_⟩
      intro d l h
      have hm : (fun t => d t - l / β) ∈ S.adjustedScores i β :=
        ⟨d, l, h, fun _ => rfl⟩
      have hle := hP _ hm (h.bounded.sub (ScoreBounded.const _))
      rw [P.on_sub h.bounded (ScoreBounded.const _), P.on_const] at hle
      have hdiv := (le_div_iff₀ hp).mp (sub_nonpos.mp hle)
      rw [mul_comm]
      exact hdiv
  obtain ⟨P, hP⟩ := weak
  refine ⟨P, ?_⟩
  intro d l h
  have hr := hP _ _ h.swap
  rw [P.on_neg h.bounded, mul_neg, neg_le_neg_iff] at hr
  exact le_antisymm (hP _ _ h) hr

/-- Realize a comparison made by any player at the calibration player. -/
theorem risk_observe (S : Correspondence D) (A : S.Anonymous) (i : I)
    (G : Game I) (g : D.mem G) (p : Mixed G) (hp : p ∈ S.select G g)
    (j : I) (a b : G.A j) :
    S.RiskAt i (p.draw j a) (p.draw j b) (p.prob j a) (p.prob j b) := by
  have h : S.RiskAt j (p.draw j a) (p.draw j b) (p.prob j a) (p.prob j b) :=
    ⟨G, g, p, a, b, hp, rfl, rfl, rfl, rfl⟩
  exact h.transport A i

/-- Maximization uses every pure deviation, including unused actions. -/
def EvaluatedSupport (S : Correspondence D) (V : Lottery → ℝ) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g →
    ∀ (j : I) (a b : G.A j), 0 < p.prob j b → V (p.draw j a) ≤ V (p.draw j b)

def EvaluatedLogit (S : Correspondence D) (V : Lottery → ℝ) (β : ℝ) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g →
    ∀ (j : I) (a : G.A j), p.prob j a =
      Real.exp (β * V (p.draw j a)) /
        (∑ b, Real.exp (β * V (p.draw j b)))

/-- Lottery monotonicity and bracketing imply the common-evaluation
restriction before measure representation and endpoint exclusion. -/
theorem lottery_price [Nontrivial I] (S : Correspondence D)
    (gbit : D.mem (Game.bits I)) (A : S.Anonymous)
    (B : S.Brackets) (M : S.LotteryMonotone) :
    ∃ P : ScorePrice EReal,
      S.EvaluatedSupport (Lottery.priced P) ∨
      ∃ β : ℝ, 0 ≤ β ∧ S.EvaluatedLogit (Lottery.priced P) β := by
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  obtain ⟨Z, a, b, w, hb, hab, ht⟩ := S.risk_bit gbit M i
  have ha : 0 < a := by linarith only [ht, hab]
  rcases hb.eq_or_lt with hz | hb'
  · subst b
    obtain ⟨P, hP⟩ := (support_safe B M w ha).price
    refine ⟨P, Or.inl ?_⟩
    intro G g p hp j c d hd
    have h := S.risk_observe A i G g p hp j c d
    let X := p.draw j c
    let Y := p.draw j d
    have hm : (fun t => X.score t - Y.score t) ∈ S.supportScores i :=
      ⟨X, Y, _, _, h, hd, fun _ => rfl⟩
    have hle := hP _ hm (X.score_bounded.sub Y.score_bounded)
    rw [P.on_sub X.score_bounded Y.score_bounded] at hle
    exact sub_nonpos.mp hle
  · let β := Real.log a - Real.log b
    have hβ : 0 ≤ β := sub_nonneg.mpr (Real.log_le_log hb' hab)
    have hw : S.LogRisk i (fun _ => 1) β := by
      refine ⟨Z.shift 1, Z, a, b, w, ha, hb', ?_, rfl⟩
      intro t
      rw [Lottery.score_shift]
      ring
    obtain ⟨P, hP⟩ := log_price B M hw hβ
    refine ⟨P, Or.inr ⟨β, hβ, ?_⟩⟩
    intro G g p hp j c
    refine normalizeLogit (p.prob j) (fun d => Lottery.priced P (p.draw j d))
      β (p.total j) ?_ c
    intro d e he
    have h := S.risk_observe A i G g p hp j d e
    have hd := h.positive_of_bit B M w hb' he
    let X := p.draw j d
    let Y := p.draw j e
    have hlog : S.LogRisk i (fun t => X.score t - Y.score t)
        (Real.log (p.prob j d) - Real.log (p.prob j e)) :=
      ⟨X, Y, _, _, h, hd, he, fun _ => rfl, rfl⟩
    have heq := hP _ _ hlog
    rw [P.on_sub X.score_bounded Y.score_bounded] at heq
    have hexp := congrArg Real.exp heq.symm
    rw [Real.exp_sub, Real.exp_log hd, Real.exp_log he] at hexp
    exact (div_eq_iff he.ne').mp hexp

end Correspondence
end
end FE073



namespace FE073
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Lottery

/-! Continuity of the entropic scores. At zero the ordinary and tilted
means give upper and lower bounds. At an infinite parameter a single
positive-probability extreme realization gives the necessary bound. -/

theorem mgf_zero (X : Lottery) : X.mgf 0 = 1 := by
  simp only [mgf, zero_mul, Real.exp_zero, X.ev_const]

theorem log_mgf_lower (X : Lottery) (t : ℝ) :
    t * X.mean ≤ Real.log (X.mgf t) := by
  let b := Real.log (X.mgf t)
  have he : X.ev (fun x => Real.exp (t * x - b)) = 1 := by
    simp only [Real.exp_sub, X.ev_div_const]
    change X.mgf t / Real.exp (Real.log (X.mgf t)) = 1
    rw [Real.exp_log (X.mgf_pos t), div_self (X.mgf_pos t).ne']
  have h : X.ev (fun x => t * x - b + 1) ≤
      X.ev (fun x => Real.exp (t * x - b)) :=
    X.ev_mono (fun x _ => Real.add_one_le_exp _)
  have hm : X.ev (fun x => t * x) = t * X.mean := X.ev_const_mul t id
  rw [he, X.ev_add, X.ev_sub, hm, X.ev_const, X.ev_const] at h
  change t * X.mean ≤ b
  linarith only [h]

theorem mgf_tilt_neg (X : Lottery) (t : ℝ) :
    (X.tilt t).mgf (-t) = (X.mgf t)⁻¹ := by
  change X.ev (fun x => Real.exp (t * x) * Real.exp (-t * x)) / X.mgf t = _
  simp only [neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    X.ev_const, one_div]

theorem log_mgf_upper (X : Lottery) (t : ℝ) :
    Real.log (X.mgf t) ≤ t * (X.tilt t).mean := by
  have h := (X.tilt t).log_mgf_lower (-t)
  rw [mgf_tilt_neg, Real.log_inv] at h
  linarith only [h]

theorem kReal_between (X : Lottery) (t : ℝ) :
    min X.mean (X.tilt t).mean ≤ X.kReal t ∧
      X.kReal t ≤ max X.mean (X.tilt t).mean := by
  have hl := X.log_mgf_lower t
  have hu := X.log_mgf_upper t
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [kReal, ite_eq_right ht.ne]
    have he := div_mul_cancel₀ (Real.log (X.mgf t)) ht.ne
    constructor
    · refine (min_le_right _ _).trans ?_
      apply le_of_not_gt
      intro h
      linarith only [he, hu, mul_lt_mul_of_neg_right h ht]
    · refine le_trans ?_ (le_max_left _ _)
      apply le_of_not_gt
      intro h
      linarith only [he, hl, mul_lt_mul_of_neg_right h ht]
  · subst t
    rw [kReal, ite_eq_left rfl]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · rw [kReal, ite_eq_right ht.ne']
    constructor
    · refine (min_le_left _ _).trans ((le_div_iff₀ ht).mpr ?_)
      rw [mul_comm]
      exact hl
    · refine le_trans ((div_le_iff₀ ht).mpr ?_) (le_max_right _ _)
      rw [mul_comm]
      exact hu

theorem continuous_kReal (X : Lottery) : Continuous X.kReal := by
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto X.kReal (𝓝 t) (𝓝 (X.kReal t))
  by_cases ht : t = 0
  · subst t
    rw [show X.kReal 0 = X.mean by simp [kReal]]
    have hm : Tendsto (fun u => (X.tilt u).mean) (𝓝 0) (𝓝 X.mean) := by
      simpa only [tilt_mean_zero] using X.continuous_tilt_mean.tendsto 0
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hm.eventually (Ioi_mem_nhds ha)] with u hu
      exact lt_of_lt_of_le (lt_min ha hu) (X.kReal_between u).1
    · intro a ha
      filter_upwards [hm.eventually (Iio_mem_nhds ha)] with u hu
      exact lt_of_le_of_lt (X.kReal_between u).2 (max_lt ha hu)
  · have h : ContinuousAt (fun u : ℝ => Real.log (X.mgf u) / u) t :=
      (X.continuous_mgf.continuousAt.log (X.mgf_pos t).ne').div continuousAt_id ht
    rw [show X.kReal t = Real.log (X.mgf t) / t from ite_eq_right ht]
    refine Tendsto.congr' ?_ h
    filter_upwards [eventually_ne_nhds ht] with u hu
    exact (ite_eq_right hu).symm

/-- For sufficiently large positive parameters the entropic score exceeds
any prescribed level below the support maximum. -/
theorem eventually_above_high_lower (X : Lottery) {a : ℝ} (ha : a < X.high) :
    ∃ r : ℝ, ∀ t : ℝ, r < t → a < X.kReal t := by
  let f : ℝ → ℝ := fun x => if x = X.high then 1 else 0
  have hp : 0 < X.ev f := X.high_hit
  have hd := sub_pos.mpr ha
  refine ⟨max 0 (-Real.log (X.ev f) / (X.high - a)), ?_⟩
  intro t ht
  have ht' := lt_of_le_of_lt (le_max_left _ _) ht
  have hc : -Real.log (X.ev f) < t * (X.high - a) :=
    (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hm : X.ev f * Real.exp (t * X.high) ≤ X.mgf t := by
    rw [← X.ev_mul_const]
    unfold mgf
    apply X.ev_mono
    intro x _
    by_cases hx : x = X.high
    · subst x
      simp [f]
    · simp only [f, ite_eq_right hx, zero_mul]
      exact (Real.exp_pos _).le
  have hl := Real.log_le_log (mul_pos hp (Real.exp_pos _)) hm
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [kReal, ite_eq_right ht'.ne']
  apply (lt_div_iff₀ ht').mpr
  linarith only [hl, hc]

theorem eventually_below_low_upper (X : Lottery) {a : ℝ} (ha : X.low < a) :
    ∃ r : ℝ, ∀ t : ℝ, t < r → X.kReal t < a := by
  have hh : -a < X.reflect.high := by
    unfold low at ha
    linarith only [ha]
  obtain ⟨r, hr⟩ := X.reflect.eventually_above_high_lower hh
  refine ⟨-r, ?_⟩
  intro t ht
  have h := hr (-t) (by linarith only [ht])
  rw [kReal_reflect, neg_neg] at h
  linarith only [h]

theorem score_tendsto_coe (X : Lottery) (r : ℝ) :
    Tendsto X.score (𝓝 (r : EReal)) (𝓝 (X.kReal r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcont : ContinuousAt X.kReal r := X.continuous_kReal.continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hl : ((r - δ : ℝ) : EReal) < (r : EReal) :=
    EReal.coe_lt_coe_iff.mpr (sub_lt_self r hδ)
  have hu : (r : EReal) < ((r + δ : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r hδ)
  filter_upwards [Ioi_mem_nhds hl, Iio_mem_nhds hu] with t ht₁ ht₂
  change ((r - δ : ℝ) : EReal) < t at ht₁
  change t < ((r + δ : ℝ) : EReal) at ht₂
  induction t using EReal.rec with
  | bot => exact (not_lt_of_ge bot_le ht₁).elim
  | top => exact (not_lt_of_ge le_top ht₂).elim
  | coe t =>
    rw [score_coe]
    apply h
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [EReal.coe_lt_coe_iff.mp ht₁,
      EReal.coe_lt_coe_iff.mp ht₂]

/-- Continuity includes both infinities, whose values are defined using
positive-probability support extrema. -/
theorem continuous_score (X : Lottery) : Continuous X.score := by
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto X.score (𝓝 t) (𝓝 (X.score t))
  induction t using EReal.rec with
  | bot =>
    rw [score_bot]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun u => lt_of_lt_of_le ha (X.score_bounds u).1)
    · intro a ha
      obtain ⟨r, hr⟩ := X.eventually_below_low_upper ha
      have h : (⊥ : EReal) < (r : EReal) := by simp
      filter_upwards [Iio_mem_nhds h] with u hu
      change u < (r : EReal) at hu
      induction u using EReal.rec with
      | bot => simpa only [score_bot] using ha
      | top => exact (not_lt_of_ge le_top hu).elim
      | coe u =>
        rw [score_coe]
        exact hr u (EReal.coe_lt_coe_iff.mp hu)
  | coe r =>
    rw [score_coe]
    exact X.score_tendsto_coe r
  | top =>
    rw [score_top]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨r, hr⟩ := X.eventually_above_high_lower ha
      have h : (r : EReal) < ⊤ := by simp
      filter_upwards [Ioi_mem_nhds h] with u hu
      change (r : EReal) < u at hu
      induction u using EReal.rec with
      | bot => exact (not_lt_of_ge bot_le hu).elim
      | coe u =>
        rw [score_coe]
        exact hr u (EReal.coe_lt_coe_iff.mp hu)
      | top => simpa only [score_top] using ha
    · intro a ha
      exact Eventually.of_forall (fun u => lt_of_le_of_lt (X.score_bounds u).2 ha)

end Lottery

/-! Real linearity follows from boundedness and integer comparison. This
permits application of the positive-functional representation theorem. -/

variable {T : Type}

namespace ScoreBounded

variable {f : T → ℝ}

theorem abs_bound (hf : ScoreBounded f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |f t| ≤ M := by
  obtain ⟨a, b, h⟩ := hf
  refine ⟨max |a| |b|, (abs_nonneg a).trans (le_max_left _ _), ?_⟩
  intro t
  apply abs_le.mpr
  constructor
  · have ha : -a ≤ max |a| |b| := (neg_le_abs a).trans (le_max_left _ _)
    linarith only [ha, (h t).1]
  · exact (h t).2.trans ((le_abs_self b).trans (le_max_right _ _))

theorem scale (hf : ScoreBounded f) (c : ℝ) :
    ScoreBounded (fun t => c * f t) := by
  obtain ⟨M, _, hM⟩ := hf.abs_bound
  refine ⟨-(|c| * M), |c| * M, ?_⟩
  intro t
  apply abs_le.mp
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM t) (abs_nonneg c)

theorem of_continuous [TopologicalSpace T] [CompactSpace T]
    (hf : Continuous f) : ScoreBounded f := by
  obtain ⟨a, ha⟩ := (isCompact_range hf).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range hf).bddAbove
  exact ⟨a, b, fun t => ⟨ha ⟨t, rfl⟩, hb ⟨t, rfl⟩⟩⟩

end ScoreBounded

namespace ScorePrice

variable {f : T → ℝ}

theorem on_nat_mul (P : ScorePrice T) (hf : ScoreBounded f) (n : ℕ) :
    P.eval (fun t => (n : ℝ) * f t) = (n : ℝ) * P.eval f := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, P.on_const]
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    rw [P.on_add (hf.scale _) hf, ih]

theorem on_int_mul (P : ScorePrice T) (hf : ScoreBounded f) (k : ℤ) :
    P.eval (fun t => (k : ℝ) * f t) = (k : ℝ) * P.eval f := by
  have posPart (j : ℤ) (hj : 0 ≤ j) :
      P.eval (fun t => (j : ℝ) * f t) = (j : ℝ) * P.eval f := by
    have he : (j.toNat : ℝ) = (j : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
    simpa only [he] using P.on_nat_mul hf j.toNat
  rcases le_total 0 k with hk | hk
  · exact posPart k hk
  · have h := posPart (-k) (neg_nonneg.mpr hk)
    simp only [Int.cast_neg, neg_mul, P.on_neg (hf.scale (k : ℝ))] at h
    exact neg_injective h

/-- Rounding n times the scalar incurs an error bounded independently
of n. Additivity and order preservation then force real homogeneity. -/
theorem on_mul (P : ScorePrice T) (hf : ScoreBounded f) (c : ℝ) :
    P.eval (fun t => c * f t) = c * P.eval f := by
  obtain ⟨M, hM, hb⟩ := hf.abs_bound
  have hv : |P.eval f| ≤ M := abs_le.mpr
    (P.bounds (fun t => abs_le.mp (hb t)))
  let d := P.eval (fun t => c * f t) - c * P.eval f
  by_contra hne
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M / |d|)
  have hn' : 2 * M < (n : ℝ) * |d| := (div_lt_iff₀ hd).mp hn
  let j : ℤ := ⌊(n : ℝ) * c⌋
  have hj₁ : (j : ℝ) ≤ (n : ℝ) * c := Int.floor_le _
  have hj₂ : (n : ℝ) * c < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have close (y : ℝ) (hy : |y| ≤ M) :
      |(n : ℝ) * (c * y) - (j : ℝ) * y| ≤ M := by
    rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hj₁)]
    exact (mul_le_of_le_one_left (abs_nonneg y)
      (by linarith only [hj₂] : (n : ℝ) * c - (j : ℝ) ≤ 1)).trans hy
  have hprice := P.bounds
    (f := fun t => (n : ℝ) * (c * f t) - (j : ℝ) * f t)
    (l := -M) (u := M) (fun t => abs_le.mp (close _ (hb t)))
  rw [P.on_sub ((hf.scale c).scale _) (hf.scale _),
    P.on_nat_mul (hf.scale c), P.on_int_mul hf] at hprice
  have hval := abs_le.mp (close _ hv)
  have hbound : |(n : ℝ) * d| ≤ 2 * M := by
    apply abs_le.mpr
    dsimp only [d]
    constructor <;> linarith only [hprice.1, hprice.2, hval.1, hval.2]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hbound
  exact (not_le_of_gt hn') hbound

/-- A linear functional on continuous functions on the compact extended
parameter interval. -/
def continuousLinear (P : ScorePrice EReal) :
    ContinuousMap EReal ℝ →ₗ[ℝ] ℝ where
  toFun f := P.eval (fun t => f t)
  map_add' f g := P.on_add (ScoreBounded.of_continuous f.continuous)
    (ScoreBounded.of_continuous g.continuous)
  map_smul' c f := P.on_mul (ScoreBounded.of_continuous f.continuous) c

theorem continuousLinear_mono (P : ScorePrice EReal)
    (f g : ContinuousMap EReal ℝ) (hfg : ∀ t, f t ≤ g t) :
    P.continuousLinear f ≤ P.continuousLinear g := by
  exact P.on_mono (ScoreBounded.of_continuous f.continuous)
    (ScoreBounded.of_continuous g.continuous) hfg

def positiveLinear (P : ScorePrice EReal) :
    {L : ContinuousMap EReal ℝ →ₗ[ℝ] ℝ //
      ∀ f g : ContinuousMap EReal ℝ, (∀ t, f t ≤ g t) → L f ≤ L g} :=
  ⟨P.continuousLinear, P.continuousLinear_mono⟩

/-! Direct representation on the ordered compact interval. The price is
already defined on all bounded functions. Its values on lower intervals
therefore define a monotone function, which need not be right continuous.
The inverse constructed below only uses two weak bounds at each cut. -/

section InitialIntervals

variable {α : Type} [LinearOrder α]

def initial (a : α) (g : α → ℝ) : α → ℝ := (Set.Iic a).indicator g

def flag (a : α) : α → ℝ := initial a (fun _ => 1)

theorem initial_apply (a : α) (g : α → ℝ) (t : α) :
    initial a g t = if t ≤ a then g t else 0 := by
  by_cases ht : t ≤ a <;> simp [initial, Set.indicator, ht]

theorem initial_bdd {g : α → ℝ} (hg : ScoreBounded g) (a : α) :
    ScoreBounded (initial a g) := by
  obtain ⟨M, hM, hb⟩ := hg.abs_bound
  refine ⟨-M, M, ?_⟩
  intro t
  rw [initial_apply]
  split
  · exact abs_le.mp (hb t)
  · exact ⟨neg_nonpos.mpr hM, hM⟩

theorem flag_bdd (a : α) : ScoreBounded (flag a) :=
  initial_bdd (ScoreBounded.const 1) a

theorem flag_range (a t : α) : 0 ≤ flag a t ∧ flag a t ≤ 1 := by
  simp only [flag, initial_apply]
  split <;> simp

theorem initial_increment {a b : α} (hab : a ≤ b) {g : α → ℝ} {l u : ℝ}
    (h : ∀ t, a < t → t ≤ b → l ≤ g t ∧ g t ≤ u) (t : α) :
    l * (flag b t - flag a t) ≤ initial b g t - initial a g t ∧
    initial b g t - initial a g t ≤ u * (flag b t - flag a t) := by
  by_cases ha : t ≤ a
  · simp [flag, initial_apply, ha, ha.trans hab]
  by_cases hb : t ≤ b
  · simpa [flag, initial_apply, ha, hb] using h t (lt_of_not_ge ha) hb
  · simp [flag, initial_apply, ha, hb]

end InitialIntervals

def lowerMass (P : ScorePrice EReal) (x : EReal) : ℝ := P.eval (flag x)

theorem lowerMass_range (P : ScorePrice EReal) (x : EReal) :
    0 ≤ P.lowerMass x ∧ P.lowerMass x ≤ 1 :=
  P.bounds (flag_range x)

theorem lowerMass_mono (P : ScorePrice EReal) : Monotone P.lowerMass := by
  intro a b hab
  refine P.on_mono (flag_bdd a) (flag_bdd b) ?_
  intro t
  by_cases ht : t ≤ a
  · simp [flag, initial_apply, ht, ht.trans hab]
  · have he : flag a t = 0 := by simp [flag, initial_apply, ht]
    rw [he]
    exact (flag_range b t).1

theorem lowerMass_top (P : ScorePrice EReal) : P.lowerMass ⊤ = 1 := by
  have he : flag (⊤ : EReal) = (fun _ => 1) := by
    funext t
    simp [flag, initial_apply]
  unfold lowerMass
  rw [he, P.on_const]

def inverseMass (P : ScorePrice EReal) (r : ℝ) : EReal :=
  sInf {x : EReal | r ≤ P.lowerMass x}

theorem inverseMass_mono (P : ScorePrice EReal) : Monotone P.inverseMass := by
  intro r s hrs
  unfold inverseMass
  apply le_sInf
  intro x hx
  exact sInf_le (show x ∈ {y : EReal | r ≤ P.lowerMass y} from hrs.trans hx)

theorem inverseMass_le (P : ScorePrice EReal) {x : EReal} {r : ℝ}
    (h : r ≤ P.lowerMass x) : P.inverseMass r ≤ x := by
  unfold inverseMass
  exact sInf_le h

theorem le_inverseMass (P : ScorePrice EReal) {x : EReal} {r : ℝ}
    (h : P.lowerMass x < r) : x ≤ P.inverseMass r := by
  unfold inverseMass
  apply le_sInf
  intro y hy
  change r ≤ P.lowerMass y at hy
  exact le_of_not_gt (fun hlt =>
    (not_le_of_gt h) (hy.trans (P.lowerMass_mono hlt.le)))

theorem price_increment (P : ScorePrice EReal) {g : EReal → ℝ}
    (hg : ScoreBounded g) {a b : EReal} (hab : a ≤ b) {l u : ℝ}
    (h : ∀ t, a ≤ t → t ≤ b → l ≤ g t ∧ g t ≤ u) :
    l * (P.lowerMass b - P.lowerMass a) ≤
      P.eval (initial b g) - P.eval (initial a g) ∧
    P.eval (initial b g) - P.eval (initial a g) ≤
      u * (P.lowerMass b - P.lowerMass a) := by
  have hd := (flag_bdd b).sub (flag_bdd a)
  have hv := (initial_bdd hg b).sub (initial_bdd hg a)
  have hs := initial_increment hab (g := g) (l := l) (u := u)
    (fun t ht hb => h t ht.le hb)
  have hl := P.on_mono (hd.scale l) hv (fun t => (hs t).1)
  have hu := P.on_mono hv (hd.scale u) (fun t => (hs t).2)
  rw [P.on_mul hd, P.on_sub (flag_bdd b) (flag_bdd a),
    P.on_sub (initial_bdd hg b) (initial_bdd hg a)] at hl hu
  exact ⟨hl, hu⟩

/-- The source probability space for the quantile map. -/
def unitLaw : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance unitLaw_probability : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Ioc]

/-- Restriction of an integrable real function to a measurable event
preserves integrability, by domination by the original norm. -/
theorem integrable_indicator_aux {α : Type} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {f : α → ℝ} (hf : Integrable f μ) : Integrable (s.indicator f) μ := by
  have hi : Measurable (s.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hs
  have he : s.indicator f =
      (fun x => s.indicator (fun _ => (1 : ℝ)) x * f x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  have hm : AEStronglyMeasurable (s.indicator f) μ := by
    rw [he]
    exact hi.aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine hf.norm.mono' hm ?_
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx]

/-- Compute the real integral of an event indicator via the nonnegative
Lebesgue integral. -/
theorem integral_one_on {α : Type} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    (∫ a, s.indicator (fun _ => (1 : ℝ)) a ∂μ) = (μ s).toReal := by
  have hm : Measurable (s.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hs
  have hp : 0 ≤ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards with a
    change (0 : ℝ) ≤ s.indicator (fun _ => (1 : ℝ)) a
    by_cases ha : a ∈ s <;> simp [ha]
  have he : (fun a => ENNReal.ofReal (s.indicator (fun _ => (1 : ℝ)) a)) =
      s.indicator (fun _ => (1 : ENNReal)) := by
    funext a
    by_cases ha : a ∈ s <;> simp [ha]
  rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable,
    he, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ,
    one_mul]

theorem integral_flag (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    (∫ r, flag x r ∂unitLaw) = x := by
  have he : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) x := by
    ext r
    constructor
    · intro hr
      exact ⟨hr.2.1, hr.1⟩
    · intro hr
      exact ⟨hr.2, hr.1, hr.2.trans hx.2⟩
  unfold flag initial
  rw [integral_one_on unitLaw measurableSet_Iic]
  rw [unitLaw, Measure.restrict_apply measurableSet_Iic, he,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.1]

/-- Quantiles belonging to a mass increment lie in the closed interval
between the two corresponding parameters, including either boundary. -/
theorem integral_increment (P : ScorePrice EReal) {g : EReal → ℝ}
    (hg : Integrable (fun r => g (P.inverseMass r)) unitLaw)
    {a b : EReal} (hab : a ≤ b) {l u : ℝ}
    (h : ∀ t, a ≤ t → t ≤ b → l ≤ g t ∧ g t ≤ u) :
    l * (P.lowerMass b - P.lowerMass a) ≤
      (∫ r, initial (P.lowerMass b) (fun s => g (P.inverseMass s)) r ∂unitLaw) -
      (∫ r, initial (P.lowerMass a) (fun s => g (P.inverseMass s)) r ∂unitLaw) ∧
    (∫ r, initial (P.lowerMass b) (fun s => g (P.inverseMass s)) r ∂unitLaw) -
      (∫ r, initial (P.lowerMass a) (fun s => g (P.inverseMass s)) r ∂unitLaw) ≤
      u * (P.lowerMass b - P.lowerMass a) := by
  let v : ℝ → ℝ := fun r => g (P.inverseMass r)
  have hi (z : ℝ) : Integrable (initial z v) unitLaw :=
    integrable_indicator_aux (s := Set.Iic z) measurableSet_Iic hg
  have hf (z : ℝ) : Integrable (flag z) unitLaw :=
    integrable_indicator_aux (s := Set.Iic z) measurableSet_Iic
      (integrable_const (μ := unitLaw) (1 : ℝ))
  have hd : Integrable (fun r => flag (P.lowerMass b) r - flag (P.lowerMass a) r)
      unitLaw := (hf _).sub (hf _)
  have hv : Integrable (fun r => initial (P.lowerMass b) v r -
      initial (P.lowerMass a) v r) unitLaw := (hi _).sub (hi _)
  have hs := initial_increment (P.lowerMass_mono hab) (g := v) (l := l) (u := u)
    (fun r hr hr' => h (P.inverseMass r) (P.le_inverseMass hr) (P.inverseMass_le hr'))
  have hl := integral_mono (hd.const_mul l) hv (fun r => (hs r).1)
  have hu := integral_mono hv (hd.const_mul u) (fun r => (hs r).2)
  rw [integral_const_mul, integral_sub (hf (P.lowerMass b)) (hf (P.lowerMass a)),
    integral_sub (hi (P.lowerMass b)) (hi (P.lowerMass a)),
    integral_flag _ (P.lowerMass_range b), integral_flag _ (P.lowerMass_range a)]
    at hl hu
  exact ⟨hl, hu⟩

def discrepancy (P : ScorePrice EReal) (g : EReal → ℝ) (x : EReal) : ℝ :=
  P.eval (initial x g) -
    (∫ r, initial (P.lowerMass x) (fun s => g (P.inverseMass s)) r ∂unitLaw)

theorem discrepancy_bot (P : ScorePrice EReal) (g : EReal → ℝ) :
    P.discrepancy g ⊥ = 0 := by
  have h₁ : initial (⊥ : EReal) g = (fun t => g ⊥ * flag (⊥ : EReal) t) := by
    funext t
    by_cases ht : t ≤ (⊥ : EReal)
    · have he : t = ⊥ := le_antisymm ht bot_le
      subst t
      simp [flag, initial_apply]
    · simp only [flag, initial_apply, ite_eq_right ht, mul_zero]
  have h₂ : initial (P.lowerMass ⊥) (fun s => g (P.inverseMass s)) =
      (fun r => g ⊥ * flag (P.lowerMass ⊥) r) := by
    funext r
    by_cases hr : r ≤ P.lowerMass ⊥
    · have he : P.inverseMass r = ⊥ := le_antisymm (P.inverseMass_le hr) bot_le
      simp only [flag, initial_apply, ite_eq_left hr, he, mul_one]
    · simp only [flag, initial_apply, ite_eq_right hr, mul_zero]
  unfold discrepancy
  rw [h₁, P.on_mul (flag_bdd _), h₂, integral_const_mul,
    integral_flag _ (P.lowerMass_range ⊥)]
  exact sub_self _

/-- Propagate an estimate along the entire extended real interval using
compactness and continuity. The propagation step is needed only on
intervals where the function oscillates within a prescribed band. -/
private theorem propagate (g : EReal → ℝ) (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) {R : EReal → Prop} (hbot : R ⊥)
    (step : ∀ (a b : EReal) (c : ℝ), a ≤ b →
      (∀ t, a ≤ t → t ≤ b → c - ε ≤ g t ∧ g t ≤ c + ε) → R a → R b) :
    R ⊤ := by
  let S : Set EReal := {t | R t}
  let x := sSup S
  let bad : Set EReal := {t | ε ≤ |g t - g x|}
  have hc : IsClosed bad := isClosed_le continuous_const (hg.sub continuous_const).abs
  have hgood : x ∉ bad := by
    change ¬ ε ≤ |g x - g x|
    rw [sub_self, abs_zero]
    exact not_le_of_gt hε
  have close (t : EReal) (ht : t ∉ bad) :
      g x - ε ≤ g t ∧ g t ≤ g x + ε := by
    have hlt : |g t - g x| < ε := lt_of_not_ge ht
    obtain ⟨hl, hu⟩ := abs_lt.mp hlt
    constructor <;> linarith only [hl, hu]
  have hx : R x := by
    by_cases he : x = ⊥
    · rw [he]
      exact hbot
    let L : Set EReal := {⊥} ∪ (Set.Iic x ∩ bad)
    have hL : IsCompact L :=
      (isClosed_singleton.union (isClosed_Iic.inter hc)).isCompact
    have hne : L.Nonempty := ⟨⊥, Or.inl rfl⟩
    obtain ⟨a, ha, hmax⟩ := hL.exists_isMaxOn hne continuous_id.continuousOn
    have hax : a < x := by
      rcases ha with ha | ⟨ha, hb⟩
      · have he' : a = ⊥ := ha
        rw [he']
        exact lt_of_le_of_ne bot_le (fun e => he e.symm)
      · exact lt_of_le_of_ne ha (fun e => hgood (e ▸ hb))
    have hex : ∃ b ∈ S, a < b := by
      by_contra hn
      have hxa : x ≤ a := sSup_le (fun b hb =>
        le_of_not_gt (fun h => hn ⟨b, hb, h⟩))
      exact (not_le_of_gt hax) hxa
    obtain ⟨b, hb, hab⟩ := hex
    refine step b x (g x) (le_sSup hb) ?_ hb
    intro t hbt htx
    apply close
    intro ht
    have hta : t ≤ a := hmax (show t ∈ L from Or.inr ⟨htx, ht⟩)
    exact (not_le_of_gt hab) (hbt.trans hta)
  by_cases he : x = ⊤
  · rw [← he]
    exact hx
  let U : Set EReal := {⊤} ∪ (Set.Ici x ∩ bad)
  have hU : IsCompact U :=
    (isClosed_singleton.union (isClosed_Ici.inter hc)).isCompact
  have hne : U.Nonempty := ⟨⊤, Or.inl rfl⟩
  obtain ⟨a, ha, hmin⟩ := hU.exists_isMinOn hne continuous_id.continuousOn
  have hxa : x < a := by
    rcases ha with ha | ⟨ha, hb⟩
    · have he' : a = ⊤ := ha
      rw [he']
      exact lt_of_le_of_ne le_top he
    · exact lt_of_le_of_ne ha (fun e => hgood (e.symm ▸ hb))
  obtain ⟨b, hxb, hba⟩ := exists_between hxa
  have hb : R b := by
    refine step x b (g x) hxb.le ?_ hx
    intro t hxt htb
    apply close
    intro ht
    have hat : a ≤ t := hmin (show t ∈ U from Or.inr ⟨hxt, ht⟩)
    exact (not_le_of_gt hba) (hat.trans htb)
  have hbx : b ≤ x := le_sSup (show b ∈ S from hb)
  exact ((not_le_of_gt hxb) hbx).elim

/-- The price and quantile integral have the same lower-interval
increments up to the local oscillation of a continuous integrand. -/
theorem discrepancy_bound (P : ScorePrice EReal) (g : EReal → ℝ)
    (hg : Continuous g) (hi : Integrable (fun r => g (P.inverseMass r)) unitLaw)
    {ε : ℝ} (hε : 0 < ε) :
    |P.discrepancy g ⊤| ≤ 2 * ε * P.lowerMass ⊤ := by
  refine propagate g hg hε
    (R := fun x => |P.discrepancy g x| ≤ 2 * ε * P.lowerMass x) ?_ ?_
  · rw [discrepancy_bot, abs_zero]
    exact mul_nonneg (mul_pos zero_lt_two hε).le (P.lowerMass_range ⊥).1
  · intro a b c hab h ha
    have hp := P.price_increment (ScoreBounded.of_continuous hg) hab h
    have hu := P.integral_increment hi hab h
    obtain ⟨h₁, h₂⟩ := abs_le.mp ha
    apply abs_le.mpr
    unfold discrepancy at h₁ h₂ ⊢
    constructor <;> linarith only [hp.1, hp.2, hu.1, hu.2, h₁, h₂]

/-- Push forward uniform probability by the inverse of the lower-interval
prices. The resulting Borel probability represents the original price on
every continuous function, with no continuity assumption on those prices. -/
theorem measure_representation (P : ScorePrice EReal) :
    ∃ μ : Measure EReal, IsProbabilityMeasure μ ∧
      ∀ f : EReal → ℝ, Continuous f → (∫ t, f t ∂μ) = P.eval f := by
  have hq : Measurable P.inverseMass := P.inverseMass_mono.measurable
  let μ := Measure.map P.inverseMass unitLaw
  have hμ : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine ⟨μ, hμ, ?_⟩
  intro f hf
  have hi : Integrable (fun r => f (P.inverseMass r)) unitLaw := by
    obtain ⟨M, _, hb⟩ := (ScoreBounded.of_continuous hf).abs_bound
    refine (integrable_const (μ := unitLaw) M).mono'
      (hf.measurable.comp hq).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun r => by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hb (P.inverseMass r))
  have hd : P.discrepancy f ⊤ = 0 := by
    by_contra hn
    have hp := abs_pos.mpr hn
    have h := P.discrepancy_bound f hf hi
      (show 0 < |P.discrepancy f ⊤| / 4 by linarith only [hp])
    rw [P.lowerMass_top] at h
    linarith only [hp, h]
  have he : initial (⊤ : EReal) f = f := by
    funext t
    simp [initial_apply]
  have hr : (∫ r, initial (1 : ℝ) (fun s => f (P.inverseMass s)) r ∂unitLaw) =
      ∫ r, f (P.inverseMass r) ∂unitLaw := by
    apply integral_congr_ae
    have h : ∀ᵐ r ∂unitLaw, r ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [h] with r hr
    rw [initial_apply, ite_eq_left hr.2]
  unfold discrepancy at hd
  rw [he, P.lowerMass_top, hr] at hd
  unfold μ
  rw [integral_map hq.aemeasurable hf.aestronglyMeasurable]
  exact (sub_eq_zero.mp hd).symm

end ScorePrice

namespace Lottery

/-- A common Borel probability on the extended real interval evaluates
all payoff lotteries, including unused deviations. -/
def value (μ : Measure EReal) (X : Lottery) : ℝ := ∫ t, X.score t ∂μ

def NoEndpoints (μ : Measure EReal) : Prop := μ {⊥} = 0 ∧ μ {⊤} = 0

theorem integrable_score (X : Lottery) (μ : Measure EReal) [IsFiniteMeasure μ] :
    Integrable X.score μ := by
  obtain ⟨M, _, hM⟩ := X.score_bounded.abs_bound
  refine (integrable_const (μ := μ) M).mono'
    X.continuous_score.aestronglyMeasurable ?_
  filter_upwards with t
  simpa only [Real.norm_eq_abs] using hM t

theorem value_conv (μ : Measure EReal) [IsProbabilityMeasure μ] (X Y : Lottery) :
    value μ (X.conv Y) = value μ X + value μ Y := by
  unfold value
  simp only [score_conv]
  exact integral_add (X.integrable_score μ) (Y.integrable_score μ)

theorem value_shift (μ : Measure EReal) [IsProbabilityMeasure μ] (X : Lottery) (c : ℝ) :
    value μ (X.shift c) = value μ X + c := by
  unfold value
  simp only [score_shift]
  rw [integral_add (X.integrable_score μ) (integrable_const c)]
  simp

theorem value_mono (μ : Measure EReal) [IsProbabilityMeasure μ]
    {X Y : Lottery} (h : ∀ t, X.score t ≤ Y.score t) : value μ X ≤ value μ Y := by
  exact integral_mono (X.integrable_score μ) (Y.integrable_score μ) h

/-- An endpoint advantage can outweigh a bounded disadvantage elsewhere.
The bound tracks the actual measure of the specified singleton. -/
theorem value_atom_bound (μ : Measure EReal) [IsProbabilityMeasure μ]
    (X Y : Lottery) (u : EReal) (m d : ℝ)
    (h : ∀ t, Y.score t - d ≤ X.score t)
    (hu : Y.score u - d + m ≤ X.score u) :
    value μ Y - d + (μ {u}).toReal * m ≤ value μ X := by
  let f : EReal → ℝ := Set.indicator {u} (fun _ => m)
  have hs : MeasurableSet ({u} : Set EReal) := measurableSet_singleton u
  have hi : Integrable f μ :=
    ScorePrice.integrable_indicator_aux hs (integrable_const (μ := μ) m)
  have hy : Integrable (fun t => Y.score t - d) μ :=
    (Y.integrable_score μ).sub (integrable_const d)
  have hle : ∀ t, Y.score t - d + f t ≤ X.score t := by
    intro t
    by_cases ht : t = u
    · subst t
      simpa [f] using hu
    · simpa [f, ht] using h t
  have hm : (∫ t, Y.score t - d + f t ∂μ) ≤ ∫ t, X.score t ∂μ :=
    integral_mono (hy.add hi) (X.integrable_score μ) hle
  have hf : (∫ t, f t ∂μ) = (μ {u}).toReal * m := by
    have he : f = (fun t => m * Set.indicator {u} (fun _ => (1 : ℝ)) t) := by
      funext t
      by_cases ht : t = u <;> simp [f, ht]
    rw [he, integral_const_mul, ScorePrice.integral_one_on μ hs, mul_comm]
  rw [integral_add hy hi, integral_sub (Y.integrable_score μ) (integrable_const d),
    hf] at hm
  simpa [value] using hm

end Lottery

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] {D : Domain I}

/-- The common-measure conclusion before exclusion of endpoint atoms
in the support branch. The measure is outside every game quantifier. -/
theorem lottery_measure [Nontrivial I] (S : Correspondence D)
    (gbit : D.mem (Game.bits I)) (A : S.Anonymous)
    (B : S.Brackets) (M : S.LotteryMonotone) :
    ∃ μ : Measure EReal, IsProbabilityMeasure μ ∧
      (S.EvaluatedSupport (Lottery.value μ) ∨
        ∃ β : ℝ, 0 ≤ β ∧ S.EvaluatedLogit (Lottery.value μ) β) := by
  obtain ⟨P, hP⟩ := S.lottery_price gbit A B M
  obtain ⟨μ, hμ, hr⟩ := P.measure_representation
  have he : Lottery.value μ = Lottery.priced P := by
    funext X
    exact hr X.score X.continuous_score
  refine ⟨μ, hμ, ?_⟩
  rw [he]
  exact hP

/-- The full lottery restriction includes absence of both endpoint atoms
in the branch permitting unsupported actions. -/
def LotteryRestriction (S : Correspondence D) : Prop :=
  (∃ μ : Measure EReal, IsProbabilityMeasure μ ∧ Lottery.NoEndpoints μ ∧
    S.EvaluatedSupport (Lottery.value μ)) ∨
  (∃ (μ : Measure EReal) (β : ℝ), IsProbabilityMeasure μ ∧ 0 ≤ β ∧
    S.EvaluatedLogit (Lottery.value μ) β)

end Correspondence

namespace Lottery

/-! Finite-support stochastic order. Construct a nonnegative combination
of upper-tail indicators agreeing with the utility on the union of the
supports. A constant term is allowed and cancels from the comparison. -/

theorem ev_congr (X : Lottery) {f g : ℝ → ℝ}
    (h : ∀ z, X.Hit z → f z = g z) : X.ev f = X.ev g :=
  le_antisymm (X.ev_mono (fun z hz => (h z hz).le))
    (X.ev_mono (fun z hz => (h z hz).symm.le))

theorem finite_hits (X : Lottery) : ∃ s : Finset ℝ, ∀ z, X.Hit z → z ∈ s := by
  obtain ⟨A, s, w, v, h⟩ := X.rep
  refine ⟨s.image v, ?_⟩
  intro z hz
  obtain ⟨a, ha, he⟩ := (h.hit_iff z).mp hz
  exact Finset.mem_image.mpr ⟨a, ha, he⟩

theorem joint_hits (X Y : Lottery) :
    ∃ s : Finset ℝ, ∀ z, X.Hit z ∨ Y.Hit z → z ∈ s := by
  obtain ⟨s, hs⟩ := X.finite_hits
  obtain ⟨t, ht⟩ := Y.finite_hits
  refine ⟨s ∪ t, ?_⟩
  intro z hz
  exact Finset.mem_union.mpr (hz.imp (hs z) (ht z))

private theorem tail_fit {X Y : Lottery} (h : ∀ t, X.tail t ≤ Y.tail t)
    (s : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x ≤ f y) :
    ∃ g : ℝ → ℝ, (∀ x ∈ s, g x = f x) ∧
      (∀ a ∈ s, (∀ z ∈ s, z ≤ a) → ∀ y, a ≤ y → g y = f a) ∧
      X.ev g ≤ Y.ev g := by
  classical
  revert hf
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hf
    by_cases hs : s.Nonempty
    · let a := s.max' hs
      have ha : a ∈ s := Finset.max'_mem s hs
      have hmax (x : ℝ) (hx : x ∈ s) : x ≤ a := Finset.le_max' s x hx
      let r := s.erase a
      have hsub : r ⊂ s := Finset.erase_ssubset ha
      have htop (x : ℝ) (hx : x ∈ s) (hm : ∀ z ∈ s, z ≤ x) : x = a :=
        le_antisymm (hmax x hx) (hm a ha)
      by_cases hr : r.Nonempty
      · let b := r.max' hr
        have hb : b ∈ r := Finset.max'_mem r hr
        have hbs : b ∈ s := hsub.1 hb
        have hba : b ≤ a := hmax b hbs
        have hbmax (x : ℝ) (hx : x ∈ r) : x ≤ b := Finset.le_max' r x hx
        obtain ⟨g, hg, hflat, hle⟩ := ih r hsub
          (fun x hx y hy hxy => hf x (hsub.1 hx) y (hsub.1 hy) hxy)
        let c := f a - f b
        have hc : 0 ≤ c := sub_nonneg.mpr (hf b hbs a ha hba)
        let k : ℝ → ℝ := fun x => g x + c * (if a ≤ x then 1 else 0)
        have hk (y : ℝ) (hy : a ≤ y) : k y = f a := by
          dsimp only [k, c]
          rw [hflat b hb hbmax y (hba.trans hy), ite_eq_left hy, mul_one]
          ring
        refine ⟨k, ?_, ?_, ?_⟩
        · intro x hx
          by_cases he : x = a
          · subst x
            exact hk a le_rfl
          · have hxr : x ∈ r := Finset.mem_erase.mpr ⟨he, hx⟩
            have hlt : x < a := lt_of_le_of_ne (hmax x hx) he
            simp only [k, hg x hxr, ite_eq_right (not_le_of_gt hlt), mul_zero, add_zero]
        · intro x hx hm y hy
          have he := htop x hx hm
          subst x
          exact hk y hy
        · unfold k
          rw [X.ev_add, Y.ev_add, X.ev_const_mul, Y.ev_const_mul]
          exact add_le_add hle (mul_le_mul_of_nonneg_left (h a) hc)
      · refine ⟨fun _ => f a, ?_, ?_, ?_⟩
        · intro x hx
          have he : x = a := by
            by_contra hn
            exact hr ⟨x, Finset.mem_erase.mpr ⟨hn, hx⟩⟩
          exact congrArg f he.symm
        · intro x hx hm y hy
          exact congrArg f (htop x hx hm).symm
        · rw [X.ev_const, Y.ev_const]
    · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro x hx
        exact (hs ⟨x, hx⟩).elim
      · intro x hx
        exact (hs ⟨x, hx⟩).elim
      · rw [X.ev_const, Y.ev_const]

theorem ev_le_on_of_tail {X Y : Lottery} (h : ∀ t, X.tail t ≤ Y.tail t)
    {s : Finset ℝ} (hs : ∀ z, X.Hit z ∨ Y.Hit z → z ∈ s)
    (f : ℝ → ℝ) (hf : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x ≤ f y) :
    X.ev f ≤ Y.ev f := by
  obtain ⟨g, hg, _, hle⟩ := tail_fit h s f hf
  calc
    X.ev f = X.ev g := X.ev_congr (fun z hz => (hg z (hs z (Or.inl hz))).symm)
    _ ≤ Y.ev g := hle
    _ = Y.ev f := Y.ev_congr (fun z hz => hg z (hs z (Or.inr hz)))

theorem ev_le_of_tail {X Y : Lottery} (h : ∀ t, X.tail t ≤ Y.tail t)
    (f : ℝ → ℝ) (hf : Monotone f) : X.ev f ≤ Y.ev f := by
  obtain ⟨s, hs⟩ := X.joint_hits Y
  exact ev_le_on_of_tail h hs f (fun _ _ _ _ hxy => hf hxy)

/-- A strict tail advantage at a single threshold gives a strict expected
utility advantage for every strictly increasing utility. -/
theorem ev_lt_of_dominates {X Y : Lottery} (h : Y.Dominates X)
    (f : ℝ → ℝ) (hf : StrictMono f) : X.ev f < Y.ev f := by
  obtain ⟨s, hs⟩ := X.joint_hits Y
  obtain ⟨t, ht⟩ := h.2
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, x < t → f x + c ≤ f t := by
    let r := s.filter (fun x => x < t)
    by_cases hr : r.Nonempty
    · let a := r.max' hr
      have ha : a ∈ r := Finset.max'_mem r hr
      have hat : a < t := (Finset.mem_filter.mp ha).2
      refine ⟨f t - f a, sub_pos.mpr (hf hat), ?_⟩
      intro x hx hxt
      have hxr : x ∈ r := Finset.mem_filter.mpr ⟨hx, hxt⟩
      have hxa : x ≤ a := Finset.le_max' r x hxr
      linarith only [hf.monotone hxa]
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx hxt
      exact (hr ⟨x, Finset.mem_filter.mpr ⟨hx, hxt⟩⟩).elim
  obtain ⟨c, hc, hgap⟩ := hc
  let g : ℝ → ℝ := fun x => f x - c * (if t ≤ x then 1 else 0)
  have hg (x : ℝ) (hx : x ∈ s) (y : ℝ) (_ : y ∈ s) (hxy : x ≤ y) :
      g x ≤ g y := by
    dsimp only [g]
    by_cases htx : t ≤ x
    · rw [ite_eq_left htx, ite_eq_left (htx.trans hxy)]
      exact sub_le_sub (hf.monotone hxy) le_rfl
    · rw [ite_eq_right htx, mul_zero, sub_zero]
      by_cases hty : t ≤ y
      · rw [ite_eq_left hty, mul_one]
        linarith only [hgap x hx (lt_of_not_ge htx), hf.monotone hty]
      · rw [ite_eq_right hty, mul_zero, sub_zero]
        exact hf.monotone hxy
  have he := ev_le_on_of_tail h.1 hs g hg
  unfold g at he
  rw [X.ev_sub, Y.ev_sub, X.ev_const_mul, Y.ev_const_mul] at he
  unfold tail at ht
  linarith only [he, mul_lt_mul_of_pos_left ht hc]

/-- A strictly increasing utility at each finite risk parameter. The
negative sign for negative parameters preserves the payoff ordering. -/
def utility (t x : ℝ) : ℝ :=
  if t = 0 then x else if 0 < t then Real.exp (t * x) else -Real.exp (t * x)

theorem utility_strict (t : ℝ) : StrictMono (utility t) := by
  intro x y hxy
  unfold utility
  rcases lt_trichotomy t 0 with ht | ht | ht
  · simp only [ite_eq_right ht.ne, ite_eq_right (not_lt_of_ge ht.le), neg_lt_neg_iff]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy ht)
  · simp only [ite_eq_left ht]
    exact hxy
  · simp only [ite_eq_right ht.ne', ite_eq_left ht]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy ht)

theorem utility_kReal (X : Lottery) (t : ℝ) :
    utility t (X.kReal t) = X.ev (utility t) := by
  change utility t (X.kReal t) = X.ev (fun x => utility t x)
  by_cases hz : t = 0
  · simp only [utility, kReal, ite_eq_left hz]
    rfl
  have he : Real.exp (t * X.kReal t) = X.mgf t := by
    rw [kReal, ite_eq_right hz, mul_div_cancel₀ _ hz, Real.exp_log (X.mgf_pos t)]
  by_cases ht : 0 < t
  · simp only [utility, ite_eq_right hz, ite_eq_left ht]
    exact he
  · simp only [utility, ite_eq_right hz, ite_eq_right ht, he]
    simpa only [neg_one_mul, mgf] using
      (X.ev_const_mul (-1) (fun x => Real.exp (t * x))).symm

theorem kReal_le_of_tail {X Y : Lottery} (h : ∀ u, X.tail u ≤ Y.tail u)
    (t : ℝ) : X.kReal t ≤ Y.kReal t := by
  apply (utility_strict t).le_iff_le.mp
  rw [X.utility_kReal, Y.utility_kReal]
  exact ev_le_of_tail h _ (utility_strict t).monotone

theorem kReal_lt_of_dominates {X Y : Lottery} (h : Y.Dominates X)
    (t : ℝ) : X.kReal t < Y.kReal t := by
  apply (utility_strict t).lt_iff_lt.mp
  rw [X.utility_kReal, Y.utility_kReal]
  exact ev_lt_of_dominates h _ (utility_strict t)

theorem high_le_of_tail {X Y : Lottery} (h : ∀ t, X.tail t ≤ Y.tail t) :
    X.high ≤ Y.high := by
  apply le_of_not_gt
  intro hgt
  have hle := h X.high
  rw [Y.tail_zero_of_high_lt hgt] at hle
  exact (not_le_of_gt X.tail_high_pos) hle

theorem low_le_of_tail {X Y : Lottery} (h : ∀ t, X.tail t ≤ Y.tail t) :
    X.low ≤ Y.low := by
  apply le_of_not_gt
  intro hgt
  have hX : X.tail X.low = 1 := by
    unfold tail
    calc
      _ = X.ev (fun _ => 1) := X.ev_congr (fun z hz => ite_eq_left (X.low_le hz))
      _ = 1 := X.ev_const _
  have hY : Y.tail X.low < 1 := by
    unfold tail
    refine lt_of_lt_of_eq ?_ (Y.ev_const 1)
    apply Y.ev_strict
    · intro z _
      split <;> simp
    · refine ⟨Y.low, Y.low_hit, ?_⟩
      simp only [ite_eq_right (not_le_of_gt hgt), zero_lt_one]
  exact (not_le_of_gt hY) (hX.symm.le.trans (h X.low))

theorem score_le_of_tail {X Y : Lottery} (h : ∀ t, X.tail t ≤ Y.tail t)
    (u : EReal) : X.score u ≤ Y.score u := by
  induction u using EReal.rec with
  | bot => simpa only [score_bot] using low_le_of_tail h
  | coe t => simpa only [score_coe] using kReal_le_of_tail h t
  | top => simpa only [score_top] using high_le_of_tail h

theorem value_le_of_dominates (μ : Measure EReal) [IsProbabilityMeasure μ]
    {X Y : Lottery} (h : Y.Dominates X) : value μ X ≤ value μ Y :=
  value_mono μ (score_le_of_tail h.1)

end Lottery

namespace Mixed

variable {I : Type} [Fintype I] [DecidableEq I] {G : Game I}

/-- A coupled payoff bound on actual opposing support extends to every
entropic score, even when the deviation action itself is unused. -/
theorem draw_score_le (p : Mixed G) (i : I) (a b : G.A i) (c : ℝ)
    (h : ∀ x : G.Pure, 0 < p.mass x → G.outcome i a x ≤ G.outcome i b x + c)
    (t : EReal) : (p.draw i a).score t ≤ (p.draw i b).score t + c := by
  rw [← Lottery.score_shift]
  apply Lottery.score_le_of_tail
  intro u
  change p.law i a (fun z => if u ≤ z then 1 else 0) ≤
    p.law i b (fun z => if u ≤ z + c then 1 else 0)
  unfold law
  refine Finset.sum_le_sum ?_
  intro x _
  rcases (p.mass_nonneg x).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul, le_refl]
  · apply mul_le_mul_of_nonneg_left _ hp.le
    change (if u ≤ G.outcome i a x then (1 : ℝ) else 0) ≤
      (if u ≤ G.outcome i b x + c then (1 : ℝ) else 0)
    by_cases hx : u ≤ G.outcome i a x
    · simp only [ite_eq_left hx, ite_eq_left (hx.trans (h x hp)), le_refl]
    · rw [ite_eq_right hx]
      split <;> simp

theorem draw_value_le (p : Mixed G) (μ : Measure EReal) [IsProbabilityMeasure μ]
    (i : I) (a b : G.A i) (c : ℝ)
    (h : ∀ x : G.Pure, 0 < p.mass x → G.outcome i a x ≤ G.outcome i b x + c) :
    Lottery.value μ (p.draw i a) ≤ Lottery.value μ (p.draw i b) + c := by
  rw [← Lottery.value_shift]
  apply Lottery.value_mono
  intro t
  rw [Lottery.score_shift]
  exact p.draw_score_le i a b c h t

end Mixed
end
end FE073




























namespace FE073
noncomputable section
open MeasureTheory

namespace Mixed

variable {I : Type} [Fintype I] [DecidableEq I] {G : Game I}

omit [DecidableEq I] in
theorem prob_pos_of_mass (p : Mixed G) (v : G.Pure) (hv : 0 < p.mass v)
    (i : I) : 0 < p.prob i (v i) := by
  rcases (p.nonneg i (v i)).eq_or_lt with he | hp
  · have hz : p.mass v = 0 := by
      unfold mass
      exact Finset.prod_eq_zero (Finset.mem_univ i) he.symm
    exact (hv.ne' hz).elim
  · exact hp

/-- Every supported action occurs in a positive-mass realization of the
independent profile, even when other coordinates have incomplete support. -/
theorem exists_mass_at (p : Mixed G) (i : I) (a : G.A i)
    (ha : 0 < p.prob i a) : ∃ v : G.Pure, 0 < p.mass v ∧ v i = a := by
  obtain ⟨x, hx⟩ := p.exists_mass_pos
  refine ⟨Function.update x i a, ?_, by simp⟩
  unfold mass
  refine Finset.prod_pos ?_
  intro j _
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    exact ha
  · rw [Function.update_of_ne hj]
    exact p.prob_pos_of_mass x hx j

end Mixed

/-! A skew-symmetric three-action game obstructs endpoint atoms in the
support branch. All arguments allow asymmetric selections. We use the
number of players as a slightly loose uniform bound on ordinary losses. -/
namespace Endpoint

inductive Hand where
  | X
  | Y
  | Z

open Hand

instance : Nonempty Hand := ⟨X⟩

instance : Fintype Hand := by
  classical
  refine ⟨{X, Y, Z}, ?_⟩
  intro a
  cases a <;> simp

def row (m : ℝ) : Hand → Hand → ℝ
  | X, X => 0
  | X, Y => m
  | X, Z => -1
  | Y, X => -m
  | Y, Y => 0
  | Y, Z => 1
  | Z, X => 1
  | Z, Y => -1
  | Z, Z => 0

theorem row_skew (m : ℝ) (a b : Hand) : row m a b = -row m b a := by
  cases a <;> cases b <;> simp [row]

theorem row_diag (m : ℝ) (a : Hand) : row m a a = 0 := by
  cases a <;> rfl

def arena (I : Type) [Fintype I] (m : ℝ) : Game I := Game.duel I (row m)

theorem symmetric (I : Type) [Fintype I] (m : ℝ) : (arena I m).Symmetric :=
  Game.duel_symmetric (row m)

theorem zeroSum (I : Type) [Fintype I] (m : ℝ) : (arena I m).ZeroSum :=
  Game.duel_zeroSum (row m) (row_skew m)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_rule (m : ℝ) (i : I) (a : Hand) (v : I → Hand) :
    (arena I m).outcome i a v =
      ∑ j : I, if j = i then 0 else row m a (v j) := by
  change (∑ j : I, row m (Function.update v i a i) (Function.update v i a j)) = _
  rw [Function.update_self]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : j = i
  · subst j
    simp [row_diag]
  · rw [Function.update_of_ne hj, ite_eq_right hj]

variable {m : ℝ}

theorem X_lower (hm : 1 ≤ m) (c : Hand) : -1 ≤ row m X c := by
  cases c <;> simp only [row] <;> linarith only [hm]

theorem Z_lower (m : ℝ) (c : Hand) : -1 ≤ row m Z c := by
  cases c <;> simp only [row] <;> linarith

theorem other_upper (hm : 1 ≤ m) (b : Hand) (hb : b ≠ X) (c : Hand) :
    row m b c ≤ 1 := by
  cases b with
  | X => exact (hb rfl).elim
  | Y => cases c <;> simp only [row] <;> linarith only [hm]
  | Z => cases c <;> simp only [row] <;> linarith only [hm]

/-- Best response on support for this particular game, with all three
pure deviations available to every player. -/
def Best (μ : Measure EReal) (p : Mixed (arena I m)) : Prop :=
  ∀ (i : I) (a b : Hand), 0 < p.prob i b →
    Lottery.value μ (p.draw i a) ≤ Lottery.value μ (p.draw i b)

variable {μ : Measure EReal} [IsProbabilityMeasure μ]
    {p : Mixed (arena I m)}

theorem score_lower (p : Mixed (arena I m)) (i : I) (a : Hand)
    (ha : ∀ c, -1 ≤ row m a c) (t : EReal) :
    -(Fintype.card I : ℝ) ≤ (p.draw i a).score t := by
  refine le_trans ?_ ((p.draw i a).score_bounds t).1
  obtain ⟨v, _, hv⟩ := (p.draw_hit i a _).mp (p.draw i a).low_hit
  refine le_trans ?_ ((sum_rule m i a v).symm.trans hv).le
  calc
    _ = ∑ _j : I, (-1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro j _
      by_cases hj : j = i
      · rw [ite_eq_left hj]
        linarith
      · rw [ite_eq_right hj]
        exact ha (v j)

theorem score_upper (p : Mixed (arena I m)) (i : I) (b : Hand)
    (hb : ∀ c, row m b c ≤ 1) (t : EReal) :
    (p.draw i b).score t ≤ (Fintype.card I : ℝ) := by
  refine le_trans ((p.draw i b).score_bounds t).2 ?_
  obtain ⟨v, _, hv⟩ := (p.draw_hit i b _).mp (p.draw i b).high_hit
  refine le_trans (hv.symm.trans (sum_rule m i b v)).le ?_
  calc
    _ ≤ ∑ _j : I, (1 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro j _
      by_cases hj : j = i
      · rw [ite_eq_left hj]
        exact zero_le_one
      · rw [ite_eq_right hj]
        exact hb (v j)
    _ = _ := by simp

/-- A single opponent using Y supplies a positive-probability realization
of the large positive payoff for X. -/
theorem high_X (p : Mixed (arena I m)) (hm : 1 ≤ m) (i j : I)
    (hji : j ≠ i) (hy : 0 < p.prob j Y) :
    m - (Fintype.card I : ℝ) ≤ (p.draw i X).score ⊤ := by
  obtain ⟨v, hv, he⟩ := p.exists_mass_at j Y hy
  have hh : (p.draw i X).Hit ((arena I m).outcome i X v) :=
    (p.draw_hit i X _).mpr ⟨v, hv, rfl⟩
  rw [Lottery.score_top]
  refine le_trans ?_ ((p.draw i X).le_high hh)
  refine le_trans ?_ (sum_rule m i X v).symm.le
  calc
    _ = ∑ k : I, ((if k = j then m else 0) - 1) := by
      rw [Finset.sum_sub_distrib]
      simp
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro k _
      by_cases hk : k = j
      · subst k
        have hej : (v j : Hand) = Y := he
        rw [ite_eq_left rfl, ite_eq_right hji, hej]
        simp only [row]
        linarith
      · rw [ite_eq_right hk]
        by_cases hki : k = i
        · rw [ite_eq_left hki]
          linarith
        · rw [ite_eq_right hki]
          linarith only [X_lower hm (v k)]

/-- A single opponent using X supplies the large loss for Y. -/
theorem low_Y (p : Mixed (arena I m)) (hm : 1 ≤ m) (i j : I)
    (hji : j ≠ i) (hx : 0 < p.prob j X) :
    (p.draw i Y).score ⊥ ≤ (Fintype.card I : ℝ) - m := by
  obtain ⟨v, hv, he⟩ := p.exists_mass_at j X hx
  have hh : (p.draw i Y).Hit ((arena I m).outcome i Y v) :=
    (p.draw_hit i Y _).mpr ⟨v, hv, rfl⟩
  rw [Lottery.score_bot]
  refine le_trans ((p.draw i Y).low_le hh) ?_
  refine le_trans (sum_rule m i Y v).le ?_
  calc
    _ ≤ ∑ k : I, ((1 : ℝ) - (if k = j then m else 0)) := by
      refine Finset.sum_le_sum ?_
      intro k _
      by_cases hk : k = j
      · subst k
        have hej : (v j : Hand) = X := he
        rw [ite_eq_left rfl, ite_eq_right hji, hej]
        simp only [row]
        linarith
      · rw [ite_eq_right hk, sub_zero]
        by_cases hki : k = i
        · rw [ite_eq_left hki]
          exact zero_le_one
        · rw [ite_eq_right hki]
          exact other_upper hm Y (by intro e; cases e) (v k)
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp

/-- Either a large endpoint gain for the deviation or a large endpoint
loss for the supported action contradicts the support restriction. -/
theorem Best.blocks (h : Best μ p) (u : EReal)
    (hbig : 2 * (Fintype.card I : ℝ) < (μ {u}).toReal * m)
    (i : I) (a b : Hand) (ha : ∀ c, -1 ≤ row m a c)
    (hb : ∀ c, row m b c ≤ 1)
    (he : m - (Fintype.card I : ℝ) ≤ (p.draw i a).score u ∨
      (p.draw i b).score u ≤ (Fintype.card I : ℝ) - m) :
    ¬ 0 < p.prob i b := by
  intro hp
  have hl := score_lower p i a ha
  have hu := score_upper p i b hb
  have hv := Lottery.value_atom_bound μ (p.draw i a) (p.draw i b) u m
    (2 * (Fintype.card I : ℝ))
    (fun t => by linarith only [hl t, hu t])
    (by rcases he with he | he <;> linarith only [hl u, hu u, he])
  linarith only [hv, hbig, h i a b hp]

variable [Nontrivial I]

/-- A uniform unit improvement against every supported opposing action
excludes the inferior action. At least one distinct opponent exists. -/
theorem Best.excludes (h : Best μ p) (i : I) (a b : Hand)
    (hr : ∀ j : I, j ≠ i → ∀ c : Hand, 0 < p.prob j c →
      row m b c + 1 ≤ row m a c) : ¬ 0 < p.prob i b := by
  intro hp
  obtain ⟨j, hji⟩ := exists_ne i
  have hv := p.draw_value_le μ i b a (-1) (by
    intro v hmass
    refine le_trans (sum_rule m i b v).le
      (le_trans ?_ (add_le_add (sum_rule m i a v).symm.le (le_refl (-1 : ℝ))))
    calc
      _ ≤ ∑ k : I, ((if k = i then 0 else row m a (v k)) -
          (if k = j then 1 else 0)) := by
        refine Finset.sum_le_sum ?_
        intro k _
        by_cases hki : k = i
        · subst k
          simp [Ne.symm hji]
        · have hk := hr k hki (v k) (p.prob_pos_of_mass v hmass k)
          simp only [ite_eq_right hki]
          by_cases hkj : k = j
          · rw [ite_eq_left hkj]
            linarith only [hk]
          · rw [ite_eq_right hkj]
            linarith only [hk]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp only [sub_eq_add_neg]
        simp)
  linarith only [hv, h i a b hp]

/-- Both exceptional actions must occur somewhere. The users need not
be the same player, and no symmetry of their strategies is assumed. -/
theorem Best.presence (h : Best μ p) (hm : 1 ≤ m) :
    (∃ i : I, 0 < p.prob i X) ∧ (∃ i : I, 0 < p.prob i Y) := by
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  obtain ⟨v, hv⟩ := p.exists_mass_pos
  obtain ⟨a, ha⟩ : ∃ a : Hand, 0 < p.prob i a :=
    ⟨v i, p.prob_pos_of_mass v hv i⟩
  constructor
  · by_contra hx
    have nz (k : I) : ¬ 0 < p.prob k Z := by
      apply h.excludes k Y Z
      intro j _ c hc
      cases c with
      | X => exact (hx ⟨j, hc⟩).elim
      | Y => simp only [row]; linarith
      | Z => simp only [row]; linarith
    have ny (k : I) : ¬ 0 < p.prob k Y := by
      apply h.excludes k X Y
      intro j _ c hc
      cases c with
      | X => exact (hx ⟨j, hc⟩).elim
      | Y => simp only [row]; linarith only [hm]
      | Z => exact (nz j hc).elim
    cases a with
    | X => exact hx ⟨i, ha⟩
    | Y => exact ny i ha
    | Z => exact nz i ha
  · by_contra hy
    have nx (k : I) : ¬ 0 < p.prob k X := by
      apply h.excludes k Z X
      intro j _ c hc
      cases c with
      | X => simp only [row]; linarith
      | Y => exact (hy ⟨j, hc⟩).elim
      | Z => simp only [row]; linarith
    have nz (k : I) : ¬ 0 < p.prob k Z := by
      apply h.excludes k Y Z
      intro j _ c hc
      cases c with
      | X => exact (nx j hc).elim
      | Y => exact (hy ⟨j, hc⟩).elim
      | Z => simp only [row]; linarith
    cases a with
    | X => exact nx i ha
    | Y => exact hy ⟨i, ha⟩
    | Z => exact nz i ha

/-- With a sufficiently large maximum bonus, every opponent of a user
of Y must play X. That user then has a strict improvement to Z. -/
theorem Best.impossible_top (h : Best μ p) (hm : 1 ≤ m)
    (hbig : 2 * (Fintype.card I : ℝ) < (μ {⊤}).toReal * m) : False := by
  obtain ⟨j, hj⟩ := (h.presence hm).2
  refine h.excludes j Z Y ?_ hj
  intro i hij c hc
  have he : c = X := by
    by_contra hne
    exact h.blocks ⊤ hbig i X c (X_lower hm) (other_upper hm c hne)
      (Or.inl (high_X p hm i j (Ne.symm hij) hj)) hc
  subst c
  simp only [row]
  linarith only [hm]

/-- With a sufficiently large minimum penalty, no two distinct players
can use X and Y respectively. Their common user faces only Z and must
strictly prefer Y to X. -/
theorem Best.impossible_bot (h : Best μ p) (hm : 1 ≤ m)
    (hbig : 2 * (Fintype.card I : ℝ) < (μ {⊥}).toReal * m) : False := by
  have same (i j : I) (hy : 0 < p.prob i Y) (hx : 0 < p.prob j X) : j = i := by
    by_contra hji
    exact h.blocks ⊥ hbig i Z Y (Z_lower m)
      (other_upper hm Y (by intro e; cases e))
      (Or.inr (low_Y p hm i j hji hx)) hy
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := h.presence hm
  have he := same i j hi hj
  subst j
  refine h.excludes i Y X ?_ hj
  intro k hki c hc
  cases c with
  | X => exact (hki (same i k hi hc)).elim
  | Y => exact (hki (same k i hc hj).symm).elim
  | Z => simp only [row]; linarith

theorem scale_for_atom (μ : Measure EReal) [IsProbabilityMeasure μ]
    (u : EReal) (d : ℝ) (hu : μ {u} ≠ 0) :
    ∃ m : ℝ, 1 ≤ m ∧ d < (μ {u}).toReal * m := by
  have hw : 0 < (μ {u}).toReal :=
    ENNReal.toReal_pos hu (measure_ne_top μ {u})
  refine ⟨max 1 (d / (μ {u}).toReal + 1), le_max_left _ _, ?_⟩
  rw [mul_comm]
  apply (div_lt_iff₀ hw).mp
  exact lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_max_right _ _)

end Endpoint

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
    {D : Domain I}

/-- Nonemptiness at all scales of the same three-action game excludes
both endpoint atoms for any measure supporting every selection. -/
theorem support_noEndpoints (S : Correspondence D)
    (games : ∀ m : ℝ, D.mem (Endpoint.arena I m))
    {μ : Measure EReal} [IsProbabilityMeasure μ]
    (h : S.EvaluatedSupport (Lottery.value μ)) : Lottery.NoEndpoints μ := by
  have has (m : ℝ) : ∃ p : Mixed (Endpoint.arena I m), Endpoint.Best μ p := by
    obtain ⟨p, hp⟩ := S.inhabited _ (games m)
    exact ⟨p, h _ (games m) p hp⟩
  constructor
  · by_contra hb
    obtain ⟨m, hm, hbig⟩ := Endpoint.scale_for_atom μ ⊥
      (2 * (Fintype.card I : ℝ)) hb
    obtain ⟨p, hp⟩ := has m
    exact hp.impossible_bot hm hbig
  · by_contra ht
    obtain ⟨m, hm, hbig⟩ := Endpoint.scale_for_atom μ ⊤
      (2 * (Fintype.card I : ℝ)) ht
    obtain ⟨p, hp⟩ := has m
    exact hp.impossible_top hm hbig

/-- Common-measure necessity, including the endpoint restriction in the
support branch. The selection correspondence is quantified on its entire
domain, and the calibration games belong to both domains of interest. -/
theorem lottery_restriction (S : Correspondence D)
    (bits : D.mem (Game.bits I))
    (games : ∀ m : ℝ, D.mem (Endpoint.arena I m))
    (A : S.Anonymous) (B : S.Brackets) (M : S.LotteryMonotone) :
    S.LotteryRestriction := by
  obtain ⟨μ, hμ, hs⟩ := S.lottery_measure bits A B M
  let _ : IsProbabilityMeasure μ := hμ
  rcases hs with hs | ⟨β, hβ, hl⟩
  · exact Or.inl ⟨μ, hμ, S.support_noEndpoints games hs, hs⟩
  · exact Or.inr ⟨μ, β, hμ, hβ, hl⟩

end Correspondence

theorem lottery_symmetric (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence (symmetricDomain I)) (A : S.Anonymous)
    (B : S.Brackets) (M : S.LotteryMonotone) : S.LotteryRestriction :=
  S.lottery_restriction (Game.bits_symmetric I) (Endpoint.symmetric I) A B M

theorem lottery_zeroSum (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence (zeroSumDomain I)) (A : S.Anonymous)
    (B : S.Brackets) (M : S.LotteryMonotone) : S.LotteryRestriction :=
  S.lottery_restriction (Game.bits_zeroSum I) (Endpoint.zeroSum I) A B M

theorem lottery_intersection (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence ((symmetricDomain I).inter (zeroSumDomain I)))
    (A : S.Anonymous) (B : S.Brackets) (M : S.LotteryMonotone) :
    S.LotteryRestriction :=
  S.lottery_restriction ⟨Game.bits_symmetric I, Game.bits_zeroSum I⟩
    (fun m => ⟨Endpoint.symmetric I m, Endpoint.zeroSum I m⟩) A B M

end
end FE073




namespace FE073
noncomputable section
open MeasureTheory Filter

namespace Lottery

/-- Positive probability assigned to finite risk parameters, including zero. -/
def HasFiniteMass (μ : Measure EReal) : Prop :=
  μ {t : EReal | t ≠ ⊥ ∧ t ≠ ⊤} ≠ 0

theorem NoEndpoints.hasFiniteMass {μ : Measure EReal} [IsProbabilityMeasure μ]
    (h : NoEndpoints μ) : HasFiniteMass μ := by
  intro hz
  have hs : (Set.univ : Set EReal) ⊆
      ({⊥} ∪ {⊤}) ∪ {t : EReal | t ≠ ⊥ ∧ t ≠ ⊤} := by
    intro t _
    by_cases hb : t = ⊥
    · exact Or.inl (Or.inl hb)
    by_cases ht : t = ⊤
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ⟨hb, ht⟩
  have he := measure_mono_null hs (measure_union_null (measure_union_null h.1 h.2) hz)
  rw [measure_univ] at he
  exact one_ne_zero he

/-- Strict stochastic dominance strictly improves the integrated evaluation
whenever the finite parameters have positive measure. -/
theorem value_lt_of_dominates (μ : Measure EReal) [IsProbabilityMeasure μ]
    (hm : HasFiniteMass μ) {X Y : Lottery} (h : Y.Dominates X) :
    value μ X < value μ Y := by
  refine lt_of_le_of_ne (value_le_of_dominates μ h) ?_
  intro he
  have hi : Integrable (fun t => Y.score t - X.score t) μ :=
    (Y.integrable_score μ).sub (X.integrable_score μ)
  have hp : 0 ≤ᵐ[μ] (fun t => Y.score t - X.score t) := by
    filter_upwards with t
    exact sub_nonneg.mpr (score_le_of_tail h.1 t)
  have hz : (fun t => Y.score t - X.score t) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hp hi).mp
    rw [integral_sub (Y.integrable_score μ) (X.integrable_score μ)]
    exact sub_eq_zero.mpr he.symm
  have hn : ∀ᵐ t ∂μ, ¬ (t ≠ ⊥ ∧ t ≠ ⊤) := by
    filter_upwards [hz] with t ht
    change Y.score t - X.score t = 0 at ht
    intro hf
    simp only [score, ite_eq_right hf.1, ite_eq_right hf.2] at ht
    exact (sub_pos.mpr (kReal_lt_of_dominates h t.toReal)).ne' ht
  apply hm
  simpa only [not_not] using ae_iff.mp hn

/-- A measure concentrated on the two infinities cannot distinguish laws
with the same positive-probability support extrema. -/
theorem value_eq_of_no_finite_mass (μ : Measure EReal)
    (hm : ¬ HasFiniteMass μ) {X Y : Lottery}
    (hl : X.low = Y.low) (hh : X.high = Y.high) : value μ X = value μ Y := by
  have hz : μ {t : EReal | t ≠ ⊥ ∧ t ≠ ⊤} = 0 := by
    by_contra hn
    exact hm hn
  have he : ∀ᵐ t ∂μ, ¬ (t ≠ ⊥ ∧ t ≠ ⊤) := by
    apply ae_iff.mpr
    simpa only [not_not] using hz
  unfold value
  apply integral_congr_ae
  filter_upwards [he] with t ht
  by_cases hb : t = ⊥
  · subst t
    simpa only [score_bot] using hl
  have hu : t = ⊤ := by
    by_contra hn
    exact ht ⟨hb, hn⟩
  subst t
  simpa only [score_top] using hh

def Adds (V : Lottery → ℝ) : Prop :=
  ∀ X Y : Lottery, V (X.conv Y) = V X + V Y

theorem value_adds (μ : Measure EReal) [IsProbabilityMeasure μ] :
    Adds (value μ) := value_conv μ

end Lottery

namespace Mixed

variable {I : Type} [Fintype I] [DecidableEq I] {G H : Game I}

/-- Every menu action of every player is used. -/
def FullSupport (p : Mixed G) : Prop := ∀ i a, 0 < p.prob i a

omit [DecidableEq I] in
theorem FullSupport.mass_pos {p : Mixed G} (hp : p.FullSupport) (x : G.Pure) :
    0 < p.mass x := by
  unfold mass
  exact Finset.prod_pos (fun i _ => hp i (x i))

/-- Weak statewise improvement with a strict improvement at a realization
of positive mass gives strict first-order stochastic dominance. -/
theorem strictFOSD_of_weak (p : Mixed G) (i : I) (a b : G.A i)
    (h : ∀ x : G.Pure, G.outcome i b x ≤ G.outcome i a x)
    (hs : ∃ x : G.Pure, 0 < p.mass x ∧ G.outcome i b x < G.outcome i a x) :
    p.StrictFOSD i a b := by
  have ht (t : ℝ) (x : G.Pure) :
      p.mass x * (if t ≤ G.outcome i b x then 1 else 0) ≤
      p.mass x * (if t ≤ G.outcome i a x then 1 else 0) := by
    apply mul_le_mul_of_nonneg_left _ (p.mass_nonneg x)
    by_cases hb : t ≤ G.outcome i b x
    · simp only [ite_eq_left hb, ite_eq_left (hb.trans (h x)), le_refl]
    · rw [ite_eq_right hb]
      split <;> simp
  constructor
  · intro t
    unfold tail law
    exact Finset.sum_le_sum (fun x _ => ht t x)
  · obtain ⟨x, hx, hlt⟩ := hs
    refine ⟨G.outcome i a x, ?_⟩
    unfold tail law
    refine Finset.sum_lt_sum (fun y _ => ht _ y) ⟨x, Finset.mem_univ x, ?_⟩
    simp only [ite_eq_right (not_le_of_gt hlt), ite_eq_left le_rfl, mul_zero, mul_one]
    exact hx

/-- A single profile meets the support condition for an evaluation V. -/
def ValueBest (p : Mixed G) (V : Lottery → ℝ) : Prop :=
  ∀ (i : I) (a b : G.A i), 0 < p.prob i b → V (p.draw i a) ≤ V (p.draw i b)

/-- A single profile meets the logit condition for an evaluation V. -/
def ValueLogit (p : Mixed G) (V : Lottery → ℝ) (β : ℝ) : Prop :=
  ∀ (i : I) (a : G.A i), p.prob i a =
    Real.exp (β * V (p.draw i a)) / (∑ b, Real.exp (β * V (p.draw i b)))

variable {p : Mixed G} {q : Mixed H} {V : Lottery → ℝ} {β : ℝ}

theorem ValueBest.order (hp : p.ValueBest V) (i : I) (a b : G.A i)
    (h : V (p.draw i b) < V (p.draw i a)) : p.prob i b ≤ p.prob i a := by
  have hz : p.prob i b ≤ 0 :=
    le_of_not_gt (fun hb => (not_le_of_gt h) (hp i a b hb))
  exact hz.trans (p.nonneg i a)

theorem ValueLogit.full (hp : p.ValueLogit V β) : p.FullSupport := by
  intro i a
  rw [hp i a]
  exact div_pos (Real.exp_pos _) (expSum_pos (fun b => β * V (p.draw i b)))

theorem ValueLogit.odds (hp : p.ValueLogit V β) (i : I) (a b : G.A i) :
    p.prob i a = Real.exp (β * (V (p.draw i a) - V (p.draw i b))) * p.prob i b := by
  rw [hp i a, hp i b, mul_sub, Real.exp_sub, ← mul_div_assoc,
    div_mul_cancel₀ _ (Real.exp_pos _).ne']

theorem ValueLogit.order (hp : p.ValueLogit V β) (hβ : 0 ≤ β)
    (i : I) (a b : G.A i) (h : V (p.draw i b) ≤ V (p.draw i a)) :
    p.prob i b ≤ p.prob i a := by
  rw [hp i b, hp i a]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hβ))
    (expSum_pos (fun c => β * V (p.draw i c))).le

theorem ValueLogit.strict_order (hp : p.ValueLogit V β) (hβ : 0 < β)
    (i : I) (a b : G.A i) (h : V (p.draw i b) < V (p.draw i a)) :
    p.prob i b < p.prob i a := by
  rw [hp i b, hp i a]
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hβ))
    (expSum_pos (fun c => β * V (p.draw i c)))

/-- Independent additivity gives product closure of the support family. -/
theorem ValueBest.tensor (hp : p.ValueBest V) (hq : q.ValueBest V)
    (hV : Lottery.Adds V) : (p.tensor q).ValueBest V := by
  rintro i ⟨a, c⟩ ⟨b, d⟩ h
  change 0 < p.prob i b * q.prob i d at h
  have hb := pos_of_mul_pos_left h (q.nonneg i d)
  have hd := pos_of_mul_pos_right h (p.nonneg i b)
  rw [draw_tensor, draw_tensor, hV _ _, hV _ _]
  exact add_le_add (hp i a b hb) (hq i c d hd)

/-- Independent additivity gives product closure with the same precision. -/
theorem ValueLogit.tensor (hp : p.ValueLogit V β) (hq : q.ValueLogit V β)
    (hV : Lottery.Adds V) : (p.tensor q).ValueLogit V β := by
  intro i z
  refine normalizeLogit ((p.tensor q).prob i) (fun a => V ((p.tensor q).draw i a))
    β ((p.tensor q).total i) ?_ z
  rintro ⟨a, c⟩ ⟨b, d⟩ _
  rw [draw_tensor, draw_tensor, hV _ _, hV _ _]
  change p.prob i a * q.prob i c =
    Real.exp (β * (V (p.draw i a) + V (q.draw i c) -
      (V (p.draw i b) + V (q.draw i d)))) * (p.prob i b * q.prob i d)
  have he : β * (V (p.draw i a) + V (q.draw i c) -
      (V (p.draw i b) + V (q.draw i d))) =
      β * (V (p.draw i a) - V (p.draw i b)) +
      β * (V (q.draw i c) - V (q.draw i d)) := by ring
  rw [hp.odds i a b, hq.odds i c d, he, Real.exp_add]
  ring

theorem valueBest_rename_iff (p : Mixed G) (σ : Equiv.Perm I) (V : Lottery → ℝ) :
    (p.rename σ).ValueBest V ↔ p.ValueBest V := by
  have hd (j : I) : (p.rename σ).draw j = p.draw (σ j) :=
    funext (fun a => p.draw_rename σ j a)
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := σ.surjective i
    have hj := h j
    rw [hd j] at hj
    exact hj
  · intro h j
    rw [hd j]
    exact h (σ j)

theorem valueLogit_rename_iff (p : Mixed G) (σ : Equiv.Perm I)
    (V : Lottery → ℝ) (β : ℝ) :
    (p.rename σ).ValueLogit V β ↔ p.ValueLogit V β := by
  have hd (j : I) : (p.rename σ).draw j = p.draw (σ j) :=
    funext (fun a => p.draw_rename σ j a)
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := σ.surjective i
    have hj := h j
    rw [hd j] at hj
    exact hj
  · intro h j
    rw [hd j]
    exact h (σ j)

end Mixed

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] {D : Domain I}
    {S : Correspondence D}

theorem ExpectedRestriction.monotone (h : S.ExpectedRestriction) :
    S.PayoffMonotone := by
  intro G g p hp i a b hab
  rcases h with hn | ⟨β, hβ, hl⟩
  · exact (hn G g p hp i).monotone a b hab
  · exact (hl G g p hp i).monotone hβ a b hab

theorem PayoffMonotone.lottery (h : S.PayoffMonotone) : S.LotteryMonotone := by
  intro G g p hp i a b hab
  have hd := (p.draw_dominates i a b).mpr hab
  exact h G g p hp i a b (Lottery.ev_lt_of_dominates hd id strictMono_id)

/-- The lottery restriction is sufficient for stochastic payoff monotonicity
for every selection of the correspondence. -/
theorem LotteryRestriction.monotone (h : S.LotteryRestriction) :
    S.LotteryMonotone := by
  intro G g p hp i a b hab
  have hd := (p.draw_dominates i a b).mpr hab
  rcases h with ⟨μ, hμ, hn, hs⟩ | ⟨μ, β, hμ, hβ, hl⟩
  · let _ : IsProbabilityMeasure μ := hμ
    have hv : p.ValueBest (Lottery.value μ) := hs G g p hp
    exact hv.order i a b (Lottery.value_lt_of_dominates μ hn.hasFiniteMass hd)
  · let _ : IsProbabilityMeasure μ := hμ
    have hv : p.ValueLogit (Lottery.value μ) β := hl G g p hp
    exact hv.order hβ i a b (Lottery.value_le_of_dominates μ hd)

/-- Under this convention a strict lottery improvement requires a strict
increase in choice probability. -/
def StrictLotteryMonotone (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g →
    ∀ (i : I) (a b : G.A i), p.StrictFOSD i a b → p.prob i b < p.prob i a

def StrictLotteryRestriction (S : Correspondence D) : Prop :=
  ∃ (μ : Measure EReal) (β : ℝ), IsProbabilityMeasure μ ∧
    Lottery.HasFiniteMass μ ∧ 0 < β ∧ S.EvaluatedLogit (Lottery.value μ) β

theorem StrictLotteryRestriction.monotone (h : S.StrictLotteryRestriction) :
    S.StrictLotteryMonotone := by
  obtain ⟨μ, β, hμ, hm, hβ, hl⟩ := h
  let _ : IsProbabilityMeasure μ := hμ
  intro G g p hp i a b hab
  have hv : p.ValueLogit (Lottery.value μ) β := hl G g p hp
  exact hv.strict_order hβ i a b
    (Lottery.value_lt_of_dominates μ hm ((p.draw_dominates i a b).mpr hab))

end Correspondence

/-! A single skew-symmetric game tests the need for finite-parameter
weight under strict lottery monotonicity in both restricted domains.
The two compared rows have the same extrema. One weakly improves on the
other in every column and improves strictly in two columns. -/
namespace StrictTest

inductive Move where
  | up
  | down
  | peak
  | base

open Move

instance : Nonempty Move := ⟨up⟩

instance : Fintype Move := by
  classical
  refine ⟨{up, down, peak, base}, ?_⟩
  intro a
  cases a <;> simp

def row : Move → Move → ℝ
  | up, down => 1
  | down, up => -1
  | up, peak => 1
  | down, peak => 1
  | peak, up => -1
  | peak, down => -1
  | up, base => -1
  | down, base => -1
  | base, up => 1
  | base, down => 1
  | _, _ => 0

theorem skew (a b : Move) : row a b = -row b a := by
  cases a <;> cases b <;> simp [row]

theorem diag (a : Move) : row a a = 0 := by
  cases a <;> rfl

theorem weak_row (c : Move) : row down c ≤ row up c := by
  cases c <;> simp only [row] <;> linarith

theorem base_bound (c : Move) : row up base ≤ row down c := by
  cases c <;> simp only [row] <;> linarith

theorem peak_bound (c : Move) : row up c ≤ row down peak := by
  cases c <;> simp only [row] <;> linarith

def game (I : Type) [Fintype I] : Game I := Game.duel I row

theorem symmetric (I : Type) [Fintype I] : (game I).Symmetric :=
  Game.duel_symmetric row

theorem zeroSum (I : Type) [Fintype I] : (game I).ZeroSum :=
  Game.duel_zeroSum row skew

variable {I : Type} [Fintype I] [DecidableEq I]

theorem formula (i : I) (a : Move) (v : I → Move) :
    (game I).outcome i a v = ∑ j : I, if j = i then 0 else row a (v j) := by
  change (∑ j : I, row (Function.update v i a i) (Function.update v i a j)) = _
  rw [Function.update_self]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : j = i
  · subst j
    simp [diag]
  · rw [Function.update_of_ne hj, ite_eq_right hj]

theorem outcome_le (i : I) (a b : Move) (v w : I → Move)
    (h : ∀ j, row a (v j) ≤ row b (w j)) :
    (game I).outcome i a v ≤ (game I).outcome i b w := by
  refine le_trans (formula i a v).le (le_trans ?_ (formula i b w).symm.le)
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases hj : j = i
  · simp only [ite_eq_left hj, le_refl]
  · simp only [ite_eq_right hj]
    exact h j

theorem better_all_up [Nontrivial I] (i : I) :
    (game I).outcome i down (fun _ => up) <
      (game I).outcome i up (fun _ => up) := by
  obtain ⟨j, hj⟩ := exists_ne i
  refine lt_of_eq_of_lt (formula i down (fun _ => up))
    (lt_of_lt_of_eq ?_ (formula i up (fun _ => up)).symm)
  refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, ?_⟩
  · intro k _
    by_cases hk : k = i
    · simp only [ite_eq_left hk, le_refl]
    · simp only [ite_eq_right hk]
      exact weak_row up
  · simp [hj, row]

theorem dominance [Nontrivial I] (p : Mixed (game I)) (hp : p.FullSupport) (i : I) :
    p.StrictFOSD i up down := by
  apply p.strictFOSD_of_weak i up down
  · intro v
    exact outcome_le i down up v v (fun j => weak_row (v j))
  · exact ⟨fun _ => up, hp.mass_pos _, better_all_up i⟩

/-- Full support makes both extreme opposing profiles possible for every
player, regardless of asymmetry in the probabilities. -/
theorem same_extrema [Nontrivial I] (p : Mixed (game I)) (hp : p.FullSupport)
    (i : I) : (p.draw i up).low = (p.draw i down).low ∧
      (p.draw i up).high = (p.draw i down).high := by
  have hd := (p.draw_dominates i up down).mpr (dominance p hp i)
  constructor
  · refine le_antisymm ?_ (Lottery.low_le_of_tail hd.1)
    let v : I → Move := fun _ => base
    have hv : (p.draw i up).Hit ((game I).outcome i up v) :=
      (p.draw_hit i up _).mpr ⟨v, hp.mass_pos v, rfl⟩
    obtain ⟨w, _, hw⟩ := (p.draw_hit i down _).mp (p.draw i down).low_hit
    exact ((p.draw i up).low_le hv).trans
      ((outcome_le i up down v w (fun j => base_bound (w j))).trans hw.le)
  · refine le_antisymm ?_ (Lottery.high_le_of_tail hd.1)
    let v : I → Move := fun _ => peak
    have hv : (p.draw i down).Hit ((game I).outcome i down v) :=
      (p.draw_hit i down _).mpr ⟨v, hp.mass_pos v, rfl⟩
    obtain ⟨w, _, hw⟩ := (p.draw_hit i up _).mp (p.draw i up).high_hit
    exact hw.symm.le.trans ((outcome_le i up down w v
      (fun j => peak_bound (w j))).trans ((p.draw i down).le_high hv))

end StrictTest

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
    {D : Domain I}

/-- Strict lottery monotonicity applied to two bit copies excludes a
zero probability of the low bit. The second coordinate is held fixed,
even if it was unused in the original game. -/
theorem strict_bit_positive (S : Correspondence D) (g : D.mem (Game.bits I))
    (B : S.Brackets) (M : S.StrictLotteryMonotone)
    (p : Mixed (Game.bits I)) (hp : p ∈ S.select _ g) (i : I) :
    0 < p.prob i false := by
  have hd : (p.tensor p).StrictFOSD i (true, false) (false, false) := by
    apply Mixed.strictFOSD_of_pointwise
    intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := ((Game.bits I).pairEquiv (Game.bits I)).surjective v
    refine lt_of_eq_of_lt ((Game.bits I).outcome_combine (Game.bits I) i false false x y)
      (lt_of_lt_of_eq ?_
        ((Game.bits I).outcome_combine (Game.bits I) i true false x y).symm)
    linarith only [Game.bit_outcome i x]
  have hs := M _ (D.paired g g) (p.tensor p) (B _ _ g g p p hp hp)
    i (true, false) (false, false) hd
  change p.prob i false * p.prob i false < p.prob i true * p.prob i false at hs
  rcases (p.nonneg i false).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero, mul_zero] at hs
    exact (lt_irrefl _ hs).elim
  · exact hpos

/-- Strict lottery monotonicity requires both positive precision and
positive probability on the finite risk parameters. The test game and
the calibration game are each symmetric and zero-sum. -/
theorem strict_lottery_iff (S : Correspondence D) (gbit : D.mem (Game.bits I))
    (gtest : D.mem (StrictTest.game I)) (A : S.Anonymous) (B : S.Brackets) :
    S.StrictLotteryMonotone ↔ S.StrictLotteryRestriction := by
  refine ⟨?_, StrictLotteryRestriction.monotone⟩
  intro M
  have Mw : S.LotteryMonotone := by
    intro G g p hp i a b hab
    exact (M G g p hp i a b hab).le
  obtain ⟨μ, hμ, hs⟩ := S.lottery_measure gbit A B Mw
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨p, hp⟩ := S.inhabited _ gbit
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  have hpos := S.strict_bit_positive gbit B M p hp i
  rcases hs with hs | ⟨β, hβ, hl⟩
  · have hv := hs _ gbit p hp i true false hpos
    rw [p.draw_bits i, Lottery.value_shift] at hv
    linarith only [hv]
  · have hbit : p.ValueLogit (Lottery.value μ) β := hl _ gbit p hp
    have hnz : β ≠ 0 := by
      intro hz
      have ho := hbit.odds i true false
      rw [hz, zero_mul, Real.exp_zero, one_mul] at ho
      exact (ne_of_lt (M _ gbit p hp i true false (p.bit_strictFOSD i))) ho.symm
    refine ⟨μ, β, hμ, ?_, lt_of_le_of_ne hβ hnz.symm, hl⟩
    obtain ⟨q, hq⟩ := S.inhabited _ gtest
    have hqL : q.ValueLogit (Lottery.value μ) β := hl _ gtest q hq
    have hdom := StrictTest.dominance q hqL.full i
    have hstrict := M _ gtest q hq i StrictTest.Move.up StrictTest.Move.down hdom
    obtain ⟨hlo, hhi⟩ := StrictTest.same_extrema q hqL.full i
    by_contra hm
    have he := Lottery.value_eq_of_no_finite_mass μ hm hlo hhi
    exact (not_le_of_gt hstrict)
      (hqL.order hβ i StrictTest.Move.down StrictTest.Move.up he.le)

end Correspondence

theorem strict_lottery_symmetric (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence (symmetricDomain I)) (A : S.Anonymous) (B : S.Brackets) :
    S.StrictLotteryMonotone ↔ S.StrictLotteryRestriction :=
  S.strict_lottery_iff (Game.bits_symmetric I) (StrictTest.symmetric I) A B

theorem strict_lottery_zeroSum (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (S : Correspondence (zeroSumDomain I)) (A : S.Anonymous) (B : S.Brackets) :
    S.StrictLotteryMonotone ↔ S.StrictLotteryRestriction :=
  S.strict_lottery_iff (Game.bits_zeroSum I) (StrictTest.zeroSum I) A B

theorem strict_lottery_intersection (I : Type) [Fintype I] [DecidableEq I]
    [Nontrivial I] (S : Correspondence ((symmetricDomain I).inter (zeroSumDomain I)))
    (A : S.Anonymous) (B : S.Brackets) :
    S.StrictLotteryMonotone ↔ S.StrictLotteryRestriction :=
  S.strict_lottery_iff ⟨Game.bits_symmetric I, Game.bits_zeroSum I⟩
    ⟨StrictTest.symmetric I, StrictTest.zeroSum I⟩ A B

end
end FE073



namespace FE073
noncomputable section

/-! A finite dominance argument for the fixed-point step in equilibrium
existence. Each coordinate ranks a finite set of vertices injectively.
A dominant set admits no vertex strictly above every coordinate minimum.
The incidence lemmas below count extensions of sets with one fewer
vertex than the number of coordinates. -/
namespace Scarf

section Collision

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem image_erase_collision {s : Finset A} {f : A → B} {a b : A}
    (hab : a ≠ b) (hb : b ∈ s) (he : f a = f b) :
    (s.erase a).image f = s.image f := by
  apply Finset.ext
  intro y
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, (Finset.mem_erase.mp hx).2, h⟩
  · rintro ⟨x, hx, h⟩
    by_cases hxa : x = a
    · subst x
      exact ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩, he.symm.trans h⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩, h⟩

/-- If the image loses exactly one element in cardinality, all collisions
in the map involve the same pair of distinct elements. -/
theorem unique_collision (s : Finset A) (f : A → B)
    (hc : (s.image f).card + 1 = s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b ∧
      ∀ k ∈ s, ∀ l ∈ s, k ≠ l → f k = f l → k = a ∨ k = b := by
  have pair : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b := by
    by_contra hn
    have hi : Set.InjOn f (↑s : Set A) := by
      intro a ha b hb he
      by_contra hab
      exact hn ⟨a, ha, b, hb, hab, he⟩
    rw [Finset.card_image_iff.mpr hi] at hc
    exact (Nat.ne_of_lt (Nat.lt_succ_self _)) hc.symm
  obtain ⟨a, ha, b, hb, hab, he⟩ := pair
  have hinj (i j : A) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
      (heq : f i = f j) : Set.InjOn f (↑(s.erase i) : Set A) := by
    apply Finset.card_image_iff.mp
    rw [image_erase_collision hij hj heq, Finset.card_erase_of_mem hi,
      ← hc, Nat.add_sub_cancel]
  refine ⟨a, ha, b, hb, hab, he, ?_⟩
  intro k hk l hl hkl hfl
  by_cases hka : k = a
  · exact Or.inl hka
  by_cases hkb : k = b
  · exact Or.inr hkb
  have hla : l = a := by
    by_contra hn
    have hk' : k ∈ s.erase a := Finset.mem_erase.mpr ⟨hka, hk⟩
    have hl' : l ∈ s.erase a := Finset.mem_erase.mpr ⟨hn, hl⟩
    exact hkl (hinj a b ha hb hab he hk' hl' hfl)
  subst l
  have hk' : k ∈ s.erase b := Finset.mem_erase.mpr ⟨hkb, hk⟩
  have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  exact (hkl (hinj b a hb ha (Ne.symm hab) he.symm hk' ha' hfl)).elim

end Collision

structure Ranking (I V L : Type) where
  rank : I → V → L
  inj : ∀ i, Function.Injective (rank i)

variable {I V L : Type} [LinearOrder L]

namespace Ranking

variable (R : Ranking I V L)

def Dominant (s : Finset V) : Prop :=
  ∀ y : V, ∃ i : I, ∀ x ∈ s, R.rank i y ≤ R.rank i x

def Minima (s : Finset V) (m : I → V) : Prop :=
  ∀ i, m i ∈ s ∧ ∀ x ∈ s, R.rank i (m i) ≤ R.rank i x

/-- A candidate for changing coordinate i must be strictly above the
present minima at every other coordinate. -/
def Eligible (m : I → V) (i : I) (y : V) : Prop :=
  ∀ k, k ≠ i → R.rank k (m k) < R.rank k y

variable {s : Finset V} {m : I → V}

theorem minima_exist (hs : s.Nonempty) : ∃ m : I → V, R.Minima s m := by
  have he (i : I) : ∃ x ∈ s, ∀ y ∈ s, R.rank i x ≤ R.rank i y :=
    Finset.exists_min_image s (R.rank i) hs
  exact ⟨fun i => Classical.choose (he i), fun i => Classical.choose_spec (he i)⟩

theorem minimum_unique (hm : R.Minima s m) {i : I} {x : V} (hx : x ∈ s)
    (h : ∀ z ∈ s, R.rank i x ≤ R.rank i z) : m i = x :=
  R.inj i (le_antisymm ((hm i).2 x hx) (h _ (hm i).1))

theorem dominant_subset {t : Finset V} (h : R.Dominant s) (ht : t ⊆ s) :
    R.Dominant t := by
  intro y
  obtain ⟨i, hi⟩ := h y
  exact ⟨i, fun x hx => hi x (ht hx)⟩

/-- Every vertex of a dominant set is a minimum for some coordinate. -/
theorem cover [Fintype I] [DecidableEq V] (hd : R.Dominant s)
    (hm : R.Minima s m) : Finset.univ.image m = s := by
  apply Finset.ext
  intro x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (hm i).1
  · intro hx
    obtain ⟨i, hi⟩ := hd x
    exact ⟨i, Finset.mem_univ i, R.minimum_unique hm hx hi⟩

theorem eligible_le (hd : R.Dominant s) (hm : R.Minima s m)
    {i : I} {y : V} (hy : R.Eligible m i y) :
    R.rank i y ≤ R.rank i (m i) := by
  obtain ⟨k, hk⟩ := hd y
  by_cases he : k = i
  · subst k
    exact hk _ (hm i).1
  · exact ((not_le_of_gt (hy k he)) (hk _ (hm k).1)).elim

variable [DecidableEq V]

def Extension (s : Finset V) (y : V) : Prop :=
  y ∉ s ∧ R.Dominant (insert y s)

/-- Any extension is at least as highly ranked at i as every candidate
for changing only coordinate i. -/
theorem extension_max (hm : R.Minima s m) {i : I} {y z : V}
    (hy : R.Extension s y) (hz : R.Eligible m i z) :
    R.rank i z ≤ R.rank i y := by
  obtain ⟨k, hk⟩ := hy.2 z
  by_cases he : k = i
  · subst k
    exact hk y (Finset.mem_insert_self _ _)
  · have hx : m k ∈ insert y s := Finset.mem_insert.mpr (Or.inr (hm k).1)
    exact ((not_le_of_gt (hz k he)) (hk _ hx)).elim

theorem extension_unique (hm : R.Minima s m) {i : I} {y z : V}
    (hy : R.Extension s y) (hyi : R.Eligible m i y)
    (hz : R.Extension s z) (hzi : R.Eligible m i z) : y = z :=
  R.inj i (le_antisymm (R.extension_max hm hz hyi) (R.extension_max hm hy hzi))

/-- When two coordinates share a minimum, maximizing over candidates for
one of them supplies an extension whenever that candidate set is nonempty. -/
theorem extend_at [Fintype V] (hd : R.Dominant s) (hm : R.Minima s m)
    {i j : I} (hij : i ≠ j) (he : m i = m j)
    (hcan : ∃ z, R.Eligible m i z) :
    ∃ y, R.Extension s y ∧ R.Eligible m i y := by
  classical
  let t := Finset.univ.filter (fun z => R.Eligible m i z)
  obtain ⟨z, hz⟩ := hcan
  have ht : t.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image t (R.rank i) ht
  have hel : R.Eligible m i y := (Finset.mem_filter.mp hy).2
  have hle := R.eligible_le hd hm hel
  have hnew : y ∉ s := by
    intro hys
    have hye := R.inj i (le_antisymm hle ((hm i).2 y hys))
    have hlt := hel j (Ne.symm hij)
    rw [hye, he] at hlt
    exact lt_irrefl _ hlt
  refine ⟨y, ⟨hnew, ?_⟩, hel⟩
  intro v
  by_cases hv : R.Eligible m i v
  · have hvi : R.rank i v ≤ R.rank i y :=
      hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    refine ⟨i, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact hvi
    · exact hvi.trans (hle.trans ((hm i).2 _ hx))
  · have hn : ∃ k, k ≠ i ∧ R.rank k v ≤ R.rank k (m k) := by
      by_contra h
      apply hv
      intro k hk
      exact lt_of_not_ge (fun hle' => h ⟨k, hk, hle'⟩)
    obtain ⟨k, hk, hkv⟩ := hn
    refine ⟨k, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact hkv.trans (hel k hk).le
    · exact hkv.trans ((hm k).2 _ hx)

/-- In a full-size extension the new minima form a bijection. The new
vertex therefore changes a coordinate whose old minimum was shared. -/
theorem extension_coordinate [Fintype I] (hm : R.Minima s m)
    (hc : s.card + 1 = Fintype.card I) {y : V} (hy : R.Extension s y) :
    ∃ i j : I, i ≠ j ∧ m i = m j ∧ R.Eligible m i y := by
  obtain ⟨u, hu⟩ := R.minima_exist (Finset.insert_nonempty y s)
  have hs := R.cover hy.2 hu
  have hi : Set.InjOn u (↑(Finset.univ : Finset I) : Set I) := by
    apply Finset.card_image_iff.mp
    rw [hs, Finset.card_insert_of_notMem hy.1, Finset.card_univ, hc]
  have hmem (x : V) (hx : x ∈ insert y s) : ∃ k, u k = x := by
    have him : x ∈ Finset.univ.image u := by rw [hs]; exact hx
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp him
    exact ⟨k, hk⟩
  obtain ⟨i, hui⟩ := hmem y (Finset.mem_insert_self _ _)
  obtain ⟨j, huj⟩ := hmem (m i) (Finset.mem_insert.mpr (Or.inr (hm i).1))
  have hij : i ≠ j := by
    intro he
    subst j
    apply hy.1
    rw [← hui, huj]
    exact (hm i).1
  have he : m j = m i := by
    apply R.minimum_unique hm (hm i).1
    intro x hx
    rw [← huj]
    exact (hu j).2 x (Finset.mem_insert.mpr (Or.inr hx))
  refine ⟨i, j, hij, he.symm, ?_⟩
  intro k hk
  have hky : u k ≠ y := by
    intro h
    exact hk (hi (Finset.mem_univ k) (Finset.mem_univ i) (h.trans hui.symm))
  have hks : u k ∈ s := (Finset.mem_insert.mp (hu k).1).resolve_left hky
  have hle := (hu k).2 y (Finset.mem_insert_self _ _)
  have hlt := lt_of_le_of_ne hle (fun h => hky (R.inj k h))
  exact lt_of_le_of_lt ((hm k).2 _ hks) hlt

/-- The two possible changed coordinates give exactly two distinct
extensions. No assumption about a coloring of the vertices is used. -/
theorem two_extensions [Fintype I] [Fintype V]
    (hd : R.Dominant s) (hm : R.Minima s m)
    (hc : s.card + 1 = Fintype.card I)
    (can : ∀ i j, i ≠ j → m i = m j → ∃ z, R.Eligible m i z) :
    ∃ a b : V, a ≠ b ∧ ∀ y, R.Extension s y ↔ y = a ∨ y = b := by
  classical
  have himg : (Finset.univ.image m).card + 1 = (Finset.univ : Finset I).card := by
    rw [R.cover hd hm, Finset.card_univ, hc]
  obtain ⟨i, _, j, _, hij, he, hall⟩ := unique_collision Finset.univ m himg
  obtain ⟨a, ha, hai⟩ := R.extend_at hd hm hij he (can i j hij he)
  obtain ⟨b, hb, hbj⟩ := R.extend_at hd hm (Ne.symm hij) he.symm
    (can j i (Ne.symm hij) he.symm)
  have hab : a ≠ b := by
    intro h
    subst b
    exact (not_le_of_gt (hbj i hij)) (R.eligible_le hd hm hai)
  refine ⟨a, b, hab, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨k, l, hkl, hml, hky⟩ := R.extension_coordinate hm hc hy
    rcases hall k (Finset.mem_univ k) l (Finset.mem_univ l) hkl hml with hki | hkj
    · subst k
      exact Or.inl (R.extension_unique hm hy hky ha hai)
    · subst k
      exact Or.inr (R.extension_unique hm hy hky hb hbj)
  · rintro (h | h)
    · subst y
      exact ha
    · subst y
      exact hb

end Ranking

/-- The ordinary vertices will represent points of a finite simplex grid.
There is one additional boundary vertex for each coordinate. -/
def Ordinary (d : I → V) (x : V) : Prop := ∀ i, x ≠ d i

structure Frame (R : Ranking I V L) (d : I → V) : Prop where
  inj : Function.Injective d
  ordinary : ∃ x, Ordinary d x
  low : ∀ i x, x ≠ d i → R.rank i (d i) < R.rank i x
  high : ∀ i j, i ≠ j → ∀ x, Ordinary d x → R.rank i x < R.rank i (d j)

def rim [Fintype I] [DecidableEq V] (d : I → V) (i : I) : Finset V :=
  (Finset.univ.image d).erase (d i)

namespace Frame

variable {R : Ranking I V L} {d : I → V} [Fintype I] [DecidableEq V]

theorem mem_rim (F : Frame R d) (i : I) (x : V) :
    x ∈ rim d i ↔ ∃ j, j ≠ i ∧ x = d j := by
  unfold rim
  rw [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, j, _, hj⟩
    exact ⟨j, fun h => hne (hj.symm.trans (congrArg d h)), hj.symm⟩
  · rintro ⟨j, hji, rfl⟩
    exact ⟨fun he => hji (F.inj he), j, Finset.mem_univ j, rfl⟩

/-- In a face containing an ordinary vertex, the boundary vertex of
coordinate i is above every other coordinate's minimum. -/
theorem interior_extensions [Fintype V] (F : Frame R d) {s : Finset V}
    (hd : R.Dominant s) (hc : s.card + 1 = Fintype.card I)
    (ho : ∃ x ∈ s, Ordinary d x) :
    ∃ a b : V, a ≠ b ∧ ∀ y, R.Extension s y ↔ y = a ∨ y = b := by
  obtain ⟨x, hx, hxo⟩ := ho
  obtain ⟨m, hm⟩ := R.minima_exist ⟨x, hx⟩
  apply R.two_extensions hd hm hc
  intro i j _ _
  refine ⟨d i, ?_⟩
  intro k hk
  exact lt_of_le_of_lt ((hm k).2 x hx) (F.high k i hk x hxo)

/-- The boundary face omitting i has only one extension. Its new vertex
is the highest-ranked ordinary vertex at coordinate i. -/
theorem boundary_extension [Fintype V] (F : Frame R d) (i : I) :
    ∃ y : V, Ordinary d y ∧ ∀ z, R.Extension (rim d i) z ↔ z = y := by
  classical
  let t := Finset.univ.filter (fun x => Ordinary d x)
  obtain ⟨x, hx⟩ := F.ordinary
  have ht : t.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image t (R.rank i) ht
  have hyo : Ordinary d y := (Finset.mem_filter.mp hy).2
  have hny : y ∉ rim d i := by
    intro h
    obtain ⟨j, _, hj⟩ := (F.mem_rim i y).mp h
    exact hyo j hj
  have hyext : R.Extension (rim d i) y := by
    refine ⟨hny, ?_⟩
    intro z
    by_cases hzo : Ordinary d z
    · have hz : z ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzo⟩
      refine ⟨i, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with he | hr
      · subst v
        exact hmax z hz
      · obtain ⟨j, hji, rfl⟩ := (F.mem_rim i v).mp hr
        exact (F.high i j (Ne.symm hji) z hzo).le
    · have he : ∃ k, z = d k := by
        by_contra hn
        exact hzo (fun k hk => hn ⟨k, hk⟩)
      obtain ⟨k, rfl⟩ := he
      refine ⟨k, ?_⟩
      intro v _
      by_cases hv : v = d k
      · rw [hv]
      · exact (F.low k v hv).le
  refine ⟨y, hyo, ?_⟩
  intro z
  constructor
  · intro he
    obtain ⟨k, hk⟩ := he.2 y
    have hki : k = i := by
      by_contra hn
      have hd : d k ∈ rim d i := (F.mem_rim i _).mpr ⟨k, hn, rfl⟩
      exact (not_le_of_gt (F.low k y (hyo k)))
        (hk _ (Finset.mem_insert.mpr (Or.inr hd)))
    subst k
    have hle := hk z (Finset.mem_insert_self _ _)
    have hzo : Ordinary d z := by
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [hj] at hle
        exact (not_le_of_gt (F.low i y (hyo i))) hle
      · exact he.1 ((F.mem_rim i z).mpr ⟨j, hji, hj⟩)
    have hz : z ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzo⟩
    exact R.inj i (le_antisymm (hmax z hz) hle)
  · intro h
    subst z
    exact hyext

theorem boundary_dominant [Fintype V] (F : Frame R d) (i : I) :
    R.Dominant (rim d i) := by
  obtain ⟨y, _, hy⟩ := F.boundary_extension i
  have he := (hy y).mpr rfl
  apply R.dominant_subset he.2
  intro x hx
  exact Finset.mem_insert.mpr (Or.inr hx)

end Frame
end Scarf
end
end FE073



namespace FE073.Scarf
noncomputable section

/-! The coloring argument counts incidences modulo two. Faces omit a
specified color. A cell with no missing color will be a fully colored
dominant set. -/

variable {I V L : Type} [LinearOrder L]

section Counting

variable [Fintype I] [DecidableEq I] [DecidableEq V]

def Face (c : V → I) (i : I) (s : Finset V) : Prop :=
  s.card + 1 = Fintype.card I ∧ s.image c = Finset.univ.erase i

def Incident (R : Ranking I V L) (c : V → I) (i : I)
    (s t : Finset V) : Prop :=
  Face c i s ∧ ∃ y, R.Extension s y ∧ insert y s = t

variable {R : Ranking I V L} {c : V → I} {i : I} {s t : Finset V}

theorem Incident.cell (h : Incident R c i s t) :
    t.card = Fintype.card I ∧ R.Dominant t := by
  obtain ⟨hf, y, hy, rfl⟩ := h
  exact ⟨(Finset.card_insert_of_notMem hy.1).trans hf.1, hy.2⟩

theorem Incident.dominant (h : Incident R c i s t) : R.Dominant s := by
  obtain ⟨_, y, hy, _⟩ := h
  apply R.dominant_subset hy.2
  intro x hx
  exact Finset.mem_insert.mpr (Or.inr hx)

theorem incident_erase (ht : t.card = Fintype.card I) (hd : R.Dominant t) :
    Incident R c i s t ↔
      ∃ y ∈ t, t.erase y = s ∧ (t.erase y).image c = Finset.univ.erase i := by
  constructor
  · rintro ⟨hf, y, hy, rfl⟩
    refine ⟨y, Finset.mem_insert_self _ _, Finset.erase_insert hy.1, ?_⟩
    rw [Finset.erase_insert hy.1]
    exact hf.2
  · rintro ⟨y, hy, rfl, hc⟩
    have hn : y ∉ t.erase y := by simp
    have he := Finset.insert_erase hy
    refine ⟨⟨?_, hc⟩, y, ⟨hn, ?_⟩, he⟩
    · rw [← Finset.card_insert_of_notMem hn, he, ht]
    · rw [he]
      exact hd

/-- A cell incident to a face and missing a color has precisely two
incident faces. They delete the two vertices of its repeated color. -/
theorem Incident.two_faces (h : Incident R c i s t)
    (hn : t.image c ≠ Finset.univ) :
    ∃ a b : Finset V, a ≠ b ∧ ∀ u, Incident R c i u t ↔ u = a ∨ u = b := by
  obtain ⟨ht, hd⟩ := h.cell
  have him : t.image c = Finset.univ.erase i := by
    obtain ⟨hf, y, _, rfl⟩ := h
    by_cases he : c y = i
    · exfalso
      apply hn
      rw [Finset.image_insert, hf.2, he, Finset.insert_erase (Finset.mem_univ i)]
    · rw [Finset.image_insert, hf.2]
      exact Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩)
  have hc : (t.image c).card + 1 = t.card := by
    have hni : i ∉ (Finset.univ : Finset I).erase i := by simp
    rw [him, ← Finset.card_insert_of_notMem hni,
      Finset.insert_erase (Finset.mem_univ i), Finset.card_univ, ht]
  obtain ⟨a, ha, b, hb, hab, he, hall⟩ := unique_collision t c hc
  have hne : t.erase a ≠ t.erase b := by
    intro heq
    have hba : b ∈ t.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
    rw [heq] at hba
    exact (Finset.mem_erase.mp hba).1 rfl
  refine ⟨t.erase a, t.erase b, hne, ?_⟩
  intro u
  rw [incident_erase ht hd]
  constructor
  · rintro ⟨y, hy, rfl, hcol⟩
    have hmem : c y ∈ (t.erase y).image c := by
      rw [hcol, ← him]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hmem
    obtain ⟨hzy', hzt⟩ := Finset.mem_erase.mp hz
    rcases hall y hy z hzt (Ne.symm hzy') hzy.symm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, ha, rfl, (image_erase_collision hab hb he).trans him⟩
    · exact ⟨b, hb, rfl, (image_erase_collision (Ne.symm hab) ha he.symm).trans him⟩

namespace Frame

variable {d : I → V}

theorem rim_face (F : Frame R d) (hc : ∀ j, c (d j) = j) (i : I) :
    Face c i (rim d i) := by
  constructor
  · have hi : d i ∈ Finset.univ.image d :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hn : d i ∉ (Finset.univ.image d).erase (d i) := by simp
    have he : (Finset.univ.image d).card = (Finset.univ : Finset I).card :=
      Finset.card_image_iff.mpr F.inj.injOn
    unfold rim
    rw [← Finset.card_insert_of_notMem hn, Finset.insert_erase hi, he, Finset.card_univ]
  · apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨k, hki, rfl⟩ := (F.mem_rim i x).mp hx
      rw [hc k]
      exact Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩
    · intro hj
      exact Finset.mem_image.mpr ⟨d j,
        (F.mem_rim i _).mpr ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩, hc j⟩

/-- The only face consisting entirely of boundary vertices is the rim
opposite the missing color. -/
theorem boundary_face (F : Frame R d) (hc : ∀ j, c (d j) = j)
    (hf : Face c i s) (hn : ¬ ∃ x ∈ s, Ordinary d x) : s = rim d i := by
  have he (x : V) (hx : x ∈ s) : x = d (c x) := by
    by_contra hne
    apply hn
    refine ⟨x, hx, ?_⟩
    intro j hj
    exact hne (by rw [hj, hc j])
  apply Finset.ext
  intro x
  rw [F.mem_rim i x]
  constructor
  · intro hx
    have hm : c x ∈ s.image c := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [hf.2] at hm
    exact ⟨c x, (Finset.mem_erase.mp hm).1, he x hx⟩
  · rintro ⟨j, hji, rfl⟩
    have hm : j ∈ s.image c := by
      rw [hf.2]
      exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
    obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hm
    rw [← hxj, ← he x hx]
    exact hx

variable [Fintype V]

theorem rim_incidence (F : Frame R d) (hc : ∀ j, c (d j) = j) (i : I) :
    ∃ t : Finset V, ∀ u, Incident R c i (rim d i) u ↔ u = t := by
  obtain ⟨y, _, hy⟩ := F.boundary_extension i
  refine ⟨insert y (rim d i), ?_⟩
  intro u
  constructor
  · rintro ⟨_, z, hz, rfl⟩
    rw [(hy z).mp hz]
  · rintro rfl
    exact ⟨F.rim_face hc i, y, (hy y).mpr rfl, rfl⟩

theorem two_cells (F : Frame R d) (hc : ∀ j, c (d j) = j)
    (hne : s ≠ rim d i) (h : Incident R c i s t) :
    ∃ a b : Finset V, a ≠ b ∧ ∀ u, Incident R c i s u ↔ u = a ∨ u = b := by
  have ho : ∃ x ∈ s, Ordinary d x := by
    by_contra hn
    exact hne (F.boundary_face hc h.1 hn)
  obtain ⟨a, b, hab, he⟩ := F.interior_extensions h.dominant h.1.1 ho
  have ha := (he a).mpr (Or.inl rfl)
  have hb := (he b).mpr (Or.inr rfl)
  refine ⟨insert a s, insert b s, ?_, ?_⟩
  · intro heq
    have hm : a ∈ insert b s := by rw [← heq]; exact Finset.mem_insert_self _ _
    exact hab ((Finset.mem_insert.mp hm).resolve_right ha.1)
  · intro u
    constructor
    · rintro ⟨_, y, hy, rfl⟩
      rcases (he y).mp hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h.1, a, ha, rfl⟩
      · exact ⟨h.1, b, hb, rfl⟩

end Frame

private theorem sum_by_pairs {A : Type} [DecidableEq A] (u : Finset A)
    (hu : ∀ x, x ∈ u) (p : A → Prop) [DecidablePred p]
    (h : (∃ x, p x) → ∃ a b, a ≠ b ∧ ∀ x, p x ↔ x = a ∨ x = b) :
    (∑ x ∈ u, if p x then (1 : ZMod 2) else 0) = 0 := by
  by_cases hp : ∃ x, p x
  · obtain ⟨a, b, hab, he⟩ := h hp
    have hf : u.filter p = {a, b} := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_filter, hu x, true_and, he x,
        Finset.mem_insert, Finset.mem_singleton]
    have hn : a ∉ ({b} : Finset A) := by simpa using hab
    rw [← Finset.sum_filter, hf, Finset.sum_insert hn, Finset.sum_singleton]
    decide
  · apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun hx => hp ⟨x, hx⟩)

/-- A fully colored dominant set exists for every coloring respecting
boundary labels. The exceptional boundary row contributes one to the
incidence count. Without a fully colored cell every column contributes zero. -/
theorem Frame.rainbow [Fintype V] [Nonempty I] {d : I → V}
    (F : Frame R d) (c : V → I) (hc : ∀ j, c (d j) = j) :
    ∃ t : Finset V, R.Dominant t ∧ t.card = Fintype.card I ∧
      t.image c = Finset.univ := by
  classical
  by_contra hn
  obtain ⟨i⟩ := ‹Nonempty I›
  let U := (Finset.univ : Finset V).powerset
  have hU (s : Finset V) : s ∈ U := Finset.mem_powerset.mpr (Finset.subset_univ s)
  let w : Finset V → Finset V → ZMod 2 :=
    fun s t => if Incident R c i s t then 1 else 0
  have hrow (s : Finset V) (hs : s ≠ rim d i) : (∑ t ∈ U, w s t) = 0 := by
    apply sum_by_pairs U hU (fun t => Incident R c i s t)
    rintro ⟨t, ht⟩
    exact F.two_cells hc hs ht
  have hone : (∑ s ∈ U, ∑ t ∈ U, w s t) = 1 := by
    rw [Finset.sum_eq_single (rim d i)]
    · obtain ⟨t, ht⟩ := F.rim_incidence hc i
      rw [Finset.sum_eq_single t]
      · exact ite_eq_left ((ht t).mpr rfl)
      · intro u _ hu
        exact ite_eq_right (fun h => hu ((ht u).mp h))
      · intro h
        exact (h (hU t)).elim
    · intro s _ hs
      exact hrow s hs
    · intro h
      exact (h (hU _)).elim
  have hzero : (∑ t ∈ U, ∑ s ∈ U, w s t) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    apply sum_by_pairs U hU (fun s => Incident R c i s t)
    rintro ⟨s, hs⟩
    apply hs.two_faces
    intro he
    exact hn ⟨t, hs.cell.2, hs.cell.1, he⟩
  rw [Finset.sum_comm, hzero] at hone
  exact zero_ne_one hone

end Counting

/-! Finite ranking and a compactness argument for the simplex fixed
point theorem. Equal coordinate values are ordered by a finite index.
Strict comparisons of the original coordinate values are preserved. -/

private theorem ranking_refinement [Fintype V] (w : I → V → ℝ) :
    ∃ R : Ranking I V ℕ, ∀ i x y, w i x < w i y → R.rank i x < R.rank i y := by
  classical
  let e := Fintype.equivFin V
  let before : I → V → V → Prop := fun i x y =>
    w i x < w i y ∨ (w i x = w i y ∧ e x < e y)
  have trans (i : I) (x y z : V) (h : before i x y) (k : before i y z) :
      before i x z := by
    rcases h with h | ⟨h, hx⟩ <;> rcases k with k | ⟨k, hy⟩
    · exact Or.inl (lt_trans h k)
    · exact Or.inl (lt_of_lt_of_eq h k)
    · exact Or.inl (lt_of_eq_of_lt h k)
    · exact Or.inr ⟨h.trans k, lt_trans hx hy⟩
  let below (i : I) (x : V) := Finset.univ.filter (fun y => before i y x)
  have asc (i : I) (x y : V) (h : before i x y) :
      (below i x).card < (below i y).card := by
    apply Finset.card_lt_card
    constructor
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        trans i z x y (Finset.mem_filter.mp hz).2 h⟩
    · intro hsub
      have hm : x ∈ below i y := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
      have hx : before i x x := (Finset.mem_filter.mp (hsub hm)).2
      rcases hx with hx | hx
      · exact lt_irrefl _ hx
      · exact lt_irrefl _ hx.2
  have cmp (i : I) (x y : V) (h : x ≠ y) : before i x y ∨ before i y x := by
    rcases lt_trichotomy (w i x) (w i y) with hw | hw | hw
    · exact Or.inl (Or.inl hw)
    · have he : e x ≠ e y := fun k => h (e.injective k)
      rcases lt_or_gt_of_ne he with hxy | hyx
      · exact Or.inl (Or.inr ⟨hw, hxy⟩)
      · exact Or.inr (Or.inr ⟨hw.symm, hyx⟩)
    · exact Or.inr (Or.inl hw)
  let R : Ranking I V ℕ := {
    rank := fun i x => (below i x).card
    inj := by
      intro i x y he
      by_contra hn
      rcases cmp i x y hn with h | h
      · exact (asc i x y h).ne he
      · exact (asc i y x h).ne he.symm }
  exact ⟨R, fun i x y h => asc i x y (Or.inl h)⟩

variable [Fintype I] [Nonempty I]

/-- A finite set of test points supplies common coordinate bounds m.
Each coordinate has a witness above all bounds whose response at that
coordinate is at least the corresponding bound. Every test point is
weakly below a bound in some coordinate. -/
theorem finite_witness [Fintype V] [Nonempty V] (x f : V → I → ℝ)
    (hx : ∀ v i, 0 ≤ x v i ∧ x v i ≤ 1) (hf : ∀ v i, 0 ≤ f v i)
    (hc : ∀ v, ∃ i, x v i ≤ f v i) :
    ∃ m : I → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ 1) ∧
      (∀ y : V, ∃ i, x y i ≤ m i) ∧
      (∀ i, ∃ v : V, (∀ k, m k ≤ x v k) ∧ m i ≤ f v i) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let color : V → I := fun v => Classical.choose (hc v)
  let c : I ⊕ V → I := Sum.elim id color
  let d : I → I ⊕ V := Sum.inl
  let w : I → I ⊕ V → ℝ := fun i => Sum.elim
    (fun j => if j = i then -1 else 2) (fun v => x v i)
  have wl (i j : I) : w i (Sum.inl j) = if j = i then -1 else 2 := rfl
  have wr (i : I) (v : V) : w i (Sum.inr v) = x v i := rfl
  obtain ⟨R, hr⟩ := ranking_refinement w
  have hw (i : I) (a b : I ⊕ V) (h : R.rank i a ≤ R.rank i b) :
      w i a ≤ w i b := le_of_not_gt (fun hlt => (not_le_of_gt (hr i b a hlt)) h)
  have F : Frame R d := by
    constructor
    · intro i j he
      exact Sum.inl.inj he
    · refine ⟨Sum.inr v₀, ?_⟩
      intro i he
      cases he
    · intro i z hz
      apply hr
      change w i (Sum.inl i) < w i z
      rw [wl, ite_eq_left rfl]
      cases z with
      | inl j =>
        have hji : j ≠ i := by intro h; subst j; exact hz rfl
        rw [wl, ite_eq_right hji]
        linarith
      | inr v =>
        rw [wr]
        linarith only [(hx v i).1]
    · intro i j hij z hz
      apply hr
      change w i z < w i (Sum.inl j)
      rw [wl, ite_eq_right (Ne.symm hij)]
      cases z with
      | inl k => exact (hz k rfl).elim
      | inr v =>
        rw [wr]
        linarith only [(hx v i).2]
  obtain ⟨s, hd, _, hcolors⟩ := F.rainbow c (fun _ => rfl)
  have colored (i : I) : ∃ z ∈ s, c z = i := by
    apply Finset.mem_image.mp
    rw [hcolors]
    exact Finset.mem_univ _
  have ordinary : ∃ v : V, Sum.inr v ∈ s := by
    obtain ⟨i, hi⟩ := hd (Sum.inr v₀)
    obtain ⟨z, hz, hzi⟩ := colored i
    cases z with
    | inl j =>
      change j = i at hzi
      subst j
      have hbad := hw i _ _ (hi _ hz)
      rw [wr, wl, ite_eq_left rfl] at hbad
      linarith only [hbad, (hx v₀ i).1]
    | inr v => exact ⟨v, hz⟩
  obtain ⟨v₁, hv₁⟩ := ordinary
  obtain ⟨b, hb⟩ := R.minima_exist (show s.Nonempty from ⟨_, hv₁⟩)
  let m : I → ℝ := fun i => max 0 (w i (b i))
  have lower (i : I) (z : I ⊕ V) (hz : z ∈ s) : w i (b i) ≤ w i z :=
    hw i _ _ ((hb i).2 z hz)
  have below (v : V) (hv : Sum.inr v ∈ s) (i : I) : m i ≤ x v i :=
    max_le (hx v i).1 (lower i _ hv)
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i
    exact ⟨le_max_left _ _, (below v₁ hv₁ i).trans (hx v₁ i).2⟩
  · intro y
    obtain ⟨i, hi⟩ := hd (Sum.inr y)
    exact ⟨i, (hw i _ _ (hi _ (hb i).1)).trans (le_max_right _ _)⟩
  · intro i
    obtain ⟨z, hz, hzi⟩ := colored i
    cases z with
    | inl j =>
      change j = i at hzi
      subst j
      refine ⟨v₁, below v₁ hv₁, max_le (hf v₁ i) ?_⟩
      have hl := lower i _ hz
      rw [wl, ite_eq_left rfl] at hl
      linarith only [hl, hf v₁ i]
    | inr v =>
      change color v = i at hzi
      have h : x v (color v) ≤ f v (color v) := Classical.choose_spec (hc v)
      rw [hzi] at h
      exact ⟨v, below v hz, (below v hz i).trans h⟩

/-- Compactness makes the finite dominance constraints hold simultaneously
for every point of a compact space. The witnesses are retained separately
for every coordinate. -/
theorem compact_witness [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    (x f : V → I → ℝ) (cx : ∀ i, Continuous (fun v => x v i))
    (cf : ∀ i, Continuous (fun v => f v i))
    (hx : ∀ v i, 0 ≤ x v i ∧ x v i ≤ 1) (hf : ∀ v i, 0 ≤ f v i)
    (hc : ∀ v, ∃ i, x v i ≤ f v i) :
    ∃ m : I → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ 1) ∧
      (∀ y : V, ∃ i, x y i ≤ m i) ∧
      (∀ i, ∃ v : V, (∀ k, m k ≤ x v k) ∧ m i ≤ f v i) := by
  classical
  let W := (I → Set.Icc (0 : ℝ) 1) × (I → V)
  let m : W → I → ℝ := fun p i => (p.1 i).val
  let a : W → I → V := fun p i => p.2 i
  have cm (i : I) : Continuous (fun p : W => m p i) := by
    have hh : Continuous (fun p : W => p.1) := continuous_fst
    have hi : Continuous (fun p : W => p.1 i) := (continuous_apply i).comp hh
    exact continuous_subtype_val.comp hi
  have ca (i : I) : Continuous (fun p : W => a p i) := by
    have hh : Continuous (fun p : W => p.2) := continuous_snd
    exact (continuous_apply i).comp hh
  let K : Set W :=
    (⋂ i : I, ⋂ j : I, {p : W | m p j ≤ x (a p i) j}) ∩
    (⋂ i : I, {p : W | m p i ≤ f (a p i) i})
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    apply IsClosed.inter
    · apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      exact isClosed_le (cm j) ((cx j).comp (ca i))
    · apply isClosed_iInter
      intro i
      exact isClosed_le (cm i) ((cf i).comp (ca i))
  let U : V → Set W := fun v => ⋂ i : I, {p : W | m p i < x v i}
  have hop (v : V) : IsOpen (U v) := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (cm i) continuous_const
  by_contra hn
  have hcover : K ⊆ ⋃ v, U v := by
    intro p hp
    by_contra hnot
    apply hn
    refine ⟨m p, fun i => (p.1 i).property, ?_, ?_⟩
    · intro v
      by_contra h
      apply hnot
      refine Set.mem_iUnion.mpr ⟨v, Set.mem_iInter.mpr ?_⟩
      intro i
      exact lt_of_not_ge (fun hi => h ⟨i, hi⟩)
    · intro i
      refine ⟨a p i, ?_, Set.mem_iInter.mp hp.2 i⟩
      intro j
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hp.1 i) j
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hop hcover
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let t := insert v₀ s
  let _ : Nonempty (↥t) := ⟨⟨v₀, Finset.mem_insert_self _ _⟩⟩
  obtain ⟨b, hb, hd, hsel⟩ := finite_witness
    (fun v : ↥t => x v.val) (fun v : ↥t => f v.val)
    (fun v => hx v.val) (fun v => hf v.val) (fun v => hc v.val)
  let w : I → ↥t := fun i => Classical.choose (hsel i)
  have hw (i : I) : (∀ k, b k ≤ x (w i).val k) ∧ b i ≤ f (w i).val i :=
    Classical.choose_spec (hsel i)
  let p : W := (fun i => ⟨b i, hb i⟩, fun i => (w i).val)
  have hp : p ∈ K := by
    constructor
    · apply Set.mem_iInter.mpr
      intro i
      apply Set.mem_iInter.mpr
      intro j
      exact (hw i).1 j
    · apply Set.mem_iInter.mpr
      intro i
      exact (hw i).2
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hs hp)
  obtain ⟨hvs, hv'⟩ := Set.mem_iUnion.mp hv
  have hvt : v ∈ t := Finset.mem_insert.mpr (Or.inr hvs)
  obtain ⟨i, hi⟩ := hd ⟨v, hvt⟩
  have hlt : b i < x v i := Set.mem_iInter.mp hv' i
  exact (not_le_of_gt hlt) hi

/-- The finite probability simplex, with the relative Euclidean topology. -/
def simplex (J : Type) [Fintype J] : Set (J → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1}

omit [Nonempty I] in
theorem simplex_bound {x : I → ℝ} (hx : x ∈ simplex I) (i : I) :
    0 ≤ x i ∧ x i ≤ 1 := by
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  exact ⟨hx.1 i, hle.trans hx.2.le⟩

omit [Nonempty I] in
theorem simplex_compact (I : Type) [Fintype I] : IsCompact (simplex I) := by
  have he : simplex I = Set.Icc (fun _ : I => (0 : ℝ)) (fun _ => 1) ∩
      {x : I → ℝ | (∑ i, x i) = 1} := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      exact ⟨⟨hx.1, fun i => (simplex_bound hx i).2⟩, hx.2⟩
    · intro hx
      exact ⟨hx.1.1, hx.2⟩
  have hsum : Continuous (fun x : I → ℝ => ∑ i, x i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq hsum continuous_const)

theorem simplex_nonempty (I : Type) [Fintype I] [Nonempty I] :
    (simplex I).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases hj : j = i <;> simp [hj]
  · simp

omit [Nonempty I] in
theorem simplex_le_eq {x y : I → ℝ} (hx : x ∈ simplex I) (hy : y ∈ simplex I)
    (h : ∀ i, x i ≤ y i) : x = y := by
  funext i
  apply le_antisymm (h i)
  apply le_of_not_gt
  intro hi
  have hlt : (∑ j, x j) < ∑ j, y j :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩
  rw [hx.2, hy.2] at hlt
  exact lt_irrefl _ hlt

/-- Brouwer's fixed point conclusion on an arbitrary finite probability
simplex. Dominance forces the common lower bounds to sum to one. Each
witness then equals that same vector, giving a fixed point. -/
theorem simplex_fixed (f : ↥(simplex I) → I → ℝ) (hf : Continuous f)
    (hmem : ∀ v, f v ∈ simplex I) : ∃ v : ↥(simplex I), f v = v.val := by
  let _ : CompactSpace ↥(simplex I) :=
    isCompact_iff_compactSpace.mp (simplex_compact I)
  obtain ⟨v₀, hv₀⟩ := simplex_nonempty I
  let _ : Nonempty ↥(simplex I) := ⟨⟨v₀, hv₀⟩⟩
  let x : ↥(simplex I) → I → ℝ := fun v => v.val
  have cx : Continuous x := continuous_subtype_val
  have hc (v : ↥(simplex I)) : ∃ i, x v i ≤ f v i := by
    by_contra hn
    have hl (i : I) : f v i < v.val i := lt_of_not_ge (fun h => hn ⟨i, h⟩)
    obtain ⟨i⟩ := ‹Nonempty I›
    have hlt : (∑ j, f v j) < ∑ j, v.val j :=
      Finset.sum_lt_sum (fun j _ => (hl j).le) ⟨i, Finset.mem_univ i, hl i⟩
    rw [(hmem v).2, v.property.2] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨m, hb, hd, hw⟩ := compact_witness x f
    (fun i => (continuous_apply i).comp cx)
    (fun i => (continuous_apply i).comp hf)
    (fun v => simplex_bound v.property) (fun v => (hmem v).1) hc
  have hm : m ∈ simplex I := by
    refine ⟨fun i => (hb i).1, ?_⟩
    apply le_antisymm
    · obtain ⟨i⟩ := ‹Nonempty I›
      obtain ⟨v, hv, _⟩ := hw i
      have hle : (∑ j, m j) ≤ ∑ j, v.val j :=
        Finset.sum_le_sum (fun j _ => hv j)
      exact hle.trans v.property.2.le
    · apply le_of_not_gt
      intro hs
      have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      let e := (1 - ∑ j, m j) / (Fintype.card I : ℝ)
      have he : 0 < e := div_pos (sub_pos.mpr hs) hn
      have hscale : (Fintype.card I : ℝ) * e = 1 - ∑ j, m j :=
        mul_div_cancel₀ _ hn.ne'
      let y : I → ℝ := fun i => m i + e
      have hy : y ∈ simplex I := by
        refine ⟨fun i => add_nonneg (hb i).1 he.le, ?_⟩
        dsimp only [y]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hscale]
        ring
      obtain ⟨i, hi⟩ := hd ⟨y, hy⟩
      exact (not_le_of_gt (lt_add_of_pos_right (m i) he)) hi
  let v : ↥(simplex I) := ⟨m, hm⟩
  refine ⟨v, (simplex_le_eq hm (hmem v) ?_).symm⟩
  intro i
  obtain ⟨u, hu, hi⟩ := hw i
  have he : v = u := Subtype.ext (simplex_le_eq hm u.property hu)
  rw [he]
  exact hi

end
end FE073.Scarf



namespace FE073
noncomputable section
open MeasureTheory Filter
open scoped Topology Classical

/-! Existence on arbitrary finite menus. A distribution on pure profiles
is used as the parameter of a single simplex. Its marginals are mixed
strategies, and their independent product is used for all payoff laws. -/

namespace Scarf

/-- Compactness converts simultaneous inequalities with arbitrarily large
multipliers into simultaneous weak nonpositivity. -/
theorem compact_inequalities {Z K : Type} [TopologicalSpace Z] [CompactSpace Z]
    (f : K → Z → ℝ) (hf : ∀ k, Continuous (f k))
    (hw : ∀ b : ℝ, 0 ≤ b → ∃ z : Z, ∀ k, b * f k z ≤ 1) :
    ∃ z : Z, ∀ k, f k z ≤ 0 := by
  let U : ℕ → Set Z := fun n => ⋃ k, {z | 1 < (n : ℝ) * f k z}
  have hop (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iUnion
    intro k
    exact isOpen_lt continuous_const (continuous_const.mul (hf k))
  by_contra hn
  have hcover : Set.univ ⊆ ⋃ n, U n := by
    intro z _
    have hex : ∃ k, 0 < f k z := by
      by_contra h
      exact hn ⟨z, fun k => le_of_not_gt (fun hk => h ⟨k, hk⟩)⟩
    obtain ⟨k, hk⟩ := hex
    obtain ⟨n, hbig⟩ := exists_nat_gt (1 / f k z)
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
      ⟨k, (div_lt_iff₀ hk).mp hbig⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hop hcover
  let b : ℝ := ∑ n ∈ s, (n : ℝ)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun n _ => Nat.cast_nonneg n)
  obtain ⟨z, hz⟩ := hw b hb
  obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ z))
  obtain ⟨hns, hu⟩ := Set.mem_iUnion.mp hn'
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hu
  change 1 < (n : ℝ) * f k z at hk
  have hp : 0 < f k z := pos_of_mul_pos_right (lt_trans zero_lt_one hk)
    (Nat.cast_nonneg n)
  have hnb : (n : ℝ) ≤ b := Finset.single_le_sum
    (fun m _ => Nat.cast_nonneg m) hns
  exact (not_le_of_gt hk) ((mul_le_mul_of_nonneg_right hnb hp.le).trans (hz k))

end Scarf

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Game

abbrev Joint (G : Game I) := ↥(Scarf.simplex G.Pure)

/-- A coordinate marginal of a distribution on pure profiles. -/
def marginal (G : Game I) (w : G.Pure → ℝ) (i : I) (a : G.A i) : ℝ :=
  ∑ x : G.Pure, if x i = a then w x else 0

def project (G : Game I) (z : G.Joint) : Mixed G where
  prob := G.marginal z.val
  nonneg i a := by
    unfold marginal
    refine Finset.sum_nonneg ?_
    intro x _
    by_cases he : x i = a <;> simp [he, z.property.1 x]
  total i := by
    unfold marginal
    rw [Finset.sum_comm]
    simpa using z.property.2

theorem continuous_project (G : Game I) (i : I) (a : G.A i) :
    Continuous (fun z : G.Joint => (G.project z).prob i a) := by
  change Continuous (fun z : G.Joint =>
    ∑ x : G.Pure, if x i = a then z.val x else 0)
  refine continuous_finsetSum _ ?_
  intro x _
  by_cases he : x i = a
  · simp only [ite_eq_left he]
    exact (continuous_apply x).comp continuous_subtype_val
  · simp only [ite_eq_right he]
    exact continuous_const

/-- The marginal of an independent product recovers the original strategy.
The proof allows arbitrary dependent menus and zero-probability actions. -/
theorem marginal_mass (G : Game I) (p : Mixed G) (i : I) (a : G.A i) :
    G.marginal p.mass i a = p.prob i a := by
  let q : ∀ j, G.A j → ℝ := Function.update p.prob i
    (fun b => if b = a then p.prob i b else 0)
  have hsum (j : I) : (∑ b, q j b) = if j = i then p.prob i a else 1 := by
    by_cases hj : j = i
    · subst j
      simp [q]
    · simp only [q, Function.update_of_ne hj, ite_eq_right hj, p.total]
  have hprod (x : G.Pure) : (∏ j, q j (x j)) =
      if x i = a then p.mass x else 0 := by
    by_cases he : x i = a
    · rw [ite_eq_left he]
      unfold Mixed.mass
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj : j = i
      · subst j
        simp [q, he]
      · simp only [q, Function.update_of_ne hj]
    · rw [ite_eq_right he]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [q, he]
  calc
    G.marginal p.mass i a = ∑ x : G.Pure, ∏ j, q j (x j) :=
      Finset.sum_congr rfl (fun x _ => (hprod x).symm)
    _ = ∏ j, ∑ b, q j b := (Fintype.prod_sum q).symm
    _ = p.prob i a := by simp [hsum]

/-- The simplex fixed point gives a fixed point of every continuous
response on mixed strategies parametrized by the joint simplex. -/
theorem fixed_mixed (G : Game I) (R : G.Joint → Mixed G)
    (hR : ∀ i a, Continuous (fun z => (R z).prob i a)) :
    ∃ z : G.Joint, ∀ i a, (G.project z).prob i a = (R z).prob i a := by
  have hc : Continuous (fun z : G.Joint => (R z).mass) := by
    apply continuous_pi
    intro x
    exact continuous_finsetProd _ (fun i _ => hR i (x i))
  have hm (z : G.Joint) : (R z).mass ∈ Scarf.simplex G.Pure :=
    ⟨(R z).mass_nonneg, (R z).mass_total⟩
  obtain ⟨z, hz⟩ := Scarf.simplex_fixed (I := G.Pure)
    (fun v : G.Joint => (R v).mass) hc hm
  refine ⟨z, ?_⟩
  intro i a
  change G.marginal z.val i a = (R z).prob i a
  rw [← hz]
  exact G.marginal_mass (R z) i a

end Game

namespace Mixed

variable {G : Game I}

/-- Logit response to a specified array of pure-action scores. -/
def Responds (p : Mixed G) (U : ∀ i, G.A i → ℝ) (β : ℝ) : Prop :=
  ∀ i a, p.prob i a = Real.exp (β * U i a) / (∑ b, Real.exp (β * U i b))

variable {p : Mixed G} {U : ∀ i, G.A i → ℝ} {β : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem Responds.full (h : p.Responds U β) : p.FullSupport := by
  intro i a
  rw [h i a]
  exact div_pos (Real.exp_pos _) (expSum_pos (fun b => β * U i b))

omit [Fintype I] [DecidableEq I] in
theorem Responds.odds (h : p.Responds U β) (i : I) (a b : G.A i) :
    p.prob i a = Real.exp (β * (U i a - U i b)) * p.prob i b := by
  rw [h i a, h i b, mul_sub, Real.exp_sub, ← mul_div_assoc,
    div_mul_cancel₀ _ (Real.exp_pos _).ne']

omit [Fintype I] [DecidableEq I] in
/-- The logit odds bound the probability-weighted gain from every pure
replacement. The same bound works as precision grows without limit. -/
theorem Responds.gain_bound (h : p.Responds U β) (i : I) (a b : G.A i) :
    β * ((U i a - U i b) * p.prob i b) ≤ 1 := by
  have hp : p.prob i ∈ Scarf.simplex (G.A i) := ⟨p.nonneg i, p.total i⟩
  have he : β * (U i a - U i b) ≤ Real.exp (β * (U i a - U i b)) := by
    linarith only [Real.add_one_le_exp (β * (U i a - U i b))]
  calc
    _ = (β * (U i a - U i b)) * p.prob i b := (mul_assoc _ _ _).symm
    _ ≤ Real.exp (β * (U i a - U i b)) * p.prob i b :=
      mul_le_mul_of_nonneg_right he (p.nonneg i b)
    _ = p.prob i a := (h.odds i a b).symm
    _ ≤ 1 := (Scarf.simplex_bound hp a).2

section ContinuousProfiles

variable {Z : Type} [TopologicalSpace Z]

omit [Fintype I] [DecidableEq I] in
theorem continuous_softmax (G : Game I) (u : Z → ∀ i, G.A i → ℝ)
    (hu : ∀ i a, Continuous (fun z => u z i a)) (i : I) (a : G.A i) :
    Continuous (fun z => (softmax G (u z)).prob i a) := by
  have hs : Continuous (fun z => ∑ b, Real.exp (u z i b)) :=
    continuous_finsetSum _ (fun b _ => Real.continuous_exp.comp (hu i b))
  exact (Real.continuous_exp.comp (hu i a)).div hs
    (fun z => (expSum_pos (u z i)).ne')

theorem continuous_law (p : Z → Mixed G)
    (hp : ∀ i a, Continuous (fun z => (p z).prob i a)) (i : I) (a : G.A i)
    (f : ℝ → ℝ) : Continuous (fun z => (p z).law i a f) := by
  have hm (x : G.Pure) : Continuous (fun z => (p z).mass x) :=
    continuous_finsetProd _ (fun j _ => hp j (x j))
  unfold law
  exact continuous_finsetSum _ (fun x _ => (hm x).mul continuous_const)

theorem continuous_expected (p : Z → Mixed G)
    (hp : ∀ i a, Continuous (fun z => (p z).prob i a)) (i : I) (a : G.A i) :
    Continuous (fun z => (p z).expected i a) :=
  continuous_law p hp i a id

theorem continuous_draw_kReal (p : Z → Mixed G)
    (hp : ∀ i a, Continuous (fun z => (p z).prob i a)) (i : I) (a : G.A i)
    (t : ℝ) : Continuous (fun z => ((p z).draw i a).kReal t) := by
  by_cases ht : t = 0
  · simp only [Lottery.kReal, ite_eq_left ht]
    exact continuous_law p hp i a id
  · have hm : Continuous (fun z => ((p z).draw i a).mgf t) :=
      continuous_law p hp i a (fun x => Real.exp (t * x))
    simp only [Lottery.kReal, ite_eq_right ht]
    exact (hm.log (fun z => (((p z).draw i a).mgf_pos t).ne')).div_const t

omit [Fintype I] [DecidableEq I] in
/-- If every nonnegative precision is attainable in a compact continuous
family, some member of that family maximizes the scores on support. -/
theorem best_of_responses [CompactSpace Z] (p : Z → Mixed G)
    (u : Z → ∀ i, G.A i → ℝ)
    (hp : ∀ i a, Continuous (fun z => (p z).prob i a))
    (hu : ∀ i a, Continuous (fun z => u z i a))
    (hr : ∀ β : ℝ, 0 ≤ β → ∃ z, (p z).Responds (u z) β) :
    ∃ z, ∀ (i : I) (a b : G.A i), 0 < (p z).prob i b → u z i a ≤ u z i b := by
  let f : (Σ i : I, G.A i × G.A i) → Z → ℝ := fun k z =>
    (u z k.1 k.2.1 - u z k.1 k.2.2) * (p z).prob k.1 k.2.2
  have hf (k : Σ i : I, G.A i × G.A i) : Continuous (f k) :=
    ((hu k.1 k.2.1).sub (hu k.1 k.2.2)).mul (hp k.1 k.2.2)
  have hw (β : ℝ) (hβ : 0 ≤ β) : ∃ z, ∀ k, β * f k z ≤ 1 := by
    obtain ⟨z, hz⟩ := hr β hβ
    exact ⟨z, fun k => hz.gain_bound k.1 k.2.1 k.2.2⟩
  obtain ⟨z, hz⟩ := Scarf.compact_inequalities f hf hw
  refine ⟨z, ?_⟩
  intro i a b hb
  apply le_of_not_gt
  intro hgt
  exact (not_le_of_gt (mul_pos (sub_pos.mpr hgt) hb)) (hz ⟨i, a, b⟩)

end ContinuousProfiles
end Mixed

namespace Game

/-- Existence for any continuous score array on the joint simplex. -/
theorem fixed_response (G : Game I) (u : G.Joint → ∀ i, G.A i → ℝ)
    (hu : ∀ i a, Continuous (fun z => u z i a)) (β : ℝ) :
    ∃ z : G.Joint, (G.project z).Responds (u z) β := by
  let v : G.Joint → ∀ i, G.A i → ℝ := fun z i a => β * u z i a
  have hv (i : I) (a : G.A i) : Continuous (fun z => v z i a) :=
    continuous_const.mul (hu i a)
  exact G.fixed_mixed (fun z => Mixed.softmax G (v z))
    (Mixed.continuous_softmax G v hv)

theorem fixed_best (G : Game I) (u : G.Joint → ∀ i, G.A i → ℝ)
    (hu : ∀ i a, Continuous (fun z => u z i a)) :
    ∃ z : G.Joint, ∀ (i : I) (a b : G.A i),
      0 < (G.project z).prob i b → u z i a ≤ u z i b := by
  let _ : CompactSpace G.Joint :=
    isCompact_iff_compactSpace.mp (Scarf.simplex_compact G.Pure)
  exact Mixed.best_of_responses G.project u G.continuous_project hu
    (fun β _ => G.fixed_response u hu β)

/-- Finite precision is common to every player here. -/
theorem exists_logit (G : Game I) (β : ℝ) : ∃ p : Mixed G, p.Logit β := by
  obtain ⟨z, hz⟩ := G.fixed_response (fun z => (G.project z).expected)
    (Mixed.continuous_expected G.project G.continuous_project) β
  exact ⟨G.project z, hz⟩

theorem exists_nash (G : Game I) : ∃ p : Mixed G, p.Nash := by
  obtain ⟨z, hz⟩ := G.fixed_best (fun z => (G.project z).expected)
    (Mixed.continuous_expected G.project G.continuous_project)
  exact ⟨G.project z, hz⟩

end Game

namespace Mixed

variable {G : Game I}

/-- A reference profile giving every pure realization positive mass. -/
def uniform (G : Game I) : Mixed G := softmax G (fun _ _ => 0)

omit [Fintype I] [DecidableEq I] in
theorem uniform_full (G : Game I) : (uniform G).FullSupport := by
  intro i a
  exact div_pos (Real.exp_pos 0) (expSum_pos (fun _ : G.A i => 0))

theorem draw_extrema (p q : Mixed G) (hq : q.FullSupport) (i : I) (a : G.A i) :
    (q.draw i a).low ≤ (p.draw i a).low ∧ (p.draw i a).high ≤ (q.draw i a).high := by
  have hin (x : ℝ) (hx : (p.draw i a).Hit x) : (q.draw i a).Hit x := by
    obtain ⟨v, _, hv⟩ := (p.draw_hit i a x).mp hx
    exact (q.draw_hit i a x).mpr ⟨v, hq.mass_pos v, hv⟩
  exact ⟨(q.draw i a).low_le (hin _ (p.draw i a).low_hit),
    (q.draw i a).le_high (hin _ (p.draw i a).high_hit)⟩

/-- For constructing a fixed point only, the two infinite parameters use
extrema over all possible opposing profiles. Finite parameters retain the
actual mixed-strategy probabilities at every stage. -/
def extendedScore (p : Mixed G) (i : I) (a : G.A i) (t : EReal) : ℝ :=
  if t = ⊥ ∨ t = ⊤ then ((uniform G).draw i a).score t else (p.draw i a).score t

def extendedValue (p : Mixed G) (μ : Measure EReal) (i : I) (a : G.A i) : ℝ :=
  ∫ t, p.extendedScore i a t ∂μ

theorem extendedScore_bounds (p : Mixed G) (i : I) (a : G.A i) (t : EReal) :
    ((uniform G).draw i a).low ≤ p.extendedScore i a t ∧
    p.extendedScore i a t ≤ ((uniform G).draw i a).high := by
  unfold extendedScore
  by_cases ht : t = ⊥ ∨ t = ⊤
  · rw [ite_eq_left ht]
    exact Lottery.score_bounds _ _
  · rw [ite_eq_right ht]
    have he := p.draw_extrema (uniform G) (uniform_full G) i a
    have hb := (p.draw i a).score_bounds t
    exact ⟨he.1.trans hb.1, hb.2.trans he.2⟩

theorem extendedScore_measurable (p : Mixed G) (i : I) (a : G.A i) :
    Measurable (p.extendedScore i a) := by
  have he : MeasurableSet {t : EReal | t = ⊥ ∨ t = ⊤} :=
    (measurableSet_singleton (⊥ : EReal)).union (measurableSet_singleton (⊤ : EReal))
  unfold extendedScore
  exact Measurable.ite he ((uniform G).draw i a).continuous_score.measurable
    (p.draw i a).continuous_score.measurable

theorem extendedScore_of_full (p : Mixed G) (hp : p.FullSupport)
    (i : I) (a : G.A i) : p.extendedScore i a = (p.draw i a).score := by
  have h₁ := p.draw_extrema (uniform G) (uniform_full G) i a
  have h₂ := (uniform G).draw_extrema p hp i a
  funext t
  unfold extendedScore
  by_cases ht : t = ⊥ ∨ t = ⊤
  · rw [ite_eq_left ht]
    rcases ht with rfl | rfl
    · rw [Lottery.score_bot, Lottery.score_bot]
      exact le_antisymm h₁.1 h₂.1
    · rw [Lottery.score_top, Lottery.score_top]
      exact le_antisymm h₂.2 h₁.2
  · exact ite_eq_right ht

theorem extendedValue_of_full (p : Mixed G) (hp : p.FullSupport)
    (μ : Measure EReal) (i : I) (a : G.A i) :
    p.extendedValue μ i a = Lottery.value μ (p.draw i a) := by
  unfold extendedValue Lottery.value
  rw [p.extendedScore_of_full hp i a]

theorem extendedValue_of_noEndpoints (p : Mixed G) {μ : Measure EReal}
    (hμ : Lottery.NoEndpoints μ) (i : I) (a : G.A i) :
    p.extendedValue μ i a = Lottery.value μ (p.draw i a) := by
  have hn : ∀ᵐ t ∂μ, ¬ (t = ⊥ ∨ t = ⊤) := by
    apply ae_iff.mpr
    simp only [not_not]
    exact measure_union_null hμ.1 hμ.2
  unfold extendedValue Lottery.value
  apply integral_congr_ae
  filter_upwards [hn] with t ht
  exact ite_eq_right ht

variable {Z : Type} [TopologicalSpace Z]

theorem continuous_extendedScore (p : Z → Mixed G)
    (hp : ∀ i a, Continuous (fun z => (p z).prob i a)) (i : I) (a : G.A i)
    (t : EReal) : Continuous (fun z => (p z).extendedScore i a t) := by
  by_cases ht : t = ⊥ ∨ t = ⊤
  · simp only [extendedScore, ite_eq_left ht]
    exact continuous_const
  · have hb : t ≠ ⊥ := fun h => ht (Or.inl h)
    have hu : t ≠ ⊤ := fun h => ht (Or.inr h)
    simp only [extendedScore, ite_eq_right ht, Lottery.score, ite_eq_right hb,
      ite_eq_right hu]
    exact continuous_draw_kReal p hp i a t.toReal

/-- Bounded convergence on a probability space, proved using continuity
of measure from below. For each tolerance, the sets on which the entire
remaining sequence is close increase to the whole parameter space. -/
private theorem continuous_bounded_integral [FirstCountableTopology Z]
    (μ : Measure EReal) [IsProbabilityMeasure μ] (f : Z → EReal → ℝ)
    (hf : ∀ z, Measurable (f z)) (hc : ∀ t, Continuous (fun z => f z t))
    (M : ℝ) (hb : ∀ z t, ‖f z t‖ ≤ M) :
    Continuous (fun z => ∫ t, f z t ∂μ) := by
  have hi (z : Z) : Integrable (f z) μ := by
    exact (integrable_const (μ := μ) M).mono' (hf z).aestronglyMeasurable
      (Eventually.of_forall (hb z))
  apply continuous_iff_seqContinuous.mpr
  intro u z hu
  change Tendsto (fun n => ∫ t, f (u n) t ∂μ) atTop (𝓝 (∫ t, f z t ∂μ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith only [hε]
  let A : ℕ → Set EReal := fun n =>
    ⋂ k : ℕ, {t : EReal | n ≤ k → |f (u k) t - f z t| ≤ ε / 2}
  have hm (n : ℕ) : MeasurableSet (A n) := by
    apply MeasurableSet.iInter
    intro k
    by_cases hnk : n ≤ k
    · simp only [hnk, true_implies]
      have habs : Continuous (fun x : ℝ => |x|) := continuous_id.abs
      have hd : Measurable (fun t => f (u k) t - f z t) :=
        (hf (u k)).sub (hf z)
      have ha : Measurable (fun t => |f (u k) t - f z t|) :=
        habs.measurable.comp hd
      exact measurableSet_le ha measurable_const
    · simp [hnk]
  have hmono : Monotone A := by
    intro n m hnm t ht
    apply Set.mem_iInter.mpr
    intro k hmk
    have hk : n ≤ k → |f (u k) t - f z t| ≤ ε / 2 := Set.mem_iInter.mp ht k
    exact hk (hnm.trans hmk)
  have hall : (⋃ n, A n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    have ht : Tendsto (fun k => f (u k) t) atTop (𝓝 (f z t)) :=
      ((hc t).tendsto z).comp hu
    obtain ⟨n, hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht _ hhalf)
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iInter.mpr ?_⟩
    intro k hnk
    have h := hn k hnk
    rw [Real.dist_eq] at h
    exact h.le
  have hmass : Tendsto (fun n => μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
    tendsto_measure_iUnion_atTop hmono
  rw [hall, measure_univ] at hmass
  have hr : Tendsto (fun n => (μ (A n)).toReal) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hmass
  have hlim : Tendsto (fun n => ε / 2 + 2 * M * (1 - (μ (A n)).toReal))
      atTop (𝓝 (ε / 2 + 2 * M * (1 - 1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hr))
  have hlast : ε / 2 + 2 * M * (1 - 1) < ε := by
    rw [sub_self, mul_zero, add_zero]
    linarith only [hε]
  filter_upwards [hlim.eventually (Iio_mem_nhds hlast)] with n hn
  change ε / 2 + 2 * M * (1 - (μ (A n)).toReal) < ε at hn
  let U : EReal → ℝ := (A n).indicator (fun _ => (1 : ℝ))
  let g : EReal → ℝ := fun t => ε / 2 + 2 * M * (1 - U t)
  have hU : Integrable U μ := ScorePrice.integrable_indicator_aux (hm n)
    (integrable_const (μ := μ) (1 : ℝ))
  have hv : Integrable (fun t => 1 - U t) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).sub hU
  have hg : Integrable g μ :=
    (integrable_const (μ := μ) (ε / 2)).add (hv.const_mul (2 * M))
  have hd : Integrable (fun t => f (u n) t - f z t) μ := (hi (u n)).sub (hi z)
  have hdom (t : EReal) : ‖f (u n) t - f z t‖ ≤ g t := by
    by_cases ht : t ∈ A n
    · have hsmall : n ≤ n → |f (u n) t - f z t| ≤ ε / 2 :=
        Set.mem_iInter.mp ht n
      simpa [g, U, ht, Real.norm_eq_abs] using hsmall le_rfl
    · have hlarge : ‖f (u n) t - f z t‖ ≤ ε / 2 + 2 * M := by
        linarith only [norm_sub_le (f (u n) t) (f z t), hb (u n) t, hb z t, hhalf]
      simpa [g, U, ht] using hlarge
  have he : (∫ t, g t ∂μ) = ε / 2 + 2 * M * (1 - (μ (A n)).toReal) := by
    have hI : (∫ t, U t ∂μ) = (μ (A n)).toReal :=
      ScorePrice.integral_one_on μ (hm n)
    unfold g
    rw [integral_add (integrable_const (ε / 2)) (hv.const_mul (2 * M)),
      integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hU, hI]
    simp
  rw [Real.dist_eq, ← integral_sub (hi (u n)) (hi z), ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  refine lt_of_le_of_lt (integral_mono hd.norm hg hdom) ?_
  rw [he]
  exact hn

/-- The reference extrema provide one integrable bound independent of the
mixed strategies. Bounded convergence gives continuity even at profiles
with zero probability on some actions. -/
theorem continuous_extendedValue [FirstCountableTopology Z]
    (p : Z → Mixed G) (hp : ∀ i a, Continuous (fun z => (p z).prob i a))
    (μ : Measure EReal) [IsProbabilityMeasure μ] (i : I) (a : G.A i) :
    Continuous (fun z => (p z).extendedValue μ i a) := by
  let X := (uniform G).draw i a
  let M := max |X.low| |X.high|
  have hb (z : Z) (t : EReal) : ‖(p z).extendedScore i a t‖ ≤ M := by
    obtain ⟨hl, hu⟩ := (p z).extendedScore_bounds i a t
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · have he : -X.low ≤ M := (neg_le_abs X.low).trans (le_max_left _ _)
      change X.low ≤ (p z).extendedScore i a t at hl
      linarith only [he, hl]
    · exact hu.trans ((le_abs_self X.high).trans (le_max_right _ _))
  exact continuous_bounded_integral μ (fun z => (p z).extendedScore i a)
    (fun z => (p z).extendedScore_measurable i a)
    (continuous_extendedScore p hp i a) M hb

end Mixed

namespace Game

/-- Logit equilibria exist for every Borel probability on the extended
parameter interval. Full support at the fixed point restores the actual
support extrema in the economic payoff laws. -/
theorem exists_valueLogit (G : Game I) (μ : Measure EReal) [IsProbabilityMeasure μ]
    (β : ℝ) : ∃ p : Mixed G, p.ValueLogit (Lottery.value μ) β := by
  obtain ⟨z, hz⟩ := G.fixed_response (fun z => (G.project z).extendedValue μ)
    (Mixed.continuous_extendedValue G.project G.continuous_project μ) β
  have hp := hz.full
  refine ⟨G.project z, ?_⟩
  intro i a
  have h := hz i a
  simpa only [Mixed.extendedValue_of_full _ hp] using h

/-- With no endpoint atoms the auxiliary values agree with the actual
lottery evaluations for every profile. The support equilibrium can have
zero probabilities and imposes no restriction among tied maximizers. -/
theorem exists_valueBest (G : Game I) (μ : Measure EReal) [IsProbabilityMeasure μ]
    (hn : Lottery.NoEndpoints μ) : ∃ p : Mixed G, p.ValueBest (Lottery.value μ) := by
  obtain ⟨z, hz⟩ := G.fixed_best (fun z => (G.project z).extendedValue μ)
    (Mixed.continuous_extendedValue G.project G.continuous_project μ)
  refine ⟨G.project z, ?_⟩
  intro i a b hb
  simpa only [Mixed.extendedValue_of_noEndpoints _ hn] using hz i a b hb

end Game
end
end FE073





namespace FE073
noncomputable section
open MeasureTheory

/-! Full solution correspondences. The existence proofs above supply a
selection at every game. The product requirements apply to every pair
of selections, including different selections of the same game. -/

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I]

def supportFamily (D : Domain I) (V : Lottery → ℝ)
    (ex : ∀ G : Game I, ∃ p : Mixed G, p.ValueBest V) : Correspondence D where
  select G _ := {p : Mixed G | p.ValueBest V}
  inhabited G _ := ex G

def responseFamily (D : Domain I) (V : Lottery → ℝ) (β : ℝ)
    (ex : ∀ G : Game I, ∃ p : Mixed G, p.ValueLogit V β) : Correspondence D where
  select G _ := {p : Mixed G | p.ValueLogit V β}
  inhabited G _ := ex G

theorem supportFamily_closed (D : Domain I) (V : Lottery → ℝ)
    (ex : ∀ G : Game I, ∃ p : Mixed G, p.ValueBest V) (ha : Lottery.Adds V) :
    (supportFamily D V ex).Anonymous ∧ (supportFamily D V ex).Brackets := by
  constructor
  · intro G g σ p
    exact (p.valueBest_rename_iff σ V).symm
  · intro G H g h p q hp hq
    have hp' : p.ValueBest V := hp
    have hq' : q.ValueBest V := hq
    exact hp'.tensor hq' ha

theorem responseFamily_closed (D : Domain I) (V : Lottery → ℝ) (β : ℝ)
    (ex : ∀ G : Game I, ∃ p : Mixed G, p.ValueLogit V β) (ha : Lottery.Adds V) :
    (responseFamily D V β ex).Anonymous ∧ (responseFamily D V β ex).Brackets := by
  constructor
  · intro G g σ p
    exact (p.valueLogit_rename_iff σ V β).symm
  · intro G H g h p q hp hq
    have hp' : p.ValueLogit V β := hp
    have hq' : q.ValueLogit V β := hq
    exact hp'.tensor hq' ha

/-- All ordinary mixed Nash equilibria of each game. -/
def nashFamily (D : Domain I) : Correspondence D :=
  supportFamily D Lottery.mean (fun G => G.exists_nash)

/-- All ordinary logit equilibria at one fixed precision. -/
def logitFamily (D : Domain I) (β : ℝ) : Correspondence D :=
  responseFamily D Lottery.mean β (fun G => G.exists_logit β)

/-- All support equilibria for the specified evaluation of risk. -/
def valueBestFamily (D : Domain I) (μ : Measure EReal) [IsProbabilityMeasure μ]
    (hn : Lottery.NoEndpoints μ) : Correspondence D :=
  supportFamily D (Lottery.value μ) (fun G => G.exists_valueBest μ hn)

/-- All logit equilibria for the specified evaluation of risk. -/
def valueLogitFamily (D : Domain I) (μ : Measure EReal) [IsProbabilityMeasure μ]
    (β : ℝ) : Correspondence D :=
  responseFamily D (Lottery.value μ) β (fun G => G.exists_valueLogit μ β)

theorem mem_nashFamily (D : Domain I) (G : Game I) (g : D.mem G) (p : Mixed G) :
    p ∈ (nashFamily D).select G g ↔ p.Nash := Iff.rfl

theorem mem_logitFamily (D : Domain I) (β : ℝ) (G : Game I) (g : D.mem G)
    (p : Mixed G) : p ∈ (logitFamily D β).select G g ↔ p.Logit β := Iff.rfl

theorem mem_valueBestFamily (D : Domain I) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (hn : Lottery.NoEndpoints μ)
    (G : Game I) (g : D.mem G) (p : Mixed G) :
    p ∈ (valueBestFamily D μ hn).select G g ↔ p.ValueBest (Lottery.value μ) := Iff.rfl

theorem mem_valueLogitFamily (D : Domain I) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (β : ℝ) (G : Game I) (g : D.mem G) (p : Mixed G) :
    p ∈ (valueLogitFamily D μ β).select G g ↔ p.ValueLogit (Lottery.value μ) β :=
  Iff.rfl

theorem nashFamily_valid (D : Domain I) :
    (nashFamily D).Anonymous ∧ (nashFamily D).Brackets ∧
      (nashFamily D).PayoffMonotone := by
  obtain ⟨ha, hb⟩ := supportFamily_closed D Lottery.mean
    (fun G => G.exists_nash) Lottery.mean_conv
  refine ⟨ha, hb, ?_⟩
  apply ExpectedRestriction.monotone
  left
  intro G g p hp
  exact hp

theorem logitFamily_valid (D : Domain I) (β : ℝ) (hβ : 0 ≤ β) :
    (logitFamily D β).Anonymous ∧ (logitFamily D β).Brackets ∧
      (logitFamily D β).PayoffMonotone := by
  obtain ⟨ha, hb⟩ := responseFamily_closed D Lottery.mean β
    (fun G => G.exists_logit β) Lottery.mean_conv
  refine ⟨ha, hb, ?_⟩
  apply ExpectedRestriction.monotone
  right
  exact ⟨β, hβ, fun _ _ _ hp => hp⟩

theorem valueBestFamily_valid (D : Domain I) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (hn : Lottery.NoEndpoints μ) :
    (valueBestFamily D μ hn).Anonymous ∧ (valueBestFamily D μ hn).Brackets ∧
      (valueBestFamily D μ hn).LotteryMonotone := by
  obtain ⟨ha, hb⟩ := supportFamily_closed D (Lottery.value μ)
    (fun G => G.exists_valueBest μ hn) (Lottery.value_adds μ)
  refine ⟨ha, hb, ?_⟩
  apply LotteryRestriction.monotone
  left
  exact ⟨μ, inferInstance, hn, fun _ _ _ hp => hp⟩

theorem valueLogitFamily_valid (D : Domain I) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (β : ℝ) (hβ : 0 ≤ β) :
    (valueLogitFamily D μ β).Anonymous ∧ (valueLogitFamily D μ β).Brackets ∧
      (valueLogitFamily D μ β).LotteryMonotone := by
  obtain ⟨ha, hb⟩ := responseFamily_closed D (Lottery.value μ) β
    (fun G => G.exists_valueLogit μ β) (Lottery.value_adds μ)
  refine ⟨ha, hb, ?_⟩
  apply LotteryRestriction.monotone
  right
  exact ⟨μ, β, inferInstance, hβ, fun _ _ _ hp => hp⟩

theorem logitFamily_strict (D : Domain I) (β : ℝ) (hβ : 0 < β) :
    (logitFamily D β).StrictPayoffMonotone := by
  intro G g p hp i a b h
  have hl : p.Logit β := hp
  exact (hl i).strict_monotone hβ a b h

theorem valueLogitFamily_strict (D : Domain I) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (hm : Lottery.HasFiniteMass μ)
    (β : ℝ) (hβ : 0 < β) : (valueLogitFamily D μ β).StrictLotteryMonotone := by
  apply StrictLotteryRestriction.monotone
  exact ⟨μ, β, inferInstance, hm, hβ, fun _ _ _ hp => hp⟩

variable {D : Domain I} {S : Correspondence D}

theorem StrictPayoffMonotone.weak (h : S.StrictPayoffMonotone) :
    S.PayoffMonotone := by
  intro G g p hp i a b hab
  exact (h G g p hp i a b hab).le

theorem StrictPayoffMonotone.lottery (h : S.StrictPayoffMonotone) :
    S.StrictLotteryMonotone := by
  intro G g p hp i a b hab
  have hd := (p.draw_dominates i a b).mpr hab
  exact h G g p hp i a b (Lottery.ev_lt_of_dominates hd id strictMono_id)

/-- The common-parameter inclusions characterize monotonicity among
anonymous correspondences that already satisfy forward bracketing. -/
theorem expected_iff (S : Correspondence D) (A : S.Anonymous) (B : S.Brackets) :
    S.PayoffMonotone ↔ S.ExpectedRestriction :=
  ⟨S.expectedRestriction A B, ExpectedRestriction.monotone⟩

theorem lottery_iff [Nontrivial I] (S : Correspondence D)
    (bits : D.mem (Game.bits I)) (games : ∀ m : ℝ, D.mem (Endpoint.arena I m))
    (A : S.Anonymous) (B : S.Brackets) :
    S.LotteryMonotone ↔ S.LotteryRestriction :=
  ⟨S.lottery_restriction bits games A B, LotteryRestriction.monotone⟩

theorem strict_expected_iff [Nontrivial I] (S : Correspondence D)
    (bits : D.mem (Game.bits I)) (A : S.Anonymous) (B : S.Brackets) :
    S.StrictPayoffMonotone ↔
      ∃ β : ℝ, 0 < β ∧ ∀ (G : Game I) (g : D.mem G) (p : Mixed G),
        p ∈ S.select G g → p.Logit β := by
  refine ⟨S.strict_expected bits A B, ?_⟩
  rintro ⟨β, hβ, hl⟩ G g p hp i a b hab
  exact (hl G g p hp i).strict_monotone hβ a b hab

end Correspondence

/-! Symmetric selections. The common-strategy construction is used only
for existence. All preceding necessity proofs allow arbitrary asymmetric
selections from a symmetric game. -/

namespace Mixed

variable {I : Type} {G H : Game I}

/-- Equality of strategies across players. The heterogeneous equality
allows the ambient game structure to have dependent menu types. When the
menus coincide this is ordinary equality of probability functions. -/
def Identical (p : Mixed G) : Prop := ∀ i j : I, HEq (p.prob i) (p.prob j)

theorem identical_rename_iff (p : Mixed G) (σ : Equiv.Perm I) :
    p.Identical ↔ (p.rename σ).Identical := by
  constructor
  · intro h i j
    exact h (σ i) (σ j)
  · intro h i j
    obtain ⟨a, rfl⟩ := σ.surjective i
    obtain ⟨b, rfl⟩ := σ.surjective j
    exact h a b

theorem Identical.tensor {p : Mixed G} {q : Mixed H}
    (hp : p.Identical) (hq : q.Identical) (hg : G.Symmetric) (hh : H.Symmetric) :
    (p.tensor q).Identical := by
  obtain ⟨B, f, d, u, rfl, _⟩ := hg
  obtain ⟨C, k, e, v, rfl, _⟩ := hh
  intro i j
  have ep : p.prob i = p.prob j := eq_of_heq (hp i j)
  have eq : q.prob i = q.prob j := eq_of_heq (hq i j)
  have he : (p.tensor q).prob i = (p.tensor q).prob j := by
    funext z
    exact congrArg₂ (fun x y : ℝ => x * y) (congrFun ep z.1) (congrFun eq z.2)
  exact heq_of_eq he

end Mixed

namespace SymmetricPlay

variable {I B : Type} [Fintype B] [Nonempty B]

abbrev arena (u : (I → B) → I → ℝ) : Game I :=
  Game.common B inferInstance inferInstance u

def Equivariant (u : (I → B) → I → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm I) (x : I → B) (i : I),
    u (fun j => x (σ j)) i = u x (σ i)

def diagonal (u : (I → B) → I → ℝ) (s : ↥(Scarf.simplex B)) : Mixed (arena u) where
  prob _ := s.val
  nonneg _ := s.property.1
  total _ := s.property.2

theorem identical (u : (I → B) → I → ℝ) (s : ↥(Scarf.simplex B)) :
    (diagonal u s).Identical := by
  intro i j
  exact HEq.rfl

theorem continuous_diagonal (u : (I → B) → I → ℝ) (i : I) (a : (arena u).A i) :
    Continuous (fun s : ↥(Scarf.simplex B) => (diagonal u s).prob i a) :=
  (continuous_apply (a : B)).comp continuous_subtype_val

variable [Fintype I] [DecidableEq I] {u : (I → B) → I → ℝ}

/-- At a common strategy, relabeling the profile leaves its mass unchanged
and sends a deviation to the same action at the relabeled player. -/
theorem same_draw (hu : Equivariant u) (s : ↥(Scarf.simplex B)) (i j : I) (a : B) :
    (diagonal u s).draw i a = (diagonal u s).draw j a := by
  let σ := Equiv.swap i j
  have hσ : σ i = j := Equiv.swap_apply_left i j
  let e : (I → B) ≃ (I → B) := (arena u).reindex σ
  let p := diagonal u s
  have hm (x : I → B) : p.mass (e x) = p.mass x :=
    Equiv.prod_comp σ (fun k => s.val (x k))
  have hd (x : I → B) : (arena u).outcome i a (e x) = (arena u).outcome j a x := by
    have he : Function.update (fun k : I => x (σ k)) i a =
        (fun k : I => Function.update x j a (σ k)) := by
      funext k
      by_cases hk : k = i
      · subst k
        rw [Function.update_self, hσ, Function.update_self]
      · have hn : σ k ≠ j := fun h => hk (σ.injective (h.trans hσ.symm))
        rw [Function.update_of_ne hk, Function.update_of_ne hn]
    change u (Function.update (fun k : I => x (σ k)) i a) i =
      u (Function.update x j a) j
    rw [he, hu σ (Function.update x j a) i, hσ]
  apply Lottery.ext
  intro f
  change (∑ x : I → B, p.mass x * f ((arena u).outcome i a x)) =
    ∑ x : I → B, p.mass x * f ((arena u).outcome j a x)
  refine (e.sum_comp (fun x => p.mass x * f ((arena u).outcome i a x))).symm.trans ?_
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [hm x, hd x]

/-- One player's continuous score array defines a response on the common
simplex. At the fixed point full support restores the actual evaluation,
and the equality of deviation laws verifies every player's response. -/
theorem logit [Nonempty I] (hu : Equivariant u) (V : Lottery → ℝ)
    (U : ↥(Scarf.simplex B) → I → B → ℝ)
    (hc : ∀ i a, Continuous (fun s => U s i a))
    (he : ∀ s, (diagonal u s).FullSupport → ∀ i a,
      U s i a = V ((diagonal u s).draw i a)) (β : ℝ) :
    ∃ s : ↥(Scarf.simplex B), (diagonal u s).ValueLogit V β := by
  obtain ⟨k⟩ := ‹Nonempty I›
  let W : ↥(Scarf.simplex B) → ∀ i, (arena u).A i → ℝ :=
    fun s _ a => β * U s k a
  let R : ↥(Scarf.simplex B) → Mixed (arena u) :=
    fun s => Mixed.softmax (arena u) (W s)
  have hw (i : I) (a : (arena u).A i) : Continuous (fun s => W s i a) :=
    continuous_const.mul (hc k a)
  have hr : Continuous (fun s => (R s).prob k) := by
    apply continuous_pi
    intro a
    exact Mixed.continuous_softmax (arena u) W hw k a
  have hm (s : ↥(Scarf.simplex B)) : (R s).prob k ∈ Scarf.simplex B :=
    ⟨(R s).nonneg k, (R s).total k⟩
  obtain ⟨s, hs⟩ := Scarf.simplex_fixed (I := B) (fun t => (R t).prob k) hr hm
  have hresp : (diagonal u s).Responds (fun _ a => U s k a) β := by
    intro i a
    exact congrFun hs.symm a
  refine ⟨s, ?_⟩
  intro i a
  have heq : U s k = (fun b : B => V ((diagonal u s).draw i b)) := by
    funext b
    rw [he s hresp.full k b, same_draw hu s k i b]
  have h : (diagonal u s).prob i a =
      Real.exp (β * U s k a) / (∑ b : B, Real.exp (β * U s k b)) := hresp i a
  rw [heq] at h
  exact h

/-- The common simplex is compact, so the large-precision argument stays
inside the set of identical strategies. -/
theorem best (u : (I → B) → I → ℝ) (V : Lottery → ℝ)
    (hc : ∀ (i : I) (a : B),
      Continuous (fun s => V ((diagonal u s).draw i a)))
    (hr : ∀ β : ℝ, ∃ s : ↥(Scarf.simplex B), (diagonal u s).ValueLogit V β) :
    ∃ s : ↥(Scarf.simplex B), (diagonal u s).ValueBest V := by
  let _ : CompactSpace ↥(Scarf.simplex B) :=
    isCompact_iff_compactSpace.mp (Scarf.simplex_compact B)
  exact Mixed.best_of_responses (diagonal u)
    (fun s i a => V ((diagonal u s).draw i a)) (continuous_diagonal u) hc
    (fun β _ => hr β)

variable [Nonempty I]

theorem expected_logit (hu : Equivariant u) (β : ℝ) :
    ∃ s : ↥(Scarf.simplex B), (diagonal u s).Logit β := by
  exact logit hu Lottery.mean (fun s i a => (diagonal u s).expected i a)
    (Mixed.continuous_expected (diagonal u) (continuous_diagonal u))
    (fun _ _ _ _ => rfl) β

theorem expected_nash (hu : Equivariant u) :
    ∃ s : ↥(Scarf.simplex B), (diagonal u s).Nash := by
  exact best u Lottery.mean
    (Mixed.continuous_expected (diagonal u) (continuous_diagonal u))
    (expected_logit hu)

theorem lottery_logit (hu : Equivariant u) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (β : ℝ) :
    ∃ s : ↥(Scarf.simplex B), (diagonal u s).ValueLogit (Lottery.value μ) β := by
  exact logit hu (Lottery.value μ) (fun s i a => (diagonal u s).extendedValue μ i a)
    (Mixed.continuous_extendedValue (diagonal u) (continuous_diagonal u) μ)
    (fun s hs i a => (diagonal u s).extendedValue_of_full hs μ i a) β

theorem lottery_best (hu : Equivariant u) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (hn : Lottery.NoEndpoints μ) :
    ∃ s : ↥(Scarf.simplex B), (diagonal u s).ValueBest (Lottery.value μ) := by
  have hc (i : I) (a : B) :
      Continuous (fun s => Lottery.value μ ((diagonal u s).draw i a)) := by
    have he : (fun s : ↥(Scarf.simplex B) => Lottery.value μ ((diagonal u s).draw i a)) =
        (fun s => (diagonal u s).extendedValue μ i a) := by
      funext s
      exact ((diagonal u s).extendedValue_of_noEndpoints hn i a).symm
    rw [he]
    exact Mixed.continuous_extendedValue (diagonal u) (continuous_diagonal u) μ i a
  exact best u (Lottery.value μ) hc (lottery_logit hu μ)

end SymmetricPlay

namespace Game

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {G : Game I}

theorem Symmetric.identical_nash (h : G.Symmetric) :
    ∃ p : Mixed G, p.Nash ∧ p.Identical := by
  obtain ⟨B, f, d, u, rfl, hu⟩ := h
  let _ : Fintype B := f
  let _ : Nonempty B := d
  obtain ⟨s, hs⟩ := SymmetricPlay.expected_nash (u := u) hu
  exact ⟨SymmetricPlay.diagonal u s, hs, SymmetricPlay.identical u s⟩

theorem Symmetric.identical_logit (h : G.Symmetric) (β : ℝ) :
    ∃ p : Mixed G, p.Logit β ∧ p.Identical := by
  obtain ⟨B, f, d, u, rfl, hu⟩ := h
  let _ : Fintype B := f
  let _ : Nonempty B := d
  obtain ⟨s, hs⟩ := SymmetricPlay.expected_logit (u := u) hu β
  exact ⟨SymmetricPlay.diagonal u s, hs, SymmetricPlay.identical u s⟩

theorem Symmetric.identical_valueBest (h : G.Symmetric) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (hn : Lottery.NoEndpoints μ) :
    ∃ p : Mixed G, p.ValueBest (Lottery.value μ) ∧ p.Identical := by
  obtain ⟨B, f, d, u, rfl, hu⟩ := h
  let _ : Fintype B := f
  let _ : Nonempty B := d
  obtain ⟨s, hs⟩ := SymmetricPlay.lottery_best (u := u) hu μ hn
  exact ⟨SymmetricPlay.diagonal u s, hs, SymmetricPlay.identical u s⟩

theorem Symmetric.identical_valueLogit (h : G.Symmetric) (μ : Measure EReal)
    [IsProbabilityMeasure μ] (β : ℝ) :
    ∃ p : Mixed G, p.ValueLogit (Lottery.value μ) β ∧ p.Identical := by
  obtain ⟨B, f, d, u, rfl, hu⟩ := h
  let _ : Fintype B := f
  let _ : Nonempty B := d
  obtain ⟨s, hs⟩ := SymmetricPlay.lottery_logit (u := u) hu μ β
  exact ⟨SymmetricPlay.diagonal u s, hs, SymmetricPlay.identical u s⟩

end Game

namespace Correspondence

variable {I : Type} {D : Domain I}

def AdmitsIdentical (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G), ∃ p ∈ S.select G g, p.Identical

/-- The subcorrespondence retaining exactly the identical strategies. -/
def diagonalOnly (S : Correspondence D) (h : S.AdmitsIdentical) : Correspondence D where
  select G g := {p | p ∈ S.select G g ∧ p.Identical}
  inhabited G g := h G g

theorem diagonalOnly_anonymous (S : Correspondence D) (h : S.AdmitsIdentical)
    (A : S.Anonymous) : (S.diagonalOnly h).Anonymous := by
  intro G g σ p
  exact and_congr (A G g σ p) (p.identical_rename_iff σ)

theorem diagonalOnly_brackets (S : Correspondence D) (h : S.AdmitsIdentical)
    (sym : ∀ G, D.mem G → G.Symmetric) (B : S.Brackets) :
    (S.diagonalOnly h).Brackets := by
  intro G H g k p q hp hq
  change p ∈ S.select G g ∧ p.Identical at hp
  change q ∈ S.select H k ∧ q.Identical at hq
  exact ⟨B G H g k p q hp.1 hq.1, hp.2.tensor hq.2 (sym G g) (sym H k)⟩

variable [Fintype I] [DecidableEq I]

theorem diagonalOnly_payoff (S : Correspondence D) (h : S.AdmitsIdentical)
    (M : S.PayoffMonotone) : (S.diagonalOnly h).PayoffMonotone := by
  intro G g p hp
  change p ∈ S.select G g ∧ p.Identical at hp
  exact M G g p hp.1

theorem diagonalOnly_lottery (S : Correspondence D) (h : S.AdmitsIdentical)
    (M : S.LotteryMonotone) : (S.diagonalOnly h).LotteryMonotone := by
  intro G g p hp
  change p ∈ S.select G g ∧ p.Identical at hp
  exact M G g p hp.1

variable [Nonempty I]

theorem nashFamily_identical (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (nashFamily (symmetricDomain I)).AdmitsIdentical := by
  intro G g
  exact Game.Symmetric.identical_nash g

theorem logitFamily_identical (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (β : ℝ) : (logitFamily (symmetricDomain I) β).AdmitsIdentical := by
  intro G g
  exact Game.Symmetric.identical_logit g β

theorem valueBestFamily_identical (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (μ : Measure EReal) [IsProbabilityMeasure μ] (hn : Lottery.NoEndpoints μ) :
    (valueBestFamily (symmetricDomain I) μ hn).AdmitsIdentical := by
  intro G g
  exact Game.Symmetric.identical_valueBest g μ hn

theorem valueLogitFamily_identical (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (μ : Measure EReal) [IsProbabilityMeasure μ] (β : ℝ) :
    (valueLogitFamily (symmetricDomain I) μ β).AdmitsIdentical := by
  intro G g
  exact Game.Symmetric.identical_valueLogit g μ β

end Correspondence
end
end FE073



namespace FE073
noncomputable section

/-! Pairwise games. Compute expected payoffs and exponential moments under
independent opponents, allowing their strategies to differ. -/

namespace Mixed

variable {I : Type} [Fintype I] [DecidableEq I] {G : Game I}

theorem coordinate_sum (p : Mixed G) (i : I) (f : G.A i → ℝ) :
    (∑ x : G.Pure, p.mass x * f (x i)) = ∑ a : G.A i, p.prob i a * f a := by
  classical
  calc
    _ = ∑ x : G.Pure, ∑ a : G.A i,
        (if x i = a then p.mass x else 0) * f a := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_eq_single (x i)]
      · rw [ite_eq_left rfl]
      · intro a _ ha
        rw [ite_eq_right (Ne.symm ha), zero_mul]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [← Finset.sum_mul]
      exact congrArg (fun t : ℝ => t * f a) (G.marginal_mass p i a)

end Mixed

namespace Duel

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B]

theorem outcome (r : B → B → ℝ) (hd : ∀ a, r a a = 0)
    (i : I) (a : B) (x : I → B) :
    (Game.duel I r).outcome i a x = ∑ j ∈ Finset.univ.erase i, r a (x j) := by
  change (∑ j : I, r (Function.update x i a i) (Function.update x i a j)) = _
  rw [Function.update_self, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    Function.update_self, hd a, add_zero]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem expected (r : B → B → ℝ) (hd : ∀ a, r a a = 0)
    (p : Mixed (Game.duel I r)) (i : I) (a : B) :
    p.expected i a = ∑ j ∈ Finset.univ.erase i,
      ∑ b : B, p.prob j b * r a b := by
  change (∑ x : I → B, p.mass x * (Game.duel I r).outcome i a x) = _
  simp only [outcome r hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact p.coordinate_sum j (r a)

/-- The exponential moment of a deviation factors over all opponents.
The player's own strategy contributes a factor of one. -/
theorem mgf (r : B → B → ℝ) (hd : ∀ a, r a a = 0)
    (p : Mixed (Game.duel I r)) (i : I) (a : B) (t : ℝ) :
    (p.draw i a).mgf t = ∏ j ∈ Finset.univ.erase i,
      ∑ b : B, p.prob j b * Real.exp (t * r a b) := by
  let q : I → B → ℝ := fun j b =>
    p.prob j b * (if j = i then 1 else Real.exp (t * r a b))
  have hi : (∑ b : B, q i b) = 1 := by
    simp only [q, ite_true, mul_one]
    exact p.total i
  have hx (x : I → B) :
      p.mass x * Real.exp (t * (Game.duel I r).outcome i a x) =
        ∏ j : I, q j (x j) := by
    have he (s : Finset I) : Real.exp (t * ∑ j ∈ s, r a (x j)) =
        ∏ j ∈ s, Real.exp (t * r a (x j)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj, mul_add, Real.exp_add, ih]
    rw [outcome r hd, he]
    dsimp only [q]
    rw [Finset.prod_mul_distrib]
    refine congrArg (fun z : ℝ => p.mass x * z) ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ite_eq_left rfl, mul_one]
    refine Finset.prod_congr rfl ?_
    intro j hj
    exact (ite_eq_right (Finset.mem_erase.mp hj).1).symm
  change (∑ x : I → B, p.mass x * Real.exp (t * (Game.duel I r).outcome i a x)) = _
  calc
    _ = ∑ x : I → B, ∏ j : I, q j (x j) :=
      Finset.sum_congr rfl (fun x _ => hx x)
    _ = ∏ j : I, ∑ b : B, q j b := (Fintype.prod_sum q).symm
    _ = _ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hi, mul_one]
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp only [q, ite_eq_right hji]

end Duel

/-! A four-action example separating stochastic monotonicity from ordinary
expected-payoff monotonicity. It works for every population of size at
least two. All players use the same strategy in the exhibited selection. -/

namespace LotteryExample

inductive Act where
  | red
  | blue
  | green
  | outside

open Act

instance : Nonempty Act := ⟨red⟩

instance : Fintype Act := by
  classical
  refine ⟨{red, blue, green, outside}, ?_⟩
  intro a
  cases a <;> simp

theorem sum_four (f : Act → ℝ) :
    (∑ a : Act, f a) = f red + (f blue + (f green + f outside)) := by
  classical
  have hu : (Finset.univ : Finset Act) = {red, blue, green, outside} := by
    apply Finset.ext
    intro a
    cases a <;> simp
  rw [hu]
  simp [Finset.sum_insert]

def row : Act → Act → ℝ
  | red, blue => 3 * Real.log 2
  | blue, green => 3 * Real.log 2
  | green, red => 3 * Real.log 2
  | blue, red => -(3 * Real.log 2)
  | green, blue => -(3 * Real.log 2)
  | red, green => -(3 * Real.log 2)
  | outside, outside => 0
  | outside, _ => Real.log 2
  | _, outside => -Real.log 2
  | _, _ => 0

theorem skew (a b : Act) : row a b = -row b a := by
  cases a <;> cases b <;> simp [row]

theorem diag (a : Act) : row a a = 0 := by
  cases a <;> rfl

def game (I : Type) [Fintype I] : Game I := Game.duel I row

theorem symmetric (I : Type) [Fintype I] : (game I).Symmetric :=
  Game.duel_symmetric row

theorem zeroSum (I : Type) [Fintype I] : (game I).ZeroSum :=
  Game.duel_zeroSum row skew

def weight (r : ℝ) : Act → ℝ
  | outside => 1 - r
  | _ => r / 3

def cycleMoment (r : ℝ) : ℝ := (73 / 24) * r + (1 - r) / 2

def moment (r : ℝ) : Act → ℝ
  | outside => 1 + r
  | _ => cycleMoment r

/-- Exact one-opponent exponential moments for each of the four rows. -/
theorem moment_formula (r : ℝ) (a : Act) :
    (∑ b : Act, weight r b * Real.exp (1 * row a b)) = moment r a := by
  have h₃ : Real.exp (3 * Real.log 2) = 8 := by
    rw [show (3 : ℝ) * Real.log 2 =
      (Real.log 2 + Real.log 2) + Real.log 2 by ring,
      Real.exp_add, Real.exp_add, Real.exp_log zero_lt_two]
    ring
  rw [sum_four]
  cases a <;> simp only [weight, row, moment, cycleMoment, one_mul,
    Real.exp_zero, Real.exp_neg, h₃, Real.exp_log zero_lt_two] <;> ring

theorem expected_row_reversal (r : ℝ) :
    (∑ b : Act, weight r b * row red b) <
      ∑ b : Act, weight r b * row outside b := by
  have hp : 0 < Real.log 2 := Real.log_pos (by linarith)
  rw [sum_four, sum_four]
  simp only [weight, row]
  linarith only [hp]

/-- At r = 3/4 the cyclic rows have moment 77/32 and the outside row
has moment 7/4. The fixed-point equation changes sign before r reaches one. -/
theorem probability_root (d : ℕ) (hd : 0 < d) :
    ∃ r : ℝ, 3 / 4 < r ∧ r < 1 ∧
      r * (1 + r) ^ d - 3 * (1 - r) * (cycleMoment r) ^ d = 0 := by
  let F : ℝ → ℝ := fun r =>
    r * (1 + r) ^ d - 3 * (1 - r) * (cycleMoment r) ^ d
  have hc : Continuous cycleMoment := by
    unfold cycleMoment
    exact (continuous_const.mul continuous_id).add
      ((continuous_const.sub continuous_id).div_const _)
  have hf : Continuous F := by
    exact (continuous_id.mul ((continuous_const.add continuous_id).pow d)).sub
      ((continuous_const.mul (continuous_const.sub continuous_id)).mul (hc.pow d))
  have hm : cycleMoment (3 / 4) = 77 / 32 := by
    unfold cycleMoment
    ring
  have h₀ : F (3 / 4) < 0 := by
    have hp : (1 + (3 / 4 : ℝ)) ^ d < (cycleMoment (3 / 4)) ^ d :=
      pow_lt_pow_left₀ (by rw [hm]; linarith) (by linarith) hd.ne'
    dsimp only [F]
    linarith only [hp]
  have h₁ : 0 < F 1 := by
    dsimp only [F]
    rw [sub_self, mul_zero, zero_mul, sub_zero, one_mul]
    exact pow_pos (by linarith) _
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc
    (show (3 / 4 : ℝ) ≤ 1 by linarith) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F (3 / 4)) (F 1) from ⟨h₀.le, h₁.le⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, he⟩
  · intro h
    exact h₀.ne ((congrArg F h).trans he)
  · intro h
    exact h₁.ne' ((congrArg F h.symm).trans he)

def profile (I : Type) [Fintype I] (r : ℝ) (hr : 3 / 4 < r) (hu : r < 1) :
    Mixed (game I) where
  prob _ := weight r
  nonneg _ a := by
    have hn (b : Act) : 0 ≤ weight r b := by
      cases b <;> simp only [weight] <;> linarith only [hr, hu]
    exact hn a
  total _ := by
    change (∑ a : Act, weight r a) = 1
    rw [sum_four]
    simp only [weight]
    ring

/-- The evaluation is the entropic score at the single finite parameter one. -/
def evaluation (X : Lottery) : ℝ := X.kReal 1

variable {I : Type} [Fintype I] [DecidableEq I]

theorem exp_profile (r : ℝ) (hr : 3 / 4 < r) (hu : r < 1) (i : I) (a : Act) :
    Real.exp (1 * evaluation ((profile I r hr hu).draw i a)) =
      (moment r a) ^ (Fintype.card I - 1) := by
  rw [evaluation, one_mul, Lottery.kReal, ite_eq_right one_ne_zero,
    div_one, Real.exp_log (Lottery.mgf_pos _ _)]
  refine (Duel.mgf row diag (profile I r hr hu) i a 1).trans ?_
  change (∏ _j ∈ Finset.univ.erase i,
    ∑ b : Act, weight r b * Real.exp (1 * row a b)) = _
  rw [moment_formula, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- The scalar root verifies every normalized response probability,
including the outside action. -/
theorem profile_logit (r : ℝ) (hr : 3 / 4 < r) (hu : r < 1)
    (he : r * (1 + r) ^ (Fintype.card I - 1) -
      3 * (1 - r) * (cycleMoment r) ^ (Fintype.card I - 1) = 0) :
    (profile I r hr hu).ValueLogit evaluation 1 := by
  let p := profile I r hr hu
  intro i
  let e : Act → ℝ := fun a => Real.exp (1 * evaluation (p.draw i a))
  have hsum : (∑ b : Act, e b) ≠ 0 :=
    (Mixed.expSum_pos (fun b : Act => 1 * evaluation (p.draw i b))).ne'
  have hexp (a : Act) : e a = (moment r a) ^ (Fintype.card I - 1) :=
    exp_profile r hr hu i a
  have hnorm (a : Act) : weight r a = e a / (∑ b : Act, e b) := by
    apply (eq_div_iff hsum).mpr
    rw [sum_four]
    simp only [hexp]
    cases a <;> simp only [weight, moment] <;> linarith only [he]
  exact hnorm

theorem profile_reversal [Nontrivial I] (r : ℝ) (hr : 3 / 4 < r) (hu : r < 1)
    (i : I) :
    (profile I r hr hu).expected i red < (profile I r hr hu).expected i outside ∧
    (profile I r hr hu).prob i outside < (profile I r hr hu).prob i red := by
  constructor
  · refine lt_of_eq_of_lt (Duel.expected row diag (profile I r hr hu) i red)
      (lt_of_lt_of_eq ?_ (Duel.expected row diag (profile I r hr hu) i outside).symm)
    obtain ⟨j, hj⟩ := exists_ne i
    have hrow := expected_row_reversal r
    exact Finset.sum_lt_sum (fun _ _ => hrow.le)
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hrow⟩
  · change 1 - r < r / 3
    linarith only [hr]

/-- The full response family is nonempty at every game, independently
of the special four-action selection just constructed. -/
theorem exists_response (G : Game I) : ∃ p : Mixed G, p.ValueLogit evaluation 1 := by
  obtain ⟨z, hz⟩ := G.fixed_response
    (fun z i a => ((G.project z).draw i a).kReal 1)
    (fun i a => Mixed.continuous_draw_kReal G.project G.continuous_project i a 1) 1
  exact ⟨G.project z, hz⟩

def family (D : Domain I) : Correspondence D :=
  Correspondence.responseFamily D evaluation 1 exists_response

theorem family_valid (D : Domain I) :
    (family D).Anonymous ∧ (family D).Brackets ∧
    (family D).LotteryMonotone ∧ (family D).StrictLotteryMonotone := by
  have ha : Lottery.Adds evaluation := fun X Y => X.kReal_conv Y 1
  obtain ⟨hA, hB⟩ := Correspondence.responseFamily_closed D evaluation 1
    exists_response ha
  have hs : (family D).StrictLotteryMonotone := by
    intro G g p hp i a b h
    have hl : p.ValueLogit evaluation 1 := hp
    exact hl.strict_order zero_lt_one i a b
      (Lottery.kReal_lt_of_dominates ((p.draw_dominates i a b).mpr h) 1)
  refine ⟨hA, hB, ?_, hs⟩
  intro G g p hp i a b h
  exact (hs G g p hp i a b h).le

/-- A single symmetric selection violates Nash and every ordinary
nonnegative logit precision, even if the precision could depend on the game. -/
def Separation (D : Domain I) : Prop :=
  ∃ S : Correspondence D, S.Anonymous ∧ S.Brackets ∧ S.LotteryMonotone ∧
    S.StrictLotteryMonotone ∧ ¬ S.ExpectedRestriction ∧
    ∃ (G : Game I) (g : D.mem G) (p : Mixed G), G.Symmetric ∧ G.ZeroSum ∧
      p ∈ S.select G g ∧ p.Identical ∧ ¬ p.Nash ∧
      ∀ β : ℝ, 0 ≤ β → ¬ p.Logit β

theorem separation [Nontrivial I] (D : Domain I) (g : D.mem (game I)) :
    Separation D := by
  have hd : 0 < Fintype.card I - 1 :=
    Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr (exists_pair_ne I))
  obtain ⟨r, hr, hu, he⟩ := probability_root (Fintype.card I - 1) hd
  let p := profile I r hr hu
  have hp : p ∈ (family D).select (game I) g := profile_logit r hr hu he
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  obtain ⟨hx, hy⟩ := profile_reversal r hr hu i
  have hn : ¬ p.Nash := by
    intro h
    exact (not_le_of_gt hy) ((h i).monotone outside red hx)
  have hl : ∀ β : ℝ, 0 ≤ β → ¬ p.Logit β := by
    intro β hβ h
    exact (not_le_of_gt hy) ((h i).monotone hβ outside red hx)
  have hf : ¬ (family D).ExpectedRestriction := by
    intro h
    exact (not_le_of_gt hy) (h.monotone _ g p hp i outside red hx)
  obtain ⟨hA, hB, hM, hs⟩ := family_valid D
  refine ⟨family D, hA, hB, hM, hs, hf, game I, g, p, symmetric I, zeroSum I,
    hp, ?_, hn, hl⟩
  intro j k
  exact HEq.rfl

theorem symmetric_separation (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Separation (symmetricDomain I) := separation _ (symmetric I)

theorem zeroSum_separation (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Separation (zeroSumDomain I) := separation _ (zeroSum I)

theorem intersection_separation (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Separation ((symmetricDomain I).inter (zeroSumDomain I)) :=
  separation _ ⟨symmetric I, zeroSum I⟩

end LotteryExample
end
end FE073



namespace FE073
noncomputable section
open MeasureTheory

/-! Statewise payoff comparisons. Squaring and normalizing each player's
probabilities gives transformed beliefs that commute with independence.
The resulting response need not respect the order of the actual laws. -/

namespace Mixed

variable {I : Type} {G H : Game I}

theorem ext_prob {p q : Mixed G} (h : ∀ i a, p.prob i a = q.prob i a) : p = q := by
  obtain ⟨r, hr, ht⟩ := p
  obtain ⟨s, hs, hu⟩ := q
  have he : r = s := funext (fun i => funext (h i))
  subst s
  rfl

def squareTotal (p : Mixed G) (i : I) : ℝ := ∑ a, p.prob i a ^ 2

theorem squareTotal_pos (p : Mixed G) (i : I) : 0 < p.squareTotal i := by
  have hex : ∃ a, 0 < p.prob i a := by
    by_contra hn
    have h : (∑ a, p.prob i a) ≤ 0 :=
      Finset.sum_nonpos (fun a _ => le_of_not_gt (fun ha => hn ⟨a, ha⟩))
    rw [p.total] at h
    exact (not_le_of_gt zero_lt_one) h
  obtain ⟨a, ha⟩ := hex
  exact Finset.sum_pos' (fun b _ => sq_nonneg (p.prob i b))
    ⟨a, Finset.mem_univ a, pow_pos ha 2⟩

def reweight (p : Mixed G) : Mixed G where
  prob i a := p.prob i a ^ 2 / p.squareTotal i
  nonneg i a := div_nonneg (sq_nonneg _) (p.squareTotal_pos i).le
  total i := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (p.squareTotal_pos i).ne'

theorem reweight_full {p : Mixed G} (h : p.FullSupport) : p.reweight.FullSupport := by
  intro i a
  exact div_pos (pow_pos (h i a) 2) (p.squareTotal_pos i)

theorem squareTotal_tensor (p : Mixed G) (q : Mixed H) (i : I) :
    (p.tensor q).squareTotal i = p.squareTotal i * q.squareTotal i := by
  change (∑ z : G.A i × H.A i, (p.prob i z.1 * q.prob i z.2) ^ 2) = _
  rw [Fintype.sum_prod_type]
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

theorem reweight_tensor (p : Mixed G) (q : Mixed H) :
    (p.tensor q).reweight = p.reweight.tensor q.reweight := by
  apply ext_prob
  rintro i ⟨a, b⟩
  change (p.prob i a * q.prob i b) ^ 2 / (p.tensor q).squareTotal i =
    (p.prob i a ^ 2 / p.squareTotal i) * (q.prob i b ^ 2 / q.squareTotal i)
  rw [mul_pow, squareTotal_tensor]
  exact (div_mul_div_comm _ _ _ _).symm

theorem reweight_rename (p : Mixed G) (σ : Equiv.Perm I) :
    (p.rename σ).reweight = p.reweight.rename σ := by
  apply ext_prob
  intro i a
  rfl

theorem continuous_reweight {Z : Type} [TopologicalSpace Z] (p : Z → Mixed G)
    (hp : ∀ i a, Continuous (fun z => (p z).prob i a)) (i : I) (a : G.A i) :
    Continuous (fun z => (p z).reweight.prob i a) := by
  have hs : Continuous (fun z => (p z).squareTotal i) :=
    continuous_finsetSum _ (fun b _ => (hp i b).pow 2)
  exact ((hp i a).pow 2).div hs (fun z => ((p z).squareTotal_pos i).ne')

variable [Fintype I] [DecidableEq I]

/-- The response uses transformed opponent probabilities, while the
realized payoff law still uses the original independent probabilities. -/
def SquaredLogit (p : Mixed G) : Prop := p.Responds p.reweight.expected 1

theorem exists_squaredLogit (G : Game I) : ∃ p : Mixed G, p.SquaredLogit := by
  obtain ⟨z, hz⟩ := G.fixed_response (fun z => (G.project z).reweight.expected)
    (continuous_expected (fun z => (G.project z).reweight)
      (continuous_reweight G.project G.continuous_project)) 1
  exact ⟨G.project z, hz⟩

theorem squaredLogit_rename_iff (p : Mixed G) (σ : Equiv.Perm I) :
    (p.rename σ).SquaredLogit ↔ p.SquaredLogit := by
  have he (j : I) : (p.rename σ).reweight.expected j =
      p.reweight.expected (σ j) := by
    rw [reweight_rename]
    exact funext (fun a => p.reweight.expected_rename σ j a)
  unfold SquaredLogit Responds
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := σ.surjective i
    have hj := h j
    rw [he j] at hj
    exact hj
  · intro h j
    rw [he j]
    exact h (σ j)

theorem SquaredLogit.tensor {p : Mixed G} {q : Mixed H}
    (hp : p.SquaredLogit) (hq : q.SquaredLogit) : (p.tensor q).SquaredLogit := by
  have hp' : p.Responds p.reweight.expected 1 := hp
  have hq' : q.Responds q.reweight.expected 1 := hq
  unfold SquaredLogit
  rw [reweight_tensor]
  intro i z
  refine normalizeLogit ((p.tensor q).prob i)
    ((p.reweight.tensor q.reweight).expected i) 1 ((p.tensor q).total i) ?_ z
  rintro ⟨a, c⟩ ⟨b, d⟩ _
  rw [expected_tensor, expected_tensor]
  change p.prob i a * q.prob i c =
    Real.exp (1 * (p.reweight.expected i a + q.reweight.expected i c -
      (p.reweight.expected i b + q.reweight.expected i d))) *
      (p.prob i b * q.prob i d)
  have he : 1 * (p.reweight.expected i a + q.reweight.expected i c -
      (p.reweight.expected i b + q.reweight.expected i d)) =
      1 * (p.reweight.expected i a - p.reweight.expected i b) +
      1 * (q.reweight.expected i c - q.reweight.expected i d) := by ring
  rw [hp'.odds i a b, hq'.odds i c d, he, Real.exp_add]
  ring

/-- Resampling one coordinate independently preserves the profile law. -/
theorem resample (p : Mixed G) (i : I) (f : G.Pure → ℝ) :
    (∑ x : G.Pure, p.mass x * f x) =
      ∑ x : G.Pure, p.mass x * (∑ a, p.prob i a * f (Function.update x i a)) := by
  let F : G.Pure × G.Pure → ℝ := fun z => p.mass z.1 * p.mass z.2 * f z.1
  have h (x y : G.Pure) :
      p.mass (Function.update x i (y i)) * p.mass (Function.update y i (x i)) =
        p.mass x * p.mass y := by
    unfold mass
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self, mul_comm]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  calc
    _ = ∑ z : G.Pure × G.Pure, F z := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro x _
      change p.mass x * f x = ∑ y : G.Pure, p.mass x * p.mass y * f x
      rw [← Finset.sum_mul, ← Finset.mul_sum, p.mass_total, mul_one]
    _ = ∑ z : G.Pure × G.Pure, F (G.exchange i z) :=
      ((G.exchange i).sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [← p.coordinate_sum i (fun a => f (Function.update x i a)), Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      change p.mass (Function.update x i (y i)) * p.mass (Function.update y i (x i)) *
          f (Function.update x i (y i)) =
        p.mass x * (p.mass y * f (Function.update x i (y i)))
      rw [h, mul_assoc]

theorem sum_insert_independent (p : Mixed G) (r : ∀ j, G.A j → ℝ)
    (s : Finset I) (i : I) (hi : i ∉ s) (f : ℝ → ℝ) :
    (∑ x : G.Pure, p.mass x * f (∑ j ∈ insert i s, r j (x j))) =
      ∑ x : G.Pure, p.mass x *
        (∑ a, p.prob i a * f (r i a + ∑ j ∈ s, r j (x j))) := by
  refine (p.resample i (fun x => f (∑ j ∈ insert i s, r j (x j)))).trans ?_
  refine Finset.sum_congr rfl ?_
  intro x _
  refine congrArg (fun z : ℝ => p.mass x * z) ?_
  refine Finset.sum_congr rfl ?_
  intro a _
  have he : (∑ j ∈ s, r j (Function.update x i a j)) = ∑ j ∈ s, r j (x j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji]
  rw [Finset.sum_insert hi, Function.update_self, he]

/-- Equality in law separately at each independent coordinate implies
exact equality in law for the sums. The test function is unrestricted. -/
theorem independent_sum_congr (p : Mixed G) (r q : ∀ j, G.A j → ℝ)
    (s : Finset I)
    (h : ∀ i (g : ℝ → ℝ), (∑ a, p.prob i a * g (r i a)) =
      ∑ a, p.prob i a * g (q i a)) (f : ℝ → ℝ) :
    (∑ x : G.Pure, p.mass x * f (∑ j ∈ s, r j (x j))) =
      ∑ x : G.Pure, p.mass x * f (∑ j ∈ s, q j (x j)) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [p.sum_insert_independent r s i hi f, p.sum_insert_independent q s i hi f]
    refine Eq.trans ?_ (ih (fun z => ∑ a, p.prob i a * f (q i a + z)))
    refine Finset.sum_congr rfl ?_
    intro x _
    exact congrArg (fun z : ℝ => p.mass x * z)
      (h i (fun z => f (z + ∑ j ∈ s, r j (x j))))

end Mixed

namespace Duel

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B]

/-- A distributional shift at each opponent adds across the independent
opponents, including when a player has more than one opponent. -/
theorem shifted (r : B → B → ℝ) (hd : ∀ a, r a a = 0)
    (p : Mixed (Game.duel I r)) (i : I) (a b : B) (c : ℝ)
    (h : ∀ j : I, ∀ f : ℝ → ℝ,
      (∑ u : B, p.prob j u * f (r b u)) =
        ∑ u : B, p.prob j u * f (r a u + c)) :
    p.draw i b = (p.draw i a).shift (((Fintype.card I - 1 : ℕ) : ℝ) * c) := by
  apply Lottery.ext
  intro f
  change (∑ x : I → B, p.mass x * f ((Game.duel I r).outcome i b x)) =
    ∑ x : I → B, p.mass x * f ((Game.duel I r).outcome i a x +
      ((Fintype.card I - 1 : ℕ) : ℝ) * c)
  have he (x : I → B) :
      (∑ j ∈ Finset.univ.erase i, r a (x j)) + ((Fintype.card I - 1 : ℕ) : ℝ) * c =
        ∑ j ∈ Finset.univ.erase i, (r a (x j) + c) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul]
  simp only [outcome r hd, he]
  exact p.independent_sum_congr (fun _ u => r b u) (fun _ u => r a u + c)
    (Finset.univ.erase i) h f

end Duel

namespace Lottery

theorem dominates_shift (X : Lottery) {c : ℝ} (hc : 0 < c) :
    (X.shift c).Dominates X := by
  constructor
  · intro t
    change X.ev (fun x => if t ≤ x then 1 else 0) ≤
      X.ev (fun x => if t ≤ x + c then 1 else 0)
    apply X.ev_mono
    intro x _
    by_cases h : t ≤ x
    · have h' : t ≤ x + c := by linarith only [h, hc]
      simp only [ite_eq_left h, ite_eq_left h', le_refl]
    · rw [ite_eq_right h]
      split <;> simp
  · have hlt : X.high < (X.shift c).high := by
      rw [high_shift]
      exact lt_add_of_pos_right _ hc
    refine ⟨(X.shift c).high, ?_⟩
    rw [X.tail_zero_of_high_lt hlt]
    exact (X.shift c).tail_high_pos

end Lottery

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] {D : Domain I}

/-- Weak statewise comparisons on actual positive-mass profiles imply
weak probability comparisons. A strict gain at a positive-mass profile
additionally requires a strict probability comparison in this example. -/
def StatewiseMonotone (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g →
    ∀ (i : I) (a b : G.A i),
      (∀ x : G.Pure, 0 < p.mass x → G.outcome i b x ≤ G.outcome i a x) →
      p.prob i b ≤ p.prob i a ∧
      ((∃ x : G.Pure, 0 < p.mass x ∧ G.outcome i b x < G.outcome i a x) →
        p.prob i b < p.prob i a)

def squaredFamily (D : Domain I) : Correspondence D where
  select G _ := {p : Mixed G | p.SquaredLogit}
  inhabited G _ := Mixed.exists_squaredLogit G

theorem squaredFamily_valid (D : Domain I) :
    (squaredFamily D).Anonymous ∧ (squaredFamily D).Brackets ∧
      (squaredFamily D).StatewiseMonotone := by
  refine ⟨?_, ?_, ?_⟩
  · intro G g σ p
    exact (p.squaredLogit_rename_iff σ).symm
  · intro G H g h p q hp hq
    have hp' : p.SquaredLogit := hp
    have hq' : q.SquaredLogit := hq
    exact hp'.tensor hq'
  · intro G g p hp i a b h
    have hr : p.Responds p.reweight.expected 1 := hp
    have hf := hr.full
    have hq := Mixed.reweight_full hf
    have hw (x : G.Pure) (_ : x ∈ Finset.univ) :
        p.reweight.mass x * G.outcome i b x ≤ p.reweight.mass x * G.outcome i a x :=
      mul_le_mul_of_nonneg_left (h x (hf.mass_pos x)) (p.reweight.mass_nonneg x)
    have hle : p.reweight.expected i b ≤ p.reweight.expected i a :=
      Finset.sum_le_sum hw
    have hd := Mixed.expSum_pos (fun c => 1 * p.reweight.expected i c)
    constructor
    · rw [hr i b, hr i a]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle zero_le_one)) hd.le
    · rintro ⟨x, _, hx⟩
      have hlt : p.reweight.expected i b < p.reweight.expected i a :=
        Finset.sum_lt_sum hw ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left hx
          (hq.mass_pos x)⟩
      rw [hr i b, hr i a]
      exact div_lt_div_of_pos_right
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt zero_lt_one)) hd

end Correspondence

namespace StatewiseExample

inductive Act where
  | mA
  | mB
  | mC
  | mD
  | mE
  | mF

open Act

instance : Nonempty Act := ⟨mA⟩

instance : Fintype Act := by
  classical
  refine ⟨{mA, mB, mC, mD, mE, mF}, ?_⟩
  intro a
  cases a <;> simp

theorem sum_six (f : Act → ℝ) :
    (∑ a : Act, f a) = f mA + (f mB + (f mC + (f mD + (f mE + f mF)))) := by
  classical
  have hu : (Finset.univ : Finset Act) = {mA, mB, mC, mD, mE, mF} := by
    apply Finset.ext
    intro a
    cases a <;> simp
  rw [hu]
  simp [Finset.sum_insert]

def matrix : Act → Act → ℝ
  | mA, mB => 8
  | mA, mC => -9
  | mA, mD => -9
  | mA, mE => -1
  | mA, mF => 16
  | mB, mA => -8
  | mB, mC => 1
  | mB, mD => 1
  | mB, mE => 9
  | mB, mF => 17
  | mC, mA => 9
  | mC, mB => -1
  | mC, mF => -39
  | mD, mA => 9
  | mD, mB => -1
  | mD, mF => -39
  | mE, mA => 1
  | mE, mB => -9
  | mE, mF => 1
  | mF, mA => -16
  | mF, mB => -17
  | mF, mC => 39
  | mF, mD => 39
  | mF, mE => -1
  | _, _ => 0

def scale (I : Type) [Fintype I] : ℝ :=
  Real.log 2 / ((Fintype.card I - 1 : ℕ) : ℝ)

def row (I : Type) [Fintype I] (a b : Act) : ℝ := scale I * matrix a b

theorem skew (I : Type) [Fintype I] (a b : Act) : row I a b = -row I b a := by
  cases a <;> cases b <;> simp [row, matrix]

theorem diag (I : Type) [Fintype I] (a : Act) : row I a a = 0 := by
  cases a <;> simp [row, matrix]

def game (I : Type) [Fintype I] : Game I := Game.duel I (row I)

theorem symmetric (I : Type) [Fintype I] : (game I).Symmetric :=
  Game.duel_symmetric (row I)

theorem zeroSum (I : Type) [Fintype I] : (game I).ZeroSum :=
  Game.duel_zeroSum (row I) (skew I)

def weight : Act → ℝ
  | mA => 2 / 7
  | _ => 1 / 7

def belief : Act → ℝ
  | mA => 4 / 9
  | _ => 1 / 9

def units : Act → ℝ
  | mA => 5
  | _ => -4

theorem square_formula (a : Act) :
    weight a ^ 2 / (∑ b : Act, weight b ^ 2) = belief a := by
  rw [sum_six]
  cases a <;> simp only [weight, belief] <;> ring

theorem belief_row (c : ℝ) (a : Act) :
    (∑ b : Act, belief b * (c * matrix a b)) = c * (units a / 9) := by
  rw [sum_six]
  cases a <;> simp only [belief, matrix, units] <;> ring

/-- Under actual probabilities the second row has the law of the first
row shifted by c. This identity holds for every real test function. -/
theorem actual_row (c : ℝ) (f : ℝ → ℝ) :
    (∑ b : Act, weight b * f (c * matrix mB b)) =
      ∑ b : Act, weight b * f (c * matrix mA b + c) := by
  rw [sum_six, sum_six]
  simp only [weight, matrix, mul_zero, zero_add, mul_one,
    show c * 8 + c = c * 9 by ring,
    show c * (-9) + c = c * (-8) by ring,
    show c * (-1) + c = 0 by ring,
    show c * 16 + c = c * 17 by ring]
  ring

theorem odds_units (a b : Act) :
    weight a = Real.exp (1 * (Real.log 2 * (units a / 9) -
      Real.log 2 * (units b / 9))) * weight b := by
  have hp : Real.log 2 * (5 / 9) - Real.log 2 * (-4 / 9) = Real.log 2 := by ring
  have hn : Real.log 2 * (-4 / 9) - Real.log 2 * (5 / 9) = -Real.log 2 := by ring
  cases a <;> cases b <;>
    simp only [weight, units, one_mul, sub_self, Real.exp_zero, hp, hn,
      Real.exp_neg, Real.exp_log zero_lt_two] <;> ring

def profile (I : Type) [Fintype I] : Mixed (game I) where
  prob _ := weight
  nonneg _ a := by
    have hn (b : Act) : 0 ≤ weight b := by
      cases b <;> simp only [weight] <;> linarith
    exact hn a
  total _ := by
    change (∑ a : Act, weight a) = 1
    rw [sum_six]
    simp only [weight]
    ring

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]

omit [DecidableEq I] in
theorem scale_cancel (I : Type) [Fintype I] [Nontrivial I] :
    ((Fintype.card I - 1 : ℕ) : ℝ) * scale I = Real.log 2 := by
  have hd : 0 < Fintype.card I - 1 :=
    Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr (exists_pair_ne I))
  have hp : 0 < ((Fintype.card I - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  exact mul_div_cancel₀ _ hp.ne'

theorem expected_formula (i : I) (a : Act) :
    (profile I).reweight.expected i a = Real.log 2 * (units a / 9) := by
  refine (Duel.expected (row I) (diag I) (profile I).reweight i a).trans ?_
  change (∑ _j ∈ Finset.univ.erase i, ∑ b : Act,
    (weight b ^ 2 / (∑ k : Act, weight k ^ 2)) * (scale I * matrix a b)) = _
  simp only [square_formula, belief_row]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc, scale_cancel I]

theorem response (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    (profile I).SquaredLogit := by
  intro i a
  refine normalizeLogit ((profile I).prob i) ((profile I).reweight.expected i) 1
    ((profile I).total i) ?_ a
  intro b c _
  refine (odds_units b c).trans ?_
  exact congrArg (fun z : ℝ => Real.exp (1 * z) * weight c)
    (congrArg₂ (fun x y : ℝ => x - y) (expected_formula i b).symm
      (expected_formula i c).symm)

theorem actual_shift (i : I) :
    (profile I).draw i mB = ((profile I).draw i mA).shift (Real.log 2) := by
  have he := Duel.shifted (row I) (diag I) (profile I) i mA mB (scale I)
    (fun _ f => actual_row (scale I) f)
  rw [scale_cancel I] at he
  exact he

/-- The same selected profile violates both restrictions for every
probability measure on risk parameters, as well as their ordinary
expectation-based counterparts. -/
def Separation (D : Domain I) : Prop :=
  ∃ S : Correspondence D, S.Anonymous ∧ S.Brackets ∧ S.StatewiseMonotone ∧
    ¬ S.LotteryMonotone ∧ ¬ S.LotteryRestriction ∧ ¬ S.ExpectedRestriction ∧
    ∃ (G : Game I) (g : D.mem G) (p : Mixed G), G.Symmetric ∧ G.ZeroSum ∧
      p ∈ S.select G g ∧ p.Identical ∧ ¬ p.Nash ∧
      (∀ β : ℝ, 0 ≤ β → ¬ p.Logit β) ∧
      ∀ μ : Measure EReal, IsProbabilityMeasure μ →
        ¬ p.ValueBest (Lottery.value μ) ∧
        ∀ β : ℝ, 0 ≤ β → ¬ p.ValueLogit (Lottery.value μ) β

theorem separation (D : Domain I) (g : D.mem (game I)) : Separation D := by
  let S := Correspondence.squaredFamily D
  let p := profile I
  have hp : p ∈ S.select (game I) g := response I
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  have he : p.draw i mB = (p.draw i mA).shift (Real.log 2) := actual_shift i
  have hpos : 0 < Real.log 2 := Real.log_pos (by linarith)
  have hprob : p.prob i mB < p.prob i mA := by
    change (1 : ℝ) / 7 < 2 / 7
    linarith
  have hd : p.StrictFOSD i mB mA := by
    apply (p.draw_dominates i mB mA).mp
    rw [he]
    exact Lottery.dominates_shift _ hpos
  have hn : ¬ S.LotteryMonotone := by
    intro h
    exact (not_le_of_gt hprob) (h _ g p hp i mB mA hd)
  have fail (V : Lottery → ℝ) (h : V (p.draw i mA) < V (p.draw i mB)) :
      ¬ p.ValueBest V ∧ ∀ β : ℝ, 0 ≤ β → ¬ p.ValueLogit V β := by
    constructor
    · intro hb
      exact (not_le_of_gt hprob) (hb.order i mB mA h)
    · intro β hβ hl
      exact (not_le_of_gt hprob) (hl.order hβ i mB mA h.le)
  have hm : (p.draw i mA).mean < (p.draw i mB).mean := by
    rw [he, Lottery.mean_shift]
    exact lt_add_of_pos_right _ hpos
  obtain ⟨hA, hB, hS⟩ := Correspondence.squaredFamily_valid D
  refine ⟨S, hA, hB, hS, hn, fun h => hn h.monotone,
    fun h => hn h.monotone.lottery, game I, g, p, symmetric I, zeroSum I, hp,
    ?_, (fail Lottery.mean hm).1, (fail Lottery.mean hm).2, ?_⟩
  · intro j k
    exact HEq.rfl
  · intro μ hμ
    let _ : IsProbabilityMeasure μ := hμ
    apply fail
    rw [he, Lottery.value_shift]
    exact lt_add_of_pos_right _ hpos

theorem symmetric_separation (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Separation (symmetricDomain I) := separation _ (symmetric I)

theorem zeroSum_separation (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Separation (zeroSumDomain I) := separation _ (zeroSum I)

theorem intersection_separation (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Separation ((symmetricDomain I).inter (zeroSumDomain I)) :=
  separation _ ⟨symmetric I, zeroSum I⟩

end StatewiseExample
end
end FE073



namespace FE073
noncomputable section
open MeasureTheory
open scoped Classical

/-! Equal choice probabilities for identical payoff laws. In a binary
payoff game an undominated supported action must maximize the probability
of the upper payoff. The tie condition therefore makes the distribution
uniform on its support, including every copy of a supported action type. -/

namespace Lottery

def BinaryAt (X : Lottery) (l : ℝ) : Prop :=
  ∀ z, X.Hit z → z = l ∨ z = l + 1

variable {X Y : Lottery} {l : ℝ}

theorem BinaryAt.formula (h : X.BinaryAt l) (f : ℝ → ℝ) :
    X.ev f = f l + (f (l + 1) - f l) * X.tail (l + 1) := by
  calc
    _ = X.ev (fun z => f l + (f (l + 1) - f l) *
        (if l + 1 ≤ z then 1 else 0)) := by
      apply X.ev_congr
      intro z hz
      rcases h z hz with he | he
      · rw [he, ite_eq_right (show ¬ l + 1 ≤ l by linarith), mul_zero, add_zero]
      · rw [he, ite_eq_left le_rfl, mul_one]
        ring
    _ = _ := by simp only [X.ev_add, X.ev_const, X.ev_const_mul, tail]

theorem BinaryAt.eq_of_tail (hx : X.BinaryAt l) (hy : Y.BinaryAt l)
    (h : X.tail (l + 1) = Y.tail (l + 1)) : X = Y := by
  apply ext
  intro f
  rw [hx.formula f, hy.formula f, h]

theorem BinaryAt.dominates (hx : X.BinaryAt l) (hy : Y.BinaryAt l)
    (h : X.tail (l + 1) < Y.tail (l + 1)) : Y.Dominates X := by
  refine ⟨?_, l + 1, h⟩
  intro t
  let f : ℝ → ℝ := fun z => if t ≤ z then 1 else 0
  have hf : f l ≤ f (l + 1) := by
    dsimp only [f]
    by_cases ht : t ≤ l
    · rw [ite_eq_left ht, ite_eq_left (show t ≤ l + 1 by linarith only [ht])]
    · rw [ite_eq_right ht]
      split <;> simp
  change X.ev f ≤ Y.ev f
  rw [hx.formula f, hy.formula f]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hf))

end Lottery

namespace Mixed

variable {I : Type} [Fintype I] [DecidableEq I] {G : Game I}

def LawTies (p : Mixed G) : Prop :=
  ∀ (i : I) (a b : G.A i), p.draw i a = p.draw i b → p.prob i a = p.prob i b

def Undominated (p : Mixed G) : Prop :=
  ∀ (i : I) (a b : G.A i), 0 < p.prob i b → ¬ p.StrictFOSD i a b

theorem ValueBest.undominated {p : Mixed G} {V : Lottery → ℝ}
    (h : p.ValueBest V)
    (hv : ∀ X Y : Lottery, X.Dominates Y → V Y < V X) : p.Undominated := by
  intro i a b hb hd
  exact (not_le_of_gt (hv _ _ ((p.draw_dominates i a b).mpr hd))) (h i a b hb)

theorem Nash.undominated {p : Mixed G} (h : p.Nash) : p.Undominated := by
  have hb : p.ValueBest Lottery.mean := h
  exact hb.undominated (fun _ _ hd => Lottery.ev_lt_of_dominates hd id strictMono_id)

theorem ValueLogit.lawTies {p : Mixed G} {V : Lottery → ℝ} {β : ℝ}
    (h : p.ValueLogit V β) : p.LawTies := by
  intro i a b he
  rw [h i a, h i b, he]

theorem Logit.lawTies {p : Mixed G} {β : ℝ} (h : p.Logit β) : p.LawTies := by
  have hv : p.ValueLogit Lottery.mean β := h
  exact hv.lawTies

theorem Undominated.binary_best {p : Mixed G} (h : p.Undominated)
    (i : I) {l : ℝ} (hb : ∀ a, (p.draw i a).BinaryAt l)
    (a b : G.A i) (hp : 0 < p.prob i b) :
    (p.draw i a).tail (l + 1) ≤ (p.draw i b).tail (l + 1) := by
  apply le_of_not_gt
  intro ht
  exact h i a b hp ((p.draw_dominates i a b).mp ((hb b).dominates (hb a) ht))

theorem Undominated.binary_uniform {p : Mixed G} (h : p.Undominated)
    (ht : p.LawTies) (i : I) {l : ℝ} (hb : ∀ a, (p.draw i a).BinaryAt l)
    (a b : G.A i) (ha : 0 < p.prob i a) (hc : 0 < p.prob i b) :
    p.prob i a = p.prob i b := by
  apply ht i a b
  apply (hb a).eq_of_tail (hb b)
  exact le_antisymm (h.binary_best i hb a b hc) (h.binary_best i hb b a ha)

end Mixed

namespace TieTest

/-! Three action types with respectively one, N, and N squared copies.
A probability distribution uniform across all supported copies puts all
but at most 2/N of its mass on one supported type. -/

inductive Move where
  | red
  | blue
  | green

open Move

abbrev Menu (N : ℕ) := Unit ⊕ (Fin N ⊕ (Fin N × Fin N))

def tag {N : ℕ} : Menu N → Move
  | Sum.inl _ => red
  | Sum.inr (Sum.inl _) => blue
  | Sum.inr (Sum.inr _) => green

def miss (a b : Move) : ℝ := if a = b then 0 else 1

theorem miss_nonneg (a b : Move) : 0 ≤ miss a b := by
  unfold miss
  split <;> simp

theorem sum_menu (N : ℕ) (f : Move → ℝ) :
    (∑ a : Menu N, f (tag a)) =
      f red + ((N : ℝ) * f blue + (N : ℝ) * ((N : ℝ) * f green)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [tag, nsmul_eq_mul]

theorem modal {N : ℕ} (hN : (1 : ℝ) ≤ (N : ℝ)) (r : Move → ℝ)
    (hp : ∀ k, 0 ≤ r k) (ht : (∑ a : Menu N, r (tag a)) = 1)
    (he : ∀ a b, 0 < r a → 0 < r b → r a = r b) :
    ∃ k, 0 < r k ∧
      (N : ℝ) * (∑ a : Menu N, r (tag a) * miss (tag a) k) ≤ 2 := by
  rw [sum_menu N r] at ht
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmax (a b : Move) (hb : 0 < r b) : r a ≤ r b := by
    rcases (hp a).eq_or_lt with hz | ha
    · rw [← hz]
      exact hb.le
    · exact (he a b ha hb).le
  by_cases hg : 0 < r green
  · refine ⟨green, hg, ?_⟩
    have h₁ : (N : ℝ) * ((N : ℝ) * r green) ≤ 1 := by
      linarith only [ht, hp red, mul_nonneg hn (hp blue)]
    have h₂ : (N : ℝ) * r green ≤ (N : ℝ) * ((N : ℝ) * r green) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg.le hN) hn
    have h₃ := mul_le_mul_of_nonneg_left (hmax red green hg) hn
    have h₄ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hmax blue green hg) hn) hn
    rw [sum_menu N (fun k => r k * miss k green)]
    simp [miss]
    linarith only [h₁, h₂, h₃, h₄]
  have hgz : r green = 0 := le_antisymm (le_of_not_gt hg) (hp green)
  simp only [hgz, mul_zero, add_zero] at ht
  by_cases hb : 0 < r blue
  · refine ⟨blue, hb, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left (hmax red blue hb) hn
    rw [sum_menu N (fun k => r k * miss k blue)]
    simp [miss, hgz]
    linarith only [h₁, ht, hp red]
  have hbz : r blue = 0 := le_antisymm (le_of_not_gt hb) (hp blue)
  simp only [hbz, mul_zero, add_zero] at ht
  refine ⟨red, by rw [ht]; exact zero_lt_one, ?_⟩
  rw [sum_menu N (fun k => r k * miss k red)]
  simp [miss, hbz, hgz]

variable {I : Type} [Fintype I]

def mult (I : Type) [Fintype I] : ℕ := 4 * Fintype.card I + 1

abbrev Action (I : Type) [Fintype I] := Menu (mult I)

def representative (I : Type) [Fintype I] : Move → Action I
  | red => Sum.inl ()
  | blue => Sum.inr (Sum.inl ⟨0, Nat.succ_pos _⟩)
  | green => Sum.inr (Sum.inr (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩))

theorem tag_representative (I : Type) [Fintype I] (k : Move) :
    tag (representative I k) = k := by
  cases k <;> rfl

def labels (v : I → Action I) : I → Move := fun j => tag (v j)

/-- A binary-payoff game with duplicated action types. The lower payoff
may depend on the player, allowing the two active players of a zero-sum
example to earn respectively zero or one and minus one or zero. -/
def game (W : (I → Move) → I → Prop) (b : I → ℝ) : Game I :=
  Game.common (Action I) inferInstance inferInstance
    (fun v i => if W (labels v) i then b i + 1 else b i)

variable [DecidableEq I] {W : (I → Move) → I → Prop} {b : I → ℝ}

theorem outcome (W : (I → Move) → I → Prop) (b : I → ℝ)
    (i : I) (a : Action I) (v : I → Action I) :
    (game W b).outcome i a v =
      if W (Function.update (labels v) i (tag a)) i then b i + 1 else b i := by
  have he : labels (Function.update v i a) =
      Function.update (labels v) i (tag a) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [labels]
    · simp only [labels, Function.update_of_ne hj]
  change (if W (labels (Function.update v i a)) i then b i + 1 else b i) = _
  rw [he]

theorem binary (p : Mixed (game W b)) (i : I) (a : Action I) :
    (p.draw i a).BinaryAt (b i) := by
  intro z hz
  obtain ⟨v, _, hv⟩ := (p.draw_hit i a z).mp hz
  rw [← hv, outcome W b i a v]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem same_tag (p : Mixed (game W b)) (i : I) (a c : Action I)
    (he : tag a = tag c) : p.draw i a = p.draw i c := by
  apply Lottery.ext
  intro f
  change p.law i a f = p.law i c f
  unfold Mixed.law
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [outcome W b i a v, outcome W b i c v, he]

/-- For each player the modal action type is supported. Its failure
probability is computed under the actual independent mixed profile. -/
theorem player_modal (p : Mixed (game W b)) (hu : p.Undominated)
    (ht : p.LawTies) (i : I) :
    ∃ k, 0 < p.prob i (representative I k) ∧
      (mult I : ℝ) * (∑ v : (game W b).Pure,
        p.mass v * miss (tag (v i)) k) ≤ 2 := by
  let r : Move → ℝ := fun k => p.prob i (representative I k)
  have he (a : Action I) : p.prob i a = r (tag a) := by
    apply ht i a (representative I (tag a))
    exact same_tag p i a _ (tag_representative I (tag a)).symm
  have hs : (∑ a : Action I, r (tag a)) = 1 := by
    refine Eq.trans ?_ (p.total i)
    exact Finset.sum_congr rfl (fun a _ => (he a).symm)
  have hN : (1 : ℝ) ≤ (mult I : ℝ) := by
    have hn : 1 ≤ mult I := Nat.succ_le_succ (Nat.zero_le _)
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hn
  obtain ⟨k, hk, hbound⟩ := modal hN r (fun a => p.nonneg i (representative I a)) hs
    (fun a c ha hc => hu.binary_uniform ht i (binary p i)
      (representative I a) (representative I c) ha hc)
  refine ⟨k, hk, ?_⟩
  have hsum : (∑ v : (game W b).Pure, p.mass v * miss (tag (v i)) k) =
      ∑ a : Action I, r (tag a) * miss (tag a) k := by
    refine (p.coordinate_sum i (fun a => miss (tag a) k)).trans ?_
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [he a]
  rw [hsum]
  exact hbound

/-- The sum of the individual failure probabilities is strictly below
one half. This bound does not require the modal types to coincide. -/
theorem error_bound (p : Mixed (game W b)) (y : I → Move)
    (h : ∀ i, (mult I : ℝ) * (∑ v : (game W b).Pure,
      p.mass v * miss (tag (v i)) (y i)) ≤ 2) :
    2 * (∑ v : (game W b).Pure, p.mass v *
      (∑ i : I, miss (tag (v i)) (y i))) < 1 := by
  let e := ∑ v : (game W b).Pure, p.mass v *
    (∑ i : I, miss (tag (v i)) (y i))
  have he : e = ∑ i : I, ∑ v : (game W b).Pure,
      p.mass v * miss (tag (v i)) (y i) := by
    dsimp only [e]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  have htotal : (mult I : ℝ) * e ≤ (Fintype.card I : ℝ) * 2 := by
    rw [he, Finset.mul_sum]
    calc
      _ ≤ ∑ _i : I, (2 : ℝ) := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [nsmul_eq_mul]
  have hn : (mult I : ℝ) = 4 * (Fintype.card I : ℝ) + 1 := by
    simp [mult]
  change 2 * e < 1
  apply lt_of_not_ge
  intro hge
  have hm := mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg (mult I) : (0 : ℝ) ≤ _)
  linarith only [htotal, hn, hm]

/-- If every pure type profile admits a losing player with a winning
unilateral deviation, no undominated profile can obey the law-tie rule
after replication. The argument uses the joint event that every player
chooses their modal type, whose probability exceeds one half. -/
theorem impossible (W : (I → Move) → I → Prop) (b : I → ℝ)
    (bad : ∀ y : I → Move, ∃ i k, W (Function.update y i k) i ∧ ¬ W y i)
    (p : Mixed (game W b)) (hu : p.Undominated) (ht : p.LawTies) : False := by
  let y : I → Move := fun i => Classical.choose (player_modal p hu ht i)
  have hy (i : I) : 0 < p.prob i (representative I (y i)) ∧
      (mult I : ℝ) * (∑ v : (game W b).Pure,
        p.mass v * miss (tag (v i)) (y i)) ≤ 2 :=
    Classical.choose_spec (player_modal p hu ht i)
  obtain ⟨i, k, hwin, hlose⟩ := bad y
  let a := representative I k
  let c := representative I (y i)
  let e : (game W b).Pure → ℝ := fun v => ∑ j : I, miss (tag (v j)) (y j)
  let u : Action I → (game W b).Pure → ℝ := fun d v =>
    if b i + 1 ≤ (game W b).outcome i d v then 1 else 0
  have small : 2 * (∑ v : (game W b).Pure, p.mass v * e v) < 1 :=
    error_bound p y (fun j => (hy j).2)
  have noerr (v : (game W b).Pure) (hv : labels v = y) :
      u a v = 1 ∧ u c v = 0 := by
    have hself : Function.update y i (y i) = y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Function.update_of_ne hj]
    dsimp only [u, a, c]
    rw [outcome W b i _ v, outcome W b i _ v, hv,
      tag_representative, tag_representative, hself, ite_eq_left hwin,
      ite_eq_right hlose, ite_eq_left le_rfl,
      ite_eq_right (show ¬ b i + 1 ≤ b i by linarith)]
    exact ⟨rfl, rfl⟩
  have pt (v : (game W b).Pure) : 1 ≤ u a v - u c v + 2 * e v := by
    have nn (j : I) (_ : j ∈ Finset.univ) : 0 ≤ miss (tag (v j)) (y j) :=
      miss_nonneg _ _
    by_cases hv : labels v = y
    · have h0 : 0 ≤ e v := Finset.sum_nonneg nn
      obtain ⟨ha, hc⟩ := noerr v hv
      linarith only [ha, hc, h0]
    · have hex : ∃ j, tag (v j) ≠ y j := by
        by_contra hn
        apply hv
        funext j
        exact Classical.byContradiction (fun hj => hn ⟨j, hj⟩)
      obtain ⟨j, hj⟩ := hex
      have h1 : miss (tag (v j)) (y j) ≤ e v :=
        Finset.single_le_sum nn (Finset.mem_univ j)
      have h2 : 1 ≤ e v := by
        simpa only [miss, ite_eq_right hj] using h1
      have ha : 0 ≤ u a v := by unfold u; split <;> simp
      have hc : u c v ≤ 1 := by unfold u; split <;> simp
      linarith only [ha, hc, h2]
  have hsum : (∑ v : (game W b).Pure, p.mass v * 1) ≤
      ∑ v : (game W b).Pure, p.mass v * (u a v - u c v + 2 * e v) :=
    Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (pt v) (p.mass_nonneg v))
  have herr (v : (game W b).Pure) : p.mass v * (2 * e v) = 2 * (p.mass v * e v) :=
    mul_left_comm _ _ _
  simp only [mul_one, p.mass_total, mul_add, mul_sub, herr,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hbest := hu.binary_best i (binary p i) a c (hy i).1
  change (∑ v : (game W b).Pure, p.mass v * u a v) ≤
    ∑ v : (game W b).Pure, p.mass v * u c v at hbest
  linarith only [hsum, hbest, small]

/-! A symmetric three-type game. The winning reply is blue when some
opponent chooses red, green when no opponent chooses red but some choose
blue, and red otherwise. The rule has no pure equilibrium. -/

def Opp (x : I → Move) (i : I) (k : Move) : Prop :=
  ∃ j, j ≠ i ∧ x j = k

def reply (x : I → Move) (i : I) : Move :=
  if Opp x i red then blue else if Opp x i blue then green else red

def cyclic (x : I → Move) (i : I) : Prop := x i = reply x i

omit [Fintype I] [DecidableEq I] in
theorem opp_permute (x : I → Move) (σ : Equiv.Perm I) (i : I) (k : Move) :
    Opp (fun j => x (σ j)) i k ↔ Opp x (σ i) k := by
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨σ j, fun h => hj (σ.injective h), he⟩
  · rintro ⟨j, hj, he⟩
    obtain ⟨l, rfl⟩ := σ.surjective j
    exact ⟨l, fun h => hj (congrArg σ h), he⟩

omit [Fintype I] in
theorem opp_update (x : I → Move) (i : I) (a k : Move) :
    Opp (Function.update x i a) i k ↔ Opp x i k := by
  constructor
  · rintro ⟨j, hj, he⟩
    rw [Function.update_of_ne hj] at he
    exact ⟨j, hj, he⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, by rw [Function.update_of_ne hj, he]⟩

omit [DecidableEq I] in
theorem cyclic_symmetric (I : Type) [Fintype I] :
    (game (I := I) cyclic (fun _ => 0)).Symmetric := by
  refine ⟨Action I, inferInstance, inferInstance,
    fun v i => if cyclic (labels v) i then (0 : ℝ) + 1 else 0, rfl, ?_⟩
  intro σ v i
  have he : labels (fun j => v (σ j)) = (fun j => labels v (σ j)) := rfl
  change (if cyclic (labels (fun j => v (σ j))) i then (0 : ℝ) + 1 else 0) =
    (if cyclic (labels v) (σ i) then (0 : ℝ) + 1 else 0)
  rw [he]
  have hr : reply (fun j => labels v (σ j)) i = reply (labels v) (σ i) := by
    have hred := opp_permute (labels v) σ i red
    have hblue := opp_permute (labels v) σ i blue
    unfold reply
    by_cases r : Opp (labels v) (σ i) red
    · rw [ite_eq_left (hred.mpr r), ite_eq_left r]
    · rw [ite_eq_right (mt hred.mp r), ite_eq_right r]
      by_cases b : Opp (labels v) (σ i) blue
      · rw [ite_eq_left (hblue.mpr b), ite_eq_left b]
      · rw [ite_eq_right (mt hblue.mp b), ite_eq_right b]
  have hw : cyclic (fun j => labels v (σ j)) i ↔ cyclic (labels v) (σ i) := by
    unfold cyclic
    rw [hr]
  by_cases h : cyclic (labels v) (σ i)
  · rw [ite_eq_left (hw.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hw.mp h), ite_eq_right h]

omit [Fintype I] in
theorem cyclic_bad [Nontrivial I] (x : I → Move) :
    ∃ i k, cyclic (Function.update x i k) i ∧ ¬ cyclic x i := by
  have hn : ¬ ∀ i, cyclic x i := by
    intro hx
    have nr (i : I) : x i ≠ red := by
      intro hi
      obtain ⟨j, hji⟩ := exists_ne i
      have ho : Opp x j red := ⟨i, Ne.symm hji, hi⟩
      have hj : x j = blue := by
        simpa only [cyclic, reply, ite_eq_left ho] using hx j
      have hb : Opp x i blue := ⟨j, hji, hj⟩
      have he := hx i
      unfold cyclic reply at he
      rw [hi, ite_eq_left hb] at he
      split at he <;> cases he
    have noRed (i : I) : ¬ Opp x i red := by
      rintro ⟨j, _, hj⟩
      exact nr j hj
    have nb (i : I) : x i ≠ blue := by
      intro hi
      have he := hx i
      unfold cyclic reply at he
      rw [hi, ite_eq_right (noRed i)] at he
      split at he <;> cases he
    obtain ⟨i, _, _⟩ := exists_pair_ne I
    have noBlue : ¬ Opp x i blue := by
      rintro ⟨j, _, hj⟩
      exact nb j hj
    apply nr i
    simpa only [cyclic, reply, ite_eq_right (noRed i), ite_eq_right noBlue] using hx i
  have hex : ∃ i, ¬ cyclic x i := by
    by_contra h
    exact hn (fun i => Classical.byContradiction (fun hi => h ⟨i, hi⟩))
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, reply x i, ?_, hi⟩
  unfold cyclic
  rw [Function.update_self]
  simp only [reply, opp_update]

/-! In the zero-sum domain two active players prefer matching and
mismatching respectively. Additional players always earn zero. -/

def matching (i j : I) (x : I → Move) (k : I) : Prop :=
  (k = i ∧ x i = x j) ∨ (k = j ∧ x i ≠ x j)

def baseline (j k : I) : ℝ := if k = j then -1 else 0

theorem matching_zeroSum (i j : I) :
    (game (matching i j) (baseline j)).ZeroSum := by
  intro v
  change (∑ k : I, if matching i j (labels v) k then baseline j k + 1
    else baseline j k) = 0
  by_cases he : labels v i = labels v j
  · have hf (k : I) :
        (if matching i j (labels v) k then baseline j k + 1 else baseline j k) =
          (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0) := by
      have hb : baseline j k = -(if k = j then (1 : ℝ) else 0) := by
        by_cases hj : k = j <;> simp [baseline, hj]
      by_cases hi : k = i
      · have hw : matching i j (labels v) k := Or.inl ⟨hi, he⟩
        rw [ite_eq_left hw, ite_eq_left hi, hb]
        ring
      · have hw : ¬ matching i j (labels v) k := by
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hi h
          · exact h he
        rw [ite_eq_right hw, ite_eq_right hi, zero_sub]
        exact hb
    simp only [hf, Finset.sum_sub_distrib]
    simp
  · apply Finset.sum_eq_zero
    intro k _
    by_cases hj : k = j <;> simp [matching, baseline, he, hj]

omit [Fintype I] in
theorem matching_bad (i j : I) (hij : i ≠ j) (x : I → Move) :
    ∃ k a, matching i j (Function.update x k a) k ∧ ¬ matching i j x k := by
  by_cases he : x i = x j
  · have hex : ∃ a : Move, x i ≠ a := by
      by_cases h : x i = red
      · exact ⟨blue, by rw [h]; intro e; cases e⟩
      · exact ⟨red, h⟩
    obtain ⟨a, ha⟩ := hex
    refine ⟨j, a, Or.inr ⟨rfl, ?_⟩, ?_⟩
    · rw [Function.update_of_ne hij, Function.update_self]
      exact ha
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hij h.symm
      · exact h he
  · refine ⟨i, x j, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact he h
      · exact hij h

end TieTest

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] {D : Domain I}

def LawTies (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g → p.LawTies

/-- An actual game in the domain witnesses incompatibility between the
tie convention and avoiding all strictly dominated supported lotteries. -/
def TieObstruction (D : Domain I) : Prop :=
  ∃ G : Game I, D.mem G ∧ ∀ p : Mixed G, p.Undominated → p.LawTies → False

theorem symmetric_tieObstruction (I : Type) [Fintype I] [DecidableEq I]
    [Nontrivial I] : TieObstruction (symmetricDomain I) := by
  exact ⟨TieTest.game TieTest.cyclic (fun _ => 0), TieTest.cyclic_symmetric I,
    TieTest.impossible TieTest.cyclic (fun _ => 0) TieTest.cyclic_bad⟩

theorem zeroSum_tieObstruction (I : Type) [Fintype I] [DecidableEq I]
    [Nontrivial I] : TieObstruction (zeroSumDomain I) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  exact ⟨TieTest.game (TieTest.matching i j) (TieTest.baseline j),
    TieTest.matching_zeroSum i j,
    TieTest.impossible _ _ (TieTest.matching_bad i j hij)⟩

theorem TieObstruction.excludes (h : TieObstruction D) (S : Correspondence D)
    (ht : S.LawTies) (hu : ∀ (G : Game I) (g : D.mem G) (p : Mixed G),
      p ∈ S.select G g → p.Undominated) : False := by
  obtain ⟨G, g, hg⟩ := h
  obtain ⟨p, hp⟩ := S.inhabited G g
  exact hg p (hu G g p hp) (ht G g p hp)

/-- With identical-law ties, ordinary monotonicity and bracketing force
a common finite precision. Precision zero is allowed. -/
theorem expected_ties_iff (S : Correspondence D) (h : TieObstruction D)
    (A : S.Anonymous) (B : S.Brackets) :
    (S.PayoffMonotone ∧ S.LawTies) ↔
      ∃ β : ℝ, 0 ≤ β ∧ ∀ (G : Game I) (g : D.mem G) (p : Mixed G),
        p ∈ S.select G g → p.Logit β := by
  constructor
  · rintro ⟨M, ht⟩
    rcases S.expectedRestriction A B M with hn | hl
    · exact (h.excludes S ht (fun G g p hp => (hn G g p hp).undominated)).elim
    · exact hl
  · rintro ⟨β, hβ, hl⟩
    have hr : S.ExpectedRestriction := Or.inr ⟨β, hβ, hl⟩
    exact ⟨hr.monotone, fun G g p hp => (hl G g p hp).lawTies⟩

/-- The analogous result for first-order dominance allows endpoint
weights in the common evaluation, since the remaining branch is logit. -/
theorem lottery_ties_iff [Nontrivial I] (S : Correspondence D)
    (h : TieObstruction D) (bits : D.mem (Game.bits I))
    (games : ∀ m : ℝ, D.mem (Endpoint.arena I m))
    (A : S.Anonymous) (B : S.Brackets) :
    (S.LotteryMonotone ∧ S.LawTies) ↔
      ∃ (μ : Measure EReal) (β : ℝ), IsProbabilityMeasure μ ∧ 0 ≤ β ∧
        S.EvaluatedLogit (Lottery.value μ) β := by
  constructor
  · rintro ⟨M, ht⟩
    rcases S.lottery_restriction bits games A B M with ⟨μ, hμ, hn, hs⟩ | hl
    · let _ : IsProbabilityMeasure μ := hμ
      exfalso
      apply h.excludes S ht
      intro G g p hp
      have hv : p.ValueBest (Lottery.value μ) := hs G g p hp
      exact hv.undominated (fun _ _ hd =>
        Lottery.value_lt_of_dominates μ hn.hasFiniteMass hd)
    · exact hl
  · rintro ⟨μ, β, hμ, hβ, hl⟩
    have hr : S.LotteryRestriction := Or.inr ⟨μ, β, hμ, hβ, hl⟩
    refine ⟨hr.monotone, ?_⟩
    intro G g p hp
    have hv : p.ValueLogit (Lottery.value μ) β := hl G g p hp
    exact hv.lawTies

end Correspondence
end
end FE073





namespace FE073
noncomputable section
open MeasureTheory
open scoped Classical

/-! Identification by a unit translation of a deviation law. This works
for ordinary payoffs and for every normalized evaluation of risk. -/

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] {D : Domain I}
    {S : Correspondence D} {α β : ℝ}

def UnitObservation (S : Correspondence D) (α : ℝ) : Prop :=
  ∃ (G : Game I) (g : D.mem G) (p : Mixed G) (i : I) (a b : G.A i),
    p ∈ S.select G g ∧ p.draw i a = (p.draw i b).shift 1 ∧ p.LogitAt i α

theorem UnitObservation.rejects (h : S.UnitObservation α) (V : Lottery → ℝ)
    (hs : ∀ X : Lottery, V (X.shift 1) = V X + 1) : ¬ S.EvaluatedSupport V := by
  obtain ⟨G, g, p, i, a, b, hp, he, hl⟩ := h
  intro hv
  have hle := hv G g p hp i a b (hl.positive b)
  rw [he, hs] at hle
  linarith only [hle]

theorem UnitObservation.identify (h : S.UnitObservation α) (V : Lottery → ℝ)
    (hs : ∀ X : Lottery, V (X.shift 1) = V X + 1)
    (hv : S.EvaluatedLogit V β) : α = β := by
  obtain ⟨G, g, p, i, a, b, hp, he, hl⟩ := h
  have hq : p.ValueLogit V β := hv G g p hp
  have hm : p.expected i a - p.expected i b = 1 := by
    change (p.draw i a).mean - (p.draw i b).mean = 1
    rw [he, Lottery.mean_shift]
    ring
  have hd : V (p.draw i a) - V (p.draw i b) = 1 := by
    rw [he, hs]
    ring
  have ho := (hl.odds a b).symm.trans (hq.odds i a b)
  rw [hm, hd, mul_one, mul_one] at ho
  exact Real.exp_injective (mul_right_cancel₀ (hl.positive b).ne' ho)

theorem conflicting_units (ha : S.UnitObservation α) (hb : S.UnitObservation β)
    (hne : α ≠ β) : ¬ S.ExpectedRestriction ∧ ¬ S.LotteryRestriction := by
  constructor
  · rintro (hn | ⟨γ, _, hl⟩)
    · exact ha.rejects Lottery.mean (fun X => X.mean_shift 1) hn
    · have h₁ := ha.identify Lottery.mean (fun X => X.mean_shift 1) (β := γ) hl
      have h₂ := hb.identify Lottery.mean (fun X => X.mean_shift 1) (β := γ) hl
      exact hne (h₁.trans h₂.symm)
  · rintro (⟨μ, hμ, _, hn⟩ | ⟨μ, γ, hμ, _, hl⟩)
    · let _ : IsProbabilityMeasure μ := hμ
      exact ha.rejects (Lottery.value μ) (fun X => Lottery.value_shift μ X 1) hn
    · let _ : IsProbabilityMeasure μ := hμ
      have h₁ := ha.identify (Lottery.value μ) (fun X => Lottery.value_shift μ X 1) hl
      have h₂ := hb.identify (Lottery.value μ) (fun X => Lottery.value_shift μ X 1) hl
      exact hne (h₁.trans h₂.symm)

end Correspondence

namespace Game

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Existence for an arbitrary vector of finite player precisions. -/
theorem exists_personal (G : Game I) (β : I → ℝ) :
    ∃ p : Mixed G, ∀ i, p.LogitAt i (β i) := by
  let u : G.Joint → ∀ i, G.A i → ℝ :=
    fun z i a => β i * (G.project z).expected i a
  have hu (i : I) (a : G.A i) : Continuous (fun z => u z i a) :=
    continuous_const.mul (Mixed.continuous_expected G.project G.continuous_project i a)
  obtain ⟨z, hz⟩ := G.fixed_mixed (fun z => Mixed.softmax G (u z))
    (Mixed.continuous_softmax G u hu)
  exact ⟨G.project z, hz⟩

end Game

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I]

def personalFamily (D : Domain I) (β : I → ℝ) : Correspondence D where
  select G _ := {p : Mixed G | ∀ i, p.LogitAt i (β i)}
  inhabited G _ := G.exists_personal β

theorem personal_brackets (D : Domain I) (β : I → ℝ) :
    (personalFamily D β).Brackets := by
  intro G H g h p q hp hq
  have hp' : ∀ i, p.LogitAt i (β i) := hp
  have hq' : ∀ i, q.LogitAt i (β i) := hq
  intro i
  exact (hp' i).tensor (hq' i)

theorem personal_strict (D : Domain I) (β : I → ℝ) (hβ : ∀ i, 0 < β i) :
    (personalFamily D β).StrictPayoffMonotone := by
  intro G g p hp i a b hab
  have hl : ∀ j, p.LogitAt j (β j) := hp
  exact (hl i).strict_monotone (hβ i) a b hab

theorem personal_ties (D : Domain I) (β : I → ℝ) :
    (personalFamily D β).LawTies := by
  intro G g p hp i a b he
  have hl : ∀ j, p.LogitAt j (β j) := hp
  have hm : p.expected i a = p.expected i b := congrArg Lottery.mean he
  rw [hl i a, hl i b, hm]

def PersonalFailure (S : Correspondence (I := I) D) : Prop :=
  S.Brackets ∧ S.PayoffMonotone ∧ S.StrictPayoffMonotone ∧
    S.StrictLotteryMonotone ∧ S.LawTies ∧ ¬ S.Anonymous ∧
    ¬ S.ExpectedRestriction ∧ ¬ S.LotteryRestriction

/-- All players may have strictly positive precision. Every nonconstant
precision vector breaks both common-parameter conclusions on a domain
containing the bit game. -/
theorem personal_failure [Nontrivial I] (D : Domain I) (g : D.mem (Game.bits I))
    (β : I → ℝ) (hβ : ∀ i, 0 < β i) (hne : ∃ i j, β i ≠ β j) :
    (personalFamily D β).PersonalFailure := by
  let S := personalFamily D β
  obtain ⟨p, hp⟩ := S.inhabited _ g
  have hl : ∀ i, p.LogitAt i (β i) := hp
  have obs (i : I) : S.UnitObservation (β i) :=
    ⟨Game.bits I, g, p, i, true, false, hp, p.draw_bits i, hl i⟩
  obtain ⟨i, j, hij⟩ := hne
  obtain ⟨he, hr⟩ := conflicting_units (obs i) (obs j) hij
  have B : S.Brackets := personal_brackets D β
  have M : S.StrictPayoffMonotone := personal_strict D β hβ
  exact ⟨B, M.weak, M, M.lottery, personal_ties D β,
    fun A => he (S.expectedRestriction A B M.weak), he, hr⟩

theorem exists_personal_failure [Nontrivial I] (D : Domain I)
    (g : D.mem (Game.bits I)) :
    ∃ β : I → ℝ, (∀ i, 0 < β i) ∧ (∃ i j, β i ≠ β j) ∧
      (personalFamily D β).PersonalFailure := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let β : I → ℝ := fun k => if k = i then 1 else 2
  have hp (k : I) : 0 < β k := by
    dsimp only [β]
    split <;> linarith
  have hn : ∃ k l, β k ≠ β l := by
    refine ⟨i, j, ?_⟩
    simp only [β, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
    linarith
  exact ⟨β, hp, hn, personal_failure D g β hp hn⟩

/-! Population sizes are separate domains. The rule below assigns the
population size as the ordinary logit precision. -/

def sizeFamily (D : Domain I) : Correspondence D :=
  logitFamily D (Fintype.card I : ℝ)

theorem size_valid [Nontrivial I] (D : Domain I) (g : D.mem (Game.bits I)) :
    (sizeFamily D).Anonymous ∧ (sizeFamily D).Brackets ∧
    (sizeFamily D).PayoffMonotone ∧ (sizeFamily D).StrictPayoffMonotone ∧
    (sizeFamily D).UnitObservation (Fintype.card I : ℝ) := by
  have hpos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨A, B, M⟩ := logitFamily_valid D _ hpos.le
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  obtain ⟨p, hp⟩ := (sizeFamily D).inhabited _ g
  have hl : p.Logit (Fintype.card I : ℝ) := hp
  exact ⟨A, B, M, logitFamily_strict D _ hpos,
    Game.bits I, g, p, i, true, false, hp, p.draw_bits i, hl i⟩

/-- Even a common translated evaluation of risk cannot reconcile the
precisions of these two admissible population-specific families. -/
theorem different_sizes {J : Type} [Fintype J] [DecidableEq J]
    [Nontrivial I] [Nontrivial J] (D : Domain I) (E : Domain J)
    (g : D.mem (Game.bits I)) (h : E.mem (Game.bits J))
    (hne : Fintype.card I ≠ Fintype.card J) (V : Lottery → ℝ)
    (hs : ∀ X : Lottery, V (X.shift 1) = V X + 1) :
    ¬ (((sizeFamily D).EvaluatedSupport V ∧ (sizeFamily E).EvaluatedSupport V) ∨
      ∃ β : ℝ, 0 ≤ β ∧ (sizeFamily D).EvaluatedLogit V β ∧
        (sizeFamily E).EvaluatedLogit V β) := by
  have ha := (size_valid D g).2.2.2.2
  have hb := (size_valid E h).2.2.2.2
  rintro (⟨hn, _⟩ | ⟨β, _, hd, he⟩)
  · exact ha.rejects V hs hn
  · have heq := (ha.identify V hs hd).trans (hb.identify V hs he).symm
    exact hne (Nat.cast_injective heq)

end Correspondence

/-! The one-player boundary cases. A pure deviation overwrites the sole
random coordinate, making the deviation law deterministic. -/

namespace Mixed

variable {I : Type} [Fintype I] [DecidableEq I] [Subsingleton I] {G : Game I}

theorem single_law (p : Mixed G) (i : I) (a : G.A i) (x : G.Pure) (f : ℝ → ℝ) :
    p.law i a f = f (G.outcome i a x) := by
  have he (v : G.Pure) : G.outcome i a v = G.outcome i a x := by
    have hu : Function.update v i a = Function.update x i a := by
      funext j
      have hj : j = i := Subsingleton.elim _ _
      subst j
      simp
    exact congrArg (fun z : G.Pure => G.pay z i) hu
  calc
    _ = ∑ v : G.Pure, p.mass v * f (G.outcome i a x) := by
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [he v]
    _ = _ := by rw [← Finset.sum_mul, p.mass_total, one_mul]

theorem single_expected (p : Mixed G) (i : I) (a : G.A i) (x : G.Pure) :
    p.expected i a = G.outcome i a x := p.single_law i a x id

theorem single_zeroSum (p : Mixed G) (h : G.ZeroSum) : p.Nash := by
  intro i a b _
  have he : (Finset.univ : Finset I) = {i} := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  have hz (v : G.Pure) : G.pay v i = 0 := by
    have hv := h v
    rw [he, Finset.sum_singleton] at hv
    exact hv
  obtain ⟨x, _⟩ := p.exists_mass_pos
  have hzero (c : G.A i) : p.expected i c = 0 :=
    (p.single_expected i c x).trans (hz _)
  rw [hzero a, hzero b]

end Mixed

namespace Correspondence

variable {I : Type} [Fintype I] [DecidableEq I] [Subsingleton I] {D : Domain I}

theorem single_monotonicity (S : Correspondence D) :
    S.LotteryMonotone ↔ S.PayoffMonotone := by
  refine ⟨?_, PayoffMonotone.lottery⟩
  intro M G g p hp i a b h
  apply M G g p hp i a b
  apply p.strictFOSD_of_pointwise i a b
  intro x
  rw [← p.single_expected i b x, ← p.single_expected i a x]
  exact h

theorem single_restriction [Nonempty I] (S : Correspondence D) (B : S.Brackets) :
    (S.PayoffMonotone ↔ S.ExpectedRestriction) ∧
    (S.LotteryMonotone ↔ S.ExpectedRestriction) := by
  have he : S.PayoffMonotone ↔ S.ExpectedRestriction := by
    refine ⟨?_, ExpectedRestriction.monotone⟩
    intro M
    obtain ⟨i⟩ := ‹Nonempty I›
    rcases S.playerRestriction B M i with hn | ⟨β, hβ, hl⟩
    · left
      intro G g p hp j
      have hji : j = i := Subsingleton.elim _ _
      subst j
      exact hn G g p hp
    · right
      refine ⟨β, hβ, ?_⟩
      intro G g p hp j
      have hji : j = i := Subsingleton.elim _ _
      subst j
      exact hl G g p hp
  exact ⟨he, S.single_monotonicity.trans he⟩

theorem single_zeroSum (S : Correspondence (zeroSumDomain I)) :
    ∀ (G : Game I) (g : (zeroSumDomain I).mem G) (p : Mixed G),
      p ∈ S.select G g → p.Nash := by
  intro G g p _
  exact p.single_zeroSum g

end Correspondence
end
end FE073


namespace FE073
noncomputable section
open scoped Classical

/-! Repetition alone permits different precisions across different menu
sizes. Copy products below allow arbitrary finite binary trees and
independently chosen selections at all leaves of the same game. -/

namespace Correspondence

variable {I : Type} {D : Domain I}

inductive CopyProduct (S : Correspondence D) (G : Game I) (g : D.mem G) :
    (H : Game I) → Mixed H → Prop where
  | leaf (p : Mixed G) (hp : p ∈ S.select G g) : CopyProduct S G g G p
  | pair {H K : Game I} {p : Mixed H} {q : Mixed K}
      (hp : CopyProduct S G g H p) (hq : CopyProduct S G g K q) :
      CopyProduct S G g (H.combine K) (p.tensor q)

def Repeats (S : Correspondence D) : Prop :=
  ∀ (G : Game I) (g : D.mem G) (H : Game I) (p : Mixed H),
    S.CopyProduct G g H p → ∃ h : D.mem H, p ∈ S.select H h

theorem Brackets.repeats {S : Correspondence D} (B : S.Brackets) : S.Repeats := by
  intro G g H p h
  induction h with
  | leaf p hp => exact ⟨g, hp⟩
  | @pair H K p q _ _ ih ik =>
    obtain ⟨h, hp⟩ := ih
    obtain ⟨k, hq⟩ := ik
    exact ⟨D.paired h k, B H K h k p q hp hq⟩

end Correspondence

namespace CopyExample

def PowerTwo (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

theorem powerTwo_mul (m n : ℕ) : PowerTwo (m * n) ↔ PowerTwo m ∧ PowerTwo n := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing m n with
    | zero =>
      rw [pow_zero] at hk
      have hm : m = 1 := Nat.eq_one_of_dvd_one ⟨n, hk.symm⟩
      have hn : n = 1 := Nat.eq_one_of_dvd_one ⟨m, hk.symm.trans (mul_comm m n)⟩
      exact ⟨⟨0, hm.trans (pow_zero _).symm⟩, ⟨0, hn.trans (pow_zero _).symm⟩⟩
    | succ k ih =>
      rw [pow_succ'] at hk
      have hd : 2 ∣ m * n := ⟨2 ^ k, hk⟩
      rcases Nat.prime_two.dvd_mul.mp hd with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have he : a * n = 2 ^ k := by
          apply mul_left_cancel₀ (show (2 : ℕ) ≠ 0 by decide)
          rw [← mul_assoc]
          exact hk
        obtain ⟨⟨j, hj⟩, hn⟩ := ih a n he
        exact ⟨⟨j + 1, by rw [hj, pow_succ']⟩, hn⟩
      · have he : m * a = 2 ^ k := by
          apply mul_left_cancel₀ (show (2 : ℕ) ≠ 0 by decide)
          rw [mul_left_comm]
          exact hk
        obtain ⟨hm, ⟨j, hj⟩⟩ := ih m a he
        exact ⟨hm, ⟨j + 1, by rw [hj, pow_succ']⟩⟩
  · rintro ⟨⟨j, rfl⟩, ⟨k, rfl⟩⟩
    exact ⟨j + k, (pow_add _ _ _).symm⟩

theorem three_not_powerTwo : ¬ PowerTwo 3 := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => exact (by decide : (3 : ℕ) ≠ 2 ^ 0) hk
  | succ k =>
    rw [pow_succ'] at hk
    exact (by decide : ¬ (2 : ℕ) ∣ 3) ⟨2 ^ k, hk⟩

variable {I : Type}

def BinaryMenus (G : Game I) : Prop := ∀ i, PowerTwo (Fintype.card (G.A i))

def precision (G : Game I) : ℝ := if BinaryMenus G then 1 else 2

theorem precision_pos (G : Game I) : 0 < precision G := by
  unfold precision
  split <;> linarith

theorem binary_rename (G : Game I) (σ : Equiv.Perm I) :
    BinaryMenus (G.rename σ) ↔ BinaryMenus G := by
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact h j
  · intro h i
    exact h (σ i)

theorem binary_combine (G H : Game I) :
    BinaryMenus (G.combine H) ↔ BinaryMenus G ∧ BinaryMenus H := by
  have he (i : I) : PowerTwo (Fintype.card ((G.combine H).A i)) ↔
      PowerTwo (Fintype.card (G.A i)) ∧ PowerTwo (Fintype.card (H.A i)) := by
    change PowerTwo (Fintype.card (G.A i × H.A i)) ↔ _
    rw [Fintype.card_prod, powerTwo_mul]
  constructor
  · intro h
    exact ⟨fun i => ((he i).mp (h i)).1, fun i => ((he i).mp (h i)).2⟩
  · rintro ⟨hg, hh⟩ i
    exact (he i).mpr ⟨hg i, hh i⟩

theorem precision_congr {G H : Game I} (he : BinaryMenus G ↔ BinaryMenus H) :
    precision G = precision H := by
  by_cases h : BinaryMenus G
  · simp only [precision, ite_eq_left h, ite_eq_left (he.mp h)]
  · simp only [precision, ite_eq_right h, ite_eq_right (mt he.mpr h)]

variable [Fintype I] [DecidableEq I]

def family (D : Domain I) : Correspondence D where
  select G _ := {p : Mixed G | p.Logit (precision G)}
  inhabited G _ := G.exists_logit (precision G)

theorem anonymous (D : Domain I) : (family D).Anonymous := by
  intro G g σ p
  change p.Logit (precision G) ↔ (p.rename σ).Logit (precision (G.rename σ))
  rw [precision_congr (binary_rename G σ), p.logit_rename_iff]

theorem strict (D : Domain I) : (family D).StrictPayoffMonotone := by
  intro G g p hp i a b hab
  have hl : p.Logit (precision G) := hp
  exact (hl i).strict_monotone (precision_pos G) a b hab

theorem ties (D : Domain I) : (family D).LawTies := by
  intro G g p hp
  have hl : p.Logit (precision G) := hp
  exact hl.lawTies

/-- Every subtree built from the original game retains its menu class and
its original precision, regardless of the parenthesization of products. -/
theorem copy_invariant (D : Domain I) (G : Game I) (g : D.mem G)
    (H : Game I) (p : Mixed H) (h : (family D).CopyProduct G g H p) :
    D.mem H ∧ (BinaryMenus H ↔ BinaryMenus G) ∧ p.Logit (precision G) := by
  induction h with
  | leaf p hp => exact ⟨g, Iff.rfl, hp⟩
  | @pair H K p q _ _ ih ik =>
    refine ⟨D.paired ih.1 ik.1, ?_, ih.2.2.tensor ik.2.2⟩
    simp only [binary_combine, ih.2.1, ik.2.1, and_self]

theorem repeats (D : Domain I) : (family D).Repeats := by
  intro G g H p h
  obtain ⟨hh, he, hl⟩ := copy_invariant D G g H p h
  refine ⟨hh, ?_⟩
  change p.Logit (precision H)
  rw [precision_congr he]
  exact hl

/-- A three-action version of the bit game with two copies of low. -/
def mark (a : Fin 3) : Bool := decide (a = 2)

def tripleRow (I : Type) [Fintype I] (a b : Fin 3) : ℝ :=
  Game.bitRow I (mark a) (mark b)

def triple (I : Type) [Fintype I] : Game I := Game.duel I (tripleRow I)

theorem triple_symmetric (I : Type) [Fintype I] : (triple I).Symmetric :=
  Game.duel_symmetric (tripleRow I)

theorem triple_zeroSum (I : Type) [Fintype I] : (triple I).ZeroSum := by
  apply Game.duel_zeroSum (tripleRow I)
  intro a b
  unfold tripleRow Game.bitRow
  ring

theorem triple_outcome (i : I) (a : Fin 3) (v : (triple I).Pure) :
    (triple I).outcome i a v =
      (Game.bits I).outcome i (mark a) (fun j => mark (v j)) := by
  have hd (b : Bool) : Game.bitRow I b b = 0 := by simp [Game.bitRow]
  refine (Duel.outcome (tripleRow I) (fun b => hd (mark b)) i a v).trans ?_
  exact (Duel.outcome (Game.bitRow I) hd i (mark a) (fun j => mark (v j))).symm

theorem triple_draw [Nontrivial I] (p : Mixed (triple I)) (i : I) :
    p.draw i (2 : Fin 3) = (p.draw i (0 : Fin 3)).shift 1 := by
  apply Lottery.ext
  intro f
  change p.law i (2 : Fin 3) f = p.law i (0 : Fin 3) (fun x => f (x + 1))
  unfold Mixed.law
  refine Finset.sum_congr rfl ?_
  intro v _
  have hm : mark 2 = true := by decide
  have hl : mark 0 = false := by decide
  rw [triple_outcome i (2 : Fin 3) v, triple_outcome i (0 : Fin 3) v, hm, hl]
  have hgap := Game.bit_outcome (I := I) i (fun j => mark (v j))
  exact congrArg (fun z : ℝ => p.mass v * f z) hgap

omit [DecidableEq I] in
theorem bit_precision (I : Type) [Fintype I] : precision (Game.bits I) = 1 := by
  apply ite_eq_left
  intro i
  change PowerTwo (Fintype.card Bool)
  exact ⟨1, by simp⟩

omit [DecidableEq I] in
theorem triple_precision (I : Type) [Fintype I] [Nonempty I] :
    precision (triple I) = 2 := by
  apply ite_eq_right
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  have he : PowerTwo (Fintype.card (Fin 3)) := h i
  rw [Fintype.card_fin] at he
  exact three_not_powerTwo he

def Failure (D : Domain I) : Prop :=
  ∃ S : Correspondence D, S.Anonymous ∧ S.Repeats ∧ S.PayoffMonotone ∧
    S.StrictPayoffMonotone ∧ S.StrictLotteryMonotone ∧ S.LawTies ∧
    ¬ S.Brackets ∧ ¬ S.ExpectedRestriction ∧ ¬ S.LotteryRestriction

theorem failure [Nontrivial I] (D : Domain I) (gb : D.mem (Game.bits I))
    (gt : D.mem (triple I)) : Failure D := by
  let S := family D
  obtain ⟨i, _, _⟩ := exists_pair_ne I
  obtain ⟨p, hp⟩ := S.inhabited _ gb
  obtain ⟨q, hq⟩ := S.inhabited _ gt
  have hl : p.Logit (precision (Game.bits I)) := hp
  have hr : q.Logit (precision (triple I)) := hq
  rw [bit_precision] at hl
  rw [triple_precision] at hr
  have h₁ : S.UnitObservation 1 :=
    ⟨Game.bits I, gb, p, i, true, false, hp, p.draw_bits i, hl i⟩
  have h₂ : S.UnitObservation 2 :=
    ⟨triple I, gt, q, i, (2 : Fin 3), (0 : Fin 3), hq, triple_draw q i, hr i⟩
  obtain ⟨he, hv⟩ := Correspondence.conflicting_units h₁ h₂ (by linarith)
  have A : S.Anonymous := anonymous D
  have M : S.StrictPayoffMonotone := strict D
  exact ⟨S, A, repeats D, M.weak, M, M.lottery, ties D,
    fun B => he (S.expectedRestriction A B M.weak), he, hv⟩

theorem symmetric_failure (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Failure (symmetricDomain I) :=
  failure _ (Game.bits_symmetric I) (triple_symmetric I)

theorem zeroSum_failure (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Failure (zeroSumDomain I) :=
  failure _ (Game.bits_zeroSum I) (triple_zeroSum I)

theorem intersection_failure (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    Failure ((symmetricDomain I).inter (zeroSumDomain I)) :=
  failure _ ⟨Game.bits_symmetric I, Game.bits_zeroSum I⟩
    ⟨triple_symmetric I, triple_zeroSum I⟩

end CopyExample
end
end FE073



namespace FE073
noncomputable section
open MeasureTheory
open Correspondence

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Feasibility of the full equilibrium families, with all selections
retained and with parameters fixed across the domain. -/
structure FeasibleFamilies (D : Domain I) : Prop where
  nash : (nashFamily D).Anonymous ∧ (nashFamily D).Brackets ∧
    (nashFamily D).PayoffMonotone
  logit : ∀ β : ℝ, 0 ≤ β → (logitFamily D β).Anonymous ∧
    (logitFamily D β).Brackets ∧ (logitFamily D β).PayoffMonotone
  riskBest : ∀ (μ : Measure EReal) [IsProbabilityMeasure μ]
    (hn : Lottery.NoEndpoints μ), (valueBestFamily D μ hn).Anonymous ∧
      (valueBestFamily D μ hn).Brackets ∧ (valueBestFamily D μ hn).LotteryMonotone
  riskLogit : ∀ (μ : Measure EReal) [IsProbabilityMeasure μ] (β : ℝ),
    0 ≤ β → (valueLogitFamily D μ β).Anonymous ∧
      (valueLogitFamily D μ β).Brackets ∧ (valueLogitFamily D μ β).LotteryMonotone
  strictLogit : ∀ β : ℝ, 0 < β → (logitFamily D β).StrictPayoffMonotone
  strictRiskLogit : ∀ (μ : Measure EReal) [IsProbabilityMeasure μ],
    Lottery.HasFiniteMass μ → ∀ β : ℝ, 0 < β →
      (valueLogitFamily D μ β).StrictLotteryMonotone

theorem feasibleFamilies (D : Domain I) : FeasibleFamilies D where
  nash := nashFamily_valid D
  logit := logitFamily_valid D
  riskBest := valueBestFamily_valid D
  riskLogit := valueLogitFamily_valid D
  strictLogit := logitFamily_strict D
  strictRiskLogit := valueLogitFamily_strict D

/-- Main classifications and the consequences of changing the comparison,
player symmetry, or product requirement. The two equivalences quantify
over the entire correspondence, including all its asymmetric selections. -/
structure DomainConclusions (D : Domain I) : Prop where
  expected : ∀ S : Correspondence D, S.Anonymous → S.Brackets →
    (S.PayoffMonotone ↔ S.ExpectedRestriction)
  lottery : ∀ S : Correspondence D, S.Anonymous → S.Brackets →
    (S.LotteryMonotone ↔ S.LotteryRestriction)
  strictExpected : ∀ S : Correspondence D, S.Anonymous → S.Brackets →
    (S.StrictPayoffMonotone ↔ ∃ β : ℝ, 0 < β ∧
      ∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g → p.Logit β)
  strictLottery : ∀ S : Correspondence D, S.Anonymous → S.Brackets →
    (S.StrictLotteryMonotone ↔ S.StrictLotteryRestriction)
  individual : ∀ S : Correspondence D, S.Brackets → S.PayoffMonotone → ∀ i : I,
    (∀ (G : Game I) (g : D.mem G) (p : Mixed G), p ∈ S.select G g → p.NashAt i) ∨
    (∃ β : ℝ, 0 ≤ β ∧ ∀ (G : Game I) (g : D.mem G) (p : Mixed G),
      p ∈ S.select G g → p.LogitAt i β)
  feasible : FeasibleFamilies D
  withoutAnonymity : FailsWithoutAnonymity D
  personal : ∀ β : I → ℝ, (∀ i, 0 < β i) → (∃ i j, β i ≠ β j) →
    (personalFamily D β).PersonalFailure
  personalExample : ∃ β : I → ℝ, (∀ i, 0 < β i) ∧ (∃ i j, β i ≠ β j) ∧
    (personalFamily D β).PersonalFailure
  lotteryExample : LotteryExample.Separation D
  statewiseExample : StatewiseExample.Separation D
  copiesOnly : CopyExample.Failure D
  population : (sizeFamily D).Anonymous ∧ (sizeFamily D).Brackets ∧
    (sizeFamily D).PayoffMonotone ∧ (sizeFamily D).StrictPayoffMonotone ∧
    (sizeFamily D).UnitObservation (Fintype.card I : ℝ)
  differentPopulations : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nontrivial J]
    (E : Domain J), E.mem (Game.bits J) → Fintype.card I ≠ Fintype.card J →
    ∀ V : Lottery → ℝ, (∀ X : Lottery, V (X.shift 1) = V X + 1) →
      ¬ (((sizeFamily D).EvaluatedSupport V ∧ (sizeFamily E).EvaluatedSupport V) ∨
        ∃ β : ℝ, 0 ≤ β ∧ (sizeFamily D).EvaluatedLogit V β ∧
          (sizeFamily E).EvaluatedLogit V β)

/-- The calibration and separation examples are all simultaneously
symmetric and zero-sum. This gives an additional classification on the
intersection and on every closed domain containing it. -/
theorem domainConclusions [Nontrivial I] (D : Domain I)
    (inc : ∀ G : Game I, G.Symmetric → G.ZeroSum → D.mem G) :
    DomainConclusions D := by
  have gb : D.mem (Game.bits I) :=
    inc _ (Game.bits_symmetric I) (Game.bits_zeroSum I)
  have ge (m : ℝ) : D.mem (Endpoint.arena I m) :=
    inc _ (Endpoint.symmetric I m) (Endpoint.zeroSum I m)
  have gt : D.mem (StrictTest.game I) :=
    inc _ (StrictTest.symmetric I) (StrictTest.zeroSum I)
  have gl : D.mem (LotteryExample.game I) :=
    inc _ (LotteryExample.symmetric I) (LotteryExample.zeroSum I)
  have gs : D.mem (StatewiseExample.game I) :=
    inc _ (StatewiseExample.symmetric I) (StatewiseExample.zeroSum I)
  have gc : D.mem (CopyExample.triple I) :=
    inc _ (CopyExample.triple_symmetric I) (CopyExample.triple_zeroSum I)
  exact {
    expected := fun S => S.expected_iff
    lottery := fun S => S.lottery_iff gb ge
    strictExpected := fun S => S.strict_expected_iff gb
    strictLottery := fun S => S.strict_lottery_iff gb gt
    individual := fun S => S.playerRestriction
    feasible := feasibleFamilies D
    withoutAnonymity := fails_of_bits D gb
    personal := personal_failure D gb
    personalExample := exists_personal_failure D gb
    lotteryExample := LotteryExample.separation D gl
    statewiseExample := StatewiseExample.separation D gs
    copiesOnly := CopyExample.failure D gb gc
    population := size_valid D gb
    differentPopulations := by
      intro J fj dj nj E hE hne V hs
      exact different_sizes D E gb hE hne V hs }

/-- Identical-law ties rule out support maximization as the only global
restriction. The remaining finite precision may be zero. -/
structure TieConclusions (D : Domain I) : Prop where
  obstruction : TieObstruction D
  expected : ∀ S : Correspondence D, S.Anonymous → S.Brackets →
    ((S.PayoffMonotone ∧ S.LawTies) ↔
      ∃ β : ℝ, 0 ≤ β ∧ ∀ (G : Game I) (g : D.mem G) (p : Mixed G),
        p ∈ S.select G g → p.Logit β)
  lottery : ∀ S : Correspondence D, S.Anonymous → S.Brackets →
    ((S.LotteryMonotone ∧ S.LawTies) ↔
      ∃ (μ : Measure EReal) (β : ℝ), IsProbabilityMeasure μ ∧ 0 ≤ β ∧
        S.EvaluatedLogit (Lottery.value μ) β)

theorem tieConclusions [Nontrivial I] (D : Domain I) (h : TieObstruction D)
    (gb : D.mem (Game.bits I)) (ge : ∀ m : ℝ, D.mem (Endpoint.arena I m)) :
    TieConclusions D where
  obstruction := h
  expected := fun S => S.expected_ties_iff h
  lottery := fun S => S.lottery_ties_iff h gb ge

/-- Each full family contains a profile with identical strategies in
every symmetric game. The general classification does not require this. -/
structure IdenticalSelections (I : Type) [Fintype I] [DecidableEq I] : Prop where
  nash : (nashFamily (symmetricDomain I)).AdmitsIdentical
  logit : ∀ β : ℝ, (logitFamily (symmetricDomain I) β).AdmitsIdentical
  riskBest : ∀ (μ : Measure EReal) [IsProbabilityMeasure μ]
    (hn : Lottery.NoEndpoints μ),
    (valueBestFamily (symmetricDomain I) μ hn).AdmitsIdentical
  riskLogit : ∀ (μ : Measure EReal) [IsProbabilityMeasure μ] (β : ℝ),
    (valueLogitFamily (symmetricDomain I) μ β).AdmitsIdentical

theorem identicalSelections (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    IdenticalSelections I where
  nash := nashFamily_identical I
  logit := logitFamily_identical I
  riskBest := valueBestFamily_identical I
  riskLogit := valueLogitFamily_identical I

/-- The deterministic one-player boundary and the zero-payoff exception. -/
def SinglePlayerConclusions : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] [Subsingleton J],
    (∀ (D : Domain J) (S : Correspondence D), S.Brackets →
      (S.PayoffMonotone ↔ S.ExpectedRestriction) ∧
      (S.LotteryMonotone ↔ S.ExpectedRestriction)) ∧
    (∀ (S : Correspondence (zeroSumDomain J)) (G : Game J)
      (g : (zeroSumDomain J).mem G) (p : Mixed G), p ∈ S.select G g → p.Nash)

theorem singlePlayerConclusions : SinglePlayerConclusions := by
  intro J fj dj nj sj
  exact ⟨fun _ S => S.single_restriction, fun S => S.single_zeroSum⟩

end
end FE073

open FE073

/-- FE-073. The two restricted domains are considered separately, for
every fixed finite population with at least two players. Expected payoff
and first-order stochastic dominance give their respective common-parameter
classifications. Without player anonymity both common-parameter claims
fail. The intersection, tie conventions, examples, feasibility, and
population qualifications are included in the conclusion. -/
theorem resolution (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    DomainConclusions (symmetricDomain I) ∧
    DomainConclusions (zeroSumDomain I) ∧
    DomainConclusions ((symmetricDomain I).inter (zeroSumDomain I)) ∧
    TieConclusions (symmetricDomain I) ∧
    TieConclusions (zeroSumDomain I) ∧
    IdenticalSelections I ∧ SinglePlayerConclusions := by
  refine ⟨domainConclusions _ (fun _ hs _ => hs),
    domainConclusions _ (fun _ _ hz => hz),
    domainConclusions _ (fun _ hs hz => ⟨hs, hz⟩),
    tieConclusions _ (Correspondence.symmetric_tieObstruction I)
      (Game.bits_symmetric I) (Endpoint.symmetric I),
    tieConclusions _ (Correspondence.zeroSum_tieObstruction I)
      (Game.bits_zeroSum I) (Endpoint.zeroSum I),
    identicalSelections I, singlePlayerConclusions⟩

#print axioms resolution
