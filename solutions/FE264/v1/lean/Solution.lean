
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace Persuasion

/-! Stage n is calendar date n + 1. A finite horizon stores the number
of transitions after date 1, so every positive finite horizon is included. -/
inductive Horizon where
  | finite (steps : ℕ)
  | infinite

def Horizon.allows : Horizon → ℕ → Prop
  | .finite steps, n => n ≤ steps
  | .infinite, _ => True

/-- Beliefs are in grid units. The adoption threshold in probability units
is L / m, with no integrality restriction on L. -/
structure Game where
  m : ℕ
  j : ℕ
  L : ℝ
  δ : ℝ
  T : Horizon
  hm : 2 ≤ m
  hj : 0 < j
  hjL : (j : ℝ) < L
  hLm : L < (m : ℝ)
  hd : 0 < δ
  hd1 : δ < 1

/-- The whole observed history, with the earlier indices in reverse order. -/
structure Hist where
  i : ℕ
  past : List ℕ
  deriving DecidableEq

def root (j : ℕ) : Hist := ⟨j, []⟩

def Hist.next (x : Hist) (k : ℕ) : Hist := ⟨k, x.i :: x.past⟩

def idx (x : Hist) : ℝ := x.i

/-- One conditional expectation for the nearest-neighbor walk. Both
endpoints are absorbing, and the history grows even after absorption. -/
def step (m : ℕ) (f : Hist → ℝ) (x : Hist) : ℝ :=
  if 0 < x.i ∧ x.i < m then
    (f (x.next (x.i - 1)) + f (x.next (x.i + 1))) / 2
  else f (x.next x.i)

theorem step_idx (m : ℕ) (x : Hist) : step m idx x = idx x := by
  unfold step
  split
  · rename_i h
    have hx : 1 ≤ x.i := h.1
    simp only [idx, Hist.next, Nat.cast_sub hx, Nat.cast_add, Nat.cast_one]
    ring
  · rfl

theorem step_nonneg (m : ℕ) {f : Hist → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Hist) :
    0 ≤ step m f x := by
  unfold step
  split
  · exact div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)
  · exact hf _

theorem step_add (m : ℕ) (f g : Hist → ℝ) (x : Hist) :
    step m (fun y => f y + g y) x = step m f x + step m g x := by
  unfold step
  split <;> ring

/-- A behavioral stopping rule gives the conditional probability of stopping
at each history given silence so far. Independent private coins implement
these probabilities. Only survivors enter the next stage. -/
abbrev Rule := ℕ → Hist → ℝ

def IsCoin (q : Hist → ℝ) : Prop := ∀ x, 0 ≤ q x ∧ q x ≤ 1

namespace Game

def prior (G : Game) : ℝ := (G.j : ℝ) / G.m

def threshold (G : Game) : ℝ := G.L / G.m

/-- Unconditional integral of f on the histories still active just before
this stage's decision. This recursion also defines the law for infinite T
through all its finite prefixes. -/
def active (G : Game) (σ : Rule) : ℕ → (Hist → ℝ) → ℝ
  | 0, f => f (root G.j)
  | n + 1, f => active G σ n (fun x => (1 - σ n x) * step G.m f x)

def mass (G : Game) (σ : Rule) (n : ℕ) : ℝ := G.active σ n (σ n)

/-- Pool all recommendations at this date into one public event. The
cross-multiplied mean condition includes null events. -/
def accepts (G : Game) (σ : Rule) (n : ℕ) (q : Hist → ℝ) : Prop :=
  G.L * G.active σ n q ≤ G.active σ n (fun x => idx x * q x)

structure Feasible (G : Game) (σ : Rule) : Prop where
  coin : ∀ n, IsCoin (σ n)
  closed : ∀ n, ¬ G.T.allows n → ∀ x, σ n x = 0
  mean : ∀ n, G.accepts σ n (σ n)

def live (G : Game) (σ : Rule) (n : ℕ) (x : Hist) : Prop :=
  0 < G.active σ n (fun y => if y = x then 1 else 0)

/-- Maximal feasible mass, high beliefs first, uniform splitting within
an occupied atom. The comparison coin can depend on the full history. -/
structure Greedy (G : Game) (σ : Rule) : Prop where
  feasible : G.Feasible σ
  maximal : ∀ n, G.T.allows n → ∀ q, IsCoin q → G.accepts σ n q →
    G.active σ n q ≤ G.mass σ n
  uniform : ∀ n x y, G.live σ n x → G.live σ n y → x.i = y.i → σ n x = σ n y
  priority : ∀ n x y, G.live σ n x → G.live σ n y → x.i < y.i →
    0 < σ n x → σ n y = 1

def payoff (G : Game) (σ : Rule) : ℝ :=
  ∑' n : ℕ, G.δ ^ (n + 1) * G.mass σ n

def Optimal (G : Game) (σ : Rule) : Prop :=
  G.Feasible σ ∧ ∀ τ : Rule, G.Feasible τ → G.payoff τ ≤ G.payoff σ

theorem active_nonneg (G : Game) {σ : Rule} (hc : ∀ n, IsCoin (σ n))
    (n : ℕ) {f : Hist → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ G.active σ n f := by
  induction n generalizing f with
  | zero => exact hf (root G.j)
  | succ n ih =>
    rw [active]
    apply ih
    intro x
    exact mul_nonneg (sub_nonneg.mpr (hc n x).2) (step_nonneg G.m hf x)

theorem mass_nonneg {G : Game} {σ : Rule} (hσ : G.Feasible σ) (n : ℕ) :
    0 ≤ G.mass σ n :=
  G.active_nonneg hσ.coin n (fun x => (hσ.coin n x).1)

theorem active_add (G : Game) (σ : Rule) (n : ℕ) (f g : Hist → ℝ) :
    G.active σ n (fun x => f x + g x) = G.active σ n f + G.active σ n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [active, step_add, mul_add]
    exact ih (fun x => (1 - σ n x) * step G.m f x)
      (fun x => (1 - σ n x) * step G.m g x)

theorem moment_step (G : Game) (σ : Rule) (n : ℕ) :
    G.active σ n (fun x => idx x * σ n x) + G.active σ (n + 1) idx =
      G.active σ n idx := by
  simp only [active, step_idx]
  rw [← active_add]
  apply congrArg (G.active σ n)
  funext x
  ring

/-- Exact accounting of stopped and surviving belief, for any prefix. -/
theorem stopped_moment (G : Game) (σ : Rule) (N : ℕ) :
    (∑ n ∈ Finset.range N, G.active σ n (fun x => idx x * σ n x)) +
      G.active σ N idx = (G.j : ℝ) := by
  induction N with
  | zero => simp [active, idx, root]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, moment_step]
    exact ih

/-- This bound holds for all feasible history-dependent rules, including
all prefixes of an infinite-horizon rule. -/
theorem stopped_mass_bound {G : Game} {σ : Rule} (hσ : G.Feasible σ) (N : ℕ) :
    G.L * (∑ n ∈ Finset.range N, G.mass σ n) ≤ (G.j : ℝ) := by
  calc
    G.L * (∑ n ∈ Finset.range N, G.mass σ n) ≤
        ∑ n ∈ Finset.range N, G.active σ n (fun x => idx x * σ n x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => hσ.mean n
    _ ≤ (G.j : ℝ) := by
      have hr : 0 ≤ G.active σ N idx :=
        G.active_nonneg hσ.coin N (fun x => by unfold idx; positivity)
      exact (le_add_of_nonneg_right hr).trans_eq (G.stopped_moment σ N)

theorem no_initial_stop {G : Game} {σ : Rule} (hσ : G.Feasible σ) :
    σ 0 (root G.j) = 0 := by
  have h := hσ.mean 0
  change G.L * σ 0 (root G.j) ≤ (G.j : ℝ) * σ 0 (root G.j) at h
  refine le_antisymm ?_ (hσ.coin 0 (root G.j)).1
  apply le_of_not_gt
  intro hp
  exact (not_le_of_gt (mul_lt_mul_of_pos_right G.hjL hp)) h

def lowHist : Hist := ⟨1, [2]⟩

def highHist : Hist := ⟨3, [2]⟩

theorem date_two_start {G : Game} {σ : Rule} (h0 : σ 0 (root G.j) = 0)
    (hj : G.j = 2) (hm : 3 ≤ G.m) (f : Hist → ℝ) :
    G.active σ 1 f = (f lowHist + f highHist) / 2 := by
  change (1 - σ 0 (root G.j)) * step G.m f (root G.j) = _
  rw [h0, sub_zero, one_mul]
  have h : 0 < (root G.j).i ∧ (root G.j).i < G.m := by
    change 0 < G.j ∧ G.j < G.m
    omega
  unfold step
  rw [ite_eq_left h, hj]
  rfl

theorem date_two_active {G : Game} {σ : Rule} (hσ : G.Feasible σ)
    (hj : G.j = 2) (hm : 3 ≤ G.m) (f : Hist → ℝ) :
    G.active σ 1 f = (f lowHist + f highHist) / 2 :=
  date_two_start (no_initial_stop hσ) hj hm f

/-- At date 2 the exact persuasion constraint reduces to a bound on
current mass in terms of the probability of taking the upper branch. -/
theorem date_two_accepts {G : Game} {σ : Rule} (hσ : G.Feasible σ)
    (hj : G.j = 2) (hm : 3 ≤ G.m) {a : ℝ} (hL : G.L = 2 + a)
    (q : Hist → ℝ) :
    G.accepts σ 1 q ↔ (1 + a) * G.active σ 1 q ≤ q highHist := by
  unfold accepts
  simp only [date_two_active hσ hj hm, hL]
  norm_num [idx, lowHist, highHist]
  constructor <;> intro h <;> linarith

theorem date_two_bound {G : Game} {σ : Rule} (hσ : G.Feasible σ)
    (hj : G.j = 2) (hm : 3 ≤ G.m) {a : ℝ} (hL : G.L = 2 + a) :
    (1 + a) * G.mass σ 1 ≤ 1 := by
  exact ((date_two_accepts hσ hj hm hL (σ 1)).mp (hσ.mean 1)).trans
    (hσ.coin 1 highHist).2

end Game

/-- The universal assertion in the question. -/
def UniversalGreedyOptimality : Prop :=
  ∀ (G : Game) (σ : Rule), G.Greedy σ → G.Optimal σ

end Persuasion

end


noncomputable section

namespace Persuasion

theorem Horizon.allows_mono {T : Horizon} {n k : ℕ} (h : T.allows k)
    (e : n ≤ k) : T.allows n := by
  cases T with
  | finite steps =>
    change k ≤ steps at h
    exact le_trans e h
  | infinite => exact True.intro

namespace Game

theorem active_zero (G : Game) (σ : Rule) (n : ℕ) :
    G.active σ n (fun _ => 0) = 0 := by
  have h := G.active_add σ n (fun _ => 0) (fun _ => 0)
  simp only [add_zero] at h
  linarith only [h]

theorem active_sub (G : Game) (σ : Rule) (n : ℕ) (f g : Hist → ℝ) :
    G.active σ n (fun x => f x - g x) = G.active σ n f - G.active σ n g := by
  rw [eq_sub_iff_add_eq, ← active_add]
  apply congrArg (G.active σ n)
  funext x
  ring

theorem active_scale (G : Game) (σ : Rule) (n : ℕ) (c : ℝ) (f : Hist → ℝ) :
    G.active σ n (fun x => c * f x) = c * G.active σ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [active, active, ← ih]
    apply congrArg (G.active σ n)
    funext x
    unfold step
    split <;> ring

theorem accepts_weight (G : Game) (σ : Rule) (n : ℕ) (q : Hist → ℝ) :
    G.accepts σ n q ↔
      G.active σ n (fun x => G.L * q x - idx x * q x) ≤ 0 := by
  unfold accepts
  rw [active_sub, active_scale, sub_nonpos]

/-- A linear upper bound on the accepted mass at a single stage. -/
theorem maximal_from_test {G : Game} {σ : Rule} {n : ℕ} {q : Hist → ℝ}
    (hac : G.accepts σ n q) {b : ℝ} (hb : b < G.L)
    (htest : G.active σ n (fun x => idx x * q x - b * q x -
      (G.L - b) * σ n x) ≤ 0) : G.active σ n q ≤ G.mass σ n := by
  rw [active_sub, active_sub, active_scale, active_scale] at htest
  unfold accepts at hac
  unfold mass
  apply le_of_not_gt
  intro hgt
  have hstrict := mul_lt_mul_of_pos_left hgt (sub_pos.mpr hb)
  linarith only [hac, htest, hstrict]

theorem date_three_start {G : Game} {σ : Rule} (h0 : σ 0 (root G.j) = 0)
    (hj : G.j = 2) (hm : 3 ≤ G.m) (f : Hist → ℝ) :
    G.active σ 2 f = ((1 - σ 1 lowHist) * step G.m f lowHist +
      (1 - σ 1 highHist) * step G.m f highHist) / 2 :=
  date_two_start h0 hj hm (fun x => (1 - σ 1 x) * step G.m f x)

theorem low_step_moment (m : ℕ) {q : Hist → ℝ} (hq : IsCoin q) :
    step m (fun x => idx x * q x) lowHist ≤ 2 * step m q lowHist := by
  have hd := (hq (lowHist.next (lowHist.i - 1))).1
  have hs := (hq (lowHist.next lowHist.i)).1
  unfold step
  split <;> norm_num [idx, Hist.next, lowHist] at hd hs ⊢ <;>
    linarith only [hd, hs]

/-- The upper branch can supply at most one unit of excess above 2.
This includes the absorbing upper endpoint when m = 3. -/
theorem high_step_moment (m : ℕ) {q : Hist → ℝ} (hq : IsCoin q) :
    step m (fun x => idx x * q x) highHist ≤ 2 * step m q highHist + 1 := by
  have hu := (hq (highHist.next (highHist.i + 1))).2
  have hs := (hq (highHist.next highHist.i)).2
  unfold step
  split <;> norm_num [idx, Hist.next, highHist] at hu hs ⊢ <;>
    linarith only [hu, hs]

/-- The joint constraint on the two earliest possible recommendation dates
allows arbitrary dependence of the stopping coins on the observed history. -/
theorem joint_bound {G : Game} {σ : Rule} (hσ : G.Feasible σ)
    (hj : G.j = 2) (hm : 3 ≤ G.m) {a : ℝ} (hL : G.L = 2 + a) :
    (1 + a) * G.mass σ 1 + 2 * a * G.mass σ 2 ≤ 1 := by
  have hfirst : (1 + a) * G.mass σ 1 ≤ σ 1 highHist :=
    (date_two_accepts hσ hj hm hL (σ 1)).mp (hσ.mean 1)
  have hsecond : 2 * a * G.mass σ 2 ≤ 1 - σ 1 highHist := by
    have hac := hσ.mean 2
    unfold accepts at hac
    rw [hL] at hac
    unfold mass
    simp only [date_three_start (no_initial_stop hσ) hj hm] at hac ⊢
    have hl := mul_le_mul_of_nonneg_left (low_step_moment G.m (hσ.coin 2))
      (sub_nonneg.mpr (hσ.coin 1 lowHist).2)
    have hu := mul_le_mul_of_nonneg_left (high_step_moment G.m (hσ.coin 2))
      (sub_nonneg.mpr (hσ.coin 1 highHist).2)
    linarith only [hac, hl, hu]
  linarith only [hfirst, hsecond]

theorem mass_le_one {G : Game} {σ : Rule} (hσ : G.Feasible σ) (n : ℕ) :
    G.mass σ n ≤ 1 := by
  have h := stopped_mass_bound hσ (n + 1)
  rw [Finset.sum_range_succ] at h
  have hL : 0 < G.L := lt_of_le_of_lt (Nat.cast_nonneg _) G.hjL
  have hs : 0 ≤ ∑ i ∈ Finset.range n, G.mass σ i :=
    Finset.sum_nonneg fun i _ => mass_nonneg hσ i
  apply le_of_not_gt
  intro hgt
  have hk := mul_lt_mul_of_pos_left hgt hL
  have hx := mul_nonneg hL.le hs
  linarith only [hk, hx, h, G.hjL]

theorem discounted_summable {G : Game} {σ : Rule} (hσ : G.Feasible σ) :
    Summable (fun n : ℕ => G.δ ^ (n + 1) * G.mass σ n) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg G.hd.le _) (mass_nonneg hσ n))
    ?_ (summable_geometric_of_lt_one G.hd.le G.hd1)
  intro n
  calc
    _ ≤ G.δ ^ (n + 1) :=
      mul_le_of_le_one_right (pow_nonneg G.hd.le _) (mass_le_one hσ n)
    _ ≤ G.δ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg G.hd.le _) G.hd1.le

theorem prefix_budget {G : Game} {σ : Rule} (hσ : G.Feasible σ)
    {B : ℝ} (hB : G.L * B = (G.j : ℝ)) (N : ℕ) :
    (∑ n ∈ Finset.range N, G.mass σ n) ≤ B := by
  have hL : 0 < G.L := lt_of_le_of_lt (Nat.cast_nonneg _) G.hjL
  have h := stopped_mass_bound hσ N
  rw [← hB] at h
  apply le_of_not_gt
  intro hgt
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hgt hL)) h

/-- Credit all recommendations after date 3 at the discount of date 4. -/
theorem prefix_payoff {G : Game} {σ : Rule} (hσ : G.Feasible σ) (k : ℕ) :
    (∑ n ∈ Finset.range (k + 3), G.δ ^ (n + 1) * G.mass σ n) ≤
      G.δ ^ 2 * G.mass σ 1 + G.δ ^ 3 * G.mass σ 2 +
      G.δ ^ 4 * ((∑ n ∈ Finset.range (k + 3), G.mass σ n) -
        G.mass σ 1 - G.mass σ 2) := by
  induction k with
  | zero =>
    have hz : G.mass σ 0 = 0 := no_initial_stop hσ
    norm_num [Finset.sum_range_succ, hz]
  | succ k ih =>
    rw [show k.succ + 3 = k + 3 + 1 by omega]
    rw [Finset.sum_range_succ (fun n => G.δ ^ (n + 1) * G.mass σ n) (k + 3),
      Finset.sum_range_succ (G.mass σ) (k + 3)]
    have hp : G.δ ^ (k + 3 + 1) ≤ G.δ ^ 4 :=
      pow_le_pow_of_le_one G.hd.le G.hd1.le (by omega)
    have hm := mul_le_mul_of_nonneg_right hp (mass_nonneg hσ (k + 3))
    linarith only [ih, hm]

theorem payoff_upper {G : Game} {σ : Rule} (hσ : G.Feasible σ)
    {B : ℝ} (hB : G.L * B = (G.j : ℝ)) :
    G.payoff σ ≤ G.δ ^ 2 * G.mass σ 1 + G.δ ^ 3 * G.mass σ 2 +
      G.δ ^ 4 * (B - G.mass σ 1 - G.mass σ 2) := by
  unfold payoff
  refine le_of_tendsto (discounted_summable hσ).hasSum.tendsto_sum_nat ?_
  refine (Filter.eventually_ge_atTop (3 : ℕ)).mono ?_
  intro n hn
  have hp := prefix_payoff hσ (n - 3)
  rw [Nat.sub_add_cancel hn] at hp
  have hb := mul_le_mul_of_nonneg_left (prefix_budget hσ hB n) (pow_nonneg G.hd.le 4)
  linarith only [hp, hb]

/-- A range of counterexamples. The threshold is measured in grid units.
The horizon condition means that date 3 exists. -/
structure Window (G : Game) (a : ℝ) : Prop where
  hj : G.j = 2
  hm : 3 ≤ G.m
  ht : G.T.allows 2
  hL : G.L = 2 + a
  ha : 0 < a
  gain : (2 + G.δ) * a < G.δ

def rate (a : ℝ) : ℝ := (1 - a) / (1 + a)

def qStar (a : ℝ) : ℝ := a / ((1 - a) * (2 + a))

def pStar (a : ℝ) : ℝ := 1 - (2 - a) * qStar a

/-- Date 2 retains mass a qStar on the upper branch and
2(1-a) qStar on the lower branch. -/
def splitAtTwo (a : ℝ) (x : Hist) : ℝ :=
  if x.i = 3 then 1 - 2 * a * qStar a else 1 - 4 * (1 - a) * qStar a

def stopPositive (x : Hist) : ℝ := if x.i = 0 then 0 else 1

def deviation (a : ℝ) : Rule := fun n x =>
  if n = 1 then splitAtTwo a x else if n = 2 then stopPositive x else 0

theorem deviation_silent (a : ℝ) (n : ℕ) (hn : 3 ≤ n) (x : Hist) :
    deviation a n x = 0 := by
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [deviation, h1, h2]

namespace Window

variable {G : Game} {a : ℝ}

theorem small (h : G.Window a) : 3 * a < 1 := by
  apply lt_of_not_ge
  intro hbad
  have hm := mul_le_mul_of_nonneg_left hbad
    (show 0 ≤ 2 + G.δ by linarith only [G.hd])
  linarith only [hm, h.gain, G.hd1]

theorem oneMinus (h : G.Window a) : 0 < 1 - a := by
  linarith only [h.small]

theorem rateBounds (h : G.Window a) : 0 ≤ rate a ∧ rate a ≤ 1 := by
  have h1 : 0 < 1 + a := by linarith only [h.ha]
  unfold rate
  exact ⟨div_nonneg h.oneMinus.le h1.le,
    (div_le_iff₀ h1).mpr (by linarith only [h.ha])⟩

theorem rateEq (h : G.Window a) : (1 + a) * rate a = 1 - a := by
  have h1 : 0 < 1 + a := by linarith only [h.ha]
  rw [mul_comm]
  exact div_mul_cancel₀ _ h1.ne'

theorem qEq (h : G.Window a) : (1 - a) * (2 + a) * qStar a = a := by
  have hd : 0 < (1 - a) * (2 + a) :=
    mul_pos h.oneMinus (by linarith only [h.ha])
  rw [mul_comm]
  exact div_mul_cancel₀ _ hd.ne'

theorem qBounds (h : G.Window a) : 0 < qStar a ∧ 4 * qStar a < 1 := by
  have hd : 4 < 3 * ((1 - a) * (2 + a)) := by
    linarith only [mul_pos h.ha h.oneMinus, h.small]
  have hp : 0 < qStar a := by
    unfold qStar
    exact div_pos h.ha (by linarith only [hd])
  have hk := mul_lt_mul_of_pos_right hd hp
  exact ⟨hp, by linarith only [hk, h.qEq, h.small]⟩

theorem tight (h : G.Window a) : (1 + a) * pStar a + 2 * a * qStar a = 1 := by
  unfold pStar
  linarith only [h.qEq]

theorem budget (h : G.Window a) : G.L * (pStar a + qStar a) = (G.j : ℝ) := by
  rw [h.hL, h.hj]
  unfold pStar
  norm_num
  linarith only [h.qEq]

theorem splitCoin (h : G.Window a) : IsCoin (splitAtTwo a) := by
  have hp := mul_pos h.ha h.qBounds.1
  have hm := mul_pos h.oneMinus h.qBounds.1
  have hb := h.qBounds.2
  intro x
  unfold splitAtTwo
  split <;> constructor <;> linarith only [hp, hm, hb]

theorem atTwo (h : G.Window a) (f : Hist → ℝ) :
    G.active (deviation a) 1 f = (f lowHist + f highHist) / 2 :=
  date_two_start (G := G) (σ := deviation a) (by simp [deviation]) h.hj h.hm f

theorem atThree (h : G.Window a) (f : Hist → ℝ) :
    G.active (deviation a) 2 f =
      ((1 - splitAtTwo a lowHist) * step G.m f lowHist +
       (1 - splitAtTwo a highHist) * step G.m f highHist) / 2 :=
  h.atTwo (fun x => (1 - splitAtTwo a x) * step G.m f x)

theorem massTwo (h : G.Window a) : G.mass (deviation a) 1 = pStar a := by
  unfold mass
  rw [h.atTwo]
  norm_num [deviation, splitAtTwo, lowHist, highHist, pStar]
  ring

theorem meanTwo (h : G.Window a) :
    G.active (deviation a) 1 (fun x => idx x * deviation a 1 x) = G.L * pStar a := by
  rw [h.atTwo, h.hL]
  norm_num [deviation, splitAtTwo, lowHist, highHist, idx, pStar]
  linarith only [h.qEq]

theorem massThree (h : G.Window a) : G.mass (deviation a) 2 = qStar a := by
  have hm := h.hm
  have hsmall : 1 < G.m := by omega
  have hl : step G.m stopPositive lowHist = 1 / 2 := by
    norm_num [step, lowHist, Hist.next, stopPositive, hsmall]
  have hu : step G.m stopPositive highHist = 1 := by
    unfold step
    split <;> norm_num [highHist, Hist.next, stopPositive]
  change G.active (deviation a) 2 stopPositive = qStar a
  rw [h.atThree, hl, hu]
  norm_num [splitAtTwo, lowHist, highHist]
  ring

theorem meanThree (h : G.Window a) :
    G.active (deviation a) 2 (fun x => idx x * deviation a 2 x) = G.L * qStar a := by
  have he : (fun x => idx x * deviation a 2 x) = idx := by
    funext x
    by_cases hx : x.i = 0 <;> simp [deviation, stopPositive, idx, hx]
  rw [he, h.atThree, step_idx, step_idx, h.hL]
  norm_num [splitAtTwo, lowHist, highHist, idx]
  ring

theorem feasible (h : G.Window a) : G.Feasible (deviation a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    unfold deviation
    split
    · exact h.splitCoin x
    · split
      · unfold stopPositive
        split <;> norm_num
      · norm_num
  · intro n hn x
    have h1 : n ≠ 1 := by
      intro e
      subst n
      exact hn (Horizon.allows_mono h.ht (by norm_num))
    have h2 : n ≠ 2 := by
      intro e
      subst n
      exact hn h.ht
    simp [deviation, h1, h2]
  · intro n
    by_cases h1 : n = 1
    · subst n
      exact le_of_eq ((congrArg (fun z => G.L * z) h.massTwo).trans h.meanTwo.symm)
    · by_cases h2 : n = 2
      · subst n
        exact le_of_eq ((congrArg (fun z => G.L * z) h.massThree).trans h.meanThree.symm)
      · rw [accepts_weight]
        simp [deviation, h1, h2, active_zero]

theorem value (h : G.Window a) :
    G.payoff (deviation a) = G.δ ^ 2 * pStar a + G.δ ^ 3 * qStar a := by
  have ht : ∀ n : ℕ, n ∉ Finset.range 3 →
      G.δ ^ (n + 1) * G.mass (deviation a) n = 0 := by
    intro n hn
    have hge : 3 ≤ n := le_of_not_gt (fun hl => hn (Finset.mem_range.mpr hl))
    have he : deviation a n = fun _ => 0 := funext (deviation_silent a n hge)
    unfold mass
    rw [he, active_zero, mul_zero]
  have hz : G.mass (deviation a) 0 = 0 := no_initial_stop h.feasible
  unfold payoff
  rw [tsum_eq_sum ht]
  norm_num [Finset.sum_range_succ, hz, h.massTwo, h.massThree]

theorem coefficient_pos (h : G.Window a) :
    0 < G.δ ^ 2 * (1 - G.δ) * (G.δ - (2 + G.δ) * a) :=
  mul_pos (mul_pos (pow_pos G.hd 2) (sub_pos.mpr G.hd1)) (sub_pos.mpr h.gain)

/-- The supporting inequality compares the alternative with every feasible
rule. It keeps a strictly positive coefficient on unused early mass. -/
theorem value_gap (h : G.Window a) {σ : Rule} (hσ : G.Feasible σ) :
    G.δ ^ 2 * (1 - G.δ) * (G.δ - (2 + G.δ) * a) *
      (pStar a + qStar a - (G.mass σ 1 + G.mass σ 2)) ≤
        (1 - a) * (G.payoff (deviation a) - G.payoff σ) := by
  have hprice := mul_le_mul_of_nonneg_left (payoff_upper hσ h.budget) h.oneMinus.le
  have hslack : 0 ≤ (1 + a) * (pStar a - G.mass σ 1) +
      2 * a * (qStar a - G.mass σ 2) := by
    linarith only [joint_bound hσ h.hj h.hm h.hL, h.tight]
  have hscaled := mul_nonneg
    (mul_nonneg (pow_nonneg G.hd.le 2) (sub_nonneg.mpr G.hd1.le)) hslack
  rw [h.value]
  linarith only [hprice, hscaled]

theorem optimal (h : G.Window a) : G.Optimal (deviation a) := by
  refine ⟨h.feasible, ?_⟩
  intro σ hσ
  have hz : G.mass σ 0 = 0 := no_initial_stop hσ
  have htotal : G.mass σ 1 + G.mass σ 2 ≤ pStar a + qStar a := by
    have ht := prefix_budget hσ h.budget 3
    simpa [Finset.sum_range_succ, hz] using ht
  have hnonneg := mul_nonneg h.coefficient_pos.le (sub_nonneg.mpr htotal)
  have hcmp := hnonneg.trans (h.value_gap hσ)
  apply le_of_not_gt
  intro hgt
  exact (not_lt_of_ge hcmp) (mul_neg_of_pos_of_neg h.oneMinus (sub_neg.mpr hgt))

end Window

/-- The greedy coin on a date with paired arrivals at indices 1 and 3. -/
def topCoin (r : ℝ) (x : Hist) : ℝ :=
  if x.i = 0 then 0 else if x.i = 1 then r else 1

theorem topCoin_valid {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) : IsCoin (topCoin r) := by
  intro x
  unfold topCoin
  split
  · norm_num
  · split
    · exact hr
    · norm_num

/-- Greedy stops on even calendar dates only in this family. -/
def front (T : Horizon) (r : ℝ) : Rule := by
  classical
  exact fun n x => if T.allows n ∧ n % 2 = 1 then topCoin r x else 0

/-- Integral forms of the two alternating support properties. The second
one records equal total arrivals at 1 and 3 without identifying histories. -/
def QuietStage (G : Game) (σ : Rule) (n : ℕ) : Prop :=
  ∀ f : Hist → ℝ, (∀ x : Hist, x.i = 0 ∨ x.i = 2 → f x ≤ 0) →
    G.active σ n f ≤ 0

def PairedStage (G : Game) (σ : Rule) (n : ℕ) : Prop :=
  ∀ f : Hist → ℝ, (∀ x : Hist, x.i = 0 → f x ≤ 0) →
    (∀ x y : Hist, x.i = 1 → y.i = 3 → f x + f y ≤ 0) →
    G.active σ n f ≤ 0

namespace Window

variable {G : Game} {a : ℝ}

theorem stages (h : G.Window a) (n : ℕ) (ht : G.T.allows n) :
    (n % 2 = 0 → G.QuietStage (front G.T (rate a)) n) ∧
    (n % 2 = 1 → G.PairedStage (front G.T (rate a)) n) := by
  have hm := h.hm
  have hr := h.rateBounds.2
  revert ht
  induction n with
  | zero =>
    intro _
    constructor
    · intro _ f hf
      exact hf (root G.j) (Or.inr h.hj)
    · intro ho
      omega
  | succ n ih =>
    intro ht
    have ht' : G.T.allows n := Horizon.allows_mono ht (Nat.le_succ n)
    have hprev := ih ht'
    constructor
    · intro he f hf
      have ho : n % 2 = 1 := by omega
      rw [active]
      refine hprev.2 ho _ ?_ ?_
      · intro x hx
        simpa [front, topCoin, ht', ho, step, hx] using hf (x.next 0) (Or.inl rfl)
      · intro x y hx hy
        have h1m : 1 < G.m := by omega
        have hd := hf (x.next 0) (Or.inl rfl)
        have hu := hf (x.next 2) (Or.inr rfl)
        have hs : (f (x.next 0) + f (x.next 2)) / 2 ≤ 0 := by
          linarith only [hd, hu]
        simpa [front, topCoin, ht', ho, hx, hy, step, h1m] using
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) hs)
    · intro ho f hz hp
      have he : n % 2 = 0 := by omega
      rw [active]
      refine hprev.1 he _ ?_
      intro x hx
      rcases hx with hx | hx
      · simpa [front, he, step, hx] using hz (x.next 0) rfl
      · have h2m : 2 < G.m := hm
        have hh := hp (x.next 1) (x.next 3) rfl rfl
        have hs : (f (x.next 1) + f (x.next 3)) / 2 ≤ 0 := by
          linarith only [hh]
        simpa [front, he, step, hx, h2m] using hs

/-- Explicit existence of a greedy policy, including all stages of the
infinite horizon and all comparisons against history-dependent coins. -/
theorem greedy (h : G.Window a) : G.Greedy (front G.T (rate a)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n x
    by_cases ho : G.T.allows n ∧ n % 2 = 1
    · simpa [front, ho] using topCoin_valid h.rateBounds x
    · simp [front, ho]
  · intro n hn x
    simp [front, hn]
  · intro n
    rw [accepts_weight]
    by_cases ht : G.T.allows n
    · by_cases ho : n % 2 = 1
      · refine (h.stages n ht).2 ho _ ?_ ?_
        · intro x hx
          simp [front, topCoin, ht, ho, hx]
        · intro x y hx hy
          norm_num [front, topCoin, ht, ho, idx, hx, hy, h.hL]
          linarith only [h.rateEq]
      · simp [front, ho, active_zero]
    · simp [front, ht, active_zero]
  · intro n ht q hq hac
    by_cases ho : n % 2 = 1
    · refine maximal_from_test hac (b := 1) (by linarith only [h.hL, h.ha]) ?_
      refine (h.stages n ht).2 ho _ ?_ ?_
      · intro x hx
        have hlow := (hq x).1
        norm_num [front, topCoin, ht, ho, idx, hx]
        linarith only [hlow]
      · intro x y hx hy
        have hhigh := (hq y).2
        norm_num [front, topCoin, ht, ho, idx, hx, hy, h.hL]
        linarith only [hhigh, h.rateEq]
    · have he : n % 2 = 0 := by omega
      refine maximal_from_test hac (b := 2) (by linarith only [h.hL, h.ha]) ?_
      refine (h.stages n ht).1 he _ ?_
      intro x hx
      rcases hx with hx | hx
      · have hlow := (hq x).1
        norm_num [front, ho, idx, hx]
        linarith only [hlow]
      · norm_num [front, ho, idx, hx]
  · intro n x y _ _ hxy
    simp [front, topCoin, hxy]
  · intro n x y _ _ hxy hx
    by_cases ho : G.T.allows n ∧ n % 2 = 1
    · have hx0 : x.i ≠ 0 := by
        intro he
        simp [front, ho, topCoin, he] at hx
      have hy0 : y.i ≠ 0 := by omega
      have hy1 : y.i ≠ 1 := by omega
      simp [front, ho, topCoin, hy0, hy1]
    · simp [front, ho] at hx

/-- Maximality already forces every greedy implementation to miss date 3. -/
theorem greedy_skips (h : G.Window a) {σ : Rule} (hσ : G.Greedy σ) :
    G.mass σ 2 = 0 := by
  have htop : (1 + a) * G.active σ 1 (topCoin (rate a)) = 1 := by
    rw [date_two_active hσ.feasible h.hj h.hm]
    norm_num [topCoin, lowHist, highHist]
    linarith only [h.rateEq]
  have hac : G.accepts σ 1 (topCoin (rate a)) := by
    rw [date_two_accepts hσ.feasible h.hj h.hm h.hL, htop]
    norm_num [topCoin, highHist]
  have hm := hσ.maximal 1 (Horizon.allows_mono h.ht (by norm_num))
    (topCoin (rate a)) (topCoin_valid h.rateBounds) hac
  have hfront := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 1 + a by linarith only [h.ha])
  refine le_antisymm ?_ (mass_nonneg hσ.feasible 2)
  apply le_of_not_gt
  intro hp
  have hq := mul_pos h.ha hp
  linarith only [htop, hfront, hq, joint_bound hσ.feasible h.hj h.hm h.hL]

theorem better (h : G.Window a) {σ : Rule} (hσ : G.Greedy σ) :
    G.payoff σ < G.payoff (deviation a) := by
  have hu := date_two_bound hσ.feasible h.hj h.hm h.hL
  have hgap : 0 < pStar a + qStar a - (G.mass σ 1 + G.mass σ 2) := by
    rw [h.greedy_skips hσ, add_zero]
    apply sub_pos.mpr
    apply lt_of_not_ge
    intro hbad
    have hm := mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ 1 + a by linarith only [h.ha])
    have hp := mul_pos h.oneMinus h.qBounds.1
    linarith only [hm, hp, hu, h.tight]
  have hstrict := lt_of_lt_of_le (mul_pos h.coefficient_pos hgap)
    (h.value_gap hσ.feasible)
  apply lt_of_not_ge
  intro hbad
  exact (not_le_of_gt hstrict)
    (mul_nonpos_of_nonneg_of_nonpos h.oneMinus.le (sub_nonpos.mpr hbad))

end Window

end Game

/-- For every discount and every grid with at least three steps, every
horizon containing dates 2 and 3 admits the claimed deterministic-prior
counterexample. The alternative is optimal among all feasible rules. -/
theorem counterexamples (m : ℕ) (d : ℝ) (T : Horizon)
    (hm : 3 ≤ m) (hd : 0 < d) (hd1 : d < 1) (ht : T.allows 2) :
    ∃ G : Game, G.m = m ∧ G.δ = d ∧ G.T = T ∧ G.j = 2 ∧ G.L = 2 + d / 4 ∧
      G.prior = 2 / (m : ℝ) ∧ G.threshold = (2 + d / 4) / (m : ℝ) ∧
      (∃ σ : Rule, G.Greedy σ) ∧
      ∃ τ : Rule, G.Optimal τ ∧ (∀ n, n ≠ 1 → n ≠ 2 → ∀ x, τ n x = 0) ∧
        ∀ σ : Rule, G.Greedy σ → G.payoff σ < G.payoff τ := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let G : Game :=
    { m := m
      j := 2
      L := 2 + d / 4
      δ := d
      T := T
      hm := by omega
      hj := by norm_num
      hjL := by
        norm_num
        linarith only [hd]
      hLm := by linarith only [hmR, hd1]
      hd := hd
      hd1 := hd1 }
  have hw : G.Window (d / 4) := by
    refine ⟨rfl, hm, ht, rfl, by positivity, ?_⟩
    change (2 + d) * (d / 4) < d
    linarith only [hd, mul_lt_mul_of_pos_left hd1 hd]
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, ?_, rfl,
    ⟨Game.front G.T (Game.rate (d / 4)), hw.greedy⟩,
    Game.deviation (d / 4), hw.optimal, ?_, fun _ hσ => hw.better hσ⟩
  · norm_num [Game.prior, G]
  · intro n h1 h2 x
    simp [Game.deviation, h1, h2]

end Persuasion

/-- Greedy adoption is not universally optimal under the supplied model. -/
theorem resolution : ¬ Persuasion.UniversalGreedyOptimality := by
  intro hall
  obtain ⟨G, _, _, _, _, _, _, _, ⟨σ, hσ⟩, τ, hτ, _, hbetter⟩ :=
    Persuasion.counterexamples 3 (1 / 2) .infinite
      (by norm_num) (by norm_num) (by norm_num) True.intro
  exact (not_le_of_gt (hbetter σ hσ)) ((hall G σ hσ).2 τ hτ.1)

#print axioms resolution

end

