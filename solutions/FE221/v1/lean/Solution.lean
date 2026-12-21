
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FE221

/-! Section coordinates for the proposed six-profile circuit. -/

abbrev Dir := ℝ × ℝ × ℝ

def v (d : Dir) : ℝ := d.1

def k (d : Dir) : ℝ := 2 * d.2.1

def h (d : Dir) : ℝ := d.1 + 2 * d.2.2

def p (d : Dir) : ℝ := (2 * h d - v d + k d / 2) / 3

def q (d : Dir) : ℝ := (2 * h d + 2 * v d - k d) / 3

def r (d : Dir) : ℝ := p d + k d / 2

def s (d : Dir) : ℝ := 2 * h d + k d

def coords (a b x : ℝ) : Dir := (x, x + 2 * a - 3 * b, a / 4 - x / 2)

def dilate (c : ℝ) (d : Dir) : Dir := (c * d.1, c * d.2.1, c * d.2.2)

def mix (d : Dir) : Dir :=
  (d.2.1, d.2.2, (d.1 + 5 * d.2.1 + 2 * d.2.2) / 8)

def bary (d : Dir) : ℝ := (d.1 + 6 * d.2.1 + 8 * d.2.2) / 15

def InBox (d : Dir) : Prop :=
  5 / 6 < d.1 ∧ d.1 < 7 / 6 ∧
  5 / 6 < d.2.1 ∧ d.2.1 < 7 / 6 ∧
  5 / 6 < d.2.2 ∧ d.2.2 < 7 / 6

def Admissible (d : Dir) : Prop := 0 < v d ∧ v d < k d ∧ k d < h d

theorem unit_inBox : InBox (1, 1, 1) := by
  norm_num [InBox]

theorem box_admissible {d : Dir} (hd : InBox d) : Admissible d := by
  unfold InBox at hd
  rcases hd with ⟨ha, ha', hb, hb', hc, hc'⟩
  unfold Admissible v k h
  exact ⟨by linarith, by linarith, by linarith⟩

theorem durations_pos {d : Dir} (hd : Admissible d) :
    0 < p d ∧ 0 < q d ∧ 0 < r d ∧ 0 < s d ∧ 0 < h d ∧ 0 < k d := by
  unfold Admissible at hd
  rcases hd with ⟨hv, hvk, hkh⟩
  unfold r s p q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem admissible_dilate {d : Dir} {c : ℝ} (hc : 0 < c) (hd : Admissible d) :
    Admissible (dilate c d) := by
  unfold Admissible v k h at hd
  rcases hd with ⟨ha, hb, hc'⟩
  dsimp [Admissible, v, k, h, dilate]
  refine ⟨mul_pos hc ha, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left hb hc]
  · linarith [mul_lt_mul_of_pos_left hc' hc]

theorem recover_section (a b x : ℝ) :
    2 * h (coords a b x) = a ∧
    p (coords a b x) + q (coords a b x) = b ∧
    v (coords a b x) = x := by
  refine ⟨?_, ?_, rfl⟩ <;> dsimp [coords, p, q, h, v, k] <;> ring

/-- Identities for the score gaps at the successive switching times. -/
theorem switch_identities (d : Dir) :
    2 * h d = 2 * p d + q d ∧
    v d + 2 * p d - q d = r d ∧
    q d + 2 * r d = s d ∧
    v d + p d - 7 * q d / 6 - r d / 3 = (k d - h d) / 3 ∧
    -r d + s d / 3 = (v d - k d) / 3 ∧
    (k d - h d) / 3 - s d / 3 = -h d := by
  unfold r s p q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Reading the final AZ endpoint in section coordinates gives twice the averaging map. -/
theorem return_coords (d : Dir) :
    coords (h d + 9 * k d / 2) ((v d + h d + 10 * k d) / 3) (k d) =
      dilate 2 (mix d) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    dsimp [coords, dilate, mix, v, k, h] <;> ring

theorem mix_inBox {d : Dir} (hd : InBox d) : InBox (mix d) := by
  unfold InBox at hd
  rcases hd with ⟨ha, ha', hb, hb', hc, hc'⟩
  dsimp [InBox, mix]
  refine ⟨hb, hb', hc, hc', ?_, ?_⟩ <;> linarith

theorem bary_mix (d : Dir) : bary (mix d) = bary d := by
  dsimp [bary, mix]
  ring

def Near (d : Dir) (a ε : ℝ) : Prop :=
  a - ε ≤ d.1 ∧ d.1 ≤ a + ε ∧
  a - ε ≤ d.2.1 ∧ d.2.1 ≤ a + ε ∧
  a - ε ≤ d.2.2 ∧ d.2.2 ≤ a + ε

theorem box_estimate {d : Dir} (hd : InBox d) :
    0 < bary d ∧ Near d (bary d) 1 := by
  unfold InBox at hd
  rcases hd with ⟨ha, ha', hb, hb', hc, hc'⟩
  unfold Near bary
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

theorem near_mix {d : Dir} {a ε : ℝ} (hd : Near d a ε) : Near (mix d) a ε := by
  unfold Near at hd
  rcases hd with ⟨ha, ha', hb, hb', hc, hc'⟩
  dsimp [Near, mix]
  refine ⟨hb, hb', hc, hc', ?_, ?_⟩ <;> linarith

/-- Three averaging steps contract deviations from the invariant weighted mean. -/
theorem near_mix_three {d : Dir} {a ε : ℝ} (hd : Near d a ε) (hm : bary d = a) :
    Near (mix (mix (mix d))) a ((3 / 4) * ε) := by
  unfold Near at hd
  rcases hd with ⟨ha, ha', hb, hb', hc, hc'⟩
  unfold bary at hm
  dsimp [Near, mix]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end FE221



namespace FE221

open Filter
open scoped Topology

/-! Convergence of the rescaled section coordinates. -/

def avg (d : Dir) : ℕ → Dir
  | 0 => d
  | n + 1 => mix (avg d n)

theorem avg_inBox {d : Dir} (hd : InBox d) (n : ℕ) : InBox (avg d n) := by
  induction n with
  | zero => exact hd
  | succ n ih => exact mix_inBox ih

theorem bary_avg (d : Dir) (n : ℕ) : bary (avg d n) = bary d := by
  induction n with
  | zero => rfl
  | succ n ih => exact (bary_mix (avg d n)).trans ih

theorem avg_bound {d : Dir} (hd : InBox d) (m n : ℕ) (hmn : 3 * m ≤ n) :
    Near (avg d n) (bary d) ((3 / 4 : ℝ) ^ m) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, ← bary_avg d n]
    exact (box_estimate (avg_inBox hd n)).2
  | succ m ih =>
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = l + 3 := ⟨n - 3, by omega⟩
    rw [pow_succ, mul_comm]
    exact near_mix_three (ih l (by omega)) (bary_avg d l)

theorem avg_tendsto {d : Dir} (hd : InBox d) :
    Tendsto (avg d) atTop (𝓝 (bary d, bary d, bary d)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 / 4 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (3 * m)] with n hn
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := avg_bound hd m n hn
  change max (dist (avg d n).1 (bary d))
    (max (dist (avg d n).2.1 (bary d)) (dist (avg d n).2.2 (bary d))) < ε
  simp only [max_lt_iff, Real.dist_eq, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

def orbit (d : Dir) (n : ℕ) : Dir := dilate ((2 : ℝ) ^ n) (avg d n)

theorem orbit_zero (d : Dir) : orbit d 0 = d := by
  simp [orbit, avg, dilate]

theorem orbit_succ (d : Dir) (n : ℕ) :
    orbit d (n + 1) = dilate 2 (mix (orbit d n)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    dsimp [orbit, avg, dilate, mix] <;> rw [pow_succ] <;> ring

theorem orbit_admissible {d : Dir} (hd : InBox d) (n : ℕ) :
    Admissible (orbit d n) := by
  exact admissible_dilate (pow_pos (by norm_num) n) (box_admissible (avg_inBox hd n))

/-! Two-player payoff matrices and the full score space. -/

abbrev Game (R S : Type) := R → S → ℝ × ℝ
abbrev Scores (R S : Type) := (R → ℝ) × (S → ℝ)

variable {R S : Type}

def Leads (u : R → ℝ) (i : R) : Prop := ∀ j, j ≠ i → u j < u i

def Winners (w : Scores R S) (P : R × S) : Prop :=
  Leads w.1 P.1 ∧ Leads w.2 P.2

def velocity (g : Game R S) (P : R × S) : Scores R S :=
  (fun i => (g i P.2).1, fun j => (g P.1 j).2)

def advance (g : Game R S) (P : R × S) (w : Scores R S) (t : ℝ) : Scores R S :=
  (fun i => w.1 i + t * (g i P.2).1, fun j => w.2 j + t * (g P.1 j).2)

theorem advance_eq (g : Game R S) (P : R × S) (w : Scores R S) (t : ℝ) :
    advance g P w t = w + t • velocity g P := by
  rfl

/-- A positive affine segment with unique interior winners. At the initial
    endpoint at least one player has a strict leader. -/
structure Leg (g : Game R S) (P : R × S) (w w' : Scores R S) (L : ℝ) : Prop where
  positive : 0 < L
  endpoint : advance g P w L = w'
  initial : Leads w.1 P.1 ∨ Leads w.2 P.2
  interior : ∀ t : ℝ, 0 < t → t < L → Winners (advance g P w t) P

def OneSwitch (P Q : R × S) : Prop :=
  (P.1 = Q.1 ∧ P.2 ≠ Q.2) ∨ (P.1 ≠ Q.1 ∧ P.2 = Q.2)

def Cycle (K : ℕ) (c : ℕ → R × S) : Prop :=
  2 ≤ K ∧ (∀ n, c (n + K) = c n) ∧
  (∀ m n, m < K → n < K → c m = c n → m = n) ∧
  ∀ n, n < K → OneSwitch (c n) (c (n + 1))

/-- For a one-switch cycle, equality of the row actions characterizes a
    column switch. Periodicity includes the comparison across the boundary. -/
def Alternates (K : ℕ) (c : ℕ → R × S) : Prop :=
  ∀ n, n < K → ((c n).1 = (c (n + 1)).1 ↔ (c (n + 1)).1 ≠ (c (n + 2)).1)

inductive Row where
  | A | B | C
  deriving DecidableEq, Inhabited

inductive Col where
  | X | Y | Z
  deriving DecidableEq, Inhabited

open Row Col

instance : Fintype Row where
  elems := {A, B, C}
  complete := by intro i; cases i <;> simp

instance : Fintype Col where
  elems := {X, Y, Z}
  complete := by intro i; cases i <;> simp

abbrev Score := Scores Row Col

def matrix : Game Row Col
  | A, X => (-2, 2)
  | A, Y => (1, 0)
  | A, Z => (9 / 2, 1)
  | B, X => (-1, -1)
  | B, Y => (1 / 3, 0)
  | B, Z => (11 / 3, -7 / 6)
  | C, X => (0, -1)
  | C, Y => (0, 0)
  | C, Z => (0, -1 / 3)

def pack (c y a b x z : ℝ) : Score :=
  ((fun | A => c + a | B => c + b | C => c),
   (fun | X => y + x | Y => y | Z => y + z))

def phase : ℕ → Row × Col
  | 0 => (A, X)
  | 1 => (B, X)
  | 2 => (C, X)
  | 3 => (C, Y)
  | 4 => (A, Y)
  | _ => (A, Z)

def word : ℕ → Row × Col
  | 0 => (A, Z)
  | n + 1 => phase (n % 6)

theorem word_cycle : Cycle 6 word := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ n =>
      change phase ((n + 6) % 6) = phase (n % 6)
      exact congrArg phase (by omega)
  · intro m n hm hn
    interval_cases m <;> interval_cases n <;> decide
  · intro n hn
    interval_cases n <;> unfold OneSwitch <;> decide

theorem word_not_alternating : ¬ Alternates 6 word := by
  intro ha
  exact ((ha 5 (by decide)).mp rfl) rfl

theorem two_row_switches :
    (word 1).1 ≠ (word 2).1 ∧ (word 2).1 ≠ (word 3).1 := by decide

/-! The seven vertices of one circuit, with both arbitrary baseline scores. -/

def node (c y : ℝ) (d : Dir) : ℕ → Score
  | 0 => pack c y (2 * h d) (p d + q d) (v d) (v d)
  | 1 => pack c y (q d) (q d) (v d + 2 * p d) (v d + p d)
  | 2 => pack c y (-q d) 0 (r d) (v d + p d - 7 * q d / 6)
  | 3 => pack c y (-s d) (-r d) 0 ((k d - h d) / 3)
  | 4 => pack c y 0 ((v d - k d) / 3) (-s d) (-h d)
  | 5 => pack c y (h d) ((v d - k d + h d) / 3) (-k d) 0
  | _ => pack c y (h d + 9 * k d / 2) ((v d + h d + 10 * k d) / 3) (k d) (k d)

def span (d : Dir) : ℕ → ℝ
  | 0 => p d
  | 1 => q d
  | 2 => r d
  | 3 => s d
  | 4 => h d
  | _ => k d

theorem node_return (c y : ℝ) (d : Dir) :
    node c y d 6 = node c y (dilate 2 (mix d)) 0 := by
  refine Prod.ext ?_ ?_ <;> funext i <;> cases i <;>
    simp [node, pack, p, q, h, k, v, dilate, mix] <;> ring

theorem span_positive {d : Dir} (hd : Admissible d) (j : ℕ) (hj : j < 6) :
    0 < span d j := by
  obtain ⟨hp, hq, hr, hs, hh, hk⟩ := durations_pos hd
  interval_cases j <;> simp only [span] <;> assumption

theorem span_box_lower {d : Dir} (hd : InBox d) (j : ℕ) (hj : j < 6) :
    1 < span d j := by
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := hd
  interval_cases j <;> simp only [span, r, s, p, q, h, k, v] <;> linarith

theorem span_dilate (a : ℝ) (d : Dir) (j : ℕ) (hj : j < 6) :
    span (dilate a d) j = a * span d j := by
  interval_cases j <;> simp only [span, r, s, p, q, h, k, v, dilate] <;> ring

set_option maxHeartbeats 2000000 in
theorem phase_endpoint (c y : ℝ) (d : Dir) (j : ℕ) (hj : j < 6) :
    advance matrix (phase j) (node c y d j) (span d j) = node c y d (j + 1) := by
  interval_cases j <;> refine Prod.ext ?_ ?_ <;> funext i <;> cases i <;>
    simp [advance, phase, matrix, node, pack, span, r, s, p, q] <;> ring

set_option maxHeartbeats 1000000 in
theorem phase_initial (c y : ℝ) {d : Dir} (hd : Admissible d) (j : ℕ) (hj : j < 6) :
    Leads (node c y d j).1 (phase j).1 ∨ Leads (node c y d j).2 (phase j).2 := by
  obtain ⟨hv, hvk, hkh⟩ := hd
  interval_cases j
  · left
    intro i hi
    cases i <;> simp [node, pack, phase, p, q] at hi ⊢ <;> linarith
  · right
    intro i hi
    cases i <;> simp [node, pack, phase, p] at hi ⊢ <;> linarith
  · right
    intro i hi
    cases i <;> simp [node, pack, phase, r, p, q] at hi ⊢ <;> linarith
  · left
    intro i hi
    cases i <;> simp [node, pack, phase, r, s, p] at hi ⊢ <;> linarith
  · right
    intro i hi
    cases i <;> simp [node, pack, phase, s] at hi ⊢ <;> linarith
  · left
    intro i hi
    cases i <;> simp [node, pack, phase] at hi ⊢ <;> linarith

set_option maxHeartbeats 3000000 in
theorem phase_interior (c y : ℝ) {d : Dir} (hd : Admissible d) (j : ℕ) (hj : j < 6)
    (t : ℝ) (ht : 0 < t) (ht' : t < span d j) :
    Winners (advance matrix (phase j) (node c y d j) t) (phase j) := by
  obtain ⟨hv, hvk, hkh⟩ := hd
  interval_cases j <;> constructor <;> intro i hi <;> cases i <;>
    simp [advance, matrix, node, pack, span, phase, r, s, p, q] at hi ht' ⊢ <;>
    linarith

theorem phase_leg (c y : ℝ) {d : Dir} (hd : Admissible d) (j : ℕ) (hj : j < 6) :
    Leg matrix (phase j) (node c y d j) (node c y d (j + 1)) (span d j) :=
  ⟨span_positive hd j hj, phase_endpoint c y d j hj,
    phase_initial c y hd j hj, phase_interior c y hd j hj⟩

/-! A genuinely open entrance set in the entire six-dimensional space. -/

def delay (w : Score) : ℝ := w.2 Z - w.2 X

def entry (w : Score) : Dir :=
  coords (w.1 A - w.1 C + 9 * delay w / 2)
    (w.1 B - w.1 C + 11 * delay w / 3) (w.2 Z - w.2 Y + delay w)

def Basin : Set Score := {w | w.1 B < w.1 A ∧ w.1 C < w.1 A ∧
  w.2 Y < w.2 X ∧ w.2 X < w.2 Z ∧ InBox (entry w)}

private theorem open_and {α : Type} [TopologicalSpace α] {P Q : α → Prop}
    (hp : IsOpen {x | P x}) (hq : IsOpen {x | Q x}) :
    IsOpen {x | P x ∧ Q x} := hp.inter hq

theorem basin_open : IsOpen Basin := by
  unfold Basin InBox entry coords delay
  repeat' apply open_and
  all_goals apply isOpen_lt <;> fun_prop

theorem basin_nonempty : Basin.Nonempty := by
  refine ⟨pack 0 0 (39 / 8) (37 / 12) (1 / 2) (3 / 4), ?_⟩
  norm_num [Basin, pack, InBox, entry, delay, coords]

theorem entry_inBox {w : Score} (hw : w ∈ Basin) : InBox (entry w) :=
  hw.2.2.2.2

theorem entrance_endpoint (w : Score) :
    advance matrix (A, Z) w (delay w) = node (w.1 C) (w.2 Y) (entry w) 0 := by
  refine Prod.ext ?_ ?_ <;> funext i <;> cases i <;>
    simp [advance, matrix, node, pack, entry, delay, coords, p, q, h, v, k] <;> ring

theorem entrance_leg {w : Score} (hw : w ∈ Basin) :
    Leg matrix (A, Z) w (node (w.1 C) (w.2 Y) (entry w) 0) (delay w) := by
  obtain ⟨hb, hc, hx, hz, hd⟩ := hw
  refine ⟨sub_pos.mpr hz, entrance_endpoint w, ?_, ?_⟩
  · left
    intro i hi
    cases i <;> simp at hi ⊢ <;> assumption
  · intro t ht ht'
    unfold delay at ht'
    constructor <;> intro i hi <;> cases i <;>
      simp [advance, matrix] at hi ⊢ <;> linarith

end FE221



namespace FE221

open Filter Row Col
open scoped Topology

/-! An infinite, locally finite schedule of affine segments. -/

variable {R S : Type}

structure Schedule (g : Game R S) (P : ℕ → R × S)
    (V : ℕ → Scores R S) (T : ℕ → ℝ) : Prop where
  zero : T 0 = 0
  diverges : Tendsto T atTop atTop
  leg : ∀ n, Leg g (P n) (V n) (V (n + 1)) (T (n + 1) - T n)

def Tracks (g : Game R S) (P : ℕ → R × S) (V : ℕ → Scores R S)
    (T : ℕ → ℝ) (W : ℝ → Scores R S) : Prop :=
  ∀ n t, T n ≤ t → t ≤ T (n + 1) →
    W t = advance g (P n) (V n) (t - T n)

/-- The play on each open time interval is determined by strict score maxima.
    The increasing, divergent times exclude zero durations and finite accumulation. -/
def Follows (P : ℕ → R × S) (W : ℝ → Scores R S) : Prop :=
  ∃ T : ℕ → ℝ, T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧
    ∀ n t, T n < t → t < T (n + 1) → Winners (W t) (P n)

variable {g : Game R S} {P : ℕ → R × S} {V : ℕ → Scores R S}
  {T : ℕ → ℝ} {W : ℝ → Scores R S}

theorem advance_zero (g : Game R S) (P : R × S) (w : Scores R S) :
    advance g P w 0 = w := by
  refine Prod.ext ?_ ?_ <;> funext i <;> simp [advance]

theorem Schedule.increasing (H : Schedule g P V T) : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact sub_pos.mp (H.leg n).positive

theorem Schedule.nonneg (H : Schedule g P V T) (n : ℕ) : 0 ≤ T n := by
  have h := H.increasing.monotone (Nat.zero_le n)
  rw [H.zero] at h
  exact h

theorem Schedule.cover (H : Schedule g P V T) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n, T n ≤ t ∧ t < T (n + 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, t < T m :=
    (H.diverges.eventually (eventually_gt_atTop t)).exists
  induction m with
  | zero =>
    rw [H.zero] at hm
    exact (not_lt.mpr ht hm).elim
  | succ m ih =>
    by_cases hl : T m ≤ t
    · exact ⟨m, hl, hm⟩
    · exact ih (lt_of_not_ge hl)

/-- At a common endpoint the two possible affine formulas agree. -/
theorem Schedule.exists_tracks (H : Schedule g P V T) :
    ∃ W : ℝ → Scores R S, Tracks g P V T W := by
  classical
  have point : ∀ t : ℝ, ∃ x : Scores R S,
      ∀ n, T n ≤ t → t ≤ T (n + 1) →
        x = advance g (P n) (V n) (t - T n) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨m, hl, hr⟩ := H.cover ht
      refine ⟨advance g (P m) (V m) (t - T m), ?_⟩
      intro n hn hn'
      rcases lt_trichotomy n m with hnm | hnm | hnm
      · have he : n + 1 = m := H.increasing.injective
          (le_antisymm (H.increasing.monotone (Nat.succ_le_of_lt hnm)) (hl.trans hn'))
        subst m
        have he' : t = T (n + 1) := le_antisymm hn' hl
        rw [he', sub_self, advance_zero, (H.leg n).endpoint]
      · subst n
        rfl
      · exact (not_le_of_gt hr
          ((H.increasing.monotone (Nat.succ_le_of_lt hnm)).trans hn)).elim
    · refine ⟨V 0, ?_⟩
      intro n hn _
      exact (ht ((H.nonneg n).trans hn)).elim
  exact ⟨fun t => Classical.choose (point t),
    fun n t => (Classical.choose_spec (point t)) n⟩

theorem Tracks.at_boundary (a : Tracks g P V T W) (H : Schedule g P V T) (n : ℕ) :
    W (T n) = V n := by
  rw [a n (T n) le_rfl (H.increasing (Nat.lt_succ_self n)).le, sub_self, advance_zero]

theorem Tracks.initial (a : Tracks g P V T W) (H : Schedule g P V T) : W 0 = V 0 := by
  have h := a.at_boundary H 0
  rw [H.zero] at h
  exact h

theorem Tracks.winners (a : Tracks g P V T W) (H : Schedule g P V T)
    (n : ℕ) (t : ℝ) (hl : T n < t) (hr : t < T (n + 1)) :
    Winners (W t) (P n) := by
  rw [a n t hl.le hr.le]
  exact (H.leg n).interior _ (sub_pos.mpr hl) (sub_lt_sub_right hr _)

theorem Tracks.follows (a : Tracks g P V T W) (H : Schedule g P V T) :
    Follows P W :=
  ⟨T, H.zero, H.increasing, H.diverges, a.winners H⟩

theorem zero_has_no_leader {α : Type} [Nontrivial α] (i : α) :
    ¬ Leads (0 : α → ℝ) i := by
  intro hi
  obtain ⟨j, hj⟩ := exists_ne i
  exact (lt_irrefl (0 : ℝ)) (hi j hj)

theorem Tracks.nonzero [Nontrivial R] [Nontrivial S]
    (a : Tracks g P V T W) (H : Schedule g P V T) {t : ℝ} (ht : 0 ≤ t) :
    W t ≠ 0 := by
  intro hz
  obtain ⟨n, hl, hr⟩ := H.cover ht
  rcases lt_or_eq_of_le hl with h | h
  · have hw := a.winners H n t h hr
    rw [hz] at hw
    exact zero_has_no_leader _ hw.1
  · subst t
    rw [a.at_boundary H n] at hz
    have hi := (H.leg n).initial
    rw [hz] at hi
    exact hi.elim (zero_has_no_leader _) (zero_has_no_leader _)

instance : Nontrivial Row := ⟨⟨A, B, by decide⟩⟩
instance : Nontrivial Col := ⟨⟨X, Y, by decide⟩⟩

/-! Explicit schedule for the counterexample. The initial partial AZ interval
    precedes the successive complete circuits starting at AX. -/

def vertex (w : Score) : ℕ → Score
  | 0 => w
  | m + 1 => node (w.1 C) (w.2 Y) (orbit (entry w) (m / 6)) (m % 6)

def duration (w : Score) : ℕ → ℝ
  | 0 => delay w
  | m + 1 => span (orbit (entry w) (m / 6)) (m % 6)

def switchTime (w : Score) : ℕ → ℝ
  | 0 => 0
  | n + 1 => switchTime w n + duration w n

theorem vertex_next (w : Score) (m : ℕ) :
    vertex w (m + 1 + 1) =
      node (w.1 C) (w.2 Y) (orbit (entry w) (m / 6)) (m % 6 + 1) := by
  rw [vertex]
  by_cases h : m % 6 = 5
  · rw [show (m + 1) / 6 = m / 6 + 1 by omega,
        show (m + 1) % 6 = 0 by omega, orbit_succ, h]
    exact (node_return _ _ _).symm
  · rw [show (m + 1) / 6 = m / 6 by omega,
        show (m + 1) % 6 = m % 6 + 1 by omega]

theorem chain_leg {w : Score} (hw : w ∈ Basin) (n : ℕ) :
    Leg matrix (word n) (vertex w n) (vertex w (n + 1)) (duration w n) := by
  cases n with
  | zero =>
    change Leg matrix (A, Z) w
      (node (w.1 C) (w.2 Y) (orbit (entry w) 0) 0) (delay w)
    rw [orbit_zero]
    exact entrance_leg hw
  | succ m =>
    rw [vertex_next]
    exact phase_leg (w.1 C) (w.2 Y) (orbit_admissible (entry_inBox hw) (m / 6))
      (m % 6) (by omega)

theorem duration_lower {w : Score} (hw : w ∈ Basin) (m : ℕ) :
    1 < duration w (m + 1) := by
  have two : ∀ n : ℕ, 1 ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith
  have hj : m % 6 < 6 := by omega
  change 1 < span (dilate ((2 : ℝ) ^ (m / 6)) (avg (entry w) (m / 6))) (m % 6)
  rw [span_dilate _ _ _ hj]
  have hu := span_box_lower (avg_inBox (entry_inBox hw) (m / 6)) _ hj
  have hm := mul_lt_mul_of_pos_left hu (pow_pos (by norm_num : (0 : ℝ) < 2) (m / 6))
  linarith [two (m / 6)]

theorem switchTime_gap (w : Score) (n : ℕ) :
    switchTime w (n + 1) - switchTime w n = duration w n := by
  rw [switchTime]
  ring

theorem switchTime_strict {w : Score} (hw : w ∈ Basin) : StrictMono (switchTime w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply sub_pos.mp
  rw [switchTime_gap]
  exact (chain_leg hw n).positive

theorem switchTime_lower {w : Score} (hw : w ∈ Basin) (n : ℕ) :
    (n : ℝ) ≤ switchTime w (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    have h := (switchTime_strict hw).monotone (show (0 : ℕ) ≤ 1 by decide)
    rw [switchTime] at h
    exact h
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [switchTime_gap w (n + 1), duration_lower hw n]

theorem switchTime_tendsto {w : Score} (hw : w ∈ Basin) :
    Tendsto (switchTime w) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  exact (hn.le.trans (switchTime_lower hw n)).trans ((switchTime_strict hw).monotone hm)

theorem basin_schedule {w : Score} (hw : w ∈ Basin) :
    Schedule matrix word (vertex w) (switchTime w) := by
  refine ⟨rfl, switchTime_tendsto hw, ?_⟩
  intro n
  rw [switchTime_gap]
  exact chain_leg hw n

theorem basin_affine_path {w : Score} (hw : w ∈ Basin) :
    ∃ W : ℝ → Score, W 0 = w ∧ Tracks matrix word (vertex w) (switchTime w) W ∧
      Follows word W ∧ ∀ t : ℝ, 0 ≤ t → W t ≠ 0 := by
  have H := basin_schedule hw
  obtain ⟨W, a⟩ := H.exists_tracks
  exact ⟨W, a.initial H, a, a.follows H, fun _ ht => a.nonzero H ht⟩

/-! Local phase coordinates, including all switching endpoints. -/

def stamp (w : Score) (n j : ℕ) (u : ℝ) : ℝ :=
  switchTime w (n * 6 + j + 1) + u * span (orbit (entry w) n) j

def slice (c y : ℝ) (d : Dir) (j : ℕ) (u : ℝ) : Score :=
  advance matrix (phase j) (node c y d j) (u * span d j)

theorem duration_circuit (w : Score) (n j : ℕ) (hj : j < 6) :
    duration w (n * 6 + j + 1) = span (orbit (entry w) n) j := by
  rw [duration, show (n * 6 + j) / 6 = n by omega,
    show (n * 6 + j) % 6 = j by omega]

theorem vertex_circuit (w : Score) (n j : ℕ) (hj : j < 6) :
    vertex w (n * 6 + j + 1) = node (w.1 C) (w.2 Y) (orbit (entry w) n) j := by
  rw [vertex, show (n * 6 + j) / 6 = n by omega,
    show (n * 6 + j) % 6 = j by omega]

theorem word_circuit (n j : ℕ) (hj : j < 6) :
    word (n * 6 + j + 1) = phase j := by
  rw [word, show (n * 6 + j) % 6 = j by omega]

theorem stamp_bounds {w : Score} (hw : w ∈ Basin) (n j : ℕ) (hj : j < 6)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    switchTime w (n * 6 + j + 1) ≤ stamp w n j u ∧
    stamp w n j u ≤ switchTime w (n * 6 + j + 1 + 1) := by
  have hp := span_positive (orbit_admissible (entry_inBox hw) n) j hj
  have hgap := switchTime_gap w (n * 6 + j + 1)
  rw [duration_circuit w n j hj] at hgap
  unfold stamp
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hu.1 hp.le)
  · linarith [mul_le_mul_of_nonneg_right hu.2 hp.le]

theorem tracks_at_stamp {w : Score} (hw : w ∈ Basin) {W : ℝ → Score}
    (a : Tracks matrix word (vertex w) (switchTime w) W)
    (n j : ℕ) (hj : j < 6) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    W (stamp w n j u) = slice (w.1 C) (w.2 Y) (orbit (entry w) n) j u := by
  have ht := stamp_bounds hw n j hj u hu
  rw [a _ _ ht.1 ht.2, vertex_circuit w n j hj, word_circuit n j hj]
  unfold stamp slice
  rw [add_sub_cancel_left]

theorem stamp_tendsto {w : Score} (hw : w ∈ Basin) (j : ℕ) (hj : j < 6)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => stamp w n j u) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [(switchTime_tendsto hw).eventually (eventually_ge_atTop b)] with n hn
  exact (hn.trans ((switchTime_strict hw).monotone
    (show n ≤ n * 6 + j + 1 by omega))).trans (stamp_bounds hw n j hj u hu).1

/-- Every time after the beginning of circuit N has a representation in a
    circuit of index at least N. This also controls arbitrary sequences of times. -/
theorem stamp_cover {w : Score} (hw : w ∈ Basin) (N : ℕ) {t : ℝ}
    (ht : switchTime w (N * 6 + 1) ≤ t) :
    ∃ n j : ℕ, N ≤ n ∧ j < 6 ∧ ∃ u ∈ Set.Icc (0 : ℝ) 1, t = stamp w n j u := by
  have H := basin_schedule hw
  obtain ⟨m, hm, hm'⟩ := H.cover ((H.nonneg _).trans ht)
  have hi : N * 6 + 1 ≤ m := by
    by_contra hn
    exact (not_le_of_gt hm') ((H.increasing.monotone
      (show m + 1 ≤ N * 6 + 1 by omega)).trans ht)
  obtain ⟨n, j, hn, hj, rfl⟩ : ∃ n j : ℕ, N ≤ n ∧ j < 6 ∧ m = n * 6 + j + 1 :=
    ⟨(m - 1) / 6, (m - 1) % 6, by omega, by omega, by omega⟩
  have hgap := switchTime_gap w (n * 6 + j + 1)
  rw [duration_circuit w n j hj] at hgap
  have hp := span_positive (orbit_admissible (entry_inBox hw) n) j hj
  refine ⟨n, j, hn, hj,
    (t - switchTime w (n * 6 + j + 1)) / span (orbit (entry w) n) j, ?_, ?_⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr hm) hp.le, (div_le_iff₀ hp).2 (by linarith)⟩
  · unfold stamp
    rw [div_mul_cancel₀ _ hp.ne']
    ring

/-! Exact rescaling in the full score space, retaining both baselines. -/

set_option maxHeartbeats 2000000 in
theorem node_dilate (a c y : ℝ) (d : Dir) (j : ℕ) (hj : j < 6) :
    node (a * c) (a * y) (dilate a d) j = a • node c y d j := by
  interval_cases j <;> refine Prod.ext ?_ ?_ <;> funext i <;> cases i <;>
    simp [node, pack, dilate, r, s, p, q, h, k, v, smul_eq_mul] <;> ring

theorem slice_dilate (a c y : ℝ) (d : Dir) (j : ℕ) (hj : j < 6) (u : ℝ) :
    slice (a * c) (a * y) (dilate a d) j u = a • slice c y d j u := by
  unfold slice
  rw [advance_eq, advance_eq, node_dilate a c y d j hj, span_dilate a d j hj,
    smul_add, smul_smul, show u * (a * span d j) = a * (u * span d j) by ring]

theorem undilate_orbit (d : Dir) (n : ℕ) :
    dilate ((1 / 2 : ℝ) ^ n) (orbit d n) = avg d n := by
  have he : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    dsimp [dilate, orbit] <;> rw [← mul_assoc, he, one_mul]

theorem scaled_at_stamp {w : Score} (hw : w ∈ Basin) {W : ℝ → Score}
    (a : Tracks matrix word (vertex w) (switchTime w) W)
    (n j : ℕ) (hj : j < 6) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((1 / 2 : ℝ) ^ n) • W (stamp w n j u) =
      slice (((1 / 2 : ℝ) ^ n) * w.1 C) (((1 / 2 : ℝ) ^ n) * w.2 Y)
        (avg (entry w) n) j u := by
  rw [tracks_at_stamp hw a n j hj u hu,
    ← slice_dilate _ _ _ _ j hj u, undilate_orbit]

end FE221



namespace FE221

open Filter Row Col
open scoped Topology

/-! Limits of full score vectors along arbitrary late phases. -/

def omegaTrace {E : Type} [TopologicalSpace E] (f : ℝ → E) : Set E :=
  {z | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    Tendsto (fun n => f (t n)) atTop (𝓝 z)}

def direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  ‖x‖⁻¹ • x

def normalizedOmega {R S : Type} [Fintype R] [Fintype S] (W : ℝ → Scores R S) :
    Set (Scores R S) :=
  omegaTrace (fun t => direction (W t))

/-- The argument works for any continuous choice of normalization off zero
    that is unchanged by positive scaling. -/
structure RayMap (f : Score → Score) : Prop where
  cont : ∀ x, x ≠ 0 → ContinuousAt f x
  scale : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = f x

theorem direction_ray : RayMap direction := by
  constructor
  · intro x hx
    have hn : ContinuousAt (fun z : Score => ‖z‖) x := continuous_norm.continuousAt
    have hi : ContinuousAt (fun z : Score => z) x := continuousAt_id
    exact (hn.inv₀ (norm_pos_iff.mpr hx).ne').smul hi
  · intro a ha x
    by_cases hx : x = 0
    · simp [hx, direction]
    have hn : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
    have hc : (a * ‖x‖)⁻¹ * a = ‖x‖⁻¹ := by
      calc
        _ = (a * ‖x‖)⁻¹ * (a * ‖x‖ * ‖x‖⁻¹) := by
          rw [mul_assoc a ‖x‖, mul_inv_cancel₀ hn, mul_one]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha.ne' hn), one_mul]
    unfold direction
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, hc]

def curve (f : Score → Score) : Set Score :=
  {z | ∃ j : ℕ, j < 6 ∧ ∃ u ∈ Set.Icc (0 : ℝ) 1,
    z = f (slice 0 0 (1, 1, 1) j u)}

theorem unit_node_ne (j : ℕ) (hj : j ≤ 6) : node 0 0 (1, 1, 1) j ≠ 0 := by
  intro he
  rcases lt_or_eq_of_le hj with h | h
  · have hl := phase_initial 0 0 (box_admissible unit_inBox) j h
    rw [he] at hl
    exact hl.elim (zero_has_no_leader _) (zero_has_no_leader _)
  · subst j
    have hx : (node 0 0 (1, 1, 1) 6).2 X = 0 := congrArg (fun z : Score => z.2 X) he
    norm_num [node, pack, k] at hx

theorem unit_slice_ne (j : ℕ) (hj : j < 6) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    slice 0 0 (1, 1, 1) j u ≠ 0 := by
  rcases lt_or_eq_of_le hu.1 with hu0 | hu0
  · rcases lt_or_eq_of_le hu.2 with hu1 | hu1
    · have hd := box_admissible unit_inBox
      have hp := span_positive hd j hj
      have hl : Winners (slice 0 0 (1, 1, 1) j u) (phase j) :=
        phase_interior 0 0 hd j hj _ (mul_pos hu0 hp)
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right hu1 hp)
      intro hzero
      rw [hzero] at hl
      exact zero_has_no_leader _ hl.1
    · rw [hu1, slice, one_mul, phase_endpoint _ _ _ j hj]
      exact unit_node_ne _ (by omega)
  · rw [← hu0, slice, zero_mul, advance_zero]
    exact unit_node_ne _ hj.le

private theorem continuous_pack {E : Type} [TopologicalSpace E]
    {c y a b x z : E → ℝ} (hc : Continuous c) (hy : Continuous y)
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun t => pack (c t) (y t) (a t) (b t) (x t) (z t)) := by
  unfold pack
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    cases i
    · exact hc.add ha
    · exact hc.add hb
    · exact hc
  · apply continuous_pi
    intro j
    cases j
    · exact hy.add hx
    · exact hy
    · exact hy.add hz

set_option maxHeartbeats 1200000 in
theorem continuous_slice (j : ℕ) (hj : j < 6) :
    Continuous (fun z : ℝ × ℝ × Dir × ℝ =>
      slice z.1 z.2.1 z.2.2.1 j z.2.2.2) := by
  simp only [slice, advance_eq]
  apply Continuous.add
  · interval_cases j <;> simp only [node, r, s, p, q, h, k, v] <;>
      apply continuous_pack <;> fun_prop
  · have hs : Continuous (fun z : ℝ × ℝ × Dir × ℝ =>
        z.2.2.2 * span z.2.2.1 j) := by
      interval_cases j <;> simp only [span, r, s, p, q, h, k, v] <;> fun_prop
    have hv : Continuous (fun _ : ℝ × ℝ × Dir × ℝ => velocity matrix (phase j)) :=
      continuous_const
    exact hs.smul hv

variable {w : Score} {W : ℝ → Score}

/- Evaluate a continuous phase function at convergent arguments. Keeping the
    function and its codomain abstract separates the topological argument
    from the concrete score formulas. -/
set_option maxHeartbeats 3000000 in
private theorem tendsto_dilated_phase {E : Type} [TopologicalSpace E]
    (F : ℝ → ℝ → Dir → ℕ → ℝ → E) (j : ℕ)
    (hF : Continuous (fun z : ℝ × ℝ × Dir × ℝ =>
      F z.1 z.2.1 z.2.2.1 j z.2.2.2))
    {c y U : ℕ → ℝ} {D : ℕ → Dir} {m u : ℝ} {L : E}
    (hc : Tendsto c atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hd : Tendsto D atTop (𝓝 (m, m, m))) (hu : Tendsto U atTop (𝓝 u))
    (hL : F (m * 0) (m * 0) (dilate m (1, 1, 1)) j u = L) :
    Tendsto (fun i => F (c i) (y i) (D i) j (U i)) atTop (𝓝 L) := by
  have hm : dilate m (1, 1, 1) = (m, m, m) := by simp [dilate]
  simp only [mul_zero, hm] at hL
  subst L
  have ht : Tendsto (fun i => (c i, y i, D i, U i)) atTop
      (𝓝 ((0 : ℝ), (0 : ℝ), (m, m, m), u)) :=
    hc.prodMk_nhds (hy.prodMk_nhds (hd.prodMk_nhds hu))
  have hcomp := (hF.tendsto ((0 : ℝ), (0 : ℝ), (m, m, m), u)).comp ht
  exact hcomp

set_option maxHeartbeats 3000000 in
private theorem slice_diag_limit (j : ℕ) (hj : j < 6)
    {c y U : ℕ → ℝ} {D : ℕ → Dir} {m u : ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hd : Tendsto D atTop (𝓝 (m, m, m))) (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun i => slice (c i) (y i) (D i) j (U i)) atTop
      (𝓝 (m • slice 0 0 (1, 1, 1) j u)) := by
  exact tendsto_dilated_phase slice j (continuous_slice j hj) hc hy hd hu
    (slice_dilate m 0 0 (1, 1, 1) j hj u)

set_option maxHeartbeats 3000000 in
theorem scaled_stamp_limit (hw : w ∈ Basin)
    (a : Tracks matrix word (vertex w) (switchTime w) W)
    (j : ℕ) (hj : j < 6) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {U : ℕ → ℝ} (hU : ∀ i, U i ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun i => ((1 / 2 : ℝ) ^ N i) • W (stamp w (N i) j (U i)))
      atTop (𝓝 (bary (entry w) • slice 0 0 (1, 1, 1) j u)) := by
  have hp : Tendsto (fun i => (1 / 2 : ℝ) ^ N i) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hN
  have hb (b : ℝ) : Tendsto (fun i => (1 / 2 : ℝ) ^ N i * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const b
  have hd : Tendsto (fun i => avg (entry w) (N i)) atTop
      (𝓝 (bary (entry w), bary (entry w), bary (entry w))) :=
    (avg_tendsto (entry_inBox hw)).comp hN
  have hl := slice_diag_limit j hj (hb (w.1 C)) (hb (w.2 Y)) hd hu
  exact hl.congr' (Eventually.of_forall fun i =>
    (scaled_at_stamp hw a (N i) j hj (U i) (hU i)).symm)

theorem ray_stamp_limit (hw : w ∈ Basin)
    (a : Tracks matrix word (vertex w) (switchTime w) W)
    {f : Score → Score} (hf : RayMap f)
    (j : ℕ) (hj : j < 6) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {U : ℕ → ℝ} (hU : ∀ i, U i ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu : Tendsto U atTop (𝓝 u)) (hu' : u ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => f (W (stamp w (N i) j (U i)))) atTop
      (𝓝 (f (slice 0 0 (1, 1, 1) j u))) := by
  have hb := (box_estimate (entry_inBox hw)).1
  have hz := smul_ne_zero hb.ne' (unit_slice_ne j hj u hu')
  have hl := (hf.cont _ hz).tendsto.comp (scaled_stamp_limit hw a j hj hN hU hu)
  rw [hf.scale _ hb _] at hl
  exact hl.congr' (Eventually.of_forall fun i =>
    hf.scale _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (N i)) _)

private theorem cofinal_nat (m : ℕ → ℕ) (hm : ∀ i, i ≤ m i) :
    Tendsto m atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with i hi
  exact hi.trans (hm i)

set_option maxHeartbeats 1000000 in
theorem ray_omega (hw : w ∈ Basin)
    (a : Tracks matrix word (vertex w) (switchTime w) W)
    {f : Score → Score} (hf : RayMap f) :
    omegaTrace (fun t => f (W t)) = curve f := by
  ext z
  constructor
  · rintro ⟨t, ht, hz⟩
    have hrep : ∀ i : ℕ, ∃ m n j : ℕ, ∃ u : ℝ, i ≤ m ∧ i ≤ n ∧ j < 6 ∧
        u ∈ Set.Icc (0 : ℝ) 1 ∧ t m = stamp w n j u := by
      intro i
      obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop i).and
        (ht.eventually (eventually_ge_atTop (switchTime w (i * 6 + 1))))).exists
      obtain ⟨n, j, hn, hj, u, hu, he⟩ := stamp_cover hw i hm'
      exact ⟨m, n, j, u, hm, hn, hj, hu, he⟩
    choose m n j u hs using hrep
    have hm : ∀ i, i ≤ m i := fun i => (hs i).1
    have hn : ∀ i, i ≤ n i := fun i => (hs i).2.1
    have hj : ∀ i, j i < 6 := fun i => (hs i).2.2.1
    have hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i => (hs i).2.2.2.1
    have he : ∀ i, t (m i) = stamp w (n i) (j i) (u i) := fun i => (hs i).2.2.2.2
    let phases : ℕ → ℕ × ℝ := fun i => (j i, u i)
    have hc : IsCompact (Set.Iio (6 : ℕ)) := (Set.finite_Iio 6).isCompact
    have hin : ∀ i, phases i ∈ (Set.Iio (6 : ℕ)).prod (Set.Icc (0 : ℝ) 1) :=
      fun i => ⟨hj i, hu i⟩
    obtain ⟨⟨l, r⟩, hmem, φ, hφ, hlim⟩ := (hc.prod isCompact_Icc).tendsto_subseq hin
    have hlabel : Tendsto (fun i => j (φ i)) atTop (𝓝 l) :=
      (continuous_fst.tendsto (l, r)).comp hlim
    have hfrac : Tendsto (fun i => u (φ i)) atTop (𝓝 r) :=
      (continuous_snd.tendsto (l, r)).comp hlim
    have hstay : ∀ᶠ b : ℕ in 𝓝 l, b = l :=
      (isOpen_discrete ({l} : Set ℕ)).mem_nhds rfl
    have hsub : Tendsto (fun i => f (W (t (m (φ i))))) atTop (𝓝 z) :=
      hz.comp ((cofinal_nat m hm).comp hφ.tendsto_atTop)
    have hsub' : Tendsto (fun i => f (W (stamp w (n (φ i)) l (u (φ i)))))
        atTop (𝓝 z) := by
      refine hsub.congr' ?_
      filter_upwards [hlabel.eventually hstay] with i hi
      rw [he (φ i), hi]
    have hn' : Tendsto (fun i => n (φ i)) atTop atTop :=
      (cofinal_nat n hn).comp hφ.tendsto_atTop
    refine ⟨l, hmem.1, r, hmem.2, tendsto_nhds_unique hsub' ?_⟩
    exact ray_stamp_limit hw a hf l hmem.1 hn' (fun i => hu (φ i)) hfrac hmem.2
  · rintro ⟨j, hj, u, hu, rfl⟩
    refine ⟨fun n => stamp w n j u, stamp_tendsto hw j hj u hu, ?_⟩
    exact ray_stamp_limit hw a hf j hj (N := id) tendsto_id
      (U := fun _ => u) (fun _ => hu) tendsto_const_nhds hu

theorem tracks_omega (hw : w ∈ Basin)
    (a : Tracks matrix word (vertex w) (switchTime w) W) :
    normalizedOmega W = curve direction :=
  ray_omega hw a direction_ray

theorem curve_distinct :
    ∃ x ∈ curve direction, ∃ y ∈ curve direction, x ≠ y := by
  let x := slice 0 0 (1, 1, 1) 0 0
  let y := slice 0 0 (1, 1, 1) 2 0
  have hu : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hx : x ≠ 0 := unit_slice_ne 0 (by decide) 0 hu
  have hy : y ≠ 0 := unit_slice_ne 2 (by decide) 0 hu
  have hxa : 0 < x.1 A := by norm_num [x, slice, advance, node, pack, h]
  have hya : y.1 A < 0 := by norm_num [y, slice, advance, node, pack, q, h, k, v]
  have hx' : 0 < (direction x).1 A :=
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx)) hxa
  have hy' : (direction y).1 A < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hy)) hya
  refine ⟨direction x, ⟨0, by decide, 0, hu, rfl⟩, direction y,
    ⟨2, by decide, 0, hu, rfl⟩, ?_⟩
  intro he
  rw [he] at hx'
  exact (not_lt_of_ge hx'.le) hy'

end FE221

namespace FE221

open Filter MeasureTheory
open scoped Topology Interval

/-! Integral form of the score dynamics on finite time intervals.
    Velocities are payoffs against probability distributions supported on
    maximizing actions. Each distribution is shared by all own actions. -/

variable {I J R S : Type}

def BestMix [Fintype J] (u β : J → ℝ) : Prop :=
  (∀ j, 0 ≤ β j) ∧ (∑ j, β j) = 1 ∧ ∀ j, β j ≠ 0 → ∀ k, u k ≤ u j

def PayoffVector [Fintype J] (π : I → J → ℝ) (u : J → ℝ) (z : I → ℝ) : Prop :=
  ∃ β, BestMix u β ∧ ∀ i, z i = ∑ j, β j * π i j

theorem PayoffVector.of_max [Fintype J] {π : I → J → ℝ} {u : J → ℝ} {j : J}
    (hj : ∀ k, u k ≤ u j) : PayoffVector π u (fun i => π i j) := by
  classical
  refine ⟨fun k => if k = j then 1 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    by_cases h : k = j <;> simp [h]
  · simp
  · intro k hk
    by_cases h : k = j
    · subst k
      exact hj
    · simp [h] at hk
  · intro i
    simp [ite_mul]

theorem PayoffVector.exists_of_finite [Fintype J] [Nonempty J] (π : I → J → ℝ)
    (u : J → ℝ) : ∃ z, PayoffVector π u z := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset J) u Finset.univ_nonempty
  exact ⟨fun i => π i j, PayoffVector.of_max (fun k => hj k (Finset.mem_univ k))⟩

theorem PayoffVector.forced [Fintype J] {π : I → J → ℝ} {u : J → ℝ} {z : I → ℝ}
    (hz : PayoffVector π u z) {j : J} (hj : Leads u j) (i : I) : z i = π i j := by
  classical
  obtain ⟨β, ⟨_, hsum, hbest⟩, hpay⟩ := hz
  have hzero : ∀ k, k ≠ j → β k = 0 := by
    intro k hk
    by_contra hne
    exact (not_le_of_gt (hj k hk)) (hbest k hne j)
  have hone : β j = 1 := by
    calc
      β j = ∑ k, β k := by
        symm
        apply Finset.sum_eq_single j
        · exact fun k _ hk => hzero k hk
        · simp
      _ = 1 := hsum
  calc
    z i = ∑ k, β k * π i k := hpay i
    _ = β j * π i j := by
      apply Finset.sum_eq_single j
      · intro k _ hk
        rw [hzero k hk, zero_mul]
      · simp
    _ = _ := by rw [hone, one_mul]

def IntegralStep (X D : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable D volume a b ∧ X b = X a + ∫ t in a..b, D t

def PayoffRule [Fintype J] (π : I → J → ℝ) (X : ℝ → I → ℝ) (Y : ℝ → J → ℝ) : Prop :=
  ∃ D : ℝ → I → ℝ, (∀ᵐ t : ℝ, 0 ≤ t → PayoffVector π (Y t) (D t)) ∧
    ∀ b : ℝ, 0 ≤ b → ∀ i, IntegralStep (fun t => X t i) (fun t => D t i) 0 b

structure Solution [Fintype R] [Fintype S] (g : Game R S) (w : Scores R S)
    (W : ℝ → Scores R S) : Prop where
  start : W 0 = w
  cont : ∀ b : ℝ, 0 ≤ b → ContinuousOn W (Set.Icc 0 b)
  rows : PayoffRule (fun i j => (g i j).1) (fun t => (W t).1) (fun t => (W t).2)
  cols : PayoffRule (fun j i => (g i j).2) (fun t => (W t).2) (fun t => (W t).1)

variable {X D : ℝ → ℝ} {a b c v : ℝ}

theorem IntegralStep.join (h : IntegralStep X D a b) (h' : IntegralStep X D b c) :
    IntegralStep X D a c := by
  refine ⟨h.1.trans h'.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h.1 h'.1, h'.2, h.2, add_assoc]

theorem IntegralStep.reverse (h : IntegralStep X D a b) : IntegralStep X D b a := by
  refine ⟨h.1.symm, ?_⟩
  rw [intervalIntegral.integral_symm, h.2]
  ring

private theorem ae_const_Ioc (h : ∀ᵐ t : ℝ, t ∈ Set.Ioo a b → D t = v) :
    D =ᵐ[volume.restrict (Set.Ioc a b)] (fun _ => v) := by
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hn : ∀ᵐ t : ℝ, t ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [h, hn] with t ht hne
  intro hI
  exact ht ⟨hI.1, lt_of_le_of_ne hI.2 hne⟩

theorem integral_of_ae_const (hab : a ≤ b)
    (h : ∀ᵐ t : ℝ, t ∈ Set.Ioo a b → D t = v) :
    (∫ t in a..b, D t) = (b - a) * v := by
  calc
    _ = ∫ _t in a..b, v := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact MeasureTheory.integral_congr_ae (ae_const_Ioc h)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

theorem IntegralStep.of_constant (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioo a b, D t = v) (he : X b = X a + (b - a) * v) :
    IntegralStep X D a b := by
  have hae : ∀ᵐ t : ℝ, t ∈ Set.Ioo a b → D t = v := Eventually.of_forall h
  refine ⟨?_, by rw [integral_of_ae_const hab hae]; exact he⟩
  have hc : IntervalIntegrable (fun _ : ℝ => v) volume a b := intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hc ⊢
  exact Integrable.congr hc (ae_const_Ioc hae).symm

theorem PayoffRule.forced [Fintype J] {π : I → J → ℝ} {Z : ℝ → I → ℝ} {Y : ℝ → J → ℝ}
    (H : PayoffRule π Z Y) {j : J} (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : ∀ t ∈ Set.Ioo a b, Leads (Y t) j) (i : I) :
    Z b i = Z a i + (b - a) * π i j := by
  obtain ⟨V, hV, hint⟩ := H
  have hh := (hint a ha i).reverse.join (hint b (ha.trans hab) i)
  have hvel : ∀ᵐ t : ℝ, t ∈ Set.Ioo a b → V t i = π i j := by
    filter_upwards [hV] with t ht
    intro ht'
    exact (ht (ha.trans ht'.1.le)).forced (hl t ht') i
  have he := integral_of_ae_const (D := fun t => V t i) hab hvel
  exact hh.2.trans (congrArg (fun r => Z a i + r) he)

variable {g : Game R S} {P : ℕ → R × S} {V : ℕ → Scores R S}
  {T : ℕ → ℝ} {W : ℝ → Scores R S}

/-- On every bounded horizon the selected velocity is constant on finitely
    many open intervals. Maximizing choices at endpoints do not affect integrals. -/
theorem Schedule.payoff_rule (H : Schedule g P V T) [Fintype J] [Nonempty J]
    (π : I → J → ℝ) (Z : ℝ → I → ℝ) (Y : ℝ → J → ℝ) (Q : ℕ → J)
    (hwin : ∀ n t, T n < t → t < T (n + 1) → Leads (Y t) (Q n))
    (hstep : ∀ n t, T n ≤ t → t ≤ T (n + 1) → ∀ i,
      Z t i = Z (T n) i + (t - T n) * π i (Q n)) : PayoffRule π Z Y := by
  have hex : ∀ t : ℝ, ∃ z, PayoffVector π (Y t) z :=
    fun t => PayoffVector.exists_of_finite π (Y t)
  choose F hF using hex
  refine ⟨F, Eventually.of_forall (fun t _ => hF t), ?_⟩
  intro t ht i
  have part : ∀ n s, T n ≤ s → s ≤ T (n + 1) →
      IntegralStep (fun r => Z r i) (fun r => F r i) (T n) s := by
    intro n s hl hr
    refine IntegralStep.of_constant (v := π i (Q n)) hl ?_ (hstep n s hl hr i)
    intro r h
    exact (hF r).forced (hwin n r h.1 (h.2.trans_le hr)) i
  have pre : ∀ n, IntegralStep (fun r => Z r i) (fun r => F r i) 0 (T n) := by
    intro n
    induction n with
    | zero =>
      rw [H.zero]
      refine IntegralStep.of_constant (v := 0) le_rfl ?_ (by simp)
      intro r h
      exact (lt_asymm h.1 h.2).elim
    | succ n ih =>
      exact ih.join (part n _ (H.increasing (Nat.lt_succ_self n)).le le_rfl)
  obtain ⟨m, hl, hr⟩ := H.cover ht
  exact (pre m).join (part m t hl hr.le)

theorem Tracks.continuous_prefix [Fintype R] [Fintype S]
    (a : Tracks g P V T W) (H : Schedule g P V T) (n : ℕ) :
    ContinuousOn W (Set.Icc 0 (T n)) := by
  induction n with
  | zero =>
    rw [H.zero]
    have hc : ContinuousOn (fun _ : ℝ => W 0) (Set.Icc (0 : ℝ) 0) :=
      continuous_const.continuousOn
    exact hc.congr (fun t ht => congrArg W (le_antisymm ht.2 ht.1))
  | succ n ih =>
    have hlin : Continuous (fun t : ℝ => advance g (P n) (V n) (t - T n)) := by
      simp only [advance_eq]
      fun_prop
    have hleg : ContinuousOn W (Set.Icc (T n) (T (n + 1))) :=
      hlin.continuousOn.congr (fun t ht => a n t ht.1 ht.2)
    rw [← Set.Icc_union_Icc_eq_Icc (H.nonneg n) (H.increasing (Nat.lt_succ_self n)).le]
    apply ContinuousOn.union_of_isClosed <;> first | exact ih | exact hleg | exact isClosed_Icc

theorem Tracks.solution [Fintype R] [Fintype S] [Nonempty R] [Nonempty S]
    (a : Tracks g P V T W) (H : Schedule g P V T) : Solution g (V 0) W := by
  refine ⟨a.initial H, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨n, _, hn⟩ := H.cover hb
    exact (a.continuous_prefix H (n + 1)).mono fun t ht => ⟨ht.1, ht.2.trans hn.le⟩
  · refine H.payoff_rule (fun i j => (g i j).1) (fun t => (W t).1)
      (fun t => (W t).2) (fun n => (P n).2)
      (fun n t hl hr => (a.winners H n t hl hr).2) ?_
    intro n t hl hr i
    simp only [a n t hl hr, a.at_boundary H n, advance]
  · refine H.payoff_rule (fun j i => (g i j).2) (fun t => (W t).2)
      (fun t => (W t).1) (fun n => (P n).1)
      (fun n t hl hr => (a.winners H n t hl hr).1) ?_
    intro n t hl hr j
    simp only [a n t hl hr, a.at_boundary H n, advance]

end FE221

namespace FE221

open Filter
open scoped Topology

/-! Uniqueness along a schedule, including the crossings. -/

theorem leads_open {J : Type} [Fintype J] (j : J) :
    IsOpen {u : J → ℝ | Leads u j} := by
  have he : {u : J → ℝ | Leads u j} = ⋂ k : J, {u : J → ℝ | k ≠ j → u k < u j} := by
    ext u
    simp [Leads]
  rw [he]
  apply isOpen_iInter_of_finite
  intro k
  by_cases hk : k = j
  · subst k
    simp
  · have he' : {u : J → ℝ | k ≠ j → u k < u j} = {u : J → ℝ | u k < u j} := by
      ext u
      exact ⟨fun h => h hk, fun h _ => h⟩
    rw [he']
    exact isOpen_lt (continuous_apply _) (continuous_apply _)

theorem leads_right {J : Type} [Fintype J] {Z : ℝ → J → ℝ} {j : J} {x t : ℝ}
    (hx : 0 ≤ x) (hxt : x < t) (hc : ContinuousOn Z (Set.Icc 0 t))
    (hl : Leads (Z x) j) :
    ∃ y, x < y ∧ y ≤ t ∧ ∀ r ∈ Set.Ioo x y, Leads (Z r) j := by
  have ht : Tendsto Z (𝓝[Set.Icc 0 t] x) (𝓝 (Z x)) := hc x ⟨hx, hxt.le⟩
  have hn : Z ⁻¹' {u : J → ℝ | Leads u j} ∈ 𝓝[Set.Icc 0 t] x :=
    ht ((leads_open j).mem_nhds hl)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp hn
  refine ⟨min t (x + ε), lt_min hxt (by linarith), min_le_left _ _, ?_⟩
  intro r hr
  obtain ⟨hrt, hrε⟩ := lt_min_iff.mp hr.2
  have hb : r ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
    linarith
  exact he ⟨hb, hx.trans hr.1.le, hrt.le⟩

variable {R S : Type} [Fintype R] [Fintype S] {g : Game R S}
  {w z z' : Scores R S} {W : ℝ → Scores R S} {p : R × S} {a b x y t : ℝ}

theorem Solution.fixed_rows (sol : Solution g w W) (hx : 0 ≤ x) (hxy : x ≤ y)
    (he : W x = advance g p z (x - a))
    (hl : ∀ r ∈ Set.Ioo x y, Leads (W r).2 p.2) :
    (W y).1 = (advance g p z (y - a)).1 := by
  funext i
  have hh := sol.rows.forced hx hxy hl i
  change (W y).1 i = (W x).1 i + (y - x) * (g i p.2).1 at hh
  rw [hh, he]
  simp only [advance]
  ring

theorem Solution.fixed_cols (sol : Solution g w W) (hx : 0 ≤ x) (hxy : x ≤ y)
    (he : W x = advance g p z (x - a))
    (hl : ∀ r ∈ Set.Ioo x y, Leads (W r).1 p.1) :
    (W y).2 = (advance g p z (y - a)).2 := by
  funext j
  have hh := sol.cols.forced hx hxy hl j
  change (W y).2 j = (W x).2 j + (y - x) * (g p.1 j).2 at hh
  rw [hh, he]
  simp only [advance]
  ring

set_option maxHeartbeats 800000 in
theorem Solution.extend_leg (sol : Solution g w W) (leg : Leg g p z z' (b - a))
    (ha : 0 ≤ a) (hax : a ≤ x) (hxt : x < t) (htb : t ≤ b)
    (he : W x = advance g p z (x - a)) :
    ∃ y, x < y ∧ y ≤ t ∧ W y = advance g p z (y - a) := by
  have hx := ha.trans hax
  have hc := sol.cont t (hx.trans hxt.le)
  have hstart : Leads (W x).1 p.1 ∨ Leads (W x).2 p.2 := by
    rw [he]
    rcases lt_or_eq_of_le hax with h | h
    · exact Or.inl (leg.interior _ (sub_pos.mpr h)
        (sub_lt_sub_right (hxt.trans_le htb) a)).1
    · rw [h, sub_self, advance_zero]
      exact leg.initial
  have hmid : ∀ r, x < r → r < t → Winners (advance g p z (r - a)) p := by
    intro r hxr hrt
    exact leg.interior _ (sub_pos.mpr (lt_of_le_of_lt hax hxr))
      (sub_lt_sub_right (hrt.trans_le htb) a)
  rcases hstart with hrow | hcol
  · obtain ⟨y, hxy, hyt, hy⟩ :=
      leads_right (Z := fun r => (W r).1) hx hxt hc.fst hrow
    have hC : ∀ r, x < r → r ≤ y → (W r).2 = (advance g p z (r - a)).2 := by
      intro r hr hry
      exact sol.fixed_cols hx hr.le he fun u hu => hy u ⟨hu.1, hu.2.trans_le hry⟩
    refine ⟨y, hxy, hyt, Prod.ext (sol.fixed_rows hx hxy.le he ?_) (hC y hxy le_rfl)⟩
    intro r hr
    rw [hC r hr.1 hr.2.le]
    exact (hmid r hr.1 (hr.2.trans_le hyt)).2
  · obtain ⟨y, hxy, hyt, hy⟩ :=
      leads_right (Z := fun r => (W r).2) hx hxt hc.snd hcol
    have hR : ∀ r, x < r → r ≤ y → (W r).1 = (advance g p z (r - a)).1 := by
      intro r hr hry
      exact sol.fixed_rows hx hr.le he fun u hu => hy u ⟨hu.1, hu.2.trans_le hry⟩
    refine ⟨y, hxy, hyt, Prod.ext (hR y hxy le_rfl) (sol.fixed_cols hx hxy.le he ?_)⟩
    intro r hr
    rw [hR r hr.1 hr.2.le]
    exact (hmid r hr.1 (hr.2.trans_le hyt)).1

set_option maxHeartbeats 800000 in
theorem Solution.on_leg (sol : Solution g w W) (leg : Leg g p z z' (b - a))
    (ha : 0 ≤ a) (hinit : W a = z) (t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    W t = advance g p z (t - a) := by
  let E : Set (Set.Icc a t) := {q | W q.val = advance g p z (q.val - a)}
  have hw : ContinuousOn W (Set.Icc a t) :=
    (sol.cont t (ha.trans hat)).mono fun _ h => ⟨ha.trans h.1, h.2⟩
  have hW : Continuous (fun q : Set.Icc a t => W q.val) :=
    continuousOn_iff_continuous_domRestrict.mp hw
  have hF : Continuous (fun q : Set.Icc a t => advance g p z (q.val - a)) := by
    simp only [advance_eq]
    fun_prop
  have hE : IsCompact E := (isClosed_eq hW hF).isCompact
  have hne : E.Nonempty := by
    refine ⟨⟨a, le_rfl, hat⟩, ?_⟩
    change W a = advance g p z (a - a)
    rw [sub_self, advance_zero, hinit]
  obtain ⟨q, hq, hm⟩ := hE.exists_isMaxOn hne
    (show ContinuousOn (fun u : Set.Icc a t => u.val) E from continuous_subtype_val.continuousOn)
  change W q.val = advance g p z (q.val - a) at hq
  rcases lt_or_eq_of_le q.property.2 with h | h
  · obtain ⟨y, hy, hyt, hy'⟩ := sol.extend_leg leg ha q.property.1 h htb hq
    let r : Set.Icc a t := ⟨y, q.property.1.trans hy.le, hyt⟩
    have hr : r ∈ E := hy'
    exact (not_le_of_gt hy (hm hr)).elim
  · rw [h] at hq
    exact hq

theorem Solution.tracks {P : ℕ → R × S} {V : ℕ → Scores R S} {T : ℕ → ℝ}
    (sol : Solution g (V 0) W) (H : Schedule g P V T) : Tracks g P V T W := by
  have he : ∀ n, W (T n) = V n := by
    intro n
    induction n with
    | zero => rw [H.zero]; exact sol.start
    | succ n ih =>
      exact (sol.on_leg (H.leg n) (H.nonneg n) ih (T (n + 1))
        (H.increasing (Nat.lt_succ_self n)).le le_rfl).trans (H.leg n).endpoint
  intro n
  exact sol.on_leg (H.leg n) (H.nonneg n) (he n)

end FE221

namespace FE221

variable {R S : Type} [Fintype R] [Fintype S]

def PersistentOn (g : Game R S) (c : ℕ → R × S) (U : Set (Scores R S)) : Prop :=
  ∀ w ∈ U, (∃ W, Solution g w W) ∧ ∀ W, Solution g w W → Follows c W

def Persistent (g : Game R S) (c : ℕ → R × S) : Prop :=
  ∃ U : Set (Scores R S), IsOpen U ∧ U.Nonempty ∧ PersistentOn g c U

/-- Persistence and a common normalized omega-limit set on the same open set
    in the full space of initial scores. -/
def Stable (g : Game R S) (c : ℕ → R × S) : Prop :=
  ∃ U : Set (Scores R S), IsOpen U ∧ U.Nonempty ∧ PersistentOn g c U ∧
    ∃ Ω : Set (Scores R S), ∀ w ∈ U, ∀ W, Solution g w W → normalizedOmega W = Ω

theorem Stable.persistent {g : Game R S} {c : ℕ → R × S} (h : Stable g c) :
    Persistent g c := by
  obtain ⟨U, ho, hn, hp, _⟩ := h
  exact ⟨U, ho, hn, hp⟩

theorem basin_exact {w : Score} (hw : w ∈ Basin) (W : ℝ → Score) :
    Solution matrix w W ↔ Tracks matrix word (vertex w) (switchTime w) W := by
  have H := basin_schedule hw
  change Solution matrix (vertex w 0) W ↔ Tracks matrix word (vertex w) (switchTime w) W
  exact ⟨fun sol => sol.tracks H, fun a => a.solution H⟩

theorem solution_nonzero {w : Score} (hw : w ∈ Basin) {W : ℝ → Score}
    (sol : Solution matrix w W) (t : ℝ) (ht : 0 ≤ t) : W t ≠ 0 :=
  ((basin_exact hw W).mp sol).nonzero (basin_schedule hw) ht

theorem stable_word : Stable matrix word := by
  refine ⟨Basin, basin_open, basin_nonempty, ?_, curve direction, ?_⟩
  · intro w hw
    have H := basin_schedule hw
    obtain ⟨W, a⟩ := H.exists_tracks
    exact ⟨⟨W, (basin_exact hw W).mpr a⟩,
      fun Z sol => ((basin_exact hw Z).mp sol).follows H⟩
  · intro w hw W sol
    exact tracks_omega hw ((basin_exact hw W).mp sol)

end FE221


namespace FE221

open Filter MeasureTheory
open scoped Topology

/-- At almost every nonnegative time, the whole score vector locally follows
    the affine payoff rule for a single strict maximizing profile. -/
theorem solution_pure_ae {w : Score} (hw : w ∈ Basin) {W : ℝ → Score}
    (sol : Solution matrix w W) :
    ∀ᵐ t : ℝ, 0 ≤ t → ∃ P : Row × Col, Winners (W t) P ∧
      ∀ᶠ u in 𝓝 t, W u = advance matrix P (W t) (u - t) := by
  have H := basin_schedule hw
  have a := (basin_exact hw W).mp sol
  have hn : ∀ᵐ t : ℝ, ∀ n : ℕ, t ≠ switchTime w n := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simp
  filter_upwards [hn] with t ht
  intro ht0
  obtain ⟨n, hl, hr⟩ := H.cover ht0
  have hlt : switchTime w n < t := lt_of_le_of_ne hl (ht n).symm
  refine ⟨word n, a.winners H n t hlt hr, ?_⟩
  filter_upwards [Ioo_mem_nhds hlt hr] with u hu
  rw [a n u hu.1.le hu.2.le, a n t hl hr.le]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp only [advance] <;> ring

end FE221

theorem resolution :
    ¬ (∀ (R S : Type) [Fintype R] [Fintype S] [Nonempty R] [Nonempty S]
      (g : FE221.Game R S) (K : ℕ) (c : ℕ → R × S),
      FE221.Cycle K c → FE221.Stable g c → FE221.Alternates K c) := by
  intro h
  exact FE221.word_not_alternating
    (h FE221.Row FE221.Col FE221.matrix 6 FE221.word FE221.word_cycle FE221.stable_word)

#print axioms resolution


