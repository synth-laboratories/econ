
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/- Keep independent proof elaborations from competing for memory. -/
set_option Elab.async false

noncomputable section

namespace FE220

abbrev Player := Fin 9 ⊕ (Fin 3 ⊕ Bool)

def Y (i : Fin 9) : Player := .inl i
def W (i : Fin 3) : Player := .inr (.inl i)
def S : Player := .inr (.inr false)
def Z : Player := .inr (.inr true)

theorem player_count : Fintype.card Player = 14 := by
  simp [Player, Fintype.card_sum]

theorem action_count : (∑ _i : Player, Fintype.card Bool) = 28 := by
  simp [Player, Fintype.card_sum]

def assemble {α : Type} (y : Fin 9 → α) (w : Fin 3 → α) (s z : α) : Player → α
  | .inl i => y i
  | .inr (.inl i) => w i
  | .inr (.inr false) => s
  | .inr (.inr true) => z

def groups {α : Type} (y w s z : α) : Player → α :=
  assemble (fun _ => y) (fun _ => w) s z

def bit (b : Bool) : ℝ := if b then 1 else 0

def ones : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, a => ones (fun i : Fin n => a i.succ) + (if a 0 then 1 else 0)

theorem ones_le {n : ℕ} (a : Fin n → Bool) : ones a ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [ones]
    exact Nat.add_le_add (ih (fun i : Fin n => a i.succ)) (by split <;> decide)

def gNum : ℕ → ℤ
  | 0 => 0
  | 1 => -40320
  | 2 => 92484
  | 3 => -143856
  | 4 => 178785
  | 5 => -178785
  | 6 => 143856
  | 7 => -92484
  | 8 => 40320
  | _ => 0

def hNum : ℕ → ℤ
  | 0 => 0
  | 1 => 1792
  | 2 => -9520
  | 3 => -8829
  | 4 => 11332
  | 5 => 21818
  | 6 => 1080
  | 7 => -22652
  | 8 => 3584
  | _ => 0

def g (k : ℕ) : ℝ := (gNum k : ℝ) / 224
def h (k : ℕ) : ℝ := (hNum k : ℝ) / 1792
def theta : ℝ := 21 / 65536

theorem theta_pos : 0 < theta := by norm_num [theta]

def raw (k l : ℕ) (s z : Bool) : ℝ :=
  bit z * g k - (if l = 3 then 1 else 0) + bit s * ((l : ℝ) - 3) +
    (if l = 2 then h k / 3 else 0)

def table (k l : ℕ) (s z : Bool) : ℝ := 1 / 2 + theta * raw k l s z

theorem coefficient_bounds (k : ℕ) (hk : k ≤ 9) :
    -800 ≤ g k ∧ g k ≤ 800 ∧ -13 ≤ h k ∧ h k ≤ 13 := by
  interval_cases k <;> norm_num [g, h, gNum, hNum]

set_option maxHeartbeats 800000 in
theorem table_range (k l : ℕ) (s z : Bool) (hk : k ≤ 9) (hl : l ≤ 3) :
    0 ≤ table k l s z ∧ table k l s z ≤ 1 := by
  obtain ⟨hg₀, hg₁, hh₀, hh₁⟩ := coefficient_bounds k hk
  cases s <;> cases z <;> interval_cases l <;> constructor <;>
    norm_num [table, theta, raw, bit] <;> linarith

def tableCode (k l : ℕ) (s z : Bool) : ℤ :=
  8388608 + (if z then 24 * gNum k else 0) -
    (if l = 3 then 5376 else 0) +
    (if s then 5376 * ((l : ℤ) - 3) else 0) +
    (if l = 2 then hNum k else 0)

set_option maxHeartbeats 800000 in
theorem table_code (k l : ℕ) (s z : Bool) :
    table k l s z = (tableCode k l s z : ℝ) / 16777216 := by
  unfold table raw bit tableCode
  split_ifs <;> push_cast <;> norm_num [theta, g, h] <;> ring

theorem table_dyadic (k l : ℕ) (s z : Bool) :
    ∃ m : ℤ, table k l s z = (m : ℝ) / 16777216 :=
  ⟨tableCode k l s z, table_code k l s z⟩

def potential (a : Player → Bool) : ℝ :=
  table (ones (fun i => a (Y i))) (ones (fun i => a (W i))) (a S) (a Z)

def payoff (_i : Player) (a : Player → Bool) : ℝ := potential a

theorem payoff_range (i : Player) (a : Player → Bool) :
    0 ≤ payoff i a ∧ payoff i a ≤ 1 := by
  exact table_range _ _ _ _ (ones_le (fun j => a (Y j))) (ones_le (fun j => a (W j)))

theorem payoff_dyadic (i : Player) (a : Player → Bool) :
    ∃ m : ℤ, payoff i a = (m : ℝ) / 16777216 := by
  unfold payoff potential
  exact table_dyadic _ _ _ _

def IsExact {ι : Type} [DecidableEq ι] (u : ι → (ι → Bool) → ℝ)
    (φ : (ι → Bool) → ℝ) : Prop :=
  ∀ (i : ι) (a : ι → Bool) (b c : Bool),
    u i (Function.update a i b) - u i (Function.update a i c) =
      φ (Function.update a i b) - φ (Function.update a i c)

theorem payoff_exact : IsExact payoff potential := by
  intro i a b c
  rfl

/- Independent Bernoulli expectation, evaluated one coordinate at a time. -/
def mix (p a b : ℝ) : ℝ := (1 - p) * a + p * b

def adjoin {n : ℕ} (b : Bool) (a : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  Fin.cases (motive := fun _ => Bool) b a i

def draws : {n : ℕ} → (Fin n → ℝ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n + 1, p, f => mix (p 0)
      (draws (fun i : Fin n => p i.succ) (fun a => f (adjoin false a)))
      (draws (fun i : Fin n => p i.succ) (fun a => f (adjoin true a)))

def independent (p : Player → ℝ) (f : (Player → Bool) → ℝ) : ℝ :=
  draws (fun i => p (W i)) (fun w =>
    draws (fun i => p (Y i)) (fun y =>
      mix (p S)
        (mix (p Z) (f (assemble y w false false)) (f (assemble y w false true)))
        (mix (p Z) (f (assemble y w true false)) (f (assemble y w true true)))))

/- Forcing a player's Bernoulli parameter to zero or one evaluates that action. -/
def utility (p : Player → ℝ) (i : Player) (b : Bool) : ℝ :=
  independent (Function.update p i (bit b)) (payoff i)

def difference (p : Player → ℝ) (i : Player) : ℝ :=
  utility p i true - utility p i false

structure State where
  p : ℝ
  r0 : ℝ
  r1 : ℝ
  c0 : ℝ
  c1 : ℝ

def start (p : ℝ) : State := ⟨p, 0, 0, 0, 0⟩

def normalize (p a b : ℝ) : ℝ := if 0 < a + b then b / (a + b) else p

def inc (b : Bool) (p d : ℝ) : ℝ := if b then (1 - p) * d else -p * d

def score (q : State) (b : Bool) : ℝ := if b then q.c1 else q.c0

def step (q : State) (d : ℝ) : State :=
  let a := -q.p * d
  let b := (1 - q.p) * d
  let r := max 0 (q.r0 + a)
  let s := max 0 (q.r1 + b)
  ⟨normalize q.p r s, r, s, q.c0 + a, q.c1 + b⟩

theorem inc_eq (b : Bool) (p : ℝ) (v : Bool → ℝ) :
    inc b p (v true - v false) = v b - mix p (v false) (v true) := by
  cases b <;> simp [inc, mix] <;> ring

def Valid (q : State) : Prop :=
  (0 ≤ q.p ∧ q.p ≤ 1) ∧ 0 ≤ q.r0 ∧ 0 ≤ q.r1 ∧ q.c0 ≤ q.r0 ∧ q.c1 ≤ q.r1

theorem normalize_valid {p a b : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ normalize p a b ∧ normalize p a b ≤ 1 := by
  unfold normalize
  split
  · rename_i hab
    exact ⟨div_nonneg hb hab.le, (div_le_iff₀ hab).2 (by linarith)⟩
  · exact hp

theorem step_valid {q : State} (hq : Valid q) (d : ℝ) : Valid (step q d) := by
  obtain ⟨hp, _, _, hc0, hc1⟩ := hq
  dsimp only [Valid, step]
  refine ⟨normalize_valid hp (le_max_left _ _) (le_max_left _ _),
    le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · exact (add_le_add hc0 (le_refl _)).trans (le_max_right _ _)
  · exact (add_le_add hc1 (le_refl _)).trans (le_max_right _ _)

theorem score_le_norm {q : State} (hq : Valid q) :
    max q.c0 q.c1 ≤ Real.sqrt (q.r0 ^ 2 + q.r1 ^ 2) := by
  obtain ⟨_, hr0, hr1, hc0, hc1⟩ := hq
  apply max_le
  · exact hc0.trans ((Real.sqrt_sq hr0).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
  · exact hc1.trans ((Real.sqrt_sq hr1).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))

/- The argument of D is the entire common pre-update profile. Time t counts
   completed rounds, so time zero is the arbitrary initial mixture. -/
def run {ι : Type} (D : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℕ → ι → State
  | 0 => fun i => start (x i)
  | t + 1 => fun i => step (run D x t i) (D (fun j => (run D x t j).p) i)

theorem run_valid {ι : Type} (D : (ι → ℝ) → ι → ℝ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (t : ℕ) (i : ι) : Valid (run D x t i) := by
  induction t with
  | zero => simpa [run, Valid, start] using hx i
  | succ t ih =>
    rw [run]
    exact step_valid ih _

theorem score_sum {ι : Type} (D : (ι → ℝ) → ι → ℝ) (x : ι → ℝ)
    (T : ℕ) (i : ι) (b : Bool) :
    score (run D x T i) b = ∑ t ∈ Finset.range T,
      inc b (run D x t i).p (D (fun j => (run D x t j).p) i) := by
  induction T with
  | zero => cases b <;> simp [score, run, start]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, run]
    cases b <;> rfl

def initial (e : ℝ) : Player → ℝ := groups 0 1 e 0

theorem initial_valid {e : ℝ} (he : 0 ≤ e ∧ e ≤ 1) (i : Player) :
    0 ≤ initial e i ∧ initial e i ≤ 1 := by
  rcases i with i | (i | b)
  · simp [initial, groups, assemble]
  · simp [initial, groups, assemble]
  · cases b <;> simp [initial, groups, assemble, he]

def actual (e : ℝ) : ℕ → Player → State := run difference (initial e)

def profile (e : ℝ) (t : ℕ) (i : Player) : ℝ := (actual e t i).p

def signedSum (e : ℝ) (T : ℕ) (i : Player) (b : Bool) : ℝ :=
  ∑ t ∈ Finset.range T, (utility (profile e t) i b -
    mix (profile e t i) (utility (profile e t) i false) (utility (profile e t) i true))

def externalRegret (e : ℝ) (T : ℕ) (i : Player) : ℝ :=
  max (signedSum e T i false) (signedSum e T i true)

theorem score_actual (e : ℝ) (T : ℕ) (i : Player) (b : Bool) :
    score (actual e T i) b = signedSum e T i b := by
  unfold actual signedSum
  rw [score_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  exact inc_eq b (profile e t i) (utility (profile e t) i)

theorem regret_eq (e : ℝ) (T : ℕ) (i : Player) :
    externalRegret e T i = max (actual e T i).c0 (actual e T i).c1 := by
  exact congrArg₂ max (score_actual e T i false).symm (score_actual e T i true).symm

theorem regret_le_norm {e : ℝ} (he : 0 ≤ e ∧ e ≤ 1) (T : ℕ) (i : Player) :
    externalRegret e T i ≤ Real.sqrt ((actual e T i).r0 ^ 2 + (actual e T i).r1 ^ 2) := by
  rw [regret_eq]
  exact score_le_norm (run_valid difference (initial e) (initial_valid he) T i)

end FE220


namespace FE220

section GroupReduction
set_option maxHeartbeats 1000000

/- Collapse independent draws to counts. Forcing a single action removes
   exactly one draw, wherever the player occurs in the group. -/
def countAvg {n : ℕ} (p : Fin n → ℝ) (f : ℕ → ℝ) : ℝ :=
  draws p (fun a => f (ones a))

def bern : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | n + 1, x, f => mix x (bern n x f) (bern n x (fun k => f (k + 1)))

def offset (b : Bool) : ℕ := if b then 1 else 0

theorem ones_adjoin {n : ℕ} (b : Bool) (a : Fin n → Bool) :
    ones (adjoin b a) = ones a + offset b := by
  cases b <;> simp [ones, adjoin, offset]

theorem count_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (f : ℕ → ℝ) :
    countAvg p f =
      mix (p 0) (countAvg (fun i : Fin n => p i.succ) f)
        (countAvg (fun i : Fin n => p i.succ) (fun k => f (k + 1))) := by
  unfold countAvg
  rw [draws]
  simp [ones_adjoin, offset]

theorem count_const (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    countAvg (fun _ : Fin n => x) f = bern n x f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [count_succ, bern, ih, ih]

theorem count_first (n : ℕ) (x : ℝ) (b : Bool) (f : ℕ → ℝ) :
    countAvg (fun j : Fin (n+1) => if j = 0 then bit b else x) f =
      bern n x (fun k => f (k + offset b)) := by
  rw [count_succ]
  cases b <;> simp [bit, offset, mix, count_const]

theorem count_forced (n : ℕ) (x : ℝ) (i : Fin (n+1)) (b : Bool) (f : ℕ → ℝ) :
    countAvg (fun j : Fin (n+1) => if j = i then bit b else x) f =
      bern n x (fun k => f (k + offset b)) := by
  induction n generalizing f with
  | zero =>
    have hi : i = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    subst i
    exact count_first 0 x b f
  | succ n ih =>
    revert i
    refine Fin.cases ?_ ?_
    · exact count_first _ x b f
    · intro j
      rw [count_succ]
      have hz : (0 : Fin (n+1+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp [hz]
      rw [ih, ih]
      cases b <;> simp [offset, bern]

theorem count_nine (x : ℝ) (i : Fin 9) (b : Bool) (f : ℕ → ℝ) :
    countAvg (fun j : Fin 9 => if j = i then bit b else x) f =
      bern 8 x (fun k => f (k + offset b)) :=
  count_forced 8 x i b f

/- Average S and Z first. The remaining dependence on the two Y-table
   entries is affine, so it commutes with every Y draw. -/
def block (l : ℕ) (s z u v : ℝ) : ℝ :=
  1 / 2 + theta * (z * u - (if l = 3 then 1 else 0) + s * ((l : ℝ) - 3) +
    (if l = 2 then 1 else 0) * v / 3)

theorem table_mixed (k l : ℕ) (s z : ℝ) :
    mix s (mix z (table k l false false) (table k l false true))
      (mix z (table k l true false) (table k l true true)) =
    block l s z (g k) (h k) := by
  simp only [mix, table, raw, bit, block, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> ring

theorem count_block {n : ℕ} (p : Fin n → ℝ) (l : ℕ) (s z : ℝ) (f d : ℕ → ℝ) :
    countAvg p (fun k => block l s z (f k) (d k)) =
      block l s z (countAvg p f) (countAvg p d) := by
  induction n generalizing f d with
  | zero => rfl
  | succ n ih =>
    simp only [count_succ]
    rw [ih, ih]
    unfold mix block
    ring

def avgW (p : Fin 3 → ℝ) (s z u v : ℝ) : ℝ :=
  countAvg p (fun l => block l s z u v)

theorem assembled_value (y : Fin 9 → Bool) (w : Fin 3 → Bool) (s z : Bool) :
    potential (assemble y w s z) = table (ones y) (ones w) s z := rfl

theorem expectation_table (p : Player → ℝ) :
    independent p potential =
      avgW (fun i => p (W i)) (p S) (p Z)
        (countAvg (fun i => p (Y i)) g) (countAvg (fun i => p (Y i)) h) := by
  simp only [independent, assembled_value, table_mixed]
  unfold avgW countAvg
  apply congrArg (draws (fun i => p (W i)))
  funext w
  exact count_block (fun i => p (Y i)) (ones w) (p S) (p Z) g h

theorem utility_table (p : Player → ℝ) (i : Player) (b : Bool) :
    utility p i b =
      avgW (fun j => Function.update p i (bit b) (W j))
        (Function.update p i (bit b) S) (Function.update p i (bit b) Z)
        (countAvg (fun j => Function.update p i (bit b) (Y j)) g)
        (countAvg (fun j => Function.update p i (bit b) (Y j)) h) :=
  expectation_table (Function.update p i (bit b))

def meanValue (w s z u v : ℝ) : ℝ :=
  1 / 2 + theta * (z * u - w ^ 3 + 3 * s * (w - 1) + w ^ 2 * (1 - w) * v)

theorem avgW_free (w s z u v : ℝ) :
    avgW (fun _ => w) s z u v = meanValue w s z u v := by
  unfold avgW
  rw [count_const]
  norm_num [bern, mix, block, meanValue]
  ring

theorem avgW_diff (w s z u v : ℝ) (i : Fin 3) :
    avgW (fun j => if j = i then bit true else w) s z u v -
    avgW (fun j => if j = i then bit false else w) s z u v =
    theta * (-(w ^ 2) + s + (2 * w / 3 - w ^ 2) * v) := by
  have hf (b : Bool) : avgW (fun j => if j = i then bit b else w) s z u v =
      bern 2 w (fun k => block (k + offset b) s z u v) :=
    count_forced 2 w i b (fun k => block k s z u v)
  rw [hf, hf]
  norm_num [bern, mix, offset, block]
  ring

def G (y : ℝ) : ℝ := bern 9 y g
def H (y : ℝ) : ℝ := bern 9 y h
def dG (y : ℝ) : ℝ := bern 8 y (fun k => g (k + 1)) - bern 8 y g
def dH (y : ℝ) : ℝ := bern 8 y (fun k => h (k + 1)) - bern 8 y h
def dy (y w z : ℝ) : ℝ := z * dG y + w ^ 2 * (1 - w) * dH y
def dw (y w s : ℝ) : ℝ := -(w ^ 2) + s + (2 * w / 3 - w ^ 2) * H y
def ds (w : ℝ) : ℝ := 3 * (w - 1)

theorem update_at {ι : Type} [DecidableEq ι] (p : ι → ℝ) (i j : ι) (a : ℝ) :
    Function.update p i a j = if j = i then a else p j := by
  by_cases hij : j = i
  · subst j
    simp
  · simp [hij]

theorem difference_Y (y w s z : ℝ) (i : Fin 9) :
    difference (groups y w s z) (Y i) = theta * dy y w z := by
  have hu (b : Bool) : utility (groups y w s z) (Y i) b =
      meanValue w s z (bern 8 y (fun k => g (k + offset b)))
        (bern 8 y (fun k => h (k + offset b))) := by
    rw [utility_table]
    have hf : (fun j => Function.update (groups y w s z) (Y i) (bit b) (Y j)) =
        (fun j => if j = i then bit b else y) := by
      funext j
      rw [update_at]
      by_cases hj : j = i
      · subst j
        simp
      · have hne : Y j ≠ Y i := by simp [Y, hj]
        rw [ite_eq_right hne, ite_eq_right hj]
        rfl
    rw [hf, count_nine, count_nine]
    simp [groups, assemble, W, Y, S, Z, avgW_free]
  rw [difference, hu, hu]
  simp [meanValue, dy, dG, dH, offset]
  ring

theorem difference_W (y w s z : ℝ) (i : Fin 3) :
    difference (groups y w s z) (W i) = theta * dw y w s := by
  have hu (b : Bool) : utility (groups y w s z) (W i) b =
      avgW (fun j => if j = i then bit b else w) s z (G y) (H y) := by
    rw [utility_table]
    have hf : (fun j => Function.update (groups y w s z) (W i) (bit b) (W j)) =
        (fun j => if j = i then bit b else w) := by
      funext j
      rw [update_at]
      by_cases hj : j = i
      · subst j
        simp
      · have hne : W j ≠ W i := by simp [W, hj]
        rw [ite_eq_right hne, ite_eq_right hj]
        rfl
    rw [hf]
    simp [groups, assemble, W, Y, S, Z, count_const, G, H]
  rw [difference, hu, hu]
  exact avgW_diff w s z (G y) (H y) i

theorem difference_S (y w s z : ℝ) :
    difference (groups y w s z) S = theta * ds w := by
  have hu (b : Bool) : utility (groups y w s z) S b =
      meanValue w (bit b) z (G y) (H y) := by
    rw [utility_table]
    simp [groups, assemble, W, Y, S, Z, count_const, avgW_free, G, H]
  rw [difference, hu, hu]
  norm_num [bit, meanValue, ds]
  ring

theorem difference_Z (y w s z : ℝ) :
    difference (groups y w s z) Z = theta * G y := by
  have hu (b : Bool) : utility (groups y w s z) Z b =
      meanValue w s (bit b) (G y) (H y) := by
    rw [utility_table]
    simp [groups, assemble, W, Y, S, Z, count_const, avgW_free, G, H]
  rw [difference, hu, hu]
  norm_num [bit, meanValue]
  ring

/- Explicit degree-eight identity, with only four Bernoulli draws
   expanded at once. This is used for exact rational computations. -/
theorem bern_join (n m : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    bern (n + m) x f = bern m x (fun i => bern n x (fun j => f (j + i))) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    exact congrArg₂ (mix x) (ih f) (ih (fun k => f (k + 1)))

theorem bern_four (x : ℝ) (f : ℕ → ℝ) :
    bern 4 x f = (1 - x) ^ 4 * f 0 + 4 * (1 - x) ^ 3 * x * f 1 +
      6 * (1 - x) ^ 2 * x ^ 2 * f 2 + 4 * (1 - x) * x ^ 3 * f 3 + x ^ 4 * f 4 := by
  norm_num [bern, mix]
  generalize 1 - x = a
  ring

theorem bern_eight (x : ℝ) (f : ℕ → ℝ) :
    bern 8 x f = (1 - x) ^ 8 * f 0 + 8 * (1 - x) ^ 7 * x * f 1 +
      28 * (1 - x) ^ 6 * x ^ 2 * f 2 + 56 * (1 - x) ^ 5 * x ^ 3 * f 3 +
      70 * (1 - x) ^ 4 * x ^ 4 * f 4 + 56 * (1 - x) ^ 3 * x ^ 5 * f 5 +
      28 * (1 - x) ^ 2 * x ^ 6 * f 6 + 8 * (1 - x) * x ^ 7 * f 7 +
      x ^ 8 * f 8 := by
  have he : bern 8 x f = bern 4 x (fun i => bern 4 x (fun j => f (j + i))) :=
    bern_join 4 4 x f
  rw [he]
  norm_num [bern_four]
  generalize 1 - x = a
  ring

theorem bern_nine (x : ℝ) (f : ℕ → ℝ) :
    bern 9 x f = mix x (bern 8 x f) (bern 8 x (fun k => f (k + 1))) := by
  rw [bern]

section RationalChecks
set_option maxHeartbeats 2000000

theorem endpoint_zero : G 0 = 0 ∧ H 0 = 0 ∧ dH 0 = 1 := by
  norm_num [G, H, dH, bern_nine, bern_eight, mix, g, h, gNum, hNum]

theorem endpoint_one : G 1 = 0 ∧ H 1 = 0 ∧ dH 1 = -2 := by
  norm_num [G, H, dH, bern_nine, bern_eight, mix, g, h, gNum, hNum]

theorem values_left :
    G (1/3) = 1 ∧ H (1/3) = 0 ∧ dH (1/3) = 9/4 := by
  norm_num [G, H, dH, bern_nine, bern_eight, mix, g, h, gNum, hNum]

theorem values_right :
    G (2/3) = -1 ∧ H (2/3) = 3/8 ∧ dH (2/3) = -45/16 := by
  norm_num [G, H, dH, bern_nine, bern_eight, mix, g, h, gNum, hNum]

theorem dG_factor (x : ℝ) :
    dG x = ((3 * x - 1) * (3 * x - 2)) ^ 3 *
      ((-5040 + 105084 * x - 105084 * x ^ 2) / 224) := by
  norm_num [dG, bern_eight, g, gNum]
  ring

end RationalChecks

/- Removing e² in the Y incentive leaves an extra factor e on the Z term. -/
theorem dy_rescaled (x e a b z : ℝ)
    (hb : (3 * x - 1) * (3 * x - 2) = e * b) :
    dy x (e * a) z = e ^ 2 * (e * (z * b ^ 3 *
        ((-5040 + 105084 * x - 105084 * x ^ 2) / 224)) +
      a ^ 2 * (1 - e * a) * dH x) := by
  rw [dy, dG_factor, hb]
  ring

theorem dw_rescaled (x e a : ℝ) :
    dw x (e * a) 0 =
      e * (-(e * a ^ 2) + (2 * a / 3 - e * a ^ 2) * H x) := by
  unfold dw
  ring

end GroupReduction

/- Multiplication by a positive constant preserves both branches of
   normalization. The two signed coordinates scale along with the clips. -/
def scale (a : ℝ) (q : State) : State :=
  ⟨q.p, a * q.r0, a * q.r1, a * q.c0, a * q.c1⟩

theorem clip_scale {a : ℝ} (ha : 0 < a) (x : ℝ) :
    max 0 (a * x) = a * max 0 x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, max_eq_right (mul_nonneg ha.le h)]
  · rw [max_eq_left h, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha.le h), mul_zero]

theorem normalize_scale {a : ℝ} (ha : 0 < a) (p r s : ℝ) :
    normalize p (a * r) (a * s) = normalize p r s := by
  simp only [normalize, ← mul_add, mul_pos_iff_of_pos_left ha, mul_div_mul_left _ _ ha.ne']

theorem step_scale {a : ℝ} (ha : 0 < a) (q : State) (d : ℝ) :
    step (scale a q) (a * d) = scale a (step q d) := by
  have add_scaled (r b : ℝ) : a * r + b * (a * d) = a * (r + b * d) := by ring
  simp only [step, scale, add_scaled, clip_scale ha, normalize_scale ha]

structure Frame where
  y : State
  w : State
  s : State
  z : State

def advance (q : Frame) : Frame :=
  ⟨step q.y (dy q.y.p q.w.p q.z.p),
   step q.w (dw q.y.p q.w.p q.s.p),
   step q.s (ds q.w.p),
   step q.z (G q.y.p)⟩

def path (e : ℝ) : ℕ → Frame
  | 0 => ⟨start 0, start 1, start e, start 0⟩
  | t + 1 => advance (path e t)

def expand (q : Frame) : Player → State :=
  groups (scale theta q.y) (scale theta q.w) (scale theta q.s) (scale theta q.z)

theorem expand_probs (q : Frame) :
    (fun i => (expand q i).p) = groups q.y.p q.w.p q.s.p q.z.p := by
  funext i
  rcases i with i | (i | b)
  · rfl
  · rfl
  · cases b <;> rfl

theorem expand_step (q : Frame) (i : Player) :
    step (expand q i) (difference (fun j => (expand q j).p) i) =
      expand (advance q) i := by
  rw [expand_probs]
  rcases i with i | (i | b)
  · change step _ (difference _ (Y i)) = _
    rw [difference_Y]
    exact step_scale theta_pos q.y (dy q.y.p q.w.p q.z.p)
  · change step _ (difference _ (W i)) = _
    rw [difference_W]
    exact step_scale theta_pos q.w (dw q.y.p q.w.p q.s.p)
  · cases b
    · change step _ (difference _ S) = _
      rw [difference_S]
      exact step_scale theta_pos q.s (ds q.w.p)
    · change step _ (difference _ Z) = _
      rw [difference_Z]
      exact step_scale theta_pos q.z (G q.y.p)

theorem actual_path (e : ℝ) (t : ℕ) :
    actual e t = expand (path e t) := by
  induction t with
  | zero =>
    funext i
    rcases i with i | (i | b)
    · simp [actual, run, initial, path, expand, groups, assemble, scale, start]
    · simp [actual, run, initial, path, expand, groups, assemble, scale, start]
    · cases b <;> simp [actual, run, initial, path, expand, groups, assemble, scale, start]
  | succ t ih =>
    unfold actual at ih ⊢
    rw [run, ih, path]
    funext i
    exact expand_step (path e t) i

theorem signed_Z (e : ℝ) (t : ℕ) :
    signedSum e t Z true = theta * (path e t).z.c1 := by
  rw [← score_actual, actual_path]
  rfl

theorem path_w_valid {e : ℝ} (he : 0 ≤ e ∧ e ≤ 1) (t : ℕ) :
    0 ≤ (path e t).w.p ∧ (path e t).w.p ≤ 1 := by
  have hv : Valid (actual e t (W 0)) :=
    run_valid difference (initial e) (initial_valid he) t (W 0)
  rw [actual_path] at hv
  exact hv.1

theorem initial_fixed (e e' : ℝ) (i : Player) (hi : i ≠ S) :
    initial e i = initial e' i := by
  rcases i with i | (i | b)
  · rfl
  · rfl
  · cases b
    · exact (hi rfl).elim
    · rfl

/- Exact startup. In particular the mixture of S survives round one,
   and Z has exactly zero signed totals after the first four rounds. -/
theorem start_idle (p : ℝ) : step (start p) 0 = start p := by
  simp [step, start, normalize]

theorem start_negative {a : ℝ} (ha : 0 < a) :
    step (start 1) (-a) = ⟨0, a, 0, a, 0⟩ := by
  simp [step, start, normalize, max_eq_right ha.le, ha]

theorem start_positive {a : ℝ} (ha : 0 < a) :
    step (start 0) a = ⟨1, 0, a, 0, a⟩ := by
  simp [step, start, normalize, max_eq_right ha.le, ha, div_self ha.ne']

theorem round_one {e : ℝ} (he : e < 1) :
    path e 1 = ⟨start 0, ⟨0, 1 - e, 0, 1 - e, 0⟩, start e, start 0⟩ := by
  have hy : dy 0 1 0 = 0 := by simp [dy]
  have hs : ds 1 = 0 := by simp [ds]
  have hw : step (start 1) (dw 0 1 e) = ⟨0, 1 - e, 0, 1 - e, 0⟩ := by
    have hd : dw 0 1 e = -(1 - e) := by
      rw [dw, endpoint_zero.2.1]
      ring
    rw [hd]
    exact start_negative (sub_pos.mpr he)
  change Frame.mk (step (start 0) (dy 0 1 0)) (step (start 1) (dw 0 1 e))
    (step (start e) (ds 1)) (step (start 0) (G 0)) = _
  simp only [hy, hs, hw, endpoint_zero.1, start_idle]

theorem round_two {e : ℝ} (he : 0 < e) (he' : e < 1) :
    path e 2 = ⟨start 0, ⟨e, 1 - e, e, 1 - e, e⟩,
      ⟨0, -e * (-3), 0, -e * (-3), (1 - e) * (-3)⟩, start 0⟩ := by
  have hy : dy 0 0 0 = 0 := by simp [dy]
  have hw : step ⟨0, 1 - e, 0, 1 - e, 0⟩ (dw 0 0 e) =
      ⟨e, 1 - e, e, 1 - e, e⟩ := by
    have hd : dw 0 0 e = e := by simp [dw]
    rw [hd]
    simp [step, normalize, max_eq_right (sub_nonneg.mpr he'.le), max_eq_right he.le]
  have hs : step (start e) (ds 0) =
      ⟨0, -e * (-3), 0, -e * (-3), (1 - e) * (-3)⟩ := by
    have hd : ds 0 = -3 := by norm_num [ds]
    have ha : 0 < -e * (-3) := mul_pos_of_neg_of_neg (by linarith) (by norm_num)
    have hb : (1 - e) * (-3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he'.le) (by norm_num)
    rw [hd]
    simp only [step, start, zero_add, max_eq_right ha.le, max_eq_left hb,
      normalize, add_zero, ha, ↓reduceIte, zero_div]
  change advance (path e 1) = _
  rw [round_one he']
  change Frame.mk (step (start 0) (dy 0 0 0)) (step ⟨0, 1 - e, 0, 1 - e, 0⟩ (dw 0 0 e))
    (step (start e) (ds 0)) (step (start 0) (G 0)) = _
  simp only [hy, hw, hs, endpoint_zero.1, start_idle]

theorem stay_left (q : State) (d : ℝ) (hp : q.p = 0) (hr : q.r1 = 0) (hd : d ≤ 0) :
    (step q d).p = 0 ∧ (step q d).r1 = 0 := by
  simp [step, normalize, hp, hr, max_eq_left hd]

theorem s_inactive {e : ℝ} (he : 0 < e) (he' : e < 1) (t : ℕ) (ht : 2 ≤ t) :
    (path e t).s.p = 0 ∧ (path e t).s.r1 = 0 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [round_two he he']
    exact ⟨rfl, rfl⟩
  | succ t _ ih =>
    have hw := (path_w_valid ⟨he.le, he'.le⟩ t).2
    have hd : ds (path e t).w.p ≤ 0 := by
      unfold ds
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hw)
    rw [path]
    exact stay_left _ _ ih.1 ih.2 hd

theorem round_three {e : ℝ} (he : 0 < e) (he' : e < 1) :
    (path e 3).y = ⟨1, 0, e ^ 2 * (1 - e), 0, e ^ 2 * (1 - e)⟩ ∧
    (path e 3).z = start 0 := by
  have hd : dy 0 e 0 = e ^ 2 * (1 - e) := by simp [dy, endpoint_zero.2.2]
  have hp : 0 < e ^ 2 * (1 - e) := mul_pos (pow_pos he 2) (sub_pos.mpr he')
  rw [show path e 3 = advance (path e 2) from rfl, round_two he he']
  change step (start 0) (dy 0 e 0) = _ ∧ step (start 0) (G 0) = _
  rw [hd, endpoint_zero.1, start_idle]
  exact ⟨start_positive hp, rfl⟩

theorem round_four_z {e : ℝ} (he : 0 < e) (he' : e < 1) :
    (path e 4).z = start 0 := by
  obtain ⟨hy, hz⟩ := round_three he he'
  change step (path e 3).z (G (path e 3).y.p) = start 0
  rw [hy, hz]
  change step (start 0) (G 1) = start 0
  rw [endpoint_one.1, start_idle]

/- The limiting two-step calculation uses all five state fields. In
   particular the lower bound concerns the unclipped signed total c1. -/
def hit : State := ⟨1, 0, 1, 0, 1⟩
def balanced (q : ℝ) : State := ⟨1 / 2, q, q, q, q⟩
def tilted (q : ℝ) : State :=
  ⟨1 / 2 + 1 / (4 * q), q - 1 / 2, q + 1 / 2, q - 1 / 2, q + 1 / 2⟩
def bump (q : ℝ) : ℝ := q + 1 / (4 * q)

theorem hit_first : step (start 0) 1 = hit := start_positive zero_lt_one

theorem hit_second : step hit (-1) = balanced 1 := by
  norm_num [step, hit, balanced, normalize, max_def]

theorem bump_ge {q : ℝ} (hq : 1 ≤ q) : 1 ≤ bump q := by
  have hp : 0 < q := by linarith
  unfold bump
  exact hq.trans (le_add_of_nonneg_right (by positivity))

theorem bump_sq {q : ℝ} (hq : 1 ≤ q) : q ^ 2 + 1 / 2 ≤ bump q ^ 2 := by
  have hp : 0 < q := by linarith
  have hb : bump q ^ 2 = q ^ 2 + 1 / 2 + (1 / (4 * q)) ^ 2 := by
    unfold bump
    field_simp
    ring
  rw [hb]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem balanced_plus {q : ℝ} (hq : 1 ≤ q) :
    step (balanced q) 1 = tilted q := by
  have hp : 0 < q := by linarith
  have ha : 0 < q - 1 / 2 := by linarith
  have hb : 0 < q + 1 / 2 := by linarith
  have h0 : q + -(1 / 2) * 1 = q - 1 / 2 := by ring
  have h1 : q + (1 - 1 / 2) * 1 = q + 1 / 2 := by ring
  have hn : normalize (1 / 2) (q - 1 / 2) (q + 1 / 2) =
      1 / 2 + 1 / (4 * q) := by
    rw [normalize, ite_eq_left (add_pos ha hb), show q - 1 / 2 + (q + 1 / 2) = 2 * q by ring]
    field_simp
    ring
  simp only [step, balanced, tilted, h0, h1, max_eq_right ha.le, max_eq_right hb.le, hn]

theorem tilted_minus {q : ℝ} (hq : 1 ≤ q) :
    step (tilted q) (-1) = balanced (bump q) := by
  have hp : 0 < bump q := lt_of_lt_of_le zero_lt_one (bump_ge hq)
  have h0 : q - 1 / 2 + -(1 / 2 + 1 / (4 * q)) * (-1) = bump q := by
    unfold bump
    ring
  have h1 : q + 1 / 2 + (1 - (1 / 2 + 1 / (4 * q))) * (-1) = bump q := by
    unfold bump
    ring
  have hn : normalize (1 / 2 + 1 / (4 * q)) (bump q) (bump q) = 1 / 2 := by
    rw [normalize, ite_eq_left (add_pos hp hp), div_eq_iff (add_pos hp hp).ne']
    ring
  simp only [step, tilted, balanced, h0, h1, max_eq_right hp.le, hn]

/- j counts pairs after the initial pair, so the two corresponding
   prefix lengths are 6 + 2*j and 7 + 2*j. -/
def pairValue : ℕ → ℝ
  | 0 => 1
  | j + 1 => bump (pairValue j)

theorem pairValue_lower (j : ℕ) :
    1 ≤ pairValue j ∧ 1 + (j : ℝ) / 2 ≤ pairValue j ^ 2 := by
  induction j with
  | zero => norm_num [pairValue]
  | succ j ih =>
    rw [pairValue]
    refine ⟨bump_ge ih.1, ?_⟩
    push_cast
    linarith [ih.2, bump_sq ih.1]

theorem pairValue_margin (j t : ℕ) (ht : t ≤ 7 + 2 * j) :
    Real.sqrt (t : ℝ) / 4 < pairValue j := by
  obtain ⟨h1, h2⟩ := pairValue_lower j
  have ht' : (t : ℝ) ≤ 7 + 2 * (j : ℝ) := by exact_mod_cast ht
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hlt : (t : ℝ) < (4 * pairValue j) ^ 2 := by nlinarith
  by_contra h
  have hu : 4 * pairValue j ≤ Real.sqrt (t : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ 4 * pairValue j by linarith) hu 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  exact (not_le.mpr hlt) hsq

open Filter
open scoped Topology

abbrev small : Filter ℝ := 𝓝[>] (0 : ℝ)

theorem small_id : Tendsto (fun e : ℝ => e) small (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem small_window : ∀ᶠ e in small, 0 < e ∧ e < 1 := by
  have h : ∀ᶠ e in small, 0 < e := self_mem_nhdsWithin
  exact h.and (small_id.eventually (Iio_mem_nhds zero_lt_one))

/- Only the new mass at the limiting response is required to be positive.
   Neither the initial mass nor a bound uniform in the horizon is used. -/
theorem normalize_limit {a b : ℝ → ℝ} {x y : ℝ} (p : ℝ → ℝ) (r : ℝ)
    (ha : Tendsto a small (𝓝 x)) (hb : Tendsto b small (𝓝 y)) (h : 0 < x + y) :
    Tendsto (fun e => normalize (p e) (a e) (b e)) small (𝓝 (normalize r x y)) := by
  have hr : normalize r x y = y / (x + y) := by rw [normalize, ite_eq_left h]
  rw [hr]
  refine (hb.div (ha.add hb) h.ne').congr' ?_
  filter_upwards [(ha.add hb).eventually (Ioi_mem_nhds h)] with e he
  have hp : 0 < a e + b e := he
  change b e / (a e + b e) = normalize (p e) (a e) (b e)
  rw [normalize, ite_eq_left hp]

structure ResponseLimit (Q : ℝ → State) (q : State) : Prop where
  prob : Tendsto (fun e => (Q e).p) small (𝓝 q.p)
  clip0 : Tendsto (fun e => (Q e).r0) small (𝓝 q.r0)
  clip1 : Tendsto (fun e => (Q e).r1) small (𝓝 q.r1)
  sum0 : Tendsto (fun e => (Q e).c0) small (𝓝 q.c0)
  sum1 : Tendsto (fun e => (Q e).c1) small (𝓝 q.c1)

theorem response_four : ResponseLimit (fun e => (path e 4).z) (start 0) := by
  have hc (f : State → ℝ) :
      Tendsto (fun e => f (path e 4).z) small (𝓝 (f (start 0))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [small_window] with e he
    exact congrArg f (round_four_z he.1 he.2).symm
  exact ⟨hc State.p, hc State.r0, hc State.r1, hc State.c0, hc State.c1⟩

theorem response_step {Q : ℝ → State} {q : State} {D : ℝ → ℝ} {d : ℝ}
    (hq : ResponseLimit Q q) (hd : Tendsto D small (𝓝 d))
    (hp : 0 < (step q d).r0 + (step q d).r1) :
    ResponseLimit (fun e => step (Q e) (D e)) (step q d) := by
  have ha : Tendsto (fun e => -(Q e).p * D e) small (𝓝 (-q.p * d)) :=
    hq.prob.neg.mul hd
  have hb : Tendsto (fun e => (1 - (Q e).p) * D e) small (𝓝 ((1 - q.p) * d)) :=
    (tendsto_const_nhds.sub hq.prob).mul hd
  have hr : Tendsto (fun e => (step (Q e) (D e)).r0) small (𝓝 (step q d).r0) :=
    tendsto_const_nhds.max (hq.clip0.add ha)
  have hs : Tendsto (fun e => (step (Q e) (D e)).r1) small (𝓝 (step q d).r1) :=
    tendsto_const_nhds.max (hq.clip1.add hb)
  exact ⟨normalize_limit (fun e => (Q e).p) q.p hr hs hp,
    hr, hs, hq.sum0.add ha, hq.sum1.add hb⟩

theorem response_next {t : ℕ} {q : State} {d : ℝ}
    (hq : ResponseLimit (fun e => (path e t).z) q)
    (hd : Tendsto (fun e => G (path e t).y.p) small (𝓝 d))
    (hp : 0 < (step q d).r0 + (step q d).r1) :
    ResponseLimit (fun e => (path e (t + 1)).z) (step q d) :=
  response_step hq hd hp

theorem eventual_signed {t : ℕ} {q : State}
    (hq : ResponseLimit (fun e => (path e t).z) q)
    (hm : Real.sqrt (t : ℝ) / 4 < q.c1) :
    ∀ᶠ e in small, Real.sqrt (t : ℝ) / 16384 ≤ signedSum e t Z true := by
  filter_upwards [hq.sum1.eventually (Ioi_mem_nhds hm)] with e he
  have hl : Real.sqrt (t : ℝ) / 4 < (path e t).z.c1 := he
  rw [signed_Z]
  unfold theta
  linarith [Real.sqrt_nonneg (t : ℝ)]

end FE220


namespace FE220

open Filter
open scoped Topology

section Perturbation
set_option maxHeartbeats 1200000

/- An expansion records a convergent remainder after removing the
   constant and dividing by e. All equations are one-sided near zero. -/
def Expansion (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (r : ℝ → ℝ) (c : ℝ), Tendsto r small (𝓝 c) ∧
    ∀ᶠ e in small, f e = a + e * r e

theorem exp_const (a : ℝ) : Expansion (fun _ => a) a := by
  refine ⟨fun _ => 0, 0, tendsto_const_nhds, ?_⟩
  exact Eventually.of_forall fun e => by simp

theorem exp_id : Expansion (fun e => e) 0 := by
  refine ⟨fun _ => 1, 1, tendsto_const_nhds, ?_⟩
  exact Eventually.of_forall fun e => by simp

theorem exp_small {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f small (𝓝 a)) :
    Expansion (fun e => e * f e) 0 := by
  exact ⟨f, a, hf, Eventually.of_forall fun e => (zero_add (e * f e)).symm⟩

variable {f g' : ℝ → ℝ} {a b : ℝ}

theorem Expansion.toLimit (hf : Expansion f a) : Tendsto f small (𝓝 a) := by
  obtain ⟨r, c, hr, he⟩ := hf
  have hlim : Tendsto (fun e => a + e * r e) small (𝓝 (a + 0 * c)) :=
    tendsto_const_nhds.add (small_id.mul hr)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [he] with e h
  exact h.symm

theorem Expansion.revalue (hf : Expansion f a) (he : a = b) : Expansion f b := by
  subst b
  exact hf

theorem Expansion.replace (hf : Expansion f a) (he : ∀ᶠ e in small, g' e = f e) :
    Expansion g' a := by
  obtain ⟨r, c, hr, heq⟩ := hf
  refine ⟨r, c, hr, ?_⟩
  filter_upwards [he, heq] with e h₁ h₂
  exact h₁.trans h₂

theorem Expansion.pos (hf : Expansion f a) (ha : 0 < a) :
    ∀ᶠ e in small, 0 < f e :=
  hf.toLimit.eventually (Ioi_mem_nhds ha)

theorem Expansion.add (hf : Expansion f a) (hg : Expansion g' b) :
    Expansion (fun e => f e + g' e) (a + b) := by
  obtain ⟨r, c, hr, he⟩ := hf
  obtain ⟨s, d, hs, hj⟩ := hg
  refine ⟨fun e => r e + s e, c + d, hr.add hs, ?_⟩
  filter_upwards [he, hj] with e h₁ h₂
  rw [h₁, h₂]
  ring

theorem Expansion.sub (hf : Expansion f a) (hg : Expansion g' b) :
    Expansion (fun e => f e - g' e) (a - b) := by
  obtain ⟨r, c, hr, he⟩ := hf
  obtain ⟨s, d, hs, hj⟩ := hg
  refine ⟨fun e => r e - s e, c - d, hr.sub hs, ?_⟩
  filter_upwards [he, hj] with e h₁ h₂
  rw [h₁, h₂]
  ring

theorem Expansion.neg (hf : Expansion f a) : Expansion (fun e => -f e) (-a) := by
  simpa only [zero_sub] using (exp_const 0).sub hf

theorem Expansion.mul (hf : Expansion f a) (hg : Expansion g' b) :
    Expansion (fun e => f e * g' e) (a * b) := by
  have hl := hg.toLimit
  obtain ⟨r, c, hr, he⟩ := hf
  obtain ⟨s, d, hs, hj⟩ := hg
  refine ⟨fun e => r e * g' e + a * s e, c * b + a * d,
    (hr.mul hl).add (tendsto_const_nhds.mul hs), ?_⟩
  filter_upwards [he, hj] with e h₁ h₂
  rw [h₁, h₂]
  ring

theorem Expansion.sq (hf : Expansion f a) : Expansion (fun e => f e ^ 2) (a ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem Expansion.div (hf : Expansion f a) (hg : Expansion g' b) (hb : 0 < b) :
    Expansion (fun e => f e / g' e) (a / b) := by
  have hl := hg.toLimit
  have hp := hg.pos hb
  obtain ⟨r, c, hr, he⟩ := hf
  obtain ⟨s, d, hs, hj⟩ := hg
  have hn : Tendsto (fun e => r e * b - a * s e) small (𝓝 (c * b - a * d)) :=
    (hr.mul tendsto_const_nhds).sub (tendsto_const_nhds.mul hs)
  have hd : Tendsto (fun e => g' e * b) small (𝓝 (b * b)) :=
    hl.mul tendsto_const_nhds
  refine ⟨fun e => (r e * b - a * s e) / (g' e * b), (c * b - a * d) / (b * b),
    hn.div hd (mul_pos hb hb).ne', ?_⟩
  filter_upwards [he, hj, hp] with e h₁ h₂ h₃
  have hge : 0 < g' e := h₃
  field_simp
  rw [h₁, h₂]
  ring

theorem exp_complement : Expansion (fun e => 1 - e) 1 :=
  ((exp_const 1).sub exp_id).revalue (sub_zero _)

theorem Expansion.bernstein (hf : Expansion f a) (n : ℕ) (c : ℕ → ℝ) :
    Expansion (fun e => bern n (f e) c) (bern n a c) := by
  induction n generalizing c with
  | zero => exact exp_const (c 0)
  | succ n ih =>
    simp only [bern, mix]
    exact (((exp_const 1).sub hf).mul (ih c)).add (hf.mul (ih (fun k => c (k + 1))))

end Perturbation

section Motion
set_option maxHeartbeats 1200000

def LinearTerm (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Expansion r a ∧ ∀ᶠ e in small, f e = e * r e

def SquareTerm (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Expansion r a ∧ ∀ᶠ e in small, f e = e ^ 2 * r e

structure WPhase (t : ℕ) (A : ℝ) : Prop where
  prob : LinearTerm (fun e => (path e t).w.p) A
  left : Expansion (fun e => (path e t).w.r0) 1
  right : LinearTerm (fun e => (path e t).w.r1) A

structure YPhase (t : ℕ) (x u v : ℝ) : Prop where
  prob : Expansion (fun e => (path e t).y.p) x
  left : SquareTerm (fun e => (path e t).y.r0) u
  right : SquareTerm (fun e => (path e t).y.r1) v

def wDrive (t : ℕ) (e : ℝ) : ℝ := dw (path e t).y.p (path e t).w.p (path e t).s.p
def yDrive (t : ℕ) (e : ℝ) : ℝ := dy (path e t).y.p (path e t).w.p (path e t).z.p

theorem w_succ (e : ℝ) (t : ℕ) :
    (path e (t + 1)).w = step (path e t).w (wDrive t e) := rfl

theorem y_succ (e : ℝ) (t : ℕ) :
    (path e (t + 1)).y = step (path e t).y (yDrive t e) := rfl

theorem step_prob (q : State) (d : ℝ) :
    (step q d).p = normalize q.p (step q d).r0 (step q d).r1 := rfl

/- Pointwise clipping and normalization after factoring out e or e². -/
theorem move_w (q : State) (e d c : ℝ) (he : 0 < e) (hc : q.r1 = e * c)
    (ha : 0 < q.r0 + -q.p * (e * d)) (hb : 0 < c + (1 - q.p) * d) :
    let a := q.r0 + -q.p * (e * d)
    let b := c + (1 - q.p) * d
    (step q (e * d)).p = e * (b / (a + e * b)) ∧
    (step q (e * d)).r0 = a ∧ (step q (e * d)).r1 = e * b := by
  let a := q.r0 + -q.p * (e * d)
  let b := c + (1 - q.p) * d
  have h₀ : (step q (e * d)).r0 = a := max_eq_right ha.le
  have h₁ : (step q (e * d)).r1 = e * b := by
    change max 0 (q.r1 + (1 - q.p) * (e * d)) = e * b
    rw [hc, show e * c + (1 - q.p) * (e * d) = e * b by unfold b; ring]
    exact max_eq_right (mul_pos he hb).le
  refine ⟨?_, h₀, h₁⟩
  change (step q (e * d)).p = e * (b / (a + e * b))
  rw [step_prob, h₀, h₁, normalize, ite_eq_left (add_pos ha (mul_pos he hb)), mul_div_assoc]

theorem move_y (q : State) (e d u v : ℝ) (he : 0 < e)
    (hu : q.r0 = e ^ 2 * u) (hv : q.r1 = e ^ 2 * v)
    (ha : 0 < u + -q.p * d) (hb : 0 < v + (1 - q.p) * d) :
    let a := u + -q.p * d
    let b := v + (1 - q.p) * d
    (step q (e ^ 2 * d)).p = b / (a + b) ∧
    (step q (e ^ 2 * d)).r0 = e ^ 2 * a ∧ (step q (e ^ 2 * d)).r1 = e ^ 2 * b := by
  let a := u + -q.p * d
  let b := v + (1 - q.p) * d
  have h₀ : (step q (e ^ 2 * d)).r0 = e ^ 2 * a := by
    change max 0 (q.r0 + -q.p * (e ^ 2 * d)) = e ^ 2 * a
    rw [hu, show e ^ 2 * u + -q.p * (e ^ 2 * d) = e ^ 2 * a by unfold a; ring]
    exact max_eq_right (mul_pos (pow_pos he 2) ha).le
  have h₁ : (step q (e ^ 2 * d)).r1 = e ^ 2 * b := by
    change max 0 (q.r1 + (1 - q.p) * (e ^ 2 * d)) = e ^ 2 * b
    rw [hv, show e ^ 2 * v + (1 - q.p) * (e ^ 2 * d) = e ^ 2 * b by unfold b; ring]
    exact max_eq_right (mul_pos (pow_pos he 2) hb).le
  refine ⟨?_, h₀, h₁⟩
  change (step q (e ^ 2 * d)).p = b / (a + b)
  rw [step_prob, h₀, h₁, normalize_scale (pow_pos he 2), normalize, ite_eq_left (add_pos ha hb)]

theorem w_drive {t : ℕ} {x A : ℝ} (ht : 2 ≤ t) (hw : WPhase t A)
    (hy : Expansion (fun e => (path e t).y.p) x) :
    LinearTerm (wDrive t) (2 * A / 3 * H x) := by
  obtain ⟨a, ha, hpa⟩ := hw.prob
  have hh : Expansion (fun e => H (path e t).y.p) (H x) := hy.bernstein 9 h
  have hu := exp_id.mul ha.sq
  have hv := ((exp_const 2).mul ha).div (exp_const 3) (by norm_num)
  have hd := hu.neg.add ((hv.sub hu).mul hh)
  refine ⟨_, hd.revalue (by ring), ?_⟩
  filter_upwards [hpa, small_window] with e hp he
  have hw' : (path e t).w.p = e * a e := hp
  change dw (path e t).y.p (path e t).w.p (path e t).s.p = _
  rw [hw', (s_inactive he.1 he.2 t ht).1]
  exact dw_rescaled (path e t).y.p e (a e)

theorem advanceW {t : ℕ} {x A B : ℝ} (ht : 2 ≤ t) (hw : WPhase t A)
    (hy : Expansion (fun e => (path e t).y.p) x)
    (hB : A + 2 * A / 3 * H x = B) (hb : 0 < B) : WPhase (t + 1) B := by
  obtain ⟨d, hd, heq⟩ := w_drive ht hw hy
  obtain ⟨c, hc, hce⟩ := hw.right
  obtain ⟨a, ha, hpe⟩ := hw.prob
  have hp : Expansion (fun e => (path e t).w.p) 0 :=
    (exp_small ha.toLimit).replace hpe
  let r := fun e => (path e t).w.r0 + -(path e t).w.p * (e * d e)
  let s := fun e => c e + (1 - (path e t).w.p) * d e
  have hr : Expansion r 1 :=
    (hw.left.add (hp.neg.mul (exp_id.mul hd))).revalue (by ring)
  have hs : Expansion s B :=
    (hc.add (((exp_const 1).sub hp).mul hd)).revalue (by
      simpa only [sub_zero, one_mul] using hB)
  have hm : Expansion (fun e => r e + e * s e) 1 :=
    (hr.add (exp_id.mul hs)).revalue (by ring)
  have hv : Expansion (fun e => s e / (r e + e * s e)) B :=
    (hs.div hm zero_lt_one).revalue (div_one B)
  have hev : ∀ᶠ e in small, (path e (t + 1)).w.p = e * (s e / (r e + e * s e)) ∧
      (path e (t + 1)).w.r0 = r e ∧ (path e (t + 1)).w.r1 = e * s e := by
    filter_upwards [small_window, heq, hce, hr.pos zero_lt_one, hs.pos hb]
      with e h0 h1 h2 h3 h4
    rw [w_succ, h1]
    exact move_w (path e t).w e (d e) (c e) h0.1 h2 h3 h4
  exact ⟨⟨_, hv, hev.mono fun _ h => h.1⟩, hr.replace (hev.mono fun _ h => h.2.1),
    ⟨_, hs, hev.mono fun _ h => h.2.2⟩⟩

/- Only convergence of Z's probability is used here. The triple zero of
   dG makes the rescaled feedback e times a convergent function. -/
theorem y_drive {t : ℕ} {x A z : ℝ} (hw : WPhase t A)
    (hy : Expansion (fun e => (path e t).y.p) x)
    (hz : Tendsto (fun e => (path e t).z.p) small (𝓝 z))
    (hx : (3 * x - 1) * (3 * x - 2) = 0) :
    SquareTerm (yDrive t) (A ^ 2 * dH x) := by
  have h3 := (exp_const 3).mul hy
  have hprod := ((h3.sub (exp_const 1)).mul (h3.sub (exp_const 2))).revalue hx
  obtain ⟨b, c, hb, heq⟩ := hprod
  obtain ⟨a, ha, hpa⟩ := hw.prob
  have hp := ((exp_const (-5040)).add ((exp_const 105084).mul hy)).sub
    ((exp_const 105084).mul hy.sq)
  have hk := hp.div (exp_const 224) (by norm_num)
  have hfb := exp_small ((hz.mul (hb.pow 3)).mul hk.toLimit)
  have hh : Expansion (fun e => dH (path e t).y.p) (dH x) :=
    (hy.bernstein 8 (fun k => h (k + 1))).sub (hy.bernstein 8 h)
  have hm := (ha.sq.mul ((exp_const 1).sub (exp_id.mul ha))).mul hh
  refine ⟨_, (hfb.add hm).revalue (by ring), ?_⟩
  filter_upwards [heq, hpa] with e h1 h2
  have hbe : (3 * (path e t).y.p - 1) * (3 * (path e t).y.p - 2) = e * b e :=
    h1.trans (zero_add _)
  have hw' : (path e t).w.p = e * a e := h2
  change dy (path e t).y.p (path e t).w.p (path e t).z.p = _
  rw [hw']
  exact dy_rescaled (path e t).y.p e (a e) (b e) (path e t).z.p hbe

theorem advanceY {t : ℕ} {x u v D x' r s : ℝ} (hy : YPhase t x u v)
    (hd : SquareTerm (yDrive t) D) (hr : u + -x * D = r)
    (hs : v + (1 - x) * D = s) (hrp : 0 < r) (hsp : 0 < s)
    (hx : s / (r + s) = x') : YPhase (t + 1) x' r s := by
  obtain ⟨d, hD, heq⟩ := hd
  obtain ⟨l, hl, hel⟩ := hy.left
  obtain ⟨m, hm, hem⟩ := hy.right
  let a := fun e => l e + -(path e t).y.p * d e
  let b := fun e => m e + (1 - (path e t).y.p) * d e
  have ha : Expansion a r := (hl.add (hy.prob.neg.mul hD)).revalue hr
  have hb : Expansion b s := (hm.add (((exp_const 1).sub hy.prob).mul hD)).revalue hs
  have hp : Expansion (fun e => b e / (a e + b e)) x' :=
    (hb.div (ha.add hb) (add_pos hrp hsp)).revalue hx
  have hev : ∀ᶠ e in small, (path e (t + 1)).y.p = b e / (a e + b e) ∧
      (path e (t + 1)).y.r0 = e ^ 2 * a e ∧ (path e (t + 1)).y.r1 = e ^ 2 * b e := by
    filter_upwards [small_window, heq, hel, hem, ha.pos hrp, hb.pos hsp]
      with e h0 h1 h2 h3 h4 h5
    rw [y_succ, h1]
    exact move_y (path e t).y e (d e) (l e) (m e) h0.1 h2 h3 h4 h5
  exact ⟨hp.replace (hev.mono fun _ h => h.1), ⟨_, ha, hev.mono fun _ h => h.2.1⟩,
    ⟨_, hb, hev.mono fun _ h => h.2.2⟩⟩

theorem phaseW_two : WPhase 2 1 := by
  refine ⟨⟨_, exp_const 1, ?_⟩, exp_complement.replace ?_, ⟨_, exp_const 1, ?_⟩⟩
  · filter_upwards [small_window] with e he
    rw [round_two he.1 he.2, mul_one]
  · filter_upwards [small_window] with e he
    rw [round_two he.1 he.2]
  · filter_upwards [small_window] with e he
    rw [round_two he.1 he.2, mul_one]

theorem phaseW_three : WPhase 3 1 := by
  have hy : Expansion (fun e => (path e 2).y.p) 0 := by
    refine (exp_const 0).replace ?_
    filter_upwards [small_window] with e he
    rw [round_two he.1 he.2]
    rfl
  exact advanceW le_rfl phaseW_two hy (by norm_num [endpoint_zero.2.1]) zero_lt_one

theorem phaseY_three : YPhase 3 1 0 1 := by
  refine ⟨(exp_const 1).replace ?_, ⟨_, exp_const 0, ?_⟩, ⟨_, exp_complement, ?_⟩⟩
  · filter_upwards [small_window] with e he
    rw [(round_three he.1 he.2).1]
  · filter_upwards [small_window] with e he
    rw [(round_three he.1 he.2).1, mul_zero]
  · filter_upwards [small_window] with e he
    rw [(round_three he.1 he.2).1]

theorem drive_three : SquareTerm (yDrive 3) (-2) := by
  obtain ⟨a, ha, heq⟩ := phaseW_three.prob
  have hf := (ha.sq.mul ((exp_const 1).sub (exp_id.mul ha))).mul (exp_const (-2))
  refine ⟨_, hf.revalue (by norm_num), ?_⟩
  filter_upwards [small_window, heq] with e he hp
  obtain ⟨hy, hz⟩ := round_three he.1 he.2
  have hw : (path e 3).w.p = e * a e := hp
  change dy (path e 3).y.p (path e 3).w.p (path e 3).z.p =
    e ^ 2 * (a e ^ 2 * (1 - e * a e) * (-2))
  rw [hy, hw, hz]
  change dy 1 (e * a e) 0 = _
  rw [dy, endpoint_one.2.2, zero_mul, zero_add]
  ring

theorem phaseY_four : YPhase 4 (1 / 3) 2 1 :=
  advanceY phaseY_three drive_three (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem phaseW_four : WPhase 4 1 :=
  advanceW (by decide) phaseW_three phaseY_three.prob
    (by norm_num [endpoint_one.2.1]) zero_lt_one

end Motion

section Cycle
set_option maxHeartbeats 1200000

/- The exceptional first pair has the same driving differences as each
   later pair, with the first response starting from zero mass. -/
def beforePlus : ℕ → State
  | 0 => start 0
  | j + 1 => balanced (pairValue j)

def beforeMinus : ℕ → State
  | 0 => hit
  | j + 1 => tilted (pairValue j)

theorem plus_step (j : ℕ) : step (beforePlus j) 1 = beforeMinus j := by
  cases j with
  | zero => exact hit_first
  | succ j => exact balanced_plus (pairValue_lower j).1

theorem minus_step (j : ℕ) : step (beforeMinus j) (-1) = beforePlus (j + 1) := by
  cases j with
  | zero => exact hit_second
  | succ j => exact tilted_minus (pairValue_lower j).1

theorem plus_mass (j : ℕ) :
    0 < (step (beforePlus j) 1).r0 + (step (beforePlus j) 1).r1 := by
  rw [plus_step]
  cases j with
  | zero => norm_num [beforeMinus, hit]
  | succ j =>
    change 0 < pairValue j - 1 / 2 + (pairValue j + 1 / 2)
    linarith [(pairValue_lower j).1]

theorem minus_mass (j : ℕ) :
    0 < (step (beforeMinus j) (-1)).r0 + (step (beforeMinus j) (-1)).r1 := by
  rw [minus_step]
  change 0 < pairValue j + pairValue j
  linarith [(pairValue_lower j).1]

structure Stage (t : ℕ) (x u v : ℝ) (q : State) : Prop where
  response : ResponseLimit (fun e => (path e t).z) q
  motion : ∃ A : ℝ, 0 < A ∧ WPhase t A ∧ YPhase t x (u * A ^ 2) (v * A ^ 2)

abbrev PlusPhase (t j : ℕ) := Stage t (1 / 3) 2 1 (beforePlus j)
abbrev MinusPhase (t j : ℕ) := Stage t (2 / 3) (5 / 4) (5 / 2) (beforeMinus j)

theorem Stage.signal {t : ℕ} {x u v d : ℝ} {q : State} (hs : Stage t x u v q)
    (hx : G x = d) : Tendsto (fun e => G (path e t).y.p) small (𝓝 d) := by
  obtain ⟨A, _, _, hy⟩ := hs.motion
  rw [← hx]
  exact (hy.prob.bernstein 9 g).toLimit

theorem plus_next {t j : ℕ} (ht : 2 ≤ t) (hs : PlusPhase t j) :
    MinusPhase (t + 1) j := by
  have hz := response_next hs.response (Stage.signal hs values_left.1) (plus_mass j)
  rw [plus_step] at hz
  obtain ⟨A, hA, hw, hy⟩ := hs.motion
  have hd := y_drive hw hy.prob hs.response.prob (by norm_num)
  rw [values_left.2.2] at hd
  have hm : 0 < (5 / 4) * A ^ 2 + (5 / 2) * A ^ 2 := by positivity
  refine ⟨hz, ⟨A, hA, ?_, ?_⟩⟩
  · exact advanceW ht hw hy.prob (by rw [values_left.2.1]; ring) hA
  · exact advanceY hy hd (by ring) (by ring) (by positivity) (by positivity)
      (by rw [div_eq_iff hm.ne']; ring)

theorem minus_next {t j : ℕ} (ht : 2 ≤ t) (hs : MinusPhase t j) :
    PlusPhase (t + 1) (j + 1) := by
  have hz := response_next hs.response (Stage.signal hs values_right.1) (minus_mass j)
  rw [minus_step] at hz
  obtain ⟨A, hA, hw, hy⟩ := hs.motion
  have hd := y_drive hw hy.prob hs.response.prob (by norm_num)
  rw [values_right.2.2] at hd
  have hp : 0 < (5 / 4) * A := by positivity
  have hm : 0 < 2 * ((5 / 4) * A) ^ 2 + 1 * ((5 / 4) * A) ^ 2 := by positivity
  refine ⟨hz, ⟨(5 / 4) * A, hp, ?_, ?_⟩⟩
  · exact advanceW ht hw hy.prob (by rw [values_right.2.1]; ring) hp
  · exact advanceY hy hd (by ring) (by ring) (by positivity) (by positivity)
      (by rw [div_eq_iff hm.ne']; ring)

theorem plus_phase (j : ℕ) : PlusPhase (4 + 2 * j) j := by
  induction j with
  | zero =>
    refine ⟨response_four, ⟨1, zero_lt_one, phaseW_four, ?_⟩⟩
    simpa only [one_pow, mul_one] using phaseY_four
  | succ j ih =>
    have hp : 2 ≤ 4 + 2 * j := by omega
    have hn : 2 ≤ 4 + 2 * j + 1 := by omega
    rw [Nat.mul_succ]
    exact minus_next hn (plus_next hp ih)

theorem minus_phase (j : ℕ) : MinusPhase (4 + 2 * j + 1) j :=
  plus_next (t := 4 + 2 * j) (by omega) (plus_phase j)

theorem odd_margin (j : ℕ) :
    Real.sqrt ((4 + 2 * j + 1 : ℕ) : ℝ) / 4 < (beforeMinus j).c1 := by
  cases j with
  | zero => exact pairValue_margin 0 5 (by decide)
  | succ j =>
    change Real.sqrt ((4 + 2 * (j + 1) + 1 : ℕ) : ℝ) / 4 < pairValue j + 1 / 2
    have hm := pairValue_margin j (4 + 2 * (j + 1) + 1) (by omega)
    linarith

theorem even_margin (j : ℕ) :
    Real.sqrt ((4 + 2 * j + 1 + 1 : ℕ) : ℝ) / 4 < (beforePlus (j + 1)).c1 :=
  pairValue_margin j (4 + 2 * j + 1 + 1) (by omega)

end Cycle

section Prefix
set_option maxHeartbeats 1200000

/- Round t uses the profile after t-1 completed updates. -/
def gain (e : ℝ) (t : ℕ) (i : Player) (b : Bool) : ℝ :=
  let p := profile e (t - 1)
  utility p i b - mix (p i) (utility p i false) (utility p i true)

def bestGain (e : ℝ) (t : ℕ) (i : Player) : ℝ :=
  max (gain e t i false) (gain e t i true)

theorem gain_Z (e : ℝ) (t : ℕ) (b : Bool) :
    gain e (t + 1) Z b = theta * inc b (path e t).z.p (G (path e t).y.p) := by
  have hprof : profile e t =
      groups (path e t).y.p (path e t).w.p (path e t).s.p (path e t).z.p := by
    change (fun i => (actual e t i).p) = _
    rw [actual_path]
    exact expand_probs _
  simp only [gain, Nat.add_sub_cancel]
  rw [← inc_eq b (profile e t Z) (utility (profile e t) Z)]
  change inc b (profile e t Z) (difference (profile e t) Z) = _
  rw [hprof, difference_Z]
  change inc b (path e t).z.p (theta * G (path e t).y.p) = _
  cases b <;> simp [inc] <;> ring

theorem eventual_gain {t : ℕ} {q : State} {d : ℝ}
    (hq : ResponseLimit (fun e => (path e t).z) q)
    (hd : Tendsto (fun e => G (path e t).y.p) small (𝓝 d))
    (b : Bool) (hm : 1 / 3 < inc b q.p d) :
    ∀ᶠ e in small, 7 / 65536 ≤ bestGain e (t + 1) Z := by
  have hi : Tendsto (fun e => inc b (path e t).z.p (G (path e t).y.p))
      small (𝓝 (inc b q.p d)) := by
    cases b
    · exact hq.prob.neg.mul hd
    · exact (tendsto_const_nhds.sub hq.prob).mul hd
  filter_upwards [hi.eventually (Ioi_mem_nhds hm)] with e he
  have hl : 1 / 3 < inc b (path e t).z.p (G (path e t).y.p) := he
  have hb : 7 / 65536 ≤ gain e (t + 1) Z b := by
    rw [gain_Z]
    unfold theta
    linarith
  cases b
  · exact hb.trans (le_max_left _ _)
  · exact hb.trans (le_max_right _ _)

theorem plus_gain (j : ℕ) : 1 / 3 < inc true (beforePlus j).p 1 := by
  cases j <;> norm_num [inc, beforePlus, start, balanced]

theorem minus_gain (j : ℕ) : 1 / 3 < inc false (beforeMinus j).p (-1) := by
  cases j with
  | zero => norm_num [inc, beforeMinus, hit]
  | succ j =>
    have hp : 0 < pairValue j := lt_of_lt_of_le zero_lt_one (pairValue_lower j).1
    have hd : 0 < 1 / (4 * pairValue j) := by positivity
    change 1 / 3 < -(1 / 2 + 1 / (4 * pairValue j)) * (-1)
    linarith

def Good (e : ℝ) (t : ℕ) : Prop :=
  Real.sqrt (t : ℝ) / 16384 ≤ signedSum e t Z true ∧ 7 / 65536 ≤ bestGain e t Z

theorem eventual_odd (j : ℕ) : ∀ᶠ e in small, Good e (4 + 2 * j + 1) := by
  have h := plus_phase j
  exact (eventual_signed (minus_phase j).response (odd_margin j)).and
    (eventual_gain h.response (Stage.signal h values_left.1) true (plus_gain j))

theorem eventual_even (j : ℕ) : ∀ᶠ e in small, Good e (4 + 2 * j + 1 + 1) := by
  have h := minus_phase j
  have h' := minus_next (t := 4 + 2 * j + 1) (by omega) h
  exact (eventual_signed h'.response (even_margin j)).and
    (eventual_gain h.response (Stage.signal h values_right.1) false (minus_gain j))

theorem eventual_round (t : ℕ) (ht : 5 ≤ t) : ∀ᶠ e in small, Good e t := by
  by_cases hp : t % 2 = 0
  · have he : t = 4 + 2 * ((t - 6) / 2) + 1 + 1 := by omega
    rw [he]
    exact eventual_even _
  · have he : t = 4 + 2 * ((t - 5) / 2) + 1 := by omega
    rw [he]
    exact eventual_odd _

theorem eventual_prefix (T : ℕ) :
    ∀ᶠ e in small, ∀ t : ℕ, 5 ≤ t → t ≤ T → Good e t := by
  induction T with
  | zero =>
    refine Eventually.of_forall ?_
    intro e t ht hu
    omega
  | succ T ih =>
    by_cases hT : 5 ≤ T + 1
    · filter_upwards [ih, eventual_round (T + 1) hT] with e hpre hlast
      intro t ht hu
      rcases lt_or_eq_of_le hu with h | h
      · exact hpre t ht (Nat.le_of_lt_succ h)
      · rw [h]
        exact hlast
    · refine Eventually.of_forall ?_
      intro e t ht hu
      exact (hT (ht.trans hu)).elim

theorem fixed_horizon (T : ℕ) :
    ∃ e : ℝ, (0 < e ∧ e < 1) ∧ ∀ t : ℕ, 5 ≤ t → t ≤ T →
      Real.sqrt (t : ℝ) / 16384 ≤ signedSum e t Z true ∧
      signedSum e t Z true ≤ externalRegret e t Z ∧
      externalRegret e t Z ≤ Real.sqrt ((actual e t Z).r0 ^ 2 + (actual e t Z).r1 ^ 2) ∧
      7 / 65536 ≤ bestGain e t Z := by
  obtain ⟨e, he, hpre⟩ := (small_window.and (eventual_prefix T)).exists
  refine ⟨e, he, ?_⟩
  intro t ht hu
  have hg := hpre t ht hu
  exact ⟨hg.1, le_max_right _ _, regret_le_norm ⟨he.1.le, he.2.le⟩ t Z, hg.2⟩

theorem unbounded (B : ℝ) :
    ∃ T : ℕ, 5 ≤ T ∧ ∃ e : ℝ, (0 < e ∧ e < 1) ∧ B < externalRegret e T Z := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((16384 * B) ^ 2)
  let T := n + 5
  have ht : 5 ≤ T := by unfold T; omega
  have hnT : (16384 * B) ^ 2 < (T : ℝ) := by
    unfold T
    push_cast
    linarith
  have hs : B < Real.sqrt (T : ℝ) / 16384 := by
    by_contra h
    have hle : Real.sqrt (T : ℝ) ≤ 16384 * B := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (T : ℝ)) hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact (not_le.mpr hnT) hsq
  obtain ⟨e, he, hpre⟩ := fixed_horizon T
  have h := hpre T ht le_rfl
  exact ⟨T, ht, e, he, hs.trans_le (h.1.trans h.2.1)⟩

end Prefix

section PayoffRange
set_option maxHeartbeats 1200000

theorem mix_affine (L B p a b : ℝ) :
    mix p (L + B * a) (L + B * b) = L + B * mix p a b := by
  unfold mix
  ring

theorem draws_affine (L B : ℝ) {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) :
    draws p (fun a => L + B * f a) = L + B * draws p f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₀ := ih (fun i : Fin n => p i.succ) (fun a => f (adjoin false a))
    have h₁ := ih (fun i : Fin n => p i.succ) (fun a => f (adjoin true a))
    rw [draws, h₀, h₁, mix_affine, draws]

theorem independent_affine (L B : ℝ) (p : Player → ℝ) (f : (Player → Bool) → ℝ) :
    independent p (fun a => L + B * f a) = L + B * independent p f := by
  simp only [independent, mix_affine, draws_affine]

def rangePayoff (L B : ℝ) (i : Player) (a : Player → Bool) : ℝ := L + B * payoff i a

theorem range_exact (L B : ℝ) :
    IsExact (rangePayoff L B) (fun a => L + B * potential a) := by
  intro i a b c
  rfl

theorem range_bounds (L B : ℝ) (hB : 0 ≤ B) (i : Player) (a : Player → Bool) :
    L ≤ rangePayoff L B i a ∧ rangePayoff L B i a ≤ L + B := by
  obtain ⟨h0, h1⟩ := payoff_range i a
  unfold rangePayoff
  exact ⟨le_add_of_nonneg_right (mul_nonneg hB h0),
    add_le_add le_rfl ((mul_le_mul_of_nonneg_left h1 hB).trans (mul_one B).le)⟩

def rangeUtility (L B : ℝ) (p : Player → ℝ) (i : Player) (b : Bool) : ℝ :=
  independent (Function.update p i (bit b)) (rangePayoff L B i)

def rangeDifference (L B : ℝ) (p : Player → ℝ) (i : Player) : ℝ :=
  rangeUtility L B p i true - rangeUtility L B p i false

def rangeActual (L B e : ℝ) : ℕ → Player → State :=
  run (rangeDifference L B) (initial e)

def rangeSigned (L B e : ℝ) (T : ℕ) (i : Player) (b : Bool) : ℝ :=
  ∑ t ∈ Finset.range T,
    let p := fun j => (rangeActual L B e t j).p
    rangeUtility L B p i b -
      mix (p i) (rangeUtility L B p i false) (rangeUtility L B p i true)

def rangeRegret (L B e : ℝ) (T : ℕ) (i : Player) : ℝ :=
  max (rangeSigned L B e T i false) (rangeSigned L B e T i true)

theorem range_utility (L B : ℝ) (p : Player → ℝ) (i : Player) (b : Bool) :
    rangeUtility L B p i b = L + B * utility p i b :=
  independent_affine L B (Function.update p i (bit b)) (payoff i)

theorem range_difference (L B : ℝ) (p : Player → ℝ) (i : Player) :
    rangeDifference L B p i = B * difference p i := by
  rw [rangeDifference, range_utility, range_utility, difference]
  ring

theorem range_actual (L B e : ℝ) (hB : 0 < B) (t : ℕ) :
    rangeActual L B e t = fun i => scale B (actual e t i) := by
  unfold rangeActual actual
  induction t with
  | zero =>
    funext i
    simp [run, start, scale]
  | succ t ih =>
    rw [run, ih]
    funext i
    rw [range_difference]
    exact step_scale hB (run difference (initial e) t i)
      (difference (fun j => (run difference (initial e) t j).p) i)

theorem range_signed (L B e : ℝ) (hB : 0 ≤ B) (T : ℕ) (i : Player) (b : Bool) :
    rangeSigned L B e T i b = B * signedSum e T i b := by
  rcases lt_or_eq_of_le hB with hp | he
  · have hscore : score (rangeActual L B e T i) b = rangeSigned L B e T i b := by
      unfold rangeActual rangeSigned
      rw [score_sum]
      refine Finset.sum_congr rfl ?_
      intro t _
      exact inc_eq b (rangeActual L B e t i).p
        (rangeUtility L B (fun j => (rangeActual L B e t j).p) i)
    rw [← hscore, range_actual L B e hp, ← score_actual]
    cases b <;> rfl
  · subst B
    rw [zero_mul]
    unfold rangeSigned
    refine Finset.sum_eq_zero ?_
    intro t _
    simp only [range_utility, zero_mul, add_zero, mix]
    ring

theorem range_regret (L B : ℝ) (hB : 0 ≤ B) (e : ℝ) (T : ℕ) (i : Player) :
    rangeRegret L B e T i = B * externalRegret e T i := by
  rw [rangeRegret, externalRegret, range_signed L B e hB, range_signed L B e hB]
  rcases le_total (signedSum e T i false) (signedSum e T i true) with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hB)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hB)]

end PayoffRange

section Lottery
set_option maxHeartbeats 1200000

/- The lottery uses n+1 fair actions for n digits. An agreement gives
   digit zero. Dropping the first action preserves the second action
   for the next comparison. -/
def fairBits (n : ℕ) : Fin n → ℝ := fun _ => 1 / 2

def pinned {n : ℕ} (i : Fin n) (b : Bool) : Fin n → ℝ :=
  fun j => if j = i then bit b else 1 / 2

def ConditionalMean {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (x : ℝ) : Prop :=
  ∀ (i : Fin (n + 1)) (b : Bool), draws (pinned i b) f = x

theorem pinned_head {n : ℕ} (b : Bool) (f : (Fin (n + 1) → Bool) → ℝ) :
    draws (pinned (0 : Fin (n + 1)) b) f =
      draws (fairBits n) (fun a => f (adjoin b a)) := by
  have ht : (fun j : Fin n => pinned (0 : Fin (n + 1)) b j.succ) = fairBits n := by
    funext j
    simp [pinned, fairBits]
  rw [draws, ht]
  cases b <;> simp [pinned, bit, mix]

theorem pinned_tail {n : ℕ} (i : Fin n) (b : Bool) (f : (Fin (n + 1) → Bool) → ℝ) :
    draws (pinned i.succ b) f =
      mix (1 / 2) (draws (pinned i b) (fun a => f (adjoin false a)))
        (draws (pinned i b) (fun a => f (adjoin true a))) := by
  have hh : pinned i.succ b 0 = 1 / 2 := by
    simp [pinned, (Fin.succ_ne_zero i).symm]
  have ht : (fun j : Fin n => pinned i.succ b j.succ) = pinned i b := by
    funext j
    simp [pinned]
  rw [draws, hh, ht]

theorem ConditionalMean.free {n : ℕ} {f : (Fin (n + 1) → Bool) → ℝ} {x : ℝ}
    (hf : ConditionalMean f x) : draws (fairBits (n + 1)) f = x := by
  have h₀ := hf 0 false
  have h₁ := hf 0 true
  rw [pinned_head] at h₀ h₁
  change mix (1 / 2) (draws (fairBits n) (fun a => f (adjoin false a)))
    (draws (fairBits n) (fun a => f (adjoin true a))) = x
  rw [h₀, h₁]
  unfold mix
  ring

theorem draws_mix {n : ℕ} (p : Fin n → ℝ) (q : ℝ) (f g : (Fin n → Bool) → ℝ) :
    draws p (fun a => mix q (f a) (g a)) = mix q (draws p f) (draws p g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [draws]
    rw [ih, ih]
    unfold mix
    ring

def lotBranch {n : ℕ} (b : Bool) (f g : (Fin (n + 1) → Bool) → ℝ)
    (a : Fin (n + 1) → Bool) : ℝ := if b = a 0 then f a else g a

def joinBits {n : ℕ} (f g : (Fin (n + 1) → Bool) → ℝ)
    (a : Fin (n + 1 + 1) → Bool) : ℝ :=
  lotBranch (a 0) f g (fun i => a i.succ)

theorem branch_mean {n : ℕ} {f g : (Fin (n + 1) → Bool) → ℝ} {x y : ℝ}
    (hf : ConditionalMean f x) (hg : ConditionalMean g y) (b : Bool) :
    draws (fairBits (n + 1)) (lotBranch b f g) = mix (1 / 2) x y := by
  have hf₀ := hf 0 false
  have hf₁ := hf 0 true
  have hg₀ := hg 0 false
  have hg₁ := hg 0 true
  rw [pinned_head] at hf₀ hf₁ hg₀ hg₁
  cases b
  · change mix (1 / 2) (draws (fairBits n) (fun a => f (adjoin false a)))
      (draws (fairBits n) (fun a => g (adjoin true a))) = _
    rw [hf₀, hg₁]
  · change mix (1 / 2) (draws (fairBits n) (fun a => g (adjoin false a)))
      (draws (fairBits n) (fun a => f (adjoin true a))) = _
    rw [hg₀, hf₁]
    unfold mix
    ring

theorem joinBits_mean {n : ℕ} {f g : (Fin (n + 1) → Bool) → ℝ} {x y : ℝ}
    (hf : ConditionalMean f x) (hg : ConditionalMean g y) :
    ConditionalMean (n := n + 1) (joinBits f g) (mix (1 / 2) x y) := by
  unfold ConditionalMean
  refine Fin.cases ?_ ?_
  · intro b
    rw [pinned_head]
    exact branch_mean hf hg b
  · intro i b
    rw [pinned_tail]
    change mix (1 / 2) (draws (pinned i b) (lotBranch false f g))
      (draws (pinned i b) (lotBranch true f g)) = _
    have hmix : (fun a => mix (1 / 2) (lotBranch false f g a) (lotBranch true f g a)) =
        (fun a => mix (1 / 2) (f a) (g a)) := by
      funext a
      unfold lotBranch
      cases ha : a 0 <;> norm_num [mix]
      ring
    rw [← draws_mix, hmix, draws_mix, hf i b, hg i b]

def lottery : (n : ℕ) → ℕ → (Fin (n + 1) → Bool) → ℝ
  | 0, m => fun _ => if m = 0 then 0 else 1
  | n + 1, m => joinBits (lottery n (min m (2 ^ n))) (lottery n (m - 2 ^ n))

theorem lottery_range (n m : ℕ) (a : Fin (n + 1) → Bool) :
    lottery n m a = 0 ∨ lottery n m a = 1 := by
  induction n generalizing m with
  | zero =>
    rw [lottery]
    split_ifs <;> simp
  | succ n ih =>
    rw [lottery]
    unfold joinBits lotBranch
    split_ifs <;> exact ih _ _

theorem lottery_mean (n m : ℕ) (hm : m ≤ 2 ^ n) :
    ConditionalMean (lottery n m) ((m : ℝ) / 2 ^ n) := by
  induction n generalizing m with
  | zero =>
    have hl : m ≤ 1 := by simpa using hm
    intro i b
    change mix (pinned i b 0) (if m = 0 then 0 else 1) (if m = 0 then 0 else 1) =
      (m : ℝ) / 2 ^ 0
    interval_cases m <;> norm_num [mix]
  | succ n ih =>
    rw [pow_succ] at hm
    have hl : min m (2 ^ n) ≤ 2 ^ n := min_le_right _ _
    have hr : m - 2 ^ n ≤ 2 ^ n := by omega
    have hs : min m (2 ^ n) + (m - 2 ^ n) = m := by
      rw [min_def]
      split <;> omega
    have hcalc (a b : ℕ) (hab : a + b = m) :
        mix (1 / 2) ((a : ℝ) / 2 ^ n) ((b : ℝ) / 2 ^ n) = (m : ℝ) / 2 ^ (n + 1) := by
      rw [← hab, Nat.cast_add, pow_succ]
      unfold mix
      field_simp
      ring
    have hmean := joinBits_mean (ih _ hl) (ih _ hr)
    rw [hcalc _ _ hs] at hmean
    rw [lottery]
    exact hmean

theorem code_as_nat_pow {v : ℝ} {k : ℤ} {n : ℕ} (hv : 0 ≤ v ∧ v ≤ 1)
    (hk : v = (k : ℝ) / 2 ^ n) :
    k.toNat ≤ 2 ^ n ∧ v = (k.toNat : ℝ) / 2 ^ n := by
  have hd : 0 < (2 : ℝ) ^ n := by positivity
  obtain ⟨hlo, hhi⟩ := hv
  rw [hk, le_div_iff₀ hd, zero_mul] at hlo
  have hn : 0 ≤ k := by exact_mod_cast hlo
  have hcast : (k.toNat : ℝ) = (k : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  rw [← hcast] at hk
  rw [hk, div_le_iff₀ hd, one_mul] at hhi
  exact ⟨by exact_mod_cast hhi, hk⟩

theorem code_as_nat {v : ℝ} {k : ℤ} (hv : 0 ≤ v ∧ v ≤ 1)
    (hk : v = (k : ℝ) / 16777216) :
    k.toNat ≤ 2 ^ 24 ∧ v = (k.toNat : ℝ) / 2 ^ 24 := by
  have hpow : (2 : ℝ) ^ 24 = 16777216 := by norm_num
  rw [← hpow] at hk
  exact code_as_nat_pow (n := 24) hv hk

def amount39 (a : Player → Bool) : ℕ :=
  (tableCode (ones (fun i => a (Y i))) (ones (fun i => a (W i))) (a S) (a Z)).toNat

theorem amount39_spec (a : Player → Bool) :
    amount39 a ≤ 2 ^ 24 ∧ potential a = (amount39 a : ℝ) / 2 ^ 24 := by
  unfold amount39 potential
  exact code_as_nat (payoff_range Z a) (table_code (ones (fun i => a (Y i)))
    (ones (fun i => a (W i))) (a S) (a Z))

end Lottery

section BinaryGame
set_option maxHeartbeats 1200000

/- Keep the certified code width symbolic when checking the game laws.
   The equality to 24 is used for the cardinality calculation. This avoids
   evaluating the binary recursions on a concrete depth during conversion. -/
theorem code_width_exists :
    ∃ n : ℕ, n = 24 ∧ ∀ a : Player → Bool,
      amount39 a ≤ 2 ^ n ∧ potential a = (amount39 a : ℝ) / 2 ^ n :=
  ⟨24, rfl, amount39_spec⟩

def width39 : ℕ := code_width_exists.choose

theorem width39_eq : width39 = 24 := code_width_exists.choose_spec.1

theorem width39_spec (a : Player → Bool) :
    amount39 a ≤ 2 ^ width39 ∧ potential a = (amount39 a : ℝ) / 2 ^ width39 :=
  code_width_exists.choose_spec.2 a

abbrev fairCount : ℕ := width39 + 1

def event39 (a : Player → Bool) : (Fin fairCount → Bool) → ℝ :=
  lottery width39 (amount39 a)

theorem event39_mean (a : Player → Bool) :
    ConditionalMean (n := width39) (event39 a) (potential a) := by
  obtain ⟨hle, heq⟩ := width39_spec a
  rw [heq]
  exact lottery_mean width39 (amount39 a) hle

abbrev Player39 := Player ⊕ Fin fairCount

def combine39 {α : Type} (p : Player → α) (q : Fin fairCount → α) : Player39 → α
  | .inl i => p i
  | .inr j => q j

def potential39 (a : Player39 → Bool) : ℝ :=
  event39 (fun i => a (.inl i)) (fun j => a (.inr j))

def payoff39 (_i : Player39) (a : Player39 → Bool) : ℝ := potential39 a

theorem payoff39_exact : IsExact payoff39 potential39 := by
  intro i a b c
  rfl

theorem payoff39_binary (i : Player39) (a : Player39 → Bool) :
    payoff39 i a = 0 ∨ payoff39 i a = 1 := by
  unfold payoff39 potential39 event39
  exact lottery_range width39 _ _

def independent39 (p : Player39 → ℝ) (f : (Player39 → Bool) → ℝ) : ℝ :=
  independent (fun i => p (.inl i)) (fun a =>
    draws (fun j : Fin fairCount => p (.inr j)) (fun b => f (combine39 a b)))

def utility39 (p : Player39 → ℝ) (i : Player39) (b : Bool) : ℝ :=
  independent39 (Function.update p i (bit b)) (payoff39 i)

def difference39 (p : Player39 → ℝ) (i : Player39) : ℝ :=
  utility39 p i true - utility39 p i false

theorem average39 (p : Player → ℝ) (q : Fin fairCount → ℝ) (i : Player39)
    (h : ∀ a, draws q (event39 a) = potential a) :
    independent39 (combine39 p q) (payoff39 i) = independent p potential := by
  simp only [independent39, payoff39, potential39, combine39]
  exact congrArg (independent p) (funext h)

theorem utility39_old (p : Player → ℝ) (i : Player) (b : Bool) :
    utility39 (combine39 p (fairBits fairCount)) (.inl i) b = utility p i b := by
  have hu : Function.update (combine39 p (fairBits fairCount)) (.inl i) (bit b) =
      combine39 (Function.update p i (bit b)) (fairBits fairCount) := by
    funext j
    cases j <;> simp [update_at, combine39]
  rw [utility39, hu]
  exact average39 (Function.update p i (bit b)) (fairBits fairCount) (.inl i)
    (fun a => (event39_mean a).free)

theorem utility39_new (p : Player → ℝ) (j : Fin fairCount) (b : Bool) :
    utility39 (combine39 p (fairBits fairCount)) (.inr j) b = independent p potential := by
  have hu : Function.update (combine39 p (fairBits fairCount)) (.inr j) (bit b) =
      combine39 p (pinned j b) := by
    funext i
    cases i <;> simp [update_at, combine39, pinned, fairBits]
  rw [utility39, hu]
  exact average39 p (pinned j b) (.inr j) (fun a => event39_mean a j b)

def initial39 (e : ℝ) : Player39 → ℝ := combine39 (initial e) (fairBits fairCount)

def actual39 (e : ℝ) : ℕ → Player39 → State := run difference39 (initial39 e)

def profile39 (e : ℝ) (t : ℕ) (i : Player39) : ℝ := (actual39 e t i).p

theorem initial39_fixed (e e' : ℝ) (i : Player39) (hi : i ≠ .inl S) :
    initial39 e i = initial39 e' i := by
  rcases i with i | j
  · change initial e i = initial e' i
    apply initial_fixed e e' i
    intro h
    subst i
    exact hi rfl
  · rfl

theorem initial39_valid {e : ℝ} (he : 0 ≤ e ∧ e ≤ 1) (i : Player39) :
    0 ≤ initial39 e i ∧ initial39 e i ≤ 1 := by
  rcases i with i | j
  · exact initial_valid he i
  · norm_num [initial39, combine39, fairBits]

/- At a simultaneous update the original players receive their old
   utility vectors. Every new player has zero difference, zero clips
   and so retains the initial fair mixture by the fallback rule. -/
theorem actual39_eq (e : ℝ) (t : ℕ) :
    actual39 e t = combine39 (actual e t) (fun _ => start (1 / 2)) := by
  induction t with
  | zero =>
    funext i
    cases i <;> rfl
  | succ t ih =>
    have hp : (fun j => (actual39 e t j).p) = combine39 (profile e t) (fairBits fairCount) := by
      rw [ih]
      funext j
      cases j <;> rfl
    funext i
    change step (actual39 e t i) (difference39 (fun j => (actual39 e t j).p) i) = _
    rw [hp, ih]
    rcases i with i | j
    · rw [difference39, utility39_old, utility39_old]
      rfl
    · rw [difference39, utility39_new, utility39_new, sub_self]
      exact start_idle (1 / 2)

theorem profile39_eq (e : ℝ) (t : ℕ) :
    profile39 e t = combine39 (profile e t) (fairBits fairCount) := by
  change (fun i => (actual39 e t i).p) = _
  rw [actual39_eq]
  funext i
  cases i <;> rfl

def signedSum39 (e : ℝ) (T : ℕ) (i : Player39) (b : Bool) : ℝ :=
  ∑ t ∈ Finset.range T, (utility39 (profile39 e t) i b -
    mix (profile39 e t i) (utility39 (profile39 e t) i false) (utility39 (profile39 e t) i true))

def externalRegret39 (e : ℝ) (T : ℕ) (i : Player39) : ℝ :=
  max (signedSum39 e T i false) (signedSum39 e T i true)

def gain39 (e : ℝ) (t : ℕ) (i : Player39) (b : Bool) : ℝ :=
  let p := profile39 e (t - 1)
  utility39 p i b - mix (p i) (utility39 p i false) (utility39 p i true)

def bestGain39 (e : ℝ) (t : ℕ) (i : Player39) : ℝ :=
  max (gain39 e t i false) (gain39 e t i true)

theorem score39_actual (e : ℝ) (T : ℕ) (i : Player39) (b : Bool) :
    score (actual39 e T i) b = signedSum39 e T i b := by
  unfold actual39 signedSum39
  rw [score_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  exact inc_eq b (profile39 e t i) (utility39 (profile39 e t) i)

theorem signedSum39_eq (e : ℝ) (T : ℕ) (i : Player) (b : Bool) :
    signedSum39 e T (.inl i) b = signedSum e T i b := by
  rw [← score39_actual, actual39_eq, ← score_actual]
  rfl

theorem externalRegret39_eq (e : ℝ) (T : ℕ) (i : Player) :
    externalRegret39 e T (.inl i) = externalRegret e T i := by
  simp only [externalRegret39, externalRegret, signedSum39_eq]

theorem bestGain39_eq (e : ℝ) (t : ℕ) (i : Player) :
    bestGain39 e t (.inl i) = bestGain e t i := by
  simp only [bestGain39, gain39, bestGain, gain, profile39_eq, utility39_old]
  rfl

theorem dyadic_limit : Tendsto (fun d : ℕ => (1 / 2 : ℝ) ^ d) atTop small := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  · exact Eventually.of_forall fun d => show 0 < (1 / 2 : ℝ) ^ d from pow_pos (by norm_num) d

theorem binary_prefix (T : ℕ) :
    ∃ e : ℝ, (0 < e ∧ e < 1) ∧ (∃ d : ℕ, e = (1 / 2 : ℝ) ^ d) ∧
      ∀ t : ℕ, 5 ≤ t → t ≤ T →
        Real.sqrt (t : ℝ) / 16384 ≤ signedSum e t Z true ∧
        7 / 65536 ≤ bestGain e t Z ∧
        Real.sqrt (t : ℝ) / 16384 ≤ signedSum39 e t (.inl Z) true ∧
        signedSum39 e t (.inl Z) true ≤ externalRegret39 e t (.inl Z) ∧
        externalRegret39 e t (.inl Z) ≤ Real.sqrt ((actual39 e t (.inl Z)).r0 ^ 2 +
          (actual39 e t (.inl Z)).r1 ^ 2) ∧
        7 / 65536 ≤ bestGain39 e t (.inl Z) := by
  obtain ⟨d, he, hpre⟩ := (dyadic_limit.eventually (small_window.and (eventual_prefix T))).exists
  let e := (1 / 2 : ℝ) ^ d
  refine ⟨e, he, ⟨d, rfl⟩, ?_⟩
  intro t ht hu
  have hg : Good e t := hpre t ht hu
  rw [signedSum39_eq, externalRegret39_eq, actual39_eq, bestGain39_eq]
  exact ⟨hg.1, hg.2, hg.1, le_max_right _ _,
    regret_le_norm (e := e) ⟨he.1.le, he.2.le⟩ t Z, hg.2⟩

end BinaryGame

end FE220

open FE220

/- All constants, the player Z, and the game precede the choice of horizon.
   The fixed action true witnesses the signed lower bound. -/
set_option maxHeartbeats 1200000 in
theorem resolution :
    Fintype.card Player = 14 ∧ Fintype.card Bool = 2 ∧
    (∑ _i : Player, Fintype.card Bool) = 28 ∧
    IsExact payoff potential ∧
    (∀ i a, 0 ≤ payoff i a ∧ payoff i a ≤ 1) ∧
    (∀ i a, ∃ m : ℤ, payoff i a = (m : ℝ) / 16777216) ∧
    (∀ e e' i, i ≠ S → initial e i = initial e' i) ∧
    (∀ e : ℝ, 0 < e → e < 1 → initial e S = e ∧
      ∀ i, (0 ≤ initial e i ∧ initial e i ≤ 1) ∧
        actual e 0 i = start (initial e i) ∧
        ∀ t, Valid (actual e t i) ∧
          actual e (t + 1) i = step (actual e t i) (difference (profile e t) i)) ∧
    (∀ T : ℕ, 5 ≤ T → ∃ e : ℝ, (0 < e ∧ e < 1) ∧
      ∀ t : ℕ, 5 ≤ t → t ≤ T →
        Real.sqrt (t : ℝ) / 16384 ≤ signedSum e t Z true ∧
        signedSum e t Z true ≤ externalRegret e t Z ∧
        externalRegret e t Z ≤ Real.sqrt ((actual e t Z).r0 ^ 2 + (actual e t Z).r1 ^ 2) ∧
        7 / 65536 ≤ bestGain e t Z) ∧
    (∀ B : ℝ, ∃ T : ℕ, 5 ≤ T ∧ ∃ e : ℝ, (0 < e ∧ e < 1) ∧ B < externalRegret e T Z) ∧
    (¬ ∃ (C : ℝ) (d : ℕ), ∀ (e : ℝ) (T : ℕ), 0 < e → e < 1 → 5 ≤ T →
      externalRegret e T Z ≤ C * (28 : ℝ) ^ d) ∧
    (∀ L B : ℝ, 0 ≤ B →
      IsExact (rangePayoff L B) (fun a => L + B * potential a) ∧
      (∀ i a, L ≤ rangePayoff L B i a ∧ rangePayoff L B i a ≤ L + B) ∧
      ∀ e T i, rangeRegret L B e T i = B * externalRegret e T i) ∧
    (∀ F : ℕ → ℝ, ∃ T : ℕ, 5 ≤ T ∧ ∃ e : ℝ, (0 < e ∧ e < 1) ∧
      F (∑ _i : Player, Fintype.card Bool) < externalRegret e T Z) ∧
    Fintype.card Player39 = 39 ∧ (∑ _i : Player39, Fintype.card Bool) = 78 ∧
    IsExact payoff39 potential39 ∧
    (∀ i a, payoff39 i a = 0 ∨ payoff39 i a = 1) ∧
    (∀ (e e' : ℝ) (i : Player39), i ≠ .inl S → initial39 e i = initial39 e' i) ∧
    (∀ e : ℝ, 0 < e → e < 1 → initial39 e (.inl S) = e ∧
      ∀ i, (0 ≤ initial39 e i ∧ initial39 e i ≤ 1) ∧
        actual39 e 0 i = start (initial39 e i) ∧
        ∀ t, Valid (actual39 e t i) ∧
          actual39 e (t + 1) i = step (actual39 e t i) (difference39 (profile39 e t) i)) ∧
    (∀ e t, actual39 e t = combine39 (actual e t) (fun _ => start (1 / 2))) ∧
    (∀ T : ℕ, 5 ≤ T → ∃ e : ℝ, (0 < e ∧ e < 1) ∧ (∃ d : ℕ, e = (1 / 2 : ℝ) ^ d) ∧
      ∀ t : ℕ, 5 ≤ t → t ≤ T →
        Real.sqrt (t : ℝ) / 16384 ≤ signedSum e t Z true ∧
        7 / 65536 ≤ bestGain e t Z ∧
        Real.sqrt (t : ℝ) / 16384 ≤ signedSum39 e t (.inl Z) true ∧
        signedSum39 e t (.inl Z) true ≤ externalRegret39 e t (.inl Z) ∧
        externalRegret39 e t (.inl Z) ≤ Real.sqrt ((actual39 e t (.inl Z)).r0 ^ 2 +
          (actual39 e t (.inl Z)).r1 ^ 2) ∧
        7 / 65536 ≤ bestGain39 e t (.inl Z)) := by
  refine ⟨player_count, by simp, action_count, payoff_exact, payoff_range, payoff_dyadic,
    initial_fixed, ?_, fun T _ => fixed_horizon T, FE220.unbounded, ?_, ?_,
    fun F => FE220.unbounded (F (∑ _i : Player, Fintype.card Bool)),
    by simp [Player39, Player, Fintype.card_sum, fairCount, width39_eq],
    by simp [Player39, Player, Fintype.card_sum, fairCount, width39_eq],
    payoff39_exact, payoff39_binary, initial39_fixed, ?_, actual39_eq, fun T _ => binary_prefix T⟩
  · intro e he he'
    have hv := initial_valid (e := e) ⟨he.le, he'.le⟩
    refine ⟨rfl, ?_⟩
    intro i
    exact ⟨hv i, rfl, fun t => ⟨run_valid difference (initial e) hv t i, rfl⟩⟩
  · rintro ⟨C, d, h⟩
    obtain ⟨T, ht, e, he, hgt⟩ := FE220.unbounded (C * (28 : ℝ) ^ d)
    exact (not_le.mpr hgt) (h e T he.1 he.2 ht)
  · intro L B hB
    exact ⟨range_exact L B, range_bounds L B hB, range_regret L B hB⟩
  · intro e he he'
    have hv := initial39_valid (e := e) ⟨he.le, he'.le⟩
    refine ⟨rfl, ?_⟩
    intro i
    exact ⟨hv i, rfl, fun t => ⟨run_valid difference39 (initial39 e) hv t i, rfl⟩⟩

#print axioms resolution




