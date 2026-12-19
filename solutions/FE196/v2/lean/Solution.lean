
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FE196

/- A binary posterior is represented by its probability of state true.
   A finite posterior law is represented extensionally by its expectations
   against all real-valued tests. In particular, point indicators recover
   the mass at every posterior. -/
abbrev Payoff := ℝ → ℝ
abbrev Law := Payoff → ℝ

def unitProb (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

def tally {T : Type} : List T → (T → ℝ) → ℝ
  | [], _ => 0
  | t :: ts, f => f t + tally ts f

/- A finite martingale coupling, with the old posterior in the first
   coordinate and the new posterior in the second coordinate. -/
structure Atom where
  mass : ℝ
  p : ℝ
  q : ℝ
  nonneg : 0 ≤ mass
  old_valid : unitProb p
  new_valid : unitProb q

def pairMean (xs : List Atom) (f : ℝ → ℝ → ℝ) : ℝ :=
  tally xs (fun t => t.mass * f t.p t.q)

def Dominates (y x : Law) : Prop :=
  ∃ xs : List Atom,
    pairMean xs (fun _ _ => 1) = 1 ∧
    (∀ f : Payoff, pairMean xs (fun p _ => f p) = x f) ∧
    (∀ f : Payoff, pairMean xs (fun _ q => f q) = y f) ∧
    (∀ f : Payoff, pairMean xs (fun p q => f p * (q - p)) = 0)

def StrictlyDominates (y x : Law) : Prop :=
  Dominates y x ∧ ¬ Dominates x y

theorem strict_ne {x y : Law} (h : StrictlyDominates y x) : x ≠ y := by
  intro e
  subst y
  exact h.2 h.1

/- The quadratic test takes value zero at the fair prior and one at
   each fully revealing posterior. -/
def score (p : ℝ) : ℝ := (2 * p - 1) ^ 2

def tangent (p : ℝ) : ℝ := 4 * (2 * p - 1)

theorem quadratic_bound (xs : List Atom) :
    pairMean xs (fun p _ => score p) +
      pairMean xs (fun p q => tangent p * (q - p)) ≤
    pairMean xs (fun _ q => score q) := by
  induction xs with
  | nil => simp [pairMean, tally]
  | cons t ts ih =>
    simp only [pairMean, tally] at ih ⊢
    rw [add_add_add_comm]
    refine add_le_add ?_ ih
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ t.nonneg
    have hid : score t.q = score t.p + tangent t.p * (t.q - t.p) +
        4 * (t.q - t.p) ^ 2 := by
      unfold score tangent
      ring
    rw [hid]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

theorem moment_mono {x y : Law} (h : Dominates y x) : x score ≤ y score := by
  obtain ⟨xs, _, hx, hy, hm⟩ := h
  have hq := quadratic_bound xs
  rw [hx score, hy score, hm tangent, add_zero] at hq
  exact hq

/- Strategic definitions for two senders with arbitrary action types.
   Every action is chosen before the state. A unilateral deviation changes
   exactly one coordinate of the profile. -/
variable {A B : Type}

def Connected (X : A → B → Law) : Prop :=
  ∀ a b c d, Dominates (X c d) (X a b) →
    (∃ a', X a' b = X c d) ∧ (∃ b', X a b' = X c d)

def Equilibrium (X : A → B → Law) (u v : Payoff) (a : A) (b : B) : Prop :=
  (∀ a', X a' b u ≤ X a b u) ∧ (∀ b', X a b' v ≤ X a b v)

def welfare (u v : Payoff) (x : Law) : ℝ := x u + x v

def Maximizes (X : A → B → Law) (u v : Payoff) (c : A) (d : B) : Prop :=
  ∀ a b, welfare u v (X a b) ≤ welfare u v (X c d)

/- Uniqueness is imposed on the posterior law, allowing different
   profiles to implement that same law. -/
def UniqueOptimal (X : A → B → Law) (u v : Payoff) (c : A) (d : B) : Prop :=
  Maximizes X u v c d ∧
    ∀ a b, welfare u v (X a b) = welfare u v (X c d) → X a b = X c d

def Guarantee (X : A → B → Law) : Prop :=
  ∀ (u v : Payoff) (a : A) (b : B) (c : A) (d : B),
    Equilibrium X u v a b → UniqueOptimal X u v c d →
    ¬ StrictlyDominates (X c d) (X a b)

def WelfareBound (X : A → B → Law) : Prop :=
  ∀ (u v : Payoff) (a : A) (b : B) (c : A) (d : B),
    Equilibrium X u v a b → Dominates (X c d) (X a b) →
    welfare u v (X c d) ≤ welfare u v (X a b)

theorem bound_guarantee {X : A → B → Law} (h : WelfareBound X) :
    Guarantee X := by
  intro u v a b c d hn ho hs
  have he : X a b = X c d :=
    ho.2 a b (le_antisymm (ho.1 a b) (h u v a b c d hn hs.1))
  exact strict_ne hs he

theorem connected_bound {X : A → B → Law} (hc : Connected X) :
    WelfareBound X := by
  intro u v a b c d hn hd
  obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := hc a b c d hd
  have hu := hn.1 a'
  have hv := hn.2 b'
  rw [ha] at hu
  rw [hb] at hv
  exact add_le_add hu hv

theorem connected_suffices {X : A → B → Law} (hc : Connected X) :
    Guarantee X := bound_guarantee (connected_bound hc)

/- A common binary prior and finite-message experiment menus. The
   enumeration is exhaustive and has no repetitions. -/
structure Prior where
  w0 : ℝ
  w1 : ℝ
  nonneg0 : 0 ≤ w0
  nonneg1 : 0 ≤ w1
  total : w0 + w1 = 1

structure Menu (Action Message : Type) where
  available : Nonempty Action
  messages : List Message
  distinct : messages.Nodup
  exhaustive : ∀ m, m ∈ messages
  prob : Action → Bool → Message → ℝ
  nonneg : ∀ a s m, 0 ≤ prob a s m
  total : ∀ a s, tally messages (prob a s) = 1

/- State-weighted probabilities of the observed message pair are x and y.
   At a null event the prefactor is zero, so the chosen posterior there
   has no effect on any sender's expected payoff. -/
def bayes (f : Payoff) (x y : ℝ) : ℝ := (x + y) * f (y / (x + y))

variable {M N : Type}

/- Conditional independence is an admissible joint signal technology.
   The receiver observes both choices and both realized messages. -/
def play (π : Prior) (L : Menu A M) (R : Menu B N) (a : A) (b : B) : Law :=
  fun f => tally L.messages (fun m => tally R.messages (fun n =>
    bayes f (π.w0 * L.prob a false m * R.prob b false n)
      (π.w1 * L.prob a true m * R.prob b true n)))

theorem bayes_only_zero (f : Payoff) (x : ℝ) :
    bayes f x 0 = x * f 0 := by
  simp [bayes]

theorem bayes_only_one (f : Payoff) (y : ℝ) :
    bayes f 0 y = y * f 1 := by
  by_cases h : y = 0
  · simp [bayes, h]
  · simp [bayes, div_self h]

theorem bayes_equal (f : Payoff) (x : ℝ) :
    bayes f x x = (x + x) * f (1 / 2) := by
  by_cases h : x = 0
  · simp [bayes, h]
  · have hn : x + x ≠ 0 := by
      intro hz
      apply h
      linarith
    have hr : x / (x + x) = (1 : ℝ) / 2 := (div_eq_iff hn).2 (by ring)
    unfold bayes
    rw [hr]

/- The line of posterior laws between no information and full revelation. -/
def slope (f : Payoff) : ℝ := (f 0 + f 1) / 2 - f (1 / 2)

def line (r : ℝ) : Law := fun f => f (1 / 2) + r * slope f

theorem line_score (r : ℝ) : line r score = r := by
  unfold line slope score
  ring

theorem line_dominance_le {a b : ℝ} (h : Dominates (line b) (line a)) :
    a ≤ b := by
  simpa only [line_score] using moment_mono h

/- Keep existing extreme posteriors fixed, split the additional mass
   equally between the extremes, and retain the remaining prior mass. -/
theorem line_spread {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Dominates (line b) (line a) := by
  have h0 : unitProb 0 := by norm_num [unitProb]
  have h1 : unitProb 1 := by norm_num [unitProb]
  have hh : unitProb (1 / 2) := by norm_num [unitProb]
  have ha2 : 0 ≤ a / 2 := by linarith
  have hd2 : 0 ≤ (b - a) / 2 := by linarith
  refine ⟨[⟨a / 2, 0, 0, ha2, h0, h0⟩,
    ⟨a / 2, 1, 1, ha2, h1, h1⟩,
    ⟨(b - a) / 2, 1 / 2, 0, hd2, hh, h0⟩,
    ⟨(b - a) / 2, 1 / 2, 1, hd2, hh, h1⟩,
    ⟨1 - b, 1 / 2, 1 / 2, sub_nonneg.mpr hb, hh, hh⟩], ?_, ?_, ?_, ?_⟩
  · simp only [pairMean, tally]
    ring
  · intro f
    simp only [pairMean, tally, line, slope]
    ring
  · intro f
    simp only [pairMean, tally, line, slope]
    ring
  · intro f
    simp only [pairMean, tally]
    ring

/- Full revelation being unprofitable bounds the payoff from every
   intermediate increase in revelation probability. -/
theorem line_payoff_bound {a b : ℝ} (f : Payoff) (hab : a ≤ b) (hb : b ≤ 1)
    (hf : line 1 f ≤ line a f) : line b f ≤ line a f := by
  by_cases he : a = 1
  · have hba : b = a := by linarith
    exact le_of_eq (congrArg (fun r => line r f) hba)
  have ha : a < 1 := lt_of_le_of_ne (le_trans hab hb) he
  unfold line at hf ⊢
  have hs : slope f ≤ 0 := by
    apply le_of_not_gt
    intro hp
    have hm := mul_lt_mul_of_pos_right ha hp
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_right hab hs)

inductive Move where
  | quiet
  | toss
  | reveal

def rate : Move → ℝ
  | .quiet => 0
  | .toss => 1 / 2
  | .reveal => 1

theorem rate_valid (a : Move) : unitProb (rate a) := by
  cases a <;> norm_num [unitProb, rate]

def chance (a : Move) (s : Bool) : Option Bool → ℝ
  | none => 1 - rate a
  | some t => if t = s then rate a else 0

def erasureMenu : Menu Move (Option Bool) where
  available := ⟨.quiet⟩
  messages := [none, some false, some true]
  distinct := by simp
  exhaustive := by
    intro m
    cases m with
    | none => simp
    | some t => cases t <;> simp
  prob := chance
  nonneg := by
    intro a s m
    cases m with
    | none => exact sub_nonneg.mpr (rate_valid a).2
    | some t =>
      change 0 ≤ (if t = s then rate a else 0)
      split
      · exact (rate_valid a).1
      · exact le_rfl
  total := by
    intro a s
    cases s <;> simp [tally, chance] <;> ring

def fair : Prior where
  w0 := 1 / 2
  w1 := 1 / 2
  nonneg0 := by norm_num
  nonneg1 := by norm_num
  total := by norm_num

def level (a b : Move) : ℝ := 1 - (1 - rate a) * (1 - rate b)

def table (a b : Move) : Law := line (level a b)

theorem level_valid (a b : Move) : unitProb (level a b) := by
  cases a <;> cases b <;> norm_num [unitProb, level, rate]

theorem level_left (b : Move) : level .reveal b = 1 := by
  simp [level, rate]

theorem level_right (a : Move) : level a .reveal = 1 := by
  simp [level, rate]

/- Derive the law from the two conditional kernels and Bayes' rule. -/
theorem play_table : play fair erasureMenu erasureMenu = table := by
  funext a b f
  simp only [play, fair, erasureMenu, tally]
  simp [chance, bayes_equal, bayes_only_zero, bayes_only_one,
    table, level, line, slope]
  ring

theorem table_bound : WelfareBound table := by
  intro u v a b c d hn hd
  have hab : level a b ≤ level c d := line_dominance_le hd
  have hb := (level_valid c d).2
  have hu : line 1 u ≤ line (level a b) u := by
    simpa only [table, level_left] using hn.1 Move.reveal
  have hv : line 1 v ≤ line (level a b) v := by
    simpa only [table, level_right] using hn.2 Move.reveal
  exact add_le_add (line_payoff_bound u hab hb hu) (line_payoff_bound v hab hb hv)

theorem toss_strict :
    StrictlyDominates (table .toss .toss) (table .quiet .quiet) := by
  constructor
  · unfold table
    apply line_spread <;> norm_num [level, rate]
  · intro h
    have he : level .toss .toss ≤ level .quiet .quiet := line_dominance_le h
    norm_num [level, rate] at he

theorem table_disconnected : ¬ Connected table := by
  intro hc
  obtain ⟨a, ha⟩ := (hc .quiet .quiet .toss .toss toss_strict.1).1
  have he := congrFun ha score
  simp only [table, line_score] at he
  cases a <;> norm_num [level, rate] at he




/- The three posterior masses are displayed explicitly. Their support is
   finite, so arbitrary real tests cover all admissible posterior payoffs.
   Every coupling of these laws is supported on the finite product of
   their supports, as required by the finite martingale definition. -/
theorem erasure_formula (a b : Move) (f : Payoff) :
    play fair erasureMenu erasureMenu a b f =
      (1 - level a b) * f (1 / 2) +
      level a b / 2 * f 0 + level a b / 2 * f 1 := by
  rw [play_table]
  unfold table line slope
  ring

theorem erasure_plausible (a b : Move) :
    play fair erasureMenu erasureMenu a b (fun _ => 1) = 1 ∧
    play fair erasureMenu erasureMenu a b (fun p => p) = fair.w1 := by
  constructor
  · rw [erasure_formula]
    ring
  · rw [erasure_formula]
    change (1 - level a b) * (1 / 2) + level a b / 2 * 0 +
      level a b / 2 * 1 = 1 / 2
    ring

/- The guarantee is nonvacuous even at the profile from which the
   strictly more informative toss-toss outcome is unavailable. -/
def silencePayoff (p : ℝ) : ℝ := -score p

theorem quiet_example :
    Equilibrium table silencePayoff silencePayoff .quiet .quiet ∧
    UniqueOptimal table silencePayoff silencePayoff .quiet .quiet := by
  have hv (a b : Move) : table a b silencePayoff = -level a b := by
    unfold table line slope silencePayoff score
    ring
  have hz : level .quiet .quiet = 0 := by norm_num [level, rate]
  have hmax (a b : Move) :
      table a b silencePayoff ≤ table .quiet .quiet silencePayoff := by
    simp only [hv, hz]
    exact neg_le_neg (level_valid a b).1
  constructor
  · exact ⟨fun a => hmax a .quiet, fun b => hmax .quiet b⟩
  · constructor
    · intro a b
      exact add_le_add (hmax a b) (hmax a b)
    · intro a b h
      simp only [welfare, hv] at h
      have he : level a b = level .quiet .quiet := by linarith
      exact congrArg line he

/- Equality in the quadratic bound forces the two coordinates of each
   positive-mass atom to agree. This establishes antisymmetry on laws. -/
theorem tight_quadratic (xs : List Atom) (f : Payoff)
    (he : pairMean xs (fun p _ => score p) +
      pairMean xs (fun p q => tangent p * (q - p)) =
      pairMean xs (fun _ q => score q)) :
    pairMean xs (fun p _ => f p) = pairMean xs (fun _ q => f q) := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have hb := quadratic_bound ts
    have hp : 0 ≤ t.mass * (t.q - t.p) ^ 2 :=
      mul_nonneg t.nonneg (sq_nonneg _)
    have hid : t.mass * score t.p +
        t.mass * (tangent t.p * (t.q - t.p)) +
        4 * (t.mass * (t.q - t.p) ^ 2) = t.mass * score t.q := by
      unfold score tangent
      ring
    simp only [pairMean, tally] at he hb ih ⊢
    have hz : t.mass * (t.q - t.p) ^ 2 = 0 := by
      linarith only [he, hb, hp, hid]
    have hf : t.mass * f t.p = t.mass * f t.q := by
      rcases mul_eq_zero.mp hz with hm | hs
      · simp [hm]
      · rw [pow_two] at hs
        have hdiff : t.q - t.p = 0 := (mul_eq_zero.mp hs).elim id id
        rw [sub_eq_zero.mp hdiff]
    rw [hf, ih (by linarith only [he, hz, hid])]

theorem dominance_antisymm {x y : Law}
    (h : Dominates y x) (hr : Dominates x y) : x = y := by
  have he := le_antisymm (moment_mono h) (moment_mono hr)
  obtain ⟨xs, _, hx, hy, hm⟩ := h
  funext f
  rw [← hx f, ← hy f]
  refine tight_quadratic xs f ?_
  rw [hx score, hy score, hm tangent, add_zero]
  exact he

/- An alternative interpretation compares every welfare maximizer,
   including tied ones, with every pure equilibrium. -/
def EveryOptimum (X : A → B → Law) : Prop :=
  ∀ (u v : Payoff) (a : A) (b : B) (c : A) (d : B),
    Equilibrium X u v a b → Maximizes X u v c d →
    ¬ StrictlyDominates (X c d) (X a b)

theorem tally_zero {T : Type} (xs : List T) :
    tally xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp only [tally, ih, zero_add]

theorem play_zero (π : Prior) (L : Menu A M) (R : Menu B N) (a : A) (b : B) :
    play π L R a b (fun _ => 0) = 0 := by
  simp only [play, bayes, mul_zero, tally_zero]

/- Zero payoffs make all profiles equilibria and all outcomes optimal. -/
theorem every_optimum_iff (π : Prior) (L : Menu A M) (R : Menu B N) :
    EveryOptimum (play π L R) ↔
      ∀ a b c d, ¬ StrictlyDominates (play π L R c d) (play π L R a b) := by
  constructor
  · intro h a b c d
    refine h (fun _ => 0) (fun _ => 0) a b c d ?_ ?_
    · constructor
      · intro a'
        simp only [play_zero, le_refl]
      · intro b'
        simp only [play_zero, le_refl]
    · intro a' b'
      simp only [welfare, play_zero, le_refl]
  · intro h u v a b c d _ _
    exact h a b c d

theorem every_optimum_connected (π : Prior) (L : Menu A M) (R : Menu B N)
    (h : EveryOptimum (play π L R)) : Connected (play π L R) := by
  intro a b c d hd
  have hr : Dominates (play π L R a b) (play π L R c d) := by
    by_contra hn
    exact (every_optimum_iff π L R).mp h a b c d ⟨hd, hn⟩
  have he := dominance_antisymm hd hr
  exact ⟨⟨a, he⟩, ⟨b, he⟩⟩

theorem erasure_fails_every_optimum :
    ¬ EveryOptimum (play fair erasureMenu erasureMenu) := by
  intro h
  have hc := every_optimum_connected fair erasureMenu erasureMenu h
  rw [play_table] at hc
  exact table_disconnected hc

/- The pilot quantifies over arbitrary expected posterior payoffs and
   imposes uniqueness on the maximizing law. The welfare bound actually
   holds without imposing uniqueness. -/
theorem erasure_counterexample :
    Guarantee (play fair erasureMenu erasureMenu) ∧
    ¬ Connected (play fair erasureMenu erasureMenu) := by
  rw [play_table]
  exact ⟨bound_guarantee table_bound, table_disconnected⟩

end FE196
end

open FE196

/- Disproof of necessity in the pilot formulation of the question
   attributed to Emir Kamenica (2019). A binary state, two senders and
   independent finite-message experiments constitute an admissible
   instance of the feasible signal environments. The final conjunct
   witnesses an equilibrium and a unique collusive outcome explicitly. -/
theorem resolution :
    ∃ (A B M N : Type) (π : Prior) (L : Menu A M) (R : Menu B N),
      Guarantee (play π L R) ∧
      ¬ FE196.Connected (play π L R) ∧
      ∃ (u v : Payoff) (a : A) (b : B),
        Equilibrium (play π L R) u v a b ∧
        UniqueOptimal (play π L R) u v a b := by
  refine ⟨Move, Move, Option Bool, Option Bool, fair,
    erasureMenu, erasureMenu, erasure_counterexample.1,
    erasure_counterexample.2, ?_⟩
  rw [play_table]
  exact ⟨silencePayoff, silencePayoff, .quiet, .quiet, quiet_example⟩

#print axioms resolution
