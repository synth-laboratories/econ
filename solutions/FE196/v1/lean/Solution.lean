
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! FE-196. The competitive persuasion question attributed to Kamenica (2019).
We use three states and two senders. Finite distributions are represented by
integration against arbitrary real test functions, so equality is equality of
laws, including when several messages have the same posterior. -/

namespace FE196

structure Belief where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  total : a + b + c = 1

abbrev Value := Belief → ℝ
abbrev Law := Value → ℝ

/-- A finite nonnegative measure, expressed by its integration functional. -/
inductive Atomic {α : Type} : ((α → ℝ) → ℝ) → Prop where
  | point (x : α) : Atomic (fun f => f x)
  | plus {μ ν : (α → ℝ) → ℝ} : Atomic μ → Atomic ν →
      Atomic (fun f => μ f + ν f)
  | scale (t : ℝ) {μ : (α → ℝ) → ℝ} : 0 ≤ t → Atomic μ →
      Atomic (fun f => t * μ f)

theorem Atomic.integral_add {α : Type} {μ : (α → ℝ) → ℝ} (h : Atomic μ)
    (f g : α → ℝ) : μ (fun x => f x + g x) = μ f + μ g := by
  induction h with
  | point x => rfl
  | plus _ _ ih ik =>
    exact (congrArg₂ (fun a b : ℝ => a + b) ih ik).trans (add_add_add_comm _ _ _ _)
  | scale t _ _ ih =>
    exact (congrArg (fun a : ℝ => t * a) ih).trans (mul_add _ _ _)

theorem Atomic.monotone {α : Type} {μ : (α → ℝ) → ℝ} (h : Atomic μ)
    (f g : α → ℝ) (hfg : ∀ x, f x ≤ g x) : μ f ≤ μ g := by
  induction h with
  | point x => exact hfg x
  | plus _ _ ih ik => exact add_le_add ih ik
  | scale t ht _ ih => exact mul_le_mul_of_nonneg_left ih ht

def IsLaw (x : Law) : Prop := Atomic x ∧ x (fun _ => 1) = 1

def proj (a b c : ℝ) (q : Belief) : ℝ := a * q.a + b * q.b + c * q.c

/-- The first belief is the old one. Each coordinate of the increment is
multiplied by an arbitrary test function of the old belief. -/
def increment (u v w : Value) (t : Belief × Belief) : ℝ :=
  u t.1 * (t.2.a - t.1.a) + v t.1 * (t.2.b - t.1.b) + w t.1 * (t.2.c - t.1.c)

/-- Martingale coupling of the old law x and the new law y. The marginal
conditions give total mass one whenever x is a probability law. -/
def Spreads (y x : Law) : Prop :=
  ∃ J : ((Belief × Belief) → ℝ) → ℝ, Atomic J ∧
    (∀ f : Value, J (fun t => f t.1) = x f) ∧
    (∀ f : Value, J (fun t => f t.2) = y f) ∧
    (∀ u v w : Value, J (increment u v w) = 0)

def StrictlySpreads (y x : Law) : Prop := Spreads y x ∧ ¬ Spreads x y

theorem StrictlySpreads.ne {y x : Law} (h : StrictlySpreads y x) : x ≠ y := by
  intro e
  subst y
  exact h.2 h.1

/-- A martingale spread increases the second moment of every linear projection. -/
theorem spread_square {y x : Law} (h : Spreads y x) (a b c : ℝ) :
    x (fun q => (proj a b c q)^2) ≤ y (fun q => (proj a b c q)^2) := by
  obtain ⟨J, hJ, hx, hy, hm⟩ := h
  let l := proj a b c
  let u : Value := fun q => 2 * l q * a
  let v : Value := fun q => 2 * l q * b
  let w : Value := fun q => 2 * l q * c
  let f : Belief × Belief → ℝ := fun t => (l t.1)^2
  let g : Belief × Belief → ℝ := fun t => (l t.2)^2
  have hp : ∀ t, f t + increment u v w t ≤ g t := by
    intro t
    have he : g t = f t + increment u v w t + (l t.2 - l t.1)^2 := by
      dsimp [f, g, increment, u, v, w, l, proj]
      ring
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hi := hJ.monotone (fun t => f t + increment u v w t) g hp
  rw [hJ.integral_add f (increment u v w), hm u v w, add_zero] at hi
  calc
    x (fun q => (proj a b c q)^2) = J f := (hx (fun q => (l q)^2)).symm
    _ ≤ J g := hi
    _ = y (fun q => (proj a b c q)^2) := hy (fun q => (l q)^2)

/-- The common menu is A. A pure profile selects an element of A for each
sender. The outcome map will be constructed from the two signals below. -/
def Feasible {A : Type} (T : A × A → Law) (x : Law) : Prop :=
  ∃ s, T s = x

def ReachBoth {A : Type} (T : A × A → Law) (s : A × A) (y : Law) : Prop :=
  (∃ a, T (a, s.2) = y) ∧ (∃ b, T (s.1, b) = y)

def Connected {A : Type} (T : A × A → Law) : Prop :=
  ∀ s y, Feasible T y → Spreads y (T s) → ReachBoth T s y

def Nash {A : Type} (T : A × A → Law) (v w : Value) (s : A × A) : Prop :=
  (∀ a, T (a, s.2) v ≤ T s v) ∧ (∀ b, T (s.1, b) w ≤ T s w)

def welfare (v w : Value) (x : Law) : ℝ := x v + x w

/-- Uniqueness is required of the maximizing law only. -/
def UniqueOpt {A : Type} (T : A × A → Law) (v w : Value) (c : Law) : Prop :=
  Feasible T c ∧ ∀ x, Feasible T x → x ≠ c → welfare v w x < welfare v w c

def Guarantee {A : Type} (T : A × A → Law) : Prop :=
  ∀ (v w : Value) (c : Law), UniqueOpt T v w c →
    ∀ s, Nash T v w s → ¬ StrictlySpreads c (T s)

theorem no_strict_if_reachable {A : Type} {T : A × A → Law} {v w : Value}
    {c : Law} {s : A × A} (hc : UniqueOpt T v w c) (hs : Nash T v w s)
    (hr : ReachBoth T s c) : ¬ StrictlySpreads c (T s) := by
  intro h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hr
  have h₁ := hs.1 a
  have h₂ := hs.2 b
  rw [ha] at h₁
  rw [hb] at h₂
  exact (not_lt_of_ge (add_le_add h₁ h₂)) (hc.2 (T s) ⟨s, rfl⟩ h.ne)

theorem connected_sufficient {A : Type} {T : A × A → Law} (h : Connected T) :
    Guarantee T := by
  intro v w c hc s hs hstrict
  exact no_strict_if_reachable hc hs (h s c hc.1 hstrict.1) hstrict

/-- All real probability triples are allowed. -/
structure Lottery where
  n : ℝ
  m : ℝ
  r : ℝ
  hn : 0 ≤ n
  hm : 0 ≤ m
  hr : 0 ≤ r
  total : n + m + r = 1

def mix (d : Lottery) (N M R : Law) : Law :=
  fun v => d.n * N v + d.m * M v + d.r * R v

/-- A unique optimum represented as a mixture of three feasible laws must
coincide with one of them. This also covers zero mixture weights. -/
theorem unique_mix {A : Type} {T : A × A → Law} {v w : Value} {c N M R : Law}
    (hc : UniqueOpt T v w c) (hN : Feasible T N) (hM : Feasible T M)
    (hR : Feasible T R) (d : Lottery) (hd : c = mix d N M R) :
    c = N ∨ c = M ∨ c = R := by
  by_contra h
  have hn := hc.2 N hN (fun e => h (Or.inl e.symm))
  have hm := hc.2 M hM (fun e => h (Or.inr (Or.inl e.symm)))
  have hr := hc.2 R hR (fun e => h (Or.inr (Or.inr e.symm)))
  let z := max (welfare v w N) (max (welfare v w M) (welfare v w R))
  have hz : z < welfare v w c := max_lt hn (max_lt hm hr)
  have h₁ : welfare v w N ≤ z := le_max_left _ _
  have h₂ : welfare v w M ≤ z := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : welfare v w R ≤ z := le_trans (le_max_right _ _) (le_max_right _ _)
  apply (not_le_of_gt hz)
  calc
    welfare v w c = d.n * welfare v w N + d.m * welfare v w M + d.r * welfare v w R := by
      rw [hd]
      unfold welfare mix
      ring
    _ ≤ d.n * z + d.m * z + d.r * z :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ d.hn)
        (mul_le_mul_of_nonneg_left h₂ d.hm)) (mul_le_mul_of_nonneg_left h₃ d.hr)
    _ = (d.n + d.m + d.r) * z := by ring
    _ = z := by rw [d.total, one_mul]

end FE196


namespace FE196

noncomputable section

/-! The signal environment. Each message identifies both the selected report
and its cell. The two senders' draws are independent conditional on the state.
The menu contains all probability triples, including degenerate ones. -/

inductive State where
  | first | second | third

inductive Msg where
  | quiet | lower | upper | exact1 | exact2 | exact3

def sumMsg (f : Msg → ℝ) : ℝ :=
  f .quiet + f .lower + f .upper + f .exact1 + f .exact2 + f .exact3

abbrev Kernel (A : Type) := A → State → Msg → ℝ

def ValidSignal {A : Type} (K : Kernel A) : Prop :=
  (∀ a i z, 0 ≤ K a i z) ∧ (∀ a i, sumMsg (K a i) = 1)

def ConvexMenu {A : Type} (K : Kernel A) : Prop :=
  ∀ (a b : A) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ d : A, ∀ i z, K d i z = t * K a i z + (1 - t) * K b i z

/-- Silence, the partition {{1,2},{3}}, and full revelation have
state-independent selection probabilities n, m, and r respectively. -/
def signal (d : Lottery) : State → Msg → ℝ
  | _, .quiet => d.n
  | .first, .lower => d.m
  | .second, .lower => d.m
  | .third, .upper => d.m
  | .first, .exact1 => d.r
  | .second, .exact2 => d.r
  | .third, .exact3 => d.r
  | _, _ => 0

theorem signal_valid : ValidSignal signal := by
  constructor
  · intro d i z
    cases i <;> cases z <;> simp [signal, d.hn, d.hm, d.hr]
  · intro d i
    cases i <;> simp [sumMsg, signal, d.total]

theorem signal_convex : ConvexMenu signal := by
  intro a b t ht hu
  have hv : 0 ≤ 1 - t := sub_nonneg.mpr hu
  let d : Lottery :=
    { n := t * a.n + (1 - t) * b.n
      m := t * a.m + (1 - t) * b.m
      r := t * a.r + (1 - t) * b.r
      hn := add_nonneg (mul_nonneg ht a.hn) (mul_nonneg hv b.hn)
      hm := add_nonneg (mul_nonneg ht a.hm) (mul_nonneg hv b.hm)
      hr := add_nonneg (mul_nonneg ht a.hr) (mul_nonneg hv b.hr)
      total := by
        calc
          _ = t * (a.n + a.m + a.r) + (1 - t) * (b.n + b.m + b.r) := by ring
          _ = 1 := by rw [a.total, b.total]; ring }
  refine ⟨d, ?_⟩
  intro i z
  cases i <;> cases z <;> simp [signal, d]

def prior : Belief :=
  ⟨1/3, 1/3, 1/3, by norm_num, by norm_num, by norm_num, by norm_num⟩

def pool : Belief :=
  ⟨1/2, 1/2, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

def sure1 : Belief :=
  ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

def sure2 : Belief :=
  ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

def sure3 : Belief :=
  ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

def average (p : Belief) (f : State → ℝ) : ℝ :=
  proj (f .first) (f .second) (f .third) p

/-- Conditional independence of the two selected signals. -/
def joint {A : Type} (K : Kernel A) (s : A × A) (x y : Msg) (i : State) : ℝ :=
  K s.1 i x * K s.2 i y

def mass {A : Type} (K : Kernel A) (s : A × A) (x y : Msg) : ℝ :=
  average prior (joint K s x y)

/-- Bayes' rule in unnormalized form, tested against every state payoff.
At a zero-probability message pair this imposes no posterior restriction. -/
def Bayes {A : Type} (K : Kernel A) (B : A × A → Msg → Msg → Belief) : Prop :=
  ∀ s x y (f : State → ℝ),
    mass K s x y * average (B s x y) f =
      average prior (fun i => joint K s x y i * f i)

/-- The receiver observes the selected profile and both messages. -/
def outcome {A : Type} (K : Kernel A) (B : A × A → Msg → Msg → Belief)
    (s : A × A) : Law :=
  fun v => sumMsg (fun x => sumMsg (fun y => mass K s x y * v (B s x y)))

def alone : Msg → Belief
  | .quiet => prior
  | .lower => pool
  | .upper => sure3
  | .exact1 => sure1
  | .exact2 => sure2
  | .exact3 => sure3

/-- On possible pairs the finest observed partition determines the posterior. -/
def decode (_s : Lottery × Lottery) : Msg → Msg → Belief
  | .quiet, y => alone y
  | .lower, .exact1 => sure1
  | .lower, .exact2 => sure2
  | .lower, _ => pool
  | .upper, _ => sure3
  | .exact1, _ => sure1
  | .exact2, _ => sure2
  | .exact3, _ => sure3

set_option maxHeartbeats 1500000 in
theorem signal_bayes : Bayes signal decode := by
  intro s x y f
  cases x <;> cases y <;>
    simp [mass, average, proj, joint, signal, decode, alone, prior, pool,
      sure1, sure2, sure3] <;> ring

def play : Lottery × Lottery → Law := outcome signal decode

def N : Law := fun v => v prior

def M : Law := fun v => (1/3) * (2 * v pool + v sure3)

def R : Law := fun v => (1/3) * (v sure1 + v sure2 + v sure3)

/-- The probabilities of the finest report in the pair of independent draws. -/
def combine (a b : Lottery) : Lottery where
  n := a.n * b.n
  m := a.n * b.m + a.m * (b.n + b.m)
  r := (a.n + a.m) * b.r + a.r * (b.n + b.m + b.r)
  hn := mul_nonneg a.hn b.hn
  hm := add_nonneg (mul_nonneg a.hn b.hm)
    (mul_nonneg a.hm (add_nonneg b.hn b.hm))
  hr := add_nonneg (mul_nonneg (add_nonneg a.hn a.hm) b.hr)
    (mul_nonneg a.hr (add_nonneg (add_nonneg b.hn b.hm) b.hr))
  total := by
    calc
      _ = (a.n + a.m + a.r) * (b.n + b.m + b.r) := by ring
      _ = 1 := by rw [a.total, b.total, one_mul]

/- Direct evaluation of the joint message distribution and the Bayes decoder. -/
set_option maxHeartbeats 2000000 in
theorem play_mix (s : Lottery × Lottery) :
    play s = mix (combine s.1 s.2) N M R := by
  funext v
  simp [play, outcome, sumMsg, mass, average, proj, joint, signal, decode,
    alone, prior, mix, combine, N, M, R]
  ring

theorem mixture_probability (d : Lottery) : IsLaw (mix d N M R) := by
  have hn : Atomic N := Atomic.point prior
  have hm : Atomic M :=
    Atomic.scale (1/3) (by norm_num)
      (Atomic.plus (Atomic.scale 2 (by norm_num) (Atomic.point pool))
        (Atomic.point sure3))
  have hr : Atomic R :=
    Atomic.scale (1/3) (by norm_num)
      (Atomic.plus (Atomic.plus (Atomic.point sure1) (Atomic.point sure2))
        (Atomic.point sure3))
  constructor
  · exact Atomic.plus (Atomic.plus (Atomic.scale d.n d.hn hn)
      (Atomic.scale d.m d.hm hm)) (Atomic.scale d.r d.hr hr)
  · calc
      _ = d.n + d.m + d.r := by dsimp [mix, N, M, R]; ring
      _ = 1 := d.total

theorem play_probability (s : Lottery × Lottery) : IsLaw (play s) := by
  rw [play_mix]
  exact mixture_probability _

theorem play_mean (s : Lottery × Lottery) (f : State → ℝ) :
    play s (fun q => average q f) = average prior f := by
  rw [play_mix]
  let d := combine s.1 s.2
  change mix d N M R (fun q => average q f) = average prior f
  calc
    _ = (d.n + d.m + d.r) * average prior f := by
      dsimp [mix, N, M, R, average, proj, prior, pool, sure1, sure2, sure3]
      ring
    _ = _ := by rw [d.total, one_mul]

/-! Feasibility and unilateral access to the extreme report laws. -/

def silent : Lottery :=
  ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

def middle : Lottery :=
  ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

def full : Lottery :=
  ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem silent_left (d : Lottery) : play (silent, d) = mix d N M R := by
  rw [play_mix]
  funext v
  simp [mix, combine, silent]

theorem feasible_mixture (d : Lottery) : Feasible play (mix d N M R) :=
  ⟨(silent, d), silent_left d⟩

theorem full_left (b : Lottery) : play (full, b) = R := by
  rw [play_mix]
  funext v
  simp [mix, combine, full, b.total]

theorem full_right (a : Lottery) : play (a, full) = R := by
  rw [play_mix]
  funext v
  simp [mix, combine, full, a.total]

theorem middle_left (b : Lottery) (h : b.r = 0) : play (middle, b) = M := by
  have ht : b.n + b.m = 1 := by linarith only [b.total, h]
  rw [play_mix]
  funext v
  simp [mix, combine, middle, h, ht]

theorem middle_right (a : Lottery) (h : a.r = 0) : play (a, middle) = M := by
  have ht : a.n + a.m = 1 := by linarith only [a.total, h]
  rw [play_mix]
  funext v
  simp [mix, combine, middle, h, ht]

theorem N_feasible : Feasible play N := by
  refine ⟨(silent, silent), ?_⟩
  rw [silent_left]
  funext v
  simp [mix, silent]

theorem M_feasible : Feasible play M :=
  ⟨(middle, silent), middle_left silent rfl⟩

theorem R_feasible : Feasible play R :=
  ⟨(full, silent), full_left silent⟩

theorem R_access (s : Lottery × Lottery) : ReachBoth play s R :=
  ⟨⟨full, full_left s.2⟩, ⟨full, full_right s.1⟩⟩

theorem no_full_draws (a b : Lottery) (h : (combine a b).r = 0) :
    a.r = 0 ∧ b.r = 0 := by
  change (a.n + a.m) * b.r + a.r * (b.n + b.m + b.r) = 0 at h
  rw [b.total, mul_one] at h
  have ha : a.r = 0 := by
    linarith only [h, a.hr, mul_nonneg (add_nonneg a.hn a.hm) b.hr]
  have ht : a.n + a.m = 1 := by linarith only [a.total, ha]
  rw [ht, one_mul, ha, add_zero] at h
  exact ⟨ha, h⟩

/-- Two posterior payoff functions identifying the silence and full weights. -/
def priorPrize (q : Belief) : ℝ := q.c * (1 - q.c)

def fullPrize (q : Belief) : ℝ := (proj 1 (-1) 0 q)^2

theorem prior_eval (d : Lottery) : mix d N M R priorPrize = d.n * (2/9) := by
  dsimp [mix, N, M, R, priorPrize, prior, pool, sure1, sure2, sure3]
  ring

theorem full_eval (d : Lottery) : mix d N M R fullPrize = d.r * (2/3) := by
  dsimp [mix, N, M, R, fullPrize, proj, prior, pool, sure1, sure2, sure3]
  ring

theorem eqN_of_n (d : Lottery) (h : 1 ≤ d.n) : mix d N M R = N := by
  have hm : d.m = 0 := by linarith only [h, d.total, d.hm, d.hr]
  have hr : d.r = 0 := by linarith only [h, d.total, d.hm, d.hr]
  have hn : d.n = 1 := by linarith only [d.total, hm, hr]
  funext v
  simp [mix, hn, hm, hr]

/-- The null law cannot strictly dominate any feasible law. -/
theorem N_case (d : Lottery) (h : Spreads N (mix d N M R)) :
    mix d N M R = N := by
  have hi := spread_square h 0 0 1
  norm_num [mix, N, M, R, proj, prior, pool, sure1, sure2, sure3] at hi
  apply eqN_of_n
  linarith only [hi, d.total]

/-- Middle-report dominance excludes every positive full-report probability.
Either sender can then replace its entire lottery by the middle report. -/
theorem M_access (s : Lottery × Lottery) (h : Spreads M (play s)) :
    ReachBoth play s M := by
  rw [play_mix] at h
  have hi := spread_square h 1 (-1) 0
  change mix (combine s.1 s.2) N M R fullPrize ≤ M fullPrize at hi
  have hz : M fullPrize = 0 := by
    norm_num [M, fullPrize, proj, pool, sure3]
  rw [full_eval, hz] at hi
  have hr : (combine s.1 s.2).r = 0 := by
    linarith only [hi, (combine s.1 s.2).hr]
  obtain ⟨ha, hb⟩ := no_full_draws s.1 s.2 hr
  exact ⟨⟨middle, middle_left s.2 hb⟩, ⟨middle, middle_right s.1 ha⟩⟩

/-- Universal quantification includes arbitrary real posterior payoffs,
all unique maximizing laws, and all pure Nash profiles. -/
theorem play_guarantee : Guarantee play := by
  intro v w c hc s hs hd
  obtain ⟨t, ht⟩ := hc.1
  have he : c = mix (combine t.1 t.2) N M R := ht.symm.trans (play_mix t)
  rcases unique_mix hc N_feasible M_feasible R_feasible (combine t.1 t.2) he with h | h | h
  · rw [h] at hd
    have hj := hd.1
    rw [play_mix] at hj
    exact hd.ne ((play_mix s).trans (N_case _ hj))
  · refine no_strict_if_reachable hc hs ?_ hd
    rw [h] at hd ⊢
    exact M_access s hd.1
  · refine no_strict_if_reachable hc hs ?_ hd
    rw [h]
    exact R_access s

/-! A strict feasible refinement missing from the first sender's deviations. -/

def halfM : Lottery :=
  ⟨1/2, 1/2, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

def halfR : Lottery :=
  ⟨1/2, 0, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩

def base : Lottery × Lottery := (silent, halfM)

def target : Law := mix halfR N M R

theorem base_law : play base = mix halfM N M R := silent_left halfM

theorem target_feasible : Feasible play target := feasible_mixture halfR

/-- Keep the prior and certainty of state three fixed. Split the pooled
posterior equally into the first two certainty beliefs. -/
def splitCoupling (f : Belief × Belief → ℝ) : ℝ :=
  (1/2) * f (prior, prior) +
    (1/6) * (f (pool, sure1) + f (pool, sure2) + f (sure3, sure3))

theorem split_atomic : Atomic splitCoupling :=
  Atomic.plus (Atomic.scale (1/2) (by norm_num) (Atomic.point (prior, prior)))
    (Atomic.scale (1/6) (by norm_num)
      (Atomic.plus (Atomic.plus (Atomic.point (pool, sure1))
        (Atomic.point (pool, sure2))) (Atomic.point (sure3, sure3))))

theorem actual_split : StrictlySpreads target (play base) := by
  rw [base_law]
  constructor
  · refine ⟨splitCoupling, split_atomic, ?_, ?_, ?_⟩
    · intro f
      dsimp [splitCoupling, mix, halfM, N, M, R]
      ring
    · intro f
      dsimp [splitCoupling, target, mix, halfR, N, M, R]
      ring
    · intro u v w
      dsimp [splitCoupling, increment, prior, pool, sure1, sure2, sure3]
      ring
  · intro h
    have hi := spread_square h 1 (-1) 0
    change mix halfR N M R fullPrize ≤ mix halfM N M R fullPrize at hi
    rw [full_eval, full_eval] at hi
    norm_num [halfR, halfM] at hi

/-- The deviation quantifier ranges over the entire continuous menu. -/
theorem target_missed (a : Lottery) : play (a, base.2) ≠ target := by
  change play (a, halfM) ≠ mix halfR N M R
  rw [play_mix]
  intro h
  have hn := congrFun h priorPrize
  have hr := congrFun h fullPrize
  rw [prior_eval, prior_eval] at hn
  rw [full_eval, full_eval] at hr
  dsimp [combine, halfM, halfR] at hn hr
  linarith only [hn, hr, a.hm, a.total]

theorem missing_access : ¬ ReachBoth play base target := by
  intro h
  obtain ⟨a, ha⟩ := h.1
  exact target_missed a ha

theorem disconnected : ¬ Connected play := by
  intro h
  exact missing_access (h base target target_feasible actual_split.1)

/-! Nonvacuity. The very profile witnessing disconnection is an equilibrium
for a payoff pair with a unique joint optimum. -/

def indifferent : Value := fun _ => 0

theorem zero_eval (d : Lottery) : mix d N M R indifferent = 0 := by
  simp [mix, N, M, R, indifferent]

theorem unique_prior : UniqueOpt play priorPrize indifferent N := by
  refine ⟨N_feasible, ?_⟩
  intro x hx hne
  obtain ⟨s, hs⟩ := hx
  have he : x = mix (combine s.1 s.2) N M R := hs.symm.trans (play_mix s)
  rw [he] at hne ⊢
  have hlt : (combine s.1 s.2).n < 1 :=
    lt_of_not_ge (fun h => hne (eqN_of_n _ h))
  unfold welfare
  rw [prior_eval, zero_eval]
  have hp : N priorPrize = 2/9 := by norm_num [N, priorPrize, prior]
  have h0 : N indifferent = 0 := rfl
  rw [hp, h0]
  linarith only [hlt]

theorem base_nash : Nash play priorPrize indifferent base := by
  constructor
  · intro a
    change play (a, halfM) priorPrize ≤ play base priorPrize
    rw [base_law, play_mix, prior_eval, prior_eval]
    dsimp [combine, halfM]
    linarith only [a.total, a.hm, a.hr]
  · intro b
    rw [base_law, play_mix, zero_eval, zero_eval]

end

end FE196

open FE196

/-- Blackwell-connectedness is not necessary. The witness has a convex menu
of stochastic signals, independent draws, Bayesian updating, and a fixed
uniform three-state prior. Its guarantee holds even though a strict feasible
refinement is inaccessible at an actual equilibrium with a unique optimum. -/
theorem resolution :
    ∃ (K : FE196.Kernel Lottery) (B : Lottery × Lottery → Msg → Msg → Belief),
      ValidSignal K ∧ ConvexMenu K ∧ Bayes K B ∧
      (∀ s, IsLaw (outcome K B s)) ∧
      (∀ s (f : FE196.State → ℝ),
        outcome K B s (fun q => average q f) = average prior f) ∧
      (¬ Connected (outcome K B)) ∧ Guarantee (outcome K B) ∧
      (∃ (v w : Value) (c : Law) (s : Lottery × Lottery) (y : Law),
        UniqueOpt (outcome K B) v w c ∧ Nash (outcome K B) v w s ∧
        Feasible (outcome K B) y ∧ StrictlySpreads y (outcome K B s) ∧
        ¬ ReachBoth (outcome K B) s y) := by
  exact ⟨signal, decode, signal_valid, signal_convex, signal_bayes,
    play_probability, play_mean, disconnected, play_guarantee,
    priorPrize, indifferent, N, base, target, unique_prior, base_nash,
    target_feasible, actual_split, missing_access⟩

#print axioms resolution

