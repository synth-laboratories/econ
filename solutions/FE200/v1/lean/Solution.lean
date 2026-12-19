
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

noncomputable section

open Set

namespace Evacuation

/-- A clock indexed by cumulative source mass. -/
structure Clock (M : ℝ) (U : ℝ → ℝ) : Prop where
  zero : U 0 = 0
  inc : StrictMonoOn U (Icc 0 M)
  cont : ContinuousOn U (Icc 0 M)

variable {M m : ℝ} {U V F : ℝ → ℝ}

theorem Clock.nonneg (h : Clock M U) (hm : m ∈ Icc 0 M) : 0 ≤ U m := by
  have h0 : (0 : ℝ) ∈ Icc 0 M := ⟨le_rfl, hm.1.trans hm.2⟩
  have hh := h.inc.monotoneOn h0 hm hm.1
  rwa [h.zero] at hh

theorem Clock.cover (h : Clock M U) (hm : m ∈ Icc 0 M) :
    Icc 0 (U m) ⊆ U '' Icc 0 m := by
  have sub : Icc (0 : ℝ) m ⊆ Icc 0 M := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hm.2⟩
  have hh := intermediate_value_Icc hm.1 (h.cont.mono sub)
  rw [h.zero] at hh
  exact hh

namespace Queue

variable {c d t u : ℝ} {A : ℝ → ℝ}

/-- The possible values in the running maximum for an initially empty server.
`A` is cumulative input in clock time and `c` is service capacity. -/
def past (c : ℝ) (A : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  (fun s => s - A s / c) '' Icc 0 t

/-- FIFO exit clock for a test particle entering at time `t`.
This is the cumulative-input reflection formula with service before transit. -/
def leave (c d : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (past c A t) + A t / c + d

theorem past_nonempty (ht : 0 ≤ t) : (past c A t).Nonempty := by
  exact ⟨t - A t / c, t, ⟨ht, le_rfl⟩, rfl⟩

theorem past_bdd (hc : 0 < c) (hA : Monotone A) (t : ℝ) :
    BddAbove (past c A t) := by
  refine ⟨t - A 0 / c, ?_⟩
  rintro z ⟨s, hs, rfl⟩
  exact sub_le_sub hs.2 (div_le_div_of_nonneg_right (hA hs.1) hc.le)

theorem leave_zero (c d : ℝ) (A : ℝ → ℝ) : leave c d A 0 = d := by
  have hp : past c A 0 = {0 - A 0 / c} := by simp [past]
  rw [leave, hp, csSup_singleton, sub_add_cancel, zero_add]

theorem leave_ge (hc : 0 < c) (hA : Monotone A) (ht : 0 ≤ t) :
    t + d ≤ leave c d A t := by
  have hh : t - A t / c ≤ sSup (past c A t) :=
    le_csSup (past_bdd hc hA t) ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  unfold leave
  linarith only [hh]

/-- FIFO holds on the entire nonnegative clock, including times when the
assigned flow has stopped entering this arc. -/
theorem leave_fifo (hc : 0 < c) (hA : Monotone A) (ht : 0 ≤ t) (htu : t ≤ u) :
    leave c d A t ≤ leave c d A u := by
  have hh : sSup (past c A t) ≤ sSup (past c A u) := by
    apply csSup_le (past_nonempty ht)
    rintro z ⟨s, hs, rfl⟩
    exact le_csSup (past_bdd hc hA u) ⟨s, ⟨hs.1, hs.2.trans htu⟩, rfl⟩
  exact add_le_add (add_le_add hh (div_le_div_of_nonneg_right (hA htu) hc.le)) le_rfl

/-- During an interval without input, backlog drains at capacity. -/
theorem leave_drain (hc : 0 < c) (hA : Monotone A) (ht : 0 ≤ t)
    (htu : t ≤ u) (hstop : A u = A t) :
    leave c d A u = max (u + d) (leave c d A t) := by
  apply le_antisymm
  · let z := max (u + d) (leave c d A t)
    have hl : u + d ≤ z := le_max_left _ _
    have hr : sSup (past c A t) + A t / c + d ≤ z := le_max_right _ _
    have hb : sSup (past c A u) ≤ z - d - A u / c := by
      apply csSup_le (past_nonempty (ht.trans htu))
      rintro w ⟨s, hs, rfl⟩
      change s - A s / c ≤ z - d - A u / c
      rcases le_total s t with hst | hts
      · have hs' : s - A s / c ≤ sSup (past c A t) :=
          le_csSup (past_bdd hc hA t) ⟨s, ⟨hs.1, hst⟩, rfl⟩
        rw [hstop]
        linarith only [hs', hr]
      · have he : A s = A u := le_antisymm (hA hs.2) (hstop.le.trans (hA hts))
        rw [he]
        linarith only [hl, hs.2]
    change sSup (past c A u) + A u / c + d ≤ z
    linarith only [hb]
  · exact max_le (leave_ge hc hA (ht.trans htu)) (leave_fifo hc hA ht htu)

/-- The proposed running maximum at a mass-indexed input clock `U`.
`V` is the proposed head label and `F` is cumulative mass assigned to the arc. -/
def serviceLevel (c d : ℝ) (U V F : ℝ → ℝ) (m : ℝ) : ℝ :=
  max (U m + d) (V m) - d - F m / c

/-- A local certificate for reflection. The proposed running maximum is
nondecreasing. Each increase is attained by the input history on the interval. -/
def Tracks (c d : ℝ) (U V F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
    serviceLevel c d U V F x ≤ serviceLevel c d U V F y ∧
    (serviceLevel c d U V F x = serviceLevel c d U V F y ∨
      ∃ z ∈ Icc x y, U z - F z / c = serviceLevel c d U V F y)

variable {a b e : ℝ}

/-- Certificates concatenate even when the server changes regime at `b`. -/
theorem Tracks.join (hab : Tracks c d U V F a b) (hbe : Tracks c d U V F b e) :
    Tracks c d U V F a e := by
  intro x y hax hxy hye
  rcases le_total y b with hyb | hby
  · exact hab x y hax hxy hyb
  rcases le_total b x with hbx | hxb
  · exact hbe x y hbx hxy hye
  obtain ⟨h₁, w₁⟩ := hab x b hax hxb le_rfl
  obtain ⟨h₂, w₂⟩ := hbe b y le_rfl hby hye
  refine ⟨h₁.trans h₂, ?_⟩
  rcases w₂ with heq | ⟨z, hz, heq⟩
  · rcases w₁ with heq' | ⟨z, hz, heq'⟩
    · exact Or.inl (heq'.trans heq)
    · exact Or.inr ⟨z, ⟨hz.1, hz.2.trans hby⟩, heq'.trans heq⟩
  · exact Or.inr ⟨z, ⟨hxb.trans hz.1, hz.2⟩, heq⟩

/-- On a busy interval the cumulative flow increment equals capacity times
elapsed head-label time. Equality of the labels is allowed at the endpoints. -/
theorem tracks_busy (hc : 0 < c)
    (gap : ∀ x ∈ Icc a b, U x + d ≤ V x)
    (rate : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      F y - F x = (V y - V x) * c) : Tracks c d U V F a b := by
  intro x y hax hxy hyb
  have hq : F y / c - F x / c = V y - V x := by
    rw [← sub_div]
    exact (div_eq_iff hc.ne').mpr (rate x y hax hxy hyb)
  have heq : serviceLevel c d U V F x = serviceLevel c d U V F y := by
    unfold serviceLevel
    rw [max_eq_right (gap x ⟨hax, hxy.trans hyb⟩),
        max_eq_right (gap y ⟨hax.trans hxy, hyb⟩)]
    linarith only [hq]
  exact ⟨heq.le, Or.inl heq⟩

/-- On an unqueued interval input may use any amount up to capacity. -/
theorem tracks_free (hc : 0 < c)
    (gap : ∀ x ∈ Icc a b, V x ≤ U x + d)
    (rate : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      F y - F x ≤ (U y - U x) * c) : Tracks c d U V F a b := by
  intro x y hax hxy hyb
  have hq : F y / c - F x / c ≤ U y - U x := by
    rw [← sub_div]
    exact (div_le_iff₀ hc).mpr (rate x y hax hxy hyb)
  have gx := gap x ⟨hax, hxy.trans hyb⟩
  have gy := gap y ⟨hax.trans hxy, hyb⟩
  constructor
  · unfold serviceLevel
    rw [max_eq_left gx, max_eq_left gy]
    linarith only [hq]
  · right
    refine ⟨y, ⟨hxy, le_rfl⟩, ?_⟩
    rw [serviceLevel, max_eq_left gy, add_sub_cancel_right]

/-- The local certificates imply the actual queue exit formula at every
mass label, using the realized cumulative input in clock time. -/
theorem leave_at_label (hU : Clock M U) (hV : V 0 = 0) (hd : 0 ≤ d)
    (hin : ∀ x ∈ Icc 0 M, A (U x) = F x)
    (test : Tracks c d U V F 0 M) (hm : m ∈ Icc 0 M) :
    leave c d A (U m) = max (U m + d) (V m) := by
  have h0 : U 0 - F 0 / c = serviceLevel c d U V F 0 := by
    rw [serviceLevel, hU.zero, hV, zero_add, max_eq_left hd, sub_self]
  have hub : ∀ z ∈ past c A (U m), z ≤ serviceLevel c d U V F m := by
    rintro z ⟨s, hs, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hU.cover hm hs
    change U x - A (U x) / c ≤ serviceLevel c d U V F m
    rw [hin x ⟨hx.1, hx.2.trans hm.2⟩]
    refine le_trans ?_ (test x m hx.1 hx.2 hm.2).1
    unfold serviceLevel
    linarith only [le_max_left (U x + d) (V x)]
  have touch : ∃ x ∈ Icc 0 m, U x - F x / c = serviceLevel c d U V F m := by
    rcases (test 0 m le_rfl hm.1 hm.2).2 with heq | hw
    · exact ⟨0, ⟨le_rfl, hm.1⟩, h0.trans heq⟩
    · exact hw
  obtain ⟨x, hx, heq⟩ := touch
  have hxM : x ∈ Icc 0 M := ⟨hx.1, hx.2.trans hm.2⟩
  have member : serviceLevel c d U V F m ∈ past c A (U m) := by
    refine ⟨U x, ⟨hU.nonneg hxM, hU.inc.monotoneOn hxM hm hx.2⟩, ?_⟩
    change U x - A (U x) / c = serviceLevel c d U V F m
    rw [hin x hxM]
    exact heq
  have hb : BddAbove (past c A (U m)) := by
    exact ⟨serviceLevel c d U V F m, fun {_} hz => hub _ hz⟩
  have hs : sSup (past c A (U m)) = serviceLevel c d U V F m :=
    le_antisymm (csSup_le ⟨_, member⟩ hub) (le_csSup hb member)
  rw [leave, hs, hin m hm, serviceLevel, sub_add_cancel, sub_add_cancel]

end Queue

end Evacuation

end


noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Evacuation

/-- Arc identifiers allow distinct arcs with the same endpoints. -/
structure Network (W E : Type) where
  src : W
  sink : W
  tail : E → W
  head : E → W
  cap : E → ℝ
  delay : E → ℝ
  distinct : src ≠ sink
  cap_pos : ∀ e, 0 < cap e
  delay_nonneg : ∀ e, 0 ≤ delay e

/-- A route may be split into several separately indexed populations.
The measure of each population is expressed in source mass coordinates. -/
structure Traffic (E P : Type) where
  route : P → List E
  mass : P → Measure ℝ

variable {W E P : Type}

/-- Actual arrival by successive immediate entries into the route's arcs. -/
def arrive (step : E → ℝ → ℝ) : List E → ℝ → ℝ
  | [], t => t
  | e :: w, t => arrive step w (step e t)

/-- Count every traversal, including repeated occurrences of an arc. -/
def countArc [DecidableEq E] (e : E) : List E → ℝ≥0∞
  | [] => 0
  | j :: w => (if j = e then 1 else 0) + countArc e w

/-- Cumulative input generated by a population following its actual route.
The argument D is its clock on arrival at the start of the remaining route. -/
def visits [DecidableEq E] (step : E → ℝ → ℝ) (μ : Measure ℝ) (e : E) (t : ℝ) :
    List E → (ℝ → ℝ) → ℝ≥0∞
  | [], _ => 0
  | j :: w, D =>
    (if j = e then μ {x | D x ≤ t} else 0) +
      visits step μ e t w (fun x => step j (D x))

theorem equal_mass {μ : Measure ℝ} {s t : Set ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t) : μ s = μ t := by
  exact le_antisymm (measure_mono_ae (h.mono fun _ hx => hx.mp))
    (measure_mono_ae (h.mono fun _ hx => hx.mpr))

namespace Traffic

/-- The aggregate departure measure is exactly Lebesgue measure on the
specified mass interval. Departing at m/r implements constant rate r. -/
def Supplies (f : Traffic E P) (M : ℝ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    (∑' i, f.mass i s) = volume (s ∩ Ioc 0 M)

variable {f : Traffic E P} {M : ℝ}

theorem Supplies.vanishes (h : f.Supplies M) {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, x ∉ Ioc 0 M) (i : P) : f.mass i s = 0 := by
  have he : s ∩ Ioc 0 M = ∅ := by
    ext x
    constructor
    · exact fun hx => False.elim (hd x hx.1 hx.2)
    · exact fun hx => False.elim hx
  have hz := h s hs
  rw [he, measure_empty] at hz
  exact le_antisymm ((le_tsum (fun j => f.mass j s) i).trans hz.le) bot_le

theorem Supplies.support (h : f.Supplies M) (i : P) :
    ∀ᵐ m ∂(f.mass i), m ∈ Icc 0 M := by
  apply ae_iff.mpr
  change f.mass i (Icc 0 M)ᶜ = 0
  apply h.vanishes measurableSet_Icc.compl _ i
  intro x hx hx'
  exact hx ⟨hx'.1.le, hx'.2⟩

/-- Every almost-everywhere upper bound on a continuous increasing sink
clock bounds its endpoint. This uses the full source measure identity. -/
theorem Supplies.last (h : f.Supplies M) (hM : 0 < M) {U : ℝ → ℝ}
    (hU : Clock M U) {b : ℝ} (hub : ∀ i, ∀ᵐ m ∂(f.mass i), U m ≤ b) :
    U M ≤ b := by
  have hM' : M ∈ Icc 0 M := ⟨hM.le, le_rfl⟩
  have hp : 0 < U M := by
    have hh := hU.inc (show (0 : ℝ) ∈ Icc 0 M from ⟨le_rfl, hM.le⟩) hM' hM
    rwa [hU.zero] at hh
  by_contra hn
  have hb : b < U M := lt_of_not_ge hn
  have ht : max b 0 < U M := max_lt hb hp
  obtain ⟨x, hx, he⟩ := hU.cover hM' (show max b 0 ∈ Icc 0 (U M) from
    ⟨le_max_right _ _, ht.le⟩)
  have hxM : x < M := by
    apply lt_of_le_of_ne hx.2
    intro heq
    exact ht.ne (he.symm.trans (congrArg U heq))
  have hnul (i : P) : f.mass i (Ioc x M) = 0 := by
    have hzero := ae_iff.mp (hub i)
    apply le_antisymm _ bot_le
    refine le_trans (measure_mono ?_) hzero.le
    intro y hy
    change ¬ U y ≤ b
    have hy' : y ∈ Icc 0 M := ⟨hx.1.trans hy.1.le, hy.2⟩
    have hxy := hU.inc hx hy' hy.1
    rw [he] at hxy
    exact not_le_of_gt ((le_max_left b 0).trans_lt hxy)
  have hz : (∑' i, f.mass i (Ioc x M)) = 0 := by
    simp only [hnul, tsum_zero]
  have hsub : Ioc x M ⊆ Ioc 0 M := by
    intro y hy
    exact ⟨hx.1.trans_lt hy.1, hy.2⟩
  have han := h (Ioc x M) measurableSet_Ioc
  rw [hz, inter_eq_self_of_subset_left hsub, Real.volume_Ioc] at han
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxM)).ne han

variable [DecidableEq E]

/-- Total mass traversing an arc from the indicated set of departures. -/
def edgeMass (f : Traffic E P) (e : E) (s : Set ℝ) : ℝ≥0∞ :=
  ∑' i, countArc e (f.route i) * f.mass i s

/-- Cumulative traversals indexed by departure mass. -/
def cumulative (f : Traffic E P) (e : E) (x : ℝ) : ℝ :=
  (f.edgeMass e (Icc 0 x)).toReal

/-- Entries indexed by actual clock time, before applying service. -/
def entered (f : Traffic E P) (step : E → ℝ → ℝ) (r : ℝ) (e : E) (t : ℝ) : ℝ≥0∞ :=
  ∑' i, visits step (f.mass i) e t (f.route i) (fun m => m / r)

theorem edgeMass_mono (f : Traffic E P) (e : E) {s t : Set ℝ} (h : s ⊆ t) :
    f.edgeMass e s ≤ f.edgeMass e t := by
  unfold edgeMass
  apply tsum_le_tsum
  intro i
  exact mul_le_mul_of_nonneg_left (measure_mono h) bot_le

theorem Supplies.initial (h : f.Supplies M) (e : E) : f.cumulative e 0 = 0 := by
  have hz (i : P) : f.mass i (Icc 0 0) = 0 := by
    apply h.vanishes measurableSet_Icc _ i
    intro x hx hx'
    exact not_lt_of_ge hx.2 hx'.1
  simp only [cumulative, edgeMass, hz, mul_zero, tsum_zero, ENNReal.toReal_zero]

end Traffic

namespace Network

/-- A directed route ends upon reaching the sink. All finite alternatives
are admitted, including detours before first reaching the sink. -/
def Connects (G : Network W E) : W → List E → W → Prop
  | u, [], v => u = v
  | u, j :: w, v => G.tail j = u ∧ u ≠ G.sink ∧ Connects G (G.head j) w v

/-- The FIFO server is determined by the cumulative clock-time input. -/
def step (G : Network W E) (A : E → ℝ → ℝ) (e : E) : ℝ → ℝ :=
  Queue.leave (G.cap e) (G.delay e) (A e)

/-- Absolute completion is the least almost-everywhere upper bound on the
actual sink clocks of the assigned populations. -/
def Completes (G : Network W E) (r : ℝ) (f : Traffic E P) (A : E → ℝ → ℝ)
    (C : ℝ) : Prop :=
  IsLeast {T : ℝ | ∀ i, ∀ᵐ m ∂(f.mass i),
    arrive (G.step A) (f.route i) (m / r) ≤ T} C

variable [DecidableEq E]

/-- Dynamic equilibrium stated entirely in terms of actual route flows and
server exit clocks. No auxiliary vertex labels occur in this definition. -/
structure Equilibrium (G : Network W E) (M r : ℝ) (f : Traffic E P)
    (A : E → ℝ → ℝ) : Prop where
  supply : f.Supplies M
  valid : ∀ i, G.Connects G.src (f.route i) G.sink
  mono : ∀ e, Monotone (A e)
  empty : ∀ e, A e 0 = 0
  actual : ∀ e t, f.entered (G.step A) r e t ≠ ⊤ ∧
    A e t = (f.entered (G.step A) r e t).toReal
  optimal : ∀ i, ∀ᵐ m ∂(f.mass i), ∀ w, G.Connects G.src w G.sink →
    arrive (G.step A) (f.route i) (m / r) ≤ arrive (G.step A) w (m / r)

/-- A proposed route is tight when every traversed arc has nonnegative
gap at the specified departure mass. -/
def Tight (G : Network W E) (L : W → ℝ → ℝ) (m : ℝ) : List E → Prop
  | [] => True
  | j :: w => L (G.tail j) m + G.delay j ≤ L (G.head j) m ∧ Tight G L m w

/-- Proposed cumulative clock inputs, to be verified against actual visits. -/
def labelInput (G : Network W E) (f : Traffic E P) (L : W → ℝ → ℝ)
    (e : E) (t : ℝ) : ℝ :=
  (f.edgeMass e {m | L (G.tail e) m ≤ t}).toReal

/-- Sufficient conditions for constructing an equilibrium. -/
structure Certificate (G : Network W E) (M r : ℝ) (f : Traffic E P)
    (L : W → ℝ → ℝ) : Prop where
  supply : f.Supplies M
  valid : ∀ i, G.Connects G.src (f.route i) G.sink
  finite : ∀ e, f.edgeMass e univ ≠ ⊤
  clock : ∀ v, Clock M (L v)
  source : ∀ m ∈ Icc 0 M, L G.src m = m / r
  tracks : ∀ e, Queue.Tracks (G.cap e) (G.delay e) (L (G.tail e))
    (L (G.head e)) (f.cumulative e) 0 M
  tight : ∀ i, ∀ᵐ m ∂(f.mass i), G.Tight L m (f.route i)

variable {G : Network W E} {M r m : ℝ} {f : Traffic E P} {L : W → ℝ → ℝ}

/-- Strictly increasing tail clocks identify which departures have entered
the arc at a given label. -/
theorem label_at {e : E} (hs : f.Supplies M) (hc : Clock M (L (G.tail e)))
    (hm : m ∈ Icc 0 M) :
    G.labelInput f L e (L (G.tail e) m) = f.cumulative e m := by
  unfold labelInput Traffic.cumulative
  apply congrArg ENNReal.toReal
  unfold Traffic.edgeMass
  apply tsum_congr
  intro i
  apply congrArg (fun z : ℝ≥0∞ => countArc e (f.route i) * z)
  apply equal_mass
  filter_upwards [hs.support i] with x hx
  change L (G.tail e) x ≤ L (G.tail e) m ↔ 0 ≤ x ∧ x ≤ m
  constructor
  · intro hle
    refine ⟨hx.1, ?_⟩
    by_contra hn
    exact not_lt_of_ge hle (hc.inc hm hx (lt_of_not_ge hn))
  · exact fun hh => hc.inc.monotoneOn hx hm hh.2

theorem Certificate.bounded (h : G.Certificate M r f L) (e : E) (s : Set ℝ) :
    f.edgeMass e s ≠ ⊤ := by
  exact ne_of_lt (lt_of_le_of_lt (f.edgeMass_mono e (subset_univ s))
    (lt_top_iff_ne_top.mpr (h.finite e)))

theorem Certificate.mono (h : G.Certificate M r f L) (e : E) :
    Monotone (G.labelInput f L e) := by
  intro t u htu
  have sub : {m | L (G.tail e) m ≤ t} ⊆ {m | L (G.tail e) m ≤ u} := by
    intro x hx
    exact le_trans hx htu
  exact ENNReal.toReal_mono (h.bounded e _) (f.edgeMass_mono e sub)

/-- The reflection formula is now evaluated using the constructed input. -/
theorem Certificate.step_label (h : G.Certificate M r f L) (e : E)
    (hm : m ∈ Icc 0 M) :
    G.step (G.labelInput f L) e (L (G.tail e) m) =
      max (L (G.tail e) m + G.delay e) (L (G.head e) m) := by
  exact Queue.leave_at_label (A := G.labelInput f L e)
    (h.clock (G.tail e)) (h.clock (G.head e)).zero (G.delay_nonneg e)
    (fun x hx => label_at (G := G) (L := L) (e := e) h.supply
      (h.clock (G.tail e)) hx) (h.tracks e) hm

/-- Induction along a used route proves both transport to the head labels
and the exact clock-time entry measure at each occurrence of each arc. -/
theorem Certificate.trace (h : G.Certificate M r f L) {μ : Measure ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 M) {w : List E} {u v : W} {D : ℝ → ℝ}
    (hw : G.Connects u w v) (hd : ∀ᵐ x ∂μ, D x = L u x)
    (ht : ∀ᵐ x ∂μ, G.Tight L x w) :
    (∀ᵐ x ∂μ, arrive (G.step (G.labelInput f L)) w (D x) = L v x) ∧
    ∀ (e : E) (t : ℝ), visits (G.step (G.labelInput f L)) μ e t w D =
      countArc e w * μ {x | L (G.tail e) x ≤ t} := by
  induction w generalizing u D with
  | nil =>
    change u = v at hw
    subst u
    constructor
    · simpa only [arrive] using hd
    · intro e t
      simp [visits, countArc]
  | cons j w ih =>
    change G.tail j = u ∧ u ≠ G.sink ∧ G.Connects (G.head j) w v at hw
    obtain ⟨hu, _, hw'⟩ := hw
    subst u
    have hn : ∀ᵐ x ∂μ,
        G.step (G.labelInput f L) j (D x) = L (G.head j) x := by
      filter_upwards [hs, hd, ht] with x hx hd' ht'
      rw [hd', h.step_label j hx, max_eq_right ht'.1]
    have htw : ∀ᵐ x ∂μ, G.Tight L x w := ht.mono fun _ hx => hx.2
    obtain ⟨hr, hv⟩ := ih (u := G.head j)
      (D := fun x => G.step (G.labelInput f L) j (D x)) hw' hn htw
    constructor
    · simpa only [arrive] using hr
    · intro e t
      rw [visits, countArc, add_mul, hv e t]
      by_cases hj : j = e
      · subst j
        have heq : μ {x | D x ≤ t} = μ {x | L (G.tail e) x ≤ t} := by
          apply equal_mass
          filter_upwards [hd] with x hx
          change D x ≤ t ↔ L (G.tail e) x ≤ t
          rw [hx]
        simp [heq]
      · simp [hj]

/-- Every alternative route, including one arriving after the end of the
assigned input at an intermediate vertex, is bounded below by its head label. -/
theorem Certificate.lower (h : G.Certificate M r f L) (hm : m ∈ Icc 0 M)
    {w : List E} {u v : W} {s : ℝ} (hw : G.Connects u w v) (hs : L u m ≤ s) :
    L v m ≤ arrive (G.step (G.labelInput f L)) w s := by
  induction w generalizing u s with
  | nil =>
    change u = v at hw
    subst u
    exact hs
  | cons j w ih =>
    change G.tail j = u ∧ u ≠ G.sink ∧ G.Connects (G.head j) w v at hw
    obtain ⟨hu, _, hw'⟩ := hw
    subst u
    have hfifo : G.step (G.labelInput f L) j (L (G.tail j) m) ≤
        G.step (G.labelInput f L) j s :=
      Queue.leave_fifo (G.cap_pos j) (h.mono j) ((h.clock (G.tail j)).nonneg hm) hs
    rw [h.step_label j hm] at hfifo
    exact ih (u := G.head j) (s := G.step (G.labelInput f L) j s) hw'
      ((le_max_right _ _).trans hfifo)

/-- A certificate constructs a self-consistent equilibrium with the claimed
absolute completion time. -/
theorem Certificate.realize (h : G.Certificate M r f L) (hM : 0 < M) :
    G.Equilibrium M r f (G.labelInput f L) ∧
    G.Completes r f (G.labelInput f L) (L G.sink M) := by
  have path (i : P) := h.trace (μ := f.mass i) (D := fun x => x / r)
    (h.supply.support i) (h.valid i)
    ((h.supply.support i).mono fun x hx => (h.source x hx).symm) (h.tight i)
  constructor
  · refine ⟨h.supply, h.valid, h.mono, ?_, ?_, ?_⟩
    · intro e
      have hz := label_at (G := G) (L := L) (e := e) (m := 0) h.supply
        (h.clock (G.tail e)) ⟨le_rfl, hM.le⟩
      rw [(h.clock (G.tail e)).zero, h.supply.initial e] at hz
      exact hz
    · intro e t
      have heq : f.entered (G.step (G.labelInput f L)) r e t =
          f.edgeMass e {x | L (G.tail e) x ≤ t} := by
        unfold Traffic.entered Traffic.edgeMass
        exact tsum_congr fun i => (path i).2 e t
      rw [heq]
      exact ⟨h.bounded e _, rfl⟩
    · intro i
      filter_upwards [h.supply.support i, (path i).1] with x hx ha
      intro w hw
      rw [ha]
      exact h.lower hx hw (h.source x hx).le
  · constructor
    · intro i
      filter_upwards [h.supply.support i, (path i).1] with x hx ha
      exact ha.le.trans ((h.clock G.sink).inc.monotoneOn hx ⟨hM.le, le_rfl⟩ hx.2)
    · intro T hT
      apply h.supply.last hM (h.clock G.sink)
      intro i
      filter_upwards [(path i).1, hT i] with x ha hx
      exact ha.symm.le.trans hx

end Network

/-- The original universal comparison, including distinct equilibrium
selections and arbitrary countable route populations at the two rates. -/
def FasterNeverLater : Prop :=
  ∀ (W E : Type) [Fintype W] [Fintype E] [DecidableEq E] (G : Network W E),
    (∃ w, G.Connects G.src w G.sink) →
    ∀ (M r R : ℝ), 0 < M → 0 < r → r < R →
    ∀ (P Q : Type) [Countable P] [Countable Q] (f : Traffic E P) (g : Traffic E Q)
      (A B : E → ℝ → ℝ) (C D : ℝ),
    G.Equilibrium M r f A → G.Equilibrium M R g B →
    G.Completes r f A C → G.Completes R g B D → D ≤ C

/-- Two independently verified certificates with reversed endpoint labels
suffice to refute the universal comparison. -/
theorem reverse_of_certificates {Q : Type} [Fintype W] [Fintype E] [DecidableEq E]
    [Countable P] [Countable Q] {G : Network W E} {M r R : ℝ}
    {f : Traffic E P} {g : Traffic E Q} {L K : W → ℝ → ℝ}
    (hreach : ∃ w, G.Connects G.src w G.sink)
    (hM : 0 < M) (hr : 0 < r) (hR : r < R)
    (hslow : G.Certificate M r f L) (hfast : G.Certificate M R g K)
    (hlate : L G.sink M < K G.sink M) : ¬ FasterNeverLater := by
  intro h
  obtain ⟨he, hc⟩ := hslow.realize hM
  obtain ⟨he', hc'⟩ := hfast.realize hM
  exact hlate.not_ge (h W E G hreach M r R hM hr hR P Q f g _ _ _ _ he he' hc hc')

namespace Example

inductive Vertex where
  | s | a | x | b | y | t
  deriving DecidableEq

instance : Fintype Vertex where
  elems := {Vertex.s, Vertex.a, Vertex.x, Vertex.b, Vertex.y, Vertex.t}
  complete := by intro v; cases v <;> simp

inductive Arc where
  | sa | sb | ax | ay | xb | short | long | yt | xt
  deriving DecidableEq

instance : Fintype Arc where
  elems := {Arc.sa, Arc.sb, Arc.ax, Arc.ay, Arc.xb, Arc.short, Arc.long, Arc.yt, Arc.xt}
  complete := by intro e; cases e <;> simp

def tail : Arc → Vertex
  | .sa | .sb => .s
  | .ax | .ay => .a
  | .xb | .xt => .x
  | .short | .long => .b
  | .yt => .y

def head : Arc → Vertex
  | .sa => .a
  | .sb | .xb => .b
  | .ax => .x
  | .ay | .short | .long => .y
  | .yt | .xt => .t

def capacity : Arc → ℝ
  | .sa => 15
  | .sb | .long => 4
  | .ax => 6 / 5
  | .ay => 5
  | .xb | .short | .yt => 1
  | .xt => 2

def transit : Arc → ℝ
  | .sb => 1
  | .long => 7 / 2
  | .xt => 40
  | _ => 0

def graph : Network Vertex Arc where
  src := .s
  sink := .t
  tail := tail
  head := head
  cap := capacity
  delay := transit
  distinct := by decide
  cap_pos := by intro e; cases e <;> norm_num [capacity]
  delay_nonneg := by intro e; cases e <;> norm_num [transit]

/-- The five routes receiving mass in the proposed allocations. The
optimality test in Equilibrium also quantifies over all unused routes. -/
inductive Route where
  | viaAY | viaXB | directShort | directLong | viaXT
  deriving DecidableEq

instance : Fintype Route where
  elems := {Route.viaAY, Route.viaXB, Route.directShort, Route.directLong, Route.viaXT}
  complete := by intro p; cases p <;> simp

def path : Route → List Arc
  | .viaAY => [.sa, .ay, .yt]
  | .viaXB => [.sa, .ax, .xb, .short, .yt]
  | .directShort => [.sb, .short, .yt]
  | .directLong => [.sb, .long, .yt]
  | .viaXT => [.sa, .ax, .xt]

theorem valid (p : Route) : graph.Connects graph.src (path p) graph.sink := by
  cases p <;> simp [graph, path, Network.Connects, tail, head]

theorem reachable : ∃ w, graph.Connects graph.src w graph.sink :=
  ⟨path .viaAY, valid .viaAY⟩

/-- Endpoint arithmetic for the proposed final affine sink segment. -/
def finish (γ : ℝ) : ℝ := γ + (10 / 21) * (43 - γ)

theorem finish_arithmetic :
    finish (470 / 11) = 300 / 7 ∧
    finish (9409 / 220) = 6003 / 140 ∧
    finish (9409 / 220) - finish (470 / 11) = 3 / 140 := by
  norm_num [finish]

end Example

end Evacuation

end



noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Evacuation

namespace Queue

/-- An earlier population contributes a constant to cumulative mass on a
later interval. This shifts both the service level and its attaining values
by the same amount, preserving the reflection test. -/
theorem Tracks.shift {a b c d : ℝ} {U V F U' V' F' : ℝ → ℝ}
    (h : Tracks c d U V F a b) (k : ℝ)
    (hu : ∀ x ∈ Icc a b, U' x = U x)
    (hv : ∀ x ∈ Icc a b, V' x = V x)
    (hf : ∀ x ∈ Icc a b, F' x = F x + k) :
    Tracks c d U' V' F' a b := by
  have hs (x : ℝ) (hx : x ∈ Icc a b) :
      serviceLevel c d U' V' F' x = serviceLevel c d U V F x - k / c := by
    unfold serviceLevel
    rw [hu x hx, hv x hx, hf x hx, add_div]
    ring
  intro x y hax hxy hyb
  have hx : x ∈ Icc a b := ⟨hax, hxy.trans hyb⟩
  have hy : y ∈ Icc a b := ⟨hax.trans hxy, hyb⟩
  obtain ⟨hl, hw⟩ := h x y hax hxy hyb
  rw [hs x hx, hs y hy]
  refine ⟨sub_le_sub hl le_rfl, ?_⟩
  rcases hw with he | ⟨z, hz, he⟩
  · exact Or.inl (congrArg (fun t => t - k / c) he)
  · have hz' : z ∈ Icc a b := ⟨hax.trans hz.1, hz.2.trans hyb⟩
    right
    refine ⟨z, hz, ?_⟩
    rw [hu z hz', hf z hz', add_div, ← he]
    ring

end Queue

namespace Example

abbrev Times := Vertex → ℝ
abbrev Labels := Vertex → ℝ → ℝ
abbrev Masses := Route → Measure ℝ

def populations (μ : Masses) : Traffic Arc Route := ⟨path, μ⟩

def combined (μ ν : Masses) : Masses := fun i => μ i + ν i

theorem edge_combined (μ ν : Masses) (e : Arc) (s : Set ℝ) :
    (populations (combined μ ν)).edgeMass e s =
      (populations μ).edgeMass e s + (populations ν).edgeMass e s := by
  simp only [Traffic.edgeMass, populations, combined, Measure.add_apply, mul_add,
    tsum_fintype, Finset.sum_add_distrib]

/-- The mass is restricted to the indicated departure interval. The labels
are extended constantly outside it to facilitate continuous concatenation. -/
structure Block (r a b : ℝ) (u v : Times) (μ : Masses) (L : Labels) : Prop where
  start : 0 ≤ a
  order : a ≤ b
  supply : ∀ s : Set ℝ, MeasurableSet s →
    (∑' i, μ i s) = volume (s ∩ Ioc a b)
  finite : ∀ e, (populations μ).edgeMass e univ ≠ ⊤
  before : ∀ j x, x ≤ a → L j x = u j
  after : ∀ j x, b ≤ x → L j x = v j
  cont : ∀ j, Continuous (L j)
  inc : ∀ j, StrictMonoOn (L j) (Icc a b)
  source : ∀ x ∈ Icc a b, L .s x = x / r
  tracks : ∀ e, Queue.Tracks (capacity e) (transit e) (L (tail e))
    (L (head e)) ((populations μ).cumulative e) a b
  tight : ∀ i, ∀ᵐ x ∂(μ i), graph.Tight L x (path i)

/-- Existence of both the route measures and the label functions on a block. -/
def Segment (r a b : ℝ) (u v : Times) : Prop :=
  ∃ μ L, Block r a b u v μ L

variable {r a b c : ℝ} {u v z : Times} {μ ν : Masses} {L K : Labels}

theorem Block.support (h : Block r a b u v μ L) (i : Route) :
    ∀ᵐ x ∂(μ i), x ∈ Ioc a b := by
  apply ae_iff.mpr
  change μ i (Ioc a b)ᶜ = 0
  have hz := h.supply (Ioc a b)ᶜ measurableSet_Ioc.compl
  rw [compl_inter_self, measure_empty] at hz
  exact le_antisymm ((le_tsum (fun j => μ j (Ioc a b)ᶜ) i).trans hz.le) bot_le

theorem Block.edge_agree (h : Block r a b u v μ L) (e : Arc)
    {s t : Set ℝ} (hst : ∀ x ∈ Ioc a b, x ∈ s ↔ x ∈ t) :
    (populations μ).edgeMass e s = (populations μ).edgeMass e t := by
  unfold Traffic.edgeMass
  apply tsum_congr
  intro i
  apply congrArg (fun y : ℝ≥0∞ => countArc e (path i) * y)
  exact equal_mass ((h.support i).mono hst)

theorem Block.early (h : Block r a b u v μ L) (e : Arc) {x : ℝ} (hx : x ≤ a) :
    (populations μ).cumulative e x = 0 := by
  have he : (populations μ).edgeMass e (Icc 0 x) =
      (populations μ).edgeMass e ∅ := by
    apply h.edge_agree
    intro m hm
    constructor
    · intro hp
      exact False.elim (not_lt_of_ge (hp.2.trans hx) hm.1)
    · intro hp
      exact False.elim hp
  rw [Traffic.cumulative, he]
  simp [Traffic.edgeMass]

theorem Block.late (h : Block r a b u v μ L) (e : Arc) {x : ℝ} (hx : b ≤ x) :
    (populations μ).cumulative e x = (populations μ).cumulative e b := by
  unfold Traffic.cumulative
  apply congrArg ENNReal.toReal
  apply h.edge_agree
  intro m hm
  exact ⟨fun hp => ⟨hp.1, hm.2⟩, fun hp => ⟨hp.1, hp.2.trans hx⟩⟩

theorem Block.bounded (h : Block r a b u v μ L) (e : Arc) (s : Set ℝ) :
    (populations μ).edgeMass e s ≠ ⊤ := by
  exact ne_of_lt (lt_of_le_of_lt ((populations μ).edgeMass_mono e (subset_univ s))
    (lt_top_iff_ne_top.mpr (h.finite e)))

theorem Block.cumulative_combined (h : Block r a b u v μ L)
    (k : Block r b c v z ν K) (e : Arc) (x : ℝ) :
    (populations (combined μ ν)).cumulative e x =
      (populations μ).cumulative e x + (populations ν).cumulative e x := by
  unfold Traffic.cumulative
  rw [edge_combined, ENNReal.toReal_add (h.bounded e _) (k.bounded e _)]

theorem tight_transfer {x : ℝ} {w : List Arc} (he : ∀ j, K j x = L j x)
    (ht : graph.Tight L x w) : graph.Tight K x w := by
  induction w with
  | nil => trivial
  | cons e w ih =>
    constructor
    · rw [he, he]
      exact ht.1
    · exact ih ht.2

/-- Joining two disjoint departure populations preserves the full source
measure. The common breakpoint belongs only to the earlier population. -/
theorem Block.supply_combined (h : Block r a b u v μ L)
    (k : Block r b c v z ν K) (s : Set ℝ) (hs : MeasurableSet s) :
    (∑' i, combined μ ν i s) = volume (s ∩ Ioc a c) := by
  have hi : s ∩ Ioc a c = (s ∩ Ioc a b) ∪ (s ∩ Ioc b c) := by
    ext x
    constructor
    · rintro ⟨hx, hax, hxc⟩
      rcases le_or_gt x b with hxb | hbx
      · exact Or.inl ⟨hx, hax, hxb⟩
      · exact Or.inr ⟨hx, hbx, hxc⟩
    · rintro (⟨hx, hax, hxb⟩ | ⟨hx, hbx, hxc⟩)
      · exact ⟨hx, hax, hxb.trans k.order⟩
      · exact ⟨hx, h.order.trans_lt hbx, hxc⟩
  have hd : Disjoint (s ∩ Ioc a b) (s ∩ Ioc b c) := by
    exact Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2.2 hy.2.1
  have hadd : (∑' i, combined μ ν i s) = (∑' i, μ i s) + (∑' i, ν i s) := by
    simp only [combined, Measure.add_apply, tsum_fintype, Finset.sum_add_distrib]
  rw [hadd, h.supply s hs, k.supply s hs, hi, measure_union hd (hs.inter measurableSet_Ioc)]

/-- Concatenation preserves actual cumulative arc masses, including the
mass accumulated before the later block began. -/
theorem Segment.join (h : Segment r a b u v) (k : Segment r b c v z) :
    Segment r a c u z := by
  obtain ⟨μ, L, h₁⟩ := h
  obtain ⟨ν, K, h₂⟩ := k
  let H : Labels := fun j x => L j x + (K j x - v j)
  have first (j : Vertex) (x : ℝ) (hx : x ≤ b) : H j x = L j x := by
    simp only [H, h₂.before j x hx, sub_self, add_zero]
  have second (j : Vertex) (x : ℝ) (hx : b ≤ x) : H j x = K j x := by
    change L j x + (K j x - v j) = K j x
    rw [h₁.after j x hx]
    ring
  refine ⟨combined μ ν, H, h₁.start, h₁.order.trans h₂.order,
    h₁.supply_combined h₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [edge_combined]
    exact ENNReal.add_ne_top.mpr ⟨h₁.finite e, h₂.finite e⟩
  · intro j x hx
    rw [first j x (hx.trans h₁.order)]
    exact h₁.before j x hx
  · intro j x hx
    rw [second j x (h₂.order.trans hx)]
    exact h₂.after j x hx
  · intro j
    exact (h₁.cont j).add ((h₂.cont j).sub continuous_const)
  · intro j x hx y hy hxy
    rcases le_or_gt y b with hyb | hby
    · rw [first j x (hxy.le.trans hyb), first j y hyb]
      exact h₁.inc j ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
    rcases le_or_gt b x with hbx | hxb
    · rw [second j x hbx, second j y hby.le]
      exact h₂.inc j ⟨hbx, hxy.le.trans hy.2⟩ ⟨hby.le, hy.2⟩ hxy
    · have hl := h₁.inc j (show x ∈ Icc a b from ⟨hx.1, hxb.le⟩)
        (show b ∈ Icc a b from ⟨h₁.order, le_rfl⟩) hxb
      have hr := h₂.inc j (show b ∈ Icc b c from ⟨le_rfl, h₂.order⟩)
        (show y ∈ Icc b c from ⟨hby.le, hy.2⟩) hby
      rw [h₁.after j b le_rfl] at hl
      rw [h₂.before j b le_rfl] at hr
      rw [first j x hxb.le, second j y hby.le]
      exact hl.trans hr
  · intro x hx
    rcases le_total x b with hxb | hbx
    · rw [first .s x hxb]
      exact h₁.source x ⟨hx.1, hxb⟩
    · rw [second .s x hbx]
      exact h₂.source x ⟨hbx, hx.2⟩
  · intro e
    apply Queue.Tracks.join (b := b)
    · refine Queue.Tracks.shift (h₁.tracks e) 0
        (fun x hx => first _ x hx.2) (fun x hx => first _ x hx.2) ?_
      intro x hx
      rw [h₁.cumulative_combined h₂, h₂.early e hx.2]
    · refine Queue.Tracks.shift (h₂.tracks e) ((populations μ).cumulative e b)
        (fun x hx => second _ x hx.1) (fun x hx => second _ x hx.1) ?_
      intro x hx
      rw [h₁.cumulative_combined h₂, h₁.late e hx.1, add_comm]
  · intro i
    have ht₁ : ∀ᵐ x ∂(μ i), graph.Tight H x (path i) := by
      filter_upwards [h₁.support i, h₁.tight i] with x hx ht
      exact tight_transfer (fun j => first j x hx.2) ht
    have ht₂ : ∀ᵐ x ∂(ν i), graph.Tight H x (path i) := by
      filter_upwards [h₂.support i, h₂.tight i] with x hx ht
      exact tight_transfer (fun j => second j x hx.1.le) ht
    change ∀ᵐ x ∂(μ i + ν i), graph.Tight H x (path i)
    apply ae_iff.mpr
    rw [Measure.add_apply, ae_iff.mp ht₁, ae_iff.mp ht₂, add_zero]

/-- A block beginning at the origin gives a certificate for the actual
network, with the specified endpoint at every vertex. -/
theorem Segment.certificate {M : ℝ} (h : Segment r 0 M (fun _ => 0) v) :
    ∃ μ L, graph.Certificate M r (populations μ) L ∧ ∀ j, L j M = v j := by
  obtain ⟨μ, L, hh⟩ := h
  refine ⟨μ, L, ?_, fun j => hh.after j M le_rfl⟩
  refine ⟨hh.supply, valid, hh.finite, ?_, hh.source, hh.tracks, hh.tight⟩
  intro j
  exact ⟨hh.before j 0 le_rfl, hh.inc j, (hh.cont j).continuousOn⟩

/-- Route weights are constant on one mass interval. Each population is a
scaled restriction of Lebesgue measure, so no atom is placed at a switch. -/
def slice (a b : ℝ) (w : Route → ℝ) : Masses :=
  fun i => ENNReal.ofReal (w i) • (volume.restrict (Ioc a b))

theorem slice_apply {s : Set ℝ} (hs : MeasurableSet s) (a b : ℝ)
    (w : Route → ℝ) (i : Route) :
    slice a b w i s = ENNReal.ofReal (w i) * volume (s ∩ Ioc a b) := by
  rw [slice, Measure.smul_apply, Measure.restrict_apply hs]
  rfl

theorem slice_support (a b : ℝ) (w : Route → ℝ) (i : Route) :
    ∀ᵐ x ∂(slice a b w i), x ∈ Ioc a b := by
  apply ae_iff.mpr
  change slice a b w i (Ioc a b)ᶜ = 0
  rw [slice_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty, mul_zero]

theorem slice_supply {w : Route → ℝ} (hn : ∀ i, 0 ≤ w i)
    (ht : (∑ i, w i) = 1) (a b : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (∑' i, slice a b w i s) = volume (s ∩ Ioc a b) := by
  have he : ENNReal.ofReal (∑ i, w i) = ∑ i, ENNReal.ofReal (w i) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)
  simp only [tsum_fintype, slice_apply hs]
  rw [← Finset.sum_mul, ← he, ht, ENNReal.ofReal_one, one_mul]

theorem route_sum (w : Route → ℝ) :
    (∑ i, w i) = w .viaAY + (w .viaXB + (w .directShort +
      (w .directLong + w .viaXT))) := by
  have hu : (Finset.univ : Finset Route) =
      {Route.viaAY, Route.viaXB, Route.directShort, Route.directLong, Route.viaXT} := rfl
  rw [hu]
  simp

/-- Fractions traversing each arc, calculated from the assigned routes. -/
def load (w : Route → ℝ) : Arc → ℝ
  | .sa => w .viaAY + (w .viaXB + w .viaXT)
  | .sb => w .directShort + w .directLong
  | .ax => w .viaXB + w .viaXT
  | .ay => w .viaAY
  | .xb => w .viaXB
  | .short => w .viaXB + w .directShort
  | .long => w .directLong
  | .yt => w .viaAY + (w .viaXB + (w .directShort + w .directLong))
  | .xt => w .viaXT

theorem count_finite (e : Arc) (i : Route) : countArc e (path i) ≠ ⊤ := by
  cases e <;> cases i <;> simp [path, countArc]

theorem load_eq (w : Route → ℝ) (e : Arc) :
    load w e = ∑ i, (countArc e (path i)).toReal * w i := by
  rw [route_sum]
  cases e <;> simp [load, path, countArc]

theorem load_nonneg {w : Route → ℝ} (hn : ∀ i, 0 ≤ w i) (e : Arc) :
    0 ≤ load w e := by
  rw [load_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (hn i)

theorem slice_edgeMass {w : Route → ℝ} (hn : ∀ i, 0 ≤ w i)
    (a b : ℝ) (e : Arc) {s : Set ℝ} (hs : MeasurableSet s) :
    (populations (slice a b w)).edgeMass e s =
      ENNReal.ofReal (load w e) * volume (s ∩ Ioc a b) := by
  have he : ENNReal.ofReal (load w e) =
      ∑ i, countArc e (path i) * ENNReal.ofReal (w i) := by
    rw [load_eq, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg ENNReal.toReal_nonneg (hn i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (count_finite e i)]
  rw [he, Finset.sum_mul]
  simp only [Traffic.edgeMass, populations, tsum_fintype, slice_apply hs, mul_assoc]

theorem slice_finite {w : Route → ℝ} (hn : ∀ i, 0 ≤ w i)
    (a b : ℝ) (e : Arc) : (populations (slice a b w)).edgeMass e univ ≠ ⊤ := by
  rw [slice_edgeMass hn a b e MeasurableSet.univ, univ_inter, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- On its own interval a constant split contributes exactly its arc
fraction times elapsed departure mass. -/
theorem slice_cumulative {w : Route → ℝ} (hn : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (e : Arc) {x : ℝ} (hx : x ∈ Icc a b) :
    (populations (slice a b w)).cumulative e x = load w e * (x - a) := by
  have hi : Icc 0 x ∩ Ioc a b = Ioc a x := by
    ext m
    constructor
    · exact fun hm => ⟨hm.2.1, hm.1.2⟩
    · exact fun hm => ⟨⟨ha.trans hm.1.le, hm.2⟩, ⟨hm.1, hm.2.trans hx.2⟩⟩
  rw [Traffic.cumulative, slice_edgeMass hn a b e measurableSet_Icc, hi,
    Real.volume_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (load_nonneg hn e), ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1)]

/-- Affine clocks on a block, extended by their endpoint values. -/
def line (a b : ℝ) (u s : Times) : Labels :=
  fun j x => u j + (min (max x a) b - a) * s j

theorem line_inside {s : Times} {x : ℝ} (hx : x ∈ Icc a b) (j : Vertex) :
    line a b u s j x = u j + (x - a) * s j := by
  rw [line, max_eq_left hx.1, min_eq_left hx.2]

/-- The busy and free alternatives of the reflection test, expressed
using the endpoint gaps and the slope on a single affine block. -/
def ArcRule (u v s : Times) (w : Route → ℝ) (e : Arc) : Prop :=
  (u (tail e) + transit e ≤ u (head e) ∧
    v (tail e) + transit e ≤ v (head e) ∧ load w e = s (head e) * capacity e) ∨
  (u (head e) ≤ u (tail e) + transit e ∧
    v (head e) ≤ v (tail e) + transit e ∧ load w e ≤ s (tail e) * capacity e)

def tightAt (u : Times) (i : Route) : Prop :=
  graph.Tight (fun j _ => u j) 0 (path i)

/-- All obligations on an affine block reduce to finite arithmetic. -/
structure Row (r a b : ℝ) (u v s : Times) (w : Route → ℝ) : Prop where
  start : 0 ≤ a
  order : a ≤ b
  positive : ∀ j, 0 < s j
  change : ∀ j, v j = u j + (b - a) * s j
  source : u .s = a / r
  speed : s .s = 1 / r
  nonneg : ∀ i, 0 ≤ w i
  total : (∑ i, w i) = 1
  rule : ∀ e, ArcRule u v s w e
  used : ∀ i, 0 < w i → tightAt u i ∧ tightAt v i

variable {s : Times} {w : Route → ℝ}

/-- Endpoint inequalities between affine clocks persist between endpoints. -/
theorem Row.between (h : Row r a b u v s w) {x : ℝ} (hx : x ∈ Icc a b)
    (j k : Vertex) (p q : ℝ)
    (hu : u j + p ≤ u k + q) (hv : v j + p ≤ v k + q) :
    line a b u s j x + p ≤ line a b u s k x + q := by
  rw [line_inside hx, line_inside hx]
  rw [h.change j, h.change k] at hv
  rcases le_total (s j) (s k) with hjk | hkj
  · have hh := mul_le_mul_of_nonneg_left hjk (sub_nonneg.mpr hx.1)
    linarith only [hu, hh]
  · have hh := mul_le_mul_of_nonneg_left hkj (sub_nonneg.mpr hx.2)
    simp only [sub_mul] at hv hh ⊢
    linarith only [hv, hh]

theorem Row.busy_gap (h : Row r a b u v s w) {x : ℝ} (hx : x ∈ Icc a b)
    (e : Arc) (hu : u (tail e) + transit e ≤ u (head e))
    (hv : v (tail e) + transit e ≤ v (head e)) :
    line a b u s (tail e) x + transit e ≤ line a b u s (head e) x := by
  simpa only [add_zero] using h.between hx (tail e) (head e) (transit e) 0
    (by simpa only [add_zero] using hu) (by simpa only [add_zero] using hv)

theorem Row.free_gap (h : Row r a b u v s w) {x : ℝ} (hx : x ∈ Icc a b)
    (e : Arc) (hu : u (head e) ≤ u (tail e) + transit e)
    (hv : v (head e) ≤ v (tail e) + transit e) :
    line a b u s (head e) x ≤ line a b u s (tail e) x + transit e := by
  simpa only [add_zero] using h.between hx (head e) (tail e) 0 (transit e)
    (by simpa only [add_zero] using hu) (by simpa only [add_zero] using hv)

theorem Row.tight_inside (h : Row r a b u v s w) {x : ℝ} (hx : x ∈ Icc a b)
    (p : List Arc) (hu : graph.Tight (fun j _ => u j) 0 p)
    (hv : graph.Tight (fun j _ => v j) 0 p) :
    graph.Tight (line a b u s) x p := by
  induction p with
  | nil => trivial
  | cons e p ih =>
    exact ⟨h.busy_gap hx e hu.1 hv.1, ih hu.2 hv.2⟩

theorem Row.track (h : Row r a b u v s w) (e : Arc) :
    Queue.Tracks (capacity e) (transit e) (line a b u s (tail e))
      (line a b u s (head e)) ((populations (slice a b w)).cumulative e) a b := by
  have hc : 0 < capacity e := graph.cap_pos e
  have df (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      (populations (slice a b w)).cumulative e y -
        (populations (slice a b w)).cumulative e x = (y - x) * load w e := by
    rw [slice_cumulative h.nonneg h.start e hy, slice_cumulative h.nonneg h.start e hx]
    ring
  have dl (j : Vertex) (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      line a b u s j y - line a b u s j x = (y - x) * s j := by
    rw [line_inside hy, line_inside hx]
    ring
  rcases h.rule e with ⟨hu, hv, hf⟩ | ⟨hu, hv, hf⟩
  · apply Queue.tracks_busy hc (fun _ hx => h.busy_gap hx e hu hv)
    intro x y hax hxy hyb
    have hx : x ∈ Icc a b := ⟨hax, hxy.trans hyb⟩
    have hy : y ∈ Icc a b := ⟨hax.trans hxy, hyb⟩
    rw [df x y hx hy, dl _ x y hx hy, hf, mul_assoc]
  · apply Queue.tracks_free hc (fun _ hx => h.free_gap hx e hu hv)
    intro x y hax hxy hyb
    have hx : x ∈ Icc a b := ⟨hax, hxy.trans hyb⟩
    have hy : y ∈ Icc a b := ⟨hax.trans hxy, hyb⟩
    rw [df x y hx hy, dl _ x y hx hy, mul_assoc]
    exact mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hxy)

/-- Realize a checked row by explicit route measures and clipped affine clocks. -/
theorem Row.segment (h : Row r a b u v s w) : Segment r a b u v := by
  refine ⟨slice a b w, line a b u s, h.start, h.order,
    slice_supply h.nonneg h.total a b, slice_finite h.nonneg a b,
    ?_, ?_, ?_, ?_, ?_, h.track, ?_⟩
  · intro j x hx
    rw [line, max_eq_right hx, min_eq_left h.order, sub_self, zero_mul, add_zero]
  · intro j x hx
    rw [line, min_eq_right (hx.trans (le_max_left x a)), h.change j]
  · intro j
    have hc : Continuous (fun x : ℝ => min (max x a) b) :=
      (continuous_id.max continuous_const).min continuous_const
    exact continuous_const.add ((hc.sub continuous_const).mul continuous_const)
  · intro j x hx y hy hxy
    rw [line_inside hx, line_inside hy]
    exact add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_right (by linarith only [hxy]) (h.positive j))
  · intro x hx
    rw [line_inside hx, h.source, h.speed]
    ring
  · intro i
    rcases (h.nonneg i).eq_or_lt with hi | hi
    · simp [slice, ← hi]
    · obtain ⟨hu, hv⟩ := h.used i hi
      filter_upwards [slice_support a b w i] with x hx
      exact h.tight_inside ⟨hx.1.le, hx.2⟩ (path i) hu hv

/-- Coordinates are ordered as source, a, x, b, y, sink. -/
def point (S A X B Y T : ℝ) : Times
  | .s => S
  | .a => A
  | .x => X
  | .b => B
  | .y => Y
  | .t => T

def shares (ay xb bs bl xt : ℝ) : Route → ℝ
  | .viaAY => ay
  | .viaXB => xb
  | .directShort => bs
  | .directLong => bl
  | .viaXT => xt

/-- The first eight units at rate 24, including the first tie on sb. -/
theorem first_slow : Segment 24 0 8 (fun _ => 0)
    (point (1 / 3) (8 / 15) (10 / 9) (4 / 3) (4 / 3) 8) := by
  refine Row.segment (s := point (1 / 24) (1 / 15) (5 / 36) (1 / 6) (1 / 6) 1)
    (w := shares (5 / 6) (1 / 6) 0 0 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

end Example

end Evacuation

end



noncomputable section

namespace Evacuation
namespace Example

set_option maxHeartbeats 800000

/- The second interval ends when the queue on ax empties. The third
interval has the same route shares but a different slope at x. -/

def slowAX : Times :=
  point (23 / 17) (100 / 51) (100 / 51) (40 / 17) (92 / 17) (552 / 17)

def slowLong : Times :=
  point (3 / 2) (13 / 6) (13 / 6) (5 / 2) 6 36

def slowXT : Times :=
  point (235 / 132) (4019 / 1650) (30 / 11) (349 / 110) (367 / 55) (470 / 11)

def slowEnd : Times :=
  point (43 / 24) (2573 / 1050) (20 / 7) (223 / 70) (234 / 35) (300 / 7)

theorem second_slow : Segment 24 8 (552 / 17)
    (point (1 / 3) (8 / 15) (10 / 9) (4 / 3) (4 / 3) 8) slowAX := by
  unfold slowAX
  refine Row.segment (s := point (1 / 24) (7 / 120) (5 / 144) (1 / 24) (1 / 6) 1)
    (w := shares (5 / 6) (1 / 24) (1 / 8) 0 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

theorem third_slow : Segment 24 (552 / 17) 36 slowAX slowLong := by
  unfold slowAX slowLong
  refine Row.segment (s := point (1 / 24) (7 / 120) (7 / 120) (1 / 24) (1 / 6) 1)
    (w := shares (5 / 6) (1 / 24) (1 / 8) 0 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

theorem fourth_slow : Segment 24 36 (470 / 11) slowLong slowXT := by
  unfold slowLong slowXT
  refine Row.segment (s := point (1 / 24) (1 / 25) (1 / 12) (1 / 10) (1 / 10) 1)
    (w := shares (1 / 2) (1 / 10) 0 (2 / 5) 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

theorem fifth_slow : Segment 24 (470 / 11) 43 slowXT slowEnd := by
  unfold slowXT slowEnd
  refine Row.segment (s := point (1 / 24) (17 / 315) (10 / 21) (1 / 21) (1 / 21) (10 / 21))
    (w := shares (5 / 21) (1 / 21) 0 (4 / 21) (11 / 21)) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

/-- All 43 units of mass at source rate 24. -/
theorem slow_schedule : Segment 24 0 43 (fun _ => 0) slowEnd :=
  Segment.join (Segment.join (Segment.join (Segment.join first_slow second_slow)
    third_slow) fourth_slow) fifth_slow

/- The same network and total mass, with source rate 30. -/

def fastSB : Times :=
  point (1 / 4) (1 / 2) (25 / 24) (5 / 4) (5 / 4) (15 / 2)

def fastAX : Times :=
  point (23 / 27) (125 / 81) (125 / 81) (50 / 27) (115 / 27) (230 / 9)

def fastLong : Times :=
  point (9 / 8) (121 / 60) (121 / 60) (17 / 8) (45 / 8) (135 / 4)

def fastXT : Times :=
  point (9409 / 6600) (39227 / 16500) (609 / 220) (6659 / 2200) (14359 / 2200) (9409 / 220)

def fastEnd : Times :=
  point (43 / 30) (12547 / 5250) (403 / 140) (4253 / 1400) (9153 / 1400) (6003 / 140)

theorem first_fast : Segment 30 0 (15 / 2) (fun _ => 0) fastSB := by
  unfold fastSB
  refine Row.segment (s := point (1 / 30) (1 / 15) (5 / 36) (1 / 6) (1 / 6) 1)
    (w := shares (5 / 6) (1 / 6) 0 0 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

theorem second_fast : Segment 30 (15 / 2) (230 / 9) fastSB fastAX := by
  unfold fastSB fastAX
  refine Row.segment (s := point (1 / 30) (13 / 225) (1 / 36) (1 / 30) (1 / 6) 1)
    (w := shares (5 / 6) (1 / 30) (2 / 15) 0 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

theorem third_fast : Segment 30 (230 / 9) (135 / 4) fastAX fastLong := by
  unfold fastAX fastLong
  refine Row.segment (s := point (1 / 30) (13 / 225) (13 / 225) (1 / 30) (1 / 6) 1)
    (w := shares (5 / 6) (1 / 30) (2 / 15) 0 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

theorem fourth_fast : Segment 30 (135 / 4) (9409 / 220) fastLong fastXT := by
  unfold fastLong fastXT
  refine Row.segment (s := point (1 / 30) (1 / 25) (1 / 12) (1 / 10) (1 / 10) 1)
    (w := shares (1 / 2) (1 / 10) 0 (2 / 5) 0) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

theorem fifth_fast : Segment 30 (9409 / 220) 43 fastXT fastEnd := by
  unfold fastXT fastEnd
  refine Row.segment (s := point (1 / 30) (17 / 315) (10 / 21) (1 / 21) (1 / 21) (10 / 21))
    (w := shares (5 / 21) (1 / 21) 0 (4 / 21) (11 / 21)) ?_
  constructor
  · norm_num
  · norm_num
  · intro j; cases j <;> norm_num [point]
  · intro j; cases j <;> norm_num [point]
  · norm_num [point]
  · norm_num [point]
  · intro i; cases i <;> norm_num [shares]
  · rw [route_sum]; norm_num [shares]
  · intro e
    cases e <;> norm_num [ArcRule, tail, head, transit, capacity, load, shares, point]
  · intro i
    cases i <;> norm_num [tightAt, graph, Network.Tight, path, tail, head, transit, shares, point]

/-- All 43 units of mass at source rate 30. -/
theorem fast_schedule : Segment 30 0 43 (fun _ => 0) fastEnd :=
  Segment.join (Segment.join (Segment.join (Segment.join first_fast second_fast)
    third_fast) fourth_fast) fifth_fast

/-- The two realized equilibrium completion times, in absolute clock time. -/
theorem completion_witnesses :
    (∃ (μ : Masses) (A : Arc → ℝ → ℝ),
      graph.Equilibrium 43 24 (populations μ) A ∧
      graph.Completes 24 (populations μ) A (300 / 7)) ∧
    (∃ (ν : Masses) (B : Arc → ℝ → ℝ),
      graph.Equilibrium 43 30 (populations ν) B ∧
      graph.Completes 30 (populations ν) B (6003 / 140)) := by
  constructor
  · obtain ⟨μ, L, h, hL⟩ := slow_schedule.certificate
    obtain ⟨he, hc⟩ := h.realize (by norm_num)
    rw [hL] at hc
    exact ⟨μ, graph.labelInput (populations μ) L, he, hc⟩
  · obtain ⟨ν, K, h, hK⟩ := fast_schedule.certificate
    obtain ⟨he, hc⟩ := h.realize (by norm_num)
    rw [hK] at hc
    exact ⟨ν, graph.labelInput (populations ν) K, he, hc⟩

theorem endpoint_gap : fastEnd graph.sink - slowEnd graph.sink = 3 / 140 := by
  change (6003 / 140 : ℝ) - 300 / 7 = 3 / 140
  norm_num

end Example
end Evacuation

end

/-- Absolute equilibrium evacuation time can increase with the source rate,
even with a common finite network, empty initial queues and fixed volume. -/
theorem resolution : ¬ Evacuation.FasterNeverLater := by
  obtain ⟨μ, L, hl, hL⟩ := Evacuation.Example.slow_schedule.certificate
  obtain ⟨ν, K, hk, hK⟩ := Evacuation.Example.fast_schedule.certificate
  refine Evacuation.reverse_of_certificates Evacuation.Example.reachable
    (show (0 : ℝ) < 43 by norm_num)
    (show (0 : ℝ) < 24 by norm_num)
    (show (24 : ℝ) < 30 by norm_num) hl hk ?_
  rw [hL, hK]
  apply sub_pos.mp
  rw [Evacuation.Example.endpoint_gap]
  norm_num

#print axioms resolution
