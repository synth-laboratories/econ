
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace MultiUnit

/-- A report on 0 through m, extended constantly past m. -/
structure Report (m : ℕ) where
  val : ℕ → ℝ
  zero : val 0 = 0
  mono : Monotone val
  cap : ∀ j, m ≤ j → val j = val m

instance {m : ℕ} : CoeFun (Report m) (fun _ => ℕ → ℝ) := ⟨Report.val⟩

variable {m : ℕ} {α : ℝ}

theorem Report.nonneg (a : Report m) (j : ℕ) : 0 ≤ a j := by
  have h := a.mono (Nat.zero_le j)
  rw [a.zero] at h
  exact h

def zeroReport (m : ℕ) : Report m where
  val := fun _ => 0
  zero := rfl
  mono := fun _ _ _ => le_rfl
  cap := fun _ _ => rfl

/-- Outside the indicated parameter domain this defaults to the zero report. -/
def step (m k : ℕ) (x X : ℝ) : Report m :=
  if h : 0 < k ∧ k ≤ m ∧ 0 ≤ x ∧ x ≤ X then
    { val := fun i => if m ≤ i then X else if k ≤ i then x else 0
      zero := by
        have hk := h.1
        have hkm := h.2.1
        simp [show ¬m ≤ 0 by omega, show ¬k ≤ 0 by omega]
      mono := by
        intro i j hij
        have hx := h.2.2.1
        have hxX := h.2.2.2
        change (if m ≤ i then X else if k ≤ i then x else 0) ≤
          (if m ≤ j then X else if k ≤ j then x else 0)
        by_cases hj : m ≤ j
        · rw [ite_eq_left hj]
          split
          · exact le_rfl
          · split
            · exact hxX
            · exact hx.trans hxX
        · have hi : ¬m ≤ i := fun hi => hj (hi.trans hij)
          rw [ite_eq_right hi, ite_eq_right hj]
          by_cases hki : k ≤ i
          · rw [ite_eq_left hki, ite_eq_left (hki.trans hij)]
          · rw [ite_eq_right hki]
            split
            · exact hx
            · exact le_rfl
      cap := by
        intro j hj
        simp [hj] }
  else zeroReport m

theorem step_apply {k i : ℕ} {x X : ℝ} (hk : 0 < k) (hkm : k ≤ m)
    (hx : 0 ≤ x) (hxX : x ≤ X) :
    step m k x X i = if m ≤ i then X else if k ≤ i then x else 0 := by
  have h : 0 < k ∧ k ≤ m ∧ 0 ≤ x ∧ x ≤ X := ⟨hk, hkm, hx, hxX⟩
  simp only [step, dite_eq_left h]

abbrev flat (m k : ℕ) (x : ℝ) : Report m := step m k x x

theorem flat_apply {k i : ℕ} {x : ℝ} (hk : 0 < k) (hkm : k ≤ m)
    (hx : 0 ≤ x) : flat m k x i = if k ≤ i then x else 0 := by
  rw [step_apply hk hkm hx le_rfl]
  by_cases hi : m ≤ i
  · rw [ite_eq_left hi, ite_eq_left (hkm.trans hi)]
  · rw [ite_eq_right hi]

/-- The first argument is always the bidder's own report. -/
structure Rule (m : ℕ) where
  qty : Report m → Report m → ℕ
  pay : Report m → Report m → ℝ

def Rule.Truthful (R : Rule m) : Prop :=
  ∀ a b d : Report m,
    a (R.qty d b) - R.pay d b ≤ a (R.qty a b) - R.pay a b

/-- Two bidders, with the arguments reversed for the second bidder's rule.
The welfare inequality is imposed against every feasible benchmark. -/
structure Duel (m : ℕ) (α : ℝ) where
  A : Rule m
  B : Rule m
  half : 1 / 2 < α
  truthA : A.Truthful
  truthB : B.Truthful
  feasible : ∀ a b, A.qty a b + B.qty b a ≤ m
  guarantee : ∀ (a b : Report m) (i j : ℕ), i + j ≤ m →
    α * (a i + b j) ≤ a (A.qty a b) + b (B.qty b a)

/-- Subtracting the payment at the zero report does not affect incentives. -/
def Rule.charge (R : Rule m) (a b : Report m) : ℝ :=
  R.pay a b - R.pay (zeroReport m) b

/-- A flat bid high enough to force at least k units when 0 < k ≤ m. -/
def probe (b : Report m) (k : ℕ) : Report m := flat m k (2 * b m + 1)

def Rule.price (R : Rule m) (b : Report m) (k : ℕ) : ℝ :=
  R.charge (probe b k) b

namespace Duel

variable (G : Duel m α)

def flip : Duel m α where
  A := G.B
  B := G.A
  half := G.half
  truthA := G.truthB
  truthB := G.truthA
  feasible := by
    intro b a
    rw [Nat.add_comm]
    exact G.feasible a b
  guarantee := by
    intro b a j i hij
    rw [add_comm (b j) (a i), add_comm (b (G.B.qty b a))]
    exact G.guarantee a b i j (by omega)

theorem bound (a b : Report m) : G.A.qty a b ≤ m := by
  have h := G.feasible a b
  omega

theorem ic (a b d : Report m) :
    a (G.A.qty d b) - G.A.charge d b ≤ a (G.A.qty a b) - G.A.charge a b := by
  unfold Rule.charge
  linarith only [G.truthA a b d]

theorem charge_nonneg (a b : Report m) : 0 ≤ G.A.charge a b := by
  have h := G.truthA (zeroReport m) b a
  change (0 : ℝ) - G.A.pay a b ≤ 0 - G.A.pay (zeroReport m) b at h
  unfold Rule.charge
  linarith only [h]

theorem ir (a b : Report m) : 0 ≤ a (G.A.qty a b) - G.A.charge a b := by
  have h := G.ic a b (zeroReport m)
  have hz : G.A.charge (zeroReport m) b = 0 := sub_self _
  rw [hz, sub_zero] at h
  exact (a.nonneg _).trans h

theorem forced_flat (b : Report m) {k : ℕ} {x : ℝ}
    (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x) (hbig : b m < α * x) :
    k ≤ G.A.qty (flat m k x) b := by
  by_contra hq
  have h := G.guarantee (flat m k x) b k 0 (by omega)
  have hw : flat m k x k = x := by
    rw [flat_apply hk hkm hx, ite_eq_left (le_refl k)]
  have hl : flat m k x (G.A.qty (flat m k x) b) = 0 := by
    rw [flat_apply hk hkm hx, ite_eq_right hq]
  rw [hw, b.zero, add_zero, hl, zero_add] at h
  have hb : G.B.qty b (flat m k x) ≤ m := G.flip.bound b (flat m k x)
  exact (not_le_of_gt hbig) (h.trans (b.mono hb))

theorem probe_wins (b : Report m) {k : ℕ} (hkm : k ≤ m) :
    k ≤ G.A.qty (probe b k) b := by
  by_cases hk : 0 < k
  · have hx : 0 < 2 * b m + 1 := by linarith [b.nonneg m]
    have ht := mul_lt_mul_of_pos_right G.half hx
    exact G.forced_flat b hk hkm hx.le (by linarith only [ht])
  · omega

theorem price_zero (b : Report m) : G.A.price b 0 = 0 := by
  have hz : probe b 0 = zeroReport m := by simp [probe, flat, step]
  unfold Rule.price Rule.charge
  rw [hz, sub_self]

/-- The probe payment really is the minimum charge among reports that
obtain at least k units. This does not require every quantity to be attainable. -/
theorem price_min (a b : Report m) {k : ℕ} (ha : k ≤ G.A.qty a b) :
    G.A.price b k ≤ G.A.charge a b := by
  by_cases hk : 0 < k
  · have hkm := ha.trans (G.bound a b)
    have hp := G.probe_wins b hkm
    have hx : 0 ≤ 2 * b m + 1 := by linarith [b.nonneg m]
    have hv : ∀ i, k ≤ i → probe b k i = 2 * b m + 1 := by
      intro i hi
      rw [probe, flat_apply hk hkm hx, ite_eq_left hi]
    have h := G.ic (probe b k) b a
    rw [hv _ ha, hv _ hp] at h
    unfold Rule.price
    linarith only [h]
  · have hk0 : k = 0 := by omega
    rw [hk0, G.price_zero b]
    exact G.charge_nonneg a b

theorem price_mono (b : Report m) {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    G.A.price b i ≤ G.A.price b j := by
  exact G.price_min (probe b j) b (hij.trans (G.probe_wins b hjm))

theorem menu_lb (a b : Report m) {k : ℕ} (hkm : k ≤ m) :
    a k - G.A.price b k ≤ a (G.A.qty a b) - G.A.charge a b := by
  calc
    _ ≤ a (G.A.qty (probe b k) b) - G.A.charge (probe b k) b :=
      sub_le_sub (a.mono (G.probe_wins b hkm)) le_rfl
    _ ≤ _ := G.ic a b (probe b k)

theorem charge_eq_price (a b : Report m) :
    G.A.charge a b = G.A.price b (G.A.qty a b) := by
  have h := G.menu_lb a b (G.bound a b)
  exact le_antisymm (by linarith only [h]) (G.price_min a b le_rfl)

theorem menu (a b : Report m) {k : ℕ} (hkm : k ≤ m) :
    a k - G.A.price b k ≤ a (G.A.qty a b) - G.A.price b (G.A.qty a b) := by
  rw [← G.charge_eq_price a b]
  exact G.menu_lb a b hkm

end Duel
end MultiUnit


namespace MultiUnit

variable {m k l i : ℕ} {α x X y : ℝ}

theorem step_top (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x) (hxX : x ≤ X) :
    step m k x X m = X := by
  rw [step_apply hk hkm hx hxX, ite_eq_left (le_refl m)]

theorem step_mid (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x) (hxX : x ≤ X)
    (hki : k ≤ i) (him : i < m) : step m k x X i = x := by
  rw [step_apply hk hkm hx hxX, ite_eq_right (not_le.mpr him), ite_eq_left hki]

theorem step_low (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x) (hxX : x ≤ X)
    (hik : i < k) : step m k x X i = 0 := by
  rw [step_apply hk hkm hx hxX, ite_eq_right (not_le.mpr (hik.trans_le hkm)),
    ite_eq_right (not_le.mpr hik)]

theorem step_le (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x) (hxX : x ≤ X)
    (him : i < m) : step m k x X i ≤ x := by
  by_cases hi : k ≤ i
  · exact (step_mid hk hkm hx hxX hi him).le
  · rw [step_low hk hkm hx hxX (lt_of_not_ge hi)]
    exact hx

theorem flat_hit (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x) (hi : k ≤ i) :
    flat m k x i = x := by
  rw [flat_apply hk hkm hx, ite_eq_left hi]

theorem flat_le (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x) (i : ℕ) :
    flat m k x i ≤ x := by
  rw [flat_apply hk hkm hx]
  split
  · exact le_rfl
  · exact hx

theorem flat_positive (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x)
    (h : 0 < flat m k x i) : k ≤ i := by
  by_contra hi
  rw [flat_apply hk hkm hx, ite_eq_right hi] at h
  exact lt_irrefl _ h

/-- Two positive demands that can be met simultaneously. -/
structure Compatible (m k l : ℕ) : Prop where
  left : 0 < k
  right : 0 < l
  fits : k + l ≤ m

namespace Compatible

theorem flip (C : Compatible m k l) : Compatible m l k :=
  ⟨C.right, C.left, by rw [Nat.add_comm]; exact C.fits⟩

theorem lt_m (C : Compatible m k l) : k < m := by
  have h := C.right
  have hf := C.fits
  omega

theorem rest (C : Compatible m k l) : l ≤ m - k := by
  have hf := C.fits
  omega

theorem rest_lt (C : Compatible m k l) : m - k < m := by
  have h := C.left
  have h' := C.lt_m
  omega

end Compatible

/-- Within this open interval, serving both demands beats any single
interior value by the factor needed for the welfare guarantee. -/
structure Band (α : ℝ) where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  proper : lo < hi
  narrow : hi < α * (lo + lo)

namespace Band

def In (I : Band α) (x : ℝ) : Prop := I.lo < x ∧ x < I.hi

theorem positive (I : Band α) (hx : I.In x) : 0 < x := I.pos.trans hx.1

theorem down (I : Band α) (hx : I.In x) {c : ℝ} (hc : c < x) :
    ∃ r : ℝ, I.In r ∧ c < r ∧ r < x := by
  obtain ⟨r, hr, hrx⟩ := exists_between (max_lt_iff.mpr ⟨hx.1, hc⟩)
  obtain ⟨hl, hcr⟩ := max_lt_iff.mp hr
  exact ⟨r, ⟨hl, hrx.trans hx.2⟩, hcr, hrx⟩

theorem up (I : Band α) (hx : I.In x) {c : ℝ} (hc : x < c) :
    ∃ r : ℝ, I.In r ∧ x < r ∧ r < c := by
  obtain ⟨r, hxr, hr⟩ := exists_between (lt_min_iff.mpr ⟨hx.2, hc⟩)
  obtain ⟨hu, hrc⟩ := lt_min_iff.mp hr
  exact ⟨r, ⟨hx.1.trans hxr, hu⟩, hxr, hrc⟩

theorem around (ha : 1 / 2 < α) (hx : 0 < x) : ∃ I : Band α, I.In x := by
  have hp : 0 < α + α := by linarith only [ha]
  have ht : x / (α + α) < x := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [mul_lt_mul_of_pos_right ha hx]
  obtain ⟨L, hL, hLx⟩ := exists_between ht
  have hLp := (div_pos hx hp).trans hL
  have hn : x < α * (L + L) := by
    linarith only [(div_lt_iff₀ hp).mp hL]
  obtain ⟨U, hxU, hU⟩ := exists_between hn
  exact ⟨⟨L, U, hLp, hLx.trans hxU, hU⟩, hLx, hxU⟩

end Band

namespace Duel

variable (G : Duel m α) {I : Band α}

theorem other_zero {a b : Report m} (hw : G.A.qty a b = m) :
    G.B.qty b a = 0 := by
  have hf := G.feasible a b
  omega

theorem won_price (a b : Report m) (hw : k ≤ G.A.qty a b) :
    G.A.price b k ≤ a (G.A.qty a b) := by
  linarith only [G.price_min a b hw, G.ir a b]

theorem positive_value (a b : Report m) (hkm : k ≤ m) (hp : G.A.price b k < a k) :
    0 < a (G.A.qty a b) := by
  linarith only [G.menu_lb a b hkm, G.charge_nonneg a b, hp]

theorem flat_price_le (b : Report m) (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x)
    (hw : k ≤ G.A.qty (flat m k x) b) : G.A.price b k ≤ x := by
  have h := G.won_price (flat m k x) b hw
  rw [flat_hit hk hkm hx hw] at h
  exact h

theorem flat_price_ge (b : Report m) (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x)
    (hl : G.A.qty (flat m k x) b < k) : x ≤ G.A.price b k := by
  apply le_of_not_gt
  intro hp
  have hv : G.A.price b k < flat m k x k := by
    rw [flat_hit hk hkm hx le_rfl]
    exact hp
  exact (not_le_of_gt hl) (flat_positive hk hkm hx
    (G.positive_value (flat m k x) b hkm hv))

theorem step_get (b : Report m) (hk : 0 < k) (hkm : k < m) (hx : 0 ≤ x)
    (hxX : x ≤ X) (hp : G.A.price b k < x) : k ≤ G.A.qty (step m k x X) b := by
  have hv : G.A.price b k < step m k x X k := by
    rw [step_mid hk hkm.le hx hxX le_rfl hkm]
    exact hp
  have h := G.positive_value (step m k x X) b hkm.le hv
  by_contra hl
  rw [step_low hk hkm.le hx hxX (lt_of_not_ge hl)] at h
  exact lt_irrefl _ h

theorem takes_all (b : Report m) (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x)
    (hxX : x ≤ X) (hf : G.A.price b m < X)
    (hd : x - G.A.price b k < X - G.A.price b m) :
    G.A.qty (step m k x X) b = m := by
  have h := G.menu_lb (step m k x X) b (le_refl m)
  rw [step_top hk hkm hx hxX] at h
  by_contra hne
  have hlt := lt_of_le_of_ne (G.bound (step m k x X) b) hne
  by_cases hw : k ≤ G.A.qty (step m k x X) b
  · have hp := G.price_min (step m k x X) b hw
    rw [step_mid hk hkm hx hxX hw hlt] at h
    linarith only [h, hp, hd]
  · rw [step_low hk hkm hx hxX (lt_of_not_ge hw)] at h
    linarith only [h, hf, G.charge_nonneg (step m k x X) b]

theorem not_all (b : Report m) (hk : 0 < k) (hkm : k < m) (hx : 0 ≤ x)
    (hxX : x ≤ X) (hd : X - G.A.price b m < x - G.A.price b k) :
    G.A.qty (step m k x X) b < m := by
  have h := G.menu (step m k x X) b hkm.le
  rw [step_mid hk hkm.le hx hxX le_rfl hkm] at h
  apply lt_of_le_of_ne (G.bound (step m k x X) b)
  intro hall
  rw [hall, step_top hk hkm.le hx hxX] at h
  exact (not_le_of_gt hd) h

theorem step_miss (b : Report m) (hk : 0 < k) (hkm : k ≤ m) (hx : 0 ≤ x)
    (hxX : x ≤ X) (hp : x < G.A.price b k) (hf : X < G.A.price b m) :
    G.A.qty (step m k x X) b < k := by
  apply lt_of_not_ge
  intro hw
  by_cases hall : G.A.qty (step m k x X) b = m
  · have h := G.won_price (step m k x X) b hall.symm.le
    rw [hall, step_top hk hkm hx hxX] at h
    exact (not_le_of_gt hf) h
  · have h := G.won_price (step m k x X) b hw
    have hlt := lt_of_le_of_ne (G.bound (step m k x X) b) hall
    rw [step_mid hk hkm hx hxX hw hlt] at h
    exact (not_le_of_gt hp) h

theorem welfare_large (C : Compatible m k l) (a b : Report m)
    (ha : I.In (a k)) (hb : I.In (b l)) :
    I.hi < a (G.A.qty a b) + b (G.B.qty b a) := by
  have hp : 0 < α := by linarith only [G.half]
  have ht := mul_lt_mul_of_pos_left (add_lt_add ha.1 hb.1) hp
  exact (I.narrow.trans ht).trans_le (G.guarantee a b k l C.fits)

theorem flat_partner (C : Compatible m k l) (b : Report m)
    (hx : I.In x) (hb : I.In (b l)) : 0 < b (G.B.qty b (flat m k x)) := by
  have hx0 := (I.positive hx).le
  have ha : I.In (flat m k x k) := by
    rw [flat_hit C.left C.lt_m.le hx0 le_rfl]
    exact hx
  have h := G.welfare_large C (flat m k x) b ha hb
  have hu := flat_le C.left C.lt_m.le hx0 (G.A.qty (flat m k x) b)
  linarith only [h, hu, hx.2]

theorem step_partner (C : Compatible m k l) (b : Report m)
    (hx : I.In x) (hxX : x ≤ X) (hb : I.In (b l))
    (hm : G.A.qty (step m k x X) b < m) : 0 < b (G.B.qty b (step m k x X)) := by
  have hx0 := (I.positive hx).le
  have ha : I.In (step m k x X k) := by
    rw [step_mid C.left C.lt_m.le hx0 hxX le_rfl C.lt_m]
    exact hx
  have h := G.welfare_large C (step m k x X) b ha hb
  have hu := step_le C.left C.lt_m.le hx0 hxX hm
  linarith only [h, hu, hx.2]

theorem flat_split (C : Compatible m k l) (hx : I.In x) (hy : I.In y) :
    k ≤ G.A.qty (flat m k x) (flat m l y) := by
  have hx0 := (I.positive hx).le
  have ha : I.In (flat m k x k) := by
    rw [flat_hit C.left C.lt_m.le hx0 le_rfl]
    exact hx
  apply flat_positive C.left C.lt_m.le hx0
  exact G.flip.flat_partner C.flip (flat m k x) hy ha

theorem flat_price_lt (C : Compatible m k l) (hx : I.In x) (hy : I.In y) :
    G.A.price (flat m l y) k < x := by
  obtain ⟨r, hr, _, hrx⟩ := I.down hx hx.1
  have hp := G.flat_price_le (flat m l y) C.left C.lt_m.le (I.positive hr).le
    (G.flat_split C hr hy)
  exact hp.trans_lt hrx

/-- Extra menu price for all units over the price for at least k,
when the opponent reports a flat step at l. -/
def gap (k l : ℕ) (y : ℝ) : ℝ :=
  G.A.price (flat m l y) m - G.A.price (flat m l y) k

theorem gap_nonneg (C : Compatible m k l) (y : ℝ) : 0 ≤ G.gap k l y := by
  exact sub_nonneg.mpr (G.price_mono (flat m l y) C.lt_m.le le_rfl)

theorem cut_high (C : Compatible m k l) (hx : I.In x) (hy : I.In y)
    (ht : x + G.gap k l y < X) : G.A.qty (step m k x X) (flat m l y) = m := by
  have hxX : x ≤ X := by linarith only [ht, G.gap_nonneg C y]
  have hp := G.flat_price_lt C hx hy
  unfold gap at ht
  exact G.takes_all (flat m l y) C.left C.lt_m.le (I.positive hx).le hxX
    (by linarith only [ht, hp]) (by linarith only [ht])

theorem above_price (C : Compatible m k l) (hx : I.In x) (hy : I.In y)
    (ht : x + G.gap k l y < X) : y ≤ G.B.price (step m k x X) l := by
  have hz := G.other_zero (G.cut_high C hx hy ht)
  exact G.flip.flat_price_ge (step m k x X) C.right C.flip.lt_m.le (I.positive hy).le
    (show G.B.qty (flat m l y) (step m k x X) < l by rw [hz]; exact C.right)

theorem below_price (C : Compatible m k l) (hx : I.In x) (hy : I.In y)
    (hxX : x ≤ X) (ht : X < x + G.gap k l y) :
    G.B.price (step m k x X) l ≤ y := by
  have hy0 := (I.positive hy).le
  have hb : I.In (flat m l y l) := by
    rw [flat_hit C.right C.flip.lt_m.le hy0 le_rfl]
    exact hy
  unfold gap at ht
  have hlt := G.not_all (flat m l y) C.left C.lt_m (I.positive hx).le hxX
    (by linarith only [ht])
  have hv := G.step_partner C (flat m l y) hx hxX hb hlt
  exact G.flip.flat_price_le (step m k x X) C.right C.flip.lt_m.le hy0
    (flat_positive C.right C.flip.lt_m.le hy0 hv)

theorem gap_floor (C : Compatible m k l) (hx : I.In x) (hy : I.In y) :
    I.hi - x ≤ G.gap k l y := by
  apply le_of_not_gt
  intro hbad
  have hlt : x + G.gap k l y < I.hi := by linarith only [hbad]
  obtain ⟨H, hH, hU⟩ := exists_between hlt
  have hxH : x ≤ H := by linarith only [hH, G.gap_nonneg C y]
  have hx0 := (I.positive hx).le
  have ha : I.In (step m k x H k) := by
    rw [step_mid C.left C.lt_m.le hx0 hxH le_rfl C.lt_m]
    exact hx
  have hb : I.In (flat m l y l) := by
    rw [flat_hit C.right C.flip.lt_m.le (I.positive hy).le le_rfl]
    exact hy
  have hw := G.welfare_large C (step m k x H) (flat m l y) ha hb
  have hall := G.cut_high C hx hy hH
  rw [hall, G.other_zero hall, step_top C.left C.lt_m.le hx0 hxH,
    (flat m l y).zero, add_zero] at hw
  exact (not_lt_of_ge hU.le) hw

theorem gap_pos (C : Compatible m k l) (hy : 0 < y) : 0 < G.gap k l y := by
  obtain ⟨J, hj⟩ := Band.around G.half hy
  exact (sub_pos.mpr hj.2).trans_le (G.gap_floor C hj hj)

theorem gap_cap (C : Compatible m k l) (hy : 0 < y) : G.gap k l y ≤ 2 * y := by
  have hm := C.left.trans C.lt_m
  have hx : 0 < 2 * y := by linarith only [hy]
  have hbig : flat m l y m < α * (2 * y) := by
    rw [flat_hit C.right C.flip.lt_m.le hy.le C.flip.lt_m.le]
    linarith only [mul_lt_mul_of_pos_right G.half hx]
  have hw := G.forced_flat (flat m l y) hm le_rfl hx.le hbig
  have hp := G.flat_price_le (flat m l y) hm le_rfl hx.le hw
  have hn : 0 ≤ G.A.price (flat m l y) k :=
    G.charge_nonneg (probe (flat m l y) k) (flat m l y)
  unfold gap
  linarith only [hp, hn]

/-- Lower comparison with a general opponent. The auxiliary height h
is any height in the band weakly below the price for at least k. -/
theorem compare_lower (C : Compatible m k l) (v : Report m) {h : ℝ}
    (hh : I.In h) (hy : I.In y) (hyv : y < v l) (hp : h ≤ G.A.price v k) :
    h + G.gap k l y ≤ G.A.price v m := by
  apply le_of_not_gt
  intro hbad
  have hg : h < h + G.gap k l y := by
    linarith only [G.gap_pos C (I.positive hy)]
  obtain ⟨H, hH, hcut⟩ := exists_between (max_lt_iff.mpr ⟨hg, hbad⟩)
  obtain ⟨hhH, hfH⟩ := max_lt_iff.mp hH
  have hq := G.below_price C hh hy hhH.le hcut
  have hv : 0 < v (G.B.qty v (step m k h H)) :=
    G.flip.positive_value v (step m k h H) C.flip.lt_m.le (hq.trans_lt hyv)
  have hall := G.takes_all v C.left C.lt_m.le (I.positive hh).le hhH.le hfH
    (by linarith only [hp, hfH])
  rw [G.other_zero hall, v.zero] at hv
  exact lt_irrefl _ hv

/-- Upper comparison. The opponent vanishes below l and the value at
m-k is strictly less than the comparison flat height y. -/
theorem compare_upper (C : Compatible m k l) (v : Report m) {h : ℝ}
    (hh : I.In h) (hy : I.In y) (hv : I.In (v l))
    (hz : ∀ j, j < l → v j = 0) (hvy : v (m-k) < y) (hp : G.A.price v k < h) :
    G.A.price v m ≤ G.A.price v k + G.gap k l y := by
  apply le_of_not_gt
  intro hbad
  have hlt : h + G.gap k l y < h + G.A.price v m - G.A.price v k := by
    linarith only [hbad]
  obtain ⟨H, hcut, hH⟩ := exists_between hlt
  have hhH : h ≤ H := by linarith only [hcut, G.gap_nonneg C y]
  have hq := G.above_price C hh hy hcut
  have ha := G.step_get v C.left C.lt_m (I.positive hh).le hhH hp
  have hm := G.not_all v C.left C.lt_m (I.positive hh).le hhH
    (by linarith only [hH])
  have hpos := G.step_partner C v hh hhH hv hm
  have hb : l ≤ G.B.qty v (step m k h H) := by
    by_contra hno
    rw [hz _ (lt_of_not_ge hno)] at hpos
    exact lt_irrefl _ hpos
  have hub : G.B.qty v (step m k h H) ≤ m - k := by
    have hf := G.feasible (step m k h H) v
    omega
  have hpay : G.B.price (step m k h H) l ≤ v (G.B.qty v (step m k h H)) :=
    G.flip.won_price v (step m k h H) hb
  exact (not_le_of_gt hvy) (hq.trans (hpay.trans (v.mono hub)))

end Duel
end MultiUnit



namespace MultiUnit

variable {m k l : ℕ} {α x x' y y' r z X Y : ℝ}

namespace Band

/-- A strict excess of the price increment permits a lower interior
height while leaving a nonempty interval of possible full bids. -/
theorem high_window (I : Band α) (hx : I.In x) (hxx : x < x')
    {a b : ℝ} (ha : 0 ≤ a) (h : x' - x < b - a) :
    ∃ r X : ℝ, I.In r ∧ r < x ∧ r ≤ X ∧ x' + a < X ∧ X < r + b := by
  obtain ⟨r, hr, hlo, hrx⟩ := I.down hx (c := x' + a - b)
    (by linarith only [h])
  obtain ⟨X, hX, hX'⟩ := exists_between
    (show x' + a < r + b by linarith only [hlo])
  exact ⟨r, X, hr, hrx, by linarith only [hrx, hxx, ha, hX], hX, hX'⟩

/-- The reverse strict inequality permits a slightly higher interior bid. -/
theorem low_window (I : Band α) (hx : I.In x) (hxx : x < x')
    {a b : ℝ} (hb : 0 ≤ b) (h : b - a < x' - x) :
    ∃ r X : ℝ, I.In r ∧ x < r ∧ r < x' ∧ r ≤ X ∧ r + b < X ∧ X < x' + a := by
  have hc : x < min x' (x' + a - b) :=
    lt_min_iff.mpr ⟨hxx, by linarith only [h]⟩
  obtain ⟨r, hr, hxr, hrc⟩ := I.up hx hc
  obtain ⟨hrx, hu⟩ := lt_min_iff.mp hrc
  obtain ⟨X, hX, hX'⟩ := exists_between
    (show r + b < x' + a by linarith only [hu])
  exact ⟨r, X, hr, hxr, hrx, by linarith only [hb, hX], hX, hX'⟩

end Band

namespace Duel

variable (G : Duel m α) {I : Band α}

/-- One side of the contradiction when both increments are too large. -/
theorem high_full (C : Compatible m k l)
    (hx' : I.In x') (hy : I.In y) (hr : I.In r) (hz : I.In z)
    (hrx : r < x') (hzy : z < y) (hrX : r ≤ X) (hzY : z ≤ Y)
    (hX : x' + G.gap k l y < X) (hY : Y < z + G.flip.gap l k x') :
    G.A.qty (step m k r X) (step m l z Y) = m := by
  have hp : G.A.price (step m l z Y) k ≤ x' :=
    G.flip.below_price C.flip hz hx' hzY hY
  obtain ⟨h, hh, hxh, _⟩ := I.up hx' hx'.2
  have hz0 := (I.positive hz).le
  have hvl : I.In (step m l z Y l) := by
    rw [step_mid C.right C.flip.lt_m.le hz0 hzY le_rfl C.flip.lt_m]
    exact hz
  have hv0 : ∀ j, j < l → step m l z Y j = 0 :=
    fun _ hj => step_low C.right C.flip.lt_m.le hz0 hzY hj
  have hrest : step m l z Y (m - k) < y := by
    rw [step_mid C.right C.flip.lt_m.le hz0 hzY C.rest C.rest_lt]
    exact hzy
  have hf := G.compare_upper C (step m l z Y) hh hy hvl hv0 hrest (hp.trans_lt hxh)
  exact G.takes_all (step m l z Y) C.left C.lt_m.le (I.positive hr).le hrX
    (by linarith only [hX, hp, hf]) (by linarith only [hX, hrx, hf])

/-- One side of the contradiction when both increments are too small. -/
theorem low_miss (C : Compatible m k l)
    (hx' : I.In x') (hy : I.In y) (hr : I.In r) (hz : I.In z)
    (hrx : r < x') (hyz : y < z) (hrX : r ≤ X) (hzY : z ≤ Y)
    (hX : X < x' + G.gap k l y) (hY : z + G.flip.gap l k x' < Y) :
    G.A.qty (step m k r X) (step m l z Y) < k := by
  have hp : x' ≤ G.A.price (step m l z Y) k :=
    G.flip.above_price C.flip hz hx' hY
  have hvl : y < step m l z Y l := by
    rw [step_mid C.right C.flip.lt_m.le (I.positive hz).le hzY le_rfl C.flip.lt_m]
    exact hyz
  have hf := G.compare_lower C (step m l z Y) hx' hy hvl hp
  exact G.step_miss (step m l z Y) C.left C.lt_m.le (I.positive hr).le hrX
    (hrx.trans_le hp) (hX.trans_le hf)

/-- Both bidders cannot strictly prefer the full allocation at the
constructed pair of reports. -/
theorem no_both_large (C : Compatible m k l)
    (hx : I.In x) (hx' : I.In x') (hy : I.In y) (hy' : I.In y')
    (hxx : x < x') (hyy : y < y')
    (he : y' - y < G.flip.gap l k x' - G.flip.gap l k x)
    (hd : x' - x < G.gap k l y' - G.gap k l y) : False := by
  obtain ⟨r, X, hr, hrx, hrX, hX, hX'⟩ :=
    I.high_window hx hxx (G.gap_nonneg C y) hd
  obtain ⟨z, Y, hz, hzy, hzY, hY, hY'⟩ :=
    I.high_window hy hyy (G.flip.gap_nonneg C.flip x) he
  have hA := G.high_full C hx' hy hr hz (hrx.trans hxx) hzy hrX hzY hX hY'
  have hB : G.B.qty (step m l z Y) (step m k r X) = m :=
    G.flip.high_full C.flip hy' hx hz hr (hzy.trans hyy) hrx hzY hrX hY hX'
  exact (C.left.trans C.lt_m).ne' (hB.symm.trans (G.other_zero hA))

/-- Both bidders missing their step quantities contradicts the welfare
requirement, even when the mechanism may leave units unassigned. -/
theorem no_both_small (C : Compatible m k l)
    (hx : I.In x) (hx' : I.In x') (hy : I.In y) (hy' : I.In y')
    (hxx : x < x') (hyy : y < y')
    (he : G.flip.gap l k x' - G.flip.gap l k x < y' - y)
    (hd : G.gap k l y' - G.gap k l y < x' - x) : False := by
  obtain ⟨r, X, hr, hxr, hrx, hrX, hX', hX⟩ :=
    I.low_window hx hxx (G.gap_nonneg C y') hd
  obtain ⟨z, Y, hz, hyz, hzy, hzY, hY', hY⟩ :=
    I.low_window hy hyy (G.flip.gap_nonneg C.flip x') he
  have hA := G.low_miss C hx' hy hr hz hrx hyz hrX hzY hX hY'
  have hB : G.B.qty (step m l z Y) (step m k r X) < l :=
    G.flip.low_miss C.flip hy' hx hz hr hzy hxr hzY hrX hY hX'
  have hvl : I.In (step m l z Y l) := by
    rw [step_mid C.right C.flip.lt_m.le (I.positive hz).le hzY le_rfl C.flip.lt_m]
    exact hz
  have hpos := G.step_partner C (step m l z Y) hr hrX hvl (hA.trans C.lt_m)
  rw [step_low C.right C.flip.lt_m.le (I.positive hz).le hzY hB] at hpos
  exact lt_irrefl _ hpos

end Duel

namespace Band

/-- An elementary subdivision argument. No regularity of f is assumed. -/
theorem large_piece (I : Band α) (f : ℝ → ℝ) (hx : I.In x)
    {d t : ℝ} (hd : 0 < d) (n : ℕ) (b : ℝ) (hb : I.In b)
    (hlen : b - x = (n : ℝ) * d) (ht : (n : ℝ) * t < f b - f x) :
    ∃ u v : ℝ, I.In u ∧ I.In v ∧ u < v ∧ v - u = d ∧ t < f v - f u := by
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hlen ht
    rw [sub_eq_zero.mp hlen, sub_self] at ht
    exact False.elim (lt_irrefl _ ht)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hlen ht
    have hnd : 0 ≤ (n : ℝ) * d := mul_nonneg (Nat.cast_nonneg n) hd.le
    have hxb : x ≤ b - d := by linarith only [hlen, hnd]
    have hlt : b - d < b := by linarith only [hd]
    have hmem : I.In (b - d) := ⟨hx.1.trans_le hxb, hlt.trans hb.2⟩
    by_cases hgood : t < f b - f (b - d)
    · exact ⟨b - d, b, hmem, hb, hlt, by ring, hgood⟩
    · exact ih (b - d) hmem (by linarith only [hlen])
        (by linarith only [ht, le_of_not_gt hgood])

theorem large_subinterval (I : Band α) (f : ℝ → ℝ)
    (hx : I.In x) (hx' : I.In x') (hxx : x < x')
    {n : ℕ} (hn : 0 < (n : ℝ)) {t : ℝ} (ht : (n : ℝ) * t < f x' - f x) :
    ∃ u v : ℝ, I.In u ∧ I.In v ∧ u < v ∧ v - u = (x' - x) / n ∧
      t < f v - f u := by
  exact I.large_piece f hx (t := t) (div_pos (sub_pos.mpr hxx) hn) n x' hx'
    (by rw [mul_comm, div_mul_cancel₀ _ hn.ne']) ht

theorem small_subinterval (I : Band α) (f : ℝ → ℝ)
    (hx : I.In x) (hx' : I.In x') (hxx : x < x')
    {n : ℕ} (hn : 0 < (n : ℝ)) {t : ℝ} (ht : f x' - f x < (n : ℝ) * t) :
    ∃ u v : ℝ, I.In u ∧ I.In v ∧ u < v ∧ v - u = (x' - x) / n ∧
      f v - f u < t := by
  have ht' : (n : ℝ) * (-t) < -f x' - -f x := by linarith only [ht]
  obtain ⟨u, v, hu, hv, huv, hlen, hval⟩ :=
    I.large_subinterval (fun s => -f s) hx hx' hxx hn (t := -t) ht'
  change -t < -f v - -f u at hval
  exact ⟨u, v, hu, hv, huv, hlen, by linarith only [hval]⟩

end Band

/-- A real interval of length greater than one above a nonnegative
endpoint contains a natural number strictly inside it. -/
private theorem nat_window {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1 < b) :
    ∃ n : ℕ, a < (n : ℝ) ∧ (n : ℝ) < b := by
  have aux : ∀ n : ℕ, a < (n : ℝ) → ∃ j : ℕ, a < (j : ℝ) ∧ (j : ℝ) < b := by
    intro n
    induction n with
    | zero =>
      intro h
      rw [Nat.cast_zero] at h
      exact False.elim ((not_lt_of_ge ha) h)
    | succ n ih =>
      intro h
      by_cases hn : a < (n : ℝ)
      · exact ih hn
      · refine ⟨n.succ, h, ?_⟩
        rw [Nat.cast_succ]
        linarith only [le_of_not_gt hn, hab]
  obtain ⟨n, hn⟩ := exists_nat_gt a
  exact aux n hn

/-- Positive subdivision counts chosen by strict cross-product inequalities. -/
private theorem mesh_counts {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    ∃ M N : ℕ, 0 < (M : ℝ) ∧ 0 < (N : ℝ) ∧
      a * (N : ℝ) < (M : ℝ) * b ∧ (M : ℝ) * d < c * (N : ℝ) := by
  have hrat : a / b < c / d := (div_lt_div_iff₀ hb hd).mpr h
  have hdiff := sub_pos.mpr hrat
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c / d - a / b))
  have hN0 : 0 < (N : ℝ) := (div_pos zero_lt_one hdiff).trans hN
  have hstep := (div_lt_iff₀ hdiff).mp hN
  have hlo : 0 < a / b * (N : ℝ) := mul_pos (div_pos ha hb) hN0
  have hwin : a / b * (N : ℝ) + 1 < c / d * (N : ℝ) := by
    linarith only [hstep]
  obtain ⟨M, hM, hu⟩ := nat_window hlo.le hwin
  have hv := mul_lt_mul_of_pos_right hM hb
  have hw := mul_lt_mul_of_pos_right hu hd
  rw [mul_right_comm (a / b), div_mul_cancel₀ _ hb.ne'] at hv
  rw [mul_right_comm (c / d), div_mul_cancel₀ _ hd.ne'] at hw
  exact ⟨M, N, hlo.trans hM, hN0, hv, hw⟩

namespace Duel

variable (G : Duel m α) {I : Band α}

/-- A nonpositive increment would force a fixed positive increment on
every arbitrarily short partner interval. -/
theorem gap_strict (C : Compatible m k l)
    (hx : I.In x) (hx' : I.In x') (hxx : x < x') :
    G.gap k l x < G.gap k l x' := by
  by_contra h
  have hs := sub_pos.mpr hxx
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max 0 ((G.flip.gap l k x' - G.flip.gap l k x) / (x' - x)))
  obtain ⟨hn0, hn1⟩ := max_lt_iff.mp hn
  obtain ⟨u, v, hu, hv, huv, _, he⟩ :=
    I.small_subinterval (G.flip.gap l k) hx hx' hxx hn0 (t := x' - x)
      ((div_lt_iff₀ hs).mp hn1)
  exact G.no_both_small C hu hv hx hx' huv hxx he
    (by linarith only [le_of_not_gt h, huv])

/-- All pairs of secant slopes inside a band are reciprocal. The two
subintervals are selected independently and need not be disjoint. -/
theorem gap_product (C : Compatible m k l)
    (hx : I.In x) (hx' : I.In x') (hy : I.In y) (hy' : I.In y')
    (hxx : x < x') (hyy : y < y') :
    (G.flip.gap l k x' - G.flip.gap l k x) * (G.gap k l y' - G.gap k l y) =
      (x' - x) * (y' - y) := by
  have he := sub_pos.mpr (G.flip.gap_strict C.flip hx hx' hxx)
  have hd := sub_pos.mpr (G.gap_strict C hy hy' hyy)
  have hs := sub_pos.mpr hxx
  have ht := sub_pos.mpr hyy
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨M, N, hM, hN, hMN, hNM⟩ := mesh_counts hs hd ht h
    have he' : (M : ℝ) * ((y' - y) / N) < G.flip.gap l k x' - G.flip.gap l k x := by
      rw [← mul_div_assoc, div_lt_iff₀ hN]
      exact hNM
    have hd' : (N : ℝ) * ((x' - x) / M) < G.gap k l y' - G.gap k l y := by
      rw [← mul_div_assoc, div_lt_iff₀ hM]
      linarith only [hMN]
    obtain ⟨p, q, hp, hq, hpq, hlenE, hE⟩ :=
      I.large_subinterval (G.flip.gap l k) hx hx' hxx hM he'
    obtain ⟨u, v, hu, hv, huv, hlenD, hD⟩ :=
      I.large_subinterval (G.gap k l) hy hy' hyy hN hd'
    exact G.no_both_large C hp hq hu hv hpq huv
      (by rw [hlenD]; exact hE) (by rw [hlenE]; exact hD)
  · apply le_of_not_gt
    intro h
    obtain ⟨M, N, hM, hN, hMN, hNM⟩ := mesh_counts he ht hd h
    have he' : G.flip.gap l k x' - G.flip.gap l k x < (M : ℝ) * ((y' - y) / N) := by
      rw [← mul_div_assoc, lt_div_iff₀ hN]
      exact hMN
    have hd' : G.gap k l y' - G.gap k l y < (N : ℝ) * ((x' - x) / M) := by
      rw [← mul_div_assoc, lt_div_iff₀ hM]
      linarith only [hNM]
    obtain ⟨p, q, hp, hq, hpq, hlenE, hE⟩ :=
      I.small_subinterval (G.flip.gap l k) hx hx' hxx hM he'
    obtain ⟨u, v, hu, hv, huv, hlenD, hD⟩ :=
      I.small_subinterval (G.gap k l) hy hy' hyy hN hd'
    exact G.no_both_small C hp hq hu hv hpq huv
      (by rw [hlenD]; exact hE) (by rw [hlenE]; exact hD)

end Duel

namespace Band

/-- A common band exists for endpoints with sufficiently small ratio. -/
theorem span (ha : 1 / 2 < α) (hx : 0 < x) (hxy : x ≤ y)
    (hsmall : y < α * (x + x)) : ∃ I : Band α, I.In x ∧ I.In y := by
  have hp : 0 < α + α := by linarith only [ha]
  have ht : y / (α + α) < x := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [hsmall]
  obtain ⟨L, hL, hLx⟩ := exists_between ht
  have hLp := (div_pos (hx.trans_le hxy) hp).trans hL
  have hn : y < α * (L + L) := by linarith only [(div_lt_iff₀ hp).mp hL]
  obtain ⟨U, hyU, hU⟩ := exists_between hn
  exact ⟨⟨L, U, hLp, hLx.trans (hxy.trans_lt hyU), hU⟩,
    ⟨hLx, hxy.trans_lt hyU⟩, hLx.trans_le hxy, hyU⟩

end Band

namespace Duel

variable (G : Duel m α) {I : Band α}

/-- Two points determine the affine formula on the rest of their band. -/
theorem line_extend (C : Compatible m k l) {v d w b : ℝ}
    (hd : 0 < d) (hv : I.In v) (hvd : I.In (v + d)) (hz : I.In z)
    (hvz : v ≤ z) (h0 : G.gap k l v = w * v + b)
    (h1 : G.gap k l (v + d) = w * (v + d) + b) :
    G.gap k l z = w * z + b := by
  rcases eq_or_lt_of_le hvz with h | h
  · simpa only [h] using h0
  have hvd' : v < v + d := by linarith only [hd]
  have hp := G.gap_product C hv hvd hv hvd hvd' hvd'
  have hp' := G.gap_product C hv hvd hv hz hvd' h
  have he := sub_pos.mpr (G.flip.gap_strict C.flip hv hvd hvd')
  rw [h1, h0] at hp
  rw [h0] at hp'
  have hew : (G.flip.gap l k (v + d) - G.flip.gap l k v) * w = d := by
    apply mul_right_cancel₀ hd.ne'
    linarith only [hp]
  have hm : (G.flip.gap l k (v + d) - G.flip.gap l k v) * w * (z - v) = d * (z - v) :=
    congrArg (fun s : ℝ => s * (z - v)) hew
  apply mul_left_cancel₀ he.ne'
  linarith only [hp', hm]

/-- Above each positive starting point, a fixed positive increment gives
a chain of overlapping bands. -/
theorem affine_tail (C : Compatible m k l) {a : ℝ} (ha : 0 < a) :
    ∃ w b : ℝ, 0 < w ∧ ∀ z : ℝ, a ≤ z → G.gap k l z = w * z + b := by
  have hm : a < α * (a + a) := by
    linarith only [mul_lt_mul_of_pos_right G.half ha]
  let d := (α * (a + a) - a) / 3
  have hd : 0 < d := by
    dsimp only [d]
    linarith only [hm]
  have hband : ∀ v : ℝ, a ≤ v →
      ∃ J : Band α, J.In v ∧ J.In (v + d) ∧ J.In (v + d + d) := by
    intro v hav
    have hscale := mul_nonneg (sub_nonneg.mpr G.half.le) (sub_nonneg.mpr hav)
    have hsmall : v + d + d < α * (v + v) := by
      dsimp only [d]
      linarith only [hm, hscale]
    have hend : v ≤ v + d + d := by linarith only [hd]
    obtain ⟨J, hv, hvdd⟩ := Band.span G.half (ha.trans_le hav) hend hsmall
    have hvd : J.In (v + d) :=
      ⟨by linarith only [hv.1, hd], by linarith only [hvdd.2, hd]⟩
    exact ⟨J, hv, hvd, hvdd⟩
  obtain ⟨J, hJa, hJd, _⟩ := hband a le_rfl
  have had : a < a + d := by linarith only [hd]
  let w := (G.gap k l (a + d) - G.gap k l a) / d
  let b := G.gap k l a - w * a
  have hw : 0 < w := div_pos (sub_pos.mpr (G.gap_strict C hJa hJd had)) hd
  have hbase : G.gap k l a = w * a + b := by
    dsimp only [b]
    ring
  have hstep : G.gap k l (a + d) = w * (a + d) + b := by
    have hh : w * d = G.gap k l (a + d) - G.gap k l a :=
      div_mul_cancel₀ _ hd.ne'
    linarith only [hbase, hh]
  have extend : ∀ v z : ℝ, a ≤ v → v ≤ z → z ≤ v + d + d →
      G.gap k l v = w * v + b → G.gap k l (v + d) = w * (v + d) + b →
      G.gap k l z = w * z + b := by
    intro v z hav hvz hz h0 h1
    obtain ⟨K, hKv, hKd, hKend⟩ := hband v hav
    have hKz : K.In z := ⟨hKv.1.trans_le hvz, hz.trans_lt hKend.2⟩
    exact G.line_extend C hd hKv hKd hKz hvz h0 h1
  have hind : ∀ (n : ℕ) (z : ℝ), a ≤ z → z ≤ a + (n : ℝ) * d + d →
      G.gap k l z = w * z + b := by
    intro n
    induction n with
    | zero =>
      intro z haz hz
      rw [Nat.cast_zero, zero_mul, add_zero] at hz
      exact extend a z le_rfl haz (by linarith only [hz, hd]) hbase hstep
    | succ n ih =>
      intro z haz hz
      rw [Nat.cast_succ, add_mul, one_mul] at hz
      have han : a ≤ a + (n : ℝ) * d :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hd.le)
      rcases le_total z (a + (n : ℝ) * d) with h | h
      · exact ih z haz (by linarith only [h, hd])
      · exact extend (a + (n : ℝ) * d) z han h (by linarith only [hz])
          (ih _ han (le_add_of_nonneg_right hd.le))
          (ih _ (han.trans (le_add_of_nonneg_right hd.le)) le_rfl)
  refine ⟨w, b, hw, ?_⟩
  intro z haz
  obtain ⟨n, hn⟩ := exists_nat_gt ((z - a) / d)
  exact hind n z haz (by linarith only [hd, (div_lt_iff₀ hd).mp hn])

/-- Overlapping tails have identical coefficients. Positivity and the
upper bound at arbitrarily small heights force zero intercept. -/
theorem gap_linear (C : Compatible m k l) (hy : 0 < y) :
    G.gap k l y = G.gap k l 1 * y := by
  obtain ⟨w, b, hw, hf⟩ := G.affine_tail C (show (0 : ℝ) < 1 from zero_lt_one)
  have hall : ∀ t : ℝ, 0 < t → G.gap k l t = w * t + b := by
    intro t ht
    rcases le_total 1 t with h | h
    · exact hf t h
    obtain ⟨w', b', _, hg⟩ := G.affine_tail C ht
    have h12 : (1 : ℝ) ≤ 2 := by linarith only [show (0 : ℝ) < 1 from zero_lt_one]
    have hw' : w' = w := by
      linarith only [hf 1 le_rfl, hf 2 h12, hg 1 h, hg 2 (h.trans h12)]
    have hb' : b' = b := by linarith only [hw', hf 1 le_rfl, hg 1 h]
    rw [hg t le_rfl, hw', hb']
  have hb : b = 0 := by
    rcases lt_trichotomy b 0 with h | h | h
    · exfalso
      have ht := div_pos (neg_pos.mpr h) hw
      have hz := G.gap_pos C ht
      rw [hall _ ht, mul_comm w, div_mul_cancel₀ _ hw.ne'] at hz
      linarith only [hz]
    · exact h
    · exfalso
      have ht : 0 < b / 2 := by linarith only [h]
      linarith only [mul_pos hw ht, G.gap_cap C ht, hall _ ht]
  rw [hall y hy, hall 1 zero_lt_one, hb]
  ring

/-- The opposed linear coefficients multiply to one. -/
theorem reciprocal (C : Compatible m k l) :
    G.gap k l 1 * G.flip.gap l k 1 = 1 := by
  obtain ⟨J, h1⟩ := Band.around G.half (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨r, hr, h1r, _⟩ := J.up h1 h1.2
  have hp := G.gap_product C h1 hr h1 hr h1r h1r
  rw [G.gap_linear C (J.positive hr), G.flip.gap_linear C.flip (J.positive hr)] at hp
  have hn := (sub_pos.mpr h1r).ne'
  apply mul_right_cancel₀ (mul_ne_zero hn hn)
  linarith only [hp]

/-- Increasing the opponent's threshold cannot increase the coefficient.
A strict increase would reverse the ordering of that opponent's prices. -/
theorem gap_second {l' : ℕ} (C : Compatible m k l) (C' : Compatible m k l')
    (hll : l ≤ l') : G.gap k l' 1 ≤ G.gap k l 1 := by
  apply le_of_not_gt
  intro h
  have hw := G.gap_pos C (show (0 : ℝ) < 1 from zero_lt_one)
  have hratio : (1 : ℝ) < G.gap k l' 1 / G.gap k l 1 := by
    rw [lt_div_iff₀ hw, one_mul]
    exact h
  obtain ⟨J, h1⟩ := Band.around G.half (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨y, hy, h1y, hy'⟩ := J.up h1 hratio
  have hcmp : G.gap k l y < G.gap k l' 1 := by
    rw [G.gap_linear C (J.positive hy), mul_comm]
    exact (lt_div_iff₀ hw).mp hy'
  obtain ⟨X, hX, hX'⟩ := exists_between
    (show 1 + G.gap k l y < 1 + G.gap k l' 1 by linarith only [hcmp])
  have h1X : 1 ≤ X := by linarith only [G.gap_nonneg C y, hX]
  have hp := G.above_price C h1 hy hX
  have hp' := G.below_price C' h1 h1 h1X hX'
  have hm : G.B.price (step m k 1 X) l ≤ G.B.price (step m k 1 X) l' :=
    G.flip.price_mono (step m k 1 X) hll C'.flip.lt_m.le
  exact (not_le_of_gt h1y) (hp.trans (hm.trans hp'))

end Duel

namespace Compatible

theorem one_left (C : Compatible m k l) : Compatible m 1 l := by
  refine ⟨Nat.zero_lt_one, C.right, ?_⟩
  have hk := C.left
  have hf := C.fits
  omega

theorem ones (C : Compatible m k l) : Compatible m 1 1 :=
  C.one_left.flip.one_left

end Compatible

namespace Duel

variable (G : Duel m α)

theorem gap_at_one_le (C : Compatible m k l) :
    G.gap k l 1 ≤ G.gap 1 1 1 := by
  have hp := G.price_mono (flat m l 1) (show 1 ≤ k from C.left) C.lt_m.le
  have hfirst : G.gap k l 1 ≤ G.gap 1 l 1 := by
    unfold gap
    exact sub_le_sub le_rfl hp
  exact hfirst.trans (G.gap_second C.ones C.one_left C.right)

/-- The two opposed coefficients are both weakly decreasing in the
thresholds, so reciprocity forces equality with the pair (1,1). -/
theorem gap_at_one (C : Compatible m k l) :
    G.gap k l 1 = G.gap 1 1 1 := by
  apply le_antisymm (G.gap_at_one_le C)
  apply le_of_not_gt
  intro h
  have hlt := mul_lt_mul_of_pos_right h (G.flip.gap_pos C.flip zero_lt_one)
  have hle := mul_le_mul_of_nonneg_left (G.flip.gap_at_one_le C.flip)
    (G.gap_nonneg C.ones 1)
  have hbad := hlt.trans_le hle
  rw [G.reciprocal C, G.reciprocal C.ones] at hbad
  exact lt_irrefl _ hbad

def weight : ℝ := G.gap 1 1 1

theorem weight_pos (hm : 2 ≤ m) : 0 < G.weight := by
  have C : Compatible m 1 1 := ⟨Nat.zero_lt_one, Nat.zero_lt_one, hm⟩
  exact G.gap_pos C zero_lt_one

theorem weight_dual (hm : 2 ≤ m) : G.weight * G.flip.weight = 1 := by
  have C : Compatible m 1 1 := ⟨Nat.zero_lt_one, Nat.zero_lt_one, hm⟩
  exact G.reciprocal C

theorem common_gap (C : Compatible m k l) (hy : 0 < y) :
    G.gap k l y = G.weight * y := by
  unfold weight
  rw [G.gap_linear C hy, G.gap_at_one C]

end Duel
end MultiUnit



namespace MultiUnit

variable {m k l : ℕ} {α x : ℝ}

/-- All strictly interior quantities have values in the given band. -/
def Band.Interior (I : Band α) (v : Report m) : Prop :=
  ∀ j : ℕ, 0 < j → j < m → I.In (v j)

namespace Duel

variable (G : Duel m α) {I : Band α}

theorem other_menu (a b : Report m) {j : ℕ} (hj : j ≤ m) :
    b j - G.B.price a j ≤ b (G.B.qty b a) - G.B.price a (G.B.qty b a) :=
  G.flip.menu b a hj

/-- If the opponent takes everything against a flat report, comparison
with the option at l places an upper bound on the flat height. -/
theorem opponent_full (C : Compatible m k l) (v : Report m)
    (hx : I.In x) (hall : G.B.qty v (flat m k x) = m) :
    x ≤ G.weight * (v m - v l) := by
  have hm : 2 ≤ m := C.ones.fits
  have hu := G.other_menu (flat m k x) v C.flip.lt_m.le
  rw [hall] at hu
  have hg : G.B.price (flat m k x) m - G.B.price (flat m k x) l =
      G.flip.weight * x := G.flip.common_gap C.flip (I.positive hx)
  have hle : G.flip.weight * x ≤ v m - v l := by
    linarith only [hu, hg]
  have ht := mul_le_mul_of_nonneg_left hle (G.weight_pos hm).le
  rw [← mul_assoc, G.weight_dual hm, one_mul] at ht
  exact ht

/-- If the opponent gets fewer than m units, both bidders must have
positive value. Apply the common gap formula at his actual quantity. -/
theorem opponent_split (C : Compatible m k l) (hkl : k + l = m)
    (v : Report m) (hv : I.Interior v) (hx : I.In x)
    (hlt : G.B.qty v (flat m k x) < m) :
    k ≤ G.A.qty (flat m k x) v ∧ G.weight * (v m - v l) ≤ x := by
  have hm : 2 ≤ m := C.ones.fits
  have hvl := hv l C.right C.flip.lt_m
  have hq : 0 < G.B.qty v (flat m k x) := by
    have hp := G.flat_partner C v hx hvl
    by_contra h
    rw [show G.B.qty v (flat m k x) = 0 by omega, v.zero] at hp
    exact lt_irrefl _ hp
  have hx0 := (I.positive hx).le
  have hax : I.In (flat m k x k) := by
    rw [flat_hit C.left C.lt_m.le hx0 le_rfl]
    exact hx
  have hw := G.welfare_large C (flat m k x) v hax hvl
  have ha : k ≤ G.A.qty (flat m k x) v := by
    apply flat_positive C.left C.lt_m.le hx0
    linarith only [hw, (hv _ hq hlt).2]
  have hf := G.feasible (flat m k x) v
  have hql : G.B.qty v (flat m k x) ≤ l := by omega
  have Cq : Compatible m (G.B.qty v (flat m k x)) k :=
    ⟨hq, C.left, by omega⟩
  have hu := G.other_menu (flat m k x) v (le_refl m)
  have hg : G.B.price (flat m k x) m -
      G.B.price (flat m k x) (G.B.qty v (flat m k x)) = G.flip.weight * x :=
    G.flip.common_gap Cq (I.positive hx)
  have hle : v m - v l ≤ G.flip.weight * x := by
    linarith only [hu, hg, v.mono hql]
  have ht := mul_le_mul_of_nonneg_left hle (G.weight_pos hm).le
  rw [← mul_assoc, G.weight_dual hm, one_mul] at ht
  exact ⟨ha, ht⟩

/-- Recover an interior menu entry by testing heights strictly on either
side of the complementary value. No outcome at the cutoff is prescribed. -/
theorem price_inside (v : Report m) (hv : I.Interior v)
    (hk : 0 < k) (hkm : k < m) (hc : I.In (G.weight * (v m - v (m - k)))) :
    G.A.price v k = G.weight * (v m - v (m - k)) := by
  have C : Compatible m k (m - k) := ⟨hk, by omega, by omega⟩
  have hkl : k + (m - k) = m := by omega
  apply le_antisymm
  · apply le_of_not_gt
    intro hbad
    obtain ⟨x, hx, hcx, hxp⟩ := I.up hc hbad
    have hq : G.B.qty v (flat m k x) < m := by
      apply lt_of_le_of_ne (G.flip.bound v (flat m k x))
      intro hall
      exact (not_le_of_gt hcx) (G.opponent_full C v hx hall)
    have ha := (G.opponent_split C hkl v hv hx hq).1
    exact (not_le_of_gt hxp) (G.flat_price_le v hk hkm.le (I.positive hx).le ha)
  · apply le_of_not_gt
    intro hbad
    obtain ⟨x, hx, hpx, hxc⟩ := I.down hc hbad
    have ha : k ≤ G.A.qty (flat m k x) v :=
      G.step_get v hk hkm (I.positive hx).le le_rfl hpx
    have hq : G.B.qty v (flat m k x) < m := by
      have hf := G.feasible (flat m k x) v
      omega
    exact (not_le_of_gt hxc) (G.opponent_split C hkl v hv hx hq).2

/-- Once the price at m-1 is known, the two comparison inequalities
pin down the full price using heights around the opponent's value at one. -/
theorem price_full (hm : 2 ≤ m) (v : Report m) (hv : I.In (v 1))
    (hpI : I.In (G.A.price v (m - 1)))
    (hp : G.A.price v (m - 1) = G.weight * (v m - v 1)) :
    G.A.price v m = G.weight * v m := by
  have C : Compatible m (m - 1) 1 := ⟨by omega, Nat.zero_lt_one, by omega⟩
  have hw := G.weight_pos hm
  obtain ⟨h, hh, hph, _⟩ := I.up hpI hpI.2
  apply le_antisymm
  · apply le_of_not_gt
    intro hbad
    have hlt : v 1 < (G.A.price v m - G.A.price v (m - 1)) / G.weight := by
      rw [lt_div_iff₀ hw]
      linarith only [hp, hbad]
    obtain ⟨y, hy, h1y, hy'⟩ := I.up hv hlt
    have hz : ∀ j, j < 1 → v j = 0 := by
      intro j hj
      rw [show j = 0 by omega, v.zero]
    have hrest : v (m - (m - 1)) < y := by
      rw [show m - (m - 1) = 1 by omega]
      exact h1y
    have hu := G.compare_upper C v hh hy hv hz hrest hph
    rw [G.common_gap C (I.positive hy)] at hu
    linarith only [hu, (lt_div_iff₀ hw).mp hy']
  · apply le_of_not_gt
    intro hbad
    have hlt : (G.A.price v m - G.A.price v (m - 1)) / G.weight < v 1 := by
      rw [div_lt_iff₀ hw]
      linarith only [hp, hbad]
    obtain ⟨y, hy, hy', hy1⟩ := I.down hv hlt
    have hl := G.compare_lower C v hpI hy hy1 le_rfl
    rw [G.common_gap C (I.positive hy)] at hl
    linarith only [hl, (div_lt_iff₀ hw).mp hy']

/-- The entire price menu equals the complementary report whenever
both sets of interior values belong to the same band. -/
theorem recover_menu (hm : 2 ≤ m) (u v : Report m)
    (hu : I.Interior u) (hv : I.Interior v)
    (hcomp : ∀ j : ℕ, j ≤ m → u j = G.weight * (v m - v (m - j))) :
    ∀ j : ℕ, j ≤ m → G.A.price v j = u j := by
  have hinside : ∀ j : ℕ, 0 < j → j < m → G.A.price v j = u j := by
    intro j hj hjm
    have hc := hu j hj hjm
    rw [hcomp j hjm.le] at hc
    exact (G.price_inside v hv hj hjm hc).trans (hcomp j hjm.le).symm
  intro j hj
  by_cases hz : j = 0
  · rw [hz, G.price_zero, u.zero]
  rcases eq_or_lt_of_le hj with h | h
  · have h0 : 0 < m - 1 := by omega
    have h1 : m - 1 < m := by omega
    have hpr := hinside (m - 1) h0 h1
    have hpI : I.In (G.A.price v (m - 1)) := by
      rw [hpr]
      exact hu _ h0 h1
    have hp := hpr.trans (hcomp _ h1.le)
    rw [show m - (m - 1) = 1 by omega] at hp
    have hf := G.price_full hm v (hv 1 Nat.zero_lt_one (by omega)) hpI hp
    rw [h, hf, hcomp m le_rfl, Nat.sub_self, v.zero, sub_zero]
  · exact hinside j (by omega) h

end Duel

namespace Report

/-- Extend a monotone finite segment constantly beyond the supply. -/
def truncated (m : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (hf : ∀ i j : ℕ, i ≤ j → j ≤ m → f i ≤ f j) : Report m where
  val := fun i => f (min i m)
  zero := by
    rw [min_eq_left (Nat.zero_le m), h0]
  mono := by
    intro i j hij
    exact hf (min i m) (min j m) (by omega) (by omega)
  cap := by
    intro j hj
    simp [min_eq_right hj]

def StrictOnSupply (v : Report m) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ m → v i < v j

/-- Replace one entry while preserving monotonicity, normalization,
and the constant extension. -/
theorem single_entry (u : Report m) (hk : 0 < k) (hkm : k ≤ m) (x : ℝ)
    (hl : ∀ i : ℕ, i < k → u i ≤ x)
    (hr : ∀ i : ℕ, k < i → i ≤ m → x ≤ u i) :
    ∃ d : Report m, d k = x ∧ ∀ i : ℕ, i ≤ m → i ≠ k → d i = u i := by
  let f : ℕ → ℝ := fun i => if i = k then x else u i
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [ite_eq_right (show (0 : ℕ) ≠ k by omega), u.zero]
  have hf : ∀ i j : ℕ, i ≤ j → j ≤ m → f i ≤ f j := by
    intro i j hij hjm
    dsimp only [f]
    by_cases hi : i = k
    · rw [ite_eq_left hi]
      by_cases hj : j = k
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj]
        exact hr j (by omega) hjm
    · rw [ite_eq_right hi]
      by_cases hj : j = k
      · rw [ite_eq_left hj]
        exact hl i (by omega)
      · rw [ite_eq_right hj]
        exact u.mono hij
  refine ⟨truncated m f hf0 hf, ?_, ?_⟩
  · change f (min k m) = x
    simp [min_eq_left hkm, f]
  · intro i hi hik
    change f (min i m) = u i
    simp [min_eq_left hi, f, hik]

end Report

/-- A positive linear slope on the interior, with separate jumps at
one unit and at the full supply. -/
def rampValue (m : ℕ) (w d : ℝ) (j : ℕ) : ℝ :=
  (if 0 < j then (1 : ℝ) else 0) + d * (j : ℝ) + (if m ≤ j then w else 0)

theorem rampValue_strict (m : ℕ) {w d : ℝ} (hw : 0 < w) (hd : 0 < d) :
    StrictMono (rampValue m w d) := by
  intro i j hij
  have hfirst : (if 0 < i then (1 : ℝ) else 0) ≤
      (if 0 < j then (1 : ℝ) else 0) := by
    rw [ite_eq_left (show 0 < j by omega)]
    split
    · exact le_rfl
    · exact zero_le_one
  have hend : (if m ≤ i then w else 0) ≤ (if m ≤ j then w else 0) := by
    by_cases hi : m ≤ i
    · rw [ite_eq_left hi, ite_eq_left (hi.trans hij.le)]
    · rw [ite_eq_right hi]
      split
      · exact hw.le
      · exact le_rfl
  have hinc := mul_lt_mul_of_pos_left
    (show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij) hd
  unfold rampValue
  linarith only [hfirst, hinc, hend]

def ramp {w d : ℝ} (hm : 0 < m) (hw : 0 < w) (hd : 0 < d) : Report m :=
  Report.truncated m (rampValue m w d)
    (by simp [rampValue, show ¬m ≤ 0 by omega])
    (fun _ _ hij _ => (rampValue_strict m hw hd).monotone hij)

section Ramps

variable {w d : ℝ} (hm : 0 < m) (hw : 0 < w) (hd : 0 < d)

theorem ramp_formula {j : ℕ} (hj : j ≤ m) :
    ramp hm hw hd j = rampValue m w d j := by
  change rampValue m w d (min j m) = _
  rw [min_eq_left hj]

theorem ramp_strict : (ramp hm hw hd).StrictOnSupply := by
  intro i j hij hjm
  rw [ramp_formula hm hw hd (hij.le.trans hjm), ramp_formula hm hw hd hjm]
  exact rampValue_strict m hw hd hij

theorem ramp_mid {j : ℕ} (hj : 0 < j) (hjm : j < m) :
    ramp hm hw hd j = 1 + d * (j : ℝ) := by
  rw [ramp_formula hm hw hd hjm.le, rampValue, ite_eq_left hj,
    ite_eq_right (not_le.mpr hjm), add_zero]

theorem ramp_top : ramp hm hw hd m = 1 + d * (m : ℝ) + w := by
  rw [ramp_formula hm hw hd (le_refl m), rampValue, ite_eq_left hm,
    ite_eq_left (le_refl m)]

theorem ramp_band {I : Band α} (h1 : I.In 1) (hs : d * (m : ℝ) < I.hi - 1) :
    I.Interior (ramp hm hw hd) := by
  intro j hj hjm
  rw [ramp_mid hm hw hd hj hjm]
  have hlo := mul_nonneg hd.le (Nat.cast_nonneg j)
  have hhi := mul_le_mul_of_nonneg_left
    (show (j : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hjm.le) hd.le
  exact ⟨by linarith only [h1.1, hlo], by linarith only [hs, hhi]⟩

theorem ramp_dual {W D : ℝ} (hW : 0 < W) (hD : 0 < D)
    (hww : w * W = 1) (hscale : w * D = d) (j : ℕ) (hjm : j ≤ m) :
    ramp hm hw hd j = w * (ramp hm hW hD m - ramp hm hW hD (m - j)) := by
  by_cases hz : j = 0
  · rw [hz, (ramp hm hw hd).zero, Nat.sub_zero, sub_self, mul_zero]
  rw [ramp_top hm hW hD]
  rcases eq_or_lt_of_le hjm with h | h
  · rw [h, Nat.sub_self, (ramp hm hW hD).zero, ramp_top hm hw hd, ← hscale]
    linarith only [hww]
  · have hj : 0 < j := by omega
    have hrest : 0 < m - j := by omega
    have hrest' : m - j < m := by omega
    rw [ramp_mid hm hw hd hj h, ramp_mid hm hW hD hrest hrest',
      Nat.cast_sub hjm, ← hscale]
    linarith only [hww]

end Ramps

namespace Duel

variable (G : Duel m α)

/-- A single pair of strictly increasing reports coincides with the
two opposed price menus at every feasible quantity. -/
theorem tie_profile (hm : 2 ≤ m) :
    ∃ u v : Report m, u.StrictOnSupply ∧ v.StrictOnSupply ∧
      (∀ j : ℕ, j ≤ m → G.A.price v j = u j) ∧
      (∀ j : ℕ, j ≤ m → G.B.price u j = v j) := by
  have hm0 : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hw := G.weight_pos hm
  have hW := G.flip.weight_pos hm
  have hww := G.weight_dual hm
  have hww' : G.flip.weight * G.weight = 1 := by rw [mul_comm, hww]
  obtain ⟨I, h1⟩ := Band.around G.half (show (0 : ℝ) < 1 from zero_lt_one)
  have ht := sub_pos.mpr h1.2
  have hwm := mul_pos hw hmR
  obtain ⟨d, hd, hsmall⟩ := exists_between
    (lt_min_iff.mpr ⟨div_pos ht hmR, div_pos ht hwm⟩)
  obtain ⟨hdb, hda⟩ := lt_min_iff.mp hsmall
  have hdA := mul_pos hw hd
  have hA : G.weight * d * (m : ℝ) < I.hi - 1 := by
    linarith only [(lt_div_iff₀ hwm).mp hda]
  have hB := (lt_div_iff₀ hmR).mp hdb
  let u := ramp hm0 hw hdA
  let v := ramp hm0 hW hd
  have hu : I.Interior u := ramp_band hm0 hw hdA h1 hA
  have hv : I.Interior v := ramp_band hm0 hW hd h1 hB
  have huv : ∀ j : ℕ, j ≤ m → u j = G.weight * (v m - v (m - j)) :=
    ramp_dual hm0 hw hdA hW hd hww rfl
  have hscale : G.flip.weight * (G.weight * d) = d := by
    rw [← mul_assoc, hww', one_mul]
  have hvu : ∀ j : ℕ, j ≤ m → v j = G.flip.weight * (u m - u (m - j)) :=
    ramp_dual hm0 hW hd hw hdA hww' hscale
  exact ⟨u, v, ramp_strict hm0 hw hdA, ramp_strict hm0 hW hd,
    G.recover_menu hm u v hu hv huv, G.flip.recover_menu hm v u hv hu hvu⟩

end Duel

/-- Each individual positive coordinate has an admissible change that
forces a different quantity, with the opposing report unchanged. -/
def Rule.Sensitive (R : Rule m) (u v : Report m) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ m → ∃ d : Report m,
    (∀ i : ℕ, i ≤ m → i ≠ j → d i = u i) ∧ R.qty d v ≠ R.qty u v

namespace Duel

variable (G : Duel m α)

theorem sensitive_of_menu (u v : Report m) (hs : u.StrictOnSupply)
    (hp : ∀ j : ℕ, j ≤ m → G.A.price v j = u j) : G.A.Sensitive u v := by
  intro j hj hjm
  by_cases he : G.A.qty u v = j
  · have hl : ∀ i : ℕ, i < j → u i ≤ u (j - 1) := by
      intro i hi
      exact u.mono (by omega)
    have hr : ∀ i : ℕ, j < i → i ≤ m → u (j - 1) ≤ u i := by
      intro i hi _
      exact u.mono (by omega)
    obtain ⟨d, hd, hrest⟩ := u.single_entry hj hjm (u (j - 1)) hl hr
    refine ⟨d, hrest, ?_⟩
    intro heq
    have hw := G.won_price d v (show j ≤ G.A.qty d v by rw [heq, he])
    rw [heq, he, hp j hjm, hd] at hw
    exact (not_le_of_gt (hs (j - 1) j (by omega) hjm)) hw
  · obtain ⟨z, hz, hr⟩ : ∃ z : ℝ, u j < z ∧
        ∀ i : ℕ, j < i → i ≤ m → z ≤ u i := by
      by_cases h : j < m
      · refine ⟨u (j + 1), hs j (j + 1) (by omega) (by omega), ?_⟩
        intro i hi _
        exact u.mono (by omega)
      · refine ⟨u j + 1, by linarith, ?_⟩
        intro i hi him
        omega
    have hl : ∀ i : ℕ, i < j → u i ≤ z := by
      intro i hi
      exact (u.mono hi.le).trans hz.le
    obtain ⟨d, hd, hrest⟩ := u.single_entry hj hjm z hl hr
    refine ⟨d, hrest, ?_⟩
    intro heq
    have hg := G.menu d v hjm
    rw [heq, hp j hjm, hp _ (G.bound u v), hd, hrest _ (G.bound u v) he] at hg
    linarith only [hg, hz]

/-- At supply one the equal unit bids suffice. -/
theorem one_sensitive (D : Duel 1 α) :
    D.A.Sensitive (flat 1 1 1) (flat 1 1 1) := by
  let a : Report 1 := flat 1 1 1
  change D.A.Sensitive a a
  intro j hj hjm
  have hj1 : j = 1 := by omega
  subst j
  have same : ∀ d : Report 1, ∀ i : ℕ, i ≤ 1 → i ≠ 1 → d i = a i := by
    intro d i hi hne
    rw [show i = 0 by omega, d.zero, a.zero]
  by_cases h : D.A.qty a a = 1
  · refine ⟨zeroReport 1, same (zeroReport 1), ?_⟩
    intro heq
    have hb : 1 ≤ D.B.qty a (zeroReport 1) :=
      D.flip.forced_flat (zeroReport 1) (x := 1) Nat.zero_lt_one (le_refl 1)
        zero_le_one (by
          change (0 : ℝ) < α * 1
          linarith only [D.half])
    have hf := D.feasible (zeroReport 1) a
    omega
  · refine ⟨probe a 1, same (probe a 1), ?_⟩
    intro heq
    have hw := D.probe_wins a (le_refl 1)
    have hb := D.bound a a
    omega

/-- All 2m coordinates are individually essential at the same profile,
for every positive supply and every welfare factor above one half. -/
theorem sensitive_pair (hm : 0 < m) :
    ∃ u v : Report m, G.A.Sensitive u v ∧ G.B.Sensitive v u := by
  by_cases h : m = 1
  · subst m
    exact ⟨flat 1 1 1, flat 1 1 1, G.one_sensitive, G.flip.one_sensitive⟩
  · obtain ⟨u, v, hu, hv, hp, hq⟩ := G.tie_profile (by omega)
    exact ⟨u, v, G.sensitive_of_menu u v hu hp, G.flip.sensitive_of_menu v u hv hq⟩

end Duel

/-- A public bidder count and supply determine the admissible profiles
and the set of individual value queries. -/
abbrev Profile (n m : ℕ) := Fin n → Report m
abbrev Question (n m : ℕ) := Fin n × Fin (m + 1)

structure Outcome (n : ℕ) where
  qty : Fin n → ℕ
  pay : Fin n → ℝ

variable {n : ℕ}

def reply (v : Profile n m) (q : Question n m) : ℝ := v q.1 q.2.val

/-- The history is the list of answers, newest first. The earlier
questions are determined by the plan and the earlier answers. -/
abbrev Plan (n m : ℕ) := List ℝ → Outcome n ⊕ Question n m

/-- Finite deterministic execution. No termination requirement is
imposed on histories inconsistent with every admissible profile. -/
inductive Executes (P : Plan n m) (v : Profile n m) :
    List ℝ → List (Question n m) → Outcome n → Prop where
  | finish {h : List ℝ} {o : Outcome n} (hs : P h = Sum.inl o) :
      Executes P v h [] o
  | ask {h : List ℝ} {q : Question n m} {t : List (Question n m)} {o : Outcome n}
      (ha : P h = Sum.inr q) (ht : Executes P v (reply v q :: h) t o) :
      Executes P v h (q :: t) o

namespace Executes

variable {P : Plan n m} {v w : Profile n m} {h : List ℝ}
  {t : List (Question n m)} {o : Outcome n}

theorem replay (e : Executes P v h t o)
    (same : ∀ q, q ∈ t → reply v q = reply w q) : Executes P w h t o := by
  induction e with
  | finish hs => exact .finish hs
  | @ask h q t o ha _ ih =>
    apply Executes.ask ha
    rw [← same q (by simp)]
    apply ih
    intro q' hq'
    exact same q' (by simp [hq'])

theorem unique (e : Executes P v h t o) {u : List (Question n m)} {r : Outcome n}
    (f : Executes P v h u r) : o = r := by
  induction e generalizing u r with
  | finish hs =>
    cases f with
    | finish hs' => exact Sum.inl.inj (hs.symm.trans hs')
    | ask ha _ => cases hs.symm.trans ha
  | ask ha _ ih =>
    cases f with
    | finish hs => cases ha.symm.trans hs
    | ask ha' tail =>
      have he := Sum.inr.inj (ha.symm.trans ha')
      cases he
      exact ih tail

end Executes

/-- Both allocations and payments are part of the final outcome of the
same value-query execution. -/
structure Mechanism (n m : ℕ) where
  plan : Plan n m
  out : Profile n m → Outcome n
  trace : Profile n m → List (Question n m)
  runs : ∀ v, Executes plan v [] (trace v) (out v)

namespace Mechanism

variable (M : Mechanism n m)

theorem same_outcome (v w : Profile n m)
    (hag : ∀ q, q ∈ M.trace v → reply v q = reply w q) : M.out v = M.out w :=
  ((M.runs v).replay (w := w) hag).unique (M.runs w)

/-- A quantity change under a single-entry deviation forces the original
execution to have queried that entry. -/
theorem queried_of_change (v w : Profile n m) (i : Fin n) (j : Fin (m + 1))
    (hother : ∀ r, r ≠ i → v r = w r)
    (hown : ∀ k : ℕ, k ≤ m → k ≠ j.val → w i k = v i k)
    (hchange : (M.out w).qty i ≠ (M.out v).qty i) : (i, j) ∈ M.trace v := by
  by_contra hbad
  have he : M.out v = M.out w := by
    apply M.same_outcome
    rintro ⟨r, s⟩ hrs
    change v r s.val = w r s.val
    by_cases hr : r = i
    · subst r
      have hne : s.val ≠ j.val := by
        intro heq
        have hs : s = j := Fin.ext heq
        rw [hs] at hrs
        exact hbad hrs
      exact (hown s.val (Nat.le_of_lt_succ s.isLt) hne).symm
    · rw [hother r hr]
  exact hchange (congrArg (fun o : Outcome n => o.qty i) he.symm)

end Mechanism

/-- Elementary growth estimates for the uniform polynomial bound. -/
private theorem one_add_bound (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem exponential_separation (A : ℝ) (d : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ A * (r : ℝ) ^ d < (2 : ℝ) ^ r := by
  obtain ⟨N, hNA⟩ := exists_nat_gt A
  have hNN : N ≤ 2 ^ N := (Nat.le_succ N).trans (one_add_bound N)
  have hN2 : (N : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := Nat.cast_le.mpr hNN
  have hA : A < (2 : ℝ) ^ N := by simpa using hNA.trans_le hN2
  let s := d + d + N
  let r : ℕ := 2 ^ (s + s)
  have hr : 1 ≤ r :=
    (show 1 ≤ s + s + 1 by omega).trans (one_add_bound (s + s))
  have hd : (s + s) * d ≤ s * s := by
    rw [show (s + s) * d = s * (d + d) by ring]
    exact Nat.mul_le_mul_left s (by dsimp only [s]; omega)
  have hr' : N + (s + s) * d ≤ r := by
    have hs := Nat.mul_le_mul (one_add_bound s) (one_add_bound s)
    rw [← pow_add, show (s + 1) * (s + 1) = s * s + s + s + 1 by ring] at hs
    have hNs : N ≤ s := by dsimp only [s]; omega
    change N + (s + s) * d ≤ 2 ^ (s + s)
    omega
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (show 0 < r from hr)
  have hcast : (r : ℝ) = (2 : ℝ) ^ (s + s) := by simp [r]
  refine ⟨r, hr, ?_⟩
  calc
    _ < (2 : ℝ) ^ N * (r : ℝ) ^ d :=
      mul_lt_mul_of_pos_right hA (pow_pos hrpos d)
    _ = (2 : ℝ) ^ (N + (s + s) * d) := by
      rw [pow_add (2 : ℝ) N ((s + s) * d), pow_mul (2 : ℝ) (s + s) d, hcast]
    _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀
      (by linarith only [show (0 : ℝ) < 1 from zero_lt_one]) hr'

/-- With n fixed at two, no uniform polynomial in n and log(m+1)
can dominate the lower bound 2m. -/
theorem query_separation {C : ℝ} (hC : 0 < C) (d : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      C * (2 + 1 + Real.log ((m : ℝ) + 1)) ^ d < ((2 * m : ℕ) : ℝ) := by
  let K : ℝ := 3 + Real.log 2
  obtain ⟨r, hr, hlarge⟩ := exponential_separation (C * K ^ d) d
  have h2r : 2 ≤ (2 : ℕ) ^ r := (show 2 ≤ r + 1 by omega).trans (one_add_bound r)
  let m : ℕ := 2 ^ r - 1
  have hm : 0 < m := by dsimp only [m]; omega
  have he : m + 1 = 2 ^ r := by dsimp only [m]; omega
  have harg : (m : ℝ) + 1 = (2 : ℝ) ^ r := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) he
    simpa using h
  have hb : (1 : ℝ) ≤ (r : ℝ) := by
    have h : ((1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    simpa using h
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 1 by
    linarith only [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
  have hbase : 0 ≤ 2 + 1 + Real.log ((m : ℝ) + 1) := by
    linarith only [hlog]
  have hle : 2 + 1 + Real.log ((m : ℝ) + 1) ≤ K * (r : ℝ) := by
    rw [harg, Real.log_pow]
    dsimp only [K]
    linarith only [hb]
  have hupper := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hle d) hC.le
  rw [mul_pow, ← mul_assoc] at hupper
  have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  rw [Nat.cast_add, Nat.cast_one, harg] at hcast
  exact ⟨m, hm, (hupper.trans_lt hlarge).trans_le hcast⟩

end MultiUnit


namespace MultiUnit

open scoped BigOperators

variable {n m : ℕ} {α : ℝ}

/-- Total reported value at an allocation. -/
def welfare (v : Profile n m) (q : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, v i (q i)

namespace Mechanism

variable (M : Mechanism n m)

/-- Supply may be left unallocated. -/
def Feasible : Prop :=
  ∀ v : Profile n m, (∑ i : Fin n, (M.out v).qty i) ≤ m

/-- At every true profile, each bidder weakly prefers truthful reporting
against any alternative admissible report with all other reports fixed. -/
def Truthful : Prop :=
  ∀ (i : Fin n) (v w : Profile n m), (∀ j : Fin n, j ≠ i → v j = w j) →
    v i ((M.out w).qty i) - (M.out w).pay i ≤
      v i ((M.out v).qty i) - (M.out v).pay i

/-- Comparison with every feasible benchmark expresses the welfare
approximation guarantee without requiring a choice of maximizer. -/
def Guarantees (α : ℝ) : Prop :=
  ∀ (v : Profile n m) (q : Fin n → ℕ), (∑ i : Fin n, q i) ≤ m →
    α * welfare v q ≤ welfare v (M.out v).qty

end Mechanism

/-- Fix all reports outside the designated pair at zero. -/
def pairProfile (i j : Fin n) (a b : Report m) : Profile n m :=
  fun r => if r = i then a else if r = j then b else zeroReport m

theorem pairProfile_left (i j : Fin n) (a b : Report m) :
    pairProfile i j a b i = a := by
  simp [pairProfile]

theorem pairProfile_right {i j : Fin n} (hij : i ≠ j) (a b : Report m) :
    pairProfile i j a b j = b := by
  simp [pairProfile, hij.symm]

/-- Embed a two-bidder allocation in the full bidder set. -/
def pairQty (i j : Fin n) (k l : ℕ) : Fin n → ℕ :=
  fun r => (if r = i then k else 0) + (if r = j then l else 0)

private theorem sum_at_bidder {R : Type*} [AddCommMonoid R]
    (i : Fin n) (c : R) : (∑ r : Fin n, if r = i then c else 0) = c := by
  calc
    _ = (if i = i then c else 0) := by
      apply Finset.sum_eq_single i
      · intro r _ hri
        exact ite_eq_right hri
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    _ = c := ite_eq_left rfl

theorem pairQty_sum (i j : Fin n) (k l : ℕ) :
    (∑ r : Fin n, pairQty i j k l r) = k + l := by
  unfold pairQty
  rw [Finset.sum_add_distrib, sum_at_bidder i k, sum_at_bidder j l]

theorem pair_le_sum {i j : Fin n} (hij : i ≠ j) (q : Fin n → ℕ) :
    q i + q j ≤ ∑ r : Fin n, q r := by
  rw [← pairQty_sum i j (q i) (q j)]
  apply Finset.sum_le_sum
  intro r _
  by_cases hri : r = i
  · subst r
    simp [pairQty, hij]
  by_cases hrj : r = j
  · subst r
    simp [pairQty, hij.symm]
  · simp [pairQty, hri, hrj]

/-- The zero reports contribute no welfare, including when the
mechanism actually allocates some units to those bidders. -/
theorem pair_welfare {i j : Fin n} (hij : i ≠ j) (a b : Report m)
    (q : Fin n → ℕ) : welfare (pairProfile i j a b) q = a (q i) + b (q j) := by
  calc
    _ = ∑ r : Fin n, ((if r = i then a (q i) else 0) +
          (if r = j then b (q j) else 0)) := by
      unfold welfare
      apply Finset.sum_congr rfl
      intro r _
      by_cases hri : r = i
      · subst r
        simp [pairProfile, hij]
      by_cases hrj : r = j
      · subst r
        simp [pairProfile, hij.symm]
      · simp [pairProfile, hri, hrj, zeroReport]
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_at_bidder i (a (q i)),
        sum_at_bidder j (b (q j))]

namespace Mechanism

variable (M : Mechanism n m)

/-- Restriction to an arbitrary pair preserves utilities, feasibility,
and the guarantee against every feasible two-bidder allocation. -/
def inducedDuel {i j : Fin n} (hij : i ≠ j) (ha : 1 / 2 < α)
    (hf : M.Feasible) (ht : M.Truthful) (hg : M.Guarantees α) : Duel m α where
  A := ⟨fun a b => (M.out (pairProfile i j a b)).qty i,
        fun a b => (M.out (pairProfile i j a b)).pay i⟩
  B := ⟨fun b a => (M.out (pairProfile i j a b)).qty j,
        fun b a => (M.out (pairProfile i j a b)).pay j⟩
  half := ha
  truthA := by
    intro a b d
    have h := ht i (pairProfile i j a b) (pairProfile i j d b) (by
      intro r hr
      simp [pairProfile, hr])
    rw [pairProfile_left i j a b] at h
    exact h
  truthB := by
    intro b a d
    have h := ht j (pairProfile i j a b) (pairProfile i j a d) (by
      intro r hr
      simp [pairProfile, hr])
    rw [pairProfile_right hij a b] at h
    exact h
  feasible := by
    intro a b
    exact (pair_le_sum hij (M.out (pairProfile i j a b)).qty).trans
      (hf (pairProfile i j a b))
  guarantee := by
    intro a b k l hkl
    have h := hg (pairProfile i j a b) (pairQty i j k l)
      ((pairQty_sum i j k l).le.trans hkl)
    have hleft : pairQty i j k l i = k := by simp [pairQty, hij]
    have hright : pairQty i j k l j = l := by simp [pairQty, hij.symm]
    rw [pair_welfare hij a b (pairQty i j k l),
      pair_welfare hij a b (M.out (pairProfile i j a b)).qty,
      hleft, hright] at h
    exact h

/-- Every positive coordinate of both designated bidders must occur in
one and the same execution of the original mechanism. -/
theorem queries_pair {i j : Fin n} (hij : i ≠ j) (hm : 0 < m)
    (ha : 1 / 2 < α) (hf : M.Feasible) (ht : M.Truthful) (hg : M.Guarantees α) :
    ∃ v : Profile n m, ∀ r : Fin (m + 1), 0 < r.val →
      (i, r) ∈ M.trace v ∧ (j, r) ∈ M.trace v := by
  let G := M.inducedDuel hij ha hf ht hg
  obtain ⟨a, b, hA, hB⟩ := G.sensitive_pair hm
  refine ⟨pairProfile i j a b, ?_⟩
  intro r hr
  have hrm : r.val ≤ m := Nat.le_of_lt_succ r.isLt
  constructor
  · obtain ⟨d, hrest, hdiff⟩ := hA r.val hr hrm
    apply M.queried_of_change (pairProfile i j a b) (pairProfile i j d b) i r
    · intro s hs
      simp [pairProfile, hs]
    · intro k hkm hkr
      rw [pairProfile_left i j d b, pairProfile_left i j a b]
      exact hrest k hkm hkr
    · exact hdiff
  · obtain ⟨d, hrest, hdiff⟩ := hB r.val hr hrm
    apply M.queried_of_change (pairProfile i j a b) (pairProfile i j a d) j r
    · intro s hs
      simp [pairProfile, hs]
    · intro k hkm hkr
      rw [pairProfile_right hij a d, pairProfile_right hij a b]
      exact hrest k hkm hkr
    · exact hdiff

end Mechanism

/-- The two sets of m positive questions are disjoint. Repetitions in
the list of questions can only increase its length. -/
theorem count_pair {i j : Fin n} (hij : i ≠ j) (t : List (Question n m))
    (hall : ∀ r : Fin (m + 1), 0 < r.val → (i, r) ∈ t ∧ (j, r) ∈ t) :
    2 * m ≤ t.length := by
  let S : Fin n → Finset (Question n m) :=
    fun r => Finset.univ.image (fun k : Fin m => (r, k.succ))
  have hcard : ∀ r : Fin n, (S r).card = m := by
    intro r
    have hinj : Function.Injective (fun k : Fin m => (r, k.succ)) := by
      intro a b hab
      have hv : a.val + 1 = b.val + 1 :=
        congrArg (fun p : Question n m => p.2.val) hab
      exact Fin.ext (Nat.succ.inj hv)
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdis : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro q hi hj
    dsimp only [S] at hi hj
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
    exact hij (congrArg (fun p : Question n m => p.1) (ha.trans hb.symm))
  have hsub : S i ∪ S j ⊆ t.toFinset := by
    intro q hq
    apply List.mem_toFinset.mpr
    dsimp only [S] at hq
    rcases Finset.mem_union.mp hq with hi | hj
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
      rw [← hk]
      exact (hall k.succ (Nat.succ_pos k.val)).1
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj
      rw [← hk]
      exact (hall k.succ (Nat.succ_pos k.val)).2
  calc
    2 * m = (S i ∪ S j).card := by
      rw [Finset.card_union_of_disjoint hdis, hcard i, hcard j, two_mul]
    _ ≤ t.toFinset.card := Finset.card_le_card hsub
    _ ≤ t.length := List.toFinset_card_le t

namespace Mechanism

/-- A worst-case lower bound for every positive supply, every bidder
count at least two, and every welfare fraction strictly above half. -/
theorem query_lower_bound (M : Mechanism n m) (hn : 2 ≤ n) (hm : 0 < m)
    (ha : 1 / 2 < α) (hf : M.Feasible) (ht : M.Truthful) (hg : M.Guarantees α) :
    ∃ v : Profile n m, 2 * m ≤ (M.trace v).length := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have h01 : (0 : ℕ) = 1 := congrArg (fun r : Fin n => r.val) h
    omega
  obtain ⟨v, hall⟩ := M.queries_pair hij hm ha hf ht hg
  exact ⟨v, count_pair hij (M.trace v) hall⟩

end Mechanism
end MultiUnit

/-- No deterministic truthful value-query auction family has a fixed
welfare guarantee strictly above one half and a uniform polynomial query
bound. The positive coefficient and natural degree are common to all
public parameters. The execution includes the computation of payments. -/
theorem resolution :
    ¬ ∃ (α C : ℝ) (d : ℕ), 1 / 2 < α ∧ 0 < C ∧
      ∀ n m : ℕ, 0 < n → 0 < m →
        ∃ M : MultiUnit.Mechanism n m,
          M.Feasible ∧ M.Truthful ∧ M.Guarantees α ∧
          ∀ v : MultiUnit.Profile n m, ((M.trace v).length : ℝ) ≤
            C * ((n : ℝ) + 1 + Real.log ((m : ℝ) + 1)) ^ d := by
  rintro ⟨α, C, d, ha, hC, hfamily⟩
  obtain ⟨m, hm, hsep⟩ := MultiUnit.query_separation hC d
  obtain ⟨M, hf, ht, hg, hq⟩ := hfamily 2 m (by omega) hm
  obtain ⟨v, hv⟩ := M.query_lower_bound (le_refl 2) hm ha hf ht hg
  have hlower : ((2 * m : ℕ) : ℝ) ≤ ((M.trace v).length : ℝ) :=
    Nat.cast_le.mpr hv
  apply not_le_of_gt hsep
  simpa using hlower.trans (hq v)

#print axioms resolution
