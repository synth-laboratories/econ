/- Independent audit suffix for FE214. This checks the manuscript's stronger
   order of growth for the *specified* input, output and transition rules.
   It does not lower-bound equilibrium computation under other conventions. -/

namespace FE214.BitMachine.SpeedAudit
noncomputable section
open scoped Classical

theorem consumes_one (move : Move) (s : Tape) :
    s.length ≤ (move.applyTape s).length + 1 := by
  cases move <;> cases s <;> simp [Move.applyTape]

theorem read_limit {program : Code} {u v : Bank} {t : ℕ}
    (h : Exec program u v t) :
    u.a.length ≤ v.a.length + t ∧ u.b.length ≤ v.b.length + t := by
  induction h with
  | nop => simp
  | step f s =>
      exact ⟨consumes_one (f (peek s)).a s.a, consumes_one (f (peek s)).b s.b⟩
  | seq _ _ h₁ h₂ => omega
  | yes _ _ ih => omega
  | no _ _ ih => omega
  | stop _ _ _ h₁ h₂ => omega
  | again _ _ _ _ h₁ h₂ h₃ => omega

theorem output_minimum {n : ℕ} {g : Game n} {program : Code} {v : Bank} {t : ℕ}
    (run : Exec program (inputState g) v t) (out : Printed g v) :
    n * n ≤ t := by
  obtain ⟨h₁,h₂⟩ := read_limit run
  rcases out with ⟨ha, _⟩ | ⟨x, rfl, _⟩
  · simpa only [inputState, rowInput, List.length_map, cellList_length, ha,
      List.length_nil, zero_add] using h₁
  · simpa only [inputState, colInput, List.length_map, cellList_length, ready,
      List.length_nil, zero_add] using h₂

/-- Retain the actual 512 n² scan charge. The expected costs of both later
    branches are bounded by constants eventually, uniformly on the band. -/
theorem upper (d e : ℕ) {α β : ℝ} (ha : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
      expected p (fun g : Game n => (bitBudget d e n g : ℝ)) ≤ 513 * (n : ℝ)^2 := by
  let C : ℝ := 16 * 3 ^ d
  let K : ℝ := 2 * (e : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨δ, hδ, N₀, hN₀⟩ := shortSearch_uniform_tail ha β
  obtain ⟨N₁, hN₁⟩ := exists_log_cutoff
    (max (C + 1) ((2 * (d : ℝ) / α ^ 2) ^ 2)) (K / δ)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn p hp
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  obtain ⟨hsize,hk⟩ := hN₁ n hn₁
  obtain ⟨hc,hd⟩ := max_le_iff.mp hsize
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hC,hc]
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have htail := hN₀ n hn₀ p hp
  obtain ⟨hp0, hp1, hlo, _⟩ := hp
  let W : Game n → Prop := fun g => findWin g = none
  let F : Game n → Prop := fun g => shortSearch g = none
  have hsecond : C * (n : ℝ) ^ d * probability p W ≤ C := by
    calc
      _ ≤ C * (n : ℝ) ^ d * Real.exp (-(α ^ 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (findWin_none_exp ha.le hp0 hp1 hlo) (by positivity)
      _ = C * ((n : ℝ) ^ d * Real.exp (-(α ^ 2 * (n : ℝ)))) := by ring
      _ ≤ C := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (polynomial_times_exp_le_one ha d hn0 hd) hC
  have hfallback : Real.exp (K * (n : ℝ)) * probability p F ≤ 1 := by
    calc
      _ ≤ Real.exp (K * (n : ℝ)) * Real.exp (-(δ * (n : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
      _ ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
        have hkn := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hk) hn0.le
        linarith only [hkn]
  calc
    _ ≤ expected p (fun g : Game n => 512 * (n : ℝ)^2 +
        C * (n : ℝ) ^ d * eventInd (W g) +
        Real.exp (K * (n : ℝ)) * eventInd (F g)) := by
      refine expected_mono hp0 hp1 ?_
      intro g
      have base : ((512 * (n * n) : ℕ) : ℝ) ≤ 512 * (n : ℝ)^2 := by
        push_cast
        rw [sq]
      unfold bitBudget
      rw [Nat.cast_add, Nat.cast_add]
      exact add_le_add (add_le_add base (onMissing_cast_le (findWin g)
        (screen_budget_poly n d hn1'))) (onMissing_cast_le (shortSearch g)
          (rescue_budget_exp n e hn1'))
    _ = 512 * (n : ℝ)^2 + C * (n : ℝ) ^ d * probability p W +
        Real.exp (K * (n : ℝ)) * probability p F := by
      rw [expected_add, expected_add, expected_const, expected_scale, expected_scale,
        probability_eq_expected p W, probability_eq_expected p F]
    _ ≤ 512 * (n : ℝ)^2 + C + 1 :=
      add_le_add (add_le_add le_rfl hsecond) hfallback
    _ ≤ _ := by nlinarith only [hc, hn1]

/-- One uniform algorithm, correct on every input, with tight expected
    quadratic transition count throughout each fixed square-root band. -/
theorem quadratic_expected :
    ∃ (program : Code) (T : (n : ℕ) → Game n → ℕ) (D : ℕ),
      RunsExactly program T ∧
      (∀ n : ℕ, 1 ≤ n → ∀ g : Game n, n * n ≤ T n g ∧ T n g ≤ 2 ^ ((n+n) * D)) ∧
      ∀ α β : ℝ, 0 < α → α ≤ β →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
          (n : ℝ)^2 ≤ expected p (fun g : Game n => (T n g : ℝ)) ∧
          expected p (fun g : Game n => (T n g : ℝ)) ≤ 513 * (n : ℝ)^2 := by
  obtain ⟨program,T,d,e,hT,hcost⟩ := exactRuntime_exists
  obtain ⟨D,hD⟩ := bitBudget_worst d e
  have lo (n : ℕ) (hn : 1 ≤ n) (g : Game n) : n * n ≤ T n g := by
    obtain ⟨v,run,out⟩ := (hT n hn g).1
    exact output_minimum run out
  refine ⟨program,T,D,hT,fun n hn g =>
    ⟨lo n hn g,(hcost n hn g).trans (hD n hn g)⟩,?_⟩
  intro α β ha _
  obtain ⟨N,hN⟩ := upper d e (β:=β) ha
  refine ⟨max 1 N,?_⟩
  intro n hn p hp
  obtain ⟨hs,hl⟩ := max_le_iff.mp hn
  constructor
  · calc
      _ = expected p (fun _ : Game n => (n : ℝ)^2) := (expected_const p _ n).symm
      _ ≤ _ := by
        refine expected_mono hp.1 hp.2.1 ?_
        intro g
        rw [sq]
        exact_mod_cast lo n hs g
  · apply le_trans _ (hN n hl p hp)
    refine expected_mono hp.1 hp.2.1 ?_
    intro g
    exact_mod_cast hcost n hs g

end
end FE214.BitMachine.SpeedAudit

#print axioms FE214.BitMachine.SpeedAudit.quadratic_expected
