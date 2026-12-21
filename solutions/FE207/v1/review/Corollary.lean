/- Standalone audit suffix. Append to the exact FE207 compiled artifact.
   Extract the positive quantitative assertion in addition to its formal negation.
   The construction below reuses the source proof's placement and counting steps. -/
namespace FE207.Construction

open scoped Classical

theorem audit_unbounded (r : Rates) {b : ℕ} (hs : Base.SeedRoom r) (hr : Sampling.RateRoom r b)
    (hb : 262144 * r.seed ≤ b) : UnboundedTests r := by
  apply unbounded_of_prime_placements r 1
  intro l p inst _ hl hlo hhi S hp
  letI : Field (ZMod p) := residueField p
  have hlo' : (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact hlo
  have hhi' : Fintype.card (ZMod p) ≤ (r.K ^ (l + 2)) ^ 240 := by
    rw [ZMod.card]
    exact hhi
  apply placement_goals_of_later hs hl hlo' hhi' hp
  · exact advance_of_rates hr (by rw [Base.label_card, hp]) hlo' hhi'
  · exact close_of_rates hr hb (by rw [Base.label_card, hp]) hl hlo' hhi'

/-- Infinitely many sizes attain the square-root-log exponent up to a constant. -/
theorem quantitative_diameter :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
      ∃ (V : Type) (f : Fintype V) (G : FE207.SimpleGraph V) (x y : V),
        2 ≤ @Fintype.card V f ∧ N ≤ @Fintype.card V f ∧ @Equilibrium V f G ∧
        Real.exp (c * Real.sqrt (Real.log ((@Fintype.card V f : ℕ) : ℝ))) ≤
          (hops G.Adj x y : ℝ) := by
  obtain ⟨r, b, hs, hr, hb⟩ := compatible_rates
  refine ⟨r.exponent, r.exponent_pos, fun N => ?_⟩
  obtain ⟨l, F, f, g, S, hn, ht⟩ := audit_unbounded r hs hr hb (max 2 N)
  letI : Field F := f
  letI : Fintype F := g
  obtain ⟨hp, hl⟩ := product_of_field_tests ht
  obtain ⟨Y, fy, G, hlow, hu, hc⟩ := hp
  letI : Fintype Y := fy
  have hmin : max 2 N ≤ Fintype.card Y := hn.trans (hl.trans hlow)
  have hpos : 0 < Fintype.card Y := by omega
  obtain ⟨heq, x, y, hxy⟩ := hc.equilibrium_and_distance hpos
  refine ⟨Y, fy, G, x, y, (le_max_left _ _).trans hmin, (le_max_right _ _).trans hmin,
          heq, ?_⟩
  rw [hxy]
  exact r.diameter_growth hpos ht.upper hu

end FE207.Construction

#print axioms arbitrarily_large_counterexamples
#print axioms FE207.Construction.quantitative_diameter
