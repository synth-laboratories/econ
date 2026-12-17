import Model

open FE094

/-- Four alternatives with full-support menu probabilities suffice to disprove
universal common-axis rationalizability. The explicit counterexample remains
impossible under sufficiently small positive uniform-ranking perturbations,
which give the unrestricted rationalization full support. -/
theorem resolution :
    FullSupport uniformMenu ∧
    Consistent uniformMenu counterexampleChoice ∧
    Rationalizes uniformMenu counterexampleChoice topLaw ∧
    ¬ CommonAxisRationalizable uniformMenu counterexampleChoice ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        FullSupport (perturbedLaw ε) ∧
        Consistent uniformMenu (perturbedChoice ε) ∧
        Rationalizes uniformMenu (perturbedChoice ε) (perturbedLaw ε) ∧
        ¬ CommonAxisRationalizable uniformMenu (perturbedChoice ε)) := by
  sorry
