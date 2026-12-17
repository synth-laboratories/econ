import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Marginal stochastic choice with an unknown common axis.
Framework from Yaron Azrieli and John Rehbeck, Marginal Stochastic Choice,
https://doi.org/10.3982/TE6021.
-/

noncomputable section

open scoped BigOperators Classical

namespace FE094

/-- Alternatives 0, 1, 2, 3 represent a, b, c, d respectively. -/
abbrev X := Fin 4

/-- Every nonempty subset is an admissible menu. -/
abbrev Menu := {A : Finset X // A.Nonempty}

/-- A strict ranking assigns distinct positions, with position 0 best. -/
abbrev Ranking := Equiv.Perm X

/-- An axis assigns distinct positions from left to right. -/
abbrev Axis := Equiv.Perm X

def IsProbability {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def FullSupport {α : Type} (p : α → ℝ) : Prop :=
  ∀ x, 0 < p x

/-- The chosen alternative is the highest-ranked available one. -/
def Chooses (r : Ranking) (A : Menu) (x : X) : Prop :=
  x ∈ A.val ∧ ∀ y ∈ A.val, r x ≤ r y

/-- The choice marginal under independent menu and ranking draws. -/
def choiceMarginal (μ : Menu → ℝ) (p : Ranking → ℝ) (x : X) : ℝ :=
  ∑ r : Ranking, p r * (∑ A : Menu, if Chooses r A x then μ A else 0)

def Rationalizes (μ : Menu → ℝ) (ν : X → ℝ) (p : Ranking → ℝ) : Prop :=
  IsProbability p ∧ ∀ x, choiceMarginal μ p x = ν x

/-- Unrestricted random-preference consistency. -/
def Consistent (μ : Menu → ℝ) (ν : X → ℝ) : Prop :=
  IsProbability μ ∧ IsProbability ν ∧ ∃ p, Rationalizes μ ν p

/-- The no-valley characterization of strict single-peakedness.
In every axis-ordered triple the middle alternative beats at least one endpoint. -/
def SinglePeaked (axis : Axis) (r : Ranking) : Prop :=
  ∀ x y z : X, axis x < axis y → axis y < axis z →
    r y < r x ∨ r y < r z

/-- The axis may be chosen separately for each dataset, but must be shared
by every ranking assigned positive probability. -/
def CommonAxisRationalizable (μ : Menu → ℝ) (ν : X → ℝ) : Prop :=
  ∃ (axis : Axis) (p : Ranking → ℝ), Rationalizes μ ν p ∧
    ∀ r, 0 < p r → SinglePeaked axis r

/-- Uniform distribution over all fifteen nonempty menus. -/
def uniformMenu (_ : Menu) : ℝ := 1 / 15

/-- The proposed counterexample choice marginal. -/
def counterexampleChoice (x : X) : ℝ :=
  if x = 0 then 8 / 15 else 7 / 45

/-- Uniform distribution over the six rankings with a first. -/
def topLaw (r : Ranking) : ℝ :=
  if r 0 = 0 then 1 / 6 else 0

/-- Uniform distribution over all twenty-four strict rankings. -/
def uniformRanking (_ : Ranking) : ℝ := 1 / 24

/-- Mixing the unrestricted rationalization with the uniform ranking law. -/
def perturbedLaw (ε : ℝ) (r : Ranking) : ℝ :=
  (1 - ε) * topLaw r + ε * uniformRanking r

/-- The corresponding perturbation of the choice marginal toward uniformity. -/
def perturbedChoice (ε : ℝ) (x : X) : ℝ :=
  (1 - ε) * counterexampleChoice x + ε * (1 / 4)

end FE094
