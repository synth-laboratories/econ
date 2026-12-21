**After the audit · 21 December 2026 UTC** · Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

---

ACCEPT — `resolution` faithfully establishes the requested characterization on the full finite-moment domain. I found no substantive mismatch, hidden economic assumption, or quantifier weakening in the supplied Lean source.

## 1. Statement and domain audit

| Requirement | Lean declaration | Assessment |
|---|---|---|
| Arbitrary finite state set with at least two states | `resolution` | `[Fintype Θ] [Nontrivial Θ]` is correct. `DecidableEq` is harmless. |
| Arbitrary measurable signal spaces | `FE232.Experiment`, `FE232.Cost` | No finite-support, standard-Borel, or boundedness restriction. |
| Mutually absolutely continuous probability laws | `Experiment.prob`, `Experiment.ac` | Correct in every ordered direction. |
| All absolute mixed log-ratio moments | `Experiment.moments` | Correct. The product of absolute powers equals the required absolute product. |
| Finite nonnegative costs | `Cost.eval`, `ThreeAxioms.nonneg` | Real-valued and explicitly nonnegative. |
| Uniform-prior posterior invariance | `IsPosterior`, `ThreeAxioms.invariant` | Correct. The common factor of $|\Theta|$ cancels when comparing posterior distributions. |
| Independent additivity | `ThreeAxioms.independent` | Uses the actual conditional product measures. |
| Dilution linearity | `ThreeAxioms.dilute` | Uses a distinct null symbol, state-independent weights, and includes both endpoints. |
| Fixed nonnegative ordered coefficients | `resolution`, `Represents` | The coefficient matrix is quantified before every signal space and experiment. The expectation uses the correct numerator state. |

The theorem proves a stronger conclusion than requested, including uniqueness after fixing the diagonal to zero and the converse implication. The required forward implication is explicitly established by `unique_nonnegative_rates`.

## 2. Reconstruction of the argument

**Reduction to likelihood coordinates.** `Experiment.coords_model`, `Experiment.reference`, and `Experiment.eval_induced` transfer every admissible experiment to a normalized log-coordinate law. `LogModel.posterior_map` establishes the requisite posterior equivalence. `Experiment.integrable_coords_norm` verifies that the auxiliary norm-moment condition excludes no original experiment.

**Derivation of mixture affinity.** `LogLaw.geometric` constructs geometric repetitions within the full moment domain. `geomPartial_bounded` and `geom_sum_finite` establish their admissibility. The identities in `geometric_price` and `geometric_factor` then yield
$$
C(xp+yq)=xC(p)+yC(q),\qquad x+y=1.
$$
This is the pivotal step in `mixture_price_of_geometric`. General mixture affinity is derived from the stated axioms without assuming continuity.

**Positive extension and separation.** `positive_extension_of_geometric` extends the price to positive, potentially unnormalized measures using explicit balancing corrections. `extension_cross`, `statePart_mul`, and `sum_statePart` decompose it into state-specific functionals satisfying a Leibniz rule.

**Exclusion of pathological functionals.** This is the most important regularity issue. `bounded_unit_moments` derives boundedness from positivity using a dominating countable sum of measures. `statePart_small_bound` exploits convolution powers to obtain local control. `continuous_point_slope` consequently derives continuous additive slopes.

Crucially, `statePart_eq_integral` extends the point-mass calculation to diffuse laws. `zero_of_local_bound` handles bounded support by finite covers, while `zero_of_inside_zero` controls unbounded tails through `radialLaw`. These arguments avoid assuming countable additivity or continuity of the original price.

**Representation and signs.** `signed_representation` converts the linear slopes into ordered log-ratio expectations. `LogLaw.exp_test` and `suppressed_row_slope` establish, for each column $j$,
$$
\sum_{i\ne j}v_i\beta_{ij}\geq 0
\quad\text{for every strictly positive weight vector }v.
$$
`nonneg_of_positive_weights` isolates each coefficient. `represented_rate_nonnegative` therefore establishes the required individual signs, including asymmetric coefficients.

## 3. Adversarial checks

- **Vacuity.** `rateCost_axioms` explicitly supplies admissible costs for arbitrary nonnegative rate matrices. Informative binary experiments with strictly positive, unequal state probabilities provide nonzero examples.
- **Conditional closure.** Although the product and dilution axioms quantify over admissible output experiments, `LogLaw.induced_rules` constructs the requisite outputs through `LogModel.experiment`, `product_model`, and `branch_model`. The proof genuinely invokes both axioms.
- **Undefined integrals.** `Experiment.integrable_logRatio` rules out reliance on Lean's default value for nonintegrable Bochner integrals. `Experiment.coords_model` establishes almost-everywhere positivity and finiteness of reference densities.
- **Hidden continuity or dominance.** Neither appears in the economic hypotheses. Continuity of the auxiliary slopes is proved. Positivity of the extension is also proved.
- **Shadowing and shortcuts.** I found no visible `sorry`, additional axioms, replacement primitives, or circular representation hypotheses in the supplied source.

## 4. Scope and verification limits

The working formulation explicitly defines Blackwell equivalence through posterior distributions. The formalization follows that convention. It does not separately establish equivalence with mutual garbling on arbitrary measurable spaces. That distinction does not affect this pilot question.

The theorem is universe-polymorphic, with state and signal types sharing a universe. This is ordinary Lean universe bookkeeping and presents no substantive economic domain restriction.

I reviewed the supplied source independently. The environment did not provide a Lean executable or the output of `#print axioms resolution`, so I cannot independently certify compilation or the kernel dependency report.

**Verdict remains ACCEPT.** The formalized implication answers the stated necessity question affirmatively for the characterization, establishing that continuity can be omitted under the specified full-domain assumptions.