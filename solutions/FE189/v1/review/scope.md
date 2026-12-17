# Model review of FE189

**Verdict** · Accepted for the benchmark formulation, subject to the limitations below.

The supplied `resolution` faithfully refutes universal uniqueness under the specified stationary conditional-mean pilot. It establishes **at least three distinct stationary linear equilibria on the same fixed network, with the same state and primitive shocks**.

### 1. Scope and quantifiers

| Requirement | Assessment |
|---|---|
| Finite fixed network | `Sector`, `Member`, `Site`, `sources`, `Observes`, `site_card` specify 8,000 locations. |
| Doubly infinite time | `Date := ℤ`, with actual integer-date processes in `Economy`. |
| Positive finite memory | `Economy.data` uses reports at $t-1$. Memory one suffices to refute the universal claim. |
| Stationary Gaussian state | `Economy.Admissible`, `Dated.admissible`, with $\rho=1/20$ and variance $400/399$. |
| Independent private noises | `shockVariance`, `Economy.Admissible.gaussian`, `Dated.different_shocks`. All private variances are strictly positive. |
| Time-invariant linear strategies | `Economy.Equilibrium.linear`, `replyLinear`, `strategy_local`. |
| Bayesian optimality | `IsPosterior`, `Dated.equilibrium` impose the conditional-mean property on every measurable observation event. |
| Distinct induced estimates | `FilterSol.separate`, `Dated.distinct`, and `resolution` establish pairwise failure of almost-sure equality. |

The theorem direction is correct. One admissible network and one permissible parameter configuration with multiple equilibria suffice.

### 2. Reconstruction of the argument

Each sector contains 2,000 locations. A and B observe C and D, C observes A, and D observes B. Private variances are respectively $120,360,520,520$.

The construction parametrizes the common A/B social projection by its explained variance $g$. The prediction-error variance and private-signal weight are

$$
L(g)=V-\rho^2g,\qquad
w_i(g)=\frac{L(g)}{L(g)+\sigma_i^2}.
$$

The single-group regressions `k` and `h`, followed by the paired regression `rA`, `rB`, generate the fixed-point equation

$$
\mathrm{gap}(g)=\mathrm{numM}(g)-g\,\mathrm{detM}(g)=0.
$$

I independently reconstructed the covariance calculation using exact rational arithmetic and confirmed the alternating signs.

| $g$ | Sign of `gap` |
|---|---|
| $0$ | Positive |
| $1/50$ | Negative |
| $1/5$ | Positive |
| $400/399$ | Negative |

`cont_gap`, `three_gap_roots`, and `three_roots` establish three distinct interior roots. `detM_pos` excludes spurious roots introduced by clearing the determinant.

The crucial economic step is establishing that these covariance solutions correspond to actual stationary equilibria. `Root.stable` proves strict stability of the two-period feedback coefficient. `stable_filter` and `simultaneous_filters` construct the causal solutions. `FilterSol.x_cov` and `FilterSol.x_var` subsequently verify their proposed moments without assuming them.

### 3. Adversarial checks

- **Individual information.** Aggregation does not artificially restrict Bayesian information. `prior_contrast`, `prior_action_orthogonal`, `observed_normal`, and `information_normal` establish orthogonality against every individual observed action.
- **Conditional expectations.** `RadialField.reflected_integral` and `posterior_of_normal` establish the defining integral identities for conditional means. This closes the potential gap between linear regression and unrestricted Bayesian optimality.
- **Nonvacuity.** The intermediate Gaussian-field hypotheses are discharged. `Sampling.independent_calendar`, `Bell.normal_standard`, `finiteGaussian_of_cylinders`, `FiniteGaussian.field_standard`, and `Coeff.three_on_calendar` supply an actual probability-space realization.
- **Stationarity.** `Dated.stationary` proves joint finite-dimensional distribution invariance under arbitrary integer translations, including states, shocks and reports.
- **Multiplicity.** `different_private_weights` and `FilterSol.action_fresh` distinguish reports through their loading on fresh private noise. `RadialField.injective_ae` transfers this distinction to random variables. This excludes mere coefficient nonuniqueness.
- **Integrity.** I found no visible `sorry`, added axiom, circular equilibrium hypothesis, or deceptive redefinition of the relevant mathematical predicates. The standalone `memory` constant is redundant, but `Economy.data` independently implements the claimed memory.

### 4. Boundaries and ambiguities

The network is directed and excludes compulsory self-observation. This is admissible under the supplied pilot. A formulation requiring every location to observe its own predecessor would require a separate argument.

Squared-error minimization is represented through its conditional-mean characterization. The file does not separately prove the general decision-theoretic equivalence. The pilot explicitly permits this characterization.

`no_unit_root_process` correctly isolates the finite-second-moment obstruction for $\rho^2=1$. Nonstationary or diffuse-prior unit-root formulations remain outside the result.

**Verification limitation.** I reviewed the supplied Lean source and independently checked the decisive numerical signs. I could not rerun Lean, inspect the emitted `#print axioms resolution` result, or independently retrieve the linked paper. My acceptance concerns fidelity to the supplied pilot, conditional on the reported successful compilation and ordinary trusted Lean axioms.

**Conclusion.** The counterexample answers the specified universal uniqueness question negatively. I identify no substantive mathematical or statement-level blocker.
