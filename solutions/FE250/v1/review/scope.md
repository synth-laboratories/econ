**After the audit · 21 December 2026 UTC** · Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

---

ACCEPT

The supplied `resolution` faithfully states and resolves the full pilot question. The argument establishes quasiconvexity and failure of both global monotonicities. It also establishes strict monotonicity on either side of the unique minimum at $\lambda=1/2$.

### 1. Model and quantifier audit

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Arbitrary interior prior | `FE250.World` | Exact |
| Arbitrary, potentially different discrete experiments | `Law`, `Experiment`, `World` | Exact |
| Conditional independence | `World.w1`, `World.w0` | Exact product probabilities |
| Common prior weight | `report`, `World.forecast` | Correct real exponent |
| Deterministic aggregator observing only ordered reports | `Rule`, `World.forecast` | Exact information restriction |
| Bayesian benchmark and expected squared-loss difference | `World.posterior`, `World.risk`, `regret` | Exact |
| Infimum over rules followed by supremum over structures | `R`, `worst` | Correct quantifier order |
| Entire closed interval and all ordered triples | `IsVShaped`, `resolution` | Exact |

The rule is selected separately for each $\lambda$. It cannot condition on the realized prior or experiment. No symmetry, continuity, finite-support restriction, or identical-experiment assumption is imposed on the minimax problem.

### 2. Nonvacuity and integrity

The potentially dangerous Lean conventions are addressed explicitly.

- `coin` and the `Nonempty World` instance establish feasible information structures. Constant rules establish nonempty strategy sets.
- `Law.prod_hasSum`, `World.mass_hasSum`, and `World.loss_hasSum` prevent nonsummable infinite sums from silently producing meaningless values.
- `regret_nonneg`, `regret_le_one`, `regret_le_worst`, `R_lower`, and `R_upper` justify the real-valued extrema.
- `regret_hasSum` proves the expected-loss difference equals expected squared posterior error.
- Null signals and impossible signal pairs contribute zero. `pool_boundary` handles informative boundary reports separately.

I found no shadowed target, circular hypothesis, custom axiom, `sorry`, or weakened conclusion in the supplied source.

### 3. Reconstruction of the substantive argument

Write $c=1-2\lambda$ and $h=\frac12\log(\mu/(1-\mu))$. The sharp characterization in `R_eq_neutral_sup` is

$$
R(\lambda)=
\sup_{h>0}
\frac{(e^{2ch}-1)^2}
{4(1+e^{2ch})(1+e^{2h})}.
$$

**Lower bound.** `neutral_lower` and `neutralCost_le_R` construct two state-reversed, conditionally independent binary experiments producing the same report pair $(1/2,1/2)$, with complementary posteriors. Every deterministic rule incurs at least the displayed cost in one of those worlds.

**Upper bound.** This is the essential difficulty. `World.posterior_logistic` expresses posterior coordinates through the reports and residual prior exponent. `bandPoint` selects one forecast simultaneously satisfying the candidate-prior error intervals. `World.charge_total` and `World.charge_eq` convert those pointwise bounds into a valid expected-regret bound for every experiment.

The prior-dependent charging distribution is legitimate. It appears only in the proof of performance. The actual `bandRule` receives no hidden information.

`overlap_of_cover` discharges the required universal interval-overlap inequality through `fit_opposite`, `fit_middle`, `PowerRow.uniform`, and `sideTest_of_cover`. The interpolation argument covers continuous parameter ranges, with $c=0$ handled separately. I independently checked the rational power-row and endpoint certificate inequalities using exact integer arithmetic. All passed.

**Shape.** `neutralCost_order` and `quasiconvex_from_overlap` establish the required inequality for every ordered triple. Moreover,

$$
R(0)\geq\frac1{16},\qquad
R(1/2)=0,\qquad
R(1)\geq\frac1{48},
$$

by `R_zero_lower`, `R_half`, and `R_one_lower`. These witnesses establish both failures of global monotonicity. `R_strict_left` and `R_strict_right` provide stronger conclusions.

### 4. Scope and verification limits

“Discrete” is interpreted as finite or countably supported signals. Natural-number labels with zero padding represent this scope faithfully. The ordinary relabeling argument is external to the formalization. The result does not address continuous signal structures or require a geometrically symmetric V.

The supplied text contains `#print axioms resolution`, but its output was not supplied, and I had no Lean execution facility for independent recompilation. My acceptance is therefore a statement-and-proof-source assessment, conditional on the reported compilation and standard kernel dependencies.

**No substantive blocker identified.** The final theorem has no outstanding mathematical hypothesis and covers every quantifier of the stated pilot problem.