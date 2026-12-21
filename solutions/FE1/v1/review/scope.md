ACCEPT

The supplied Lean statement faithfully resolves FE-001 on the full experiment domain, with the conventional interpretation that a finite state set is nonempty. It establishes the stronger conclusion that **$N=1$ always suffices**, through a common nonnegative weighted representation by directed KL divergences.

I found no substantive mismatch, hidden continuity assumption, or vacuous reduction. The distinction between the task's raw moments and the paper's absolute moments requires a separate mathematical argument, which is valid and given below.

## 1. Statement and quantifier audit

The exported declaration `resolution` establishes

$$
\forall I\text{ finite, nonempty},\quad
\forall C:\mathcal E_I\to\mathbb R,\quad
\operatorname{CostAxioms}(C)
\Longrightarrow
\exists N\in\mathbb N_{>0},\ \operatorname{UniformFor}(N,C).
$$

Its witness is explicitly $1$.

| Requirement | Lean declaration | Finding |
|---|---|---|
| Arbitrary finite state set | `resolution`, `FE001.Experiment` | Correct, including singleton states |
| Arbitrary measurable signal spaces | `Experiment.Signal`, `Experiment.space` | Correct |
| State-dependent probability laws | `Experiment.law`, `Experiment.probability` | Correct |
| Mutual absolute continuity | `Experiment.ac` | All ordered pairs |
| All absolute mixed moments finite | `Experiment.moments` | Correct, all sampling states and orders |
| Finite nonnegative cost | `CostAxioms.nonneg`, real codomain | Correct |
| Blackwell monotonicity | `Blackwell`, `CostAxioms.mono` | Correct direction |
| Conditional independent additivity | `IsProduct`, `CostAxioms.additive` | Correct |
| Linear dilution | `IsDilution`, `CostAxioms.dilution` | All real probabilities in $[0,1]$ |
| Requested raw-moment distance | `rawMoment`, `dN` | Correct |
| Uniform continuity | `UniformFor` | Correct quantifier order |

In particular, `UniformFor` chooses $\delta$ after $\varepsilon$ and before both experiments. It imposes no experiment-dependent restriction.

`CostAxioms.all_positive_orders` proves an even stronger uniform estimate, with one finite Lipschitz constant simultaneously valid for every positive order.

**Minor scope ambiguity.** The literal empty state set is excluded by `[Nonempty ι]`. This is appropriate for the economic question, since normalized priors and the specified maxima require nonempty states. If empty states are intended, the distance would need an additional convention.

## 2. Domain and nonvacuity

### Moment condition

`Experiment.moments` requires integrability of every signed matrix monomial. For real-valued functions, Lean's `Integrable` requires finite absolute integral. This is precisely the required absolute mixed-moment condition.

The apparent strengthening from row moments to full-matrix moments is harmless. Write

$$
L_{jk}=\log\frac{d\mu_j}{d\mu_k}.
$$

Under sampling state $i$, mutual absolute continuity and the Radon–Nikodym chain rule give

$$
L_{jk}=L_{ik}-L_{ij}\qquad\mu_i\text{-a.s.}
$$

Consequently,

$$
\prod_{j,k}|L_{jk}|^{a_{jk}}
\leq
\prod_{j,k}(|L_{ik}|+|L_{ij}|)^{a_{jk}}.
$$

The right side expands into a finite sum of absolute row-$i$ monomials. Thus finiteness of all row-$i$ moments implies full-matrix integrability under state $i$. The converse follows by setting all other exponents to zero.

The converse is formalized in `integrable_row`. The displayed equivalence in the other direction is a prose justification, supported by `Presentation.logRatio_eq`.

### Actual experiments and operations

A potential loophole would be defining additivity and dilution through predicates that no experiment satisfies. The file closes this loophole explicitly.

- `nullExperiment` constructs an uninformative experiment.
- `Experiment.tagged` and `Experiment.isTagged` construct genuine observed mixtures.
- `dilute` and `isDilution_dilute` implement distinguished-null dilution, including endpoints.
- `Experiment.independent` and `Experiment.isIndependent` construct the conditional product.
- `integrable_sum_matrixMonomial` establishes preservation of all mixed moments under products.
- `exists_finite_presentation` realizes arbitrary strictly positive finite column families with balanced state totals.

The domain also genuinely includes unbounded likelihood ratios. For example, distinct equal-variance Gaussian location laws satisfy mutual absolute continuity and all the required moment conditions.

The cost assumptions are consistent. The zero cost satisfies them, and individual directed KL costs give nonzero examples on state sets with at least two states, by KL data processing, product additivity and the tagged dilution identity. This last consistency observation is mathematical prose.

## 3. Blackwell order and decision problems

`Blackwell X Y` means that every real upper bound on attainable payoffs under $X$ is also an upper bound under $Y$. Equivalently, $X$ has weakly greater optimal value.

Accordingly,

```lean
mono : ∀ X Y, Blackwell X Y → C Y ≤ C X
```

has the correct economic direction.

`DecisionProblem` permits arbitrary nonempty menus of real state-contingent payoff vectors. `Admissible` requires measurable rules with finite statewise expectations. The upper-bound formulation handles unattained and unbounded suprema.

The reduction to bounded problems is proved in `PayoffBound.of_bounded_submenus` and `blackwell_iff_decisionValue`. The proof uses truncation with a fixed available fallback action and dominated convergence. It does not assume bounded likelihood ratios.

### Relation to posterior convex order

For a fixed full-support prior $\pi$, let $\bar\mu=\sum_i\pi_i\mu_i$ and let

$$
p_i(s)=\pi_i\frac{d\mu_i}{d\bar\mu}(s)
$$

be the posterior. A finite menu $A$ has value

$$
\mathbb E_{\bar\mu}\left[\max_{a\in A}p\cdot a\right].
$$

These are expectations of convex piecewise-linear functions of the posterior. Conversely, continuous convex functions on the compact simplex admit uniform approximation by finite maxima of affine minorants. Affine functions on the simplex are payoff vectors because the posterior coordinates sum to one.

Other priors can be absorbed into the payoff vectors by coordinatewise rescaling relative to $\pi$. Bounded infinite menus admit approximation through finite submenus, and the truncation argument handles the broader admissible class.

Thus the decision order agrees with posterior convex order and with testing all finite decision problems. This equivalence is explained here in prose. The Lean development formalizes the bounded-menu reduction and the envelope representation through `BoundedProblem.exists_approximating_rules` and `Presentation.value`.

No regular conditional distribution on the original arbitrary signal spaces is required.

## 4. Reconstruction of the proof

The decisive declaration is `CostAxioms.kl_representation`. It establishes

$$
\exists\beta,\quad
\beta_{ik}\geq0\ (i\ne k),\qquad
\forall X,\quad
C(X)=\sum_{i\ne k}\beta_{ik}D_{\mathrm{KL}}(\mu_i^X\Vert\mu_k^X).
$$

The placement of the existential quantifier is essential. One coefficient matrix works for the entire domain.

### A. Dilution and additivity imply mixture affinity

For an observed mixture $M=pP\oplus qQ$, independently reveal $P$ and $Q$ with probabilities $pt$ and $qt$.

Comparison of decision gains, followed by monotonicity, gives

$$
(t-t^2)C(M)
\leq t[pC(P)+qC(Q)]
\leq tC(M)+t^2pqC(P\otimes Q).
$$

As this holds for every $0<t\leq1$, finiteness forces

$$
C(M)=pC(P)+qC(Q).
$$

This is formalized by `independent_reveal_bounds`, `eq_of_dilution_bounds`, `cost_affine_of_decision_values` and ultimately `CostAxioms.affine`. The product decompositions required by the abstract lemma are supplied by `independent_dilute_left` and `independent_dilute_right`.

No continuity of $C$ enters.

### B. Constructing and characterizing the column integrand

`HasPrice` represents a function of decision problems through a scaled difference of actual experiments. Affinity and monotonicity imply linearity and order preservation on these represented differences, established by `HasPrice.add`, `HasPrice.le` and `HasPrice.unique`.

Using a positive basis, `exists_baseProfile_price` and `CostAxioms.exists_column_integrand` construct a scalar column function $f$. Its convexity and positive homogeneity are derived in `PricesColumns.convexOn` and `PricesColumns.homogeneous`.

Finite product additivity then yields a functional equation. The key declarations are

- `PricesColumns.independent_sum`
- `linear_of_balanced_sums`
- `PricesColumns.product_formula`
- `PricesColumns.logCharge_mul`
- `PricesColumns.expanded`

The resulting logarithmic charges satisfy the multiplicative Cauchy equation. Convexity supplies continuity along positive coordinate rays through `PricesColumns.continuous_logCharge_axis`, eliminating pathological additive solutions.

`PricesColumns.logCharge_eq_sum` and `PricesColumns.slope_sum_zero` convert these charges into log ratios. The sign restriction follows from `PricesColumns.midpoint_charge_nonneg` and `PricesColumns.klWeights_nonneg`.

The resulting formula is

$$
f(x)=\sum_{i\ne k}\beta_{ik}x_i\log(x_i/x_k)+b\cdot x,
\qquad \sum_i b_i=0.
$$

The linear correction integrates to zero because each density coordinate integrates to one. See `PricesColumns.column_formula` and `PricesColumns.integral_formula`.

### C. Extending from finite to bounded experiments

This is a genuine point requiring proof. Finite mixture affinity alone would not justify arbitrary integration.

`PricesColumns.integral_on_compact` constructs a finite cover providing simultaneous multiplicative comparisons of interpolation gaps for every bounded decision problem. `HasPrice.integral_bounds` transfers those comparisons to scalar prices. Letting the comparison factor approach one through `le_of_double_scale` identifies the cost with the integral.

`PricesColumns.bounded_integral` supplies the compact positive box and appropriate basis for each bounded presentation.

There is no assumption of countable affinity or continuity of the original cost.

### D. Extending to the full unbounded domain

This is the critical step for FE-001.

Fix a reference state $j$ and choose

$$
w(s)=c\sum_k L_{kj}(s)^2
$$

with $c>0$ sufficiently small that $\mathbb E_i w<1$ in every state.

The auxiliary experiment $W$ has retained measure $w\,d\mu_i$ and a residual atom of mass $1-\mathbb E_i w$. The weight can exceed one pointwise. Its use is legitimate because it defines a new probability experiment. All weighted moments remain finite.

Let $A_n$ retain half the original measure on $\{w\le n\}$ and pool the remainder. Each $A_n$ has bounded presentation.

The decision-gain comparisons imply

$$
0\leq \frac12 C(X)-C(A_n)\leq \frac{C(W)}{n},
\qquad n\geq1.
$$

The same finite-cost auxiliary experiment works for every $n$.

Relevant declarations include `exists_magnitude_retention`, `exists_bounded_truncations`, `Retention.gain_le_half`, `Retention.gain_gap_le`, `CostAxioms.scaled_gap` and `Retention.tendsto_cost`.

Separately, `Retention.kl_pooled` and `Retention.tendsto_klCost` prove convergence of the represented KL expression using ordinary dominated convergence and the residual atom formula.

`CostAxioms.kl_of_bounded` combines the two limits. This rules out an additional discontinuous cost component supported only on unbounded experiments.

### E. Uniform continuity

`rawMoment_oneAt` identifies each directed KL term with a raw first moment. Therefore `kl_diff_le_dN` gives, for every $N\geq1$,

$$
|D_{ik}(X)-D_{ik}(Y)|\leq d_N(X,Y).
$$

Writing $B=\sum_{i\ne k}\beta_{ik}$, `klCost_lipschitz` yields

$$
\boxed{|C(X)-C(Y)|\leq B\,d_N(X,Y).}
$$

`uniformFor_of_kl` takes $\delta=\varepsilon/(B+1)$, including the zero-cost case. `CostAxioms.uniform_one` completes the exported theorem.

## 5. Bridge to the paper's absolute-moment formulation

**This bridge is proved in prose.** The supplied Lean distance uses the raw moments explicitly requested by FE-001.

Let $L=\log(d\mu_i/d\mu_k)$. Mutual absolute continuity gives

$$
\begin{aligned}
D_{\mathrm{KL}}(\mu_i\Vert\mu_k)
&=\mathbb E_i L\\
&=\mathbb E_i|L|-2\mathbb E_i[(-L)_+]\\
&=\mathbb E_i|L|-2\mathbb E_k[e^L(-L)_+].
\end{aligned}
$$

The function $g(\ell)=e^\ell(-\ell)_+$ takes values in $[0,1/e]$, attaining its maximum at $\ell=-1$.

Let $\lambda_k^X,\lambda_k^Y$ be the conditional laws of the entire log vector under state $k$. Under the supremum-over-events normalization used by `totalVariation`, layer cake gives

$$
\begin{aligned}
\left|\int g(L_{ik})\,d(\lambda_k^X-\lambda_k^Y)\right|
&\leq\int_0^{1/e}
\left|\lambda_k^X(g>t)-\lambda_k^Y(g>t)\right|\,dt\\
&\leq \frac1e\operatorname{TV}(\lambda_k^X,\lambda_k^Y).
\end{aligned}
$$

Consequently,

$$
|D_{ik}(X)-D_{ik}(Y)|
\leq
\left|\mathbb E_i^X|L_{ik}|-\mathbb E_i^Y|L_{ik}|\right|
+\frac2e\operatorname{TV}(\lambda_k^X,\lambda_k^Y).
$$

If $d_N^{\mathrm{abs}}$ denotes the paper's absolute-moment version of the stated sum of maxima, then $2/e<1$ implies

$$
|D_{ik}(X)-D_{ik}(Y)|\leq d_N^{\mathrm{abs}}(X,Y)
\qquad(N\geq1).
$$

Applying the common representation already proved in Lean establishes

$$
\boxed{|C(X)-C(Y)|\leq B\,d_N^{\mathrm{abs}}(X,Y).}
$$

The conclusion therefore extends to the paper's absolute-moment convention. No general equivalence of the two moment distances is needed.

## 6. Integrity and limitations

I found no `sorry`, `admit`, custom axiom, shadowed economic definition, or circular representation hypothesis in the supplied source. Intermediate conditional reductions are discharged before `resolution`. The use of classical choice and noncomputable definitions is mathematically appropriate.

The distance may assign zero to different signal-space implementations. `UniformFor` handles those pairs correctly. The TV term is genuinely defined on conditional pushforward probability measures, so its real supremum is bounded and nonempty.

The reported independent Lean 4.36.0 replay with standard axioms is additional evidence. I have audited the supplied source and statements here, without independently rerunning that replay or retrieving the cited papers.

## 7. Attribution and disposition

The question should be attributed to Luciano Pomatto, Philipp Strack and Omer Tamuz, *The Cost of Information*, appendix discussion of Theorem 5. The bounded-experiment antecedent should be credited to Bordoli and Iijima (2025), Remark 1(i), Appendix B.3.3, [arXiv:2509.00229](https://arxiv.org/abs/2509.00229).

The manuscript should distinguish the formalized raw-moment theorem from the prose extensions concerning absolute moments, row-versus-matrix integrability, and posterior convex order.

**Final disposition — ACCEPT.** The supplied resolution covers the full stated economic domain and establishes the requested automatic uniform continuity without an additional regularity hypothesis.
