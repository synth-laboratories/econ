**Automated scope review**

Harbor compiled the final Lean proof. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review is pending.

**ACCEPT.** The resolution establishes a genuine counterexample to revenue optimality under the stipulated interpretation, including the stronger comparison against every report-independent allocation.

### 1. Economic assumptions

`uniform_primitives` verifies the required assumptions in an iid symmetric two-bidder environment. The common value is

$$
v(x,y)=9(x+y-xy)+\max(x,y).
$$

It is continuous, piecewise continuously differentiable, coordinatewise increasing, and bounded between zero and ten on the signal domain.

Crucially, `rent_gap` establishes that for $x>y$,

$$
(1-x)\partial_x v-(1-y)\partial_y v=1-x\geq 0.
$$

Thus `increasing_rents` verifies the information-rent condition directly. The construction satisfies it strictly whenever $y<x<1$.

### 2. Mechanism and incentive compatibility

The mechanism uses three report classes with allocation matrix

$$
Q=
\begin{pmatrix}
1/2&3/5&0\\
2/5&1/2&1\\
1&0&1/2
\end{pmatrix}.
$$

`allocation_feasible` guarantees nonnegative probabilities summing to one at every profile. The good is always allocated.

The incentive argument is substantive:

- `integral_band` and `row_gross` connect the algebraic payoff expressions to actual expected utilities.
- `gap_mid_low` establishes the incentive crossing at $1/3$.
- `gap_high_mid` establishes the second crossing at $2/3$.
- `best_tier` compares all three possible report classes for every true type, including both cutoff types.
- `alloc_bic`, `alloc_ir`, and `alloc_interim_integrable` establish the required incentive, participation, and integrability conditions.

The revenue calculation in `three_class_revenue` gives

$$
R=\frac{451}{90}=5+\frac1{90}>5.
$$

### 3. Benchmark and quantifier coverage

`mean_value` establishes

$$
\mathbb E[v(x,Y)]=5+\frac92x+\frac12x^2.
$$

Consequently, a constant allocation share $c$ supports a maximum report-independent payment of $5c$.

`uniform_benchmark` verifies that uniform allocation attains total revenue $5$, with payments $5/2$ per bidder, equivalently a winner price of $5$.

The stronger comparison is also established:

- `independent_is_fixed` shows that own-report-independent allocations must have constant shares in this two-bidder environment.
- `fixed_upper` bounds revenue even with arbitrary jointly integrable transfers satisfying BIC and interim IR.
- `flat_pair_attains` establishes attainability of that bound.
- `independent_bound` covers asymmetric constant shares and asymmetric payment rules.

The counterexample therefore beats every report-independent allocation with its best feasible payments. Since the original optimality proposition is universal over $N\geq2$, the $N=2$ instance suffices to disprove it.

### 4. Formalization integrity

`Admissible` has a minor modeling weakness because Lean's integral is totalized even for nonintegrable functions. However, the exhibited mechanism separately satisfies `FiniteInterim` and measurability. Furthermore, `fixed_upper` handles potentially exceptional payment sections using almost-everywhere integrability. This weakness does not invalidate the counterexample or benchmark bound.

The supplied source contains no explicit proof gaps or custom axiom declarations. Independent compilation and the output of `#print axioms resolution` remain unverified.

### 5. Relation to inclusive posted pricing

The counterexample is symmetric and therefore establishes a result independently of bidder asymmetry.

The exhibited mechanism uses report-dependent rationing and unconditional fees. `no_single_winner_price` proves that implementing its allocation through a common winner price would require simultaneously

$$
p\leq\frac{155}{16},
\qquad
p\geq\frac{89}{8},
$$

which is impossible.

The exact paper-specific definition of inclusive posted pricing remains unverified offline. The resolution conclusively answers the stipulated economic question. Its relationship to the full hypotheses and mechanism classes of Bergemann, Brooks and Morris's Theorem 2 remains conditional on checking the original paper. [Source](https://doi.org/10.3982/TE3797)