# Automatic continuity of information costs

**Previous solution for bounded experiments** · [Davide Bordoli and Ryota Iijima · Remark 1 and Appendix B.3.3](https://arxiv.org/html/2509.00229v1#A3.SS3.SSS3) · 29 August 2025

Bordoli and Iijima proved the characterization for any finite number of states when likelihood ratios are bounded. The extension here allows unbounded ratios and derives convergence of costs under truncation from the axioms themselves.


## 1. The question and the result

An information acquisition technology assigns a cost to each statistical experiment. Three natural restrictions on such a technology concern the value of information, the accumulation of independent observations, and the probability of acquiring information. Do these restrictions already determine enough of the structure of information costs to imply continuity?

The question is attributed to Luciano Pomatto, Philipp Strack and Omer Tamuz, *The Cost of Information*, in the appendix discussion of Theorem 5. An important antecedent for bounded experiments appears in Bordoli and Iijima (2025), Remark 1(i), Appendix B.3.3. The issue here is whether automatic continuity holds on the full experiment domain, including experiments with unbounded likelihood ratios.

The supplied proof establishes a stronger representation theorem.

**Theorem.** Let $I$ be a finite, nonempty state set. On the full experiment domain defined below, suppose that $C$ is finite, nonnegative, Blackwell monotone, additive under conditionally independent products, and linear under dilution. Then there exist coefficients $\beta_{ik}\geq 0$, indexed by ordered pairs of distinct states, such that every experiment $X$ satisfies

$$
\boxed{
C(X)=
\sum_{i\in I}\sum_{k\ne i}
\beta_{ik}D_{\mathrm{KL}}(\mu_i^X\Vert\mu_k^X).
}
\tag{1}
$$

Consequently, with $B=\sum_{i\ne k}\beta_{ik}$,

$$
\boxed{
|C(X)-C(Y)|\leq B\,d_N(X,Y)
\qquad\text{for every }N\geq1.
}
\tag{2}
$$

In particular, **$N=1$ always suffices**.

The coefficients in (1) may depend on the cost and the state set. A single coefficient matrix works simultaneously for every experiment on that state set. This quantifier order supplies a common Lipschitz constant.

The proof derives the representation in three stages. It first recovers a convex function describing the cost contribution of individual likelihood columns. Independent additivity forces this function to have logarithmic form. Two further arguments establish that the resulting formula determines costs on arbitrary signal spaces, first with bounded likelihoods and then without that restriction.

The central formal declarations are `FE001.CostAxioms.kl_representation` and `FE001.CostAxioms.all_positive_orders`. The exported declaration `resolution` supplies the witness $1$.

## 2. Economic primitives and the experiment domain

### Experiments

An experiment $X$ consists of a measurable signal space $(S,\mathcal S)$ and a probability measure $\mu_i$ on that space for each state $i\in I$. The decision maker observes the signal and subsequently chooses an action.

Assume mutual absolute continuity of the state-dependent laws. Define the log likelihood ratios

$$
L_{ik}(s)=\log\frac{d\mu_i}{d\mu_k}(s).
$$

Their values on common null sets are immaterial. Write $L(s)$ for the entire matrix of these quantities.

The domain requires every absolute mixed moment to be finite under every sampling state. In particular,

$$
\mathbb E_i\!\left[\prod_{k\in I}|L_{ik}|^{a_k}\right]<\infty
\qquad(a\in\mathbb N^I).
\tag{3}
$$

The formal structure `Experiment` imposes integrability of every matrix monomial. Lean's real-valued `Integrable` predicate requires finite absolute integral.

**Equivalence of moment formulations, proved here in prose.** Under sampling state $i$, the Radon–Nikodym chain rule gives

$$
L_{jk}=L_{ik}-L_{ij}
\qquad\mu_i\text{-almost surely}.
$$

Hence, for arbitrary nonnegative integer exponents $a_{jk}$,

$$
\prod_{j,k}|L_{jk}|^{a_{jk}}
\leq
\prod_{j,k}(|L_{ik}|+|L_{ij}|)^{a_{jk}}.
$$

Expanding the right side produces a finite sum of absolute row-$i$ monomials. Condition (3) therefore implies full-matrix integrability. The reverse implication follows by setting the exponents outside row $i$ equal to zero.

The latter implication is formalized in `integrable_row`. The likelihood identity underlying the former is supported by `Presentation.logRatio_eq`.

### The cost axioms

Write $X\otimes Y$ for the experiment reporting both observations, with conditional law $\mu_i^X\otimes\mu_i^Y$ in state $i$. Write $D_aX$ for the experiment that reveals $X$ with state-independent probability $a$ and otherwise reports a distinguished null signal.

The assumptions on $C:\mathcal E_I\to\mathbb R_+$ are

1. **Blackwell monotonicity.** If $X$ gives weakly greater optimal expected utility than $Y$ in every decision problem, then $C(X)\geq C(Y)$.
2. **Independent additivity.**
   $$
   C(X\otimes Y)=C(X)+C(Y).
   $$
3. **Linear dilution.**
   $$
   C(D_aX)=aC(X),\qquad 0\leq a\leq1.
   $$

Economically, the first condition respects the ability to make better decisions. The second makes repeated conditionally independent acquisition additive in resource expenditure. The third makes expenditure proportional to the probability of acquisition.

These assumptions constitute `CostAxioms`. Genuine implementations of the operations are constructed in `Experiment.independent`, `Experiment.tagged` and `dilute`. In particular, `integrable_sum_matrixMonomial` establishes closure of the moment domain under independent products, whose log likelihood ratios add.

### The requested distance

Let $\lambda_i^X$ denote the law of the entire log likelihood matrix under state $i$, and define

$$
m_{i,a}(X)=
\mathbb E_i^X\!\left[\prod_k (L_{ik}^X)^{a_k}\right].
$$

The task specifies the raw-moment distance

$$
\begin{aligned}
d_N(X,Y)
={}&\max_i\operatorname{TV}(\lambda_i^X,\lambda_i^Y)\\
&+\max_{\substack{i\in I\\a\in\{0,\ldots,N\}^I}}
|m_{i,a}(X)-m_{i,a}(Y)|.
\end{aligned}
\tag{4}
$$

Total variation uses the supremum-over-events convention. Each exponent is bounded separately by $N$.

The definitions `logLaw`, `rawMoment`, `totalVariation` and `dN` implement (4). The predicate `UniformFor` requires a single $\delta>0$ for each $\varepsilon>0$, chosen before either experiment.

## 3. Decision problems and the Blackwell order

A decision problem consists of a prior $\pi$ and a nonempty menu $A\subseteq\mathbb R^I$. An action $a$ pays $a_i$ in state $i$. An admissible rule $r$ selects an available action measurably and has integrable statewise payoffs. Its expected utility is

$$
\sum_i\pi_i\int r_i(s)\,d\mu_i(s).
$$

The declaration `Blackwell X Y` requires every real upper bound on attainable utility under $X$ to remain an upper bound under $Y$. This accommodates unattained optima and unbounded attainable utility.

Bounded menus suffice to test this order. Indeed, fix an admissible rule and an available fallback action. Replace the rule by that action whenever any payoff coordinate exceeds a growing bound in absolute value. The resulting rules belong to bounded submenus, converge pointwise to the original rule, and admit statewise integrable dominators. Dominated convergence transfers the payoff comparison.

This is proved in `PayoffBound.of_bounded_submenus` and `blackwell_iff_decisionValue`.

For a bounded problem $D=(\pi,A)$, choose a common dominating measure $\nu$ and positive densities

$$
x_i(s)=\frac{d\mu_i}{d\nu}(s).
$$

Such a presentation always exists, for example by choosing $\nu=\mu_j$ for a reference state $j$. Define the decision envelope

$$
H_D(x)=\sup_{a\in A}\sum_i\pi_i x_i a_i.
$$

It is convex and positively homogeneous. The optimal value and information gain are

$$
V_D(X)=\int H_D(x(s))\,d\nu(s),
\qquad
G_D(X)=V_D(X)-H_D(\mathbf1).
\tag{5}
$$

The integral formula follows by approximating the menu with a countable dense sequence, choosing measurable maximizers over finite prefixes, and applying dominated convergence. The relevant declarations are `BoundedProblem.exists_approximating_rules` and `Presentation.value`.

### Relation to posterior convex order

**The following interpretation is proved in prose.** Fix a full-support prior $\pi$, let $\bar\mu=\sum_i\pi_i\mu_i$, and define the posterior coordinates

$$
p_i(s)=\pi_i\frac{d\mu_i}{d\bar\mu}(s).
$$

When comparing two experiments, use the distribution of each posterior under its own prior-predictive measure $\bar\mu$. Both distributions have barycenter $\pi$, since $\int p_i\,d\bar\mu=\pi_i$ for every state.

A finite menu has value

$$
\mathbb E_{\bar\mu}\!\left[\max_{a\in A}p\cdot a\right].
$$

Finite maxima of affine functions are convex. Conversely, every continuous convex function on the compact probability simplex admits uniform approximation from below by finite maxima of affine minorants. This follows from separation of its epigraph and compactness. Affine functions on the simplex can be written as linear payoffs because posterior coordinates sum to one.

Other priors can be incorporated by rescaling payoff coordinates relative to the fixed full-support prior. The bounded-menu approximation and truncation arguments then extend the comparison to all admissible decision problems.

Thus Blackwell dominance is equivalent here to dominance in posterior convex order, and finite decision problems suffice to test it. The formal development proves the bounded-menu reduction and envelope representation. This posterior interpretation requires no regular conditional distribution on the original signal space.

## 4. From dilution to affinity

Consider an observed mixture $M=pP\oplus qQ$, where $p,q\geq0$, $p+q=1$, and the decision maker observes which experiment was selected. Branchwise optimization gives

$$
G_D(M)=pG_D(P)+qG_D(Q).
$$

We must establish the corresponding identity for costs.

Fix $0<t\leq1$ and independently reveal $P$ and $Q$ with probabilities $a=pt$ and $b=qt$. Let

$$
x=G_D(P),\quad y=G_D(Q),\quad z=G_D(P\otimes Q).
$$

The resulting information gain is

$$
abz+a(1-b)x+(1-a)by.
$$

Nonnegativity of gains and the option to ignore observations yield the Blackwell comparisons

$$
D_{t-t^2}M
\preceq_B D_aP\otimes D_bQ
\preceq_B D_tM\otimes D_{ab}(P\otimes Q).
$$

For the lower comparison, retain the single-revelation contributions and use $a,b\leq t$. For the upper comparison, the extra joint-observation branch can deliver at least $z$ when revealed.

Applying monotonicity, additivity and dilution gives

$$
(t-t^2)C(M)
\leq t[pC(P)+qC(Q)]
\leq tC(M)+t^2pqC(P\otimes Q).
$$

Divide by $t$. Since the quantities are finite and the inequalities hold for arbitrarily small positive $t$,

$$
\boxed{C(M)=pC(P)+qC(Q).}
\tag{6}
$$

Only inequalities between fixed real numbers enter this limiting argument. No continuity of $C$ has been invoked.

The formal chain runs through `independent_reveal_bounds`, `eq_of_dilution_bounds`, `cost_affine_of_decision_values` and `CostAxioms.affine`.

## 5. Pricing likelihood columns

A positive column $x\in\mathbb R_{++}^I$ describes the statewise densities associated with one signal. A finite family $(x^a)_a$ satisfying

$$
\sum_a x^a=t\mathbf1,\qquad t>0,
$$

defines a genuine finite experiment with signal probabilities $x_i^a/t$. Its decision value is $t^{-1}\sum_a H_D(x^a)$.

The proof constructs a scalar function $f$ assigning costs to columns. The difficulty is that an individual column need not itself constitute an experiment.

### A linear price on represented differences

Call a function $F$ of bounded decision problems *priced* at $c$ if there exist experiments $X,Y$ and $t>0$ satisfying

$$
F(D)=t[V_D(X)-V_D(Y)],
\qquad
c=t[C(X)-C(Y)].
$$

This is `HasPrice`.

Mixture affinity permits addition of represented differences by mixing their positive and negative sides with probabilities proportional to their scales. Interchanging the two experiments supplies negation. Blackwell monotonicity makes the resulting price order-preserving. In particular, equal represented functions have equal prices.

These properties are formalized by `HasPrice.add`, `HasPrice.le` and `HasPrice.unique`.

### Constructing the column function

Let $m=|I|$, choose the positive basis $u_i=\mathbf1+e_i$, and write

$$
x=\sum_i c_i(x)u_i,
\qquad
c_i(x)=x_i-\frac{\sum_kx_k}{m+1}.
$$

Consider the residual

$$
R_D(x)=H_D(x)-\sum_i c_i(x)H_D(u_i).
$$

To price it, choose $M>0$ exceeding every $c_i(x)$. The two column families

$$
\{x\}\cup\{(M-c_i(x))u_i\}_i,
\qquad
\{Mu_i\}_i
$$

are strictly positive and have the same state totals. Their normalized experiments therefore represent $R_D(x)$ as a scaled difference of decision values.

Fix a reference state $j$. Define $f(x)$ as the unique price of

$$
F_D(x)=R_D(x)-x_jR_D(\mathbf1).
$$

This normalization ensures $f(\mathbf1)=0$. Moreover, $F_D(x)$ equals $H_D(x)$ minus a linear function of $x$. The linear terms cancel in convexity comparisons, so order preservation gives convexity of $f$. Homogeneity of the envelopes similarly gives

$$
f(rx)=rf(x),\qquad r>0.
$$

For every finite experiment represented by weights $w_a\geq0$ and columns satisfying $\sum_aw_ax^a=\mathbf1$, the weights are masses of the dominating measure and need not sum to one. Summing the normalized profiles yields the information gain, which is priced at $C(X)$ by `HasPrice.experiment`. The same sum has price $\sum_aw_af(x^a)$ by price additivity and scaling. Uniqueness of prices now implies

$$
C(X)=\sum_a w_af(x^a).
\tag{7}
$$

The construction appears in `exists_baseProfile_price`, `CostAxioms.exists_column_integrand`, `PricesColumns.convexOn`, `PricesColumns.homogeneous` and `PricesColumns.finite_cost`.

## 6. Why independent additivity forces relative entropy

Write $xy$ for coordinatewise multiplication. Independent observations multiply density columns. Applying (7) to finite families with respective totals $s\mathbf1$ and $t\mathbf1$ gives

$$
\sum_{a,b}f(x^ay^b)
=
t\sum_af(x^a)+s\sum_bf(y^b).
\tag{8}
$$

The key algebraic observation is that a homogeneous function whose sum over every balanced family with total $t\mathbf1$ equals a fixed constant times $t$ must be linear. The two completing families from Section 5 prove this by subtraction. This is `linear_of_balanced_sums`.

For a fixed balanced family $(y^b)_b$, apply the observation to

$$
H(x)=\sum_b f(xy^b)-tf(x).
$$

Homogeneity of $f$ makes $H$ homogeneous, and (8) gives $\sum_a H(x^a)=s\sum_bf(y^b)$ for every balanced family with total $s\mathbf1$. Thus the balanced-sums observation makes $H$ linear. Since $u_i-\mathbf1=e_i$, its coefficient of $x_i$ is $H(u_i)-H(\mathbf1)$.

Define

$$
P_i(y)=f(u_i y)-f(y),\qquad
Q_x(y)=f(xy)-\sum_i x_iP_i(y).
$$

For the same balanced family, the first linearity identity and the definition of $H$ give

$$
\begin{aligned}
H(x)&=\sum_i x_i[H(u_i)-H(\mathbf1)],\\
\sum_bP_i(y^b)&=H(u_i)-H(\mathbf1)
+t[f(u_i)-f(\mathbf1)].
\end{aligned}
$$

Substituting these expressions in the sum of $Q_x$ over the family yields

$$
\begin{aligned}
\sum_b Q_x(y^b)
&=H(x)+tf(x)-\sum_i x_i\sum_bP_i(y^b)\\
&=t\left[f(x)-\sum_i x_i(f(u_i)-f(\mathbf1))\right].
\end{aligned}
$$

The bracket depends only on $x$. For fixed $x$, homogeneity of $f$ also makes $Q_x$ homogeneous in $y$. Its sums over every balanced family consequently satisfy the hypothesis of the same balanced-sums observation. Applying it to $Q_x$ shows that $Q_x(y)=y\cdot R(x)$ for a vector of coefficients $R(x)$, which gives

$$
f(xy)=\sum_i x_iP_i(y)+y\cdot R(x).
\tag{9}
$$

The declarations `PricesColumns.independent_sum`, `finite_defect_linear` and `product_formula` establish these steps.

Define $\Delta_i(x)=R(u_ix)-R(x)$. Subtracting two instances of (9) gives

$$
P_i(xy)=x_iP_i(y)+y\cdot\Delta_i(x).
\tag{10}
$$

Evaluate $P_i(xyz)$ using the two associative groupings. Equality for every positive $z$ implies

$$
\Delta_i(xy)_k
=x_i\Delta_i(y)_k+y_k\Delta_i(x)_k.
$$

The diagonal coordinate is especially useful. Dividing by $x_iy_i$ shows that

$$
h_i(x)=\frac{\Delta_i(x)_i}{x_i}
\quad\Longrightarrow\quad
h_i(xy)=h_i(x)+h_i(y).
\tag{11}
$$

To recover $P_i$ from $h_i$, use (10) for $P_i(u_ix)=P_i(xu_i)$ and for $P_i(x\mathbf1)$. Because $(u_i)_i=2$, the two identities give

$$
\begin{aligned}
2P_i(x)+x\cdot\Delta_i(u_i)&=x_iP_i(u_i)+\mathbf1\cdot\Delta_i(x)+\Delta_i(x)_i,\\
P_i(x)&=x_iP_i(\mathbf1)+\mathbf1\cdot\Delta_i(x).
\end{aligned}
$$

Eliminating the common dot product and using the definition of $h_i$ gives the explicit linear correction

$$
P_i(x)-x_ih_i(x)
=x_i[P_i(u_i)-P_i(\mathbf1)]-x\cdot\Delta_i(u_i).
$$

Substituting this identity into (9) with first argument $\mathbf1$ consequently gives

$$
f(x)=\sum_i x_i h_i(x)+b\cdot x,
\qquad
\sum_i b_i=0.
\tag{12}
$$

These identities correspond to `PricesColumns.logCharge_mul`, `rate_diagonal_eq`, `expanded` and `offset_sum`.

### Excluding pathological logarithms

For each coordinate $k$, let $A_k(r)$ equal $\mathbf1$ except for coordinate $k$, which equals $r>0$. Equation (11) makes

$$
t\longmapsto h_i(A_k(e^t))
$$

additive on $\mathbb R$.

Convexity of $f$ implies continuity along positive coordinate rays. Both $f(u_i x)$ and $f(x)$ are continuous when $x=A_k(e^t)$ varies along such a ray. Their difference $P_i(x)$, the explicit linear correction above, and the strictly positive denominator $x_i$ therefore give continuity of the displayed additive function at zero. Rational linearity and density then imply real linearity.

Factoring every positive column into its separate coordinate changes gives

$$
h_i(x)=\sum_k a_{ik}\log x_k.
$$

Homogeneity forces $h_i(r\mathbf1)=0$, hence $\sum_k a_{ik}=0$.

Finally, take positive $u,v$ with $u+v=2\mathbf1$. Midpoint convexity applied to $xu,xv$, together with (11)–(12), gives

$$
0\leq\sum_i x_i[u_ih_i(u)+v_ih_i(v)]
$$

for every positive $x$. Each bracket must therefore be nonnegative. For $i\ne k$, choose $u=A_k(1/2)$ and $v=A_k(3/2)$. The $i$-th bracket becomes

$$
a_{ik}\log(3/4)\geq0,
$$

so $a_{ik}\leq0$. Setting $\beta_{ik}=-a_{ik}$ off the diagonal yields

$$
f(x)=
\sum_{i\ne k}\beta_{ik}x_i\log(x_i/x_k)+b\cdot x.
\tag{13}
$$

See `PricesColumns.continuous_logCharge_axis`, `logCharge_eq_sum`, `slope_sum_zero`, `midpoint_charge_nonneg`, `klWeights_nonneg` and `column_formula`.

Write $D_{ik}(X)=D_{\mathrm{KL}}(\mu_i^X\Vert\mu_k^X)=\mathbb E_i^X L_{ik}^X$ for the directed KL divergence. Since every density coordinate integrates to one, the linear correction integrates to zero. Thus `PricesColumns.integral_formula` proves

$$
\int f(x(s))\,d\nu(s)=\sum_{i\ne k}\beta_{ik}D_{ik}(X).
\tag{14}
$$

It remains to establish that the left side actually equals $C(X)$ beyond finite experiments.

## 7. Extending the formula to bounded presentations

Suppose the columns lie almost surely in a compact box $K\subset\mathbb R_{++}^I$ containing $\mathbf1$. The lower coordinate bound implies that $\nu$ is finite.

Choose $d>0$ sufficiently small that the positive basis $v_i=e_i+d\mathbf1$ represents every $x\in K$ with strictly positive coordinates

$$
q_i(x)=x_i-\frac{d\sum_kx_k}{1+md}.
$$

For any function $g$, define its interpolation gap

$$
J_g(x)=\sum_iq_i(x)g(v_i)-g(x).
$$

For decision envelopes, linearity of action payoffs gives

$$
J_{H_D}(x)
=
\inf_{a\in A}
\sum_i q_i(x)
\left[H_D(v_i)-\sum_k\pi_k(v_i)_ka_k\right].
$$

Every bracket is nonnegative. Consequently, if $tq_i(x)\leq q_i(y)$ for every $i$, then

$$
tJ_{H_D}(x)\leq J_{H_D}(y)
$$

simultaneously for every bounded decision problem.

Fix $0<t<1$. Compactness gives a finite cover of $K$ on which these comparisons hold in both directions relative to the centers $z_l$. Partition the signal space measurably using this cover and let $w_l$ be the measure of each center's cell. In that cell, for every bounded decision problem,

$$
tJ_{H_D}(z_l)\leq J_{H_D}(x(s)),\qquad
tJ_{H_D}(x(s))\leq J_{H_D}(z_l).
$$

The price of the pointwise decision gap is $J_f(x)$. The price of the integrated decision gap is

$$
A=\sum_iq_i(\mathbf1)f(v_i)-C(X).
$$

Both statements follow by cancellation of the linear profile terms. Let

$$
J=\int J_f(x(s))\,d\nu(s),\qquad
S=\sum_lw_lJ_f(z_l).
$$

The scalar integrand is continuous and bounded on the compact box by (13). Compare the integrated decision gap with its finite approximation by integrating the two cellwise decision inequalities. The finite sum of decision gaps has price $S$ by price additivity and scaling, so price monotonicity gives

$$
tS\leq A,\qquad tA\leq S.
$$

In a separate argument, apply price monotonicity directly to the two decision inequalities at each point of the signal space to obtain

$$
tJ_f(z_l)\leq J_f(x(s)),\qquad
tJ_f(x(s))\leq J_f(z_l).
$$

Ordinary scalar integration gives

$$
tS\leq J,\qquad tJ\leq S.
$$

Combining the two pairs of inequalities proves

$$
t^2A\leq J,\qquad t^2J\leq A.
$$

Letting $t\uparrow1$ yields $A=J$. Since the interpolation coordinates are linear and $\int x\,d\nu=\mathbf1$, cancellation gives

$$
C(X)=\int f(x(s))\,d\nu(s).
$$

This argument avoids assuming countable mixture affinity. Its essential feature is a finite approximation that works simultaneously for all decision problems.

The formal declarations are `interpolationGap_le`, `HasPrice.integral_bounds`, `PricesColumns.integral_on_compact` and `PricesColumns.bounded_integral`.

## 8. The full domain and the control of unbounded signals

This is the decisive extension.

Fix an arbitrary experiment $X$ and reference state $j$. Define

$$
w(s)=c\sum_kL_{kj}(s)^2,
$$

choosing $c>0$ so that $\mathbb E_iw<1$ for every state. Such a common scaling exists because the state set is finite and second moments are finite.

Construct an auxiliary experiment $W$ with retained measure $w\,d\mu_i$ and a separate pooled atom of mass

$$
r_i=1-\mathbb E_iw>0.
$$

The weight $w$ may exceed one pointwise. It defines a change of measure. Its statewise integral ensures that the augmented measure is a probability law. Wherever the common weight $w$ is positive on the retained branch, it cancels in each likelihood ratio. The original mutual absolute continuity therefore extends to that branch, and all residual masses are positive, so the auxiliary laws are mutually absolutely continuous. Multiplication by $w$ only raises exponents in finitely many log monomials, so all required moments remain finite.

For $n\geq1$, construct $A_n$ using the weight

$$
a_n(s)=\frac12\mathbf1_{\{w(s)\leq n\}}
$$

and pool the remaining probability at a new atom. On the retained branch, every reference log coordinate is bounded by $\sqrt{n/c}$. The residual masses lie between $1/2$ and $1$. Thus every $A_n$ has a bounded presentation.

### A common bound on decision losses

For an available action $a$, write

$$
\ell_a(x)=H_D(x)-\sum_i\pi_ix_ia_i\geq0.
$$

For any retention weight $v$, with residual vector $r^v$, the associated experiment $X_v$ satisfies

$$
V_D(X_v)-\sum_i\pi_i a_i
=
\int v(s)\ell_a(x(s))\,d\nu(s)+\ell_a(r^v).
\tag{15}
$$

The residual term is nonnegative. Pointwise,

$$
\frac n2\leq w(s)+na_n(s).
$$

Multiply by $\ell_a(x(s))$, integrate, and apply (15) to $W$ and $A_n$. Write $s_a=\sum_i\pi_ia_i$ for the expected payoff from a constant action. The inequality becomes

$$
\frac n2(V_D(X)-s_a)\leq V_D(W)-s_a+n(V_D(A_n)-s_a).
$$

Rearrange first to isolate the common action payoff on one side,

$$
(1+n/2)s_a\leq V_D(W)+nV_D(A_n)-\frac n2 V_D(X).
$$

Since the coefficient of $s_a$ is positive and the right side is independent of $a$, take the supremum over the available actions, using $\sup_{a\in A}s_a=H_D(\mathbf1)$. Substitution of (5) then yields

$$
n\left[\frac12G_D(X)-G_D(A_n)\right]\leq G_D(W).
$$

This calculation also covers an unattained uninformed optimum.

Moreover, $A_n$ can be obtained from the half-diluted experiment by pooling signals, so its gain cannot exceed half the original gain.

Mixture affinity and monotonicity transfer such inequalities to costs. In general, if

$$
r[G_D(U)-G_D(V)]\leq G_D(W)
$$

for all bounded problems and $r\geq0$, compare the observed mixture of $W,V$ with weights $1/(1+r),r/(1+r)$ to the corresponding dilution of $U$. This gives $r[C(U)-C(V)]\leq C(W)$.

We obtain the quantitative estimate

$$
\boxed{
0\leq\frac12C(X)-C(A_n)\leq\frac{C(W)}n.
}
\tag{16}
$$

The same auxiliary experiment controls every truncation. Finiteness of $C(W)$ forces convergence.

The formal argument uses `exists_magnitude_retention`, `exists_bounded_truncations`, `Retention.pooled_loss`, `Retention.gain_le_half`, `Retention.gain_gap_le`, `CostAxioms.scaled_gap` and `Retention.tendsto_cost`.

### Identifying the limit

Write $r_i^n=1-\mathbb E_i a_n$. Direct calculation gives

$$
D_{ik}(A_n)=
\mathbb E_i[a_nL_{ik}]
+r_i^n\log(r_i^n/r_k^n).
$$

Dominated convergence and $r_i^n\to1/2$ imply

$$
D_{ik}(A_n)\longrightarrow\tfrac12D_{ik}(X).
$$

Each $A_n$ already satisfies the bounded representation with the same coefficients. Combining its KL limit with (16) proves (1) for $X$.

These final steps are `Retention.kl_pooled`, `Retention.tendsto_klCost` and `CostAxioms.kl_of_bounded`.

## 9. Uniform continuity and the paper's moment convention

### Raw moments — formalized

The first raw moment selected by the multi-index $e_k$ is exactly

$$
m_{i,e_k}(X)=\mathbb E_iL_{ik}=D_{ik}(X).
$$

For every $N\geq1$, it follows that

$$
|D_{ik}(X)-D_{ik}(Y)|\leq d_N(X,Y).
$$

Summing with the common nonnegative coefficients proves (2). Given $\varepsilon>0$, choose

$$
\delta=\frac{\varepsilon}{B+1}.
$$

This also covers $B=0$. The proof appears in `rawMoment_oneAt`, `kl_diff_le_dN`, `klCost_lipschitz`, `uniformFor_of_kl` and `CostAxioms.uniform_one`.

### Absolute moments

Axiom 4 on page 8 of *The Cost of Information* uses absolute mixed moments. Let $d_N^{\mathrm{abs}}$ denote the corresponding version of (4).

For $L=L_{ik}$, change of measure gives

$$
\begin{aligned}
D_{ik}(X)
&=\mathbb E_i|L|-2\mathbb E_i[(-L)_+]\\
&=\mathbb E_i|L|-2\mathbb E_k[e^L(-L)_+].
\end{aligned}
$$

The function $g(\ell)=e^\ell(-\ell)_+$ takes values in $[0,1/e]$. Its maximum occurs at $\ell=-1$. By the layer-cake identity,

$$
\begin{aligned}
\left|\int g(L_{ik})\,d(\lambda_k^X-\lambda_k^Y)\right|
&\leq\int_0^{1/e}
|\lambda_k^X(g>t)-\lambda_k^Y(g>t)|\,dt\\
&\leq e^{-1}\operatorname{TV}(\lambda_k^X,\lambda_k^Y).
\end{aligned}
$$

Consequently,

$$
\begin{aligned}
|D_{ik}(X)-D_{ik}(Y)|
\leq{}&
\left|\mathbb E_i^X|L_{ik}^X|
-\mathbb E_i^Y|L_{ik}^Y|\right|\\
&+\frac2e\operatorname{TV}(\lambda_k^X,\lambda_k^Y).
\end{aligned}
$$

Since $2/e<1$, the separate maxima in the distance give

$$
\boxed{|C(X)-C(Y)|\leq B\,d_N^{\mathrm{abs}}(X,Y)}
\qquad(N\geq1).
$$

Thus the common KL representation establishes automatic continuity under the paper's convention as well. A separate Lean supplement, `Paper.lean`, formalizes the absolute-moment distance and the change-of-measure argument with the weaker bound $0\leq g\leq 1$. The declarations `kl_diff_paper`, `klCost_paper_bound` and `paperUniform_of_kl` establish a global Lipschitz bound of $3B$ for every positive order, and `FE001.paper_resolution` supplies order one.

## 10. Example and economic interpretation

Consider two states with conditional signal laws

$$
\mu_1=\mathcal N(\theta,1),\qquad
\mu_2=\mathcal N(0,1).
$$

The log likelihood ratio is

$$
L_{12}(s)=\theta s-\frac{\theta^2}{2}.
$$

For $\theta\ne0$, likelihood ratios are unbounded, while every absolute mixed log moment is finite. Both directed KL divergences equal $\theta^2/2$. The theorem therefore implies

$$
C(X_\theta)=
(\beta_{12}+\beta_{21})\frac{\theta^2}{2}.
$$

Independent repetitions multiply the cost by the number of observations. Revealing the experiment with probability $a$ multiplies it by $a$.

This example also illustrates the role of moment control. Reveal $X_{\sqrt{2n}}$ with probability $1/n$. Its conditional log-vector laws approach those of the null experiment in total variation, with distance at most $1/n$. Nevertheless, each directed KL divergence remains equal to one. For a nonzero represented cost, the cost remains strictly positive. Total variation alone would therefore be insufficient.

## 11. Scope, attribution and limitations

The result covers arbitrary measurable signal spaces and unbounded likelihood ratios subject to mutual absolute continuity and the stipulated all-orders moment condition. It assumes no common moment bound across experiments. The proof uses the full domain essentially when constructing the auxiliary weighted experiment.

A singleton state set is included and forces zero cost. The empty state set is excluded because probability priors and the maxima defining the distance require a nonempty state set under the conventions used here. The argument establishes no corresponding theorem for infinite state spaces, singular conditional laws, or a domain imposing only finitely many moment conditions.

The distance can assign zero to different implementations of the same information. The uniform estimate respects this identification.

The supplied Lean development formalizes the raw-moment result, including the common KL representation and both extensions beyond finite experiments. The row-to-matrix moment implication and posterior convex-order interpretation are supplied here in prose. The separate Lean supplement establishes the absolute-moment result with the constant described in Section 9. The source materials report a separate offline replay under Lean 4.36.0 with standard axioms only. This exposition relies on the supplied development and that report, without claiming an independent replay.

**References**

- Luciano Pomatto, Philipp Strack and Omer Tamuz, [*The Cost of Information*](https://www.its.caltech.edu/~lpomatto/cost_of_information.pdf#page=64), particularly Axiom 4 and the appendix discussion of Theorem 5.
- Bordoli and Iijima (2025), [arXiv:2509.00229](https://arxiv.org/abs/2509.00229), Remark 1(i), Appendix B.3.3, for the bounded-experiment antecedent.

The economic conclusion is that the three acquisition axioms already restrict finite information costs to common nonnegative combinations of directed relative entropies. On the stated full domain, uniform continuity follows from this restriction, with the first moment order sufficient throughout.

## Which distance does the proof use?

The [2018 draft](https://arxiv.org/pdf/1812.04211v1#page=25) poses the conjecture. [Section 2 of the later paper](https://arxiv.org/pdf/1812.04211v4#page=8) puts an absolute value **inside** each moment integral. The benchmark takes the signed moment before comparing experiments. The distinction matters because opposite signs can cancel.

[Solution.lean](https://github.com/synth-laboratories/econ/blob/main/solutions/FE1/v1/lean/Solution.lean) proves the common weighted KL representation and the signed-moment theorem. A separate [Paper.lean](https://github.com/synth-laboratories/econ/blob/main/solutions/FE1/v1/lean/Paper.lean) imports that result and proves the absolute-moment theorem, `FE001.paper_resolution`. Both use order one.

To see why the paper's metric suffices, write $L=\log(d\mu_i/d\mu_k)$ and change the sampling state in the negative part.

$$
D(\mu_i\Vert\mu_k)
= \mathbb{E}_i |L| - 2\mathbb{E}_k[e^L\max(-L,0)].
$$

The first term is an absolute first moment. The second expectation involves a function between zero and $1/e$. Its change is bounded by $1/e$ times the total variation distance between the log-vector laws in state $k$. Integrating the probabilities of the function's upper level sets gives this bound. The formal proof uses the looser upper bound one. Each directed divergence therefore changes by at most three times the paper's distance. Summing with the fixed nonnegative weights gives a global Lipschitz bound.
