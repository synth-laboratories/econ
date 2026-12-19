# Polynomial menus for nearly optimal selling

## 1. The economic question

A monopolist has $n$ heterogeneous goods and faces a single buyer. The buyer privately observes a vector of nonnegative values
$$
V=(V_1,\ldots,V_n)\sim\mu.
$$
The seller knows the joint distribution. Values are mutually independent, although their marginal distributions may differ arbitrarily.

The buyer is additive and risk-neutral. An offer consists of an allocation vector $x\in[0,1]^n$ and a payment $p\geq0$. Coordinate $x_i$ is the probability that the buyer receives good $i$. Expected utility at type $v$ is
$$
u(v;x,p)=\sum_{i=1}^n v_ix_i-p.
$$
Additivity and risk neutrality make marginal allocation probabilities sufficient to describe preferences over lotteries.

A menu $M$ is a collection of feasible offers containing the outside option $(0,0)$. The buyer selects one utility-maximizing offer. Among utility maximizers, she selects one with the largest payment. Any remaining indifference is immaterial for revenue.

An unrestricted menu need not admit such a choice. For example, with one good, consider
$$
M=\{(x,x):0\leq x<1\}.
$$
At $v=1$, every offer maximizes utility, but there is no maximizing offer with the largest payment.

Accordingly, call a menu **implementable** if it admits a selection satisfying the prescribed choice rule at every nonnegative type, with a measurable payment function. The allocation selected among remaining ties need not be measurable. Every finite menu is implementable.

For an implementable menu, write $p_M(v)$ for the resulting payment at a nonnegative type $v$. This payment is independent of the selection among remaining ties. Define
$$
\operatorname{Rev}_\mu(M)=\mathbb E_\mu[p_M(V)],
\qquad
\operatorname{OPT}(\mu)=
\sup_{M\text{ implementable}}\operatorname{Rev}_\mu(M).
$$

Expectations of nonnegative payments are understood as extended nonnegative integrals.

The economic question is whether, for every fixed approximation tolerance, **polynomially many menu entries suffice to obtain nearly optimal revenue**.

This question is substantive even for familiar mechanisms. Selling goods separately at posted prices permits the buyer to purchase arbitrary subsets. Expressing that mechanism as a menu from which exactly one option is selected can require $2^n$ entries.

### Theorem

For every fixed $\varepsilon\in(0,1)$, there exist natural numbers $C=C(\varepsilon)$ and $d=d(\varepsilon)$ such that, for every $n\geq1$ and every probability distribution $\mu$ with mutually independent, almost surely nonnegative coordinates satisfying
$$
0<\operatorname{OPT}(\mu)<\infty,
$$
there exists a finite implementable menu $S$ with
$$
\boxed{
|S|\leq Cn^d,
\qquad
\operatorname{Rev}_\mu(S)\geq
(1-\varepsilon)\operatorname{OPT}(\mu).
}
$$

The outside option counts toward the cardinality bound. The menu may depend on the distributions. The coefficient and exponent must be independent of them and of $n$.

This is the affirmative conclusion stated in `FE171.resolution`, whose proposition is `PolynomialMenus`. The economic primitives appear in `Values`, `Offer`, `Feasible`, `utility`, `IsMenu`, `Best`, `Implements`, `revenue`, and `opt`.

The argument below reconstructs the supplied Lean proof. Its formal verification status is discussed in Section 10.

## 2. Why compression might be possible

The proof separates two sources of complexity.

First, a distribution with unbounded support can generate substantial revenue from extremely unlikely realizations. A seller cannot generally discard these realizations, even when their probability is negligible.

Second, even bounded independent distributions can generate exponentially many economically distinct buyer types. A finite approximation of the type distribution alone does little to control menu size.

The proof handles the first difficulty by reserving the revenue obtainable from unusually valuable individual goods. It handles the second by constructing averaged offers indexed by sparse patterns of relatively large values.

The crucial insight is that one can preserve the economic contribution of numerous small values without specifying their entire realization in the menu. The construction groups goods according to their marginal distributions and averages allocations using weights derived from their small values. Within a group, the averaged allocation reproduces an expected allocation-weighted contribution to utility.

An approximate incentive argument then establishes that the resulting offers compete correctly against one another, up to an error controlled uniformly across all competing offers. A price discount converts that utility comparison into a guarantee on actual revenue.

Independence serves several distinct purposes. It controls interactions among unusually valuable goods, permits the replacement of individual coordinates by fresh draws, and bounds the fluctuations of the weights used to average allocations.

Two separate finite sequences of valuation thresholds ensure that all approximation parameters can be chosen uniformly. The first sequence identifies a band carrying little revenue. The second identifies a band carrying little expected value after the problem has been bounded.

The proof proceeds in four stages.

1. Establish equality of the unrestricted and finite-menu revenue suprema.
2. Reduce the unbounded problem to compression under a bounded independent law, preserving the allocation capacity needed to recover tail revenue.
3. Reduce bounded independent laws to finite product distributions.
4. Compress finite product distributions by grouping goods, relocating large values in an auxiliary experiment, and constructing averaged offers.

The last stage contains the main approximation argument.

## 3. The unrestricted benchmark

The formal benchmark requires maximizing choices throughout the nonnegative orthant and a measurable payment function. The outside option establishes individual rationality. A type can always select the outcome assigned to another type, establishing incentive compatibility.

These observations are formalized in `Implements.individually_rational` and `Implements.truthful`. The declaration `Best.payment_eq` establishes uniqueness of the maximizing payment.

For finite menus, existence follows by maximizing utility and then maximizing payment over the utility maximizers. The region on which a particular offer satisfies both requirements is Borel measurable. Indeed, comparing an offer $a$ with another offer $b$ requires
$$
u(v;b)\leq u(v;a)
$$
when $p_b\leq p_a$, and
$$
u(v;b)<u(v;a)
$$
when $p_b>p_a$.

Each comparison defines a Borel set by continuity of utility. A finite intersection gives the seller-favorable maximizing region of $a$.

Consequently, finite menus admit measurable payments. One can also choose a fully measurable selector by resolving the remaining ties according to a fixed ordering of the finite menu. The relevant declarations include `finite_best`, `measurable_best_region`, `measurable_payment_of_best`, `finite_implementation`, and `finite_measurable_best`.

### Equality of the revenue benchmarks

A preliminary issue is whether starting from a finite menu already sacrifices some unrestricted revenue. The proof establishes equality of three suprema,
$$
\operatorname{OPT}
=\operatorname{OPT}_{\mathrm{direct}}
=\operatorname{OPT}_{\mathrm{finite}}.
$$

The direct benchmark permits any feasible, truthful, individually rational direct mechanism with measurable payments. Its prescribed truthful outcome can be indifferent to a more expensive alternative.

The finite benchmark restricts the original menu problem to finite menus, without imposing a cardinality bound.

The immediate inequalities are
$$
\operatorname{OPT}_{\mathrm{finite}}
\leq\operatorname{OPT}
\leq\operatorname{OPT}_{\mathrm{direct}}.
$$

For the reverse inequality, consider a truthful direct mechanism $f$. Include all its outcomes at nonnegative reports and the outside option in a menu. Apply a proportional price discount $\gamma\in(0,1)$. An offer $a=(x,p)$ becomes
$$
a^\gamma=(x,(1-\gamma)p),
$$
so
$$
u(v;a^\gamma)=u(v;a)+\gamma p.
$$

The discount creates an additional utility advantage for more expensive offers.

Take an increasing sequence of finite subsets exhausting a countable dense subset of the discounted menu, always including zero. Such a sequence exists because the offer space is finite-dimensional and second countable. Continuity of utility in the offer implies that, at every fixed type, the maximizing utilities of the finite menus approach the supremum over the discounted menu.

A single sequence suffices simultaneously for all types.

Fix a nonnegative type $v$ and its original prescribed payment $p$. Every original alternative has utility at most $u(v;f(v))$. This follows from truthfulness for reported outcomes and individual rationality for the outside option.

For any
$$
0<r<(1-\gamma)p,
$$
a discounted alternative costing at most $r$ has utility at most
$$
u(v;f(v))+\gamma\frac{r}{1-\gamma}
<
u(v;f(v))+\gamma p
=
u(v;f(v)^\gamma).
$$

The finite-menu maximizing utilities eventually exceed this lower threshold. Their maximizing payments $p_k(v)$ must therefore eventually exceed $r$. It follows that
$$
\liminf_k p_k(v)\geq(1-\gamma)p.
$$

When $p=0$, the same inequality follows directly from nonnegativity.

Fatou's lemma gives
$$
(1-\gamma)\mathbb E[p]
\leq \liminf_k\mathbb E[p_k]
\leq\operatorname{OPT}_{\mathrm{finite}}.
$$
Letting $\gamma\downarrow0$ establishes the desired direction, including when the original expected payment is infinite.

This argument requires neither independence nor a finite first moment of total welfare.

The relevant declarations are `IsMenu.finite_exhaustion`, `TruthfulIR.discounted_revenue_le_finiteOpt`, `TruthfulIR.revenue_le_finiteOpt`, `directOpt_eq_opt`, and `opt_eq_finiteOpt`. In particular, `exists_near_optimal_finite` supplies a finite starting menu of unrestricted cardinality.

## 4. Removing unbounded values without losing their revenue

Positive changes of monetary units preserve choice comparisons and scale revenue proportionally. Scaling both values and payments by $r>0$ multiplies every utility by $r$, preserves the payment tie rule, and multiplies expected revenue and the optimal revenue supremum by $r$.

By `scale_opt` and `normalize_problem`, assume henceforth that
$$
\operatorname{OPT}=1.
$$

Set
$$
\tau=\frac{\varepsilon}{10},
$$
and choose a finite starting menu $M_\star$ earning at least $1-\tau$.

### Posted-price bounds

For a threshold $H>0$, define
$$
r_i(H)=\sup_{s\geq H}s\Pr(V_i\geq s).
$$

Selling the goods separately at arbitrary nonnegative prices is truthful and individually rational. For any price vector $s\geq0$, its expected revenue satisfies
$$
\sum_i s_i\Pr(V_i\geq s_i)\leq1.
$$

Approximating the marginal price suprema simultaneously gives
$$
\sum_i r_i(H)\leq1.
$$
In particular,
$$
\sum_i\Pr(V_i\geq H)\leq \frac1H.
$$

Similarly, offering the grand bundle at price $D>0$ gives
$$
\Pr\left(\sum_iV_i\geq D\right)\leq\frac1D.
$$

Writing
$$
V_{-i}^{\mathrm{tot}}=\sum_{j\ne i}V_j,
$$
we also obtain
$$
\Pr(V_{-i}^{\mathrm{tot}}\geq D)\leq\frac1D.
$$

These are `sum_tailRevenue_le_opt`, `threshold_count_bound`, `bundle_price_bound`, and `others_high_bound`.

The weak inequalities in the purchase events include atoms at the posted prices. None of the posted-price bounds in this subsection requires independence.

### Controlling capped welfare

Define
$$
m(L)=\sum_i\mathbb E[\min(V_i,L)].
$$

Independence converts the bundle-price bound into a dimension-independent bound on $m(L)$. Credit coordinate $i$'s capped value only when the other goods have total value below $2$. That event has probability at least $1/2$ and is independent of $V_i$.

Consequently,
$$
\begin{aligned}
\frac12m(L)
&\leq
\sum_i\mathbb E\left[
\min(V_i,L)
\mathbf1_{\{V_{-i}^{\mathrm{tot}}<2\}}
\right].
\end{aligned}
$$

Whenever any coordinate receives credit, the entire capped sum is at most $L+2$. If no coordinate receives credit, the credited sum is zero. Thus
$$
m(L)\leq2(L+2).
$$

A second application of the posted-price inequality improves this estimate. For $a\geq1$,
$$
\min(V_i,a^2)
\leq\min(V_i,a)+a^2\mathbf1_{\{V_i\geq a\}}.
$$
Summing expectations gives
$$
m(a^2)
\leq2(a+2)+a^2\sum_i\Pr(V_i\geq a)
\leq3a+4.
$$

In particular,
$$
\frac{m(L)}L\leq\frac3{\sqrt L}+\frac4L
$$
for $L\geq1$. The right-hand side tends uniformly to zero.

These bounds are proved in `clippedMean_linear` and `clippedMean_square`.

### Choosing a revenue band

For any implementable menu $M$, define its core revenue at cutoff $L$ by
$$
\operatorname{Core}_M(L)
=
\mathbb E\left[
p_M(V)\mathbf1_{\{\max_iV_i<L\}}
\right].
$$

Let
$$
F(L)=\operatorname{Core}_{M_\star}(L).
$$
This function is nondecreasing and bounded by one.

Choose a finite chain of sufficiently separated thresholds, with more than $1/\tau$ consecutive bands. Some pair $L<H$ must satisfy
$$
F(H)-F(L)\leq\tau,
$$
since otherwise the cumulative increase would exceed one.

The chain can be chosen before observing the distribution or dimension. The proof requires both $L$ and $H$ to satisfy
$$
\sqrt L,\sqrt H\geq1,
\qquad
\tau\sqrt L,\tau\sqrt H\geq17,
$$
and imposes the additional separation conditions
$$
L<(1-\tau)\tau H,\qquad
\tau^3H\geq1,\qquad
2L\leq\sqrt H.
$$

There is no upper restriction on the next threshold in the chain, so all these conditions can be met.

The lower-cutoff conditions imply
$$
\frac{m(L)}L\leq\tau.
$$

See `GoodCut`, `TailBand`, `GoodCut.clipped_loss`, and `finite_tail_bands`.

### Reserving allocation capacity

Delete every starting offer priced above
$$
B=2L.
$$
Call the surviving menu $M_c$, and define
$$
c_i=\max\{x_i:(x,p)\in M_c\}.
$$

The outside option survives, and every $c_i$ belongs to $[0,1]$. For each coordinate $i$, some surviving offer attains $c_i$, although different coordinates may have different maximizing offers.

Individual rationality and feasibility imply
$$
p_M(v)\leq\sum_i v_i
$$
for every nonnegative type and every implementable menu.

On the event $\max_iV_i<L$, an original payment above $2L$ therefore implies
$$
V_{-i}^{\mathrm{tot}}\geq L
$$
for every coordinate $i$.

If the original selected offer survives deletion, it remains a seller-favorable maximizer in the smaller menu. Otherwise, on the core, its payment is bounded by the sum of the capped values of coordinates whose other goods have total value at least $L$.

The expected loss is consequently bounded by
$$
\begin{aligned}
&\sum_i\mathbb E\left[
\min(V_i,L)
\mathbf1_{\{V_{-i}^{\mathrm{tot}}\geq L\}}
\right]\\
&\qquad=
\sum_i\mathbb E[\min(V_i,L)]
\Pr(V_{-i}^{\mathrm{tot}}\geq L)\\
&\qquad\leq \frac{m(L)}L
\leq\tau.
\end{aligned}
$$

Thus
$$
\operatorname{Core}_{M_\star}(L)
\leq\operatorname{Core}_{M_c}(L)+\tau.
$$

Independence justifies the factorization. This is `cheap_deletion_bound`.

The quantities $c_i$ also determine how much additional revenue can be obtained from a very large realization of good $i$. A cheap offer already provides allocation probability $c_i$ on that good. The remaining allocation capacity is $1-c_i$.

### A one-dimensional residual payment bound

Fix a coordinate $i$ and nonnegative values $w_j$ for every other good. For an offer $a=(x,p)$, define its effective price on this slice by
$$
q(a)=p-\sum_{j\ne i}w_jx_j.
$$

At value $v_i=t$, the buyer's utility becomes
$$
tx_i-q(a).
$$

Let $x_i(t)$ and $q(t)$ denote the allocation on coordinate $i$ and the effective price of the selected starting offer.

A surviving cheap offer guarantees utility at least
$$
tc_i-B.
$$
The selected offer therefore satisfies
$$
q(t)-B\leq t(x_i(t)-c_i).
$$

Define the residual allocation and payment by
$$
y(t)=x_i(t)-c_i,
\qquad
\pi(t)=q(t)-B.
$$

The residual allocation can be negative. The proof uses it only on types with $t\geq H$ and strictly positive residual payment. For those types,
$$
0<\pi(t)\leq ty(t),
\qquad
0<y(t)\leq1-c_i.
$$

Moreover, incentive compatibility on the slice gives
$$
\pi(t)-\pi(s)
\leq t\bigl(y(t)-y(s)\bigr).
$$

The relevant one-dimensional principle is that a payment rule with finitely many distinct positive payments, satisfying these conditions on positive payers, has expected positive payment bounded by its allocation cap times the appropriate posted-price revenue benchmark.

To prove the principle, suppose generally that the allocation cap is $b\geq0$, and that the positive payments take only finitely many distinct values. Ignore nonpositive payments and values below $H$.

If there are no positive payers, the result is immediate. Otherwise, let $p_0$ be the lowest strictly positive realized payment, and let $x_0$ be an allocation associated with that payment at some value $t_0$. Individual rationality gives $x_0>0$.

Every positive payer with allocation $x\leq x_0$ satisfies
$$
p_0\leq p\leq tx\leq tx_0.
$$

For a positive payer with $x>x_0$, the two incentive inequalities imply
$$
(t-t_0)(x-x_0)\geq0.
$$
Therefore $t\geq t_0$, and individual rationality at $t_0$ again implies
$$
p_0\leq tx_0.
$$

Every positive payer thus has value at least
$$
s=\max\{H,p_0/x_0\}.
$$

The first payment layer can be covered by the measurable charge
$$
p_0\mathbf1_{\{V_i\geq s\}}.
$$
Its expected value is at most
$$
p_0\Pr(V_i\geq s)
\leq x_0s\Pr(V_i\geq s)
\leq x_0r_i(H).
$$

Subtract $p_0$ from payments and $x_0$ from allocations. For every remaining positive payer, comparison with the original lowest-payment outcome gives
$$
p-p_0\leq t(x-x_0).
$$

Incentive inequalities between remaining positive payers are preserved, the allocation cap falls to $b-x_0$, and the number of distinct positive payments decreases.

Induction therefore bounds the **expected total charge** by
$$
x_0r_i(H)+(b-x_0)r_i(H)=br_i(H).
$$

Equivalently, the induction constructs a finite collection of measurable posted-price charges covering the positive payment pointwise, with combined expectation at most $br_i(H)$. This formulation does not require measurability of the original allocation rule.

The distinction between a realized charge and its expectation matters. A good worth $T$ with probability $1/T$ and zero otherwise, where $T\geq\max\{H,1\}$, has posted-price revenue benchmark one. Its realized payment at price $T$ can nevertheless be $T$.

Taking $b=1-c_i$ gives the residual bound needed on each slice. Finiteness of $M_\star$ ensures that the effective price takes only finitely many values on a fixed slice.

The relevant declarations are `min_price_threshold`, `single_good_payment_bound`, and `shifted_single_good_tail`.

### Integrating a measurable excess charge

There is a measurability issue in passing from the one-dimensional argument to the joint distribution.

The definition `Implements` requires measurable payments. It places no measurability requirement on the selected allocations. Consequently, measurability of the selected effective price
$$
q(v)=p_{M_\star}(v)-\sum_{j\ne i}v_jx_j(v)
$$
does not follow from the implementation assumptions alone.

The proof addresses this by introducing the measurable charge
$$
Z_i(v)=
\mathbf1_{\{v_i\geq H\}}
\left(p_{M_\star}(v)-\sum_{j\ne i}v_j-B\right)_+,
$$
where $z_+=\max\{z,0\}$.

Feasibility and nonnegative values imply
$$
p_{M_\star}(v)-\sum_{j\ne i}v_j
\leq q(v).
$$
Hence
$$
Z_i(v)\leq
\mathbf1_{\{v_i\geq H\}}(q(v)-B)_+.
$$

On each fixed nonnegative slice, the one-dimensional argument bounds the integral of this smaller measurable charge by
$$
(1-c_i)r_i(H).
$$

Because the coordinates are independent, one may integrate by first drawing all other coordinates and then independently drawing coordinate $i$ according to its marginal law. This gives
$$
\boxed{
\mathbb E[Z_i(V)]\leq(1-c_i)r_i(H).
}
$$

Only the measurable charge $Z_i$ needs to be integrated across slices.

The formal declarations are `Implements.measurable_tailExcess`, `Implements.slice_tailExcess`, `lintegral_resample`, and `Implements.tailExcess_le`.

### Controlling the remaining tail payment

Define the overhead charge
$$
O_i(v)=
\mathbf1_{\{v_i\geq H\}}
\left(B+\sum_{j\ne i}\min(v_i,v_j)\right)
$$
for nonnegative $v$.

Whenever $\max_i v_i\geq H$, choose a largest coordinate $i$. For this coordinate,
$$
\sum_{j\ne i}\min(v_i,v_j)=\sum_{j\ne i}v_j.
$$
Therefore
$$
p_{M_\star}(v)\leq Z_i(v)+O_i(v).
$$

All charges are nonnegative, so
$$
\mathbf1_{\{\max_i v_i\geq H\}}p_{M_\star}(v)
\leq\sum_i\bigl(Z_i(v)+O_i(v)\bigr).
$$

It remains to bound the expected overhead without assuming integrable welfare.

For each fixed ordered pair $i\ne j$, introduce
$$
D_{ij}(v)=
\mathbf1_{\{v_i\geq H\}}
\left[
\min(v_j,H)
+v_i\mathbf1_{\{v_j\geq v_i\}}
\right],
$$
and set $D_{ii}=0$.

On the event $v_i\geq H$,
$$
\min(v_i,v_j)\leq D_{ij}(v)+D_{ji}(v).
$$

If $v_j<H$, the first term in $D_{ij}$ covers the smaller value. If both coordinates are at least $H$, one of the two ordered charges covers the smaller value through its second term.

For a fixed ordered pair $i\ne j$, independence gives
$$
\begin{aligned}
&\mathbb E\left[
\mathbf1_{\{V_i\geq H\}}
V_i\mathbf1_{\{V_j\geq V_i\}}
\right]\\
&\qquad=
\mathbb E\left[
\mathbf1_{\{V_i\geq H\}}
V_i\Pr(V_j\geq V_i\mid V_i)
\right]\\
&\qquad=
\mathbb E\left[
\mathbf1_{\{V_i\geq H\}}
\left.s\Pr(V_j\geq s)\right|_{s=V_i}
\right].
\end{aligned}
$$

For every realized $s\geq H$, the sum over $j\ne i$ of these marginal posted-price revenues is at most one.

The clipped terms factor by independence as well. Consequently,
$$
\sum_j\mathbb E[D_{ij}(V)]
\leq
\bigl(m(H)+1\bigr)\Pr(V_i\geq H).
$$

Summing both orientations of each ordered pair accounts for the factor two in
$$
\begin{aligned}
\sum_i\mathbb E[O_i(V)]
&\leq
\bigl[B+2(m(H)+1)\bigr]
\sum_i\Pr(V_i\geq H)\\
&\leq\frac{2L+2(m(H)+1)}H.
\end{aligned}
$$

Write $h=\sqrt H$. The threshold conditions and the capped-mean bound give
$$
2L+2(m(H)+1)
\leq h+2(3h+5)
=7h+10
\leq17h.
$$
Since $\tau h\geq17$, the total expected overhead is at most $\tau$.

Combining the excess-charge and overhead bounds yields
$$
\boxed{
\mathbb E\left[
p_{M_\star}(V)\mathbf1_{\{\max_iV_i\geq H\}}
\right]
\leq
\sum_i(1-c_i)r_i(H)+\tau.
}
$$

Define the residual revenue benchmark
$$
\mathcal R(c,H)=\sum_i(1-c_i)r_i(H).
$$

This is the argument of `Implements.tail_upper`, `pairCharge_row_le`, `tailOverhead_sum_le`, and `TailBand.overhead_le`.

### Recovering the reserved revenue

Suppose $U$ is a **finite feasible menu containing the outside option**, and suppose every offer $(x,p)\in U$ respects the allocation caps
$$
x_i\leq c_i
\qquad\text{for every }i.
$$

By Section 3, $U$ admits an implementation satisfying the prescribed choice rule. Fix such an implementation.

Choose prices $s_i\geq H$ approximating the weighted marginal revenue suprema to total additive error $\tau$, so that
$$
\mathcal R(c,H)
\leq
\sum_i(1-c_i)s_i\Pr(V_i\geq s_i)+\tau.
$$

Such prices exist even when the individual marginal suprema are unattained.

Whenever $1-c_i\geq\tau$, add a full-allocation single-good offer at price
$$
q_i=(1-\tau)(1-c_i)s_i.
$$

Every added price satisfies
$$
q_i\geq(1-\tau)\tau H>L,
$$
so buyers in the original core strictly prefer the outside option to each added offer. Their maximizing payments remain unchanged.

Consider the isolated event
$$
E_i=
\left\{
V_i\geq s_i,\quad
\sum_{j\ne i}V_j<\tau^2H
\right\}.
$$

On this event, the utility advantage of the single-good offer over any capped alternative is strictly positive because
$$
(1-c_i)V_i-q_i
\geq\tau(1-c_i)s_i
\geq\tau^2H.
$$

Indeed, every alternative with allocation on coordinate $i$ bounded by $c_i$ has utility at most
$$
c_iV_i+\sum_{j\ne i}V_j
<V_i-q_i.
$$

The same comparison excludes every other added single-good offer, whose allocation on coordinate $i$ is zero.

The isolated events are disjoint on the nonnegative orthant because $\tau^2H\leq H\leq s_i$ for all $i$. They are also disjoint from the original core.

Independence and the bundle-price bound give
$$
\begin{aligned}
\Pr(E_i)
&=\Pr(V_i\geq s_i)
\Pr(V_{-i}^{\mathrm{tot}}<\tau^2H)\\
&\geq
\left(1-\frac1{\tau^2H}\right)\Pr(V_i\geq s_i)\\
&\geq(1-\tau)\Pr(V_i\geq s_i).
\end{aligned}
$$

The last inequality uses $\tau^3H\geq1$.

Thus, on a retained coordinate, the recovered contribution is at least
$$
(1-\tau)^2(1-c_i)s_i\Pr(V_i\geq s_i).
$$

The price discount and interference together lose at most
$$
2\tau r_i(H)
$$
on that coordinate. A skipped coordinate has residual capacity below $\tau$, so its entire lost contribution is at most $\tau r_i(H)$.

Since $\sum_i r_i(H)\leq1$, including the approximation of the posted-price suprema gives a total loss of at most $3\tau$.

The enlarged menu $U^+$ is finite, feasible, and contains the outside option. It therefore admits an implementation. Crediting the original core and the disjoint isolated events simultaneously gives
$$
\boxed{
\operatorname{Core}_U(L)+\mathcal R(c,H)
\leq\operatorname{Rev}_\mu(U^+)+3\tau,
\qquad
|U^+|\leq|U|+n.
}
$$

This is `recover_residual_revenue`, specialized to normalized optimal revenue and posted-price approximation error $\tau$.

### The remaining bounded problem

Replace every coordinate exceeding or meeting $L$ by zero. Write
$$
X_i=V_i\mathbf1_{\{V_i<L\}}.
$$

The resulting draw has independent coordinates and satisfies
$$
0\leq X_i\leq L,
\qquad
\sum_i\mathbb E[X_i]\leq m(L)\leq2(L+2).
$$

It agrees exactly with the original draw on the core.

Outside the core, every surviving positive coordinate has some other coordinate at least $L$. For any implementable menu $M$, individual rationality at the erased type gives
$$
p_M(X)\leq\sum_iX_i.
$$

Consequently,
$$
\begin{aligned}
&\mathbb E\left[
p_M(X)\mathbf1_{\{\max_iV_i\geq L\}}
\right]\\
&\qquad\leq
\sum_i\mathbb E\left[
\min(V_i,L)
\mathbf1_{\{V_{-i}^{\mathrm{tot}}\geq L\}}
\right]\\
&\qquad\leq \frac{m(L)}L
\leq\tau.
\end{aligned}
$$

Writing $\nu_L$ for the law of $X$, we obtain
$$
\operatorname{Core}_M(L)
\leq\operatorname{Rev}_{\nu_L}(M)
\leq\operatorname{Core}_M(L)+\tau.
$$

These inequalities apply to the replacement menu as well as the starting menu.

It therefore suffices to compress $M_c$ under the bounded law $\nu_L$, preserving the allocation caps and losing at most an additional $\tau$ in expected revenue.

### Preserving the allocation caps

Transform the values by
$$
Y_i=c_iX_i.
$$
Transform every original capped allocation by
$$
x_i'=
\begin{cases}
x_i/c_i,&c_i>0,\\
0,&c_i=0.
\end{cases}
$$

When $c_i=0$, feasibility and the cap already force $x_i=0$. The transformed allocation is feasible, and
$$
\sum_iY_ix_i'-p=\sum_iX_ix_i-p.
$$

Compress the transformed problem without imposing allocation caps. Then multiply every output allocation on coordinate $i$ by $c_i$. This restores the caps, preserves all relevant utility comparisons and payments, and cannot increase the number of distinct offers.

The transformed law retains independence and the bounds on values and total mean. It need not have positive optimal revenue.

These steps are `erased_revenue_le_core`, `core_transfer_of_band`, and `BoundedTask.with_caps`.

Finally, the finite list of possible lower cutoffs supplies a common bound independent of the distribution and dimension. If $P$ is the maximum of one and the possible lower cutoffs, take
$$
R=2(P+2).
$$

Then individual values, total expected value, and starting menu prices are all bounded by $R$.

The remaining task is to prove uniform polynomial compression for bounded independent draws, with an additive revenue error prescribed in advance.

## 5. Reduction to finite product distributions

For every feasible offer $a$, utility satisfies
$$
|u(v;a)-u(w;a)|\leq\|v-w\|_1.
$$

This inequality holds without any bound on values or prices.

Suppose an offer $a\in M$ is within $e\geq0$ of maximizing utility at $w$, and $b^\gamma$ wins the discounted menu at $v$, where $0<\gamma\leq1$.

The two utility comparisons give
$$
u(w;b)\leq u(w;a)+e
$$
and
$$
u(v;a)+\gamma p_a
\leq u(v;b)+\gamma p_b.
$$

Combining them with the utility perturbation bound yields
$$
\gamma(p_a-p_b)\leq e+2\|v-w\|_1.
$$

The actual discounted payment therefore satisfies
$$
\boxed{
p_{b^\gamma}\geq
(1-\gamma)p_a-
\frac{e+2\|v-w\|_1}{\gamma}.
}
$$

This discount inequality is used repeatedly throughout the proof (`discounted_payment_bound`).

### Rounding a bounded independent draw

Suppose $R\geq1$,
$$
0\leq X_i\leq R,\qquad
\sum_i\mathbb E[X_i]\leq R,
$$
and the finite starting menu's prices are bounded by $R$.

For a tolerance $\rho_0>0$, round each coordinate downward to a grid of mesh $\rho_0/n$. The resulting draw $Y$ satisfies
$$
0\leq Y_i\leq X_i,
\qquad
\|X-Y\|_1\leq\rho_0
$$
almost surely.

Independence is preserved by coordinatewise rounding, and total mean weakly decreases. Each coordinate takes values in a common finite grid.

Taking $e=0$ in the discount inequality transfers revenue from the original law to the rounded law with loss at most
$$
\gamma_0 R+\frac{2\rho_0}{\gamma_0}.
$$

Apply the finite-product compression theorem, then discount once more to return to the original bounded distribution. Neither discount increases the number of menu entries or the price bound.

For a desired bounded-problem loss $\eta_0\in(0,1)$, take
$$
\gamma_0=\frac{\eta_0}{8R},
\qquad
\rho_0=\frac{\eta_0\gamma_0}{16}.
$$
Then
$$
\gamma_0R+\frac{2\rho_0}{\gamma_0}
=\frac{\eta_0}{4}.
$$

Each transfer has revenue loss **at most** $\eta_0/4$. The actual loss may be smaller. A finite-product compression theorem with additive loss $\eta_0/2$ therefore suffices.

### The finite-table formulation

Let $s\subseteq[0,R]$ be a finite grid. Each coordinate has an arbitrary probability mass function $p_i$ on $s$, including possibly zero probabilities.

For a profile $z\in s^n$, its probability is
$$
\Pr(Z=z)=\prod_i p_i(z_i).
$$

Independence and the finite partition into grid profiles justify replacing all relevant expected payments and total values by ordinary finite sums. In particular, for a statistic $F$ on the grid,
$$
\mathbb E[F(Z)]
=
\sum_{z\in s^n}F(z)\prod_i p_i(z_i).
$$

The grid may depend on $n$. Its cardinality must disappear from the final menu bound.

The precise finite-product task asks for constants $C,d$ uniform over the dimension, the grid, its marginal probabilities, and the finite starting menu. The output must retain the price bound and satisfy the revenue guarantee under every seller-favorable maximizing selection on the grid.

This reduction is formalized in `BoundedDraw.finite_rounding`, `discount_transfer`, `grid_revenue`, `FiniteProductTask.on_grid`, and `bounded_of_finite_products`.

## 6. Compressing a finite product table

We now reach the central argument. Fix $R\geq1$ and a desired finite-table additive loss $\eta\in(0,1)$. Let $X$ have an arbitrary finite product distribution satisfying
$$
0\leq X_i\leq R,\qquad
\sum_i\mathbb E[X_i]\leq R.
$$

The objective is to compress any finite menu $M_0$ with prices bounded by $R$, retaining that price bound.

All probability calculations in this section and the next are finite sums.

### Roadmap for the three discounts

The finite-table proof changes both the valuation experiment and the menu. Its structure is
$$
\begin{array}{c}
\text{Original finite table and menu }M_0\\
\downarrow\quad\text{Payment test and distributional approximation}\\
\text{Independent placement and discounted menu }M_1\\
\downarrow\quad\text{Averaging and approximate incentives}\\
\text{Original mark identities and discounted averaged menu }M_2\\
\downarrow\quad\text{Payment test and reverse coupling}\\
\text{Original finite table and final menu }M_3.
\end{array}
$$

The first discount permits comparison of payments across different valuation experiments. The second converts approximate utility maximization into a revenue guarantee for the averaged offers. The third transfers that guarantee back to the original table.

The two discounts in Section 5 are additional transfers used when the original bounded law has arbitrary support.

The principal notation for the finite-table argument is summarized below.

| Symbol | Meaning |
|---|---|
| $a,b$ | Lower and upper thresholds of the erased band |
| $\rho$ | Mesh for rounding large values |
| $A_i$ | Rounded large value, called a mark |
| $T$ | Finite grid of possible nonzero mark magnitudes |
| $W_i$ | Retained small value |
| $m_i$ | Expected retained small value |
| $\lambda_i$ | Probability that coordinate $i$ has a mark |
| $\omega_i(h)$ | Probability that coordinate $i$ has mark magnitude $h$ |
| $N$ | Upper bound on the expected number of marks |
| $K$ | Maximum number of marks explicitly represented in the menu |
| $P_{ij}$ | Probability of placing mark $i$ at coordinate $j$ |
| $q_{ij}$ | Realized weight assigned by row $i$ to coordinate $j$ |
| $\kappa$ | Upper bound on each realized weight |
| $E$ | Tolerance for expected valuation perturbation |
| $\gamma$ | Discount fraction used in the finite-table proof |

### Small values and sparse marks

Choose thresholds $0<a<b$ and a grid mesh $\rho>0$.

Retain values below $a$ as preliminary small values,
$$
W_i^0=X_i\mathbf1_{\{X_i<a\}}.
$$

Erase values in $[a,b)$. Round values at least $b$ downward on a grid starting at $b$. More precisely, define
$$
A_i=
\begin{cases}
\displaystyle b+\rho\left\lfloor\frac{X_i-b}{\rho}\right\rfloor,
&X_i\geq b,\\[6pt]
0,&X_i<b.
\end{cases}
$$

Call a nonzero $A_i$ a **mark**. Its possible magnitudes belong to the finite set
$$
T=\{b+k\rho:0\leq k\leq\lfloor R/\rho\rfloor,\ k\in\mathbb N\}.
$$

Some elements of this grid may exceed $R$, although every realized mark is at most $R$. The endpoint conventions accommodate arbitrary atoms.

The expected number of marks satisfies
$$
\mathbb E|\{i:A_i\ne0\}|
\leq N:=R/b,
$$
because
$$
b\mathbf1_{\{A_i\ne0\}}\leq X_i.
$$

A profile with at most $K$ marks can be described through at most $K$ coordinate identities and magnitudes. The number of such profiles is bounded by
$$
(|T|+1)^K n^K.
$$

For example, starting from the zero profile, one may successively specify up to $K$ coordinate updates, permitting an unused update at every step.

Because prices are bounded by $R$, omitting profiles with more than $K$ marks costs at most
$$
R\Pr(|\{i:A_i\ne0\}|>K)
\leq\frac{RN}{K}
$$
for $K\geq1$.

More generally, the formal proof uses a parameter $u\geq0$ satisfying $Ku\geq1$, giving the loss bound $RuN$.

The remaining challenge is to associate one economically suitable offer with each retained mark profile, averaging over the small draws.

### Grouping heterogeneous goods

Write
$$
m_i^0=\mathbb E[W_i^0],
\qquad
\lambda_i=\Pr(A_i\ne0),
\qquad
\omega_i(h)=\Pr(A_i=h),\quad h\in T.
$$

First retain small draws only for coordinates satisfying
$$
m_i^0>0,\qquad \rho\lambda_i\leq m_i^0.
$$

For every discarded coordinate, the lost small mean is at most $\rho\lambda_i$. Thus the total discarded small mean is at most
$$
\rho\sum_i\lambda_i\leq\rho N.
$$

The marks of discarded coordinates remain available at their original coordinates.

For each remaining good, the vector
$$
\left(\frac{\omega_i(h)}{m_i^0}\right)_{h\in T}
$$
lies in the bounded cube $[0,1/\rho]^{|T|}$.

Round each component downward with mesh $\Delta>0$, and group goods having the same resulting vector. There are at most
$$
J=\left(\left\lfloor\frac{1}{\rho\Delta}\right\rfloor+1\right)^{|T|}
$$
possible group labels.

Discard the small draws of groups whose total small mean is below $\ell>0$. The additional loss is at most $J\ell$.

Call the remaining goods **regular**. From now on, redefine the retained small draws and their means by
$$
W_i=
\begin{cases}
W_i^0,&i\text{ regular},\\
0,&i\text{ nonregular},
\end{cases}
\qquad
m_i=\mathbb E[W_i].
$$

The mark variables $A_i$ are unchanged by either pruning step.

For a regular group $G$, put
$$
m_G=\sum_{j\in G}m_j\geq\ell.
$$

Define placement probabilities and realized weights for $i,j\in G$ by
$$
P_{ij}=\frac{m_j}{m_G},
\qquad
q_{ij}(W)=\frac{W_j}{m_G}.
$$

For a regular source coordinate $i$, both quantities vanish outside its group. For a nonregular source coordinate, set
$$
P_{ij}=\mathbf1_{\{i=j\}},
\qquad
q_{ij}(W)=0.
$$

Thus nonregular marks stay fixed, and nonregular small values vanish.

Every row of $P$ is a probability distribution. For regular source coordinates,
$$
\mathbb E[q_{ij}(W)]=P_{ij}.
$$

The weights also satisfy the balance identity
$$
W_iq_{ij}(W)=W_jq_{ji}(W)
$$
for all $i,j$. More generally, for any two realizations $w,W$ of the retained small-value vector,
$$
w_iq_{ij}(W)=W_jq_{ji}(w).
$$

This follows because each weight depends only on its destination coordinate and the fixed group mass.

Choose
$$
a\leq\kappa\ell,
$$
which ensures
$$
0\leq q_{ij}(W)\leq\kappa.
$$

Also choose
$$
a\leq\theta\rho.
$$
For regular goods, this implies
$$
\lambda_i\leq\frac{m_i}{\rho}
\leq\frac a\rho
\leq\theta.
$$

The group construction is `prepare_groups`. Its central identities appear in `WeightedGroups.weight_balance`, `WeightedGroups.location_mean`, and `WeightedGroups.stationary`.

### Four probability experiments

Let $Z,Z'$ be independent copies of the original product-table draw. Write $X(Z)$, $W(Z)$, and $A(Z)$ for the corresponding original values, retained small values, and marks.

Independently of both copies, draw locations $\sigma_i$ independently across $i$, with
$$
\Pr(\sigma_i=j)=P_{ij}.
$$

The proof uses four valuation vectors.

| Experiment | Valuation vector | Purpose |
|---|---|---|
| Original finite table | $X(Z)$ | Starting revenue benchmark |
| Coupled approximation | $W(Z)+A(Z)$ | Control erasure, rounding, and pruning |
| Independent small draws | $W(Z')+A(Z)$ | Evaluate the averaged menu |
| Independent placement | $\displaystyle W(Z')+\sum_i A_i(Z)e_{\sigma_i}$ | Construct the averaged offers |

Here $e_j$ denotes coordinate $j$'s unit vector.

The latent small values in the last two experiments have their **unconditional product law**. In particular, they are drawn independently of the mark profile. Even a coordinate with a mark can receive a fresh positive small value in these auxiliary experiments.

Placements are sampled with replacement. When several marks land on the same coordinate, their values are added.

The auxiliary valuation vectors can therefore have individual coordinates exceeding $R$. This causes no difficulty. The relevant finite menus have globally defined maximizing choices, and their prices remain bounded by $R$.

### The expected approximation error

The coupled approximation satisfies
$$
W_i(Z)+A_i(Z)\leq X_i(Z).
$$

Let
$$
B(a,b)=\sum_i\mathbb E\left[
X_i\mathbf1_{\{a\leq X_i<b\}}
\right]
$$
denote the expected value erased in the intermediate band.

The total expected perturbation obeys
$$
\begin{aligned}
\mathbb E\|X(Z)-W(Z)-A(Z)\|_1
&\leq B(a,b)+\rho N+\rho N+J\ell\\
&=B(a,b)+2\rho N+J\ell.
\end{aligned}
$$

The four contributions are intermediate-band erasure, mark rounding, pruning by the frequency-to-mean ratio, and pruning groups of insufficient mean.

We shall arrange that the entire expression is at most a prescribed tolerance $E$.

This calculation is `MarkModel.grid_drift` together with the pruning estimates in `prepare_groups`.

### Why marks can be relocated

The placement probabilities were chosen so that a lower approximation to the mark intensities is stationary.

For a regular group $G$, let $g_G(h)$ be its common rounded rate at magnitude $h$. Define
$$
\widetilde\omega_i(h)=
\begin{cases}
m_i g_G(h),&i\in G\text{ regular},\\
\omega_i(h),&i\text{ nonregular}.
\end{cases}
$$

By downward rounding,
$$
0\leq\widetilde\omega_i(h)\leq\omega_i(h),
$$
and, on a regular coordinate,
$$
\omega_i(h)-\widetilde\omega_i(h)\leq\Delta m_i.
$$

The total omitted intensity is therefore at most
$$
\sum_i\sum_{h\in T}
\bigl(\omega_i(h)-\widetilde\omega_i(h)\bigr)
\leq |T|\Delta R.
$$

Choose an upper bound $\zeta$ satisfying
$$
|T|\Delta R\leq\zeta.
$$

Within a regular group,
$$
\begin{aligned}
\sum_{i\in G}\widetilde\omega_i(h)P_{ij}
&=
\sum_{i\in G}m_i g_G(h)\frac{m_j}{m_G}\\
&=m_jg_G(h)\\
&=\widetilde\omega_j(h).
\end{aligned}
$$

The same stationarity identity holds on nonregular coordinates because their placement rows are fixed and regular rows assign them zero probability. Thus
$$
\boxed{
\sum_i\widetilde\omega_i(h)P_{ij}
=\widetilde\omega_j(h)
}
$$
for every $j$ and $h\in T$.

This identity concerns marginal mark intensities. Independent relocation can alter the joint distribution of mark configurations, particularly through collisions. The next argument explains why first-order stationarity nevertheless suffices.

### Relocating a single mark against a common background

Let $F$ be any statistic satisfying
$$
0\leq F(y)\leq R
$$
for all valuation vectors $y$.

For a fixed background $y$, define the expected displacement from retaining the identity of a fresh mark in row $i$ by
$$
D_i(y)=
\sum_{h\in T}\omega_i(h)
\left[
F(y+he_i)-\sum_jP_{ij}F(y+he_j)
\right].
$$

A zero mark contributes nothing.

Replacing $\omega_i(h)$ by $\widetilde\omega_i(h)$ makes the sum over $i$ vanish. Indeed, for each $h$,
$$
\begin{aligned}
&\sum_i\widetilde\omega_i(h)
\left[
F(y+he_i)-\sum_jP_{ij}F(y+he_j)
\right]\\
&\quad=
\sum_i\widetilde\omega_i(h)F(y+he_i)
-\sum_jF(y+he_j)\sum_i\widetilde\omega_i(h)P_{ij}\\
&\quad=0.
\end{aligned}
$$

Each bracket is at most $R$. The total discrepancy from the omitted intensity therefore satisfies
$$
\boxed{
\sum_iD_i(y)\leq R\zeta.
}
$$

This estimate is uniform in the background $y$.

### Relocating all marks

Fix a deterministic background $v$. For each subset $S\subseteq\{1,\ldots,n\}$, define the intermediate valuation
$$
Y_S=
v+\sum_{i\in S}A_i e_i
+\sum_{i\notin S}A_i e_{\sigma_i}
$$
and let
$$
G(S)=\mathbb E[F(Y_S)].
$$

Marks originating in $S$ keep their identities. All other marks use their independent placement draws.

Write $\pi_i$ for the probability that row $i$ contains a movable mark,
$$
\pi_i=
\begin{cases}
\lambda_i,&i\text{ regular},\\
0,&i\text{ nonregular}.
\end{cases}
$$
Then
$$
\pi_i\leq\theta,
\qquad
\sum_i\pi_i\leq N.
$$

For a fixed subset $S$, remove row $i$'s mark from $Y_S$, leaving a background $Y_{S,-i}$. Redrawing row $i$ independently gives the exact identity
$$
G(S\cup\{i\})-G(S\setminus\{i\})
=
\mathbb E[D_i(Y_{S,-i})].
$$

The obstacle is that $Y_{S,-i}$ depends on $i$, whereas stationarity controls the sum of displacements at a common background.

Compare the fresh-row displacement at $Y_{S,-i}$ with the same displacement at $Y_S$.

If the original row contains no mark, the two backgrounds agree. If the fresh row contains no mark, both increments vanish. If row $i$ is nonregular, its location is fixed and both increments again vanish.

A discrepancy can therefore occur only when both the original row and its independent redraw contain movable marks. This event has probability $\pi_i^2$.

Each realized displacement lies between $-R$ and $R$. Consequently,
$$
G(S\cup\{i\})-G(S\setminus\{i\})
\leq
\mathbb E[D_i(Y_S)]+2R\pi_i^2.
$$

Summing over $i$ now permits the common-background stationarity estimate,
$$
\begin{aligned}
\sum_i\bigl[G(S\cup\{i\})-G(S\setminus\{i\})\bigr]
&\leq R\zeta+2R\sum_i\pi_i^2\\
&\leq R\zeta+2R\theta N.
\end{aligned}
$$

These are the substantive steps in `MarkModel.displacement_sum_le`, `MarkModel.route_edge_le`, and `MarkModel.collision_sum_le`.

### From subset inequalities to the endpoint comparison

The combinatorial lemma `SwitchCube.comparison` converts the aggregate inequality at every intermediate subset into a comparison between the two endpoint experiments.

Suppose generally that
$$
\sum_i\bigl[G(S\cup\{i\})-G(S\setminus\{i\})\bigr]
\leq B_*
$$
for every subset $S$, where $n\geq1$.

Multiply each inequality by
$$
w(S)=|S|!(n-|S|)!
$$
and sum over all subsets.

For a subset of size $k$, with $0<k<n$, the total positive coefficient of $G(S)$ is
$$
k\bigl[k!(n-k)!+(k-1)!(n-k+1)!\bigr].
$$

Its total negative coefficient in absolute value is
$$
(n-k)\bigl[k!(n-k)!+(k+1)!(n-k-1)!\bigr].
$$

Both expressions equal
$$
(n+1)k!(n-k)!.
$$

All interior coefficients therefore cancel. The remaining expression is
$$
(n+1)n!\bigl[G(\{1,\ldots,n\})-G(\varnothing)\bigr].
$$

The weights sum to the same normalization,
$$
\sum_S w(S)
=
\sum_{k=0}^n\binom nk k!(n-k)!
=(n+1)n!.
$$

Dividing gives
$$
G(\{1,\ldots,n\})\leq G(\varnothing)+B_*.
$$

Applying this result with $B_*=R\zeta+2R\theta N$ proves
$$
\boxed{
\mathbb E[F(v+A)]
\leq
\mathbb E\left[F\left(v+\sum_iA_i e_{\sigma_i}\right)\right]
+R\zeta+2R\theta N.
}
$$

The normalization introduces no additional factor of $n$.

This is `MarkModel.reroute`. It accommodates collisions and requires no invariance of the complete distribution of mark configurations.

### Making the small draws independent

For an $L_F$-Lipschitz statistic $F$ in the $\ell^1$ norm, replacing the original coupled small draws by independent copies costs at most
$$
2L_FaN
$$
in either direction.

To see this, use the two independent product draws $Z,Z'$. At an intermediate stage, some small coordinates are drawn from $Z$ and the remaining ones from $Z'$, while all marks are drawn from $Z$.

Consider switching the source of a single small coordinate $i$.

First erase mark $A_i(Z)$ from both experiments. The two resulting expected statistics are identical by exchanging the $i$th coordinates of $Z$ and $Z'$. This exchange preserves their joint product law and every other mark.

For any fixed mark vector, the two small-value profiles differ by at most $a$ in total drift. Their statistics therefore differ by at most $L_Fa$.

Restoring the erased mark can change the comparison between the two statistics by at most $2L_Fa$, and only when the mark is nonzero. The expected discrepancy for coordinate $i$ is thus at most
$$
2L_Fa\,\lambda_i.
$$

Summing the coordinate bounds and comparing the endpoint experiments gives
$$
\left|
\mathbb E[F(W(Z)+A(Z))]
-
\mathbb E[F(W(Z')+A(Z))]
\right|
\leq2L_FaN.
$$

The formal proof applies `SwitchCube.comparison` to the intermediate experiments and obtains the reverse inequality by applying the forward argument to $-F$.

These are `MarkModel.decouple` and `MarkModel.decouple_reverse`.

The argument requires no division by probabilities of particular mark profiles. It also handles frequent or deterministic marks.

### Transferring payments between experiments

Selected payments can jump discontinuously when a buyer changes offers. The proof therefore uses a bounded Lipschitz statistic constructed from maximum utilities.

For a finite menu $M$, let
$$
U_M(v)=\max_{a\in M}u(v;a),
$$
and write $M^\gamma$ for its discounted menu.

Define
$$
F_M(v)=\frac{U_{M^\gamma}(v)-U_M(v)}{\gamma},
\qquad 0<\gamma\leq1.
$$

Testing the discounted version of the original winner gives
$$
p_M(v)\leq F_M(v).
$$

Conversely, if $b^\gamma$ is a discounted winner, testing its original version in $M$ gives
$$
F_M(v)\leq p_b.
$$

When all original prices are at most $R$, it follows that
$$
0\leq p_M(v)\leq F_M(v)\leq R,
$$
and
$$
F_M(v)\leq p_{M^\gamma}(v)+\gamma R.
$$

Each maximum utility is $1$-Lipschitz in the $\ell^1$ norm. Therefore
$$
|F_M(v)-F_M(w)|
\leq\frac2\gamma\|v-w\|_1.
$$

This is `finite_payment_test`.

Apply this statistic to the finite-table input menu $M_0$. Let
$$
M_1=M_0^\gamma.
$$

Combining the expected drift bound, the independent-small-draw comparison, and the relocation estimate gives
$$
\begin{aligned}
\mathbb E[p_{M_0}(X(Z))]
\leq{}&
\mathbb E\left[
p_{M_1}\left(W(Z')+\sum_iA_i(Z)e_{\sigma_i}\right)
\right]\\
&+\gamma R+\frac{2E}{\gamma}
+\frac{4aN}{\gamma}
+R\zeta+2R\theta N.
\end{aligned}
$$

To apply the relocation estimate, fix the independently sampled small-value background $W(Z')$, compare the two mark experiments, and then average over $Z'$.

This is the forward transfer, formalized in `MarkModel.auxiliary_test_bound` and `MarkModel.forward_payment`.

The menu whose offers will be averaged has already received its first discount.

## 7. Constructing the averaged offers

Fix the discounted menu $M_1$ from the forward transfer. Choose a globally defined seller-favorable maximizing selector $f$, and write
$$
U(v)=u(v;f(v))=\max_{a\in M_1}u(v;a).
$$

Let $\mathcal H$ be the finite set of mark profiles with at most $K$ nonzero entries, each belonging to $T\cap[0,R]$. We call these **short profiles**.

For a fixed report $Q\in\mathcal H$, draw independent latent small values $W$ from their unconditional product law and independent locations $\sigma_i$ according to $P_{ij}$.

Evaluate the discounted menu at the auxiliary type
$$
Y_Q=W+\sum_iQ_i e_{\sigma_i}.
$$

Write
$$
(x^Q,p^Q)=f(Y_Q).
$$

The new offer associated with $Q$ has price
$$
\bar p_Q=\mathbb E[p^Q].
$$

Its allocation on coordinate $i$ is
$$
\boxed{
\bar x_{Q,i}=
\begin{cases}
\displaystyle
\mathbb E\!\left[\sum_jq_{ij}(W)x_j^Q\right],
& i\text{ regular and }Q_i=0,\\[7pt]
\mathbb E[x_{\sigma_i}^Q],&\text{otherwise}.
\end{cases}
}
$$

All expectations here include both the latent values and the independent placement draws.

Call a regular coordinate with $Q_i=0$ **passive** under report $Q$.

The first expression is feasible because
$$
0\leq\sum_jq_{ij}(W)x_j^Q
\leq\sum_jq_{ij}(W),
$$
and a regular row's total weight has expectation one. The second expression is immediately feasible. Prices remain between zero and $R$.

The realized weighted sum in the first branch can exceed one. Feasibility is required of the final averaged allocation.

This construction is `MarkModel.meanOffer`.

### The economic meaning of group averaging

For a regular group $G$, define its expected allocation-weighted small value under report $Q$ by
$$
C_G(Q)=\sum_{j\in G}\mathbb E[W_jx_j^Q].
$$

Every passive coordinate $i\in G$ receives the same allocation probability,
$$
\begin{aligned}
\bar x_{Q,i}
&=\mathbb E\left[
\sum_{j\in G}\frac{W_j}{m_G}x_j^Q
\right]\\
&=\frac{C_G(Q)}{m_G}.
\end{aligned}
$$

Thus
$$
\boxed{
\bar x_{Q,i}=\frac{C_G(Q)}{m_G}
\qquad
(i\in G,\ Q_i=0).
}
$$

Because $0\leq C_G(Q)\leq m_G$, this probability belongs to $[0,1]$.

Suppose temporarily that every coordinate in $G$ receives this common allocation. At a realized small-value profile $w$, the group's contribution to utility from these small values is
$$
\frac{C_G(Q)}{m_G}\sum_{i\in G}w_i.
$$

The difference from its intended expected contribution $C_G(Q)$ has absolute value
$$
\frac{C_G(Q)}{m_G}
\left|\sum_{i\in G}w_i-m_G\right|
\leq
\left|\sum_{i\in G}w_i-m_G\right|.
$$

Summing across regular groups suggests the fluctuation term
$$
\boxed{
\Phi(w)=
\sum_{G}
\left|\sum_{i\in G}w_i-m_G\right|.
}
$$

This expression depends only on the realized small values and the grouping. It is common to every report $Q$.

The construction therefore assigns passive goods a common allocation probability chosen to reproduce the group's expected allocation-weighted small value. The approximation error is controlled by fluctuations in aggregate group values. Marked coordinates require a separate correction, whose cost will be bounded by $Ka$.

These concrete group identities explain the balance calculation used in the formal proof.

### A two-good illustration of the weights and incentives

Consider two independent goods with values in $\{0,1,4\}$, distributed as follows.

| Value | Good 1 | Good 2 |
|---|---:|---:|
| $0$ | $3/8$ | $1/16$ |
| $1$ | $1/2$ | $3/4$ |
| $4$ | $1/8$ | $3/16$ |

Take a small-value cutoff strictly between $1$ and $4$, and let $4$ be the only realized nonzero mark magnitude.

The small-value means are
$$
m_1=\frac12,\qquad m_2=\frac34,
$$
and the mark frequencies satisfy
$$
\frac{\omega_1(4)}{m_1}
=
\frac{\omega_2(4)}{m_2}
=\frac14.
$$

Suppose the pruning parameters retain both goods in the same regular group. Its total small mean is
$$
m_G=\frac54.
$$

Both placement rows are
$$
(P_{i1},P_{i2})
=
\left(\frac25,\frac35\right).
$$

The realized weight rows are
$$
(q_{i1}(W),q_{i2}(W))
=
\left(\frac45W_1,\frac45W_2\right).
$$

For example, when $W=(1,1)$, the realized weights are $(4/5,4/5)$, with total weight $8/5$. When $W=(0,0)$, both weights vanish. Their expectations are the placement probabilities.

Suppose the menu being averaged offers the grand bundle at price $5$, together with the outside option. Consider report $Q=(4,0)$.

The auxiliary type purchases the bundle exactly when
$$
4+W_1+W_2\geq5.
$$
This happens with probability
$$
1-\Pr(W_1=0)\Pr(W_2=0)
=1-\frac12\cdot\frac14
=\frac78.
$$

The averaged price is therefore
$$
\bar p_Q=\frac{35}{8}.
$$

The marked first coordinate receives allocation
$$
\bar x_{Q,1}=\frac78.
$$

The unmarked second coordinate receives the weighted allocation
$$
\begin{aligned}
\bar x_{Q,2}
&=
\mathbb E\left[
\frac45(W_1+W_2)
\mathbf1_{\{W_1+W_2\geq1\}}
\right]\\
&=\frac45\left(\frac12+\frac34\right)
=1.
\end{aligned}
$$

Thus the averaged offer is
$$
\left(\left(\frac78,1\right),\frac{35}{8}\right).
$$

Ordinary averaging of the selected bundle allocations would give $7/8$ on both coordinates. The weighted construction credits the small values according to their actual contribution to purchase decisions.

Now consider the true mark profile $A=(4,0)$ and realized small values $w=(0,0)$. The matching averaged offer gives utility
$$
4\cdot\frac78-\frac{35}{8}
=-\frac78.
$$

The buyer strictly prefers the outside option.

Meanwhile, the expected maximum utility in the auxiliary experiment, which will be the truthful score $S(A,A)$ defined below, is
$$
\begin{aligned}
S(A,A)
&=\mathbb E[(W_1+W_2-1)_+]\\
&=\Pr(W_1=1,W_2=1)\\
&=\frac38.
\end{aligned}
$$

The discrepancy is
$$
\frac38-\left(-\frac78\right)=\frac54,
$$
which equals the group fluctuation
$$
\Phi(0,0)
=\left|0-\frac54\right|
=\frac54.
$$

This calculation demonstrates why averaging alone does not establish exact incentive compatibility or individual rationality of the matching assignment at every realization. The proof controls the discrepancy in expectation and uses a subsequent price discount to obtain a revenue guarantee under actual utility maximization.

The example illustrates the allocation formula and the incentive issue. Its parameters do not provide a small approximation error.

### Uniform control of small-value utility

We now establish the fluctuation estimate in the general form used by the Lean development.

For a report $Q$, define the expected allocation-weighted credit of coordinate $j$ by
$$
C_j(Q)=\mathbb E[W_jx_j^Q].
$$

Feasibility implies
$$
0\leq C_j(Q)\leq m_j.
$$

Define the expected weighted allocation for every coordinate by
$$
\beta_i(Q)=
\mathbb E\left[\sum_jq_{ij}(W)x_j^Q\right].
$$

For regular unmarked coordinates, this is exactly the allocation of the averaged offer. For every regular coordinate $i\in G$,
$$
\beta_i(Q)=\frac{C_G(Q)}{m_G}.
$$

Let $w$ be any realization of the retained small-value vector. The balance identity gives
$$
w_iq_{ij}(W)=W_jq_{ji}(w).
$$

Multiplying by $x_j^Q$, summing over $j$, and taking expectations yields
$$
w_i\beta_i(Q)
=
\sum_jq_{ji}(w)C_j(Q).
$$

Summing once more gives
$$
\sum_iw_i\beta_i(Q)
=
\sum_j C_j(Q)\sum_iq_{ji}(w).
$$

Define the row load
$$
L_j(w)=\sum_iq_{ji}(w)
$$
and the fluctuation
$$
\Phi(w)=\sum_jm_j|L_j(w)-1|.
$$

For a regular group $G$ and $j\in G$,
$$
L_j(w)=\frac{\sum_{i\in G}w_i}{m_G}.
$$
Nonregular coordinates have $m_j=0$. Hence this definition agrees exactly with the earlier group expression,
$$
\Phi(w)=
\sum_G\left|\sum_{i\in G}w_i-m_G\right|.
$$

The balance calculation implies
$$
\begin{aligned}
\left|
\sum_iw_i\beta_i(Q)-\sum_j C_j(Q)
\right|
&=
\left|\sum_j C_j(Q)(L_j(w)-1)\right|\\
&\leq\sum_jm_j|L_j(w)-1|\\
&=\Phi(w).
\end{aligned}
$$

Importantly, the right-hand side is independent of the report $Q$.

For a regular row $j$, its load is a sum of independent nonnegative coordinate weights. Each weight is at most $\kappa$, and their expectations sum to one. Hence
$$
\mathbb E[L_j(W)]=1
$$
and
$$
\begin{aligned}
\mathbb E[(L_j(W)-1)^2]
&=\operatorname{Var}(L_j(W))\\
&\leq\sum_i\mathbb E[q_{ji}(W)^2]\\
&\leq\kappa\sum_i\mathbb E[q_{ji}(W)]
=\kappa.
\end{aligned}
$$

For every $\delta>0$, the elementary inequality
$$
|z|\leq\delta+\frac{z^2}{\delta}
$$
therefore gives
$$
\mathbb E|L_j(W)-1|
\leq\delta+\frac{\kappa}{\delta}.
$$

Nonregular rows have $m_j=0$, so they contribute nothing to $\Phi$. Consequently,
$$
\boxed{
\mathbb E[\Phi(W)]
\leq R\left(\delta+\frac{\kappa}{\delta}\right).
}
$$

The averaged offer uses the second allocation branch at marked positions. On regular coordinates, both the weighted allocation and the actual averaged allocation belong to $[0,1]$. Each marked position can therefore contribute at most $a$ additional discrepancy. Nonregular coordinates have zero small value.

Since $Q$ has at most $K$ marks,
$$
\left|
\sum_iw_i\bar x_{Q,i}-\sum_jC_j(Q)
\right|
\leq Ka+\Phi(w).
$$

No union bound over the polynomially many offers is needed.

See `FinLaw.load_variance`, `MarkModel.beta_times_small`, `MarkModel.beta_total`, `MarkModel.fluctuation_avg`, and `MarkModel.meanOffer_beta_discrepancy`.

### Scores and mixed valuations

Fix $A,Q\in\mathcal H$. Regard $A$ as the true mark profile and $Q$ as a reported profile.

Define the score
$$
S(A,Q)=
\sum_jC_j(Q)-\bar p_Q
+\sum_iA_i\bar x_{Q,i}.
$$

The uniform discrepancy estimate gives
$$
\boxed{
\left|
u(w+A;\bar x_Q,\bar p_Q)-S(A,Q)
\right|
\leq Ka+\Phi(w).
}
$$

The central incentive argument compares the scores of different reports.

For the truthful report $Q=A$, each nonzero true mark uses the second allocation branch. Hence
$$
\begin{aligned}
S(A,A)
&=
\mathbb E\left[
\sum_jW_jx_j^A-p^A+
\sum_i A_i x_{\sigma_i}^A
\right]\\
&=\mathbb E[u(Y_A;f(Y_A))]\\
&=\mathbb E[U(Y_A)].
\end{aligned}
$$

In particular,
$$
S(A,A)\geq0.
$$

For a deviation $Q$, let
$$
I=\{i:A_i\ne0,\ i\text{ regular},\ Q_i=0\}.
$$

These are precisely the true marks whose allocation under report $Q$ is determined by a realized weighted sum.

Write
$$
q_i(W)=(q_{i1}(W),\ldots,q_{in}(W)).
$$
Define the mixed valuation
$$
Z_{A,Q}
=
W+\sum_{i\notin I}A_i e_{\sigma_i}
+\sum_{i\in I}A_iq_i(W).
$$

The placement draws in this expression are shared with those used to evaluate $f(Y_Q)$.

Expanding the utility of that selected offer gives
$$
\begin{aligned}
u(Z_{A,Q};f(Y_Q))
={}&
\sum_jW_jx_j^Q-p^Q\\
&+\sum_{i\notin I}A_ix_{\sigma_i}^Q\\
&+\sum_{i\in I}A_i\sum_jq_{ij}(W)x_j^Q.
\end{aligned}
$$

Taking expectations establishes the essential identity
$$
S(A,Q)=
\mathbb E[u(Z_{A,Q};f(Y_Q))].
$$

Because $f(Y_Q)$ is an available offer in $M_1$, utility maximization at the mixed valuation implies
$$
\boxed{
S(A,Q)\leq\mathbb E[U(Z_{A,Q})].
}
$$

The problem has now become a comparison between maximum utilities. We must replace the spread marks in $Z_{A,Q}$ by independently located marks while controlling the effect on expected utility.

The relevant declarations are `MarkModel.score_formula`, `MarkModel.utility_score_discrepancy`, `MarkModel.payoff_mixed`, and `MarkModel.score_self`.

The short-profile hypotheses play different roles in these arguments. The utility-score discrepancy uses the bound on $Q$. The score comparison developed below uses the bound on $A$. Both bounds enter the final comparison of actual utilities.

### Replacing one spread mark

Consider a nonnegative mark of size $h$, and write its realized weights as
$$
q=(q_1,\ldots,q_n),
\qquad
\Lambda=\sum_jq_j.
$$

Assume each $q_j$ is a function of latent coordinate $j$ alone, with
$$
0\leq q_j\leq\kappa,
\qquad
\sum_j\mathbb E[q_j]=1.
$$

Let the background valuation be $z$, possibly depending on the latent draw. Define
$$
V^\circ=U(z+hq),
\qquad
G_j=U(z+he_j).
$$

We first establish a pointwise inequality.

Choose an offer $a=(x,p)$ maximizing utility at $z+hq$, and put
$$
X_q=\sum_jq_jx_j.
$$

Feasibility gives
$$
0\leq X_q\leq\Lambda.
$$

Testing the same offer at every possible placement gives
$$
G_j\geq u(z;a)+hx_j.
$$

Multiplying by $q_j$ and summing,
$$
\sum_jq_jG_j
\geq \Lambda\,u(z;a)+hX_q.
$$

On the other hand,
$$
\Lambda V^\circ
=\Lambda\,u(z;a)+h\Lambda X_q.
$$

Thus
$$
\Lambda V^\circ-\sum_jq_jG_j
\leq h(\Lambda-1)X_q.
$$

For every $\delta>0$,
$$
(\Lambda-1)X_q
\leq
\delta+(\Lambda-1)^2+\frac{(\Lambda-1)^2}{\delta}.
$$

When $\Lambda\leq1$, the left-hand side is nonpositive. When $\Lambda>1$, use $X_q\leq\Lambda$ and
$$
\begin{aligned}
(\Lambda-1)\Lambda
&=(\Lambda-1)+(\Lambda-1)^2\\
&\leq\delta+\frac{(\Lambda-1)^2}{\delta}
+(\Lambda-1)^2.
\end{aligned}
$$

We conclude that
$$
\boxed{
\begin{aligned}
\Lambda U(z+hq)
\leq{}&
\sum_jq_jU(z+he_j)\\
&+h\left[
\delta+(\Lambda-1)^2+
\frac{(\Lambda-1)^2}{\delta}
\right].
\end{aligned}
}
$$

This is `mark_pointwise`.

The variance estimate for the load gives
$$
\mathbb E[(\Lambda-1)^2]\leq\kappa.
$$

Therefore the expected contribution of the final term is at most
$$
h\left(\delta+\kappa+\frac{\kappa}{\delta}\right).
$$

### Removing the random multiplier

The pointwise inequality controls $\Lambda V^\circ$. The desired comparison concerns $V^\circ$.

Although $\mathbb E[\Lambda]=1$, the multiplier $\Lambda$ and the maximizing utility $V^\circ$ can be dependent. Two resampling estimates control this dependence.

Suppose that replacing any one latent coordinate by another possible realization changes the background $z$ by at most $D$ in the $\ell^1$ norm.

Let $W^{(j)}$ denote the latent vector obtained by replacing coordinate $j$ by an independent draw $W_j'$ from its own marginal law.

For a statistic $H_j(W)$ satisfying
$$
|H_j(W^{(j)})-H_j(W)|\leq D_j,
$$
exchangeability of the original and replacement coordinates gives
$$
\mathbb E[q_j(W_j)H_j(W)]
=
\mathbb E[q_j(W_j')H_j(W^{(j)})].
$$

Since $W_j'$ is independent of $W$,
$$
\begin{aligned}
\mathbb E[q_j(W_j)H_j(W)]
&\leq
\mathbb E[q_j]\mathbb E[H_j(W)]
+D_j\mathbb E[q_j],\\
\mathbb E[q_j(W_j)H_j(W)]
&\geq
\mathbb E[q_j]\mathbb E[H_j(W)]
-D_j\mathbb E[q_j].
\end{aligned}
$$

These inequalities hold for arbitrary finite marginal laws, including laws with zero-probability entries.

Apply the lower estimate with $H_j=V^\circ$ for every $j$. Changing coordinate $j$ changes $z$ by at most $D$ and the spread increment $hq$ by at most $h\kappa$. The maximum-utility Lipschitz bound gives
$$
|V^\circ(W^{(j)})-V^\circ(W)|\leq D+h\kappa.
$$

Summing the lower resampling inequalities and using $\sum_j\mathbb E[q_j]=1$, we obtain
$$
\boxed{
\mathbb E[V^\circ]\leq
\mathbb E[\Lambda V^\circ]+D+h\kappa.
}
$$

Next apply the upper resampling estimate to
$$
G_j(W)=U(z(W)+he_j).
$$

The mark is now at a fixed location, so replacing latent coordinate $j$ changes the valuation by at most $D$. Hence
$$
\boxed{
\mathbb E\left[\sum_jq_jG_j\right]
\leq
\sum_j\mathbb E[q_j]\mathbb E[G_j]+D.
}
$$

These are `FinLaw.tilt_lower` and `FinLaw.rows_bias_upper`.

Combining the two resampling inequalities with the pointwise comparison gives
$$
\begin{aligned}
\mathbb E[U(z+hq)]
\leq{}&
\sum_j\mathbb E[q_j]\mathbb E[U(z+he_j)]\\
&+D+(D+h\kappa)\\
&+h\left(\delta+\kappa+\frac{\kappa}{\delta}\right).
\end{aligned}
$$

If $\sigma$ is an independent placement with probabilities
$$
\Pr(\sigma=j)=\mathbb E[q_j],
$$
the first term on the right is exactly
$$
\mathbb E[U(z+he_\sigma)].
$$

Define the one-mark replacement error
$$
\operatorname{slotError}(D,h,\kappa,\delta)
=
D+(D+h\kappa)
+h\left(\delta+\kappa+\frac{\kappa}{\delta}\right).
$$

The comparison is therefore
$$
\boxed{
\begin{aligned}
\mathbb E[U(z+hq)]
\leq{}&
\mathbb E[U(z+he_\sigma)]\\
&+\operatorname{slotError}(D,h,\kappa,\delta).
\end{aligned}
}
$$

This is `one_mark_comparison`.

### Replacing all unmatched marks

Return to the mixed valuation $Z_{A,Q}$.

Condition temporarily on the placement draws for coordinates outside $I$. Their mark contributions are now fixed. The baseline small-value vector changes by at most $a$ in total drift when one latent coordinate is replaced.

Each remaining spread mark of size $h$ can contribute at most $h\kappa$ additional drift under the same replacement.

Since $A$ has at most $K$ marks and every mark is bounded by $R$, every intermediate background in the replacement argument has sensitivity at most
$$
D_*=a+KR\kappa.
$$

For each $i\in I$, regularity gives
$$
P_{ij}=\mathbb E[q_{ij}(W)].
$$
The one-mark comparison therefore permits replacement of its spread bonus by a fresh independent placement with the desired location probabilities.

Iterating over $I$, the errors add. There are at most $K$ replacements, each with mark size at most $R$. Thus define
$$
\begin{aligned}
E_{\mathrm{mark}}
&=K\,\operatorname{slotError}(D_*,R,\kappa,\delta)\\
&=
K\left[
2(a+KR\kappa)+R\kappa
+R\left(\delta+\kappa+\frac{\kappa}{\delta}\right)
\right].
\end{aligned}
$$

After replacement, the locations on $I$ have been freshly sampled, while the locations outside $I$ retain their original draws.

Because the placement law is a product law, independently refreshing a fixed subset of placement coordinates preserves the joint distribution. Averaging over the previously fixed locations therefore gives
$$
\mathbb E[U(Z_{A,Q})]
\leq
\mathbb E[U(Y_A)]+E_{\mathrm{mark}}.
$$

Combining this with the mixed-valuation identity and truthful-score formula yields
$$
\begin{aligned}
S(A,Q)
&=\mathbb E[u(Z_{A,Q};f(Y_Q))]\\
&\leq\mathbb E[U(Z_{A,Q})]\\
&\leq\mathbb E[U(Y_A)]+E_{\mathrm{mark}}\\
&=S(A,A)+E_{\mathrm{mark}}.
\end{aligned}
$$

In particular,
$$
\boxed{
S(A,Q)\leq S(A,A)+E_{\mathrm{mark}}.
}
$$

This score comparison requires only that the true profile $A$ be short. The bound on the number of reported marks becomes necessary when converting scores back to realized utility.

The underlying declarations are `many_mark_comparison`, `FinLaw.rows_refresh`, and `MarkModel.score_le_self`.

### Approximate utility maximization

For $A,Q\in\mathcal H$, combining the score comparison with the uniform small-value discrepancy gives
$$
\begin{aligned}
u(w+A;\bar x_Q,\bar p_Q)
&\leq S(A,Q)+Ka+\Phi(w)\\
&\leq S(A,A)+E_{\mathrm{mark}}+Ka+\Phi(w)\\
&\leq u(w+A;\bar x_A,\bar p_A)
+E_{\mathrm{mark}}+2(Ka+\Phi(w)).
\end{aligned}
$$

The outside option satisfies the same comparison because $S(A,A)\geq0$.

Thus the offer associated with the true mark profile is approximately utility-maximizing at every retained realization, with error
$$
e(w)=E_{\mathrm{mark}}+2(Ka+\Phi(w)).
$$

The error depends on the realized small values, and its bound is common to every competing report.

This is `MarkModel.averaged_offer_comparison` and `MarkModel.averaged_outside_comparison`.

### Turning the averaged offers into revenue

Form the finite menu
$$
\overline M=
\{(0,0)\}
\cup
\{(\bar x_Q,\bar p_Q):Q\in\mathcal H\}.
$$

Apply a second price discount,
$$
M_2=\overline M^\gamma.
$$

Using the discounted payment bound at the same valuation $w+A$, with the matching averaged offer as reference, gives
$$
p_{M_2}(w+A)
\geq
(1-\gamma)\bar p_A-\frac{e(w)}{\gamma}.
$$

Since $\bar p_A\leq R$, averaging over the independent latent small draw yields
$$
\begin{aligned}
\bar p_A
\leq{}&
\mathbb E_W[p_{M_2}(W+A)]\\
&+\gamma R+
\frac{E_{\mathrm{mark}}
+2[Ka+R(\delta+\kappa/\delta)]}{\gamma}.
\end{aligned}
$$

This holds separately for every retained mark profile $A$.

Write
$$
E_{\mathrm{avg}}
=
\gamma R+
\frac{E_{\mathrm{mark}}
+2[Ka+R(\delta+\kappa/\delta)]}{\gamma}.
$$

The original meaning of $\bar p_A$ is
$$
\bar p_A=
\mathbb E_{W,\sigma}\left[
p_{M_1}\left(W+\sum_iA_i e_{\sigma_i}\right)
\right].
$$

Thus the averaged menu transfers expected payments from the independent-placement experiment to the experiment with independent small draws and marks at their original coordinates.

For an omitted mark profile, the original auxiliary payment is at most $R$, while the new payment is nonnegative. The expected loss from such profiles is at most $RuN$, provided $u\geq0$ and $Ku\geq1$.

Indeed, if $k(A)$ denotes the number of marks, then
$$
\mathbf1_{\{k(A)>K\}}\leq u k(A),
$$
and
$$
\mathbb E[k(A)]\leq N.
$$

Averaging over all mark profiles gives
$$
\begin{aligned}
&\mathbb E\left[
p_{M_1}\left(W(Z')+\sum_iA_i(Z)e_{\sigma_i}\right)
\right]\\
&\qquad\leq
\mathbb E[p_{M_2}(W(Z')+A(Z))]
+E_{\mathrm{avg}}+RuN.
\end{aligned}
$$

These are `MarkModel.averagedMenu_revenue` and `MarkModel.averaged_truncated`.

### Returning to the original finite table

The averaged menu has already restored the original mark identities. It remains to return from independent small draws to the original coupled finite table.

Apply the payment-test argument once more to $M_2$, producing
$$
M_3=M_2^\gamma.
$$

Use the reverse small-draw comparison and the expected drift bound. This gives
$$
\begin{aligned}
\mathbb E[p_{M_2}(W(Z')+A(Z))]
\leq{}&
\mathbb E[p_{M_3}(X(Z))]\\
&+\gamma R+\frac{2E}{\gamma}
+\frac{4aN}{\gamma}.
\end{aligned}
$$

This is `MarkModel.backward_payment`.

The finite-table proof has used three discounts, each for a separate purpose. The associated revenue loss bounds are collected below.

| Step | Revenue loss bound |
|---|---:|
| Forward transfer to independent placement | $\displaystyle \gamma R+\frac{2E}{\gamma}+\frac{4aN}{\gamma}+R\zeta+2R\theta N$ |
| Implementation of the averaged offers | $\displaystyle \gamma R+\frac{E_{\mathrm{mark}}+2[Ka+R(\delta+\kappa/\delta)]}{\gamma}$ |
| Omission of long mark profiles | $\displaystyle RuN$ |
| Backward transfer to the finite table | $\displaystyle \gamma R+\frac{2E}{\gamma}+\frac{4aN}{\gamma}$ |

The approximate incentive argument is used to analyze the revenue of the constructed menu. The buyer in the final mechanism makes an actual utility-maximizing choice with the prescribed seller-favorable ties.

### Counting the resulting offers

There is at most one averaged offer for each retained mark profile, together with the outside option. Discounts cannot increase the number of distinct offers.

Hence
$$
|M_3|
\leq(|T|+1)^Kn^K+1.
$$

Since $n\geq1$,
$$
\boxed{
|M_3|
\leq\bigl((|T|+1)^K+1\bigr)n^K.
}
$$

The original finite grid of small values does not appear in this bound.

All output prices remain at most $R$, and payment uniqueness makes the revenue guarantee independent of the final selection among remaining ties.

The counting argument appears in `sparse_profile_cover`, `short_profile_cover`, and `sparse_menu_card`.

This completes the argument of `MarkModel.compress`, subject to choosing the numerical parameters uniformly.

## 8. Uniformity and completion of the proof

The final logical difficulty is ensuring that $K$ and $T$ can be bounded before observing the distribution or dimension.

### The aggregate finite-table loss

Let $E$ be the tolerance for expected drift. Use a common positive parameter $t$ for the omitted stationary intensity, movable-mark rarity, and reciprocal truncation bound,
$$
\zeta=\theta=u=t.
$$

Adding the loss bounds from the preceding table gives
$$
\boxed{
\begin{aligned}
\mathcal L={}&
3\gamma R+\frac{4E}{\gamma}
+Rt+3RtN+\frac{8aN}{\gamma}\\
&+
\frac{E_{\mathrm{mark}}
+2[Ka+R(\delta+\kappa/\delta)]}{\gamma}.
\end{aligned}
}
$$

Here
$$
N=\frac Rb
$$
and
$$
E_{\mathrm{mark}}
=
K\left[
2(a+KR\kappa)+R\kappa+
R\left(\delta+\kappa+\frac{\kappa}{\delta}\right)
\right].
$$

This is the expression obtained from `MarkModel.compressionLoss`.

The three discounts contribute $3\gamma R$. The two valuation perturbations contribute $4E/\gamma$. The two independent-small-draw comparisons contribute $8aN/\gamma$. The relocation and truncation bounds together contribute $Rt+3RtN$.

The remaining term comes from the approximate incentives of the averaged offers.

### Choosing the parameters for one band

Fix the desired finite-table loss $\eta>0$.

First choose $0<\gamma<1$ sufficiently small, followed by $E>0$ sufficiently small, so that
$$
3\gamma R+\frac{4E}{\gamma}<\eta.
$$

The same $\gamma$ and $E$ will work throughout a finite family of erasure bands.

For any proposed upper threshold $b>0$, make the following choices in order.

1. **Mark frequency and truncation.** Set $N=R/b$. Choose $t>0$ sufficiently small that
   $$
   3\gamma R+\frac{4E}{\gamma}+Rt+3RtN<\eta.
   $$
   Choose a natural number
   $$
   K>\frac1t.
   $$
   Then $Kt\geq1$.

2. **Mark rounding.** Choose $\rho>0$ satisfying
   $$
   \rho N\leq E/4.
   $$
   This fixes the finite mark grid $T$.

3. **Rate rounding.** Choose $\Delta>0$ satisfying
   $$
   |T|\Delta R\leq t.
   $$
   This fixes the finite number $J$ of possible rate labels.

4. **Group pruning.** Choose $\ell>0$ satisfying
   $$
   J\ell\leq E/4.
   $$

5. **Weight fluctuations and the lower cutoff.** Choose $\delta>0$ and then $\kappa>0$ sufficiently small, setting
   $$
   a=\kappa\ell.
   $$

The last step requires some care because $\kappa/\delta$ is not jointly continuous at $(0,0)$.

Evaluate the loss at $a=\kappa=0$ with $\delta>0$. The resulting expression is
$$
\mathcal L_0(\delta)
=
3\gamma R+\frac{4E}{\gamma}
+Rt+3RtN+
\frac{(K+2)R\delta}{\gamma}.
$$

This simplified expression has a continuous extension to $\delta=0$, where the preceding choices leave strict slack below $\eta$. Choose a strictly positive $\delta$ small enough that
$$
\mathcal L_0(\delta)<\eta.
$$

Now hold $\delta$ fixed. The full loss with $a=\kappa\ell$ is continuous in the single variable $\kappa$ at zero. Choose $\kappa>0$ sufficiently small that
$$
\mathcal L\leq\eta
$$
and simultaneously
$$
\kappa\ell<\min\{b,t\rho\}.
$$

These choices ensure
$$
0<a<b,\qquad
a\leq t\rho,\qquad
a\leq\kappa\ell.
$$

All numerical requirements of the grouping, relocation, and incentive arguments are now satisfied.

This is the order of choices in `initial_parameters`, `compressionLoss_zero`, `compressionLoss_continuous`, and `exists_bandPlan`.

### Finding a band with small erasure cost

The expected drift estimate from Section 6 is
$$
\mathbb E\|X-W-A\|_1
\leq B(a,b)+2\rho N+J\ell.
$$

The parameter choices ensure that mark rounding, ratio pruning, and group pruning each contribute at most $E/4$. It remains to ensure
$$
B(a,b)\leq E/4.
$$

Define the small-value mean below a cutoff $s$ by
$$
m_{<}(s)=
\sum_i\mathbb E[X_i\mathbf1_{\{X_i<s\}}].
$$

Then
$$
B(a,b)=m_{<}(b)-m_{<}(a).
$$

Starting at $b_0=1$, construct a band plan as above, obtaining a lower cutoff $a_0$. Set $b_1=a_0$, construct another plan, and continue.

For every prescribed finite number of steps, this gives a strictly decreasing sequence
$$
1=b_0>a_0=b_1>a_1=b_2>\cdots>0.
$$

The erasure bands
$$
[a_j,b_j)
$$
are pairwise disjoint, including at their endpoints.

All bands and their numerical parameters are chosen before observing the input table.

Since total expected value is at most $R$,
$$
\sum_j B(a_j,b_j)\leq R.
$$

Among more than $4R/E$ bands, at least one must satisfy
$$
B(a_j,b_j)\leq E/4.
$$

For that band, the coupled approximation has expected drift at most $E$, and every hypothesis needed in the finite-table compression argument holds.

The preparation of the table depends only on its marginal laws and the selected numerical plan. It is common to every starting menu for that table.

### Uniform polynomial constants

For each plan $j$, let
$$
C_j=(|T_j|+1)^{K_j}+1,
\qquad
d_j=K_j.
$$

There are only finitely many plans. Set
$$
C_{\mathrm{fin}}=\max_j C_j,
\qquad
d_{\mathrm{fin}}=\max_j d_j.
$$

For $n\geq1$, the menu constructed using any successful plan satisfies
$$
|M_3|
\leq C_jn^{d_j}
\leq C_{\mathrm{fin}}n^{d_{\mathrm{fin}}}.
$$

The constants $C_{\mathrm{fin}},d_{\mathrm{fin}}$ depend only on $R$ and $\eta$. They are independent of the dimension, the finite grid, all row probabilities, and the starting menu.

These are precisely the roles of `BandPlan.prepare`, `erasure_band_induction`, `uniform_preparation`, and `uniform_finite_products`.

We have proved the finite-product compression statement.

> **Finite-product compression.** For every $R\geq1$ and every prescribed additive error $\eta\in(0,1)$, there exist natural numbers $C,d$ such that every finite independent value table with individual values and total expected value bounded by $R$, and every finite starting menu with prices bounded by $R$, admit a replacement menu of size at most $Cn^d$, with prices still bounded by $R$, earning at least the starting revenue minus $\eta$.

Section 5 transfers this result to arbitrary bounded independent draws. Section 4 transfers it to the original unbounded problem.

The principal dependency chain in the supplied source is
$$
\begin{aligned}
&\texttt{uniform\_preparation}\\
&\quad\Longrightarrow\texttt{uniform\_finite\_products}\\
&\quad\Longrightarrow\texttt{polynomial\_menus\_of\_finite\_products}\\
&\quad\Longrightarrow\texttt{resolution}.
\end{aligned}
$$

In particular, `uniform_finite_products` supplies the explicit finite-product premise of `polynomial_menus_of_finite_products`.

### Final revenue accounting

Return to the normalized unbounded problem, with
$$
\tau=\varepsilon/10.
$$

Let $M_\star$ be the finite near-optimal starting menu, $M_c$ its cheap restriction, $U$ the finite capped replacement obtained from bounded compression, and $U^+$ its extension by the single-good tail offers.

For bounded compression, take the additive tolerance in Section 5 to be
$$
\eta_0=\tau.
$$
The finite-product theorem is then applied with tolerance
$$
\eta=\tau/2.
$$

The selected revenue band, expensive-offer deletion, bounded compression, and erased-law comparison give
$$
\begin{aligned}
\operatorname{Core}_{M_\star}(H)
&\leq\operatorname{Core}_{M_\star}(L)+\tau\\
&\leq\operatorname{Core}_{M_c}(L)+2\tau\\
&\leq\operatorname{Rev}_{\nu_L}(M_c)+2\tau\\
&\leq\operatorname{Rev}_{\nu_L}(U)+3\tau\\
&\leq\operatorname{Core}_U(L)+4\tau.
\end{aligned}
$$

The tail upper bound gives
$$
\mathbb E\left[
p_{M_\star}(V)\mathbf1_{\{\max_iV_i\geq H\}}
\right]
\leq\mathcal R(c,H)+\tau.
$$

The residual recovery result gives
$$
\operatorname{Core}_U(L)+\mathcal R(c,H)
\leq\operatorname{Rev}_\mu(U^+)+3\tau.
$$

Consequently,
$$
\begin{aligned}
1-\tau
&\leq\operatorname{Rev}_\mu(M_\star)\\
&\leq\operatorname{Core}_U(L)+\mathcal R(c,H)+5\tau\\
&\leq\operatorname{Rev}_\mu(U^+)+8\tau.
\end{aligned}
$$

The complete loss accounting is as follows.

| Source of loss | Bound |
|---|---:|
| Initial finite approximation | $\tau$ |
| Selected revenue band | $\tau$ |
| Expensive-offer deletion | $\tau$ |
| Bounded compression | $\tau$ |
| Revenue on erased profiles outside the core | $\tau$ |
| Tail overhead | $\tau$ |
| Residual revenue recovery | $3\tau$ |
| **Total** | **$9\tau$** |

Thus
$$
\operatorname{Rev}_\mu(U^+)
\geq1-9\tau
\geq1-\varepsilon.
$$

Restoring the original monetary scale preserves the approximation ratio and does not increase menu cardinality.

Finally, for $n\geq1$,
$$
C_{\mathrm{fin}}n^{d_{\mathrm{fin}}}+n
\leq
(C_{\mathrm{fin}}+1)n^{d_{\mathrm{fin}}+1}.
$$

The additional single-good offers are therefore absorbed into a polynomial bound whose coefficient and exponent depend only on $\varepsilon$.

Taking
$$
C(\varepsilon)=C_{\mathrm{fin}}+1,
\qquad
d(\varepsilon)=d_{\mathrm{fin}}+1
$$
gives the claimed bound.

The final menu contains the outside option, and all its entries are feasible. The buyer selects a single utility-maximizing offer under the prescribed payment tie rule.

We conclude that
$$
\boxed{
|S|\leq C(\varepsilon)n^{d(\varepsilon)},
\qquad
\operatorname{Rev}_\mu(S)
\geq(1-\varepsilon)\operatorname{OPT}(\mu).
}
$$

This completes the argument. $\square$

## 9. Examples and economic interpretation

Consider $n$ goods with deterministic values
$$
V_i=1.
$$

The values are independent. Individual rationality bounds every payment by $n$, while offering the grand bundle for $n$ achieves that bound under seller-favorable ties.

Thus
$$
\operatorname{OPT}=n,
$$
and two menu entries suffice for exact optimality.

This example illustrates the potential for substantial compression. A separate-selling menu may describe every subset, while a single bundle extracts the full surplus here.

The heterogeneous example in Section 7 illustrates a different aspect of the theorem. Even when goods have different marginal distributions, small-value contributions can be represented through averaged allocations. The allocation assigned to a particular good can depend on the expected economic contribution of other goods in its group.

That example also illustrates the central incentive difficulty. A buyer can prefer the outside option to the averaged offer associated with her own mark profile, despite the positive expected maximum utility of the auxiliary experiment. The proof controls these discrepancies through group fluctuations and independent resampling, then discounts prices to obtain a guarantee on the payment the buyer actually chooses.

Three features of the construction are especially important.

First, extremely large values are handled separately through single-good offers. The seller reserves the allocation capacity needed to preserve the corresponding tail revenue.

Second, only sparse patterns of relatively large values need explicit representation in the bounded menu. The large number of possible small-value realizations enters the calculation of averaged offers without entering their cardinality.

Third, the proof controls the utility of all competing averaged offers through a common fluctuation bound. The number of potential deviations therefore creates no additional factor in the approximation error.

Together, these features permit polynomial menu size for arbitrary independent heterogeneous distributions, including settings where a single bundle performs poorly.

The theorem allows randomized allocations. It establishes an existential guarantee for this class of mechanisms and leaves open which additional restrictions on the offers would permit comparable guarantees.

## 10. Scope, attribution, and limitations

The motivating question is Open Problem 1.6 in Moshe Babaioff, Yannai A. Gonczarowski, and Noam Nisan, [*The Menu-Size Complexity of Revenue Approximation*](https://arxiv.org/pdf/1604.06580#page=4).

This exposition reconstructs the supplied FE-171 argument under its specified pilot scope.

### Interpretation of the unrestricted benchmark

One ambiguity concerns unrestricted menus that admit maximizing choices only on the support of the buyer's distribution.

The formal definition requires seller-favorable maximizing choices at every nonnegative type and a measurable payment function. Under a support-only interpretation, a feasible menu containing zero can be related to this formulation by taking its closure in the finite-dimensional offer space.

Let $M$ be such a menu and $\overline M$ its closure. Feasibility and the outside option are preserved.

For a fixed nonnegative type $v$, every offer with nonnegative utility satisfies
$$
p\leq\sum_i v_i.
$$

Because the outside option is available, maximizing utility over $\overline M$ can therefore be restricted to the compact set
$$
\overline M\cap
\left([0,1]^n\times
\left[0,\sum_i v_i\right]\right).
$$

A utility-maximizing offer exists, and the compact set of utility maximizers contains an offer with largest payment.

Continuity of utility in the offer gives
$$
\sup_{a\in M}u(v;a)
=
\max_{a\in\overline M}u(v;a).
$$

At every type where the original menu already admitted a maximizing choice, closing the menu preserves maximal utility. Its seller-favorable payment can only weakly increase.

It remains to establish payment measurability for the closed menu.

The maximum utility function
$$
U_{\overline M}(v)=\max_{a\in\overline M}u(v;a)
$$
is $1$-Lipschitz in the $\ell^1$ norm, since every feasible offer has this property.

Consider a sequence of nonnegative types $v_k\to v$, and choose seller-favorable maximizing offers
$$
a_k=(x_k,p_k).
$$

The payments satisfy the local bound
$$
0\leq p_k\leq\sum_i(v_k)_i,
$$
so the offers lie in a common compact set.

Take a subsequence along which the payments approach their limit superior, then extract a further convergent subsequence of offers. Its limit $a=(x,p)$ belongs to $\overline M$. Joint continuity of utility and continuity of the maximum utility function give
$$
u(v;a)=U_{\overline M}(v).
$$

The limiting offer is therefore utility-maximizing at $v$. Seller-favorable tie-breaking implies
$$
\limsup_{k\to\infty}p_k
\leq p_{\overline M}(v).
$$

The seller-favorable payment function is upper semicontinuous on the nonnegative orthant, hence Borel measurable. Extending it by zero outside that orthant gives a measurable payment function on the full type space. Select an arbitrary seller-favorable maximizing allocation at each nonnegative type and the outside option elsewhere.

Thus the closed menu satisfies the implementation requirements of the formal benchmark. Whenever the original support-only revenue is well-defined, this closure construction weakly preserves it. Conversely, every menu implementable throughout the nonnegative orthant is admissible under the support-only interpretation.

The two interpretations therefore yield the same revenue supremum under these conditions. This closure argument is an external mathematical justification for the scope interpretation. It is separate from the supplied Lean development.

### What the result establishes

The theorem concerns the number of distinct menu options, including the outside option. It permits the menu to depend on the complete joint distribution, subject to independence of the coordinates.

It assumes finite positive optimal revenue. It does not require bounded support, identical marginal distributions, atomless laws, regularity conditions on virtual values, or finite expected total welfare.

The quantifier order is essential. For every fixed $\varepsilon$, a single coefficient and exponent must work simultaneously for all dimensions and all admissible distributions. The finite families of revenue bands and erasure bands establish this uniformity.

The conclusion is existential. It supplies no practical dependence on $\varepsilon$, computationally efficient construction, bound on numerical precision, or guarantee of short descriptions for individual offers. The number of entries is the sole measure of menu complexity considered here.

The formal argument uses independence essentially in controlling tail interactions, constructing product experiments, and bounding fluctuations. It supplies no corresponding guarantee for general correlated valuations.

The benchmark permits arbitrary feasible lotteries described by marginal allocation probabilities. The construction does not establish the same guarantee for deterministic menus or for buyers allowed to purchase multiple menu entries.

### Formal verification status

The supplied Lean source ends with the declaration

```lean
theorem resolution : PolynomialMenus :=
  polynomial_menus_of_finite_products uniform_finite_products

#print axioms resolution
```

At the source level, the final theorem has no outstanding finite-product compression premise. The preceding declaration `uniform_finite_products` supplies that premise.

Harbor compiled the archived Lean source offline with Lean 4.36.0. The axiom report for `FE171.resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Independent Comparator replay and human technical review remain pending. No priority claim is made.
