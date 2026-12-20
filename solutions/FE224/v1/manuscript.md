# FE-224 · Inclusive pricing under increasing information rents

[Bergemann, Brooks and Morris (2020), p. 1403 and §5](https://cramton.umd.edu/market-design-papers/bergemann-brooks-morris-countering-the-winners-curse.pdf#page=5)

## 1. Result and economic scope

Under the stipulated interpretation of FE-224, uniform allocation combined with the highest report-independent payments permitted by interim individual rationality can be strictly revenue-suboptimal, even in an independent and identically distributed, symmetric common-value environment satisfying increasing information rents.

The counterexample has two risk-neutral bidders and a single indivisible good. Each bidder privately observes a uniformly distributed signal on $[0,1]$. The common value is

$$
v(x,y)=9(x+y-xy)+\max\{x,y\}.
$$

The optimal revenue among mechanisms whose allocations are independent of each bidder's own report is $5$. A symmetric mechanism with three report classes, report-dependent rationing, and class-dependent unconditional payments achieves

$$
R=\frac{451}{90}
=5+\frac1{90}>5.
$$

The mechanism always allocates the good, is Bayesian incentive compatible against every unilateral misreport, and satisfies interim individual rationality for every signal.

The strength of the counterexample lies in its combination of symmetry and the breadth of the benchmark comparison. Both bidders have identical signal distributions and face the same mechanism. The revenue bound for report-independent allocations holds even when the comparison mechanisms use asymmetric allocation shares and arbitrary jointly integrable transfers.

Because the proposed optimality statement is universal over $N\geq 2$, a valid two-bidder counterexample suffices to disprove it. The terminal Lean declaration, `resolution`, assembles the economic primitives, admissibility of the constructed mechanism, attainment of the benchmark bound, and the strict revenue comparison.

## 2. Economic primitives

Let $X,Y$ be independent random variables, each uniformly distributed on the compact interval $[0,1]$. Each bidder's density and cumulative distribution function on this interval are

$$
f(x)=1,\qquad F(x)=x.
$$

The distribution therefore has a strictly positive, bounded, continuous density. Independence ensures that a bidder's conditional distribution of the opponent's signal equals the unconditional uniform distribution.

In the formalization, `prior` is Lebesgue measure restricted to $[0,1]$, while `joint` is its product with itself. The declarations `prior_probability`, `iid_rectangle`, `prior_density`, `density_regular`, and `cdf_eq` establish the relevant distributional properties.

### Common value and regularity

The realized value of the good to either bidder is

$$
v(x,y)=9(x+y-xy)+\max\{x,y\}.
$$

This function is symmetric in its arguments. It is bounded because

$$
x+y-xy=1-(1-x)(1-y)\in[0,1]
$$

on the signal domain, and $\max\{x,y\}\in[0,1]$. Thus

$$
0\leq v(x,y)\leq 10.
$$

For $z\geq x$, the difference

$$
v(z,y)-v(x,y)
=
9(z-x)(1-y)+\max\{z,y\}-\max\{x,y\}
$$

is nonnegative. Symmetry establishes monotonicity in the second coordinate as well.

Continuity follows directly from the formula. The function is piecewise continuously differentiable, with polynomial expressions on the two regions $x\leq y$ and $x\geq y$. The only interior boundary between those regions is the diagonal.

These properties correspond to `value_symm`, `value_bounds`, `value_mono_left`, `value_mono_right`, `value_continuous`, and `value_piecewise`.

### Increasing information rents

The stipulated information-rent condition compares bidders' marginal values after weighting them by their respective inverse hazard rates. Under the uniform distribution, that weight is $1-x$.

Suppose $x>y$. On this region,

$$
\partial_x v(x,y)=9(1-y)+1,
\qquad
\partial_y v(x,y)=9(1-x).
$$

Consequently,

$$
\begin{aligned}
&(1-x)\partial_x v(x,y)
 -(1-y)\partial_y v(x,y)\\
&=(1-x)\bigl[9(1-y)+1\bigr]
  -(1-y)9(1-x)\\
&=1-x\\
&\geq 0.
\end{aligned}
$$

The inequality is strict whenever $y<x<1$. Symmetry supplies the corresponding ordering when $y>x$.

Economically, the value function combines two components. The component $9(x+y-xy)$ gives exactly equal inverse-hazard-weighted marginal values to the two bidders. The maximum component adds a marginal contribution to the bidder with the higher signal. This construction satisfies the required information-rent ordering while retaining substantial variation in the value of winning against different opponent types.

The calculation is established by `rent_gap`, with the inequality itself given by `increasing_rents`. The declaration `uniform_primitives` packages it together with the distributional and value-function assumptions.

## 3. Mechanism design problem

A direct mechanism assigns bidder $i$ an allocation probability $q_i$ and charges an expected transfer $t_i$ as functions of the submitted reports.

Using the formalization's convention that each bidder's own report occupies the first coordinate, full allocation requires

$$
q_1(r,s)\geq0,\qquad q_2(s,r)\geq0,
\qquad q_1(r,s)+q_2(s,r)=1.
$$

Since the bidders share the same nonnegative realized value, every fully allocating mechanism achieves the efficient realized allocative surplus $v(x,y)$.

A bidder with true signal $x$ who reports $r$, while the opponent reports truthfully, obtains interim expected utility

$$
U_i(x,r)=
\int_0^1
\bigl[q_i(r,y)v(x,y)-t_i(r,y)\bigr]\,dy.
$$

Bayesian incentive compatibility requires

$$
U_i(x,x)\geq U_i(x,r)
\qquad
\text{for every }x,r\in[0,1].
$$

Interim individual rationality requires

$$
U_i(x,x)\geq0
\qquad
\text{for every }x\in[0,1].
$$

The seller's objective is expected total transfers under truthful reporting.

These definitions appear as `FullAllocation`, `interim`, `BIC`, `InterimIR`, `TransferOK`, and `expectedTotal`. The structure `Admissible` collects the feasibility, transfer integrability, incentive, and participation conditions.

The symmetry declaration `interim_second` justifies using the same utility expression for both bidders. The declaration `expectedTotal_eq` connects expected total transfers in the original ordering of coordinates with the sum of the two own-coordinate-first revenue integrals.

## 4. The report-independent revenue benchmark

First calculate the expected common value conditional on a bidder's signal:

$$
m(x)=\mathbb E[v(x,Y)].
$$

Using

$$
v(x,y)=10y+9x(1-y)+(x-y)_+,
$$

where $z_+=\max\{z,0\}$, we obtain

$$
\begin{aligned}
m(x)
&=\int_0^1
\bigl[10y+9x(1-y)+(x-y)_+\bigr]\,dy\\
&=5+\frac92x+\frac12x^2.
\end{aligned}
$$

In particular, $m(0)=5$, and $m$ is increasing on the signal domain. This identity is `mean_value`.

### Constant allocation shares

Suppose a bidder receives a constant allocation probability $c\in[0,1]$ and pays a constant amount $p$. Interim utility is

$$
U(x,r)=c\,m(x)-p.
$$

All reports produce the same utility, so Bayesian incentive compatibility holds immediately. Interim individual rationality holds precisely when

$$
p\leq c\,m(0)=5c.
$$

The highest feasible constant payment is therefore $5c$.

For constant shares $c,d\geq0$ satisfying $c+d=1$, the maximum total revenue from these payments is

$$
5c+5d=5.
$$

The uniform lottery corresponds to $c=d=1/2$, with a payment of $5/2$ from each bidder. Equivalently, the mechanism can charge a price of $5$ exclusively to the randomly selected winner. Risk neutrality makes the two payment arrangements equivalent in expected utility.

These conclusions are established by `flat_payoff`, `flat_ir_iff`, `flat_attains`, `flat_pair_attains`, and `uniform_benchmark`.

### Why own-report independence implies constant shares

The stronger benchmark permits each bidder's allocation to depend on the opponent's report. Assume

$$
q_1(r,s)=a(s),
\qquad
q_2(s,r)=b(r).
$$

Full allocation implies

$$
a(s)+b(r)=1
\qquad
\text{for every }r,s\in[0,1].
$$

Fixing $r$ shows that $a$ must be constant. Fixing $s$ then shows that $b$ must also be constant.

Thus both allocation probabilities are constant shares, although their levels may differ across bidders. This argument specifically exploits the two-bidder feasibility equation.

The declaration `independent_is_fixed` formalizes this step, starting from `OwnIndependent`.

### Arbitrary transfer rules

It remains to establish that more general payments cannot improve the benchmark.

Consider a bidder with constant allocation share $c$ and an arbitrary jointly integrable transfer rule $t(r,y)$. Define the interim expected payment

$$
P(r)=\int_0^1t(r,y)\,dy
$$

where the payment section is integrable. At such reports, utility is

$$
U(x,r)=c\,m(x)-P(r).
$$

For any two reports $r,x$ with integrable payment sections, incentive compatibility for true type $r$ implies

$$
c\,m(r)-P(r)
\geq c\,m(r)-P(x),
$$

and hence $P(r)\leq P(x)$. Individual rationality for type $x$ gives

$$
P(x)\leq c\,m(x).
$$

Combining these inequalities yields

$$
P(r)\leq c\,m(x).
$$

An important technical issue is that joint integrability guarantees integrability of payment sections only almost everywhere. In particular, the report-zero payment section may be exceptional. The proof therefore establishes the bound using a positive-measure neighborhood of zero.

Suppose an integrable payment section has expected payment $p>5c$. Set

$$
\delta=\min\left\{1,\frac{p-5c}{10}\right\}>0.
$$

For every $x\in[0,\delta]$,

$$
m(x)\leq5+5x.
$$

Since $0\leq c\leq1$,

$$
\begin{aligned}
c\,m(x)
&\leq5c+5x\\
&\leq5c+\frac{p-5c}{2}\\
&<p.
\end{aligned}
$$

Every integrable payment section in this interval would therefore contradict the incentive and participation inequalities. But the interval has positive probability, and Fubini's theorem guarantees integrable sections almost everywhere. This is impossible.

Consequently, expected payment is bounded by $5c$ almost everywhere. Integrating establishes the bidder's revenue bound, and summing across both bidders gives

$$
R\leq5(c+d)=5.
$$

This argument is the substance of `fixed_payoff`, `fixed_upper`, and `independent_bound`. Together with attainment by constant payments, it establishes the exact optimal revenue across all admissible own-report-independent allocations.

## 5. The three-class counterexample

Partition reports into three classes,

$$
L=[0,1/3),\qquad
M=[1/3,2/3),\qquad
H=[2/3,1].
$$

Both bidders face the same allocation matrix, with rows corresponding to their own report classes and columns to the opponent's report class,

$$
Q=
\begin{pmatrix}
1/2&3/5&0\\
2/5&1/2&1\\
1&0&1/2
\end{pmatrix}.
$$

The associated unconditional fees are

$$
p_L=\frac{23}{18},\qquad
p_M=\frac{139}{36},\qquad
p_H=\frac{107}{45}.
$$

These are the definitions `tier`, `weight`, `fee`, `alloc`, and `charge`.

Every matrix entry is a valid probability, and

$$
Q_{jk}+Q_{kj}=1
$$

for any report classes $j,k$. Thus the good is allocated with probability one at every report profile. This is verified by `allocation_feasible`.

The mechanism offers three distinct lotteries over opponent signals.

| Report class | Interim winning probability | Unconditional fee |
|---|---:|---:|
| Low | $11/30$ | $23/18$ |
| Middle | $19/30$ | $139/36$ |
| High | $1/2$ | $107/45$ |

The middle class has the largest winning probability and the highest fee. The high class receives a smaller winning probability, concentrated on low opponent signals. This distinction matters because the marginal impact of a bidder's own signal on the common value varies with the opponent's signal.

For example, a bidder reporting middle wins with certainty against a high report, while a bidder reporting high wins with certainty against a low report. The mechanism screens bidders through the composition of their winning events as well as their overall chances of winning.

The prices are calibrated so that truthful report classes maximize interim expected utility.

## 6. Deriving the interim utilities

For a true type $x$, define the gross value integral over an opponent-signal band $[a,b]$ by

$$
B(x;a,b)=\int_a^b v(x,y)\,dy.
$$

The value decomposition used earlier gives

$$
\begin{aligned}
B(x;a,b)
={}&5(b^2-a^2)\\
&+9x\left[(b-a)-\frac{b^2-a^2}{2}\right]\\
&+\frac{(x-a)_+^2-(x-b)_+^2}{2}.
\end{aligned}
$$

The final term follows by integrating $(x-y)_+$. The declaration `band` defines this closed form. The declarations `integral_band_left` and `integral_band_right` establish the formula on intervals lying on either side of $x$. The general declaration `integral_band` handles an interval crossing $x$ by splitting it at that point.

Let

$$
B_L(x)=B(x;0,1/3),\quad
B_M(x)=B(x;1/3,2/3),\quad
B_H(x)=B(x;2/3,1).
$$

The utility from reporting class $j$ is therefore

$$
U_j(x)=
Q_{jL}B_L(x)+Q_{jM}B_M(x)+Q_{jH}B_H(x)-p_j.
$$

This expression is `net x j`.

The correspondence between this algebraic expression and economic expected utility is essential. The declaration `tier_expectation` proves that integration over the prior can be decomposed into the three report classes and establishes the required integrability. The declarations `row_gross` and `interim_eq_net` then establish

$$
U(x,r)=U_{\operatorname{tier}(r)}(x).
$$

The incentive problem consequently reduces to comparing three explicit real-valued functions.

## 7. Bayesian incentive compatibility

Define the adjacent utility differences

$$
D_{ML}(x)=U_M(x)-U_L(x)
$$

and

$$
D_{HM}(x)=U_H(x)-U_M(x).
$$

Substituting the allocation weights and fees into the band integrals and collecting terms gives

$$
D_{ML}(x)=
\frac{(x-\frac13)(\frac53-x)}{20}
+\frac{11}{20}(x-\tfrac23)_+^2.
$$

This is `gap_mid_low`.

Since $5/3-x>0$ throughout the signal domain, the difference is negative for $x<1/3$, zero at $x=1/3$, and positive for $x>1/3$.

The other difference, established by `gap_high_mid`, is

$$
D_{HM}(x)=
-\frac{73}{180}
+\frac{x}{2}
+\frac{3x^2}{10}
-\frac{11}{20}(x-\tfrac13)_+^2.
$$

For $0\leq x<1/3$, the positive terms are bounded above by

$$
\frac16+\frac1{30},
$$

so $D_{HM}(x)<0$.

For $x\geq1/3$, expansion and factorization yield

$$
D_{HM}(x)=
\frac{(x-\frac23)(\frac{14}{5}-x)}{4}.
$$

Because $14/5-x>0$ on $[0,1]$, this difference is negative below $2/3$, zero at $2/3$, and positive above $2/3$.

The adjacent comparisons give the full set of truthful incentives.

- If $x<1/3$, then $U_L(x)\geq U_M(x)\geq U_H(x)$.
- If $1/3\leq x<2/3$, then $U_M(x)\geq U_L(x)$ and $U_M(x)\geq U_H(x)$.
- If $x\geq2/3$, then $U_H(x)\geq U_M(x)\geq U_L(x)$.

The cutoff types are indifferent between their adjoining classes. The mechanism assigns $1/3$ to the middle class and $2/3$ to the high class, both of which maximize utility at their respective cutoffs.

The declaration `best_tier` proves these comparisons for every possible report class. Together with `net_truthful` and `interim_eq_net`, it implies `alloc_bic`.

The complete argument establishes global Bayesian incentive compatibility, including deviations that cross both report thresholds.

## 8. Interim individual rationality and revenue

The low-class fee exhausts the lowest type's gross expected utility. Indeed,

$$
B_L(0)=\frac59,\qquad B_M(0)=\frac53,
$$

so

$$
U_L(0)
=
\frac12\frac59+\frac35\frac53-\frac{23}{18}
=0.
$$

Since the value function is increasing in $x$ and the allocation probabilities are nonnegative, the gross payoff from the low-class lottery is increasing in true type. Every type can therefore secure nonnegative interim utility by selecting the low class.

The formal proof `net_ir` establishes this directly through the identity

$$
U_L(x)=
\frac{43}{20}x+\frac{x^2}{4}
+\frac{(x-\frac13)_+^2}{20}
-\frac3{10}(x-\tfrac23)_+^2.
$$

Because $0\leq(x-2/3)_+\leq x$, we have

$$
U_L(x)
\geq\frac{43}{20}x-\frac{x^2}{20}
\geq0.
$$

Incentive compatibility implies that truthful utility is at least $U_L(x)$. This proves interim individual rationality for every type, as recorded in `alloc_ir`.

Each class occurs with probability $1/3$ under truthful reporting. Expected revenue is therefore

$$
\begin{aligned}
R
&=\frac23(p_L+p_M+p_H)\\
&=\frac23
\left(
\frac{23}{18}
+\frac{139}{36}
+\frac{107}{45}
\right)\\
&=\frac{451}{90}.
\end{aligned}
$$

The declarations `fee_mean`, `revenue_arithmetic`, `charge_revenue`, and `three_class_revenue` establish this calculation at the relevant levels of the formalization.

Since

$$
\frac{451}{90}-5=\frac1{90}>0,
$$

the mechanism strictly outperforms every admissible own-report-independent allocation with its best feasible payments.

## 9. Relationship to a common posted winner price

The constructed allocation cannot be implemented through a single common price paid whenever a bidder wins.

Suppose the seller charges the winner $p$. The interim expected payment from reporting class $j$ becomes $p\,a_j$, where

$$
(a_L,a_M,a_H)=
\left(\frac{11}{30},\frac{19}{30},\frac12\right).
$$

Write $G_j(x)$ for the gross expected utility from class $j$. The cutoff indifferences under the constructed fee schedule imply

$$
G_M(1/3)-G_L(1/3)
=p_M-p_L=\frac{31}{12}
$$

and

$$
G_H(2/3)-G_M(2/3)
=p_H-p_M=-\frac{89}{60}.
$$

Bayesian incentive compatibility at $x=1/3$ requires

$$
\frac{31}{12}
\geq p(a_M-a_L)
=\frac4{15}p.
$$

Hence

$$
p\leq\frac{155}{16}.
$$

At $x=2/3$, incentive compatibility requires

$$
-\frac{89}{60}
\geq p(a_H-a_M)
=-\frac2{15}p,
$$

which implies

$$
p\geq\frac{89}{8}.
$$

These inequalities are incompatible because

$$
\frac{89}{8}>\frac{155}{16}.
$$

The declarations `allocation_mean`, `winner_payoff`, and `no_single_winner_price` establish this result.

Thus the counterexample uses a broader mechanism class with report-dependent rationing and unconditional fees. For example, at the truthful signal profile $(1/2,5/6)$, the middle-type bidder receives the good with certainty, while the high-type bidder pays $107/45$ and receives zero realized allocation utility. Such an outcome is compatible with interim participation, which evaluates expected utility before learning the opponent's signal.

## 10. Attribution, formal integrity, and limitations

The economic question is attributed to Dirk Bergemann, Benjamin Brooks, and Stephen Morris, *Countering the Winner’s Curse* (2020), particularly the introduction, Theorem 2, and §5, as specified in FE-224. The exact paper-specific definition of inclusive posted pricing and the full hypotheses of the cited theorem remain unverified in the offline research context. The demonstrated result concerns the interpretation explicitly stipulated in FE-224. Its applicability to the paper's theorem remains conditional on examining the original argument. [DOI: 10.3982/TE3797](https://doi.org/10.3982/TE3797)

Several qualifications delimit the mathematical conclusion.

- The construction establishes strict suboptimality of the report-independent benchmark. The globally revenue-maximizing admissible mechanism remains undetermined.
- Symmetry is fully incorporated into the counterexample. The benchmark comparison additionally permits asymmetric mechanisms.
- The construction satisfies interim individual rationality and Bayesian incentive compatibility. Stronger participation requirements or alternative incentive concepts would require a separate analysis.
- The value function satisfies the stipulated piecewise differentiability requirement. A globally continuously differentiable version would require additional construction.

There is also a formal modeling qualification. Lean's integral is totalized, so the definition of `Admissible` alone does not guarantee the existence of ordinary finite interim expectations at every report. The exhibited mechanism resolves this issue through `alloc_interim_integrable`, `FiniteInterim`, `alloc_measurable`, and `charge_measurable`. The general benchmark bound uses almost-everywhere integrability from Fubini's theorem, making it valid even in the presence of exceptional payment sections.

Harbor compiled the final Lean proof. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review is pending.
