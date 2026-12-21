# FE-266 · How many prizes should a risk-taking contest award?

*Checked in Lean 4.36.0 · Human review pending*

*An exact counterexample to the lower-cutoff conjecture under positive drift*

## 1. The question and its resolution

Consider a contest in which participants can influence the distribution of their performance by choosing when to stop a stochastic process. An organizer has a fixed prize budget and cares about the performance of a particular rank. How widely should the organizer distribute the budget?

A natural conjecture is that an organizer interested in the $k$th highest performance should be able to achieve the optimum by awarding equal prizes to at least $k$ contestants. For instance, an organizer interested in the runner-up's performance might reasonably expect that rewarding at least two contestants is optimal.

Under the stipulated positive-drift equilibrium distribution, this conjecture is false.

**Theorem (negative resolution of the lower-cutoff conjecture).** There exist admissible contest parameters for which every equal-prize cutoff awarding at least as many prizes as the target rank is strictly dominated, in the organizer's objective, by a feasible prize vector.

Specifically, take
$$
\boxed{
n=4,\qquad k=2,\qquad
x_0=\log\frac{400}{301},\qquad
\sigma=1,\qquad \mu=\frac12.
}
$$
Write $V_j$ for the expected second-highest equilibrium performance when the first $j$ contestants receive equal prizes. Then
$$
\boxed{\max\{V_2,V_3\}<\frac{79}{200}<V_1.}
$$

Thus an organizer concerned with the second-highest performance can strictly improve upon either eligible cutoff by awarding the entire prize budget to the winner.

The proof uses a finite collection of exact polynomial inequalities and rational integrals. Its central observation is that the nonlinear equilibrium transformation can make the upper tail of performance sufficiently valuable for a concentrated prize scheme to outperform more widely distributed prizes, even when the organizer values the runner-up.

The formal conclusion is `FE266.resolution : ¬ LowerCutoffConjecture`.

## 2. Economic environment

### 2.1 Contestants and prizes

There are $n\geq 2$ contestants. Contestant $i$ privately observes an independent Brownian motion with drift $\mu$, volatility $\sigma$, and initial wealth $x_0$, absorbed upon reaching zero. Before absorption, the process has dynamics
$$
dX_t^i=\mu\,dt+\sigma\,dW_t^i,
\qquad X_0^i=x_0.
$$

Contestants choose stopping times. Their stopped values determine their performances, with higher values receiving better ranks.

The organizer selects a prize vector
$$
R=(R_1,\ldots,R_n)
$$
from the feasible set
$$
\mathcal R_n=
\left\{
R\in\mathbb R^n:
R_1\geq\cdots\geq R_n=0,\quad
\sum_{i=1}^nR_i=1
\right\}.
$$

The ordering and zero last prize imply nonnegativity. The unit-sum restriction fixes the prize budget, so the organizer's decision concerns its distribution across ranks.

A **cutoff of size $j$** is the prize vector
$$
R_i^{(j)}=
\begin{cases}
1/j,&i\leq j,\\
0,&i>j,
\end{cases}
\qquad 1\leq j\leq n-1.
$$

The case $j=1$ is winner-take-all. Larger cutoffs share the budget equally among a greater number of contestants.

The admissible parameters satisfy
$$
1\leq k\leq n-1,\qquad x_0>0,\qquad \sigma>0,
$$
and
$$
0<\mu<
\frac{\sigma^2}{2x_0}\log\frac{n}{n-1}.
\tag{1}
$$

These primitives correspond to `Prize`, `Admissible`, `Feasible`, and `cutoff`. The Lean representation indexes prize coordinates from zero, while economic ranks and cutoff sizes begin at one.

### 2.2 The stipulated equilibrium distribution

For a feasible prize vector, define
$$
g_R(y)=
\sum_{i=1}^n
R_i\binom{n-1}{i-1}
y^{n-i}(1-y)^{i-1},
\qquad y\in[0,1].
\tag{2}
$$

This polynomial has a direct economic interpretation. Consider a performance at quantile $y$ of the common distribution. Each of the other $n-1$ contestants exceeds that performance with probability $1-y$. Under independence, the probability that exactly $i-1$ rivals exceed it is
$$
\binom{n-1}{i-1}y^{n-i}(1-y)^{i-1}.
$$
Weighting these rank probabilities by the corresponding prizes gives $g_R(y)$.

One can check monotonicity before using the quantile representation. Differentiation and reindexing the adjacent terms give
$$
g'_R(y)=(n-1)\sum_{i=1}^{n-1}(R_i-R_{i+1})\binom{n-2}{i-1}y^{n-1-i}(1-y)^{i-1}\geq0 .
$$
Each prize difference is nonnegative. The increasing transformation below therefore gives a nondecreasing quantile. This general observation explains the model. The formal comparison needs only the three particular cutoffs.

Introduce the exposure parameter
$$
\lambda=n\left(1-e^{-2\mu x_0/\sigma^2}\right)
$$
and the function
$$
L(z)=-\log(1-z).
$$

The equilibrium performance quantile stipulated in the question can then be written as
$$
Q_R(y)=\frac{\sigma^2}{2\mu}L\bigl(\lambda g_R(y)\bigr).
\tag{3}
$$

Indeed, expanding the logarithm's argument gives exactly
$$
Q_R(y)=
-\frac{\sigma^2}{2\mu}
\log\left(
1+n\left(e^{-2\mu x_0/\sigma^2}-1\right)g_R(y)
\right).
$$

Condition (1) implies $0<\lambda<1$. To see this, exponentiate the strict upper bound on $2\mu x_0/\sigma^2$ to obtain
$$
e^{-2\mu x_0/\sigma^2}>\frac{n-1}{n}.
$$
Moreover, the binomial weights in (2) sum to one. Since feasible prizes belong to $[0,1]$, we have $0\leq g_R(y)\leq1$. The logarithm therefore has a strictly positive argument throughout the relevant support.

For independent uniforms $U_1,\ldots,U_n$, the stipulated equilibrium performances are
$$
Y_i=Q_R(U_i).
$$

The corresponding declarations are `g`, `negLog`, `exposure`, `performance`, and `performance_formula`. The last declaration establishes the algebraic equivalence between the two representations of the performance law.

### 2.3 The organizer's objective and the quantifiers

Let
$$
Y_{[1]}\geq Y_{[2]}\geq\cdots\geq Y_{[n]}
$$
denote the descending order statistics. The organizer maximizes
$$
V(R)=\mathbb E[Y_{[k]}].
$$

The conjecture asks whether every admissible parameter tuple admits some $j\in\{k,\ldots,n-1\}$ satisfying
$$
V(R)\leq V(R^{(j)})
\qquad\text{for every }R\in\mathcal R_n.
\tag{4}
$$

The declarations `orderValue`, `iidMean`, and `objective` implement the descending order statistic, iterated independent-uniform expectation, and resulting objective. The declaration `LowerCutoffConjecture` combines these with the required quantifiers.

An important interpretive distinction concerns ties among prize designs. Equation (4) permits other designs to attain the same objective. It requires only one eligible cutoff to be a global maximizer.

Consequently, a counterexample must rule out every eligible cutoff, including those that might share the maximum. A single feasible challenger strictly outperforming all of them is sufficient. Establishing the challenger's global optimality is unnecessary.

## 3. The four-contestant example

Take the parameters displayed in Section 1. Since
$$
1<\frac{400}{301}<\frac43,
$$
we obtain
$$
0<x_0<\log\frac43.
$$
For $\sigma=1$ and $\mu=1/2$, this is precisely the strict drift restriction in (1).

The scale factor in (3) is one, and the exposure is
$$
\begin{aligned}
\lambda
&=4\left(1-e^{-\log(400/301)}\right)\\
&=4\left(1-\frac{301}{400}\right)
=\frac{99}{100}.
\end{aligned}
$$

Thus the example lies strictly inside the admissible region, with exposure close to its upper boundary.

These calculations are recorded in `wealth_pos`, `example_admissible`, `example_exposure`, and `example_performance`.

There are three possible cutoff designs.

| $j$ | Prize vector $R^{(j)}$ | Eligible under the conjecture? |
|---:|---|---|
| 1 | $(1,0,0,0)$ | No |
| 2 | $(1/2,1/2,0,0)$ | Yes |
| 3 | $(1/3,1/3,1/3,0)$ | Yes |

Winner-take-all remains a feasible competitor in the organizer's unrestricted optimization problem, as established by `first_feasible`.

Writing $g_j=g_{R^{(j)}}$, equation (2) gives
$$
\begin{aligned}
g_1(y)&=y^3,\\
g_2(y)&=\frac12\left[y^3+3y^2(1-y)\right]
=\frac32y^2-y^3,\\
g_3(y)&=\frac13\left[y^3+3y^2(1-y)+3y(1-y)^2\right]\\
&=y-y^2+\frac13y^3.
\end{aligned}
\tag{5}
$$

These are `g_first`, `g_second`, and `g_third`.

Each polynomial vanishes at zero. Their derivatives are
$$
3y^2,\qquad 3y(1-y),\qquad (1-y)^2,
$$
respectively, and hence are nonnegative on $[0,1]$. Their endpoint values are
$$
g_1(1)=1,\qquad g_2(1)=\frac12,\qquad
g_3(1)=\frac13.
\tag{6}
$$

Set $a=99/100$ and write
$$
f_j(y)=L(ag_j(y)).
$$
Each $f_j$ is continuous and nondecreasing on $[0,1]$.

The declarations `Curve`, `curve_one`, `curve_two`, `curve_three`, `Curve.bounds`, `Curve.lt_one`, `Curve.pay_cont`, and `Curve.pay_mono` establish the properties needed for integration and ranking.

### Economic intuition

The equilibrium transformation is increasing and strictly convex:
$$
L'(z)=\frac1{1-z},\qquad
L''(z)=\frac1{(1-z)^2}.
$$

Winner-take-all generates substantially greater performance at sufficiently high quantiles. For example,
$$
f_1(1)=\log 100,
\qquad
f_2(1)=\log\frac{200}{101},
\qquad
f_3(1)=\log\frac{100}{67}.
$$

At lower quantiles, spreading the prizes can generate higher performance. The comparison therefore depends on both the nonlinear transformation and the distribution of the target order statistic. Endpoint comparisons alone cannot establish the result, particularly because the second-highest uniform draw has density approaching zero at the upper endpoint.

The proof must demonstrate that the upper-quantile gains outweigh the losses elsewhere.

## 4. From independent performances to a rank integral

The first indispensable mathematical bridge converts the original four-dimensional expectation into a one-dimensional integral.

For every continuous, nondecreasing $f$ on $[0,1]$, the relevant identity is
$$
\mathbb E\!\left[
\text{second largest of }
f(U_1),\ldots,f(U_4)
\right]
=
\int_0^1 12y^2(1-y)f(y)\,dy.
\tag{7}
$$

Monotonicity allows the transformation to commute with ranking, including equality cases. In particular, the second-highest transformed value is $f$ evaluated at the second-highest uniform draw.

One familiar derivation observes that the second-highest uniform is at most $y$ precisely when at most one draw exceeds $y$. Its distribution function is therefore
$$
y^4+4(1-y)y^3=4y^3-3y^4,
$$
whose derivative is $12y^2(1-y)$.

The supplied proof derives the same identity directly from the recursive order statistic and iterated integrals. This derivation makes explicit the connection to the formal objective.

### 4.1 Integrating an additional draw

For continuous $f$ on $[0,1]$ and $0\leq t\leq1$, define the operator
$$
(Bf)(t)=tf(t)+\int_t^1f(u)\,du.
$$
Splitting the integral at $t$ gives
$$
\int_0^1f(\max\{x,t\})\,dx=(Bf)(t).
\tag{8}
$$

Suppose the two highest existing observations satisfy $0\leq a\leq b\leq1$. After adding $x\in[0,1]$, the new second-highest observation is
$$
s(x)=\max\{\min\{x,b\},a\}.
$$
The new maximum is $m(x)=\max\{x,b\}$.

Integration over the three regions determined by $a$ and $b$ yields
$$
\int_0^1f(s(x))\,dx
=(Bf)(a)+f(b)-(Bf)(b).
\tag{9}
$$

Combining (8) and (9), for any scalar $d$,
$$
\begin{aligned}
&\int_0^1\left[
(Bf)(s(x))
+d\bigl(f(m(x))-(Bf)(m(x))\bigr)
\right]dx\\
&\quad=(B^2f)(a)
+(d+1)\bigl((Bf)(b)-(B^2f)(b)\bigr).
\end{aligned}
\tag{10}
$$

Here $B^r$ denotes repeated application of the operator.

These identities are `mean_max`, `mean_clamped`, and `mean_pair`. The declaration `order_four_map` establishes the required compatibility of ranking with a monotone transformation.

For clarity, let $x,y,z,w$ be the four independent uniforms, integrated in that order. Applying (9) to the first integration and then (10) successively gives, after integrating $x,y$,
$$
(B^2f)(\min\{z,w\})
+2\left[(Bf)(\max\{z,w\})-(B^2f)(\max\{z,w\})\right].
$$

Integrating $z$ gives
$$
(B^3f)(0)+3\bigl((B^2f)(w)-(B^3f)(w)\bigr).
$$

Finally, since $(Bh)(0)=\int_0^1h(u)\,du$, integrating $w$ gives
$$
4(B^3f)(0)-3(B^4f)(0).
\tag{11}
$$

The successive steps appear in `condition_three`, `condition_two`, `condition_one`, and `fourDraw_boost`.

### 4.2 Recovering the density

For each nonnegative integer $r$, define
$$
M_r(f)=\int_0^1(r+1)y^rf(y)\,dy.
$$

The key identity is
$$
M_r(Bf)=M_{r+1}(f).
\tag{12}
$$
To prove it, differentiate
$$
H(y)=y^{r+1}\int_y^1f(u)\,du.
$$
The product rule gives
$$
H'(y)
=(r+1)y^r(Bf)(y)-(r+2)y^{r+1}f(y).
$$
Since $H(0)=H(1)=0$, integration proves (12).

Together with $(Bf)(0)=M_0(f)$, this yields
$$
(B^3f)(0)=M_2(f),\qquad
(B^4f)(0)=M_3(f).
$$
Substituting into (11) produces
$$
4M_2(f)-3M_3(f)
=\int_0^1(12y^2-12y^3)f(y)\,dy,
$$
which proves (7).

The corresponding declarations are `maxMean_zero`, `maxMean_boost`, and `fourDraw_density`. The extension `fourDraw_density_on` applies this argument to functions defined economically on $[0,1]$ by composing them with
$$
c(x)=\max\{0,\min\{x,1\}\}.
$$
This continuous, nondecreasing extension agrees with the original function throughout the integration domain.

Consequently, `example_objective` establishes the exact reduction
$$
\boxed{
V_j=\int_0^1 12y^2(1-y)L(ag_j(y))\,dy.
}
\tag{13}
$$

Continuity ensures integrability, and the derivation requires no assumption about the logarithm outside its economically relevant domain.

## 5. Polynomial bounds for the logarithm

The second indispensable bridge replaces the transcendental integrands by polynomials whose weighted integrals can be evaluated exactly.

Define
$$
P(z)=z+\frac{z^2}{2}+z^4,
\qquad
Q(z)=\frac{26z+6z^2+24z^3}{25}.
$$

We claim that
$$
P(z)\leq L(z)\qquad(0\leq z<1)
\tag{14}
$$
and
$$
L(z)\leq Q(z)\qquad(0\leq z\leq1/2).
\tag{15}
$$

For the lower bound, direct differentiation gives
$$
\begin{aligned}
(L-P)'(z)
&=\frac1{1-z}-(1+z+4z^3)\\
&=\frac{z^2(1-2z)^2}{1-z}\geq0.
\end{aligned}
$$
Because $L(0)=P(0)=0$, monotonicity proves (14).

For the upper bound,
$$
\begin{aligned}
(Q-L)'(z)
&=\frac{26+12z+72z^2}{25}-\frac1{1-z}\\
&=\frac{(1-2z)(1-6z)^2}{25(1-z)}
\geq0
\end{aligned}
$$
on $[0,1/2]$. Again, equality at zero proves (15).

The derivative factorizations provide global inequalities on the stated intervals. There is no truncation remainder requiring numerical estimation.

The declarations `negLog_deriv`, `lowerPoly_deriv`, `upperPoly_deriv`, and `monotoneOn_of_certificate` supply the calculus underlying `lowerPoly_le_negLog` and `negLog_le_upperPoly`.

The asymmetry of the domains is crucial. By (6),
$$
0\leq ag_1(y)<1,
$$
while
$$
0\leq ag_2(y)\leq\frac{99}{200}<\frac12,
\qquad
0\leq ag_3(y)\leq\frac{33}{100}<\frac12.
$$

Thus the lower polynomial applies everywhere to winner-take-all, and the upper polynomial applies everywhere to both eligible cutoffs.

Write
$$
\mathcal M(h)=\int_0^1 12y^2(1-y)h(y)\,dy.
$$
Since the weight is nonnegative, integration preserves pointwise inequalities. We obtain
$$
V_1\geq\mathcal M(P(ag_1)),
\qquad
V_j\leq\mathcal M(Q(ag_j)),\quad j=2,3.
\tag{16}
$$

This step corresponds to `rankMean_mono`, `rank_first_gt`, and `rank_upper`.

## 6. Exact rational evaluation

All remaining calculations reduce to moments of the target rank distribution. For every nonnegative integer $m$,
$$
\begin{aligned}
\mathcal M(y^m)
&=12\int_0^1(y^{m+2}-y^{m+3})\,dy\\
&=12\left(\frac1{m+3}-\frac1{m+4}\right)\\
&=\frac{12}{(m+3)(m+4)}.
\end{aligned}
\tag{17}
$$

In particular, $\mathcal M(1)=1$, confirming the normalization of the density.

The declarations `unit_pow`, `moment`, and `monomial_cert` establish (17). The structure `Certified` records continuity together with an exact weighted integral. Its operations `Certified.add`, `Certified.scale`, and `Certified.transfer` permit polynomial evaluations by linearity and algebraic identity.

### 6.1 Winner-take-all

Since $g_1(y)=y^3$,
$$
P(ag_1(y))
=ay^3+\frac{a^2}{2}y^6+a^4y^{12}.
$$
Equation (17) gives
$$
\mathcal M(y^3)=\frac27,\qquad
\mathcal M(y^6)=\frac2{15},\qquad
\mathcal M(y^{12})=\frac1{20}.
$$

Consequently,
$$
\begin{aligned}
V_1
&\geq\frac{2a}{7}+\frac{a^2}{15}+\frac{a^4}{20}\\
&=\frac{5547177207}{14000000000}\\
&>\frac{79}{200}.
\end{aligned}
\tag{18}
$$

The exact integral is `lower_first_cert`.

### 6.2 Two and three prizes

For either competitor, define
$$
A_j=\mathcal M(g_j),\qquad
B_j=\mathcal M(g_j^2),\qquad
C_j=\mathcal M(g_j^3).
$$
Linearity yields
$$
\mathcal M(Q(ag_j))
=\frac{26aA_j+6a^2B_j+24a^3C_j}{25}.
\tag{19}
$$

The necessary powers of the two-prize polynomial are
$$
g_2^2=\frac94y^4-3y^5+y^6,
$$
$$
g_2^3=\frac{27}{8}y^6-\frac{27}{4}y^7
+\frac92y^8-y^9.
$$

For the three-prize polynomial,
$$
g_3^2=y^2-2y^3+\frac53y^4-\frac23y^5+\frac19y^6,
$$
and
$$
g_3^3=
y^3-3y^4+4y^5-3y^6
+\frac43y^7-\frac13y^8+\frac1{27}y^9.
$$

Applying (17) term by term gives the following exact moments.

| Cutoff | $A_j$ | $B_j$ | $C_j$ |
|---:|---:|---:|---:|
| 2 | $\frac{11}{35}$ | $\frac{97}{840}$ | $\frac{131}{2860}$ |
| 3 | $\frac{31}{105}$ | $\frac{169}{1890}$ | $\frac{7439}{270270}$ |

For example, the two-prize second moment is
$$
\begin{aligned}
B_2
&=\frac94\frac{12}{7\cdot8}
-3\frac{12}{8\cdot9}
+\frac{12}{9\cdot10}\\
&=\frac{97}{840}.
\end{aligned}
$$

Substituting the table into (19), with $a=99/100$, gives
$$
V_2\leq
\frac{4475122443}{11375000000}
<\frac{79}{200}
\tag{20}
$$
and
$$
V_3\leq
\frac{249289491}{710937500}
<\frac{79}{200}.
\tag{21}
$$

These calculations correspond to `upper_certificate`, `upper_two_cert`, and `upper_three_cert`.

For readability, the separation can be summarized using decimal approximations to the exact bounds.

| Prize design | Bound on expected second-highest performance |
|---|---:|
| Winner-take-all | $V_1\geq 0.396226943\ldots$ |
| Two equal prizes | $V_2\leq 0.393417357\ldots$ |
| Three equal prizes | $V_3\leq 0.350648954\ldots$ |

The separating threshold is $79/200=0.395$. The displayed decimals describe bounds on the objectives. The proof itself uses the exact fractions in (18)–(21).

## 7. Completing the logical argument

The declarations `rank_first_gt`, `rank_two_lt`, and `rank_three_lt` establish the strict comparisons for the rank integrals. Through `example_objective`, the declarations `first_value`, `second_value`, and `third_value` transfer them to the original organizer's objective.

We have proved
$$
V_2<\frac{79}{200}<V_1,
\qquad
V_3<\frac{79}{200}<V_1.
$$

Suppose the conjecture were true. Applied to the admissible example, it would supply an integer $j$ satisfying
$$
2\leq j\leq3
$$
such that the cutoff $R^{(j)}$ weakly dominates every feasible prize vector.

In particular, feasibility of $R^{(1)}$ would imply
$$
V_1\leq V_j.
$$

There are exactly two cases. If $j=2$, this contradicts (18) and (20). If $j=3$, it contradicts (18) and (21). Both possibilities are exhausted.

Therefore
$$
\boxed{\neg\,\texttt{LowerCutoffConjecture}.}
\qquad\square
$$

This is the argument implemented by `FE266.resolution`. Strict dominance excludes even an eligible cutoff that would otherwise be tied for the maximum.

## 8. Economic interpretation, attribution, and limitations

A target rank of two need not admit any optimal cutoff with two or more equal prizes. This refutes the conjectured lower bound. The general upper bound survives.

At the level of the expected-prize polynomials, the second-highest uniform draw actually favors the two-prize design:
$$
\mathcal M(g_2)=\frac{11}{35}
>
\mathcal M(g_3)=\frac{31}{105}
>
\mathcal M(g_1)=\frac27.
$$
The equilibrium transformation reverses the comparison between winner-take-all and both broader cutoffs. With exposure near one, its convexity gives substantial weight to the high quantiles attainable under concentrated rewards. The exact inequalities show that this effect survives averaging over the runner-up's rank distribution.

The underlying contest model and equilibrium representation are attributed to Marcel Nutz and Yuchong Zhang, *Reward Design in Risk-Taking Contests*, 2021 preprint, published in the *SIAM Journal on Financial Mathematics* in 2022. The working question draws on equations (3.1)–(3.4), Proposition 3.12, and Remark 3.13(b) of the [preprint, p. 13](https://arxiv.org/pdf/2102.03417#page=13).

The result concerns the existence reading of the supplied lower-cutoff conjecture. Its scope has four important boundaries.

- **Equilibrium foundations.** The symmetric equilibrium performance distribution is stipulated. The argument does not derive stopping strategies or establish equilibrium existence.
- **Global optimization.** The formal proof excludes both eligible cutoffs. Nutz and Zhang’s Proposition 3.12 supplies a separate step. Some cutoff is optimal under positive drift, so at this witness winner-take-all must attain the global optimum. This corollary uses their result. Classifying all optimizers would require additional work.
- **Comparative statics.** One admissible example refutes the universal claim. The argument does not determine the full parameter region in which a smaller cutoff outperforms every eligible cutoff.
- **Verification.** An offline replay checked the submitted Lean file and its theorem dependencies. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The economic interpretation requires a separate review. No Comparator replay or human sign-off is recorded here.

Within these boundaries, the conclusion is decisive. Under positive drift and the specified equilibrium law, an organizer targeting the second-highest performance can strictly prefer awarding a single prize to either cutoff that rewards at least two contestants.
