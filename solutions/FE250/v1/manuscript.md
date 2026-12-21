# Base-rate neglect and the shape of minimax forecast regret

*Lean checked · Human review pending*

## 1. The question and the result

Two experts observe different pieces of evidence about a binary state. Each expert incorporates the prior into her forecast, but possibly gives it less weight than a Bayesian would. An aggregator observes their forecasts and knows the common degree of base-rate neglect. The aggregator knows neither the prior nor the information structure generating the forecasts.

How does the best achievable worst-case regret depend on the weight the experts attach to the prior?

The question is motivated by Yuqing Kong, Shu Wang and Ying Wang, [*The Surprising Benefits of Base Rate Neglect in Robust Aggregation*](https://arxiv.org/pdf/2406.13490#page=11) (2024), §5, immediately before Theorem 2, PDF p. 11. This exposition addresses the specified pilot formulation of that question.

**Theorem.** Let $R(\lambda)$ denote optimal worst-case squared-loss regret when both experts give prior odds weight $\lambda\in[0,1]$. Then

1. $R$ is strictly decreasing on $[0,1/2]$.
2. $R(1/2)=0$.
3. $R$ is strictly increasing on $[1/2,1]$.

In particular, $R$ is neither globally nondecreasing nor globally nonincreasing, and
$$
R(y)\leq \max\{R(x),R(z)\}
\qquad(0\leq x\leq y\leq z\leq1).
$$

The proof establishes a sharper characterization. Write $c=1-2\lambda$. Then
$$
\boxed{
R(\lambda)=
\sup_{h>0}
\frac{(e^{2ch}-1)^2}
{4(1+e^{2ch})(1+e^{2h})}.
}
\tag{1}
$$

This formula reduces a minimax problem over arbitrary discrete experiments and unrestricted deterministic aggregation rules to a one-dimensional supremum.

The economic insight is that multiplying the experts' reported odds incorporates the prior odds to exponent $2\lambda$. When each expert is Bayesian, their combined odds contain two copies of the prior odds. At half-weight, they contain exactly one copy, eliminating the aggregator's need to recover the unknown prior.

Away from half-weight, nature can generate observationally identical reports with different Bayesian implications. The principal mathematical difficulty is proving that a particularly simple family of such ambiguities accounts for the entire minimax value.

Sections 2–5 develop the economic argument and reduce the upper bound to a scalar inequality. Sections 6–7 explain the proof of that inequality, with the technical estimates collected in Appendix A. Section 8 derives the minimax formula and strict monotonicity. Appendix B records the correspondence with the supplied Lean declarations.

## 2. Economic primitives and the minimax problem

The state is $\omega\in\{0,1\}$, with prior probability
$$
\Pr(\omega=1)=\mu\in(0,1).
$$

Expert $i\in\{1,2\}$ receives a discrete signal $s_i$. Write
$$
p_i(s)=\Pr(s_i=s\mid\omega=1),\qquad
q_i(s)=\Pr(s_i=s\mid\omega=0).
$$

The two experiments may differ. Their signals are independent conditional on the state. Thus, for a signal pair $x=(s_1,s_2)$, the joint probabilities of the state and signals are
$$
w_1(x)=\mu p_1(s_1)p_2(s_2),
\qquad
w_0(x)=(1-\mu)q_1(s_1)q_2(s_2).
$$

Let
$$
m(x)=w_1(x)+w_0(x).
$$

The Bayesian posterior available to an informed observer of both signals is
$$
P(x)=\frac{w_1(x)}{m(x)}
$$
whenever $m(x)>0$.

Both experts know the information structure. Expert $i$ reports
$$
r_i(s)=
\frac{\mu^\lambda p_i(s)}
{\mu^\lambda p_i(s)+(1-\mu)^\lambda q_i(s)}
\tag{2}
$$
on every signal of positive probability.

At $\lambda=1$, each report is the expert's Bayesian posterior. At $\lambda=0$, the expert discards the prior odds entirely.

Reports on null signals and posteriors on null signal pairs may be assigned arbitrary values in $[0,1]$. For definiteness, assign them zero, consistently with the real-division convention used in the Lean formalization.

For each fixed $\lambda$, the aggregator chooses a deterministic function
$$
f:[0,1]^2\longrightarrow[0,1].
$$

Its arguments are the ordered reports. The aggregator cannot condition on the realized prior, experiments or signals.

Write $W$ for an information structure comprising the prior and both experiments. The aggregator's regret is
$$
\operatorname{Reg}_\lambda(f,W)
=
\mathbb E_W[(f(r_1,r_2)-\omega)^2]
-
\mathbb E_W[(P-\omega)^2].
$$

The object of interest is
$$
R(\lambda)=
\inf_f\sup_W\operatorname{Reg}_\lambda(f,W).
\tag{3}
$$

The order of optimization matters. The aggregator commits to a rule knowing $\lambda$, after which nature may choose any admissible information structure.

### Squared loss and posterior error

For nonnegative $a,b$ with $a+b>0$, completing the square gives
$$
\begin{aligned}
&a(t-1)^2+bt^2\\
&\quad-
\left[
a\left(\frac a{a+b}-1\right)^2+
b\left(\frac a{a+b}\right)^2
\right]\\
&=(a+b)\left(t-\frac a{a+b}\right)^2.
\end{aligned}
$$

When $a+b=0$, nonnegativity implies $a=b=0$. Both loss contributions then vanish, independently of the assigned posterior.

Applying the identity separately to each positive-probability signal pair yields
$$
\operatorname{Reg}_\lambda(f,W)
=
\sum_xm(x)\bigl(f(r_1,r_2)-P(x)\bigr)^2.
\tag{4}
$$

Thus regret measures the aggregator's expected squared error in reconstructing the informed posterior.

The identity remains valid for countably many signals. Conditional product probabilities sum to one, every cell's loss is bounded by its probability, and both expected losses converge absolutely. Null cells contribute zero.

The strategy and information-structure sets are nonempty. Regret lies in $[0,1]$, and the constant forecast $1/2$ gives
$$
0\leq R(\lambda)\leq\frac14.
$$

Consequently, the infimum and supremum in (3) are well-defined finite real numbers.

## 3. Why half-weight is special

For interior reports, equation (2) implies
$$
\frac{r_i}{1-r_i}
=
\left(\frac{\mu}{1-\mu}\right)^\lambda
\frac{p_i(s_i)}{q_i(s_i)}.
$$

Conditional independence therefore gives
$$
\frac{P}{1-P}
=
\left(\frac{\mu}{1-\mu}\right)^{1-2\lambda}
\frac{r_1r_2}{(1-r_1)(1-r_2)}.
\tag{5}
$$

The residual exponent
$$
c=1-2\lambda
$$
captures exactly how much dependence on the unknown prior remains after combining the reports.

An equivalent expression, valid on every positive-probability signal pair including those with boundary reports, is
$$
P=
\frac{\mu^c r_1r_2}
{\mu^c r_1r_2+(1-\mu)^c(1-r_1)(1-r_2)}.
$$

This follows by multiplying the two report identities and canceling the common product of their positive denominators.

At $\lambda=1/2$, dependence on the prior disappears. The rule
$$
f_{\mathrm{pool}}(a,b)
=
\frac{ab}{ab+(1-a)(1-b)}
\tag{6}
$$
recovers the Bayesian posterior on every feasible positive-probability cell.

Its value may be assigned arbitrarily when the denominator vanishes. Such conflicting extreme reports cannot jointly arise with positive probability.

Equation (4) proves
$$
R(1/2)=0.
$$

For subsequent arguments, introduce half-log-odds coordinates
$$
h=\frac12\log\frac{\mu}{1-\mu},
\qquad
u=\frac12\log\frac{r_1r_2}{(1-r_1)(1-r_2)},
$$
where $u$ is defined for interior reports, and set
$$
d(t)=1+e^{2t},
\qquad
L(t)=\frac{e^{2t}}{d(t)}.
$$

Then $\mu=L(h)$, and equation (5) becomes
$$
P=L(u+ch).
\tag{7}
$$

At any fixed interior report pair, the aggregator knows $u$ and $c$. The only missing coordinate in the posterior formula is $h$.

## 4. A sharp lower bound from indistinguishable worlds

This section reconstructs [Kong, Wang and Wang, Theorem 2 and Table 1](https://arxiv.org/pdf/2406.13490#page=11) in the notation of this paper. Section 5 begins the matching upper bound.

Fix $h\geq0$, let $\mu=L(h)$, and set
$$
v=e^{-2\lambda h}\in(0,1].
$$

Give each expert the same binary experiment. A designated signal, labeled $0$, occurs with conditional probabilities
$$
\Pr(0\mid1)=v,\qquad
\Pr(0\mid0)=1.
$$

The remaining probability goes to signal $1$. Draw the two signals independently conditional on the state.

Because
$$
\mu^\lambda v=(1-\mu)^\lambda,
$$
each expert observing signal $0$ reports $1/2$.

When both experts observe $0$, their reports are therefore $(1/2,1/2)$. This event has probability
$$
M=\mu v^2+(1-\mu)
=\frac{1+e^{2ch}}{1+e^{2h}},
$$
and its Bayesian posterior is
$$
p=\frac{\mu v^2}{M}=L(ch).
$$

Now reverse the state labels, replacing the prior by $1-\mu$ and exchanging the two conditional signal laws. The same report pair occurs with the same probability $M$, but its posterior becomes $1-p$.

Every deterministic aggregator must make the same forecast
$$
t=f(1/2,1/2)
$$
in both cases.

Since
$$
\max\{(t-p)^2,(t-(1-p))^2\}
\geq (p-1/2)^2,
$$
at least one world imposes regret of at least $M(p-1/2)^2$. All remaining cells contribute nonnegative regret.

Define the **neutral cost**
$$
N(c,h)=
\frac{(e^{2ch}-1)^2}{4d(ch)d(h)}.
\tag{8}
$$

Substitution gives
$$
M(p-1/2)^2=N(c,h),
$$
and hence
$$
R(\lambda)\geq N(c,h)
\qquad\text{for every }h\geq0.
\tag{9}
$$

In particular, whenever $\lambda\neq1/2$, taking any $h>0$ shows that $R(\lambda)>0$.

This construction establishes the proposed lower bound. Proving its sharpness requires an aggregation rule that protects against every other information structure as well.

### Example

Take $\mu=3/4$.

With $\lambda=0$, both experts can always report $1/2$. The two reversed worlds have posteriors $3/4$ and $1/4$, giving
$$
R(0)\geq\frac1{16}.
$$

With $\lambda=1$, choose $v=1/3$. The designated event has probability $1/3$, and its posterior is $1/4$. The reversed world gives posterior $3/4$. Hence
$$
R(1)\geq\frac13\left(\frac14\right)^2
=\frac1{48}.
$$

Together with $R(1/2)=0$, these examples already exclude both global monotonicities. They leave the single-trough property to be established.

## 5. The upper bound through simultaneous forecast intervals

Fix $c\in[-1,1]$. Suppose $B\geq0$ satisfies
$$
N(c,h)\leq B\qquad\text{for every }h\geq0.
\tag{10}
$$

We will construct a rule whose regret never exceeds $B$.

The challenge is that the same report pair may correspond to many priors. A separate forecast optimized for each prior would violate the aggregator's information restriction. Instead, we construct an interval of acceptable forecasts for each candidate prior and prove that these intervals have a common point.

### Allocating expected error

Set
$$
a=\frac12\log\frac{15}{13},
\qquad
w(t)=\sqrt{d(t)}.
$$

Define the radius multiplier
$$
\rho(h,s)=
\begin{cases}
w(h)/w(s),&h\geq a,\\
w(-h)/w(-s),&h\leq-a,\\
1,&|h|<a.
\end{cases}
\tag{11}
$$

For a fixed report coordinate $u$, the candidate prior $h$ implies posterior coordinate $s=u+ch$. Associate with it the interval
$$
I_h(u)=
[L(s)-\sqrt B\,\rho(h,s),\;
 L(s)+\sqrt B\,\rho(h,s)].
\tag{12}
$$

The purpose of these radii is to allocate expected squared error across signal pairs.

For each actual world, define a probability distribution $g$ on signal pairs by
$$
g(x)=
\begin{cases}
q_1(s_1)q_2(s_2),&h\geq a,\\
p_1(s_1)p_2(s_2),&h\leq-a,\\
m(x),&|h|<a.
\end{cases}
$$

Each branch has total mass one. The prior determines which distribution is used throughout the world.

On a positive-probability cell with $P(x)=L(s)$, Bayes' rule gives
$$
g(x)=m(x)\rho(h,s)^2.
\tag{13}
$$

Indeed, on the upper branch,
$$
\rho(h,s)^2
=\frac{d(h)}{d(s)}
=\frac{1-P(x)}{1-\mu}.
$$
Multiplication by $m(x)$ produces the conditional probability of the signal pair given state zero.

On the lower branch,
$$
\rho(h,s)^2
=\frac{d(-h)}{d(-s)}
=\frac{P(x)}{\mu},
$$
which produces the conditional probability of the signal pair given state one.

The middle branch follows immediately from $\rho(h,s)=1$.

Consequently, any forecast belonging to the actual prior's interval satisfies
$$
m(x)(f-P(x))^2\leq B g(x).
$$

Summing yields regret at most $B$, because
$$
\sum_xg(x)=1.
$$

The prior-dependent distribution $g$ is used solely to establish the performance guarantee. The aggregator never observes or computes the actual world's $g$.

### Why the radii match the lower bound

The particular form of the outer radii has a direct connection to the indistinguishable worlds of Section 4.

Consider the symmetric candidate priors $h,-h$ with $h\geq a$, at the neutral report coordinate $u=0$. Their posterior coordinates are $ch,-ch$, and
$$
\rho(h,ch)^2
=\rho(-h,-ch)^2
=\frac{d(h)}{d(ch)}
=\frac1M,
$$
where $M$ is the probability of the neutral report pair in the lower-bound construction.

The interval centers are $p=L(ch)$ and $1-p$. Their overlap condition is therefore
$$
2|p-1/2|\leq2\sqrt{B/M}.
$$

Equivalently,
$$
M(p-1/2)^2\leq B.
$$

This is precisely the neutral-world lower bound.

Thus the proposed intervals reproduce the necessary regret bound for symmetric outer priors. The remaining task is to prove that no other pair of candidate priors imposes a stronger requirement.

### Selecting one forecast

For two candidate priors $h,k$, write
$$
s=u+ch,\qquad v=u+ck.
$$

Their intervals intersect precisely when
$$
|L(s)-L(v)|
\leq\sqrt B\,[\rho(h,s)+\rho(k,v)].
\tag{14}
$$

The essential scalar lemma supplies this inequality.

**Scalar overlap lemma.** Suppose $-1\leq c\leq1$, $B\geq0$, and (10) holds. Then (14) holds for every $h,k,s,v\in\mathbb R$ satisfying
$$
s-v=c(h-k).
\tag{15}
$$

Assume the lemma momentarily. Every lower endpoint is then at most every upper endpoint. Hence the deterministic selection
$$
F(u)=
\max\left\{0,\;
\sup_{h\in\mathbb R}
[L(u+ch)-\sqrt B\,\rho(h,u+ch)]
\right\}
\tag{16}
$$
belongs to every interval and lies in $[0,1]$.

To see this, every lower endpoint is bounded above by one, so the supremum exists as a finite real number. Pairwise overlap ensures that the supremum is at most every upper endpoint. Taking the maximum with zero preserves this property because all upper endpoints are positive.

The aggregator uses $F(u)$ on interior reports and (6) on boundary reports.

On feasible boundary cells, the posterior is already determined exactly. If one agreement product vanishes, the posterior formula in Section 3 reduces to zero or one, independently of the prior. Impossible cells cost nothing.

Equations (4) and (13) now prove
$$
R(\lambda)\leq B,
$$
conditional only on the scalar overlap lemma.

## 6. Proof of the scalar overlap lemma

The scalar lemma completes the upper bound by showing that the neutral costs control every ambiguity the aggregator may face.

The proof divides candidate priors into three cases. Two follow directly from the assumed neutral bound. The third requires a uniform estimate that removes the common report coordinate.

### Symmetry reduction

There are two independent symmetries.

First, interchanging the candidate priors and their posterior coordinates preserves both (14) and (15). Thus we may arrange that $k\leq h$.

Second, reflecting all coordinates,
$$
(h,k,s,v)\longmapsto(-h,-k,-s,-v),
$$
also preserves both conditions, because
$$
L(-t)=1-L(t),
\qquad
\rho(-h,-s)=\rho(h,s).
$$

After arranging $k\leq h$, suppose $k<-h$. Apply reflection followed by interchange, replacing
$$
(h,k,s,v)\longmapsto(-k,-h,-v,-s).
$$

The resulting coordinates satisfy the desired ordering. We may therefore assume throughout that
$$
-h\leq k\leq h.
$$

Write
$$
D=h-k\geq0,
\qquad
Q=w(s)w(-v).
$$

Direct algebra and the inequality
$$
(e^s-e^{-v})^2\geq0
$$
give
$$
Q\geq1+e^{s-v}
$$
and
$$
|L(s)-L(v)|Q^2=|e^{2(s-v)}-1|.
$$

Factoring the right side yields
$$
|L(s)-L(v)|Q\leq|e^{s-v}-1|.
\tag{17}
$$

The assumed neutral bound gives two useful estimates for every $t\geq0$:
$$
(e^{2ct}-1)^2\leq4B\,d(t)d(ct),
\tag{18}
$$
$$
(e^{ct}-1)^2\leq4B\,d(t).
\tag{19}
$$

The second follows from the first by factoring the numerator and using
$$
(1+x)^2\geq1+x^2
\qquad(x>0).
$$

### Case I. Opposite outer priors

Suppose $h\geq a$ and $k\leq-a$. Put $t=D/2$.

By (11),
$$
\rho(h,s)\rho(k,v)Q=w(h)w(-k).
$$

The width inequality gives
$$
w(h)w(-k)\geq d(t),
\qquad Q\geq d(ct),
$$
because $h-k=2t$ and $s-v=2ct$.

Using $(x+y)^2\geq4xy$, we obtain
$$
\begin{aligned}
[(\rho(h,s)+\rho(k,v))Q]^2
&\geq4\rho(h,s)\rho(k,v)Q^2\\
&=4w(h)w(-k)Q\\
&\geq4d(t)d(ct).
\end{aligned}
$$

Equation (18) therefore gives
$$
(e^{s-v}-1)^2
\leq B[(\rho(h,s)+\rho(k,v))Q]^2.
$$

Taking square roots and applying (17) proves (14).

### Case II. Two middle priors

Suppose $h<a$ and $k>-a$. Both radius multipliers equal one, so both interval radii equal $\sqrt B$.

Since $D\leq2a$ and $c\geq-1$,
$$
e^{s-v}=e^{cD}\geq13/15,
\qquad
e^{2D}\leq(15/13)^2.
$$

These rational bounds imply
$$
d(D)\leq(1+e^{s-v})^2\leq Q^2.
$$

Apply (19) at $t=D$. It follows that
$$
(e^{s-v}-1)^2\leq4B Q^2.
$$

Equation (17) now yields
$$
|L(s)-L(v)|\leq2\sqrt B,
$$
as required.

### Case III. The remaining priors

It remains to handle
$$
h\geq a,\qquad k>-a.
$$

Both priors may lie on the same outer branch, or the smaller prior may lie in the middle region.

The main difficulty is that the individual radius multipliers depend on the posterior coordinates $s,v$, while the neutral bound controls their difference through $s-v=cD$. We eliminate the common report coordinate by choosing complementary powers in a weighted arithmetic-geometric mean inequality.

Set
$$
T(D)=1+\frac{13}{15}e^{-2D},
$$
and
$$
A=(\rho(h,s)+\rho(k,v))d(s)d(-v).
$$

By the exact posterior-gap identity, it suffices to prove
$$
|e^{2cD}-1|^8\leq B^4 A^8.
\tag{20}
$$

For nonnegative integers $j,i$, define
$$
C(j,i)=\frac{(j+i)^{j+i}}{j^ji^i},
$$
with zero powers interpreted as one.

The weighted arithmetic-geometric mean inequality gives
$$
(x+y)^{j+i}\geq C(j,i)x^jy^i
\qquad(x,y\geq0).
\tag{21}
$$

The proof uses three choices of exponents.

| Range of $c$ | $j$ | $i$ | $K$ |
|---|---:|---:|---:|
| $[-1,-1/2]$ | 2 | 6 | 593 |
| $[-1/2,1/2]$ | 3 | 5 | 1315 |
| $[1/2,1]$ | 5 | 3 | 45 |

Each row satisfies
$$
A^8\geq256K e^{6D+2jcD}T(D)^3.
\tag{22}
$$

The reason for the eighth power becomes apparent when we first apply (21) with exponents $6,2$ to the sum of the radius multipliers.

Using
$$
\rho(h,s)^2d(s)=d(h)
$$
and
$$
d(-v)^8=d(v)^8e^{-16v},
$$
we obtain
$$
\begin{aligned}
A^8
&\geq C(6,2)\rho(h,s)^6\rho(k,v)^2
d(s)^8d(-v)^8\\
&=C(6,2)d(h)^3d(s)^5
\rho(k,v)^2d(v)^8e^{-16v}.
\end{aligned}
$$

The remaining powers of $d(s)$ and $d(v)$ can be bounded below using (21). Choose $(m,Z,W)$ according to the smaller prior:
$$
(m,Z,W)=
\begin{cases}
(7,15/13,28/13),&k\geq a,\\
(8,13/15,1),&-a<k<a.
\end{cases}
$$

In both cases,
$$
d(h)\geq Ze^{2D}T(D),
\qquad
\rho(k,v)^2d(v)^8\geq Wd(v)^m.
$$

Applying (21) to $d(s)^5$ and $d(v)^m$ produces the coefficient
$$
C(6,2)Z^3W C(j,5-j)C(i,m-i).
\tag{23}
$$

The exponential factors simplify to
$$
e^{6D}e^{2js}e^{2iv}e^{-16v}
=e^{6D+2j(s-v)}
=e^{6D+2jcD},
$$
because $j+i=8$.

This cancellation removes the common report coordinate. Appendix A.1 verifies the branch bounds and the rational coefficients needed for (22).

The remaining comparison in (20) now involves only the prior separation $D$, the residual exponent $c$, and the budget $B$.

## 7. Completing the uniform inequality

In view of (22), it suffices to establish
$$
|e^{2cD}-1|^8
\leq256B^4K e^{6D+2jcD}T(D)^3
$$
for the row corresponding to $c$.

Two ingredients accomplish this. A fixed neutral experiment supplies a convenient lower bound on $B$. Convexity then reduces the remaining estimates to six endpoint comparisons.

### A uniform lower estimate for the budget

Let
$$
b=\log(7/3),
\qquad
B_0(c)=\left(\frac{10}{29}\right)^2c^2e^{(c-1)b}.
$$

Testing (10) at $h=b$ gives
$$
B\geq B_0(c).
\tag{24}
$$

The nontrivial step is a calculus inequality. Define
$$
E(t)=e^t+e^{-t},
\qquad
O(t)=e^t-e^{-t}.
$$

For $0<t\leq b$, the ratio
$$
\frac{O(t)^2}{E(t)t^2}
$$
is nonincreasing.

Evaluating this ratio at $b$, using
$$
E(b)=58/21,\qquad O(b)=40/21,
$$
and extending by symmetry gives
$$
O(cb)^2\geq\frac{800}{609}c^2E(cb)
\qquad(-1\leq c\leq1).
$$

Substitution into (18) at $b$ yields (24).

Appendix A.2 gives the derivative calculation and the normalization in full.

### Interpolation over the residual exponent

For $c\neq0$, define
$$
S_j(D,c)=
\frac{29}{20}\frac{e^{2cD}-1}{c}
\exp\left(
\frac{(1-c)b}{2}-\frac{6D+2jcD}{8}
\right).
$$

The desired estimate is
$$
S_j(D,c)^8\leq K T(D)^3
\tag{25}
$$
on each corresponding row of the table in Section 6.

For fixed $D\geq0$ and $j$, the score is nonnegative. Moreover, it is bounded above by the larger of its values at the endpoints of the applicable row.

To see why, write it as
$$
S_j(D,c)=
\frac{29}{20}\int_0^{2D}
\exp\left(
tc+\frac{(1-c)b}{2}-\frac{6D+2jcD}{8}
\right)\,dt.
$$

The exponent is affine in $c$, so the integrand is convex in $c$. Integration preserves the chord inequality.

The integral also gives a continuous extension of the score at $c=0$. This observation justifies interpolation across the central interval. The formal argument compares derivatives with respect to the upper integration limit at nonzero values of $c$ and treats the original inequality at $c=0$ separately.

Only six endpoint inequalities remain. At $c=\pm1/2$, put $y=e^{-D}$. At $c=\pm1$, put $y=e^{-2D}$. The resulting expressions are as follows.

| $j,c$ | $S_j(D,c)^8$ | Required upper bound |
|---|---|---:|
| $2,-1$ | $(203/60)^8y(1-y)^8$ | $593(1+13y/15)^3$ |
| $2,-1/2$ | $(29/10)^8(7/3)^6y^4(1-y)^8$ | $593$ |
| $3,-1/2$ | $(29/10)^8(7/3)^6y^3(1-y)^8$ | $1315$ |
| $3,1/2$ | $(29/10)^8(7/3)^2y(1-y)^8$ | $1315$ |
| $5,1/2$ | $(29/10)^8(7/3)^2y^3(1-y)^8$ | $45$ |
| $5,1$ | $(29/20)^8(1-y)^8$ | $45$ |

Appendix A.3 proves these inequalities using weighted arithmetic-geometric means and exact rational comparisons.

Since $T(D)\geq1$, interpolation establishes (25) throughout all three parameter ranges.

Finally, the normalization defining the score gives the identity
$$
|e^{2cD}-1|^8
=
256B_0(c)^4e^{6D+2jcD}S_j(D,c)^8.
$$

Combining (24), (25) and (22), we obtain
$$
\begin{aligned}
|e^{2cD}-1|^8
&\leq256B^4e^{6D+2jcD}KT(D)^3\\
&\leq B^4A^8.
\end{aligned}
$$

This proves (20) for $c\neq0$. For $c=0$, its left side vanishes.

Case III is complete. Together with Cases I and II and the symmetry reduction, this establishes the scalar overlap lemma for all candidate priors and report coordinates.

## 8. The minimax value and its shape

### The exact minimax value

The lower and upper bounds together establish the following equivalence for every $\lambda\in[0,1]$ and every $B\in\mathbb R$:
$$
\boxed{
R(\lambda)\leq B
\quad\Longleftrightarrow\quad
\bigl[\forall h\geq0,\ N(1-2\lambda,h)\leq B\bigr].
}
\tag{26}
$$

The forward implication follows from (9).

For the reverse implication, the bound at $h=0$ gives $B\geq0$. The scalar overlap lemma and the aggregation rule constructed in Section 5 then give $R(\lambda)\leq B$.

Taking the least upper bound of the neutral costs proves
$$
R(\lambda)
=
\sup_{h\geq0}N(1-2\lambda,h).
$$

Since $N(c,0)=0$ and every neutral cost is nonnegative, omitting $h=0$ does not change the supremum. Therefore
$$
R(\lambda)=
\sup_{h>0}
\frac{(e^{2(1-2\lambda)h}-1)^2}
{4(1+e^{2(1-2\lambda)h})(1+e^{2h})},
$$
which is equation (1).

### Quasiconvexity

For fixed $h>0$, write
$$
G(x)=\frac{(x-1)^2}{1+x}.
$$

Then
$$
N(c,h)=\frac{G(e^{2ch})}{4d(h)}.
$$

The derivative
$$
G'(x)=\frac{(x-1)(x+3)}{(1+x)^2}
$$
shows that $G$ decreases on $(0,1]$ and increases on $[1,\infty)$.

Thus each neutral cost increases as $c$ moves away from zero along either side. Taking suprema establishes weak monotonicity on each side of $\lambda=1/2$.

In particular, if $0\leq x\leq y\leq z\leq1$, then either $y\leq1/2$, in which case $R(y)\leq R(x)$, or $y\geq1/2$, in which case $R(y)\leq R(z)$.

Consequently,
$$
R(y)\leq\max\{R(x),R(z)\}.
$$

### Strict monotonicity

Strict monotonicity requires an additional argument because pointwise strict inequalities need not survive a supremum.

Suppose
$$
c=\delta q,\qquad 0\leq q<1,
$$
where $c,\delta\in[-1,1]$, and suppose
$$
N(\delta,t)\leq B
\qquad\text{for every }t\geq0.
$$

For $h\geq0$, write
$$
g=G(e^{2ch}).
$$

Since $|c|\leq1$, setting $x=e^{2ch}$ gives
$$
e^{-2h}\leq x\leq e^{2h}.
$$

It follows that
$$
G(x)\leq|x-1|\leq e^{2h}-1=d(h)-2.
$$

The first inequality uses $|x-1|\leq1+x$. For the second, the largest possible downward deviation satisfies
$$
1-e^{-2h}\leq e^{2h}-1.
$$

Convexity of the exponential gives
$$
\begin{aligned}
d(qh)
&\leq(1-q)d(0)+qd(h)\\
&=2(1-q)+qd(h).
\end{aligned}
$$

Combining these inequalities yields
$$
\begin{aligned}
d(qh)+(1-q)g
&\leq2(1-q)+qd(h)+(1-q)(d(h)-2)\\
&=d(h).
\end{aligned}
$$

Meanwhile, the neutral bound at prior coordinate $qh$ gives
$$
g=G(e^{2\delta qh})\leq4B\,d(qh).
$$

Hence
$$
\begin{aligned}
g
&\leq4B[d(h)-(1-q)g],\\
[1+4(1-q)B]g
&\leq4B\,d(h).
\end{aligned}
$$

Dividing by the positive factors gives the uniform improvement
$$
\boxed{
N(c,h)\leq
\frac{B}{1+4(1-q)B}.
}
\tag{27}
$$

Choose $B$ equal to the minimax value at residual exponent $\delta\neq0$, namely
$$
B=R\left(\frac{1-\delta}{2}\right).
$$

This value is positive by (9). Equation (27) and the characterization (26) imply
$$
R\left(\frac{1-c}{2}\right)
\leq
\frac{B}{1+4(1-q)B}
<B.
$$

Thus contracting a nonzero residual exponent toward zero strictly reduces minimax regret.

For $0\leq x<y\leq1/2$, take
$$
\delta=1-2x,\qquad
q=\frac{1-2y}{1-2x}.
$$
Then $0\leq q<1$, so
$$
R(y)<R(x).
$$

For $1/2\leq x<y\leq1$, take
$$
\delta=1-2y,\qquad
q=\frac{2x-1}{2y-1}.
$$
Again $0\leq q<1$, so
$$
R(x)<R(y).
$$

Together with the endpoint examples and the exact pooling result, this proves every claim of the theorem. $\square$

## 9. Interpretation, scope and limitations

The unique optimum reflects an informational externality in aggregation. Each expert individually uses the prior, but the aggregator must combine two reports containing the same underlying prior information.

At half-weight, their combined odds incorporate exactly one copy of the prior odds. Conditional independence then allows the aggregator to reconstruct the informed posterior without knowing the prior or either experiment.

Away from half-weight, the unknown prior affects the correct combination of reports. The sharp minimax formula shows that the resulting worst-case regret is fully characterized by the ambiguity between two neutral-report worlds.

The result concerns the aggregator's minimax performance. It provides no general welfare ranking of individual experts' forecasting behavior.

Several qualifications delimit the theorem.

- **Discrete signals.** The formalization uses natural-number labels, covering finite and countably supported experiments by relabeling and zero padding. The ordinary relabeling argument is external to the supplied formalization. Continuous experiments are outside its scope.

- **Conditional independence.** The posterior decomposition relies on independence conditional on the state. Arbitrarily correlated experiments constitute a different problem.

- **Information restrictions.** The aggregator observes the ordered reports and knows the common weight. A different rule may be selected for each weight. Unknown or heterogeneous weights constitute different problems.

- **Deterministic aggregation.** The optimization is over all deterministic functions from the ordered report pair to $[0,1]$. No continuity, symmetry or parametric restriction is imposed.

- **Meaning of V-shaped.** The working formulation defines V-shaped as quasiconvexity together with failure of both global monotonicities. The theorem additionally establishes strict monotonicity on each side. The definition imposes neither geometric symmetry nor linearity.

- **Attainment.** Substituting $B=R(\lambda)$ into the interval construction produces an optimal deterministic aggregator. This follows from the construction and the sharp characterization, although the supplied Lean source does not package it as a separate attainment theorem. The proof requires no assumption that nature's scalar supremum is attained.

- **Verification and attribution.** This exposition reconstructs the supplied FE-250 argument and traces its logical steps to the named Lean declarations. The finite rational certificate inequalities have been independently checked using exact integer arithmetic. The proof uses analytical inequalities throughout, with no simulation-based inference. The research question is attributed to Kong, Wang and Wang as specified above. No claim of priority is made.

The central conclusion is the sharp equality (1). It explains why the elementary ambiguity created by two neutral reports suffices to determine the worst-case value even when nature has access to arbitrary, potentially different, countably supported conditionally independent experiments.

---

# Appendix A. Technical estimates for the scalar overlap lemma

## A.1. The uniform denominator bound

This appendix completes the derivation of (22).

Recall that
$$
D=h-k,\qquad
T(D)=1+\frac{13}{15}e^{-2D},
$$
and that Case III assumes
$$
h\geq a,\qquad k>-a.
$$

The weighted power inequality
$$
(x+y)^{j+i}\geq C(j,i)x^jy^i
$$
follows from weighted arithmetic-geometric means. For positive $j,i$, apply the inequality with weights $j/(j+i)$ and $i/(j+i)$ to
$$
\frac{j+i}{j}x
\quad\text{and}\quad
\frac{j+i}{i}y.
$$

The cases involving a zero exponent follow directly.

In particular,
$$
d(t)^n=(1+e^{2t})^n
\geq C(j,n-j)e^{2jt}
\qquad(0<j\leq n).
$$

### Bounds for the two branches

If $0\leq Z\leq15/13$ and $Z\leq e^{2k}$, then
$$
\begin{aligned}
Ze^{2D}T(D)
&=Ze^{2D}+\frac{13}{15}Z\\
&\leq e^{2k}e^{2D}+1\\
&=d(h).
\end{aligned}
$$

When $k\geq a$, we have
$$
e^{2k}\geq15/13,
\qquad
d(k)\geq28/13.
$$

Moreover,
$$
\rho(k,v)^2d(v)=d(k).
$$

Thus
$$
\rho(k,v)^2d(v)^8
=d(k)d(v)^7
\geq\frac{28}{13}d(v)^7.
$$

This establishes the required estimates with
$$
(m,Z,W)=(7,15/13,28/13).
$$

When $-a<k<a$, we have
$$
e^{2k}\geq13/15
$$
and $\rho(k,v)=1$. Hence the required estimates hold with
$$
(m,Z,W)=(8,13/15,1).
$$

### Combining the powers

Starting from the intermediate inequality in Section 6,
$$
A^8\geq
C(6,2)d(h)^3d(s)^5
\rho(k,v)^2d(v)^8e^{-16v},
$$
we obtain
$$
\begin{aligned}
A^8
&\geq C(6,2)
\bigl(Ze^{2D}T(D)\bigr)^3\\
&\quad{}\times C(j,5-j)e^{2js}\\
&\quad{}\times W C(i,m-i)e^{2iv}e^{-16v}.
\end{aligned}
$$

Since $j+i=8$,
$$
6D+2js+2iv-16v
=6D+2j(s-v).
$$

Therefore
$$
A^8\geq
C(6,2)Z^3W C(j,5-j)C(i,m-i)
e^{6D+2j(s-v)}T(D)^3.
$$

For completeness, the integer parts of the coefficient in (23) divided by $256$, obtained by exact rational arithmetic, are as follows.

| $j$ | $i$ | Outer branch | Mixed branch | Required $K$ |
|---:|---:|---:|---:|---:|
| 2 | 6 | 593 | 594 | 593 |
| 3 | 5 | 2214 | 1315 | 1315 |
| 5 | 3 | 138 | 45 | 45 |

Each coefficient is therefore at least $256K$. Substituting $s-v=cD$ proves
$$
A^8\geq256K e^{6D+2jcD}T(D)^3,
$$
which is (22).

## A.2. The fixed-prior lower estimate

We prove (24) for every $c\in[-1,1]$.

Recall
$$
b=\log(7/3),
\qquad
E(t)=e^t+e^{-t},
\qquad
O(t)=e^t-e^{-t}.
$$

The identities
$$
E'(t)=O(t),\qquad
O'(t)=E(t),\qquad
E(t)^2-O(t)^2=4
$$
will be used throughout.

### A derivative comparison

Define
$$
H(t)=\frac{2O(t)E(t)}{E(t)^2+4}-t.
$$

Differentiation gives
$$
H'(t)=
\frac{O(t)^2(12-E(t)^2)}
{(E(t)^2+4)^2}.
$$

For $0\leq t\leq b$,
$$
E(t)\leq\frac73+1=\frac{10}{3},
$$
so
$$
E(t)^2\leq\frac{100}{9}<12.
$$

Consequently, $H'(t)\geq0$ on this segment. Since $H(0)=0$, we obtain
$$
t(E(t)^2+4)\leq2O(t)E(t).
$$

Now define
$$
J(t)=\frac{O(t)^2}{E(t)t^2},
\qquad t>0.
$$

Differentiation and the identity $E(t)^2-O(t)^2=4$ give
$$
J'(t)=
\frac{O(t)}
{E(t)^2t^3}
\left[t(E(t)^2+4)-2O(t)E(t)\right].
$$

The preceding inequality shows that
$$
J'(t)\leq0
\qquad(0<t\leq b).
$$

Thus $J$ is nonincreasing on $(0,b]$.

### Evaluating the anchor

For $0<c\leq1$, the comparison $J(cb)\geq J(b)$ gives
$$
O(cb)^2
\geq c^2E(cb)\frac{O(b)^2}{E(b)}.
$$

Since
$$
E(b)=\frac{58}{21},
\qquad
O(b)=\frac{40}{21},
$$
we have
$$
\frac{O(b)^2}{E(b)}=\frac{800}{609}.
$$

Evenness of $E$ and oddness of $O$ extend the inequality to negative $c$. At zero both sides vanish. Hence
$$
O(cb)^2\geq
\frac{800}{609}c^2E(cb)
\qquad(-1\leq c\leq1).
$$

### Obtaining the budget bound

Use
$$
e^{2t}-1=e^tO(t),
\qquad
d(t)=e^tE(t),
\qquad
d(b)=\frac{58}{9}.
$$

The assumed neutral bound at $b$ implies
$$
\begin{aligned}
B
&\geq N(c,b)\\
&=\frac{e^{cb}O(cb)^2}{4d(b)E(cb)}\\
&\geq\frac{800}{609}\,
\frac{c^2e^{cb}}{4(58/9)}\\
&=\left(\frac{10}{29}\right)^2
c^2e^{(c-1)b}.
\end{aligned}
$$

In the last step we used $e^{-b}=3/7$. This proves (24).

## A.3. The endpoint inequalities

Recall the score
$$
S_j(D,c)=
\frac{29}{20}\frac{e^{2cD}-1}{c}
\exp\left(
\frac{(1-c)b}{2}-\frac{6D+2jcD}{8}
\right),
$$
defined here for $c\neq0$.

### The four half-exponent cases

For $c=-1/2$, let $y=e^{-D}$. Direct substitution gives
$$
S_j(D,-1/2)^8
=
\left(\frac{29}{10}\right)^8
\left(\frac73\right)^6
y^{6-j}(1-y)^8.
$$

Taking $j=2,3$ produces powers $4,3$, respectively.

For $c=1/2$, the same substitution gives
$$
S_j(D,1/2)^8
=
\left(\frac{29}{10}\right)^8
\left(\frac73\right)^2
y^{j-2}(1-y)^8.
$$

Taking $j=3,5$ produces powers $1,3$, respectively.

### The two unit-exponent cases

For $c=-1$ and $j=2$, let $y=e^{-2D}$. Then
$$
S_2(D,-1)^8
=
\left(\frac{203}{60}\right)^8y(1-y)^8.
$$

For $c=1$ and $j=5$, the same substitution gives
$$
S_5(D,1)^8
=
\left(\frac{29}{20}\right)^8(1-y)^8.
$$

In every case $0<y\leq1$.

### Five elementary comparisons

For positive integer $n$, applying (21) to $y$ and $1-y$ yields
$$
C(n,8)y^n(1-y)^8\leq1.
$$

Consequently,
$$
y^n(1-y)^8\leq\frac1{C(n,8)}.
$$

The four required rational comparisons at the half-exponents are
$$
\begin{aligned}
\left(\frac{29}{10}\right)^8
\left(\frac73\right)^6
&\leq593\,C(4,8),\\
\left(\frac{29}{10}\right)^8
\left(\frac73\right)^6
&\leq1315\,C(3,8),\\
\left(\frac{29}{10}\right)^8
\left(\frac73\right)^2
&\leq1315\,C(1,8),\\
\left(\frac{29}{10}\right)^8
\left(\frac73\right)^2
&\leq45\,C(3,8).
\end{aligned}
$$

Each follows by clearing positive integer denominators.

At $c=1$, use
$$
(1-y)^8\leq1
$$
and
$$
\left(\frac{29}{20}\right)^8\leq45.
$$

These five estimates establish their respective entries in the endpoint table.

### The negative unit endpoint

The remaining inequality is
$$
\left(\frac{203}{60}\right)^8y(1-y)^8
\leq593\left(1+\frac{13}{15}y\right)^3.
$$

Here the additional factor on the right is useful.

Applying (21) to $(28/15)y$ and $1-y$ gives
$$
C(1,5)\frac{28}{15}y(1-y)^5
\leq
\left(1+\frac{13}{15}y\right)^6.
$$

A second application to $y$ and $1-y$ gives
$$
C(1,11)y(1-y)^{11}\leq1.
$$

Multiplying yields
$$
\begin{aligned}
&C(1,5)\frac{28}{15}C(1,11)
y^2(1-y)^{16}\\
&\qquad\leq
\left(1+\frac{13}{15}y\right)^6.
\end{aligned}
$$

The exact rational comparison
$$
\left(\frac{203}{60}\right)^{16}
\leq593^2C(1,5)\frac{28}{15}C(1,11)
$$
therefore implies
$$
\left(\frac{203}{60}\right)^{16}
y^2(1-y)^{16}
\leq593^2
\left(1+\frac{13}{15}y\right)^6.
$$

Taking nonnegative square roots proves the remaining endpoint bound.

Since $y=e^{-2D}$ at this endpoint, its right side is precisely $593T(D)^3$.

All six endpoint estimates are now established. Convex interpolation, as described in Section 7, completes the proof of (25).

---

# Appendix B. Correspondence with the Lean source

The following table records the principal declarations supporting each part of the argument. Declaration names are relative to the namespace `FE250`, except for the final theorem `resolution`, which is declared at the root level.

| Manuscript component | Principal Lean declarations |
|---|---|
| Economic primitives and admissible rules | `Prob`, `Rule`, `Pair`, `Law`, `Experiment`, `World`, `report` |
| Joint masses and posterior | `World.w1`, `World.w0`, `World.mass`, `World.posterior`, `World.posterior_mem` |
| Risk and minimax definitions | `cellLoss`, `World.risk`, `regret`, `worst`, `R` |
| Countable probability sums | `Law.prod_hasSum`, `World.mass_hasSum`, `World.loss_hasSum` |
| Posterior-error decomposition | `cell_loss_identity`, `World.cell_regret`, `regret_hasSum`, `regret_nonneg` |
| Bounds and optimization | `cell_le_regret`, `regret_le_budget`, `regret_le_one`, `R_lower`, `R_upper`, `R_nonneg`, `R_le_quarter` |
| Posterior reconstruction | `report_split`, `combine_scaled`, `World.scaled_weights`, `World.posterior_from_reports` |
| Exact pooling | `pool`, `pool_exact`, `R_half`, `pool_boundary` |
| Log-odds coordinates | `logCoord`, `den`, `logistic`, `logistic_scaling`, `World.logistic_coord`, `World.posterior_logistic` |
| Indistinguishable worlds | `coin`, `twin`, `twin_le_worst`, `complementary_lower`, `paired_lower`, `neutral_lower` |
| Neutral costs and positivity | `gap`, `neutralCost`, `NeutralCover`, `neutralCost_le_R`, `R_covers_neutral`, `R_pos_off_half` |
| Endpoint examples | `R_zero_lower`, `R_one_lower`, `R_not_monotone`, `R_not_antitone` |
| Radius multipliers and error allocation | `cutoff`, `width`, `radius`, `width_ratio_sq`, `width_neg_ratio_sq`, `World.charge`, `World.charge_total`, `World.charge_eq` |
| Scalar overlap and symmetries | `Fit`, `Overlap`, `Fit.swap`, `Fit.reflect`, `overlap_from_ordered` |
| Deterministic interval selection | `lowerEnd`, `bandPoint`, `bandPoint_bound`, `bandPoint_sq`, `bandRule`, `R_upper_overlap` |
| Posterior-gap inequalities | `widthProd_bound`, `posterior_gap_exact`, `posterior_gap_width`, `fit_of_width` |
| Opposite and middle priors | `NeutralCover.exp_bound`, `NeutralCover.half_exp_bound`, `fit_opposite`, `fit_middle` |
| Weighted power estimates | `mixConst`, `mix_power`, `den_power`, `rowCoeff`, `PowerRow`, `rowNegative`, `rowCentral`, `rowPositive` |
| Uniform denominator estimate | `den_tail_bound`, `den_neg_eighth`, `radius_upper_sq`, `PowerRow.exp_identity`, `PowerRow.lower`, `PowerRow.uniform`, `fit_of_eighth` |
| Fixed-prior budget estimate | `anchor`, `evenExp`, `oddExp`, `barrier_deriv`, `barrier_bound`, `anchorRatio_bound`, `anchor_scaled`, `testBase`, `NeutralCover.testBase_le` |
| Convex interpolation | `tilt`, `flow`, `score`, `d_flow`, `exp_chord`, `score_between`, `score_interpolate` |
| Endpoint certificates | `endpoint_simple`, `five_endpoint_checks`, `negative_endpoint_check`, `score_certificate`, `score_neg_one`, `score_pos_one`, `score_halves` |
| Completion of the scalar lemma | `score_row`, `score_cancel`, `score_scale`, `side_of_score`, `sideTest_of_cover`, `overlap_of_sideTest`, `overlap_of_cover` |
| Sharp minimax characterization | `R_le_iff_neutral`, `R_eq_neutral_sup` |
| Quasiconvexity | `neutralCost_order`, `quasiconvex_from_overlap` |
| Strict monotonicity | `gap_prior_bound`, `contract_cover`, `R_strict_scale`, `R_strict_left`, `R_strict_right` |
| Pilot formulation and final theorem | `FE250.IsVShaped`, `resolution` |

The final declaration in the supplied source is

```lean
theorem resolution : FE250.IsVShaped FE250.R :=
  ⟨FE250.R_not_monotone, FE250.R_not_antitone,
    FE250.quasiconvex_from_overlap FE250.overlap_of_cover⟩
```

Its stated conclusion is precisely the requested V-shape. The sharp minimax formula and strict monotonicity are stronger conclusions recorded in the separate declarations `FE250.R_eq_neutral_sup`, `FE250.R_strict_left`, and `FE250.R_strict_right`.

### Prior work and verification

[Yuqing Kong, Shu Wang and Ying Wang](https://arxiv.org/pdf/2406.13490#page=11) posed the minimax conjecture. Their Theorem 2 and Table 1 supply the lower bound and the two indistinguishable worlds. They also explain exact pooling at half weight. The contribution here is the matching upper bound for every weight, obtained by intersecting intervals of feasible forecasts. This yields the exact minimax curve and strict monotonicity on both sides of its minimum.

**Earlier solution for Bayesian forecasters.** [Evidence Press, Theorem 2](https://evidencepress.org/releases/hidden-base-rate-forecast-combination/) already gives the exact value at weight one and an explicit optimal rule, allowing more general signal spaces. Its [14 December 2026 candidate manuscript](https://doi.org/10.5281/zenodo.25212704) uses a related conditional-density bound. The manuscript is AI-assisted and has not been peer reviewed. No priority is claimed for that endpoint.

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.
