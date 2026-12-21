# FE-231 · Risk after assortative matching under uncertainty

**Historical conjecture · Published result under stronger assumptions** · [Chade and Eeckhout · Proposition 4](https://doi.org/10.1016/j.jet.2026.106146) · 19 February 2026

Chade and Eeckhout’s 2026 article omits the earlier conjecture and proves a conditional risk ranking under stronger shape restrictions. This counterexample addresses only the historical conjecture under the weaker increase-in-risk assumption. The published theorem stands.

### A counterexample to the binary-type conditional risk conjecture


**Source and attribution.** The economic question comes from Hector Chade and Jan Eeckhout, [*Stochastic Sorting*](https://www.janeeckhout.com/wp-content/uploads/SS.pdf#page=12), specifically the conjecture preceding Proposition 2 in the 2017 and 2023 drafts, with the tail-versus-middle interpretation associated with Appendix A.2. The paper was published in 2026. This exposition reconstructs the counterexample in the supplied Lean source, culminating in the theorem `resolution`, under the stated FE-231 pilot formulation.

## 1. The question and the result

Consider two populations whose members match before their payoff-relevant characteristics are realized. Each individual has one of two ordered ex-ante types, low or high. The low type faces a riskier distribution of realized characteristics than the high type, although the two distributions have the same mean.

The economic intuition behind the conjecture is straightforward. Extreme realizations might indicate that an individual belongs to the riskier ex-ante type. Under positive assortative matching, that individual is more likely to have a risky partner. Under negative assortative matching, the relationship should reverse. Consequently, the conditional distribution of a partner's realized characteristic might exhibit a systematic difference between extreme and intermediate observations.

The difficulty is that an ordering of distributions by risk places relatively weak restrictions on the information conveyed by an individual realization. The conjecture requires a particular relationship between these two objects.

**Theorem.** Under the binary-type pilot assumptions, the increase-in-risk ordering does not guarantee the proposed conditional risk pattern. There exists a single pair of strictly positive, strictly concave polynomial densities on $[0,1]$ such that, when used in both populations,

- the low-type distribution is strictly riskier than the high-type distribution at every interior integrated-CDF threshold;
- the two primitive CDFs cross exactly once in the interior, at $1/2$;
- for every common high-type share $\gamma\in(0,1)$, both positive and negative assortative matching violate the conjectured comparison;
- the violation occurs in both conditioning directions, for every admissible pair of cutoffs and every version of the conditional distribution.

In each case, the violating observation pairs have strictly positive probability under the product of the observation marginal with itself.

The proof consists of two substantive steps. First, Bayes' rule reduces the conjectured comparison to a separation property of a likelihood ratio. Second, a polynomial construction satisfies the primitive risk ordering while making that separation impossible.

## 2. Economic primitives and the risk order

Write $X,Y\in\{L,H\}$ for the ex-ante types of the two matched individuals. Both populations have high-type share $\gamma$. Throughout the proof, let

$$
p=1-\gamma\in(0,1)
$$

denote the common low-type share.

The realized characteristics are $\omega,\sigma\in[0,1]$. Conditional on the matched types, their realizations are independent. Each individual's conditional density depends exclusively on that individual's own type.

For a probability distribution $P$ supported on the unit interval, write

$$
F_P(t)=P((-\infty,t]),\qquad
A_P(t)=\int_0^t F_P(v)\,dv.
$$

Say that $P$ is **at least as risky as** $Q$, written $P\succeq_R Q$, if

$$
\mathbb E_P[Z]=\mathbb E_Q[Z]
$$

and

$$
A_P(t)\geq A_Q(t)
\qquad\text{for every }t\in[0,1].
$$

This is the usual weak increase-in-risk order. Its economic content can be seen from the identity

$$
A_P(t)=\mathbb E_P[(t-Z)_+].
$$

Holding the mean fixed, the riskier distribution generates a weakly greater expected shortfall at every threshold.

Each population is required to satisfy

$$
P_L\succeq_R P_H.
$$

The conjecture applies this same order to conditional distributions after matching.

To state the comparison precisely, let $Z$ denote the observed realization, $W$ the partner's realization, $\mu$ the marginal distribution of $Z$, and $K_z$ a conditional distribution of $W$ given $Z=z$.

For interior cutoffs $0<a<b<1$, define

$$
T=(0,a)\cup(b,1),\qquad M=(a,b).
$$

The lower, middle and upper intervals must each have positive $\mu$-probability.

Under positive assortative matching (PAM), the conjecture requires

$$
K_s\succeq_R K_m
$$

for $\mu\otimes\mu$-almost every $(s,m)\in T\times M$. Under negative assortative matching (NAM), it requires

$$
K_m\succeq_R K_s
$$

for almost every such pair.

The comparison must also hold when the roles of the two populations are interchanged. Each direction and matching rule may choose its own cutoffs and conditional version.

These definitions correspond to `IsDensity`, `Riskier`, `LawRiskier`, `Admissible`, `LawTailOrder`, `PairwiseLawComparison` and `HasLawCutoffs`. The declaration `Guaranteed` expresses the proposed universal conclusion at a given high-type share and matching rule.

## 3. Matching before uncertainty is resolved

Draw a uniform rank $U$ on $(0,1)$. An individual is low type when the individual's rank is below $p$.

Under PAM, the partner receives rank $U$. Under NAM, the partner receives rank $1-U$. Both transformations preserve the uniform distribution, so both populations have the prescribed type shares.

Let

$$
c=\Pr(X=L,Y=L).
$$

Equal ranks give

$$
c_{\mathrm{PAM}}=p.
$$

Under opposite ranks, both individuals are low precisely when

$$
U<p,\qquad 1-U<p,
$$

or equivalently $1-p<U<p$. Hence

$$
c_{\mathrm{NAM}}=\max\{2p-1,0\}.
$$

The common type marginals determine the entire matching table.

| | Partner $L$ | Partner $H$ |
|---|---:|---:|
| Observed individual $L$ | $c$ | $p-c$ |
| Observed individual $H$ | $p-c$ | $1-2p+c$ |

In particular, negative matching generally leaves some same-type matches. Perfectly opposite types are feasible only when the two types have equal shares.

Let $G_L,G_H$ be the observed population's type laws and $P_L,P_H$ the partner population's type laws. Conditional independence implies that the matched joint distribution is

$$
\begin{aligned}
J={}&c(G_L\otimes P_L)
 +(p-c)(G_L\otimes P_H)\\
 &+(p-c)(G_H\otimes P_L)
 +(1-2p+c)(G_H\otimes P_H).
\end{aligned}
$$

This construction fixes the joint distribution before any conditional distributions are calculated.

In the supplied source, `mateRank`, `rank_marginal`, `rank_low_low` and `rankCell_weight` derive the matching probabilities from uniform ranks. The declarations `jointLaw`, `jointLaw_rectangle` and `jointLaw_probability` construct the corresponding mixture of product probability measures.

## 4. The Bayesian reduction

Suppose the observed individual has strictly positive low- and high-type densities $l$ and $h$. The marginal density of the observation is

$$
d(z)=p\,l(z)+(1-p)h(z).
$$

The joint density of observing $z$ and having a low-type partner is

$$
c\,l(z)+(p-c)h(z).
$$

Bayes' rule therefore gives the posterior probability of a low-type partner,

$$
q(z)=\frac{c\,l(z)+(p-c)h(z)}
{p\,l(z)+(1-p)h(z)}.
\tag{1}
$$

Conditional independence now implies

$$
K_z=q(z)P_L+(1-q(z))P_H.
\tag{2}
$$

These formulas define a genuine conditional distribution. For any measurable observation event $S$ and partner event $B$, expanding the mixture gives

$$
\int_S K_z(B)\,d\mu(z)=J(S\times B).
$$

Indeed, multiplying (2) by $d(z)$ recovers the four terms of the joint distribution. The posterior lies in $[0,1]$, and the kernel is measurable. Its values outside the observation support may be defined using the partner's high-type law.

The relevant declarations are `posterior_bounds`, `joint_factor`, `condLaw`, `condLaw_rectangle` and `disintegrates_first`. The reverse conditioning direction is established against the same joint distribution in `disintegrates_second`.

### 4.1. How posterior type probabilities determine risk

Suppose the partner's two type distributions have equal means and satisfy the primitive risk order. Every mixture in (2) has their common mean. Moreover,

$$
A_{K_z}(t)
=A_{P_H}(t)+q(z)\bigl[A_{P_L}(t)-A_{P_H}(t)\bigr].
\tag{3}
$$

If the primitive integrated-CDF gap is strictly positive at even one threshold, the conditional risk order is exactly the order of the posterior probabilities.

In particular, the requested comparison requires

$$
\begin{cases}
q(s)\geq q(m),&\text{under PAM},\\[2mm]
q(s)\leq q(m),&\text{under NAM}.
\end{cases}
\tag{4}
$$

The example below has a strictly positive primitive gap at every interior threshold.

### 4.2. Both matching rules impose the same likelihood-ratio condition

Define the observed-side likelihood ratio

$$
R(z)=\frac{l(z)}{h(z)}.
$$

Subtracting the posterior probabilities in (1) and collecting terms yields

$$
q(s)-q(m)
=
\frac{(c-p^2)
\bigl[l(s)h(m)-l(m)h(s)\bigr]}
{d(s)d(m)}.
\tag{5}
$$

The coefficient $c-p^2$ is the covariance of the two low-type indicators.

Under PAM,

$$
c-p^2=p(1-p)>0.
$$

Under NAM,

$$
c-p^2=
\begin{cases}
-p^2,&p\leq 1/2,\\
-(1-p)^2,&p>1/2,
\end{cases}
$$

which is strictly negative for every interior type share.

Consequently, the reversal in the posterior relationship under negative matching is exactly offset by the reversal in the conjectured risk comparison. Under either rule, (4) is equivalent to

$$
\boxed{R(m)\leq R(s).}
\tag{6}
$$

Thus the desired result requires the likelihood ratios of middle observations to lie weakly below those of tail observations, almost everywhere across the two regions.

This is the central economic reduction. The primitive risk ordering concerns accumulated probability mass. The information about ex-ante type conveyed by a particular realization depends on relative density values. The former need not impose the separation demanded of the latter.

The algebra is recorded in `positive_cov`, `negative_cov`, `joint_difference`, `posterior_comparison` and `statistic_comparison`. The density comparison is proved in `conditional_comparison`. The argument for arbitrary conditional probability kernels uses `conditional_half_iff` and `lawTailOrder_half` in Section 7.

## 5. Constructing risk-ordered densities

Use the same pair of densities in both populations. Introduce the polynomials

$$
u(z)=z(1-z),\qquad
v(z)=u(z)(1-2z),
$$

and define

$$
B(z)=v(z)^3\bigl(1-81v(z)^2\bigr).
$$

Why choose 81? Replace it temporarily by $C$. The derivative below then has $5C/3$ in place of 135. Since $v^2$ never exceeds $1/108$, taking $C<108$ preserves the single crossing. Taking $C>1024/15$ also gives the desired opposite derivative signs at $1/5$ and $1/4$. The choice 81 lies strictly inside this interval.

Since $v'(z)=1-6u(z)$, differentiation gives

$$
\delta(z)=B'(z)
=3v(z)^2(1-6u(z))(1-135v(z)^2).
$$

For a parameter $e\in[0,1]$, set

$$
f_e(z)=\frac56+u(z)+e\delta(z).
\tag{7}
$$

The high-type density is $h=f_0$, and the low-type density is $l=f_e$ for a fixed positive $e$ chosen below.

The construction starts from a symmetric, strictly concave baseline. The perturbation is designed so that its first two antiderivatives have the required distributional properties, while its pointwise values change sign in a way that obstructs likelihood-ratio separation.

### 5.1. Positivity and normalization

On the unit interval,

$$
0\leq u(z)\leq\frac14.
$$

The identity

$$
\frac1{108}-v(z)^2
=
\left(u(z)-\frac16\right)^2
\left(4u(z)+\frac13\right)
$$

implies $v(z)^2\leq 1/108$. It follows that

$$
|1-6u(z)|\leq1,\qquad
|1-135v(z)^2|\leq1,
$$

and therefore

$$
|\delta(z)|\leq\frac1{36}.
$$

In particular,

$$
f_e(z)\geq\frac56-\frac1{36}>\frac13.
\tag{8}
$$

The baseline integrates to one. Since $B(0)=B(1)=0$, the perturbation integrates to zero. Hence every $f_e$ in the specified parameter range is a continuous, strictly positive probability density on the unit interval.

Its CDF is

$$
F_e(t)=\frac56t+\frac12t^2-\frac13t^3+eB(t).
\tag{9}
$$

These calculations are formalized through `shape_bounds`, `twist_bound`, `delta_bound`, `typeDens_lower`, `bump_deriv`, `cdf_model` and `typeDens_valid`.

### 5.2. Equal means and the integrated-CDF gap

Define

$$
D(x)=\frac14x^4-\frac45x^5-\frac{27}{2}x^6
+\frac{648}{7}x^7-162x^8
$$

and let

$$
A(t)=D(u(t)).
$$

Direct differentiation gives

$$
D'(x)=x^3(1-4x)
\bigl[1-81x^2(1-4x)\bigr].
$$

Using $1-4u(t)=(1-2t)^2$, the chain rule yields

$$
A'(t)=B(t).
$$

Consequently,

$$
\int_0^t F_e(w)\,dw
=
\frac5{12}t^2+\frac16t^3-\frac1{12}t^4+eA(t).
\tag{10}
$$

The equal-mean restriction follows immediately. At $t=1$, the right-hand side equals $1/2$, independently of $e$, because $A(1)=0$. For any distribution supported on $[0,1]$,

$$
\mathbb E[Z]=1-\int_0^1 F_Z(t)\,dt.
$$

Thus every member of the density family has mean $1/2$.

The sign also follows from the single crossing in Section 5.3. Since $A′=B$, the integrated gap increases up to the midpoint and then decreases to zero. The formal proof certifies the sign with the following exact polynomial identity. Writing $w=1-4x$,

$$
\begin{aligned}
D(x)=\frac{x^4}{4480}\bigl[
&1120w^4+14336xw^3\\
&+4032x^2w^2+45568x^3w\\
&+22784x^4
\bigr].
\end{aligned}
\tag{11}
$$

For $0\leq x\leq1/4$, every term inside the brackets is nonnegative. When $x>0$, the last term is strictly positive. Hence

$$
A(t)\geq0\quad(t\in[0,1]),
\qquad
A(t)>0\quad(t\in(0,1)).
$$

Subtracting the integrated CDF of $f_0$ from (10) gives

$$
\int_0^t [F_e(w)-F_0(w)]\,dw=eA(t).
\tag{12}
$$

For every $e>0$, the low type therefore satisfies the required risk ordering, strictly at every interior threshold.

More generally, (10) establishes

$$
f_e\succeq_R f_d
\quad\Longleftrightarrow\quad e\geq d
$$

for parameters defining probability densities. The reverse implication follows from nonnegativity of $A$, and necessity follows by evaluating the gap at $t=1/2$.

The declaration `areaPoly_certificate` supplies (11). The surrounding argument appears in `area_deriv`, `integrated_model`, `model_mean`, `area_pos`, `model_strict_gap` and `model_risk_iff`. The bridge to probability measures is provided by `law_mean`, `law_integratedCDF`, `law_risk_iff` and `family_law_risk`.

### 5.3. Additional regularity

The primitive CDFs have a particularly simple crossing pattern. From (9),

$$
F_e(t)-F_0(t)=e\,v(t)^3(1-81v(t)^2).
$$

The bound on $v^2$ implies $1-81v^2\geq1/4$. Accordingly, the difference is positive on $(0,1/2)$, zero at $0,1/2,1$, and negative on $(1/2,1)$. This proves the single interior crossing asserted in `model_cdf_crossing`.

Strict concavity can also be preserved. Because $\delta$ is polynomial, it admits an exact expansion

$$
\delta(y)=\delta(x)+(y-x)d(x)+(y-x)^2C(x,y)
$$

with continuous $d$ and $C$. Compactness gives a finite upper bound $M$ for $C$ on the unit square. Choose

$$
e=\frac1{1+|M|}.
$$

Then $0<e\leq1$ and $eM<1$. The baseline has quadratic remainder exactly $-(y-x)^2$, so

$$
\begin{aligned}
f_e(y)
={}&f_e(x)+(1-2x+ed(x))(y-x)\\
&-(1-eC(x,y))(y-x)^2.
\end{aligned}
$$

For $x\ne y$, the final term is strictly negative. The graph lies strictly below its supporting tangent at every other point. Applying this inequality to two distinct endpoints around a strict convex combination establishes strict concavity.

This is the argument in `HasExpansion`, `delta_expansion` and `concave_parameters`. Fix this single positive $e$ for the remainder of the proof. Its choice is independent of population shares and matching rules.

## 6. Why no pair of cutoffs works

For the constructed densities, the likelihood ratio is

$$
R(z)=\frac{f_e(z)}{f_0(z)}
=1+e\frac{\delta(z)}{5/6+u(z)}.
$$

Both densities are symmetric around $1/2$. Therefore

$$
R(1-z)=R(z).
\tag{13}
$$

Four exact evaluations determine the obstruction.

$$
R(0)=R(1/2)=1,\qquad
R(1/5)<1<R(1/4).
\tag{14}
$$

To verify the strict signs, at $z=1/5$ one has $u=4/25$ and $v=12/125$. Thus $1-6u>0$ while $1-135v^2<0$, giving $\delta(1/5)<0$.

At $z=1/4$, one has $u=3/16$ and $v=3/32$. Both factors are negative, giving $\delta(1/4)>0$. The two equalities follow from $v(0)=v(1/2)=0$.

A further property is needed to handle asymmetric cutoffs. The likelihood ratio cannot be constant on any nonempty open interval. If it equalled $k$ throughout such an interval, the polynomial

$$
f_e(z)-kf_0(z)
$$

would have infinitely many roots and would consequently vanish identically. This would make $R$ constant throughout the unit interval, contradicting (14).

These properties correspond to `score_reflect`, `score_samples` and `score_nonconstant`.

### 6.1. Impossibility of separation on the closed regions

Fix arbitrary $0<a<b<1$. Suppose, toward a contradiction, that

$$
R(m)\leq R(s)
\tag{15}
$$

for every $m\in[a,b]$ and every $s\in[0,a]\cup[b,1]$.

There are two exhaustive cases.

**Case 1. The closed middle contains $1/2$.**

If $a\geq1/5$, the observation $1/5$ belongs to the closed lower tail. Comparing it with the middle observation $1/2$ would require

$$
1=R(1/2)\leq R(1/5)<1,
$$

a contradiction. Thus $a<1/5$.

Since $b\geq1/2$, the point $1/4$ now belongs to the middle. Comparison with the lower-tail endpoint $0$ requires

$$
R(1/4)\leq R(0)=1,
$$

again contradicting (14).

**Case 2. The closed middle excludes $1/2$.**

The middle lies entirely on one side of the midpoint. Reflection about $1/2$ therefore sends each $y\in(a,b)$ into a tail.

For arbitrary $x,y\in(a,b)$, apply (15) to the middle observation $x$ and the tail observation $1-y$. Symmetry gives

$$
R(x)\leq R(1-y)=R(y).
$$

Interchanging $x$ and $y$ gives the opposite inequality. Hence $R$ is constant on $(a,b)$, contradicting the polynomial argument above.

Both cases are impossible. This establishes `no_closed_separation`, including the possibility of asymmetric cutoffs.

### 6.2. From endpoint comparisons to positive-probability violations

The preceding argument uses closed intervals and even the endpoint $0$. Individual observations have probability zero, so this argument alone does not settle the almost-everywhere conjecture.

Failure of closed separation gives some closed-tail point $s_0$ and closed-middle point $m_0$ satisfying

$$
R(s_0)<R(m_0).
$$

Choose $k$ strictly between these two values. By continuity, the sets

$$
L=\{z:f_e(z)<kf_0(z)\},
\qquad
H=\{z:kf_0(z)<f_e(z)\}
$$

are open neighborhoods of $s_0$ and $m_0$, respectively.

Every neighborhood of a point in a nondegenerate closed interval intersects its interior. It follows that

$$
U=T\cap L,\qquad V=M\cap H
$$

are nonempty open sets, and

$$
R(s)<k<R(m)
\qquad\text{for all }(s,m)\in U\times V.
\tag{16}
$$

The observation marginal has density

$$
d(z)=pf_e(z)+(1-p)f_0(z)=f_{pe}(z).
$$

By (8), this density is bounded below by $1/3$. Thus every nonempty open interval inside the support has strictly positive marginal probability. In particular,

$$
(\mu\otimes\mu)(U\times V)
=\mu(U)\mu(V)>0.
\tag{17}
$$

The same argument establishes positive probability for all three regions of every interior partition.

The declarations `score_violation_rectangle`, `marginal_open_positive` and `model_admissible` supply these essential bridges. The comparison fails on a positive-probability set even when all interval endpoints are discarded.

## 7. Conditional laws and the choice of version

One final issue remains. Conditional distributions are determined only up to observation-null sets. A counterexample stated for one convenient Bayesian version must survive the freedom to choose another version.

In this family, equation (2) simplifies further. The conditional density of the partner is

$$
q(z)f_e+(1-q(z))f_0=f_{eq(z)}.
$$

Its integrated CDF at $1/2$ is consequently

$$
A_{K_z}(1/2)
=A_{P_H}(1/2)+eq(z)A(1/2).
\tag{18}
$$

The coefficient $eA(1/2)$ is strictly positive. Equations (5) and (18) show that the comparison at this single threshold has the requested orientation exactly when $R(m)\leq R(s)$.

Every pair in (16) therefore violates a necessary condition for the full conditional risk order.

Now let $\widetilde K$ be any other conditional probability kernel for the same matched joint law. For each fixed measurable partner event $B$,

$$
\int_S \widetilde K_z(B)\,d\mu(z)
=
\int_S K_z(B)\,d\mu(z)
$$

for every measurable observation event $S$. Taking sets on which one integrand exceeds the other establishes equality almost everywhere for that event.

Apply this argument to the countable collection of lower intervals $(-\infty,q]$, $q\in\mathbb Q$. There is a common full-probability set of observations on which the two conditional CDFs agree at every rational threshold. Monotonicity of the arbitrary version's CDF and continuity of the constructed version's CDF extend this agreement to every interior real threshold. Integration then gives agreement of the conditional integrated CDFs, in particular at $1/2$.

Let $G$ be a full-probability set on which this last equality holds. The rectangle

$$
(U\cap G)\times(V\cap G)
$$

still has product probability $\mu(U)\mu(V)>0$. Every pair in it violates the required comparison for $\widetilde K$.

The source establishes this argument through `Disintegrates.ae_on_event`, `Disintegrates.ae_on_rational_thresholds`, `cdf_agree_of_rat`, `integrated_agree_of_rat` and `conditional_version_ae`. The declarations `conditional_half_iff`, `lawTailOrder_half`, `version_violations_positive` and `no_pairwise_of_halfFailures` complete the passage from a single necessary threshold comparison to failure of the full almost-everywhere order.

## 8. An illustrative market

We use the continuous Bayesian version here. The neighborhood argument in Section 7 makes the conclusion independent of the version chosen.

Take equal population shares, $p=\gamma=1/2$, and consider the symmetric cutoffs

$$
a=\frac9{40},\qquad b=\frac{31}{40}.
$$

The observation $s=1/5$ is in the lower tail, while $m=1/4$ is in the middle.

Under PAM, the posterior simplifies to

$$
q(z)=\frac{R(z)}{1+R(z)}.
$$

The exact likelihood-ratio evaluations imply

$$
q(1/5)<\frac12<q(1/4).
$$

The middle observation therefore predicts a strictly riskier partner distribution than the tail observation.

Under NAM, the posterior becomes

$$
q(z)=\frac1{1+R(z)}.
$$

Now

$$
q(1/5)>\frac12>q(1/4),
$$

so the tail observation predicts a strictly riskier partner distribution, again contradicting the prescribed direction.

These inequalities persist in neighborhoods of the two observations. This example illustrates the mechanism for one market and partition. The preceding proof establishes the result for every interior type share and every admissible partition.

## 9. Conclusion, scope and limitations

The same density pair is used in both populations. Consequently, reversing the conditioning direction reproduces the argument for the same matched joint distribution. No coordination of cutoffs or conditional versions across directions is required.

The declaration `DirectionFailure` collects the existence of a conditional kernel, admissibility of every interior partition, positive-probability violations for every version and partition, and the resulting impossibility of suitable cutoffs. The declaration `model_both_directions` establishes these conclusions jointly. Finally, `resolution` fixes the strictly concave density pair before quantifying over population shares and matching rules, and derives

$$
\forall\gamma\in(0,1),\quad
\forall r\in\{\mathrm{PAM},\mathrm{NAM}\},
\qquad \neg\mathrm{Guaranteed}(\gamma,r).
$$

A symmetric market is sufficient to refute a guarantee covering every eligible pair of populations.

The decisive economic distinction is between **risk ordering and statistical inference about type**. Even a strict increase in risk, accompanied by strictly positive and strictly concave densities and a single interior CDF crossing, leaves room for likelihood-ratio reversals that defeat the proposed tail-versus-middle comparison. Additional restrictions controlling relative densities would be needed to support such an inference.

The conclusion is specific to pairwise comparisons of conditional laws at individual observations. Comparing the distributions obtained by pooling all tail observations and all middle observations is a different question. The counterexample establishes no general conclusion about that formulation. It also makes no efficiency claim about either matching rule and does not assess additional assumptions elsewhere in Chade and Eeckhout's paper.

**Proof status.** The argument above is analytical and uses exact polynomial identities. It does not depend on simulation. The declaration references trace the reasoning to the supplied Lean source. This exposition does not independently establish compilation, inspect the resulting axiom report, or certify a formal replay.
