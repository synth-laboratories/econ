# Why convex elicitation of conditional value at risk requires three reports

## The economic problem

A forecaster privately knows the distribution $p$ of a future monetary payoff $Y$. A principal wants to learn the severity of its lower tail by soliciting a report $u\in\mathbb R^d$ and imposing a loss $L(u,Y)$. The forecaster minimizes expected loss $R_p(u)=\mathbb E_p[L(u,Y)]$.

For any tail probability $\alpha\in(0,1)$, define conditional value at risk (CVaR) by

$$
T(p)=\inf_{r\in\mathbb R}
\mathbb E_p\left[\frac{(r-Y)_+}{\alpha}-r\right].
$$

**Exactly three real-valued report coordinates are necessary and sufficient** when the loss is convex in the report and a fixed decoding function $\psi$ must recover $T(p)$ from every optimal report.

Assume that $p$ has a continuous, everywhere positive density and finite first absolute moment. Write $F_p(q)=\Pr_p(Y\le q)$ and $M_p(q)=\mathbb E_p[Y\mathbf1_{\{Y\le q\}}]$. The threshold objective has derivative $F_p(r)/\alpha-1$, so its unique minimizer is the quantile $q_p=F_p^{-1}(\alpha)$. Substitution gives

$$
T(p)=-\frac{M_p(q_p)}{\alpha}
=-\mathbb E_p[Y\mid Y\le q_p].
$$

The puzzle is that two statistics characterize the relevant tail, yet convex incentives require a third coordinate.

## Why three suffice

Let $h(y)=(-y)_+/\alpha$. Solicit $(a,s,c)$ using the convex loss

$$
L=\frac{(a-sy)_+}{\alpha}-a
+\frac{(s-1)^2+c^2}{2}-(s+c)h(y),
\qquad
\psi=1+c-s.
$$

Write $t=T(p)$ and $\mu=\mathbb E_p[h(Y)]$. The elementary inequality

$$
(a-sY)_+\ge(a-sY)\mathbf1_{\{Y\le q_p\}}
$$

implies that the expected hinge term minus $a$ is at least $st$, with equality when $a=sq_p$ and $s\ge0$. Completing the squares therefore yields an optimizer

$$
u_*=(s_*q_p,s_*,\mu),\qquad s_*=1+\mu-t\ge1,
$$

because the benchmark threshold zero gives $\mu\ge t$. Moreover,

$$
R_p(u)-R_p(u_*)\ge
\frac{(\psi(u)-t)^2}{4}.
$$

The third coordinate captures benchmark risk, allowing the scale to encode its improvement over optimized tail risk while remaining positive.

## Why two cannot suffice

The lower bound turns on a global restriction imposed by convexity. If two beliefs share an optimal report, their midpoint mixture shares it too. Exact decoding gives all three the same CVaR. Since the mixture’s threshold risk averages the individual risks, its minimizing threshold must minimize both. Thus shared reports identify both the quantile and truncated moment.

Suppose $d\le2$. For each $q>0,t\ge0$, construct three beliefs whose deviations

$$
D(p)=(F_p(q)-\alpha,-M_p(q)-\alpha t)
$$

form a triangle centered at zero. At an optimizer of their average, convexity supplies three subgradients summing to zero. Reweighting the beliefs shows that every linear relation among these subgradients must also hold among their deviations. Consequently two subgradients are independent and exhaust the available dimensions. Applying the same argument to additional densities forces their unique subgradients to have the form

$$
g_f=(F_f(q)-\alpha)a+(-M_f(q)-\alpha t)b.
$$

The crucial step is proving that $b\neq0$ is universal. Subgradient monotonicity, tested against densities concentrated above and below different cuts, first makes both forms independent of $q$. Comparing distinct targets forces their moment forms to be proportional. Allowing the lower-tail mean to vary arbitrarily forces the proportionality factor to equal one.

Set $z=\alpha b$. Four narrow triangular densities centered at $0,1,2,3$, with risks $R_i$, now generate objectives

$$
\begin{aligned}
A&=\alpha R_0+(1-\alpha)R_2,\\
B&=\alpha R_0+(1-\alpha)R_1,\\
C&=\alpha R_1+(1-\alpha)R_3+z,\\
D&=\alpha R_2+(1-\alpha)R_3+2z.
\end{aligned}
$$

For every $t\ge0$, adding $tz$ gives common minimizers for pairs $A,B$, $A,C$, and $C,D$, using cuts $1/2,3/2,5/2$. Comparing optimality inequalities across subdivisions of the incentive interval bounds $B-A$ and $D-C$ uniformly below at the middle pair’s minimizers $v_t$. Cancellation gives

$$
\alpha(B-A)+(1-\alpha)(D-C)=(1-\alpha)z.
$$

Hence $z(v_t)$ is uniformly bounded below. But minimizing $A+tz$ as $t\to\infty$ forces $z(v_t)\to-\infty$, since $A$ has a minimum and the nonzero linear form $z$ is unbounded below. This contradiction proves necessity.

The result assumes unrestricted Euclidean reports, finite measurable convex losses with integrable values and attained expected minima. The decoder requires no regularity. Constrained domains and extended-real losses require separate analysis.