# Maximum posterior polarization in an odd population

How much disagreement can an information designer generate among agents who share a common prior and update rationally about the same binary state? Full revelation makes everyone perfectly informed, yet eliminates disagreement. The challenge is to generate heterogeneous beliefs while maintaining their joint consistency with the underlying state.

## Setting and the fundamental bound

Let $n=2k+1\ge3$ agents face a binary state $\theta$ with prior $\Pr(\theta=1)=\mu$. The designer chooses arbitrarily correlated private signals, generating Bayesian posteriors $X_i=\Pr(\theta=1\mid S_i)$. The objective is maximum expected within-population variance,
$$
V_n(\mu)=\sup_{\mathcal I}\mathbb E\left[
\frac1n\sum_i(X_i-\bar X)^2\right],
\qquad \bar X=\frac1n\sum_iX_i.
$$

Complementing the state and all posteriors preserves disagreement, so work with $p=\min\{\mu,1-\mu\}$. Write
$$
Q=\frac n2,\qquad a=Qp,\qquad U=\frac{p(1-p)}4.
$$

The key observation is that Bayesian calibration implies
$\mathbb E[X_i^2]=\mathbb E[\theta X_i]$. Expanding the variance and completing the square, with $S=\sum_iX_i$, gives
$$
\boxed{\mathbb E[D]=U-\frac1{n^2}
\mathbb E[(S-Q\theta-a)^2].}
$$

Thus $U$ is a universal ceiling. Attaining it requires posterior sums of exactly $a$ in state zero and $Q+a$ in state one, almost surely.

## The exact result

Define
$$
u=\frac{(k+1)p}{1+kp},\qquad
a_j=\frac{j}{2((k-1)j+1)}\quad(k\ge2,\ j\ge1).
$$

The maximum is
$$
\boxed{
V_n(\mu)=
\begin{cases}
U-\dfrac{p(1-p)}{n^2}(\frac12-ku)^2,
&knp\le1,\\[5pt]
\dfrac p4-\dfrac{F_{k,m}(p)}{n^2},
&a_m<a<a_{m+1},\\[5pt]
U,&\text{otherwise}.
\end{cases}}
$$

For three agents, the ceiling is attained at $p=0$ and for $1/3\le p\le1/2$. For larger odd populations, it is attained at zero, at every isolated contact $a_j$, and throughout the central region $a\ge1/[2(k-1)]$. The contacts accumulate at that region’s boundary.

## Why these regions arise

At small priors, fully inform $k$ agents. Among the remaining $k+1$, give everyone posterior $u$ in state one and one uniformly selected agent posterior $u$ in state zero. Everyone else receives zero. Bayes’ rule gives the stated $u$, and the aggregate residual becomes
$$
S-Q\theta-a=(\tfrac12-ku)(p-\theta).
$$
Substitution yields the first branch. A matching dual inequality establishes optimality.

The isolated contacts reflect an arithmetic constraint. Below the central region, exact attainment forces precisely $k$ pure ones in each state-one profile. Set $d=\tfrac12-(k-1)a$. Alternating the required posterior sums across states, using Bayesian calibration to match interior posterior occurrences, forces every state-zero coordinate to be an integer multiple of $d$. Consequently $a=jd$, yielding exactly $a_j$. Finite matching constructions attain these contacts and the central region.

## Solving the intervening gaps

For $a_m<a<a_{m+1}$, take
$$
m=\left\lfloor\frac{a}{1/2-(k-1)a}\right\rfloor.
$$
Consider trees with at most $40n^3(m+1)$ vertices and degree at most $n$. Vertices have alternating binary states $t_v$ and nonnegative weights $w_v$ summing to one. Each edge carries a posterior satisfying
$$
w_1(1-x_e)=w_0x_e.
$$
Fill unused positions with the vertex’s state and define
$$
S_v=(n-\deg v)t_v+\sum_{e\ni v}x_e,\quad
q=\sum_vw_vt_v,\quad
C=\sum_vw_v(S_v-Qt_v)^2.
$$

Then $F_{k,m}(p)$ is the minimum average $C$ over mixtures of at most two such trees with average prior $q=p$.

Edge balance ensures calibration after randomizing agent assignments. The decisive proof step extends a supporting line of this finite optimization to every posterior profile through recursively constructed calibration prices. Their expected contribution vanishes by Bayes’ rule, establishing the matching unrestricted upper bound.

**Every maximum is attained with finite private posterior messages**, even against arbitrary correlated information structures. The gap formula is an exact finite-dimensional optimization, without a general elementary closed form.
