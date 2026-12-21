# FE-262 — Failure of stationary uniqueness at small discounts
*A fixed-primitives counterexample in evolutionary mean field games*

## Setting and result

Does sufficiently patient behavior guarantee a unique stationary mean field equilibrium when economic primitives remain fixed? **Under the stated assumptions, the answer is no.** A single admissible game admits two distinct stationary solution pairs at arbitrarily small positive discount rates.

Agents have types $y\in[0,1]$ and occupy actions $x\in[0,1]$. A population profile $m=(m_y)_y$ assigns each type a probability distribution over actions, continuously in total variation. Given an initial profile $\mu^0$, bounded utility $U$, and discount rate $\delta>0$, a stationary equilibrium consists of a profile $m$ and continuous value function $\Phi$ satisfying

$$
m_y(dx)=\frac{\delta}{\delta-\Phi(x,y)+A_y}\,\mu_y^0(dx),
\qquad A_y=\int\Phi(z,y)m_y(dz),
$$

$$
\Phi(x,y)=U(x,y,m)+\frac{1}{2\delta}
\int[\Phi(z,y)-\Phi(x,y)]_+^2m_y(dz),
$$

where $[a]_+=\max\{a,0\}$.

The first equation rewards actions whose values exceed the population average. The second incorporates the continuation benefit of moving toward higher-value actions. The crux is that population-dependent utility can make both equations consistent with multiple distributions, even as discounting vanishes.

## Construction and strategy

Let $D_a$ denote a point mass at $a$. Fix the initial distribution for every type at

$$
\mu_y^0=\tfrac12D_0+\tfrac12D_1.
$$

For any admissible signed-measure family $\nu$, define

$$
s(\nu)=\max\{0,\min\{\nu_0(\{1\}),1/2\}\},
\qquad g(q)=4q(1-2q).
$$

With $s=s(\nu)$, fix utility and its bound as

$$
U(x,y,\nu)=2-g(s)x-(1-2s)^2x^2,\qquad M=4.
$$

These primitives are independent of the discount. The statistic $s$ is 1-Lipschitz under the supremum-over-types total-variation norm because singleton indicators are admissible bounded Borel tests and clipping is nonexpansive. Direct polynomial estimates give $0\le U\le2$, an action-type continuity modulus $3t$, and population Lipschitz constant $8$ throughout the prescribed signed-measure ball.

Consider candidates indexed by $0<q\le1/2$,

$$
m_y^q=(1-q)D_0+qD_1,\qquad
\Phi_q(x,y)=2-g(q)x.
$$

The strategy is to exploit the affine value function. Improvements toward action zero generate a quadratic continuation benefit that can exactly cancel the quadratic utility penalty.

## Derivation of the two equilibria

At $q=1/2$, utility and value are identically two. The stationary density equals one and the continuation benefit vanishes. This balanced equilibrium exists at every positive discount.

For $0<q<1/2$, choose

$$
\boxed{\delta=8(1-q)q^2.}
$$

The average value is $A_y=2-qg(q)$, giving density denominator

$$
D_q(x)=\delta+(x-q)g(q).
$$

Substitution yields $D_q(0)=4q^2$ and $D_q(1)=4q(1-q)$. The denominator is positive everywhere, and the endpoint densities are respectively $2(1-q)$ and $2q$. Reweighting the initial half-masses therefore reproduces $m_y^q$ on every Borel set.

Only action zero offers a positive improvement from an arbitrary action $x$. Its continuation contribution is

$$
\frac{(1-q)g(q)^2x^2}{2\delta}
=(1-2q)^2x^2.
$$

Since $s(m^q)=q$, this cancels the utility penalty exactly, leaving $\Phi_q(x,y)=2-g(q)x$. The value equation consequently holds even at unoccupied interior actions.

## Conclusion and scope

For any proposed uniqueness threshold $d>0$, choose $q=\min\{1/4,d/8\}$. Then

$$
0<\delta=8(1-q)q^2<8q\le d.
$$

Both equilibria exist at this discount, yet their masses at action one differ. Hence **eventual stationary uniqueness is false**.

As $q\downarrow0$, the value gap $4q(1-2q)$ vanishes while the total-variation distance between equilibrium distributions approaches one. Discounting shrinks sufficiently quickly to amplify increasingly small value differences into substantial population imbalances.

The construction permits identical behavior across types and uses atomic initial distributions. Uniqueness under stronger heterogeneity, support, or monotonicity assumptions remains open here. The result establishes stationary multiplicity without addressing dynamic stability or equilibrium selection.

*Economic setting adapted from Yoshioka, Tsujimura and Tanaka, [Non-exchangeable evolutionary and mean field games and their applications](https://arxiv.org/abs/2506.02644). Counterexample from the supplied FE-262 development.*
