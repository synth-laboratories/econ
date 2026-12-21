# FE-260 · Entropy selection and empirical mean field Nash equilibrium

*Motivated by P. Jameson Graber (2025), Remark 3.5.*

## Setting and problem

Consider $N$ agents with positions $X=(x_1,\ldots,x_N)\in(\mathbb R^d)^N$ and empirical distribution $m_X=N^{-1}\sum_i\delta_{x_i}$. A population statistic $s_0:\mathcal P_2(\mathbb R^d)\to I$, where $I$ is a bounded open interval containing zero, determines a common aggregate. Assume regular empirical lifts, Wasserstein continuity, and the cutoff

$$
M_2(m):=\int |y|^2\,dm(y)>R^2
\quad\Longrightarrow\quad s_0(m)=0.
$$

Individual velocity $b(t,r,y)$ is bounded, spatially Lipschitz, coordinatewise separable, sufficiently regular, and strictly increasing in the aggregate $r$ in every coordinate.

Given terminal positions $X$ at time $T$, freeze a proposed aggregate $r$ and solve backward:

$$
\dot Y_i^r=b(t,r,Y_i^r),\qquad Y_i^r(T)=x_i.
$$

A Nash equilibrium satisfies $r=s_0(m_{Y^r(0)})$. Such a fixed point always exists by continuity and bounded travel.

An alternative construction takes the Kružkov entropy solution of the balance law

$$
\partial_t v+\operatorname{div}_X F(t,v,X)
=S(t,v,X),\qquad v(0,X)=s_0(m_X),
$$

where $B(t,r,y)=\int_0^r b(t,s,y)\,ds$, $F=(B(t,r,x_i))_i$, and $S$ is its spatial divergence holding $r$ fixed. For smooth solutions, cancellation gives transport along characteristics with constant aggregate, immediately establishing equilibrium consistency. The difficulty arises after characteristics intersect and shocks develop.

## Exact result

Entropy solutions exist under the stated regularity assumptions. Whether **every entropy solution selects a Nash equilibrium at every $T>0$, for Lebesgue-almost every $X$**, depends on the interpretation of bounded intrinsic derivative $D_ms_0$.

| Uniform derivative bound | Universal selection |
|---|---|
| Pointwise over all $m,y$ | Every $d,N\geq1$ |
| Essential under every $m$, with a common bound | Every $d,N\geq1$ |
| Mean-square, $\sup_m\int|D_ms_0|^2\,dm<\infty$ | Exactly $d=N=1$ |

## Why the derivative bound matters

Under the pointwise bound $C$, the segment-integral formula for the measure derivative gives

$$
|s_0((1-\theta)m+\theta\delta_z)-s_0(m)|
\leq C\theta\left(|z|+\int|y|\,dm\right).
$$

Choose $\theta=a^{-2}$ and $z=aAe$, with $e$ a unit vector and $A>|R|$. The perturbed second moment exceeds $R^2$, activating the cutoff, while the right-hand side tends to zero. Thus $s_0\equiv0$. Entropy inequalities then force every solution to vanish. A common essential bound yields the same conclusion by adding a vanishing atom at each fixed spatial point and invoking joint continuity.

Mean-square boundedness permits genuinely nonzero statistics. For $s_0(m)=f(M_2(m))$,

$$
D_ms_0(m,y)=2f'(M_2(m))y,\qquad
\int|D_ms_0|^2dm=4M_2(m)f'(M_2(m))^2.
$$

A smooth cutoff profile makes this uniformly bounded despite linear spatial growth.

## Proof strategy and obstruction

When $d=N=1$, spatial order controls shocks. A hypothetical discrepancy at aggregate $r$ produces nearby levels $p<r<q$ whose backward trajectories enter an initial interval lying entirely above $q$ or below $p$. Track the one-sided entropy densities $l=2(q-v)_+$ and $u=2(v-p)_+$. Convexity of $B$ gives their currents the interaction sign

$$
lj_u-j_lu\leq0.
$$

Moving weights, synchronized entropy inequalities and spatial averaging prevent positive ordered interactions from forming. Intermediate values are consequently excluded near the terminal position, contradicting the discrepancy almost everywhere.

For $dN>1$, a smooth moment plateau taking extreme values $0,a$ is combined with a temporary velocity pulse. Two moving open regions intersect early but later have distinct unique frozen equilibria. Clipped entropy inequalities propagate agreement with each extreme backward. Agreement in both late regions would force the solution to equal both constants on their earlier intersection, an impossibility.

**The failure persists.** For each fixed $d$ and $I$, one choice of primitives works for every $N$ with $dN>1$. For each such particle count and each entropy solution, there exist a nonempty time interval and a positive margin. At every time in that interval, the solution misses the unique frozen equilibrium by at least that margin on a positive-measure set. The interval and margin may depend on the solution and particle count. The classification concerns finite empirical populations and requires neither entropy uniqueness nor a continuum-limit argument.
