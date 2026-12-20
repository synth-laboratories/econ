# FE-212 · Local sources and replicator attractors

*FE212 · Human review pending*

**Result.** The content of a sink equilibrium can fail to attract nearby replicator trajectories without containing any local source. A five-player binary-action game establishes this even when mixed sources are allowed. Its unique sink has invariant content, yet every neighborhood contains an interior initial condition whose trajectory eventually remains a fixed positive distance away.

### Setting and problem

The response graph of a finite game connects pure profiles by unilateral weakly profitable deviations. A sink equilibrium is a strongly connected component with no outgoing edge. Its **content** $C$ consists of mixed profiles whose product of supports lies entirely within the component.

A local source is a point $p\in C$ on a product face $F=\prod_i\Delta(B_i)$ extending outside $C$, such that every player satisfies

$$
\operatorname{supp}(p_i)=\arg\min_{a\in B_i}u_i(a,p_{-i}).
$$

The conjecture asks whether failure of replicator attraction necessarily produces such a point. The crux is that a source requires simultaneous payoff comparisons, whereas replicator growth accumulates across changing payoff environments.

### Construction and static obstruction

Let $x,y,s,q,r$ denote probabilities of playing action one. Action zero pays zero. With $c=17/64$, specify action-one gains by

$$
\begin{aligned}
g_x&=sr-c-y,&g_y&=(1-s)(1-r)-c-x,\\
g_s&=g_r=2q-1,&g_q&=1-2s.
\end{aligned}
$$

These multilinear gains define a finite normal-form game. Its replicator equations are $\dot p_i=p_i(1-p_i)g_i$.

The unique sink comprises the 24 vertices with $xy=0$. Joint adoption is strictly unprofitable for either entrant. The improvement cycle of $(s,q)$, together with $r$'s preference to match $q$, connects all environmental configurations, permitting profitable entry and exit by either adopter. Every excluded vertex admits a profitable move into the sink. Consequently,

$$
C=\{xy=0\},\qquad d_\infty(p,C)=\min(x,y).
$$

The replicator factors preserve zero coordinates, making $C$ invariant.

Any extending face must permit adoption by both players. At a source, neither share can equal one, since the other player's supported action zero would then strictly outperform adoption. Both therefore support zero, requiring

$$
sr\ge c+y,\qquad (1-s)(1-r)\ge c+x.
$$

This is impossible: whichever of $r$ and $1-s$ is smaller gives
$\min\{sr,(1-s)(1-r)\}\le s(1-s)\le1/4<c$.

### Dynamic escape

Introduce log odds $a_i=\log[p_i/(1-p_i)]$, so $\dot a_i=g_i$. The bounded Lipschitz field gives unique complete interior trajectories. Initialize $s=r=3/4,\ q=1/2$. Synchronization persists. Writing $z=s-1/2,\ w=q-1/2$, differentiation gives the conserved quantity

$$
(1/4-z^2)(1/4-w^2)=3/64.
$$

Hence $z^2+w^2\ge1/16,\ |zw|\le1/16$, and $|a_q|\le K=\log3$.

Define the corrected mean and imbalance

$$
W=\tfrac12(a_x+a_y)+zw,\qquad R=a_x-a_y+a_q.
$$

Since $(zw)'=(w^2-z^2)/2$, substitution yields

$$
\dot W=\frac{z^2+w^2}{2}-\frac1{64}-\frac{x+y}{2},
\qquad \dot R=x-y.
$$

The oscillator thus supplies positive cumulative growth when both shares are small.

Set $L=-\log160$ and vary initial log odds as $a_x=L+\ell,\ a_y=L-\ell$, with $\ell\in[-K,K]$. Above $K$, imbalance increases permanently; below $-K$, it decreases permanently. Parameters escaping through either threshold form disjoint nonempty open sets. Connectedness therefore selects a trajectory satisfying $|R|\le K$ for all time.

Along it, each adoption log odds differs from $W$ by at most $K+1/16$. When $W\le L+1/16$, bounding the two odds gives $x+y\le1/35$, hence

$$
\dot W\ge1/64-1/70>1/1024.
$$

Since $W(0)=L$, backward integration forces both shares toward zero, while forward crossing below $L$ is impossible. Thus each forward log odds exceeds $L-K-1/16$, giving

$$
\boxed{d_\infty(p(t),C)\ge1/513\quad(t\ge0).}
$$

Starting this orbit sufficiently far in the past defeats both uniform and pointwise attraction.

**Scope.** The counterexample refutes necessity for exact sink content under continuous-time multipopulation replicator dynamics. It establishes neither minimality nor robustness to payoff perturbations.