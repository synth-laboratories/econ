# FE-201 · Strong budget balance at fixed prices in multidimensional trade

### Setting and problem

One buyer faces $n\ge1$ sellers, each endowed with a distinct indivisible good. The buyer has additive values $b_i$ over a nonempty downward-closed feasibility family $\mathcal F$. Seller $i$ incurs opportunity cost $s_i$. All $2n$ coordinates are mutually independent, almost surely nonnegative and continuously distributed.

The expected first-best gains from trade are

$$
W^*=\mathbb E\!\left[\max_{S\in\mathcal F}
\sum_{i\in S}(b_i-s_i)\right].
$$

Can deterministic fixed prices approximate this benchmark while preserving the approximation rates of Cai, Goldner, Ma and Zhao (2021) under **ex-post strong budget balance**?

The mechanism announces nonnegative prices $p_i$ and a downward-closed menu $\mathcal H\subseteq\mathcal F$ before types are realized. Sellers accept whenever $s_i\le p_i$. The buyer maximizes $\sum_{i\in S}(b_i-p_i)$ over available menu bundles. Every purchased item satisfies $s_i\le p_i\le b_i$, ensuring individual rationality. The buyer pays exactly what each seller receives.

### Exact result

Let $W(\mathcal H,p)$ denote expected social gains under the welfare-minimizing utility-maximizing purchase at each profile. Define

$$
r=\min_i\Pr(s_i\le b_i)>0,\qquad
K=\lceil\log_2(2/r)\rceil,\quad
m=\lceil\log_2(2n)\rceil.
$$

**General feasibility.** Some deterministic price vector $q$ preserves the entire original menu and satisfies

$$
\boxed{W^*\le(2K+3)(4m+5)W(\mathcal F,q).}
$$

**Selectable feasibility.** If $\mathcal F$ is $(\delta,\eta)$-selectable, some deterministic downward-closed submenu $\mathcal M\subseteq\mathcal F$ and prices $p$ satisfy

$$
\boxed{\delta\eta W^*\le8K\,W(\mathcal M,p).}
$$

Both guarantees hold simultaneously for every utility-maximizing buyer choice. Both benchmark first best against the original feasibility family.

### Crux and derivation

The central difficulty is that efficient allocation depends on all private types, while the buyer maximizes her own surplus. Even when a posted price lies between cost and value, competition among feasible bundles can prevent efficient trades.

**Recovering surplus on the full menu.** Let $S^*$ be efficient, $X_i=(b_i-s_i)\mathbf1_{\{i\in S^*\}}$, and define

$$
B(p)=\sum_i\mathbb E[X_i\mathbf1_{\{s_i\le p_i\le b_i\}}].
$$

Consider marginal quantiles of $s_i$ and $-b_i$ with favorable probabilities $2^{-(j+1)}$, for $j=0,\ldots,K$. Replacing one coordinate by its cutoff makes the resulting efficient contribution independent of that coordinate. Monotonicity then bounds each quantile band's missed surplus by surplus captured at its cutoff. The final seller and buyer cutoffs overlap because $2^{-(K+1)}<r/2$. Summing both grids and the residual gives

$$
W^*\le(2K+3)B(p).
$$

Decompose captured surplus into buyer utility and expected seller surplus $\sigma$. Buyer optimality gives $B(p)\le W(\mathcal F,p)+\sigma$. Apply discounts

$$
q_i(t)=\max\{0,p_i-t\},\qquad
t=2^j\sigma/(2n),\quad 0\le j\le m.
$$

Each intermediate seller-surplus band $[t,2t)$ converts into buyer utility of at least $t$ per item. For the upper tail, independence bounds the probability that an excluding competitor prevents purchase. Writing $M$ for the best discounted welfare yields

$$
\sigma\le\sigma/2+2mM+2M,
$$

hence $\sigma\le4(m+1)M$. Choosing the better original or discounted vector proves the general bound.

**Exploiting selectability.** Write $z_i=\Pr(i\in S^*)$, and let $h_i(p)$ and $g_i(p)$ denote crossing probability and expected bilateral gain on crossing. A two-sided quantile argument recovers residual surplus with factor $4K$ per orientation, producing prices and retention probabilities satisfying

$$
a_ih_i(p_i)\le z_i,\qquad
\mathbb E[X_i]\le8K\,a_ig_i(p_i).
$$

Independent retention with probability $\delta a_i$ limits activation to $\delta z_i$. Selectability supplies a random nonempty downward-closed submenu under which each item can be added to every feasible active bundle with probability at least $\eta$. Addability is independent of the item's own gain and forces purchase almost surely when active. Averaging therefore gives a deterministic submenu satisfying

$$
W(\mathcal M,p)\ge\delta\eta\sum_i a_ig_i(p_i).
$$

Summation proves the selectable bound.

### Scope

The selectable factor is independent of $n$ for fixed $r,\delta,\eta$. Neither theorem requires bounded support or finite expectations. Both are existential and provide no computational efficiency guarantee. Harbor compiled both branches. Human review is pending.
