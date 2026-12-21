# Approximate Pure Equilibria in Weighted Congestion Games

**Previous solution · 30 October 2026 · [SOMEBODYJUN/co-work-anl · A Linear Nonexistence Bound for Approximate Pure Nash Equilibria in Weighted Congestion Games](https://github.com/SOMEBODYJUN/co-work-anl/blob/057468b3fbfe99cd6ed32cfa099734a9ab3a4055/archives/weighted-congestion/papers/linear-article-assets/linear_threshold_article.tex)**

The earlier draft gives the same Θ(d) result and a stronger asymptotic lower bound of d/10 for d ≥ 2²⁰. Its Git history traces the construction to October 16. The manuscript omits author names. Its proof and peer-review status have not been independently verified here. See the [October 16 construction](https://github.com/SOMEBODYJUN/co-work-anl/blob/6fea2ee6b5117033eb3b522853f18a31cf396c6f/research/current/weighted_congestion/linear_degree_allstate_lower_bound.md). Dates refer to Git records.

### Setting and result

Consider a finite economy in which players compete for congestible resources. Each player $i$ has demand $w_i>0$ and chooses a single feasible bundle $s_i$ of resources. Resource $e$ experiences load $x_e(s)=\sum_{i:e\in s_i}w_i$ and has polynomial latency
$$
\ell_e(x)=\sum_{k=0}^{d}a_{ek}x^k,\qquad a_{ek}\geq0.
$$
Player $i$'s cost is $C_i(s)=\sum_{e\in s_i}\ell_e(x_e(s))$.

Unequal demands can prevent the existence of a pure Nash equilibrium. How much slack in individual optimality restores a universal existence guarantee? An $\alpha$-approximate pure Nash equilibrium requires
$$
C_i(s)\leq\alpha C_i(t_i,s_{-i})
$$
for every player and feasible unilateral deviation.

**Theorem.** The least universal approximation factor $\alpha^*(d)$ exists for every nonnegative integer $d$ and satisfies
$$
\boxed{\frac d{128}<\alpha^*(d)\leq d+1\qquad(d\geq16).}
$$
Consequently, $\alpha^*(d)=\Theta(d)$. The worst-case approximation required grows linearly with polynomial degree.

### Upper bound — controlling congestion externalities

The central observation is that polynomial degree bounds the discrepancy between private incentives and changes in demand-weighted total latency. Define
$$
\Phi(s)=\sum_e x_e(s)\ell_e(x_e(s))
       =\sum_i w_iC_i(s).
$$

Factoring the difference of powers gives
$$
w(x+w)^k\leq(x+w)^{k+1}-x^{k+1}
\leq(k+1)w(x+w)^k.
$$
Multiplying by the nonnegative coefficients and summing shows that admitting a player of weight $w$ increases aggregate cost by between $w\ell_e(x+w)$ and $(d+1)w\ell_e(x+w)$.

Applying the upper estimate to resources entered and the lower estimate to resources abandoned yields, for any unilateral deviation $s'$,
$$
\Phi(s')-\Phi(s)
\leq w_i\big[(d+1)C_i(s')-C_i(s)\big].
$$
At a global minimizer, the left side is nonnegative. Hence every minimizer is a $(d+1)$-approximate equilibrium.

For each game, admissible factors form a finite union of closed sets, one per feasible profile. Intersecting across games preserves closedness. The upper bound ensures nonemptiness, so the universal infimum is attained.

### Lower bound — incompatible individual incentives

Suppose $128\alpha\leq d$. Construct a binary-choice game with a unit-weight root and $d^d$ chains, each containing $d$ rows of $d$ players. Weights decrease by a factor $2d$ down successive rows. Every resource has latency proportional to $x^d$.

Let $c$ denote the root's choice. Terminal resources penalize players agreeing with the root. Resources connecting successive rows penalize parents whose children unanimously oppose them. The difficulty is that switching away from $c$ can itself generate substantial congestion.

Ordered pair resources resolve this difficulty. Set $q=3/4$, and for position $j$ in a row of scale $A$, define
$$
g_j=q^j+q^{d-1-j},\qquad S_j=\frac{dA}{4}g_j.
$$
Whenever a row contains players choosing $c$, select the earliest such player in an ordering reversed between the two choices. After switching, her pair costs are at most $Ag_j$. Any substantial additional congestion is offset by a large existing pair cost $F_j$.

When her external charge falls from at least $S_j$ to at most $q^dS_j$, the resulting estimates give
$$
\alpha C_j(s')\leq\tfrac34S_j+F_j<C_j(s).
$$
Thus every terminal player must oppose the root. The same argument propagates upward through every chain.

Finally, write $R=d^d\sum_jg_j$. The root now pays at least $R$, while switching costs at most $2Rq^d$. Since $dq^d\leq1$ for $d\geq16$, approximate optimality would imply
$$
R\leq2\alpha Rq^d\leq R/2,
$$
a contradiction.

### Scope

The result establishes the exact asymptotic order for unrestricted finite populations and positive real weights. The optimal leading constant remains undetermined. The proof establishes existence without guaranteeing efficient computation or convergence of decentralized adjustment.
