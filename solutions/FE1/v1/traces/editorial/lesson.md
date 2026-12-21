# How information acquisition axioms force relative entropy

## Signals and decisions

In each health state $i$, a diagnostic test produces signals according to a probability law $\mu_i$. The log-likelihood ratio $L_{ik}=\log(d\mu_i/d\mu_k)$ measures evidence for state $i$ relative to $k$. Assume finitely many states, mutual absolute continuity, and finite absolute mixed log-likelihood moments of every order.

Cost respects Blackwell monotonicity (better decisions imply weakly higher cost), independent additivity, and proportionality under a state-independent revelation lottery. The target is uniform continuity in the distance $d_N$, combining total variation of log-likelihood laws and raw moment differences through coordinate order $N$. The stronger result expresses cost as a weighted sum of directed KL divergences with fixed weights $\beta_{ik}\ge0$. Each divergence is $\mathbb E_i L_{ik}$, giving the bound $|C(X)-C(Y)|\le(\sum_{i\ne k}\beta_{ik})d_1(X,Y)$.

## From experiments to individual signals

Suppose an observed lottery selects experiment $P$ with probability $p$ and $Q$ with probability $q=1-p$. Compare its dilution at small probability $t$ with two independent revelations of probabilities $pt$ and $qt$. The latter yields both observations with probability $pqt^2$. Blackwell comparisons and the axioms bound their cost difference by terms of order $t^2$. Dividing by $t$ and sending $t$ to zero gives exact affinity, $C(pP\oplus qQ)=pC(P)+qC(Q)$.

Choose a dominating measure and let $x_i$ be the density of a given signal in state $i$. The optimized payoff contribution for a bounded menu $A$ and prior $\pi$ is

$$
H(x)=\sup_{a\in A}\sum_i\pi_i x_i a_i.
$$

$H$ is convex and positively homogeneous. Balanced families of columns with sum $t\mathbf 1$ define experiments after normalizing by $t$. A single arbitrary positive column can be completed to such a family using positive basis columns. Subtracting an experiment made entirely of the basis columns cancels the completion terms. Mixture affinity and Blackwell monotonicity give a unique, order-preserving price for each represented difference of decision values. The resulting normalized column price $f$ is convex, homogeneous and satisfies $f(\mathbf1)=0$. For finite experiments with column weights $w_a$, cost becomes $\sum_a w_af(x^a)$.

## Why logarithms appear

Independent observations multiply density columns coordinatewise. Additivity therefore constrains sums of $f(xy)$ over balanced families. A homogeneous function whose sum is proportional to every balanced family's total must be linear, as comparing two basis completions shows.

For $\sum_b y^b=t\mathbf1$, additivity makes $\sum_b f(xy^b)-tf(x)$ linear in $x$. Its coefficients are differences of values at $\mathbf1+e_i$ and $\mathbf1$. Thus, with $P_i(y)=f((\mathbf1+e_i)y)-f(y)$, the balanced sum of $f(xy)-\sum_i x_iP_i(y)$ is proportional to $t$. Applying the principle in $y$ gives

$$
f(xy)=\sum_i x_iP_i(y)+\sum_k y_kR_k(x),
$$

Evaluating triple products in both associative groupings yields component charges $h_i$ with $h_i(xy)=h_i(x)+h_i(y)$. Their expressions through the convex function $f$ give continuity along coordinate rays. The charges are therefore linear combinations of coordinate logarithms. Homogeneity forces each row's coefficients to sum to zero, and midpoint convexity forces its off-diagonal coefficients to be nonpositive. Equivalently,

$$
f(x)=\sum_{i\ne k}\beta_{ik}x_i\log(x_i/x_k)+b\cdot x,
\qquad \beta_{ik}\ge0.
$$

The linear correction vanishes upon integration because densities integrate to one and $\sum_i b_i=0$.

## Crossing the unbounded-likelihood barrier

To justify integrating the column price, choose basis columns representing every point of a compact positive box with strictly positive coordinates. Each decision envelope's interpolation gap is the infimum of a positively weighted sum of action losses at the basis columns. Small relative coordinate changes give multiplicative bounds simultaneously for all menus. A finite partition transfers these bounds to both the price of the integrated gap and the integral of the pointwise price. Shrinking the error proves equality.

For unbounded likelihoods, fix a reference state $j$ and let $w=c\sum_k L_{kj}^2$, with $c>0$ small enough that $\mathbb E_i w<1$ for every state. The auxiliary experiment $W$ has signal measure $w\,d\mu_i$ and a separate atom carrying the remaining probability. This weighting preserves likelihood ratios on the retained branch, and all-order moments ensure $W$ belongs to the domain. Let $A_n$ instead retain weight $a_n=\tfrac12\mathbf1_{\{w\le n\}}$ and pool the rest.

Every $A_n$ has bounded log-likelihood ratios and hence the KL formula. Multiply $n/2\le w+na_n$ by the payoff loss from using any constant action. The pooled atoms contribute nonnegative losses. Writing $s_a$ for constant-action payoff, rearrange to obtain $(1+n/2)s_a\le V_D(W)+nV_D(A_n)-nV_D(X)/2$. Maximizing over actions gives $n[G_D(X)/2-G_D(A_n)]\le G_D(W)$, where $G_D$ is the gain over uninformed decision-making. Mixture affinity and monotonicity transfer this to cost,

$$
0\le\tfrac12 C(X)-C(A_n)\le C(W)/n.
$$

The same finite-cost experiment controls every tail. The KL formula for $A_n$ converges by dominated convergence to half the KL formula for $X$, including a pooled-atom term that tends to zero. This proves the representation on the full domain and gives the desired uniform continuity.
