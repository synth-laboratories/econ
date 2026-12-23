# Two-agent posterior polarization with an asymmetric prior

FE233 · v1 · Human technical review pending

## Abstract

Fix a binary prior $p\in(0,1)$ with $p\ne 1/2$ and a real exponent $\alpha>2$. The greatest expected value of $|X_1-X_2|^\alpha$ is a convergent series of differences between explicitly evaluated dyadic grid maxima. The partial sum at grid spacing $2^{-M}$ lies below the value by at most $2\alpha\,2^{-M}$. The estimate comes from state-dependent rounding that moves each posterior at most one grid step and preserves exact Bayesian calibration. Any weak subsequential limit of the specified optimal grid laws gives an attaining experiment at the original prior. The upper bound applies to measurable signals on arbitrary signal spaces.

## Prior work

Burdzy and Pitman ask about powers of the posterior gap at a fixed common mean in [Problem 5.3, pp. 10–11](https://arxiv.org/pdf/1903.07773v1#page=10). They trace the broader optimization problem to Dubins and Pitman [p. 224](https://link.springer.com/content/pdf/10.1007/BF00538887.pdf#page=6). Arieli and Babichenko ask which information structures maximize polarization at powers above two in [§4, footnote 4](https://arxiv.org/pdf/2202.01846v1#page=13).

The calibration programs, approximation arguments and existence of maximizers have precedents. Arieli, Babichenko and Sandomirskiy discuss grid programs in [§5](https://arxiv.org/html/2307.07672v2#S5) and give abstract attainment in [Appendix B](https://arxiv.org/html/2307.07672v2#A2). Kravchenko gives finite-support approximation, fixed-support calibration constraints and a dual representation in [§3](https://arxiv.org/pdf/2405.04375v1#page=12). Burdzy and Pal approximate posterior laws by coarsening signals in [Lemma 2.2](https://arxiv.org/pdf/1912.00126#page=5). Cichomski gives coordinatewise approximation within $1/n$ using up to $n$ values per coordinate, where those values can depend on the original law, in [Proposition 2.1](https://arxiv.org/pdf/2007.08022#page=6).

Kravchenko states a symmetric-prior value in [Theorem 1.3](https://arxiv.org/pdf/2405.04375v1#page=4). An equal mixture of an experiment and its state reflection has prior one half and preserves the gap distribution. This can be implemented by informing both agents which branch was drawn, with the reflected branch replacing each posterior $x$ by $1-x$. The stated symmetric-prior upper bound would therefore apply to all priors. In the high-power regime, varying the mixing weights of the paired extremal policies preserves the gap distribution as the prior ranges between their two priors. This yields an earlier proposed solution on that interval, conditional on the upper bound. The policies are described by Burdzy and Pitman in [equation (5.5)](https://arxiv.org/pdf/1903.07773#page=11) and by Kravchenko in [§3.2.1](https://arxiv.org/pdf/2405.04375v1#page=17). The continuum inequality addressed by numerical optimization in Kravchenko’s [Appendix H](https://arxiv.org/pdf/2405.04375v1#page=28) remains uncertified here.

Liu’s preservation result for a prior and finitely many continuous payoff moments gives a countable realization of an optimizer’s value once an optimizer is given [Theorem 1.1](https://zenodo.org/records/25460751/files/kravchenko.pdf#page=1). The result below supplies an explicit finite calculation on each fixed grid, a uniform remainder estimate and an attaining law obtained from optimal grid experiments.

## Model and theorem

Let $(\Omega,\mathcal F,\mathbb P)$ be any probability space with a measurable state $\theta\in\{0,1\}$ satisfying $\mathbb P(\theta=1)=p$. For each agent $a\in\{1,2\}$, let $S_a$ be a measurable signal into an arbitrary measurable space and write $\mathcal G_a=\sigma(S_a)$. A posterior is a $\mathcal G_a$-measurable $X_a\in[0,1]$ such that for every $E\in\mathcal G_a$,

$$
\int_E \theta\,d\mathbb P=\int_E X_a\,d\mathbb P.
$$

Such a version exists by taking the conditional expectation of $\theta$ with respect to $\mathcal G_a$ and clipping its values to $[0,1]$. Versions agree almost surely. Changes on a signal-measurable null set that preserve measurability leave these identities and the payoff intact. This definition covers signals with null individual realizations because it uses event integrals throughout. The designer may choose any joint law of the state and signals subject to the prior. Both conditional dependence and unequal posterior marginals are permitted.

Let $V(p,\alpha)$ be the supremum of $\mathbb E[|X_1-X_2|^\alpha]$ over these experiments. For $n\ge1$, let $L_n=L_n(p,\alpha)$ be the finite number computed by the matrix and fold below.

**Theorem.** For every $0<p<1$ with $p\ne 1/2$ and every real $\alpha>2$, put $d_m=L_{2^{m+1}}-L_{2^m}$ for $m\ge0$. Then $d_m\ge0$ and

$$
V(p,\alpha)=\sum_{m=0}^{\infty}d_m.
$$

For each integer $M\ge0$, the truncation and its remainder satisfy

$$
\sum_{m=0}^{M-1}d_m=L_{2^M},
$$

$$
0\le V(p,\alpha)-L_{2^M}\le 2\alpha\,2^{-M}.
$$

At each dyadic grid choose the optimizer specified by the finite calculation. The resulting joint laws of the state and two reports have a weakly convergent subsequence. Every such subsequential limit attains $V(p,\alpha)$ when the designer draws a triple from it and privately reveals each agent’s own report.

## Bayesian calibration and weak compactness

Write $I=[0,1]$ and $K=\{0,1\}\times I^2$, with the discrete topology on the state. Denote points by $(t,x_1,x_2)$. For a probability law $\mu$ on $K$, a coordinate $a$ and a Borel set $B\subseteq I$, define two finite measures on $I$ by

$$
\eta_a(B)=\int_{\{x_a\in B\}} t\,d\mu,\qquad
\xi_a(B)=\int_{\{x_a\in B\}} x_a\,d\mu.
$$

Call $\mu$ feasible at $p$ when $\int t\,d\mu=p$ and $\eta_a=\xi_a$ for both agents.

For an arbitrary experiment in the model, push its probability law forward by the measurable map $(\theta,X_1,X_2)$. The pushforward preserves the prior and the payoff. For a Borel $B$, the event $\{X_a\in B\}$ belongs to $\mathcal G_a$. Applying the defining posterior identity to that event gives $\eta_a(B)=\xi_a(B)$ in the pushforward. Conversely, for a feasible $\mu$, take $K$ as the probability space and $x_a$ as agent $a$’s signal. Every event measurable with respect to this signal is a preimage of a Borel set $B\subseteq I$, because the collection of those preimages is already a sigma algebra. Equality of the two measures gives the posterior identity on each such event. The coordinate itself is thus a posterior version, including when individual report values have probability zero.

Calibration is equivalent to the following tests for every nonnegative continuous $g$ on $I$ and each agent:

$$
\int t\,g(x_a)\,d\mu=\int x_a\,g(x_a)\,d\mu.
$$

Equality of the measures implies equality of their integrals, also for every bounded nonnegative Borel $g$. In the other direction, take a nonempty closed $C\subseteq I$. The continuous functions $g_j(x)=\max\{0,1-j\,\mathrm{dist}(x,C)\}$ decrease pointwise to its indicator as $j\to\infty$. Bounded convergence yields equality on $C$. The measures also agree on the empty set and on $I$. Closed sets are stable under finite intersection and generate the Borel sigma algebra, so uniqueness for finite measures gives equality on all Borel sets.

The space of probabilities on the compact metric space $K$ is compact and metrizable in the weak topology. In particular, every sequence is tight and has a weakly convergent subsequence by Prokhorov’s theorem. For each continuous test, the integrands $t\,g(x_a)$ and $x_a\,g(x_a)$ are bounded and continuous on $K$, as is $t$. Thus the calibration tests and the prior each define weakly closed conditions. Their intersection, the feasible set at $p$, is compact. It contains the full-revelation law with mass $1-p$ at $(0,0,0)$ and mass $p$ at $(1,1,1)$.

Write $f_\alpha(x,y)=|x-y|^\alpha$ and let $F_\alpha(\mu)=\int f_\alpha(x_1,x_2)\,d\mu$. For positive bases the power is $\exp(\alpha\log|x-y|)$, extended at zero by $0^\alpha=0$. Since $\alpha>2$, this extension is continuous, and $F_\alpha$ is weakly continuous. It therefore has a maximum on the feasible set. The two directions of the realization argument identify that maximum with $V(p,\alpha)$.

## Evaluating the finite maximum

Fix $n\ge1$ and put $v_i=i/n$ for $i=0,\ldots,n$. Use a column for each triple $q=(t,i,j)$ with $t\in\{0,1\}$ and $i,j\in\{0,\ldots,n\}$. Order the columns lexicographically. The integer matrix $A_n$ has first two entries $1,t$ in column $q$. Its next block, indexed by $k=0,\ldots,n$, has entry $(nt-i)\mathbf 1_{\{i=k\}}$. Its last block has entry $(nt-j)\mathbf 1_{\{j=k\}}$. Put $b=(1,p,0,\ldots,0)^{\mathsf T}$.

For a weight vector $w$ on the columns, $w\ge0$ and $A_nw=b$ are exactly the grid feasibility conditions. The first two rows impose unit mass and prior $p$. A row in the first calibration block is $n$ times the difference between the state-one mass of the report $v_k$ and $v_k$ times its total mass for agent 1. The last block gives the same equality for agent 2. Equality on singletons gives equality on all Borel sets for each of these grid-supported measures. In particular a zero-mass report satisfies its row with both sides zero. The objective on the grid is the linear functional

$$
Q_n(w)=\sum_{t,i,j} w_{tij}
                  \left(\frac{|i-j|}{n}\right)^\alpha.
$$

For every nonempty subset $J$ of columns let $A_J$ be its submatrix. Compute $G_J=A_J^{\mathsf T}A_J$ and $D_J=\det G_J$. For $D_J>0$, compute

$$
z_J=\operatorname{adj}(G_J)A_J^{\mathsf T}b.
$$

Retain $J$ exactly when $D_J>0$, $z_J\ge0$ coordinatewise and $A_Jz_J=D_Jb$. The determinants are integers. For each positive determinant the remaining checks are affine comparisons in $p$ with integer coefficients. Assign each retained subset the score

$$
s_J=\frac{1}{D_J}\sum_{(t,i,j)\in J}
      (z_J)_{tij}\left(\frac{|i-j|}{n}\right)^\alpha.
$$

Start with $0$ and fold the scores, in lexicographic order of their ordered column lists, using

$$
(u,v)\longmapsto \frac{u+v+|u-v|}{2}.
$$

This is $\max(u,v)$ by the two possible signs of $u-v$. Its final output is $L_n$. Each level uses a finite list of determinants, adjugates, arithmetic operations, comparisons and powers of specified rational bases. All grid scores use the zero-base convention above.

To verify the maximum, first note that $u^{\mathsf T}G_Ju=\|A_Ju\|^2$. Thus independent columns give a positive definite Gram matrix with positive determinant, and dependent columns give a singular Gram matrix. Every retained $J$ supplies a feasible vector $z_J/D_J$ on $J$, extended by zero, with payoff $s_J$. Conversely, if a feasible $w$ has independent positive support $J$, its restriction $u$ satisfies $A_Ju=b$. Multiplying by $A_J^{\mathsf T}$ and then the adjugate gives $z_J=D_Ju$. Hence this support is retained and reproduces $w$ and its payoff.

For a feasible $w$ with dependent positive support, extend a nonzero kernel vector on that support by zero to a vector $e$ on all columns. Choose its sign so that $Q_n(e)\ge0$. The mass row gives $\sum_q e_q=0$, so $e$ has a negative entry. Set

$$
c=\min_{q:e_q<0}\frac{w_q}{-e_q}.
$$

All the ratios in this finite minimum are positive. Then $w+ce$ stays nonnegative, satisfies the same equations and has payoff $Q_n(w)+cQ_n(e)\ge Q_n(w)$. At least one formerly positive weight becomes zero, and all entries outside the old support stay zero. Repetition terminates at an independent support with payoff at least $Q_n(w)$. This proves $Q_n(w)\le L_n$ for every feasible grid law. The full-revelation vector achieves zero. If $L_n=0$ use that vector, and if $L_n>0$ use the first retained subset whose score equals $L_n$. This specifies an optimizer at every level, including ties.

On the binary grid, calibration forces every report of zero to occur in state zero and every report of one to occur in state one. Thus both reports equal the state almost surely and $L_1=0$. The next level can also be evaluated directly. On the grid $\{0,1/2,1\}$ let $O_t$ be the mass in state $t$ with exactly one middle report and $D_t$ the mass with two. All positive gaps occur on the events counted by $O_t$ and equal $1/2$. Adding the two middle-report calibration rows gives

$$
O_0+2D_0=O_1+2D_1.
$$

For each $t$, it follows that $O_0+O_1\le 2(O_t+D_t)\le 2\mathbb P(\theta=t)$. Put $r=\min(p,1-p)$. In each state $t$, place mass $r$ at $(t,1/2,t)$ and put the remaining state mass at $(t,t,t)$. The middle report then has equal mass from the two states, and the endpoint reports reveal the state. This achieves the bound, so the first series term is

$$
L_2=2\min(p,1-p)\,2^{-\alpha}.
$$

## Calibrated rounding at the fixed prior

Fix a feasible law $\mu$ and a grid size $n\ge1$. For $x\in I$ define the interpolation weights

$$
h_i(x)=\max\{0,1-|nx-i|\}.
$$

To verify their identities, put $k=\min\{\lfloor nx\rfloor,n-1\}$ and $\lambda=nx-k$. Then $0\le\lambda\le1$. The weights at $k$ and $k+1$ are $1-\lambda$ and $\lambda$. Every other integer is at distance at least one from $nx$. Consequently

$$
\sum_i h_i(x)=1,\qquad
\sum_i v_i h_i(x)=\frac{k+\lambda}{n}=x.
$$

A positive weight implies $|x-v_i|<1/n$. At a grid node all weight is on that node, including at zero and one.

For $t\in\{0,1\}$ put $\ell_1(x)=x$ and $\ell_0(x)=1-x$. Both are nonnegative affine functions. The interpolation identities give

$$
\sum_i \ell_t(v_i)h_i(x)=\ell_t(x).
$$

Define the rounding kernel $K_t(i,x)$ by

$$
K_t(i,x)=\frac{\ell_t(v_i)h_i(x)}{\ell_t(x)}
\quad\text{when }\ell_t(x)>0.
$$

When $\ell_t(x)=0$, set $K_t(i,x)=h_i(x)$. These are measurable nonnegative weights summing to one in both cases. At a zero denominator, all the nonnegative terms in the last interpolation sum are zero. Hence the kernel satisfies this identity everywhere.

$$
\ell_t(x)K_t(i,x)=\ell_t(v_i)h_i(x).
$$

This identity is the calibration step. Given the old triple $(t,x_1,x_2)$, keep $t$ and draw new grid reports $Y_1,Y_2$ with joint probability $K_t(i,x_1)K_t(j,x_2)$ at $(v_i,v_j)$. Integrating this finite kernel against $\mu$ defines the rounded law. The sum over both indices is one at each old triple, so the state distribution is unchanged. Summing out the other agent’s index gives, for either $a$,

$$
\mathbb P(t,Y_a=v_i)
 =\int \mathbf 1_{\{\theta=t\}}K_t(i,x_a)\,d\mu.
$$

Here $\mathbb P(t,Y_a=v_i)$ denotes the joint probability of state $t$ and the report. For $t=1$ apply calibration with the bounded Borel test $K_1(i,\cdot)$. For $t=0$ subtract the state-one test with $K_0(i,\cdot)$ from the integral of $K_0(i,x_a)$ over the whole law. In both cases the integral becomes $\int \ell_t(x_a)K_t(i,x_a)\,d\mu$. The kernel identity then gives

$$
\mathbb P(t,Y_a=v_i)=\ell_t(v_i)\int h_i(x_a)\,d\mu.
$$

Summing over the two states shows that the total report mass is $\int h_i(x_a)\,d\mu$. Its state-one part equals $v_i$ times that mass. This also proves the event identity for reports of zero mass. The rounded law is therefore grid feasible at exactly $p$.

It remains to control the effect on the payoff for real $\alpha$. The derivative of $u^\alpha$ on $(0,1]$ is $\alpha u^{\alpha-1}$, bounded above by $\alpha$. Its right derivative at zero is zero since $u^{\alpha-1}\to0$ as $u\downarrow0$. The mean value bound on $[0,1]$ and the reverse triangle inequality give, for $x,y,u,v\in I$,

$$
|f_\alpha(x,y)-f_\alpha(u,v)|
 \le \alpha\bigl(|x-u|+|y-v|\bigr).
$$

A report with positive kernel weight has positive interpolation weight, so each coordinate moves at most $1/n$. At each old triple, its payoff is at most the conditional average of the rounded payoff plus $2\alpha/n$. Integrating and using the finite maximum on the rounded law proves

$$
F_\alpha(\mu)\le L_n+\frac{2\alpha}{n}.
$$

Every grid optimizer is feasible for the unrestricted problem by the coordinate realization. Applying the last bound to a maximizing law yields

$$
0\le V(p,\alpha)-L_n\le\frac{2\alpha}{n}.
$$

## The series and an attaining joint experiment

Apply rounding on the $2n$ grid to an optimal law on the $n$ grid. Its old coordinate values $i/n$ are the nodes $2i/(2n)$. The interpolation weights, and hence the normalized kernel, fix every node. Thus the law on the finer grid has the same payoff and the same prior, giving $L_{2n}\ge L_n$.

For the dyadic levels the terms $d_m$ are now nonnegative. Their first $M$ terms telescope to $L_{2^M}-L_1=L_{2^M}$. The error bound gives $L_{2^M}\to V(p,\alpha)$ and bounds the remainder by $2\alpha\,2^{-M}$, including the empty truncation at $M=0$.

For each $m$, use the selected finite optimizer to form $\mu_m$ by placing its weights on $(t,i/2^m,j/2^m)$. Weak compactness gives a subsequence $\mu_{m_k}$ with increasing indices and a weak limit $\mu$. The fixed prior and both calibration equalities survive by closedness. Payoff continuity gives $F_\alpha(\mu)=\lim_k L_{2^{m_k}}=V(p,\alpha)$. To implement the optimizer, draw $(t,x_1,x_2)$ according to $\mu$, use $t$ as the state and reveal $x_a$ privately to agent $a$. Both reports are Bayesian posteriors under this single joint experiment at the original prior.

## Economic interpretation and scope

Calibration ties each report to the share of state-one outcomes among those receiving it. The rounding rule changes that share within old report groups by allocating the two states separately. The designer can use the state in this step because the object being chosen is a state-dependent experiment. The two auxiliary draws are independent conditional on the old triple. Dependence conditional on the state alone can still come from the old pair of posteriors.

Large gaps receive disproportionate weight at the exponents considered here. Even at the first grid that permits disagreement, the smaller state probability determines how much mass can earn the positive gap. At finer grids, the remainder controls the objective uniformly over experiments at the fixed prior. The calculation uses a subset enumeration whose size grows with the grid. The attaining law is specified through weak subsequential limits, with the choice of subsequence left open. The result concerns two agents at the stated asymmetric priors and real powers above two.

## Lean correspondence

The declarations are in namespace `FE233`. The posterior definition, law reduction and coordinate realization are `IsPosterior`, `actual_law` and `coordinate_posterior`. The calibration tests and weak closure are `calibrated_test`, `calibrated_of_tests` and `feasible_closed`. The finite calculation uses `integerMatrix`, `Retained`, `retained_score`, `fold_operation`, `move_support` and `grid_maximizer`. The approximation uses `hat`, `kernel`, `kernel_times_likelihood`, `kernel_calibrated`, `rounded_feasible`, `polarization_error` and `grid_approximation`. The binary base and dyadic monotonicity are `L_one` and `L_double`. The series and full conclusion are `seriesValue` and `resolution`. The formal conclusion uses existence of a sequence of optimal grid laws and one attaining cluster point. The lexicographic rule in this exposition specifies a way to break ties. The argument by continuity applies to any such sequence and every weak subsequential limit.

## Correction history

Initial version. [Prior work](review/prior.md)
