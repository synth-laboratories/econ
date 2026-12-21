# Why the economic axioms settle continuity

The objects being priced are statistical experiments. There is a finite state set, and in each state there is a probability law governing the same observable signal. The laws have common null sets. Every absolute mixed moment of their log likelihood ratios is finite, but the ratios themselves can be unbounded. A cost is real, finite, and nonnegative. Blackwell monotonicity says that garbling a signal cannot increase its cost. Additivity concerns observations taken independently conditional on the state, and dilution says that paying for a state-independent chance of seeing an experiment scales its cost by that chance.

The question is whether closeness of experiments in the log likelihood law and mixed-moment distance already implies closeness of their costs. The theorem actually pins down every possible cost:

$$C(X)=\sum_{i\ne k}\beta_{ik}\int \log(d\mu_i^X/d\mu_k^X)\,d\mu_i^X,\qquad \beta_{ik}\ge0.$$

These first log likelihood moments occur in the metric $d_N$ for every $N\ge1$. Consequently $|C(X)-C(Y)|\le(\sum_{i\ne k}\beta_{ik})d_N(X,Y)$ uniformly over the domain. The challenge is that there is no assumed continuity at any stage of the proof, including when the original likelihood ratios are unbounded.

## Establishing the price of a decision-value gap

Let $M$ be an observed mixture of $P$ and $Q$ with weights $p$ and $q=1-p$. Independently revealing these two experiments at probabilities $pt$ and $qt$ gives an experiment $Y_t$ with cost $t(pC(P)+qC(Q))$. Its probability of showing both is $r=pqt^2$. Thinning the single-observation branches and discarding the double-observation branch produces a dilution of $M$ at probability $t-\max(p,q)t^2$. Conversely, independently acquire the dilution of $M$ at probability $t$ and the joint experiment $P\times Q$ at probability $r$. The available double observation then has probability $r$, and on the complementary branch the probabilities of available $P$ or $Q$ alone are at least $pt-r$ and $qt-r$. Thinning yields $Y_t$. By the cost axioms, this sandwiches $C(Y_t)$ between $(t-\max(p,q)t^2)C(M)$ and $tC(M)+r(C(P)+C(Q))$. Divide by $t$ and let $t$ go to zero. The equality $C(M)=pC(P)+qC(Q)$ follows without assuming continuity of $C$.

Given a prior and menu, the optimized payoff at a signal with positive density vector $x$ is an envelope $H(x)=\sup_a \sum_i\pi_i x_i a_i$. It is positively homogeneous and convex. The total decision value is obtained by integrating $H$ against a dominating measure. Agreement of all decision values is Blackwell equivalence. Affinity of cost under observed mixtures lets one assign a linear price to finite linear combinations of differences of decision values. To see why the price is well-defined and respects order, collect the positive terms on one side and the negative terms on the other, normalize by their common total mass (adding a common uninformative experiment as needed), and apply Blackwell monotonicity to the resulting mixtures. A pointwise inequality across all decision problems is then an inequality of prices.

For a column $x>0$, pick a basis $b_1,\ldots,b_m$ consisting of positive columns with sum $\mathbf1$. Express $x=\sum_i\alpha_i(x)b_i$. Even if some coefficients are negative, the formal gap $H(x)-\sum_i\alpha_i(x)H(b_i)$ has balanced positive and negative column totals. Both sides can be completed by common positive columns to a multiple of $\mathbf1$, so the gap has a price. Call that price $g(x)$. Set $f(x)=g(x)-\lambda(x)g(\mathbf1)$ for any linear functional $\lambda$ with $\lambda(\mathbf1)=1$. Then $f(\mathbf1)=0$. For balanced columns $x^a$ summing to $\mathbf1$, the basis contributions sum to the decision value of the basis experiment. Thus $C(X)=\sum_a f(x^a)$. Homogeneity of $H$ yields homogeneity of $f$. Convexity of $H$ gives the inequality between prices that makes $f$ convex, since the basis and normalization terms are linear in $x$.

## Independent multiplication and logarithms

A useful linearity fact is that if a homogeneous function $g$ has a constant sum over every positive finite column family summing to $\mathbf1$, then $g$ is linear. Indeed, compare columns proportional to $u,v$ with one column proportional to $u+v$, using the same positive completing column to bring the total to $\mathbf1$. Homogeneity gives $g(u)+g(v)=g(u+v)$. This additivity and positive real homogeneity identify a linear functional on the positive orthant by extension to differences of positive vectors.

For a fixed balanced family $Y$ of columns $y$, independent additivity implies that $x\mapsto\sum_{y\in Y}f(xy)-f(x)$ has constant sum on balanced $X$. It is therefore linear. Here $xy$ means coordinatewise multiplication. Evaluate this linear function on $\mathbf1+e_i$ and $\mathbf1$ and subtract to identify its coefficient in coordinate $i$. Writing $P_i(y)=f((\mathbf1+e_i)y)-f(y)$, one finds that for fixed $x$, the homogeneous function of $y$ given by $f(xy)-\sum_i x_iP_i(y)$ also has constant sum on every balanced $Y$. Applying the same linearity fact again yields

$$f(xy)=x\cdot P(y)+y\cdot R(x).$$

For clarity, one can symmetrize this equation by setting $Q=(P+R)/2$. Its right side becomes $x\cdot Q(y)+y\cdot Q(x)$. Associativity of column products now implies, for each $y$,

$$z\cdot[Q(xy)-yQ(x)]=x\cdot[Q(yz)-yQ(z)].$$

The two sides show that $Q(xy)-yQ(x)=M(y)x$ for a symmetric matrix $M(y)$, since testing against any fixed positive basis $z$ makes every component linear in $x$. Applying the matrix identity to two successive products gives $M(yz)=\operatorname{diag}(z)M(y)+M(z)\operatorname{diag}(y)$. Its diagonal entries consequently obey the logarithmic equation $h_i(yz)=h_i(y)+h_i(z)$ for $h_i(y)=M_{ii}(y)/y_i$. Symmetry forces the off-diagonal entries to satisfy $(z_i-z_j)M_{ij}(y)=(y_i-y_j)M_{ij}(z)$, so those entries are linear in $y$. By putting $x=\mathbf1$ into the column identities, these equations give $f(x)=\sum_i x_i h_i(x)+b\cdot x$ for some linear correction $b\cdot x$.

The convexity of finite $f$ on the open positive orthant gives continuity there. Its derived functions $P,R,Q,M$ are continuous as well, as their components can be computed from evaluations at fixed positive bases. Each additive multiplicative charge is thus a linear combination of coordinate logarithms, $h_i(x)=\sum_k a_{ik}\log x_k$. Homogeneity requires $\sum_k a_{ik}=0$ in every row, since scaling $x$ would otherwise introduce extra terms proportional to $x_i\log t$. With this explicit differentiable expression, convexity along coordinate $k$ implies $a_{kk}x_k-\sum_{i\ne k}a_{ik}x_i\ge0$ for every positive $x$. Letting an individual $x_i$ for $i\ne k$ grow arbitrarily large shows $a_{ik}\le0$. So $\beta_{ik}=-a_{ik}\ge0$ and $f(x)=\sum_{i\ne k}\beta_{ik}x_i\log(x_i/x_k)+b\cdot x$. Normalization implies $b\cdot\mathbf1=0$. The linear term vanishes when summing the columns in a probability experiment. This is the asserted formula for finite experiments.

## Why arbitrary experiments are also priced this way

For bounded likelihood ratios, use a reference signal law and its density vector $x$. The possible $x$ lie in a compact positive box. Take the basis $b_i$ sufficiently close to coordinate axes (yet strictly positive), so that all $\alpha_i(x)$ on the box are strictly positive. Consider now the reverse gap

$$G_x(H)=\sum_i\alpha_i(x)H(b_i)-H(x)
=\inf_a\sum_i\alpha_i(x)\bigl(H(b_i)-\sum_k\pi_k(b_i)_k a_k\bigr).$$

All the losses inside the sum are nonnegative. A small relative change of the coefficients gives a multiplicative bound on the gap, for every decision problem at once, regardless of which action solves it. Partition the box into finitely many regions and take a representative $x$ in each region. The positive continuous coefficient functions can be approximated uniformly in relative error on this compact box. The integrated gap lies between the corresponding $(1-\varepsilon)$ and $(1+\varepsilon)$ finite weighted sums of representative gaps, in the pointwise order over menus. The price respects these bounds. The same bounds apply to the integral of the individual gap prices. Each individual price is given by the established column function up to a linear term. Shrinking $\varepsilon$ makes the two prices agree. Since the density vector integrates to $\mathbf1$, the basis completion cancels in the resulting experiment cost and $C(X)=\int f(x)$.

The unbounded case requires a different argument. Choose a reference state $j$ and define a nonnegative weight $w=c\sum_k L_{kj}^2$ with $c>0$ chosen so that $\int w\,d\mu_i<1$ in all states. The auxiliary experiment $W$ has retained signal measure $w\,d\mu_i$ and a separate pooled atom of the remaining mass. On the retained branch likelihood ratios are unchanged. Each of its mixed absolute log likelihood moments is finite because weighting only multiplies the old integrand by a polynomial in likelihood logs. Pooling adds one atom with positive state probabilities. In particular $W$ belongs to the domain and has finite cost.

Truncate via $a_n=\tfrac12\mathbf1_{\{w\le n\}}$, retaining the weighted signal and pooling the rest to obtain $A_n$. On its retained branch the reference log likelihoods are bounded by $\sqrt{n/c}$, while the pooled probabilities lie in $[1/2,1]$. Hence the bounded-domain formula applies to $A_n$. Also $A_n$ is a garbling of the half-dilution of $X$.

The crucial reverse estimate uses $a_n+w/n\ge1/2$ pointwise. In any decision problem, take an approximately optimal no-information action with payoff $\ell(x)$, which is linear in the density vector. The gain from using the observed signal wherever retained, and this fixed action when it is pooled, is at least $\int v[H(x)-\ell(x)]$ up to the arbitrarily small approximation to the no-information optimum, for any retention weight $v$. The losses $H(x)-\ell(x)$ are nonnegative. For the constant half retention, the no-information action is optimal on its pooled branch because pooling is independent of the state. Thus the gain of the half-dilution is at most the gain of $A_n$ plus $1/n$ times that of $W$, after taking the action-approximation error to zero. This holds simultaneously for all decision problems. The linear order-preserving price of their gain differences converts it to

$$0\le\tfrac12 C(X)-C(A_n)\le C(W)/n.$$

Because the same finite-cost $W$ serves all $n$, the upper bound vanishes. Separately, the directed divergence of $A_n$ is

$$\int a_nL_{ik}\,d\mu_i+q_i^n\log(q_i^n/q_k^n),\qquad q_i^n=1-\int a_n\,d\mu_i.$$

Dominated convergence sends the first term to half the original divergence, while $q_i^n,q_k^n\to1/2$ sends the second term to zero. The cost and divergence limits therefore match. This is where the full moment domain matters for this proof: it makes the tail-weighted experiment $W$ admissible, letting its single finite price control arbitrarily large likelihood tails without invoking continuity of cost.
