# Truthful multiunit auctions beyond half of optimal welfare

## Setting and exact result

An auctioneer sells $m$ identical indivisible units to $n$ privately informed bidders. Each bidder has an arbitrary nondecreasing valuation $v_i:\{0,\ldots,m\}\to\mathbb R_{\geq0}$, with $v_i(0)=0$, and quasilinear utility $v_i(q_i)-p_i$. The auctioneer learns preferences through adaptive value queries, each revealing one $v_i(j)$.

**Theorem.** For every $n\geq2$, $m\geq1$, and $\alpha>1/2$, any deterministic, feasible, dominant-strategy truthful mechanism guaranteeing

$$
\sum_i v_i(q_i)\geq
\alpha\max_{\sum_i k_i\leq m}\sum_i v_i(k_i)
$$

must make at least **$2m$ value queries** on some input.

More strongly, for every designated pair of bidders, some profile requires querying all $m$ positive-quantity values of both bidders. The profile may depend on the pair.

## The crux — truthfulness constrains prices

Fix two bidders $A,B$ and set all remaining valuations to zero. The induced auction inherits feasibility, truthfulness and the approximation guarantee.

Normalize each bidder’s payment by subtracting the payment associated with reporting zero. Against a fixed opposing report $b$, let $P_b(k)$ be the minimum normalized charge for obtaining at least $k$ units. Truthfulness implies

$$
q_A(a,b)\in\arg\max_j\{a(j)-P_b(j)\}.
$$

Write $Q_a$ for the opposing menu. The central challenge is constructing strictly increasing valuations that simultaneously coincide with their respective menus, making every quantity equally attractive.

## Deriving the price structure

Assume $m\geq2$. For compatible positive demands $k+l\leq m$, define threshold valuations $F_k(x)(j)=x\mathbf1_{\{j\geq k\}}$ and price differences

$$
\begin{aligned}
D(y)&=P_{F_l(y)}(m)-P_{F_l(y)}(k),\\
E(x)&=Q_{F_k(x)}(m)-Q_{F_k(x)}(l).
\end{aligned}
$$

Because $\alpha>1/2$, every positive height lies inside an interval $I=(L,H)$ satisfying $H<2\alpha L$. Two compatible threshold demands valued inside this interval must both be served, since serving either alone yields insufficient welfare.

Now allow each threshold valuation to jump again at $m$. A bidder valuing intermediate quantities at $x$ and everything at $X$ strictly prefers everything when $X>x+D(y)$. This excludes the opponent. Below that cutoff, welfare forces the opponent to obtain positive value.

Applying these comparisons reciprocally, write

$$
s=\Delta x,\quad t=\Delta y,\quad
d=\Delta D,\quad e=\Delta E.
$$

The configuration $d>s,\ e>t$ would force both bidders to acquire everything, violating feasibility. Conversely, $d<s,\ e<t$ would force both to miss their demands, violating welfare.

Independent subdivision of the two intervals therefore gives

$$
de=st.
$$

Indeed, if $de>st$, choose integers $M,N>0$ with $s/d<M/N<e/t$. Telescoping over equal subdivisions produces two subintervals exhibiting the forbidden excessive increments. Reversing the inequalities excludes $de<st$.

Thus the secant slopes are constant and reciprocal. Overlapping intervals, the bounds $0<D(y)\leq2y$, and menu monotonicity yield a common weight $w>0$ across compatible demands,

$$
D(y)=wy,\qquad E(x)=x/w.
$$

## Constructing the indispensable queries

Testing against threshold reports recovers the opportunity-cost formula

$$
P_v(j)=w[v(m)-v(m-j)]
$$

whenever the interior valuations and corresponding cutoffs lie in a common interval $I$.

Choose $I$ containing one and sufficiently small $\varepsilon>0$. Set

$$
\begin{aligned}
u(j)&=\mathbf1_{j>0}+w\varepsilon j+w\mathbf1_{j=m},\\
v(j)&=\mathbf1_{j>0}+\varepsilon j+w^{-1}\mathbf1_{j=m}.
\end{aligned}
$$

Direct substitution gives $P_v=u$ and $Q_u=v$. Every quantity yields zero normalized utility.

Lowering an allocated coordinate makes it undesirable. Raising any unallocated coordinate makes it strictly preferable. Strict monotonicity permits each change independently. An omitted query would leave the deterministic execution unchanged, contradicting the required allocation change. Hence all $2m$ queries are necessary. For $m=1$, the same sensitivity follows directly from two equal unit valuations.

## Tightness and scope

For two bidders, complete elicitation followed by welfare maximization and Vickrey–Clarke–Groves payments attains exactly $2m$ queries. Since $2m$ grows faster than any polynomial in $\log(m+1)$, the desired polynomial-query family is impossible.

The lower bound permits disposal, unrestricted payments and unlimited computation. Dobzinski and Nisan established the matching half guarantee. The Lean proof checks the lower bound alone. Randomized mechanisms and richer queries fall outside its scope.
