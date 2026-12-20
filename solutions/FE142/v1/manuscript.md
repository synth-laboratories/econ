# FE-142 · Preservation of sharp second-best welfare under market constraints

*Human review pending*

## 1. The question and the result

Consider a market in which privately informed buyers and sellers can trade subject to public restrictions on the collection of trades that may take place simultaneously. Suppose types are independent and buyers have monotone hazard rates. Does introducing arbitrary downward-closed restrictions on feasible matchings reduce the sharp welfare guarantee available in bilateral trade?

**No. The sharp worst-case welfare guarantee is unchanged.**

Write $\alpha^\star$ for the infimum of the bilateral second-best welfare ratios over admissible independent priors with positive first-best welfare. Then

$$
\boxed{
\begin{aligned}
\inf_{\text{downward-closed markets}}
\frac{\mathrm{SB}}{\mathrm{FB}}
&=
\inf_{\text{unrestricted matching markets}}
\frac{\mathrm{SB}}{\mathrm{FB}}\\
&=
\inf_{\text{bilateral markets}}
\frac{\mathrm{SB}}{\mathrm{FB}}
=\alpha^\star.
\end{aligned}
}
$$

The infima exclude zero denominators. The corresponding unnormalized welfare inequality

$$
\mathrm{SB}\geq\alpha^\star\mathrm{FB}
$$

holds in every admissible market, including markets with zero first-best welfare.

More generally, for every real number $a$, the following assertions are equivalent.

1. Every admissible bilateral market satisfies $\mathrm{SB}\geq a\,\mathrm{FB}$.
2. Every admissible unrestricted matching market satisfies this inequality.
3. Every admissible matching market with public downward-closed feasibility restrictions satisfies this inequality.
4. Every admissible bilateral market with a finite-support seller satisfies this inequality.

The result concerns worst-case guarantees across classes of markets. Restricting the feasible allocations of a particular market can change both its first-best and its second-best welfare. The theorem makes no assertion that their ratio remains unchanged in that individual market.

The common guarantee also admits two forms of exact implementation.

- A mechanism achieves welfare of at least $\alpha^\star\mathrm{FB}$ with dominant-strategy incentives, ex post individual rationality, and nonnegative expected net receipts.
- A mechanism achieves the same welfare guarantee with Bayesian incentives, interim individual rationality, and exact budget balance at every report profile and random seed.

Both conclusions concern attainment of the common welfare guarantee. The argument does not establish that every market admits a mechanism attaining its second-best supremum, or that some bilateral market attains the worst-case ratio infimum.

### Numerical interpretation

The source question attributes the numerical value $\alpha^\star\approx0.911389$ to Liu, Qin and Wang, *Sharp Second-Best Welfare in Bilateral and Matching Markets*, [p. 25](https://arxiv.org/pdf/2609.37366#page=25).

The argument developed here establishes exact preservation of the economically defined constant. Its independent numerical bounds are

$$
\boxed{\frac12\leq\alpha^\star<\frac{999}{1000}.}
$$

Identifying this constant with the cited decimal requires the external bilateral result and equivalence between its bilateral model and the model used here. In particular, the buyer MHR convention, admissible prior classes, incentive and participation requirements, budget constraint, and welfare benchmark must agree or be shown to yield the same sharp factor.

The decimal identification has not been independently verified in this offline exposition.

## 2. Economic environment

Let $B$ and $S$ be finite sets of buyers and sellers. Either set may be empty. Each seller initially owns one object, and each buyer demands at most one object.

Buyer $i$ has private value $v_i\geq0$, independent of the identity of the trading partner. Seller $j$ has private opportunity cost $c_j\geq0$. All types have finite expectation and are mutually independent. Their distributions may differ across agents.

For buyer $i$, define the weak survival function

$$
T_i(x)=\Pr(V_i\geq x).
$$

The monotone hazard rate assumption means that

$$
x\longmapsto\log T_i(x)
$$

is concave on the real domain where $T_i$ is positive.

This formulation accommodates conventional continuous MHR distributions and possible terminal atoms. It imposes no density or differentiability requirement. General discrete hazard-rate conventions can describe different classes of distributions.

Sellers face no corresponding hazard-rate restriction.

The formal model expresses independence through invariance of the joint distribution under replacement of any individual coordinate by a fresh draw from its marginal. This condition is equivalent to independence between that coordinate and the remaining profile, together with the specified marginal law. Such joint laws exist for every admissible collection of priors.

### Feasibility and welfare

An allocation is a matching $m\subseteq B\times S$. No buyer or seller occurs in more than one selected edge.

Let $\mathcal F$ be a nonempty public family of matchings satisfying downward closure,

$$
m\in\mathcal F,\quad n\subseteq m
\quad\Longrightarrow\quad n\in\mathcal F.
$$

In particular, the empty allocation is feasible. The family may restrict individual edges and impose additional restrictions across otherwise disjoint trades.

An unrestricted matching market permits every matching. A bilateral market has one buyer and one seller, with both trade and no trade feasible.

Total welfare is

$$
\mathcal W(m;v,c)
=
\sum_{j\in S}c_j+
\sum_{(i,j)\in m}(v_i-c_j).
$$

The first term represents the initial endowments. Trading replaces the seller's ownership value by the buyer's consumption value.

Write

$$
g(m;v,c)=\sum_{(i,j)\in m}(v_i-c_j)
$$

for aggregate gains from trade.

Choose an efficient matching $m^\star(v,c)$ maximizing these gains, resolving ties through a fixed injective public priority over allocations. Define first-best welfare by

$$
\mathrm{FB}
=
\mathbb E[\mathcal W(m^\star;V,C)].
$$

The value of this benchmark is independent of the chosen priority. A fixed injective priority will nevertheless be important when implementing the mechanism.

Downward closure implies that every edge in an efficient matching has nonnegative gain. Indeed, deleting an edge with strictly negative gain would produce a feasible matching with strictly higher welfare.

### The second-best benchmark

A randomized direct mechanism selects a feasible matching, charges buyers, and pays sellers. Its random seed is independent of the type profile.

Let $P_i$ denote the charge to buyer $i$ and $T_j$ the receipt of seller $j$. Utilities are

$$
u_i^B
=
v_i\mathbf1_{\{i\text{ trades}\}}-P_i
$$

and

$$
u_j^S
=
T_j-c_j\mathbf1_{\{j\text{ trades}\}}.
$$

Seller utility is measured relative to retaining the object.

Admissible mechanisms satisfy three economic conditions.

**Bayesian incentive compatibility.** Every supported true type maximizes expected utility by reporting truthfully, given truthful reporting by the other agents.

**Interim individual rationality.** Every supported true type receives nonnegative expected utility from truthful participation.

**Expected budget feasibility.** Expected net receipts are nonnegative,

$$
\mathbb E\left[\sum_i P_i-\sum_j T_j\right]\geq0.
$$

A supported type is a nonnegative type for which every open interval containing it has positive prior probability. The interim conditions apply even at individual support points of probability zero. Deviations range over every nonnegative real report, including reports outside the prior support.

Allocations and transfers satisfy the relevant measurability requirements. Transfers are integrable under truthful play, and the interim payoff comparisons require integrability at the corresponding unilateral reports.

Second-best welfare is the supremum

$$
\mathrm{SB}
=
\sup_{M\text{ admissible}}
\mathbb E[\mathcal W(M)].
$$

The benchmark permits arbitrary admissible randomized direct mechanisms with an independent randomization space. The payment bounds used later are properties of the constructed mechanisms and impose no additional restrictions on the Bayesian benchmark.

No trade with zero transfers establishes nonemptiness. Efficient welfare provides an upper bound. Consequently,

$$
0\leq\mathrm{SB}\leq\mathrm{FB}<\infty.
$$

## 3. The main idea

An efficient matching already respects all public restrictions. Downward closure allows a mechanism to delete selected efficient trades without compromising feasibility.

The difficulty is deciding which trades to retain. Efficient trading can require information rents exceeding the revenue available from buyers. Moreover, admitting one edge can displace several other profitable trades. A bilateral welfare argument must accommodate the opportunity cost created by competing matchings.

The proof proceeds through a weighted objective.

Fix a proposed guarantee $a\in[0,1]$ and a weight $t\in(0,1)$. For a mechanism $M$, write

$$
G(M)=\mathbb E[\mathcal W(M)]-a\,\mathrm{FB},
$$

$$
N(M)=
\mathbb E\left[\sum_iP_i-\sum_jT_j\right].
$$

The intermediate objective is

$$
(1-t)G(M)+tN(M)\geq0. \tag{1}
$$

A mechanism satisfying (1) may depend on $t$, and its expected budget may be negative.

The proof has four stages.

1. Extract necessary allocation and revenue inequalities from the bilateral Bayesian benchmark.
2. Convert these inequalities into a single bilateral allocation rule defined at every nonnegative seller report.
3. Condition and restrict that rule to account for competition among feasible matchings, then implement it with critical transfers.
4. Recover simultaneous welfare and budget feasibility, including exact attainment of the common guarantee.

The central economic insight is that competition for an efficient edge produces a surplus threshold and two unilateral eligibility tests. Conditioning a bilateral allocation rule on buyer eligibility and clipping it to the remaining tests preserves the weighted inequality.

## 4. Buyer ranks and the consequences of MHR

Fix one admissible buyer distribution, suppressing the buyer index.

For $r\in(0,1]$, let

$$
b(r)=\sup\{p:T(p)\geq r\}
$$

be the upper quantile.

Finite expected value ensures that this quantile is finite for every positive rank. The weak survival convention gives

$$
r\leq T(p)\quad\Longleftrightarrow\quad p\leq b(r).
$$

Define mean excess by

$$
D(p)=\mathbb E[(V-p)_+].
$$

Define the welfare and revenue curves of the highest fraction $r$ of buyer values by

$$
W(r)=D(b(r))+rb(r),
\qquad
R(r)=rb(r).
$$

Set $W(0)=R(0)=0$.

An allocation to the highest fraction $r$ generates expected consumption value $W(r)$. Charging its threshold price generates expected revenue $R(r)$. Fractional allocation at a quantile atom makes these interpretations exact.

Three properties drive the proof.

### 4.1. Supporting prices and welfare sorting

For every price $p$ and rank $r\in[0,1]$,

$$
W(r)\leq D(p)+pr.
$$

Equality holds whenever

$$
\Pr(V>p)\leq r\leq\Pr(V\geq p).
$$

Such a rank includes every value strictly above $p$ and an appropriate fraction of the atom at $p$.

Consequently,

$$
\boxed{
D(p)=\max_{0\leq r\leq1}\{W(r)-pr\}.
} \tag{2}
$$

For example, $r=T(p)$ achieves the maximum.

The same supporting-price argument gives a welfare sorting inequality. For any measurable fractional allocation $A(V)\in[0,1]$,

$$
VA(V)\leq(V-p)_++pA(V).
$$

Taking expectations and minimizing the resulting upper bound over prices yields

$$
\mathbb E[VA(V)]
\leq W(\mathbb E[A(V)]).
$$

Thus sorting an allocation of given probability toward higher buyer values weakly increases its expected welfare.

### 4.2. Concavity and continuity

Both $W$ and $R$ are continuous and concave on $[0,1]$.

Welfare concavity follows from the supporting-price representation

$$
W(r)=\inf_p\{D(p)+pr\}.
$$

Revenue concavity uses log-concavity of survival.

Let $x,y>0$ be ranks, let $\lambda\in[0,1]$, and put

$$
z=\lambda x+(1-\lambda)y.
$$

Apply log-concavity at prices $b(x)$ and $b(y)$ using weights

$$
A=\frac{\lambda x}{z},
\qquad
B=\frac{(1-\lambda)y}{z}.
$$

Convexity of $r\log r$ gives

$$
z\log z
\leq
\lambda x\log x+(1-\lambda)y\log y.
$$

Since $T(b(x))\geq x$ and $T(b(y))\geq y$,

$$
\begin{aligned}
\log T(Ab(x)+Bb(y))
&\geq A\log x+B\log y\\
&\geq\log z.
\end{aligned}
$$

Therefore

$$
b(z)\geq Ab(x)+Bb(y),
$$

and multiplying by $z$ yields

$$
R(z)\geq\lambda R(x)+(1-\lambda)R(y).
$$

The cases involving rank zero follow from monotonicity of the quantile.

On the interior, concavity makes $R$ continuous, and so is $b(r)=R(r)/r$. At rank one, $T(b(1)+\varepsilon)<1$ for every positive $\varepsilon$. For ranks above that tail probability, the quantile lies between $b(1)$ and $b(1)+\varepsilon$. This also handles terminal atoms.

For continuity at positive ranks, the MHR assumption supplies continuity of the upper quantile on $(0,1]$, with the relative topology at rank one. Mean excess is Lipschitz continuous.

At rank zero, the bounds

$$
0\leq R(r)\leq W(r)\leq D(p)+pr
$$

hold for every $p\geq0$. Finite expected value implies $D(p)\to0$ as $p\to\infty$. Choosing $p$ large and then $r$ small proves continuity at zero, including for unbounded buyers.

In particular,

$$
0\leq R(r)\leq W(r)\leq\mathbb E[V].
$$

### 4.3. The rank-gap inequality

MHR also implies

$$
\boxed{
\frac{W(s)-R(s)}{s}
\leq
\frac{W(y)-R(y)}{y},
\qquad 0<s\leq y\leq1.
} \tag{3}
$$

The quantity on either side is buyer surplus per unit of allocated probability under the corresponding threshold allocation.

To establish the inequality, put

$$
p=b(s),\qquad q=b(y).
$$

Then $q\leq p$. For every $d>0$,

$$
yT(p+d)\leq sT(q+d).
$$

When $T(p+d)>0$, log-concavity rules out a downward jump of weak survival at $p$, so $T(p)=s$. Diminishing increments of the concave log survival then give

$$
\log T(p+d)-\log T(p)
\leq
\log T(q+d)-\log T(q).
$$

The stated comparison follows from $y\leq T(q)$. When $T(p+d)=0$, the comparison holds immediately, including the case of a terminal atom.

Integrating the shifted-tail comparison yields

$$
yD(p)\leq sD(q),
$$

which is equivalent to (3).

The formal argument uses the finite-difference estimates

$$
(q-p)T(q)
\leq D(p)-D(q)
\leq(q-p)T(p),
\qquad p\leq q,
$$

and a shifted partition of the price domain. This establishes the same conclusion without differentiating survival or assuming a density.

## 5. Extracting bilateral constraints from Bayesian mechanisms

Consider a bilateral market whose seller has finite support $G\subseteq\mathbb R_+$, with strictly positive probabilities $\pi_c$ satisfying

$$
\sum_{c\in G}\pi_c=1.
$$

For an arbitrary admissible mechanism, let $A_c(v)$ denote its trade probability at reports $(v,c)$, averaging over mechanism randomness.

Define

$$
y(c)=\mathbb E_V[A_c(V)],
\qquad
q(v)=\sum_{c\in G}\pi_cA_c(v).
$$

Here $y(c)$ is the seller's interim trade probability and $q(v)$ is the buyer's interim trade probability.

Let $P(v)$ be the buyer's interim payment and $T(c)$ the seller's interim receipt.

Seller incentive compatibility implies that $y$ is nonincreasing on $G$. Seller rent

$$
L(c)=T(c)-cy(c)
$$

satisfies

$$
\boxed{
L(c)\geq0,\qquad
L(c)\geq L(d)+(d-c)y(d)
\quad(c\leq d).
} \tag{4}
$$

The second inequality follows by allowing a seller of cost $c$ to imitate a seller of higher cost $d$.

The welfare sorting bound gives

$$
\mathbb E[(V-c)A_c(V)]
\leq W(y(c))-cy(c).
$$

The indispensable revenue inequality is

$$
\boxed{
\mathbb E[P(V)]
\leq\sum_{c\in G}\pi_cR(y(c)).
} \tag{5}
$$

Establishing (5) requires care because Bayesian buyer incentives constrain the averaged allocation $q$. Individual seller-specific allocations $A_c$ may fail to be monotone in the buyer's report.

### 5.1. The buyer payment argument

Buyer incentive compatibility implies that $q$ is nondecreasing on supported types. Write

$$
U(v)=vq(v)-P(v)
$$

for buyer interim utility.

Individual rationality gives $U(v)\geq0$, and imitation gives

$$
U(v)\geq U(w)+(v-w)q(w)
$$

whenever $v$ is supported and $w\geq0$.

Fix a positive integer $n$. Divide interim allocation probability into $n$ layers. Layer $k$ is reached when

$$
nq(v)\geq k+1,
\qquad k=0,\ldots,n-1.
$$

Define the supported layer set

$$
H_k=
\{v\in\operatorname{supp}(V):nq(v)\geq k+1\}
$$

and its threshold

$$
p_k=\inf H_k.
$$

For an empty layer, set $p_k=0$.

To obtain measurable upper events on the whole value domain, define

$$
E_k=\{v:\exists w\in H_k,\ w\leq v\}.
$$

On supported values, membership in $E_k$ is equivalent to reaching layer $k$. Let

$$
s_k=\Pr(V\in E_k).
$$

Since supported types have full probability, these are the layer masses.

#### A lower bound on buyer rent

For every supported $v$ and integer $\ell$ satisfying $0\leq\ell\leq nq(v)$,

$$
nU(v)\geq\ell v-\sum_{k<\ell}p_k.
$$

We prove this by induction on $\ell$.

The case $\ell=0$ follows from individual rationality. Suppose the bound holds at level $\ell$, and let $v$ reach level $\ell+1$.

For any supported $w\in H_\ell$ with $w\leq v$, imitation and the induction hypothesis imply

$$
\begin{aligned}
nU(v)
&\geq nU(w)+n(v-w)q(w)\\
&\geq\ell w-\sum_{k<\ell}p_k
       +(\ell+1)(v-w)\\
&=(\ell+1)v-\sum_{k<\ell}p_k-w.
\end{aligned}
$$

If $w>v$, the induction hypothesis at $v$ itself gives the same final lower bound.

The inequality therefore holds for every $w\in H_\ell$. Taking the infimum over $w$, or approximating that infimum by supported layer types, gives

$$
nU(v)\geq(\ell+1)v-\sum_{k<\ell+1}p_k.
$$

This argument does not require the threshold itself to belong to the layer.

Now put

$$
\ell(v)=\lfloor nq(v)\rfloor.
$$

The rent inequality and the rounding bound $nq(v)-\ell(v)<1$ imply

$$
nP(v)
\leq v+\sum_{k<\ell(v)}p_k.
$$

Taking expectations gives

$$
n\mathbb E[P(V)]
\leq
\mathbb E[V]+\sum_kp_ks_k.
$$

Every member of $E_k$ has value at least $p_k$. Hence $s_k\leq T(p_k)$, and for $s_k>0$,

$$
p_k\leq b(s_k).
$$

Zero-mass layers contribute nothing. We conclude that

$$
n\mathbb E[P(V)]
\leq\mathbb E[V]+\sum_kR(s_k).
$$

#### Comparing the distribution of layer masses

For every $x\geq0$, the layer masses satisfy

$$
\boxed{
\sum_k\min(s_k,x)
\leq n\sum_c\pi_c\min(y(c),x).
} \tag{6}
$$

To prove this inequality, let

$$
w=\sum_{c:y(c)\geq x}\pi_c.
$$

Since $A_c(v)\leq1$,

$$
q(v)\leq w+\sum_{c:y(c)<x}\pi_cA_c(v).
$$

Split the $n$ layers at height $nw$, allowing a fractional boundary layer. More precisely, let

$$
\theta_k=(k+1-nw)_+-(k-nw)_+.
$$

Then $0\leq\theta_k\leq1$, and

$$
\sum_{k<\ell}\theta_k=(\ell-nw)_+.
$$

For each layer,

$$
\min(s_k,x)\leq(1-\theta_k)x+\theta_ks_k.
$$

Summing and using the fact that a supported buyer reaches precisely the first $\ell(v)$ layers gives

$$
\begin{aligned}
\sum_k\min(s_k,x)
&\leq nwx+\mathbb E[(\ell(V)-nw)_+]\\
&\leq nwx+
n\sum_{c:y(c)<x}\pi_cy(c)\\
&=n\sum_c\pi_c\min(y(c),x).
\end{aligned}
$$

This proves (6).

The total layer mass also satisfies

$$
n\sum_c\pi_cy(c)-1
\leq\sum_ks_k
\leq n\sum_c\pi_cy(c),
$$

because the number of layers reached is the integer part of $nq(V)$.

#### Passing from truncated masses to revenue

The truncated-sum inequalities imply the corresponding comparison for every nondecreasing concave function $f$ on $[0,1]$ satisfying $f(0)=0$,

$$
\sum_k f(s_k)\leq n\sum_c\pi_cf(y(c)).
$$

One way to see this is to interpolate $f$ linearly over the finite collection of ranks appearing on either side, together with zero and one. The resulting piecewise-linear concave function is a nonnegative linear combination of functions $r\mapsto\min(r,x)$, including the linear term obtained with $x=1$. Applying (6) term by term yields the comparison.

The revenue curve $R$ is concave but need not be nondecreasing.

Fix $0<d<1$. Since $R$ is nonnegative and bounded above by $\mathbb E[V]$, the choice

$$
K=\frac{\mathbb E[V]}{1-d}
$$

makes

$$
f_d(r)=R(dr)+Kr
$$

concave and nondecreasing on $[0,1]$. The monotonicity follows from the concave chord bound between $dr$ and the endpoint $1$.

Applying the preceding comparison to $f_d$ and using the total-mass rounding estimate gives

$$
\sum_kR(ds_k)
\leq n\sum_c\pi_cR(dy(c))+K.
$$

Concavity and $R(0)=0$ also give

$$
dR(r)\leq R(dr).
$$

Combining these estimates,

$$
nd\,\mathbb E[P(V)]
\leq
d\mathbb E[V]+n\sum_c\pi_cR(dy(c))+K.
$$

Divide by $n$ and send $n\to\infty$. For fixed $d<1$, the correction vanishes, leaving

$$
d\,\mathbb E[P(V)]
\leq\sum_c\pi_cR(dy(c)).
$$

Continuity of $R$ allows $d\uparrow1$, proving (5).

The entire comparison uses monotonicity of the buyer's interim allocation and the probability bounds on the seller-specific allocations.

### 5.2. The bilateral slack inequality

For a cost $c$, rank $r$, rent allowance $L$, and efficient-gain target $H$, define

$$
\begin{aligned}
\Phi(c,r,L,H)
={}&(1-t)W(r)+tR(r)-cr-tL\\
&+(1-t)(1-a)c-(1-t)aH.
\end{aligned} \tag{7}
$$

Equivalently,

$$
\begin{aligned}
\Phi(c,r,L,H)
={}&W(r)-cr-t[W(r)-R(r)]-tL\\
&+(1-t)(1-a)c-(1-t)aH.
\end{aligned}
$$

The bilateral first-best welfare conditional on seller cost $c$ is

$$
\mathbb E[\max(V,c)]=c+D(c).
$$

Combining the welfare and payment bounds with seller incentives shows that the weighted objective of every admissible bilateral mechanism is bounded above by

$$
\sum_c\pi_c\Phi(c,y(c),L(c),D(c)).
$$

We may place the rent allowances in a compact domain independent of the probability weights. Put

$$
M_G=\sum_{d\in G}d
$$

and replace $L(c)$ by

$$
\widehat L(c)=\min\{L(c),M_G-c\}.
$$

Since $0\leq y(d)\leq1$,

$$
(M_G-d)+(d-c)y(d)\leq M_G-c
$$

for $c\leq d$. Together with (4), this proves that the capped rent allowances preserve the required one-sided imitation inequalities. The reduction in rent weakly increases slack.

Suppose now that bilateral second-best welfare guarantees factor $a$ for every finite-support seller prior.

The second-best supremum can be approximated by actual admissible mechanisms. For every $\varepsilon>0$, there is therefore such a mechanism with

$$
N\geq0,\qquad G\geq-\varepsilon.
$$

Its weighted objective is at least $-\varepsilon$. The preceding bounds produce a menu of allocations and rent allowances satisfying

$$
\sum_{c\in G}\pi_c
\Phi(c,y(c),L(c),D(c))
\geq-\varepsilon.
$$

This conclusion holds for every strictly positive probability vector on every finite nonnegative seller grid.

These are the **finite bilateral menu tests** used in the remainder of the proof.

## 6. From distribution-dependent menus to a universal cost rule

The finite bilateral menu tests allow a different menu for each seller distribution. Matching implementation requires a single rule defined simultaneously at every nonnegative seller report.

We first obtain simultaneous feasibility on a fixed finite grid and then pass to the complete cost domain.

### 6.1. Simultaneous feasibility on a finite grid

Fix $G$. Consider the compact menu domain consisting of allocations in $[0,1]$, rent allowances in $[0,M_G]$, nonincreasing allocations, and the one-sided imitation inequalities (4).

Write

$$
\Phi_c(m)=\Phi(c,y(c),L(c),D(c))
$$

for the slack associated with menu $m=(y,L)$ at cost $c$.

Each $\Phi_c$ is continuous and concave under coordinatewise blending of allocations and rent allowances. The menu domain is convex.

Minimize the squared shortfall

$$
\operatorname{Loss}(m)
=
\sum_{c\in G}\bigl(\max\{-\Phi_c(m),0\}\bigr)^2
$$

over this domain.

Let $m$ be a minimizer and suppose its loss $A$ is strictly positive. Define nonnegative weights

$$
w_c=\max\{-\Phi_c(m),0\}.
$$

Then

$$
\sum_cw_c\Phi_c(m)=-A.
$$

The finite bilateral tests extend to arbitrary nonnegative weights. One can add a small positive constant to every weight, normalize the resulting vector, and then control the perturbation using boundedness of the continuous slacks on the compact menu domain.

Applying this extension with tolerance $A/2$, choose another menu $m'$ satisfying

$$
\sum_cw_c\Phi_c(m')\geq-\frac A2.
$$

Consequently,

$$
C:=\sum_cw_c[\Phi_c(m')-\Phi_c(m)]
\geq\frac A2>0.
$$

For $\delta\in[0,1]$, form the blended menu

$$
m_\delta=(1-\delta)m+\delta m'.
$$

Concavity gives

$$
\Phi_c(m_\delta)
\geq(1-\delta)\Phi_c(m)+\delta\Phi_c(m').
$$

The elementary squared-shortfall bound therefore yields

$$
\begin{aligned}
\operatorname{Loss}(m_\delta)
\leq{}&
\operatorname{Loss}(m)-2\delta C\\
&+\delta^2
\sum_c[\Phi_c(m')-\Phi_c(m)]^2.
\end{aligned}
$$

For sufficiently small positive $\delta$, the right-hand side is strictly below $\operatorname{Loss}(m)$. This contradicts minimality.

Hence the minimum loss is zero. One menu satisfies

$$
\Phi_c(m)\geq0
\qquad\text{for every }c\in G.
$$

### 6.2. Passing to all nonnegative costs

Append zero to each finite grid before solving it.

At cost zero, nonnegative slack and the bounds $W,R\leq\mathbb E[V]$ imply

$$
tL(0)
\leq
(1-t)W(y(0))+tR(y(0))-(1-t)aD(0)
\leq\mathbb E[V].
$$

Thus

$$
L(0)\leq\frac{\mathbb E[V]}t.
$$

Applying (4) with the lower cost equal to zero gives the same upper bound for every other rent allowance.

We may therefore work in the common compact product

$$
\prod_{c\geq0}
\left(
[0,1]\times
\left[0,\frac{\mathbb E[V]}t\right]
\right).
$$

Every finite collection of allocation, imitation, and slack constraints is satisfiable by solving the union of the corresponding finite grids. Each constraint is closed in the product topology because it involves finitely many coordinates and continuous rank curves.

Compactness and the finite intersection property supply a menu $(y,L)$ satisfying all constraints simultaneously on $\mathbb R_+$.

### 6.3. Recovering the rent integral

For any partition

$$
c=q_0<q_1<\cdots<q_n,
$$

the imitation inequalities imply

$$
\sum_{\ell=1}^n
(q_\ell-q_{\ell-1})y(q_\ell)
\leq L(c)-L(q_n)
\leq L(c).
$$

Since $y$ is nonincreasing and takes values in $[0,1]$, the difference between left and right sums on an equally spaced partition is at most its mesh size.

Refining partitions and extending the upper endpoint to infinity gives

$$
\int_c^\infty y(q)\,dq\leq L(c).
$$

In particular, the allocation tail is integrable at every nonnegative cost.

Replacing the auxiliary allowance by this smaller rent integral can only increase slack. We obtain a nonincreasing rule $y:\mathbb R_+\to[0,1]$ satisfying

$$
\boxed{
\Phi\left(
c,y(c),\int_c^\infty y(q)\,dq,D(c)
\right)\geq0
\quad\text{for every }c\geq0.
} \tag{8}
$$

The rule depends on the buyer distribution, the proposed welfare guarantee, and the weight $t$. It works simultaneously across seller reports, without imposing regularity on the seller distribution.

## 7. How arbitrary matching restrictions enter

Fix an edge $(i,j)$ and all reports except those of its endpoints. Write $E(x,c)$ for the event that the priority-selected efficient matching includes this edge when its endpoint reports are $x,c$.

If the edge can ever win, fix one winning matching containing it.

Remove the contributions of the focal buyer and seller from each matching's gain. Equivalently, evaluate every matching at zero reports for both endpoints. The resulting residual gains are fixed.

Comparisons with the chosen winning matching fall into four groups.

| Endpoints used by the competitor | Variable part of the winning matching's advantage |
|---|---:|
| Neither endpoint | $x-c$ |
| Buyer $i$ only | $-c$ |
| Seller $j$ only | $x$ |
| Both endpoints | $0$ |

The comparison against a competitor using both endpoints is independent of the endpoint reports. Since the fixed matching wins somewhere, these comparisons are already satisfied.

Within each remaining group, it suffices to compare against the competitor maximizing residual gain, using the fixed priority to resolve ties. Each nonempty group therefore produces a single strict or weak threshold.

Consequently, eligibility has the form

$$
E(x,c)\iff K(x-c)\land J(-c)\land H(x), \tag{9}
$$

where $K$ is a strict or weak threshold at some $k\geq0$, and $J,H$ are upper threshold tests or identically true.

The sign $k\geq0$ follows from downward closure. Deleting the focal edge produces a feasible competitor using neither endpoint with exactly the same residual gain. The best residual gain in that competitor group must be at least as large.

Define the zero-cost eligibility event

$$
U(x)=E(x,0).
$$

For nonnegative seller costs, (9) becomes

$$
\boxed{
E(x,c)\iff U(x)\land K(x-c)\land J(-c).
} \tag{10}
$$

Indeed, passing the surplus and seller tests at cost $c\geq0$ implies passing their zero-cost versions. The event $U$ already incorporates the buyer's unilateral eligibility test.

Missing and permanently losing edges are covered by an empty eligibility event.

This argument requires no exchange property of feasible matchings.

### Example

Suppose three mutually disjoint trades $A,B,C$ are individually feasible. Trades $B,C$ may occur together, while $A$ is incompatible with either. Every subset of an allowed allocation is feasible.

Write $g_B,g_C$ for the gains of the competing trades. The best alternative to $A$ has gain

$$
k=\max\{0,g_B,g_C,g_B+g_C\}.
$$

For example, let

$$
g_B=1,\qquad g_C=2.
$$

Then $k=3$. Assuming priority favors $A$ at equality, efficient selection of $A$ requires

$$
v_A-c_A\geq3.
$$

If instead $g_B=4$ and $g_C=-1$, the threshold would be $4$, because downward closure permits $B$ alone.

Return to the case $g_B=1$, $g_C=2$. With $V_A$ uniform on $[0,8]$, zero-cost eligibility has probability

$$
\Pr(V_A\geq3)=\frac58.
$$

At cost $1$, actual eligibility has probability

$$
\Pr(V_A\geq4)=\frac12.
$$

Conditional on zero-cost eligibility, this becomes

$$
\frac{1/2}{5/8}=\frac45.
$$

A conditional bilateral rule requesting a trade fraction above $4/5$ must be clipped. The next argument explains why the clipping preserves the weighted welfare inequality.

## 8. Conditioning and the surplus cutoff

Let

$$
P=\Pr(U(V))>0.
$$

Since $U$ is an upper event, its intersection with any weak upper-tail event has probability equal to the smaller of their two probabilities. Conditional buyer survival is therefore

$$
T_U(x)=\frac{\min\{T(x),P\}}P.
$$

On the positive domain,

$$
\log T_U(x)
=
\min\{\log T(x),\log P\}-\log P.
$$

Truncating a concave function from above by a constant preserves concavity. Thus the conditional buyer remains MHR.

Its upper quantile satisfies

$$
b_U(r)=b(Pr),
$$

and its rank curves satisfy

$$
PW_U(r)=W(Pr),
\qquad
PR_U(r)=R(Pr).
$$

Apply (8) to this conditional buyer. In the remainder of this section, $W,R,D$ denote its conditional curves.

Define

$$
s(c)=\Pr(K(V-c)\mid U)
$$

and

$$
z(c)=\mathbf1_{\{J(-c)\}}\min\{y(c),s(c)\}.
$$

The quantity $s(c)$ measures surplus eligibility conditional on zero-cost eligibility.

Because $K$ is a strict or weak threshold at $k$, equation (2) implies that $s(c)$ maximizes

$$
W(r)-(c+k)r.
$$

The gain associated with passing this surplus threshold is

$$
W(s(c))-cs(c).
$$

Actual efficient selection also requires the unilateral seller test. Its conditional expected edge gain is therefore

$$
\mathbf1_{\{J(-c)\}}
\bigl[W(s(c))-cs(c)\bigr].
$$

The clipped rule $z$ is nonincreasing. Both the bilateral rank and the surplus-eligible rank are nonincreasing in cost, and failure of the seller test persists at every higher cost.

### 8.1. Two bounds on clipped rent

Define

$$
L_y(c)=\int_c^\infty y(q)\,dq,
\qquad
L_z(c)=\int_c^\infty z(q)\,dq.
$$

The first bound follows immediately from $z\leq y$,

$$
L_z(c)\leq L_y(c).
$$

For the second, define maximal surplus at the shifted cost by

$$
F(c)=W(s(c))-(c+k)s(c).
$$

Optimality of $s(c)$ gives, for $d\geq c$,

$$
\begin{aligned}
F(c)
&\geq W(s(d))-(c+k)s(d)\\
&=F(d)+(d-c)s(d).
\end{aligned}
$$

Also, $F(c)\geq0$ because rank zero is available.

Summing these inequalities over a partition, using $z\leq s$, and refining the partition gives

$$
\boxed{
L_z(c)\leq W(s(c))-(c+k)s(c).
} \tag{11}
$$

### 8.2. Preservation of weighted slack

The key claim is

$$
\boxed{
\Phi\left(
c,z(c),L_z(c),
\mathbf1_{\{J(-c)\}}
[W(s(c))-cs(c)]
\right)\geq0.
} \tag{12}
$$

If the seller test fails, both current and higher-cost trades vanish. The efficient edge target is also zero, leaving the nonnegative endowment allowance

$$
(1-t)(1-a)c.
$$

Suppose the seller test passes. Abbreviate

$$
y=y(c),\qquad s=s(c).
$$

If $y\leq s$, then $z(c)=y$. Clipping weakly reduces rent, and

$$
W(s)-cs\leq D(c)
$$

by (2). Both changes weakly increase the original slack.

If $s=0$, equation (11) implies $L_z(c)=0$, and the conclusion follows directly.

It remains to consider

$$
0<s<y\leq1.
$$

Here $s$ is an interior rank. The MHR quantile identity at the strict or weak surplus threshold gives

$$
R(s)=(c+k)s.
$$

Indeed, put $p=c+k$. Eligibility gives $\Pr(V>p)\le s\le T(p)$, hence $p\le b(s)$. If $p<q<b(s)$, log-concavity gives $T(q)\ge T(b(s))^{q/b(s)}\ge s^{q/b(s)}>s$, contradicting $T(q)\le\Pr(V>p)\le s$. Thus $b(s)=p$.

Put

$$
m=\frac{W(s)-R(s)}s,\qquad
\beta=(1-t)a,\qquad
\lambda=1-\beta.
$$

Define

$$
A(r)=W(r)-cr,\qquad B(r)=W(r)-R(r).
$$

Then

$$
A(s)=(k+m)s,\qquad B(s)=ms.
$$

The rank-gap inequality (3) gives

$$
B(y)-B(s)\geq m(y-s).
$$

Optimality of $s$ at the shifted cost gives

$$
A(y)-A(s)\leq k(y-s).
$$

We distinguish two cases.

#### Case 1. $\lambda k\leq tm$

The preceding inequalities imply

$$
\lambda[A(y)-A(s)]
\leq t[B(y)-B(s)].
$$

Since $D(c)\geq A(y)$, the original nonnegative slack is bounded above by

$$
\lambda A(y)-tB(y)-tL_y(c)+(1-t)(1-a)c.
$$

Using the preceding comparison and $L_z(c)\leq L_y(c)$, we obtain

$$
\begin{aligned}
0
&\leq\Phi(c,y,L_y(c),D(c))\\
&\leq\lambda A(y)-tB(y)-tL_y(c)
  +(1-t)(1-a)c\\
&\leq\lambda A(s)-tB(s)-tL_z(c)
  +(1-t)(1-a)c\\
&=\Phi(c,s,L_z(c),A(s)).
\end{aligned}
$$

This proves (12).

#### Case 2. $\lambda k>tm$

By (11) and the interior quantile identity,

$$
L_z(c)\leq W(s)-(c+k)s=ms.
$$

The clipped slack is therefore at least

$$
\begin{aligned}
&\lambda A(s)-tB(s)-tL_z(c)+(1-t)(1-a)c\\
&\qquad\geq
\lambda ks+(\lambda-2t)ms+(1-t)(1-a)c.
\end{aligned}
$$

Since $\lambda k>tm$, the latter expression is bounded below by

$$
(\lambda-t)ms+(1-t)(1-a)c.
$$

Finally,

$$
\lambda-t=(1-t)(1-a)\geq0,
$$

and $m\geq0$. This proves (12) in the remaining case.

The argument establishes that conditioning and surplus clipping preserve the bilateral weighted inequality even when competition creates a strictly positive opportunity cost.

### 8.3. A measurable common selection

The conditional rule must vary measurably with the reports of other agents. Arbitrary independent choices of feasible menus for different conditioning events would leave this obligation unresolved.

The proof constructs a jointly measurable function

$$
(P,c)\longmapsto y_P(c)
$$

that supplies a valid conditional cost rule whenever $P$ arises from a positive-probability upper event.

The construction uses the componentwise least feasible menu. It expresses the conditional slack constraints through the original buyer's rank curves and introduces an additional coordinate for the queried seller cost. Appendix A gives the details.

Returning to the original buyer distribution, the resulting unconditional retention rank is

$$
\boxed{
r(c)=
\min\left\{
P\,y_P(c),\ \Pr(E(V,c))
\right\}.
} \tag{13}
$$

For positive $P$, this equals $Pz(c)$. When $P=0$, define the retention rank to be zero.

The rank is nonincreasing in cost and satisfies

$$
0\leq r(c)\leq\Pr(E(V,c)).
$$

Both probabilities in (13) are measurable functions of the remaining reports and the queried cost. This formulation avoids a measurable choice among the possible threshold representations in (9).

## 9. Implementation and market-wide accounting

### 9.1. Rank policies and critical transfers

A rank policy specifies, for each edge $(i,j)$ and each fixed profile of the other agents' reports, an unconditional buyer rank

$$
r_{ij}(q)
$$

at every nonnegative counterfactual seller cost $q$.

The policy must satisfy three requirements.

- The rank is nonincreasing in $q$ and lies between zero and the probability of efficient selection of the edge at cost $q$.
- The function of $q$ is chosen independently of the reports of its two endpoints.
- The rank is jointly measurable in the remaining reports and the queried cost.

Equation (13) supplies such a policy.

Start with the priority-selected efficient matching. Consider an efficient edge $(i,j)$, and write

$$
r=r_{ij}(c_j).
$$

If $r=0$, delete the edge. Otherwise retain it when

$$
v_i>b_i(r),
$$

or when $v_i=b_i(r)$ and

$$
\Pr(V_i>v_i)+u\Pr(V_i=v_i)\leq r,
$$

where $u$ is uniform on $(0,1]$.

A single common seed suffices for every edge and all counterfactual reports.

The eligibility bound on $r$ ensures that every value strictly above $b_i(r)$ is efficiently eligible. If efficient selection excludes the quantile itself, the strictly higher values already supply the entire requested probability. Otherwise the tie lottery fills the required fraction of the quantile atom.

Thus, averaging over the buyer and seed, the retained edge has exactly the prescribed probability $r$.

Downward closure guarantees that the retained matching is feasible.

To establish incentive compatibility, observe that raising the report of an efficiently matched buyer preserves the selected efficient matching. Lowering the report of an efficiently matched seller has the same property.

More generally, whenever an agent remains efficiently matched after a unilateral change of report, the selected efficient matching remains fixed. Every matching using that agent experiences the same change in gain, and the fixed injective priority resolves ties consistently.

The rank policy excludes the two endpoint reports when choosing the underlying cost rule. The rank test is monotone in the buyer's report and becomes weakly easier when the seller lowers the reported cost. These properties establish allocation monotonicity for each fixed seed.

Charge winning buyers their infimum winning report and pay winning sellers their supremum winning report, with zero transfers to losers. Winning reports range over the full nonnegative real domain.

For a winning buyer $i$ on edge $(i,j)$, the critical charge is

$$
P_i=b_i(r_{ij}(c_j)).
$$

The seller's winning reports are bounded above by the value of the efficient partner. Any winning report must produce a nonnegative-gain efficient edge, and the partner remains fixed across winning reports.

Standard critical-price reasoning now gives dominant-strategy truthfulness and ex post individual rationality for each seed.

Critical charges and receipts are measurable because their strict threshold comparisons can be expressed using countably many rational counterfactual reports. The constructed transfers also obey the bounds

$$
0\leq P_i\leq |v_i|,
\qquad
0\leq T_j\leq\sum_i|v_i|.
$$

These bounds ensure the required integrability, including at fixed unilateral deviations.

### 9.2. Edge-level rent and expected receipts

Let $X_{ij}$ indicate that edge $(i,j)$ is retained.

For fixed reports and seed, the rent attributed to this edge satisfies

$$
\boxed{
X_{ij}(T_j-c_j)
=
\int_{c_j}^{\infty}
\mathbf1_{\{(i,j)\text{ trades at seller report }q\}}\,dq.
} \tag{14}
$$

The same seed is used throughout the counterfactual integral.

When the edge trades, the set of higher reports at which it continues to trade is an interval ending at the seller's critical receipt. Inclusion or exclusion of the upper endpoint has no effect on its length.

When the edge does not trade, seller monotonicity implies that it cannot trade at any higher cost. Both sides of (14) then vanish. The seller may still earn rent through a different edge.

Averaging (14) over the focal buyer and the seed gives

$$
\mathbb E_{V_i,u}[X_{ij}(T_j-c_j)]
=
\int_{c_j}^{\infty}r_{ij}(q)\,dq.
$$

This integral uses Lebesgue measure over possible reports. It imposes no smoothness requirement on the seller's actual prior.

Define the net receipts attributed to this edge by

$$
\mathrm{Net}_{ij}=X_{ij}(P_i-T_j).
$$

For fixed remaining reports and seller cost $c$, abbreviate $r=r_{ij}(c)$. The implemented policy satisfies

$$
\mathbb E_{V_i,u}[X_{ij}(V_i-c)]
=
W_i(r)-cr
$$

and

$$
\mathbb E_{V_i,u}[\mathrm{Net}_{ij}]
=
R_i(r)-cr-\int_c^\infty r_{ij}(q)\,dq.
$$

These identities connect the bilateral rank calculations to the actual critical-payment mechanism.

### 9.3. Aggregation across edges

Let $E_{ij}$ indicate efficient trade at the actual reports, and let $Z_{ij}$ indicate efficient trade when seller $j$'s cost alone is replaced by zero.

Assign edge $(i,j)$ the score

$$
\begin{aligned}
Q_{ij}={}&(1-t)X_{ij}(v_i-c_j)
+t\,\mathrm{Net}_{ij}\\
&+(1-t)(1-a)c_jZ_{ij}\\
&-(1-t)aE_{ij}(v_i-c_j).
\end{aligned}
$$

Fixing the remaining reports and the seller's cost, the conditional cutoff inequality (12), multiplied by $P$, establishes

$$
\mathbb E_{V_i,u}[Q_{ij}]\geq0.
$$

The conditional rank identities from §8 convert the weighted conditional curves into the corresponding unconditional curves. The zero-cost allowance is multiplied by the zero-cost eligibility probability $P$, while the efficient-gain target becomes the actual expected contribution of the efficient edge.

If $P=0$, the retained rank and expected efficient edge contribution both vanish, so the same inequality holds.

Independence permits resampling the focal buyer while holding the remaining reports fixed. Consequently,

$$
\mathbb E[Q_{ij}]\geq0
$$

for every edge.

The crucial accounting observation is

$$
\sum_iZ_{ij}\leq1
$$

for each seller $j$. For that seller, all the indicators refer to the same efficient matching evaluated at its zero-cost report. The matching property permits at most one incident edge.

Hence

$$
\sum_{i,j}c_jZ_{ij}\leq\sum_jc_j.
$$

Because the critical mechanism makes zero transfers to losers and selects a matching,

$$
\sum_{i,j}\mathrm{Net}_{ij}
=
\sum_iP_i-\sum_jT_j.
$$

Summing the edge scores therefore gives

$$
\begin{aligned}
\sum_{i,j}Q_{ij}
\leq{}&
(1-t)\bigl[
\mathcal W(M;v,c)-a\mathcal W(m^\star;v,c)
\bigr]\\
&+t\left(\sum_iP_i-\sum_jT_j\right).
\end{aligned}
$$

Taking expectations proves

$$
\boxed{
(1-t)G(M)+tN(M)\geq0.
}
$$

Thus every collection of finite bilateral menu tests at weight $t$ yields an actual rank policy satisfying the corresponding weighted matching inequality.

## 10. Recovering both objectives and exact attainment

The weighted inequalities admit two related applications. The first establishes the second-best supremum comparison through a lottery between mechanisms. The second produces approximate feasibility within the rank-policy class and then obtains exact attainment by a limiting argument.

The first application establishes the supremum comparison directly. The second stays within the rank-policy class to establish exact attainment.

### 10.1. A two-outcome separation argument

Setting

$$
\rho=\frac{t}{1-t}
$$

transforms the weighted inequalities into the assertion that, for every $\rho>0$, there exists a policy satisfying

$$
G+\rho N\geq0.
$$

We use the following elementary separation principle.

Suppose a collection of outcomes has coordinates $(g,p)$, where $p$ is bounded above, some outcome has $p>0$, and for every $\rho>0$ some outcome satisfies

$$
g+\rho p\geq0.
$$

Then for every $\varepsilon>0$, a convex combination of two outcomes satisfies

$$
p\geq0,\qquad g\geq-\varepsilon.
$$

To see why, suppose no such combination exists. Every outcome with $p\geq0$ must satisfy $g<-\varepsilon$.

For a deficit outcome $x$ and a strictly profitable outcome $y$, consider the mixture whose budget coordinate is exactly zero. Failure of that mixture to achieve the welfare target implies

$$
\frac{g(x)+\varepsilon}{-p(x)}
\leq
-\frac{g(y)+\varepsilon}{p(y)}.
$$

The supremum of the left-hand ratios over deficit outcomes is therefore finite.

It is also strictly positive. Taking a sufficiently small positive revenue weight and using the uniform upper bound on $p$ produces an outcome with $g>-\varepsilon$, which must have negative $p$.

Let $\rho^\star$ be this positive supremum. Every deficit outcome satisfies

$$
g+\rho^\star p\leq-\varepsilon.
$$

The slope comparison gives the same inequality for every strictly profitable outcome, and the zero-budget outcomes satisfy it directly.

This contradicts the weighted test at $\rho^\star$.

### 10.2. The second-best supremum comparison

For the first application, consider the class of bounded truthful mechanisms constructed above, including critical-price policies and single-edge posted-price mechanisms.

Expected net receipts have the common upper bound

$$
N(M)\leq C_B,
\qquad
C_B=\mathbb E\left[\sum_iV_i\right]<\infty.
$$

Suppose some feasible singleton edge $(i,j)$ admits prices $0\leq l<h$ such that

$$
\Pr(V_i\geq h,\ C_j\leq l)>0.
$$

Trade that edge precisely on this event, charge the buyer $h$, and pay the seller $l$. This mechanism is dominant-strategy truthful and ex post individually rational. Its expected net receipts are

$$
(h-l)\Pr(V_i\geq h,\ C_j\leq l)>0.
$$

The separation principle therefore supplies, for every $\varepsilon>0$, two bounded truthful mechanisms and an independent selector between them whose mixture satisfies

$$
N\geq0,
\qquad
\mathbb E[\mathcal W]\geq a\,\mathrm{FB}-\varepsilon.
$$

An independent uniform selector implements the required mixture before reports. Each selected mechanism retains its pointwise incentive and participation properties.

If no profitable edge exists, consider all rational price pairs $0\leq l<h$. Their posted-trade events have probability zero for every feasible singleton edge. Since these events form a countable collection, almost surely no feasible edge has strictly positive gain. Otherwise two rational prices could be placed strictly between its seller cost and buyer value.

Downward closure then implies that efficient gains vanish almost surely. No trade with zero transfers achieves first-best welfare.

In either case,

$$
\mathrm{SB}\geq a\,\mathrm{FB}-\varepsilon
$$

for every $\varepsilon>0$, and hence

$$
\boxed{\mathrm{SB}\geq a\,\mathrm{FB}.} \tag{15}
$$

This proves the transfer theorem for every $a\in[0,1]$ satisfying the finite-support bilateral guarantee.

The proof up to this point also establishes an equivalent characterization of the matching guarantee through the finite bilateral menu tests at every interior weight.

### 10.3. Approximate feasibility within the rank-policy class

The preceding lottery does not by itself provide the sequence needed for exact attainment. Its two component mechanisms may include a posted-price mechanism that does not belong to the rank-policy class.

We therefore return to the weighted rank policies of §9 and apply separation again, this time entirely within that class.

First, note that every feasible rank policy has an integrable counterfactual rent tail. Downward closure implies that efficient selection at seller cost $q$ requires $V_i\geq q$. Therefore

$$
0\leq r_{ij}(q)\leq\Pr(V_i\geq q).
$$

In particular,

$$
\int_c^\infty r_{ij}(q)\,dq
\leq D_i(c)<\infty.
$$

Now take two rank policies $\pi,\sigma$ and $d\in[0,1]$. Define their blend pointwise in unconditional ranks,

$$
r^{\tau}_{ij}(q)
=
(1-d)r^\pi_{ij}(q)+dr^\sigma_{ij}(q).
$$

The blended ranks preserve eligibility, monotonicity, endpoint invariance, and measurability. Implement the new policy $\tau$ using its own critical transfers.

At every fixed profile of the remaining reports and seller cost, the expected edge gains and net receipts are

$$
W_i(r(c))-cr(c)
$$

and

$$
R_i(r(c))-cr(c)-\int_c^\infty r(q)\,dq.
$$

Concavity of $W_i$ and $R_i$, together with linearity of the rent integral, implies

$$
G(\tau)\geq(1-d)G(\pi)+dG(\sigma),
$$

$$
N(\tau)\geq(1-d)N(\pi)+dN(\sigma).
$$

Thus blending ranks weakly improves both expected objectives relative to random selection between the original policies.

Fix $\varepsilon>0$ and introduce the shifted budget coordinate

$$
\widetilde N(\pi)=N(\pi)+\varepsilon.
$$

The weighted tests imply that for every $\rho>0$ some rank policy satisfies

$$
G(\pi)+\rho\widetilde N(\pi)\geq0.
$$

Moreover,

$$
\widetilde N(\pi)\leq C_B+\varepsilon.
$$

To obtain a strictly positive shifted budget within the rank-policy class, choose

$$
\rho=\frac{\mathrm{FB}+1}{\varepsilon}.
$$

The original weighted test supplies a rank policy with

$$
G(\pi)+\rho N(\pi)\geq0.
$$

Every feasible mechanism has expected welfare at most $\mathrm{FB}$. Since $a\geq0$,

$$
G(\pi)\leq(1-a)\mathrm{FB}\leq\mathrm{FB}.
$$

Hence

$$
\begin{aligned}
\rho\widetilde N(\pi)
&=\rho N(\pi)+\rho\varepsilon\\
&\geq-G(\pi)+\mathrm{FB}+1\\
&\geq1>0.
\end{aligned}
$$

All hypotheses of the separation principle now hold within the rank-policy class.

Applying it to $(G,\widetilde N)$ produces two rank policies whose convex combination of expected outcomes satisfies

$$
\widetilde N\geq0,\qquad G\geq-\varepsilon.
$$

Implementing their blended ranks weakly improves both coordinates. We obtain a single rank policy satisfying

$$
\boxed{
N\geq-\varepsilon,\qquad
\mathbb E[\mathcal W]\geq a\,\mathrm{FB}-\varepsilon.
} \tag{16}
$$

This is the approximate feasibility statement required for the exact-attainment argument.

### 10.4. Selecting a convergent sequence

For a fixed market, put

$$
A=a\,\mathrm{FB}
$$

and define the approximate feasibility sets

$$
\mathcal K_\varepsilon
=
\left\{
\pi:
N(\pi)\geq-\varepsilon,\quad
\mathbb E[\mathcal W(\pi)]\geq A-\varepsilon
\right\}.
$$

Equation (16) makes every $\mathcal K_\varepsilon$ nonempty for $\varepsilon>0$.

The sets are nested,

$$
0<\varepsilon\leq\delta
\quad\Longrightarrow\quad
\mathcal K_\varepsilon\subseteq\mathcal K_\delta,
$$

and are closed under rank midpoints by the blending inequalities.

Define policy energy by

$$
\mathcal E(\pi)
=
\mathbb E\left[
\sum_{i,j}\bigl(r^\pi_{ij}(C_j)\bigr)^2
\right].
$$

The dependence of each rank on the remaining reports is implicit. The formal definition evaluates the cost at $\max\{C_j,0\}$, which is equal to $C_j$ almost surely.

Since all ranks lie in $[0,1]$,

$$
0\leq\mathcal E(\pi)\leq |B||S|.
$$

Let

$$
\varepsilon_n=\frac1{n+1},
\qquad
d_n=\varepsilon_n-\varepsilon_{n+1}.
$$

Then $d_n>0$ and

$$
\sum_{n=0}^\infty d_n=1.
$$

Near-minimization of energy over the nested approximate feasibility sets supplies policies

$$
\pi_n\in\mathcal K_{\varepsilon_n}
$$

such that

$$
\begin{aligned}
&2\mathcal E(\pi_n)+2\mathcal E(\pi_{n+1})\\
&\qquad
-4\mathcal E\left(\frac{\pi_n+\pi_{n+1}}2\right)
\leq d_n^2.
\end{aligned} \tag{17}
$$

For completeness, define

$$
E^\star=
\sup_{\varepsilon>0}
\inf_{\pi\in\mathcal K_\varepsilon}\mathcal E(\pi).
$$

For each $n$, choose a positive tolerance $\eta_n$ such that

$$
\mathcal E(\pi)\geq E^\star-\frac{d_n^2}{8}
\qquad\text{for every }\pi\in\mathcal K_{\eta_n}.
$$

Choose $\pi_n$ at a tolerance no larger than $\varepsilon_n$, $\eta_n$, and the preceding $\eta_{n-1}$ when applicable. Choose its energy sufficiently close to the corresponding infimum that both adjacent upper estimates

$$
\mathcal E(\pi_n)\leq E^\star+\frac{d_n^2}{8},
\qquad
\mathcal E(\pi_n)\leq E^\star+\frac{d_{n-1}^2}{8}
$$

hold whenever their indices are defined.

Both $\pi_n$ and $\pi_{n+1}$ then belong to $\mathcal K_{\eta_n}$, as does their midpoint. The upper bounds on the two energies and the lower bound on the midpoint energy yield (17).

The parallelogram identity gives

$$
\begin{aligned}
&\mathbb E\sum_{i,j}
\left(r^{n+1}_{ij}-r^n_{ij}\right)^2\\
&\quad=
2\mathcal E(\pi_n)+2\mathcal E(\pi_{n+1})\\
&\qquad\quad
-4\mathcal E\left(\frac{\pi_n+\pi_{n+1}}2\right),
\end{aligned}
$$

where the ranks are evaluated at the realized profile.

For each edge, Cauchy–Schwarz and (17) imply

$$
\mathbb E\left[
|r^{n+1}_{ij}-r^n_{ij}|
\right]\leq d_n.
$$

Equivalently, the same estimate follows from the elementary inequality

$$
2d_n|x|\leq x^2+d_n^2.
$$

Summability gives

$$
\mathbb E\left[
\sum_{n=0}^{\infty}|r^{n+1}_{ij}-r^n_{ij}|
\right]
\leq1.
$$

The total variation is therefore finite almost surely. Each observed rank converges almost surely, and finiteness of the market gives simultaneous convergence across all edges.

### 10.5. Extending the limit to counterfactual costs

Almost-sure convergence at realized reports alone is insufficient to define critical payments. Seller rents depend on the entire set of higher counterfactual costs, including costs outside the support.

For every profile, edge, and nonnegative counterfactual cost $q$, define the limiting rank by

$$
r^\infty_{ij}(q)=\liminf_{n\to\infty}r^n_{ij}(q).
$$

This definition preserves the eligibility bound, monotonicity in cost, endpoint invariance, and joint measurability.

At realized reports, the lower limit agrees almost surely with the actual limit established above.

For the rent term, Fatou's inequality gives

$$
\boxed{
\int_c^\infty r^\infty_{ij}(q)\,dq
\leq
\liminf_{n\to\infty}
\int_c^\infty r^n_{ij}(q)\,dq.
} \tag{18}
$$

No convergence assumption at every counterfactual cost is required.

The direction of (18) is favorable because rent enters net receipts negatively. Continuity of the rank welfare and revenue curves handles the remaining terms at realized reports.

More explicitly, for fixed remaining reports and seller cost $c$, let $H_{ij}$ denote the expected efficient edge gain over the focal buyer's draw. For any rank rule $r$, define

$$
\begin{aligned}
F_{ij,t}(r)
={}&(1-t)[W_i(r(c))-cr(c)-H_{ij}]\\
&+t\left[
R_i(r(c))-cr(c)-\int_c^\infty r(q)\,dq
\right].
\end{aligned}
$$

For every $t\in[0,1]$, its sum over edges integrates to

$$
(1-t)\bigl(\mathbb E[\mathcal W]-\mathrm{FB}\bigr)+tN.
$$

At almost every realized profile, continuity and (18) imply

$$
\limsup_n F_{ij,t}(r^n_{ij})
\leq F_{ij,t}(r^\infty_{ij}).
$$

Each edge return is bounded above by $\mathbb E[V_i]$, independently of the policy. The finite sum therefore has a common integrable upper bound.

Applying the reverse Fatou inequality to the market return and taking $t=0$ and $t=1$ separately yields

$$
\mathbb E[\mathcal W(\pi_\infty)]
\geq\limsup_n\mathbb E[\mathcal W(\pi_n)]
$$

and

$$
N(\pi_\infty)\geq\limsup_nN(\pi_n).
$$

Since $\varepsilon_n\to0$, the limiting rank policy satisfies

$$
\boxed{
N(\pi_\infty)\geq0,\qquad
\mathbb E[\mathcal W(\pi_\infty)]
\geq a\,\mathrm{FB}.
} \tag{19}
$$

The limiting policy is implemented with a single independent uniform seed and its own critical transfers. It remains dominant-strategy truthful and ex post individually rational for every seed.

## 11. Sharpness, implementation, and limitations

### 11.1. Defining the sharp factor

The formal proof initially defines the sharp bilateral factor through finite-support seller markets.

Let

$$
\mathcal R_{\mathrm{fin}}
=
\left\{
\frac{\mathrm{SB}}{\mathrm{FB}}
\ \middle|\
\begin{array}{l}
\text{admissible bilateral market},\\
\text{finite-support seller},\\
\mathrm{FB}>0
\end{array}
\right\}.
$$

Define

$$
\alpha_{\mathrm{fin}}=\inf\mathcal R_{\mathrm{fin}}.
$$

Two independent bounds establish that this constant is positive and strictly below one.

### 11.2. A lower bound of one half

For every nonnegative finite-mean buyer distribution, there exists a price $p\geq0$ satisfying

$$
D(p)=p.
$$

Indeed, $D$ is continuous and nonincreasing, $D(0)=\mathbb E[V]$, and $D(p)\to0$ as $p\to\infty$.

Consider bilateral trade at the common posted price $p$. Trade occurs when

$$
V\geq p,\qquad c\leq p.
$$

The buyer pays $p$ and the seller receives $p$ whenever trade occurs.

Let $s=T(p)$. If $c\leq p$, expected welfare conditional on $c$ is

$$
\begin{aligned}
c+\mathbb E[(V-c)\mathbf1_{\{V\geq p\}}]
&=c+D(p)+(p-c)s\\
&=c+p+(p-c)s.
\end{aligned}
$$

The Lipschitz bound on mean excess gives

$$
D(c)\leq D(p)+(p-c)=2p-c.
$$

Thus first-best conditional welfare satisfies

$$
c+D(c)\leq2p,
$$

while posted-price welfare is at least $p$.

If $c>p$, no trade occurs and welfare is $c$. Since

$$
D(c)\leq D(p)=p<c,
$$

we have

$$
c\geq\frac12[c+D(c)].
$$

The expected posted-price revenue is $ps$. The menu argument in `ValueLaw.half_menu` only needs $R(s)\ge ps$, which can be strict at rank one. The posted-price construction therefore guarantees at least half of first-best welfare at every seller cost. It is truthful, individually rational, and exactly balanced.

The formal argument expresses the same construction as a feasible menu for every weighted test, with trade rank $s$ and rent allowance $(p-c)s$ below the price.

Consequently,

$$
\alpha_{\mathrm{fin}}\geq\frac12.
$$

### 11.3. A strict upper bound below one

Take a uniform buyer on $[0,1]$. Its weak survival function is

$$
T(x)=\max\{\min\{1-x,1\},0\},
$$

which satisfies the stated MHR assumption.

Consider the proposed guarantee

$$
a=\frac{999}{1000}
$$

and the weight

$$
t=\frac1{64}.
$$

Suppose the proposed guarantee holds for every finite-support seller distribution. The simultaneous menu construction of §6 then supplies one feasible menu on the grid

$$
G=\left\{0,\frac14\right\}
$$

with nonnegative slack at both costs.

For a uniform buyer, the rank revenue bound

$$
R(r)\leq1-r
$$

holds on $[0,1]$. Also, $D(c)\leq1$ for $c\geq0$.

Multiplying the slack inequality by $64$ gives

$$
0\leq
63W(r)+R(r)-64cr-L
+\frac{63}{1000}c
-\frac{62937}{1000}D(c).
$$

#### The constraint at cost zero

Write $u=y(0)$. The supporting-price inequality at price $1/16$, together with the mean-excess step bound, yields

$$
\begin{aligned}
W(u)-D(0)
&\leq D(1/16)-D(0)+\frac{u}{16}\\
&\leq\frac{u}{16}-\frac{15}{256}.
\end{aligned}
$$

We also have $W(u)\leq D(0)$. Therefore,

$$
\begin{aligned}
L(0)
&\leq63[W(u)-D(0)]+R(u)
+\frac{63}{1000}D(0)\\
&\leq16[W(u)-D(0)]+1-u+\frac{63}{1000}\\
&\leq\frac1{16}+\frac{63}{1000}\\
&\leq\frac{13}{100}.
\end{aligned}
$$

#### The constraint at cost $1/4$

Write $r=y(1/4)$. The supporting-price inequality at $3/8$ gives

$$
W(r)-D(1/4)
\leq\frac38r-\frac5{64}.
$$

Using nonnegative rent, $R(r)\leq1-r$, and $D(1/4)\leq1$, the slack condition implies

$$
\begin{aligned}
0
&\leq
63[W(r)-D(1/4)]+R(r)-16r\\
&\qquad+\frac{63}{1000}
\left(\frac14+D(1/4)\right)\\
&\leq
\frac{53}{8}r+1-\frac{315}{64}
+\frac{63}{800}.
\end{aligned}
$$

The last expression is strictly negative at $r=11/20$ and is increasing in $r$. In particular,

$$
y(1/4)\geq\frac{11}{20}.
$$

The two cost constraints are incompatible with seller imitation. Equation (4) requires

$$
L(0)
\geq L(1/4)+\frac14y(1/4)
\geq\frac{11}{80}
>\frac{13}{100}.
$$

This contradiction rules out the proposed universal finite-support bilateral guarantee.

It does not specify a particular probability vector on the two-cost grid. The simultaneous-menu argument establishes that the guarantee must fail for some admissible finite-support seller distribution.

Together with the lower bound, this proves

$$
\boxed{
\frac12\leq\alpha_{\mathrm{fin}}<\frac{999}{1000}.
}
$$

### 11.4. Equality of the sharp guarantees

The set $\mathcal R_{\mathrm{fin}}$ is nonempty and bounded below.

By the infimum characterization, a real factor $a$ is a valid guarantee for all finite-support seller bilateral markets exactly when

$$
a\leq\alpha_{\mathrm{fin}}.
$$

Markets with zero first-best welfare satisfy the unnormalized inequality automatically.

In particular, the finite-support seller bilateral guarantee holds at $\alpha_{\mathrm{fin}}$ itself. The independent bounds place this factor in the unit interval, so the transfer theorem applies.

Every admissible downward-closed matching market therefore satisfies

$$
\mathrm{SB}\geq\alpha_{\mathrm{fin}}\mathrm{FB}.
$$

Conversely, every finite-support seller bilateral market belongs to both the unrestricted and the downward-closed matching classes.

It follows that

$$
\begin{aligned}
\alpha_{\mathrm{fin}}
&=
\inf_{\text{all bilateral markets}}
\frac{\mathrm{SB}}{\mathrm{FB}}\\
&=
\inf_{\text{unrestricted matching markets}}
\frac{\mathrm{SB}}{\mathrm{FB}}\\
&=
\inf_{\text{downward-closed markets}}
\frac{\mathrm{SB}}{\mathrm{FB}}.
\end{aligned}
$$

All infima here use positive first-best welfare. Thus

$$
\alpha_{\mathrm{fin}}=\alpha^\star.
$$

The same reasoning applies to any class of public downward-closed matching families that contains the bilateral family.

For every real factor $a\leq\alpha^\star$, nonnegativity of first-best welfare extends the common inequality to $a$. For every $a>\alpha^\star$, the definition of the infimum supplies a bilateral market with finite seller support and positive first-best welfare satisfying

$$
\mathrm{SB}<a\,\mathrm{FB}.
$$

This establishes sharpness and the equivalence of the universal guarantees for every real proposed factor.

### 11.5. Exact implementation of the common guarantee

Apply the exact-attainment argument of §10 with $a=\alpha^\star$.

For every admissible matching market, there exists a randomized direct mechanism satisfying

$$
\mathbb E[\mathcal W]\geq\alpha^\star\mathrm{FB},
\qquad
\mathbb E\left[\sum_iP_i-\sum_jT_j\right]\geq0.
$$

The mechanism uses one independent uniform seed, is feasible for every seed, and satisfies dominant-strategy incentive compatibility and ex post individual rationality for every seed.

This result attains the common lower bound without an additive approximation error. A particular market may admit higher welfare.

### 11.6. Exact budget balance at every profile

The same welfare guarantee can be achieved with Bayesian incentive compatibility, interim individual rationality, and exact budget balance at every report profile and seed.

First consider a market with no profitable edge in the sense of §10.2. Efficient gains then vanish almost surely, so the zero-transfer, no-trade mechanism achieves first-best welfare and is exactly balanced. This includes markets with an empty buyer or seller set.

Otherwise there is at least one buyer and one seller. Fix a buyer $i_0$ and seller $j_0$ from a profitable edge.

Start with the bounded truthful mechanism achieving the common guarantee. Replace each critical transfer by its own-report interim expectation,

$$
\overline P_i(v_i)
=
\mathbb E_{V_{-i},C,u}
[P_i(v_i,V_{-i},C,u)]
$$

and

$$
\overline T_j(c_j)
=
\mathbb E_{V,C_{-j},u}
[T_j(V,c_j,C_{-j},u)].
$$

These functions are defined at every nonnegative report. The boundedness of the original transfers ensures integrability at each such report.

Define

$$
B(v)=\sum_i\overline P_i(v_i),
\qquad
S(c)=\sum_j\overline T_j(c_j),
\qquad
A=\mathbb E[S(C)].
$$

Independence and interim averaging preserve the original ex ante transfer means. Hence

$$
\mathbb E[B(V)]-A\geq0.
$$

Keep the original allocation at every report profile and seed. Set the new charges and receipts to

$$
P_i'(v,c)=
\overline P_i(v_i)
-\mathbf1_{\{i=i_0\}}[A-S(c)]
$$

and

$$
T_j'(v,c)=
\overline T_j(c_j)
+\mathbf1_{\{j=j_0\}}[B(v)-A].
$$

The resulting totals satisfy

$$
\sum_iP_i'(v,c)=B(v)+S(c)-A
$$

and

$$
\sum_jT_j'(v,c)=B(v)+S(c)-A.
$$

Thus

$$
\boxed{
\sum_iP_i'(v,c)-\sum_jT_j'(v,c)=0
}
$$

at every report profile and seed.

Replacing a transfer by its own-report interim expectation preserves its expected value under each unilateral report. The selected buyer receives an adjustment depending only on seller reports, with expectation

$$
\mathbb E[A-S(C)]=0.
$$

The selected seller receives an adjustment depending only on buyer reports, with expectation

$$
\mathbb E[B(V)-A]\geq0.
$$

Each adjustment is independent of its recipient's report. All interim deviation comparisons are preserved, and truthful interim participation remains individually rational.

The allocation is unchanged, so expected welfare is unchanged.

The adjusted mechanism may involve signed transfers, including transfers to agents who do not trade. The proof establishes Bayesian incentives and interim participation for this exactly balanced implementation.

### 11.7. Scope and limitations

The result depends on the economic interpretation of the source question.

**Welfare benchmark.** The guarantee concerns expected total welfare, including the value of retained endowments. A ratio of expected gains from trade constitutes a different question.

**Feasibility.** The family of feasible matchings is fixed publicly and is downward closed. The proof does not cover endogenous, report-dependent feasibility restrictions or general allocation environments in which deleting a trade may destroy feasibility.

**Information and valuations.** Types are mutually independent, nonnegative, and integrable. Each agent has a single private parameter. The proof does not cover correlated types, partner-dependent private valuations, or multidimensional preferences.

**Hazard-rate convention.** Buyer MHR means log-concavity of weak survival on its positive real domain. Seller priors are unrestricted apart from nonnegativity and finite expectation. Other definitions of discrete MHR may yield a different class of buyers.

**Incentives and balance.** The benchmark uses Bayesian incentive compatibility, interim individual rationality, and nonnegative expected net receipts. The two exact implementation results strengthen different parts of this benchmark. The argument leaves open simultaneous dominant-strategy incentives, ex post individual rationality, and exact profilewise budget balance at the common sharp factor.

**Attainment.** The proof establishes a mechanism attaining at least the common guarantee in every admissible market. It leaves open attainment of the entire second-best supremum in every market and attainment of the bilateral infimum by a particular prior pair.

**Computation.** The construction is an existence proof. Its compactness, measurable selection, and limiting arguments provide no general computational efficiency guarantee.

## 12. Conclusion

Arbitrary public downward-closed matching constraints preserve the sharp bilateral second-best expected total-welfare factor in the stated finite, independent, single-parameter environment.

The proof derives the common factor from the bilateral economic benchmark itself. Finite-support seller distributions suffice to determine sharpness, even though the matching theorem permits seller distributions with infinite and unbounded support.

The decisive step is preservation of bilateral weighted welfare inequalities under conditioning and surplus clipping. Critical-payment implementation and market-wide accounting turn these inequalities into matching guarantees. A separate separation argument within the rank-policy class, followed by a convergent-policy construction, establishes exact attainment.

The independent numerical conclusion is

$$
\frac12\leq\alpha^\star<\frac{999}{1000}.
$$

Subject to verification of the cited bilateral result and equivalence of the underlying models, the structural theorem transfers the approximately $0.911389$ guarantee to arbitrary downward-closed matching markets.

---

## Appendix A. Measurable selection of the conditional cost rule

The matching construction must supply a single measurable rank policy over all possible reports. This requirement deserves separate treatment because the universal cost rule in §6 was obtained through compactness.

### A.1. A componentwise least feasible menu

Fix the buyer distribution, the parameters $t,a$, and a compact menu box containing at least one feasible solution.

For each cost $q$, compactness and continuity of coordinate evaluation allow us to minimize allocation $y(q)$ over the feasible menus. We can independently minimize the rent allowance $L(q)$.

Let

$$
y_{\min}(q)=\min_m y_m(q),
\qquad
L_{\min}(q)=\min_m L_m(q),
$$

where the minima range over feasible menus in the box.

The resulting coordinatewise minimum is itself feasible.

For allocation monotonicity, if $c\leq q$, choose a menu minimizing allocation at $c$. Then

$$
y_{\min}(q)\leq y_m(q)\leq y_m(c)=y_{\min}(c).
$$

For imitation, choose a menu minimizing rent at $c$. Since both downstream coefficients are nonnegative,

$$
\begin{aligned}
L_{\min}(q)+(q-c)y_{\min}(q)
&\leq L_m(q)+(q-c)y_m(q)\\
&\leq L_m(c)=L_{\min}(c).
\end{aligned}
$$

For the slack constraint at $q$, choose a menu minimizing allocation there. Its allocation agrees with $y_{\min}(q)$, and replacing its rent by $L_{\min}(q)$ weakly increases slack.

The same reasoning shows that the coordinatewise minimum of two feasible menus remains feasible even when the menus have different uniform rent bounds. Taking the minimum with a competing solution from another bounded box therefore proves that the least allocation in one nonempty box is least among all bounded feasible solutions.

This gives a coherent allocation rule across costs.

### A.2. Expressing conditional feasibility through original ranks

Return to the original buyer's curves $W,R$. Let $P>0$ be the probability of an upper conditioning event.

For conditional rank $r$,

$$
PW_U(r)=W(Pr),
\qquad
PR_U(r)=R(Pr).
$$

By the supporting-price representation,

$$
PD_U(q)
=
\max_{x\in[0,1]}\{W(Px)-Pqx\}.
$$

Thus nonnegative conditional slack at a menu entry $(r,L)$ and cost $q$ is equivalent to the family of inequalities

$$
\begin{aligned}
0\leq{}&
(1-t)W(Pr)+tR(Pr)-P(qr+tL)\\
&+P(1-t)(1-a)q\\
&-(1-t)a[W(Px)-Pqx]
\end{aligned} \tag{A.1}
$$

for every $x\in[0,1]$.

For fixed $x$, the right-hand side is continuous in $P,q,r,L$ on the relevant domain.

The formal construction uses the continuous clamp

$$
\operatorname{clamp}(z)=\max\{0,\min\{z,1\}\}
$$

inside the rank curves to extend these comparisons continuously outside the unit interval. This extension has no effect at economically relevant ranks.

Equation (A.1) allows conditional feasibility to be expressed using the original continuous rank curves. There is no requirement that survival itself be continuous at a terminal atom.

### A.3. A separate coordinate for the queried cost

The menu space carries the product topology. For each fixed cost $q$, coordinate evaluation

$$
m\longmapsto m(q)
$$

is continuous.

When $q$ varies, however, the joint map

$$
(q,m)\longmapsto m(q)
$$

need not be continuous. Feasible seller allocation rules may have jumps. Directly imposing a closed constraint on the value of the menu at a varying cost would therefore be unjustified.

Introduce a separate coordinate for the queried cost.

The formal construction indexes the menu by real numbers and assigns each index $i$ the cost

$$
Q_i(q)=
\begin{cases}
q,&i<0,\\
i,&i\geq0.
\end{cases}
$$

The ordinary nonnegative indices retain their corresponding costs. The index $-1$ is designated as the queried entry.

For each fixed index $i$, the map $q\mapsto Q_i(q)$ is continuous. Menu values at fixed indices are continuous coordinate projections.

Write the corresponding entries as $(y_i,L_i)$. Impose the pointwise comparisons (A.1) at cost $Q_i(q)$ for every index $i$.

For each pair of indices $i,j$, impose the closed condition

$$
\begin{aligned}
Q_j(q)\leq Q_i(q)
\quad\text{or}\quad
\bigl[
&y_j\leq y_i\\
&\land\
L_j+(Q_j(q)-Q_i(q))y_j\leq L_i
\bigr].
\end{aligned}
$$

This enforces the required comparisons whenever $Q_i(q)<Q_j(q)$. At duplicate costs, the comparison is vacuous.

The duplicate representation is equivalent to ordinary feasibility for the purpose of querying an allocation at $q$.

Given an ordinary feasible menu, copy the entry at $q$ into the additional coordinates. Conversely, given a feasible indexed menu, use the queried entry at $-1$ as the ordinary menu entry at cost $q$, and use the ordinary indices for every other nonnegative cost. The required comparisons between distinct costs remain valid.

The auxiliary constraints therefore describe the same attainable queried allocations while giving a closed graph in the parameters and fixed menu coordinates.

### A.4. Compact projections and measurable sublevel sets

Fix a number $d$. Consider the set of parameter pairs $(P,q)$ for which there exists a bounded feasible indexed menu whose queried allocation satisfies

$$
y_{-1}\leq d.
$$

For each positive integer $n$, restrict both parameters to $[-n,n]$, all allocations to $[0,1]$, and all rent allowances to $[0,n]$.

The resulting parameter-menu space is compact. The feasibility and queried-allocation conditions are closed, so their intersection with this space is compact.

Projection onto the two real parameters is continuous. Its image is therefore compact and hence Borel measurable.

Taking the countable union over $n$ covers all finite parameter values and bounded feasible menus. Consequently, the existence of an offer at most $d$ is a measurable condition.

Define the upward-closed offer set

$$
\mathcal O(P,q)
=
[1,\infty)
\cup
\{d:\text{some bounded feasible menu offers }y_{-1}\leq d\}.
$$

The fallback interval ensures that the infimum is defined even at parameter pairs admitting no feasible menu.

Set

$$
y_P(q)=\inf\mathcal O(P,q).
$$

For any real $d$,

$$
\{(P,q):y_P(q)<d\}
=
\bigcup_{n=0}^{\infty}
\left\{
(P,q):
d-\frac1{n+1}\in\mathcal O(P,q)
\right\}.
$$

The right-hand side is measurable. Hence $(P,q)\mapsto y_P(q)$ is jointly measurable.

Whenever $P$ arises from a positive-probability upper conditioning event, the least-menu argument identifies this selected fraction with the allocation of a single feasible menu at every nonnegative cost. Replacing its rent allowances by the corresponding allocation-tail integral then gives the conditional version of (8).

Substitution into (13) completes the measurable rank-policy construction.

---

## Appendix B. Proof concordance with the supplied Lean source

The following declarations are in the `FE142` namespace unless otherwise indicated.

| Economic or mathematical claim | Principal Lean declarations |
|---|---|
| Matching families, feasibility and total welfare | `Family`, `IsMatching`, `gain`, `welfare`, `efficient_max_welfare`, `efficient_edge_nonneg` |
| Report changes and fixed efficient partners | `efficient_raise_buyer`, `efficient_lower_seller`, `efficient_buyer_fixed`, `efficient_seller_fixed` |
| Characterization of efficient edge eligibility | `efficient_edge_shape`, `zero_cost_factorization` |
| Buyer and seller priors | `BuyerPrior`, `SellerPrior`, `ValueLaw`, `ValueMHR` |
| Independence and existence of joint laws | `StableDraw`, `stableDraw_iff_product`, `MarketLaw.buyer_product`, `MarketLaw.seller_product`, `MarketLaw.exists_for` |
| Bayesian incentive and participation benchmark | `SupportedType`, `InterimChoice`, `BayesianIR`, `Attainable`, `MarketLaw.secondBest` |
| Welfare bounds and approximation of the supremum | `emptyLottery_attainable`, `MarketLaw.attainable_bdd`, `MarketLaw.secondBest_le_firstBest`, `MarketLaw.approximate_secondBest` |
| Priority independence | `matching_priority_exists`, `MarketLaw.firstBest_priority_eq` |
| Quantiles and supporting prices | `ValueLaw.upper_inverse_exists`, `ValueLaw.rank_support`, `ValueLaw.rank_exact`, `ValueLaw.interior_quantile` |
| Rank concavity and continuity | `ValueLaw.rank_concave`, `ValueMHR.revenue_concave`, `ValueLaw.rankRevenue_continuous`, `ValueLaw.rankWelfare_continuous` |
| Residual tails and the rank-gap inequality | `ValueMHR.tail_ratio`, `ValueLaw.scaled_excess`, `ValueLaw.rank_gap` |
| Welfare sorting | `ValueLaw.fractional_welfare`, `ValueLaw.fractional_gain` |
| Buyer payment layers | `BuyerMenuIC.layer_rent`, `BuyerMenuIC.payment_pointwise`, `BuyerMenuIC.payment_layers`, `BuyerMenuIC.layer_total` |
| Truncated layer comparisons | `BuyerMenuIC.layer_hinge_budget`, `BuyerMenuIC.layer_hinges`, `finite_hinge_concave` |
| Revenue correction and payment bound | `scaled_concave_correction`, `finite_hinge_corrected`, `remove_rank_scaling`, `BuyerMenuIC.payment_bound` |
| Seller incentives and rent caps | `GridSellerIC.decreasing`, `GridSellerIC.bounded_menu` |
| Bilateral interim data and weighted menu tests | `bilateral_attainable_interim`, `GridInterim.menu_bound`, `finite_menu_test_of_interim`, `GridBilateralGuarantee.tests` |
| Simultaneous finite-grid feasibility | `PositiveWeightTest.nonnegative_weights`, `finite_slack_separation`, `FiniteMenuTest.simultaneous` |
| Compactness across all seller reports | `compact_grid_solution`, `FiniteMenuTest.solutions` |
| Rent integrability and universal cost rules | `allocation_tail_of_rents`, `solution_cost_rule`, `ValueLaw.cost_rule_of_finite_tests` |
| Conditioning on upper buyer events | `ValueLaw.upper_tail`, `ValueLaw.upper_mhr`, `ValueLaw.upper_inverse`, `ValueLaw.upper_ranks` |
| Surplus eligibility and clipped rent | `ValueLaw.eligible_ranks`, `ValueLaw.eligible_gain`, `eligible_rent_bound` |
| Preservation under surplus clipping | `surplus_cutoff`, `surplus_cutoff_with_rent`, `ValueLaw.cutoff`, `ValueLaw.scaledClip_score` |
| Componentwise least feasible menus | `least_seller_solution`, `meetMenu_solution`, `least_allocation_all_boxes` |
| Closed constraints and measurable menu projection | `slotComparison_continuous`, `slotFeasible_closed`, `measurable_menu_projection`, `slot_projection_iff` |
| Measurable conditional allocation rule | `selectedFraction_measurable`, `selectedFraction_solution`, `ValueLaw.upper_slot_comparison`, `ValueLaw.selected_conditional_rule` |
| Canonical unconditional retention ranks | `ValueLaw.scaledClip_min`, `ValueLaw.canonicalRank_measurable`, `ValueLaw.canonicalRank_spec`, `canonicalPolicy` |
| Uniform tie lottery | `tieSeed_fill`, `ValueLaw.winChance_mass`, `ValueLaw.winChance_gain`, `ValueLaw.winChance_charge` |
| Critical-payment implementation | `critical_truthful`, `RankPolicy.truthful`, `feasibleRank_buyer_charge`, `RankPolicy.bounded_truthful` |
| Edge rent and net receipts | `critical_edge_rent`, `edgeBalance`, `feasibleRank_expected_rent`, `feasibleRank_edge_average` |
| Market-wide accounting | `zero_cost_allowance`, `sum_critical_balance`, `sum_edgeScore_le`, `RankPolicy.market_bound`, `weighted_matching_of_bilateral_tests` |
| Separation and strictly profitable alternatives | `two_outcome_mixture`, `positive_price_test`, `MarketLaw.ProfitableEdge.witness`, `MarketLaw.firstBest_without_profit` |
| Approximation with nonnegative expected budget | `balanced_pair_of_bilateral_tests`, `pairLottery_means`, `approximate_mechanism_of_bilateral_tests` |
| Transfer to the second-best supremum | `secondBest_of_bilateral_tests`, `GridBilateralGuarantee.all_markets`, `guarantee_iff_finite_tests` |
| Rank blending and approximation within the policy class | `RankPolicy.rank_rent_bound`, `RankPolicy.blend_means`, `approximate_rank_policy` |
| Convergence through policy energy | `nested_energy_sequence`, `RankPolicy.midpoint_difference`, `RankPolicy.expected_difference`, `ae_limit_of_expected_variation`, `RankPolicy.converges_of_midpoint_gaps` |
| Lower limits and passage to expected objectives | `RankPolicy.lowerLimit`, `RankPolicy.lowerLimit_rent`, `RankPolicy.lowerLimit_market`, `RankPolicy.limit_attains` |
| Exact attainment of the guarantee | `RankPolicy.attains_of_approximation`, `sharpBilateral_attained_market` |
| Independent numerical bounds | `ValueLaw.excess_fixed_price`, `ValueLaw.half_menu`, `half_bilateral_guarantee`, `grid_guarantee_strict_upper`, `sharpBilateral_bounds` |
| Sharp factor and universal guarantees | `finiteSellerRatios`, `sharpBilateral`, `grid_guarantee_iff`, `matching_guarantee_iff`, `bilateral_guarantee_iff`, `matching_iff_bilateral` |
| Sharpness and counterexamples | `common_greatest_guarantee`, `sharpBilateral_counterexample` |
| Exact balance through interim transfers | `StableDraw.own_transfer`, `InterimChoice.recenter`, `MarketLaw.balancedTransfers_exact`, `BoundedTruthful.balanced_bayesian`, `sharpBilateral_exact_balance` |
| Equality of the ratio infima | `bilateralRatios_spec`, `classRatios_spec`, `bilateralRatios_inf`, `matchingRatios_inf`, `fullMatchingRatios_inf` |

The concluding theorem `resolution` is declared outside the `FE142` namespace. It collects the equivalence of universal guarantees, equality of the ratio infima, strict bounds on the common factor, the two implementation conclusions, and bilateral counterexamples to every strictly larger factor.

---


**Prior work.** [Liu, Qin and Wang](https://arxiv.org/pdf/2609.37366#page=25) established the MHR guarantee for ordinary matching markets and a separate arbitrary-prior guarantee under downward-closed feasibility. The result here extends the MHR guarantee to downward-closed matching restrictions. The bilateral numerical estimate is theirs.

**Verification scope.** Harbor compiled the complete file offline. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review is pending. No Comparator replay or independent certification of the decimal estimate is claimed.
