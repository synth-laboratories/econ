# Surplus from information alone in Region B

FE229 · v1 · Human technical review pending

## Abstract

Fix a full-access market satisfying Elliott, Galeotti, Koh and Li’s aggregate incentive compatibility condition and the valuation-law assumptions of their pricing game. A specified surplus pair in Region B is implementable exactly when it passes every test in a deterministic sequence of finite linear feasibility problems. Each problem uses only the target, dyadic valuation-cell masses and fixed coefficients. A failed test provides a finite witness of exclusion. For sufficiency, a limit of feasible grid laws preserves the target and supports obedience. The argument recovers the efficient tie rule even at atoms, where an arbitrarily small price cut can create a sale. At a target in Region B, belonging to the closure of attainable pairs is equivalent to exact implementation.

## Prior work

Elliott, Galeotti, Koh and Li pose the Region B question in §4.4. Their §2 specifies the pricing game, and Figures 2 and 6 give the welfare-region context. Their Theorem 3 allows the intermediary to change consideration sets. When a rival is removed, the buyer cannot switch to it after a price deviation. In the game studied here, that rival remains available. [Market Segmentation Through Information, journal article, §§2, 4.4 and 6.1, Theorem 3 and Figures 2 and 6](https://academic.oup.com/restud/advance-article/doi/10.1093/restud/rdag067/8709777) [Working-paper formulation, §4.4](https://www.janeway.econ.cam.ac.uk/working-paper-pdfs/jiwp2114.pdf#page=19)

Bergemann and Morris give the finite-game connection between information and obedience. Elliott and coauthors already use direct price recommendations. Bergemann, Brooks and Morris use finite linear programs for surplus pairs in a discretized first-price auction. Stein, Parrilo and Ozdaglar study approximation of correlated equilibrium with continuous payoffs. In the pricing game here, firm revenue can jump at both purchase and participation ties. The proof keeps the purchase label in the limit and then verifies that replacing it with the prescribed choice preserves each firm's revenue. Li also uses finite deviation tests and compactness in a matching problem with different instruments and price restrictions, where purchase boundaries have zero mass. [Bergemann and Morris, Theorem 1](https://www.econtheory.org/ojs/index.php/te/article/viewArticle/20160487) [Bergemann, Brooks and Morris, §5.1, printed p. 128](https://benjaminbrooks.net/downloads/ecta13958.pdf#page=23) [Stein, Parrilo and Ozdaglar, abstract](https://arxiv.org/pdf/0812.4279) [Li, Appendix B.4.1, Step 6](https://arxiv.org/pdf/2611.29502v1#page=59)

Tekdir’s region result concerns public segmentation in a homogeneous duopoly with captive consumers and varies market composition. Bergemann, Brooks and Morris study a consumer optimum under competitive price discrimination. The question here fixes the valuation law and asks about membership of a specified Region B target under correlated private information. [Tekdir, Theorems 1–2](https://arxiv.org/pdf/2610.39139v1#page=12) [Bergemann, Brooks and Morris, PDF p. 9](https://economics.mit.edu/sites/default/files/2026-02/paper_107_alignment.pdf#page=9)

## Market, tie rule and target

There are $n\ge 2$ zero-cost firms, each with one product. Let $P=[0,1]$. The valuation vector $\theta$ has a Borel probability law $\mu$ on $P^n$. As in §2, footnote 11, write $\mu=\mu_{\mathrm{at}}+\mu_{\mathrm{ac}}$, where $\mu_{\mathrm{at}}$ is concentrated on a countable set and $\mu_{\mathrm{ac}}$ is absolutely continuous with respect to Lebesgue measure on the cube. Either part can have mass zero. Assume that the favorite is unique $\mu$-almost surely, and define its groups on the whole cube by
$$
E_i=\{\theta\in P^n\mid \theta_i>\theta_j\ \text{for all }j\ne i\}.
$$

For every $i$ and every $p\in P$ with $p<\sup_{\theta\in E_i}\theta_i$, aggregate incentive compatibility requires
$$
\int_{E_i}(\theta_i-p)_+\,d\mu
\ \ge\ p\,\mu\{\theta\notin E_i,\ \theta_i\ge p\}.
$$
The supremum here is over the full favorite group. It is $1$ for each $i$, since the cube contains the vector with coordinate $i$ equal to $1$ and all other coordinates zero. Price $1$ is thus outside the range of this aggregate assumption and remains in the pricing game.

The intermediary can choose any joint law of the state and a vector of private messages in $P^n$, with state marginal $\mu$. A firm sees only its own message and then posts a price in $P$, possibly using independent private randomness. Prices are simultaneous and all products are available. The buyer observes the state and the prices. At $y=(\theta,p)$, set
$$
u_0(y)=0,\qquad u_i(y)=\theta_i-p_i,\qquad
C(y)=\max_{0\le j\le n}u_j(y).
$$
Label $0$ is the outside option and has underlying value zero. Among all utility maximizers, the buyer chooses one with greatest underlying value. Fix any Borel rule for resolving the remaining ties. Such a rule exists by choosing the lowest label still tied. The criterion holds for every such rule. Bayesian Nash equilibrium means that no firm can raise its expected profit by replacing its strategy with another measurable strategy based on its own message and private randomness.

The coordinates are $(\mathrm{CS},\mathrm{PS})$. Define
$$
W=\int \max_{1\le i\le n}\theta_i\,d\mu,
$$
$$
L=\sum_i\sup_{p\in P}p\,\mu\{\theta_i-\max_{j\ne i}\theta_j\ge p\},
$$
$$
U=\sum_i\sup_{p\in P}p\,\mu\{\theta_i\ge p\}.
$$
Fix a target $(c,s)$ with $c\ge0$, $s\ge L$ and $c+s\le W$, outside the **closed** convex hull of $(0,W)$, $(W-L,L)$ and $(0,U)$. This is Region B. The whole hull is excluded, including its edges and any degenerate configuration of the three vertices.

## Finite feasibility tests

Use the space $X=P^n\times P^n\times\{0,\ldots,n\}$. At $v=(\theta,p,w)=(y,w)$, define
$$
\Delta(v)=C(y)-u_w(y),\qquad
R_i(v)=p_i\mathbf1_{\{w=i\}},\qquad S(v)=\sum_i R_i(v).
$$
In integrals and grid sums, write $C(v)=C(y)$. Firm $i$’s threshold against the other offers, including the outside option, is
$$
T_i(y)=\theta_i-\max_{0\le j\le n,\ j\ne i}u_j(y).
$$
This threshold stays fixed when firm $i$ changes its own price. At a deviation price $q<T_i(y)$, the firm makes the sale. At $q>T_i(y)$ it cannot sell. At equality the buyer’s tie rule applies.

For depth $k=0,1,2,\ldots$, let $h_k=2^{-k}$ and $G_k=\{0,h_k,\ldots,1\}$. Let $r_k(z)=h_k\lfloor z/h_k\rfloor$ on $P$, so $r_k(1)=1$. For $x\in G_k^n$, write $M_k(x)$ for the $\mu$ mass of states that round coordinatewise to $x$. This convention assigns every atom on a cell boundary to a definite cell.

For $d\ge0$ and $a\in G_d$, define a weight on the firm’s own price,
$$
H_{d,a}(z)=\max\{0,1-2^d|z-a|\}.
$$
Let $\operatorname{clip}(t)=\min\{1,\max\{0,t\}\}$. For a firm $i$, a positive rational price $q\le1$ and an integer $b\ge1$, use the coefficients
$$
\beta_{i,q,b}(v)=R_i(v)-q\,\operatorname{clip}\bigl(b(T_i(y)-q)\bigr),
$$
$$
F_{i,q,b,d,a}(v)=H_{d,a}(p_i)\,\beta_{i,q,b}(v).
$$

At depth $k$, introduce a nonnegative variable $\lambda(x,p,w)$ for every $x,p\in G_k^n$ and $w\in\{0,\ldots,n\}$. Write $\langle\lambda,f\rangle=\sum_{x,p,w}\lambda(x,p,w)f(x,p,w)$. Impose all of the following requirements.

- For each $x$, $\sum_{p,w}\lambda(x,p,w)=M_k(x)$.
- If $\Delta(x,p,w)>4h_k$, set $\lambda(x,p,w)=0$.
- Require $|\langle\lambda,C\rangle-c|\le2h_k$ and $|\langle\lambda,S\rangle-s|\le h_k$.
- For each $i$, use every $q=j/m$ with $1\le m\le k$ and $1\le j\le m$, every $1\le b\le k$, every $0\le d\le k$ and every $a\in G_d$. Require
  $$
  \langle\lambda,F_{i,q,b,d,a}\rangle
  \ \ge\ -(2^d+1+3b)h_k.
  $$

Depth zero has no deviation rows. Repeated representations of a rational price are harmless. Every fixed tuple occurs at all depths $k\ge\max\{m,b,d\}$. Each depth has finitely many variables and linear constraints. Its coefficients are evaluated at specified grid points, and the only inputs from $\mu$ are the cell masses. The variables need only satisfy their own depth’s system.

**Theorem.** Suppose $n\ge2$, $\mu$ has the countably supported and Lebesgue-absolutely-continuous decomposition above and an almost surely unique favorite, and the full-cube aggregate incentive compatibility condition holds. Fix a target $(c,s)$ in Region B. In the full-access pricing game with the efficient tie rule and mixed Bayesian Nash deviations, the target is exactly implementable if and only if the finite test is feasible at every depth. At this target, membership in the closure of attainable pairs is equivalent to exact implementation. When the tests pass, the intermediary can recommend prices privately and the firms can follow their recommendations in equilibrium.

## Proof

### Continuous inequalities from an equilibrium

Give the label set in $X$ the discrete topology. Call a probability law $\nu$ on $X$ admissible for the proof if its state marginal is $\mu$, if $\Delta=0$ almost surely, and if
$$
\int F_{i,q,b,d,a}\,d\nu\ge0
$$
for every tuple in the schedule. Its surplus coordinates are $\int C\,d\nu$ and $\int S\,d\nu$. The functions $\Delta$, $C$, $S$ and each $F_{i,q,b,d,a}$ are continuous on $X$. In particular, $R_i$ is continuous on each label slice, which suffices for continuity on $X$.

A measurable price kernel $K_i(z,\cdot)$, with message $z$, can be realized by a measurable function $g_i(z,u)$ of the message and a uniform draw $u$ on $P$. For example, take the infimum of rational $r\in P$ with $K_i(z,[0,r])\ge u$. The set contains $1$. Strict sublevel sets of the infimum are countable unions of measurable sets. Right continuity of the distribution function gives $\Pr(g_i(z,u)\le t)=K_i(z,[0,t])$ for each $t\in P$. The firms’ uniform draws are independent of the joint state and message law and of one another. This representation leaves the correlation in the messages unrestricted.

Take an equilibrium and let $\nu$ be the law of the state, the posted prices and the actual purchase label. Its marginal, utility-maximization and surplus requirements hold by construction. Fix a test tuple and fix $t\in P$. Firm $i$ can compute its prescribed price using its message and its own draw. It can switch to $q$ if $t<H_{d,a}(p_i)$ and retain its prescribed price otherwise. This is an admissible unilateral strategy for each fixed $t$. On the switching event, its deviation profit is at least $q\,\operatorname{clip}(b(T_i-q))$. The expression is zero when $T_i\le q$, and when $T_i>q$ the firm wins for sure and earns $q$. Off the switching event its profit is unchanged. The equilibrium inequality therefore gives
$$
0\le \int \mathbf1_{\{t<H_{d,a}(p_i)\}}\,\beta_{i,q,b}(v)\,d\nu(v).
$$
Integrating this inequality over uniform $t$ gives the required moment inequality by Fubini, since the event has length $H_{d,a}(p_i)$ and the integrand is bounded. This establishes the test for mixed strategies using only the deviating firm’s information.

### Rounding and existence of a limiting law

Take an admissible law with surplus $(c,s)$. Round each value and price down by $r_k$ and keep the label. The probabilities of the resulting grid points give the variables $\lambda$. Each coordinate changes by at most $h_k$. Thus each $u_j$ changes by at most $2h_k$, and any maximum of the same list of utilities changes by at most $2h_k$. The latter bound follows by bounding each entry by its original value plus $2h_k$ and then reversing the comparison. It applies both to $C$ and to the competing maximum in $T_i$. Consequently $\Delta$ at the rounded point is at most $4h_k$ almost surely and $T_i$ changes by at most $3h_k$. With the label fixed, $R_i$ and $S$ each change by at most $h_k$.

Write primes for rounded quantities. The hat has Lipschitz constant $2^d$, and clipping has Lipschitz constant $1$. Since $q\le1$,
$$
|\beta'-\beta|\le h_k+3bh_k,\qquad |H'-H|\le 2^d h_k.
$$
Here $|\beta|\le1$ because both its revenue terms are in $[0,1]$, and $0\le H'\le1$. Expanding the change in the product gives
$$
|H'\beta'-H\beta|
\le |H'-H|\,|\beta|+|H'|\,|\beta'-\beta|
\le (2^d+1+3b)h_k.
$$
Averaging these bounds under $\nu$ proves the surplus tolerances and all deviation rows. The state rows have the correct masses by construction.

Conversely, suppose there are feasible weights at every depth and choose one feasible vector at each $k$. The weights sum to one by the state rows. View them as grid probability laws $\rho_k$ on $X$. The space of probability laws on the compact metric space $X$ is weakly compact. Take an ultrafilter on the depths containing the cofinite sets and a weak limit $\nu$ along that ultrafilter. Existence follows from compactness by intersecting the closures of the sets of laws indexed by members of the ultrafilter. Those closures have the finite intersection property. Any point in their intersection is a limit along the ultrafilter, since a neighborhood whose inverse image is absent from the ultrafilter would have a closed complement indexed by a member.

For a continuous state test function, its integral under the state marginal of $\rho_k$ equals its integral at the rounded state under $\mu$. These integrals converge to the unrounded ones by uniform continuity. Hence $\nu$ has state marginal $\mu$. The nonnegative continuous function $\Delta$ has integral at most $4h_k$ under $\rho_k$. Its integral under $\nu$ is zero, so $\Delta=0$ almost surely. The continuous surplus moments converge to $(c,s)$ by their tolerances. For each fixed deviation tuple, the row is present at all sufficiently large depths and its error tends to zero, since $b$ and $d$ are fixed in that row. Continuity of the corresponding $F$ gives its exact inequality under $\nu$. This produces one admissible law satisfying all the inequalities and having the specified surplus.

### Localizing deviations to the firm’s own recommendation

Fix an admissible law, a firm $i$ and parameters $q,b$ from the schedule. Write $Z=p_i$ and $\beta=\beta_{i,q,b}$. We first show
$$
\int_{\{Z\in A\}}\beta\,d\nu\ge0
$$
for every Borel $A\subset P$. The hats at depth $d$ sum to one. Between adjacent nodes the two adjacent hats have weights summing to one, and at a node the hat centered there has weight one. For a nonempty closed $K\subset P$, sum the hats whose centers are within $h_d$ of $K$. The resulting function lies in $[0,1]$ and equals one on $K$. At a point outside $K$, it is eventually zero. Indeed, a nonzero retained hat places the point within $2h_d$ of $K$. The sum therefore converges pointwise to $\mathbf1_K$. For empty $K$ use the zero function. Each sum gives a nonnegative integral against $\beta\,d\nu$, by the admissible law’s moment inequalities. Dominated convergence proves the claim for $K$. For a Borel $A$, the law of $Z$ is inner regular. Given $\varepsilon>0$, take a compact $K\subset A$ with $\Pr(Z\in A\setminus K)<\varepsilon$. Since $|\beta|\le1$, the integral over $A$ is at least $-\varepsilon$. Letting $\varepsilon$ decrease to zero proves the claim.

As $b$ increases, $\operatorname{clip}(b(T_i-q))$ converges pointwise to $\mathbf1_{\{q<T_i\}}$. Dominated convergence gives, on every recommendation set $A$, the inequality
$$
\int_{\{Z\in A\}} q\,\mathbf1_{\{q<T_i\}}\,d\nu
\ \le\ \int_{\{Z\in A\}}R_i\,d\nu
$$
for each positive rational $q\le1$. The same inequality at zero follows from $R_i\ge0$.

Now let $f:P\to P$ be any Borel price deviation. Define
$$
f_k(z)=r_k\bigl(\max\{0,f(z)-h_k\}\bigr).
$$
This rule is Borel with finite range in $G_k$. On each set of recommendations where it takes a given value, apply the localized inequality at that value and sum over the finite range. This bounds the expected strict-sale payoff of $f_k$ by $\int R_i\,d\nu$. For any recommendation $z$, $f_k(z)$ converges to $f(z)$ with error less than $2h_k$, and $f_k(z)<f(z)$ whenever $f(z)>0$.

Fix an outcome and put $t=f(Z)$. When $0<t\le T_i$, every $f_k(Z)$ is strictly below $T_i$, so the strict-sale payoffs tend to $t$. When $t>T_i$, the approximating prices eventually exceed $T_i$, so the payoffs tend to zero. When $t=0$, all these revenues are zero. Dominated convergence proves the weak-threshold bound
$$
\int f(Z)\,\mathbf1_{\{f(Z)\le T_i\}}\,d\nu
\ \le\ \int R_i\,d\nu. \tag{1}
$$
In particular, an atom at $T_i=1$ contributes to the bound at price $1$ through strict sales at prices below $1$. Price zero always yields zero revenue. The left side of (1) bounds actual deviation profit because selling requires the offered price to be at most $T_i$, including when the outside option determines the threshold.

### Recovering the efficient rule and implementing the target

Apply (1) with $f(z)=z$. On $\{\Delta=0\}$, the label can equal $i$ only if $p_i\le T_i$. Thus $R_i\le p_i\mathbf1_{\{p_i\le T_i\}}$ almost surely. Equation (1) gives the reverse comparison of expectations. The nonnegative difference must vanish almost surely, and this holds simultaneously for the finitely many firms. In particular,
$$
p_i>0,\quad p_i\le T_i \quad\Longrightarrow\quad w=i
$$
almost surely. Hence at most one positive-price firm can maximize the buyer’s utility on this full-measure set.

If such a firm exists, its valuation is $C+p_i$. Each zero-price utility maximizer has value $C$, and the outside option has value zero. The efficient tie rule therefore chooses the positive-price firm, including when $C=0$. If there is no positive-price utility maximizer, every maximizing choice yields zero revenue. The actual rule gives buyer utility $C$ and preserves every firm’s revenue almost surely in both cases.

Take the $(\theta,p)$ marginal of $\nu$ as the joint state and message law and send $p_i$ to firm $i$. A conditional recommendation kernel given the state exists by standard Borel disintegration on the two cubes. When firms follow the recommendations, the preceding revenue comparison gives the two required surplus moments. Every Borel pure deviation is bounded by (1), whose right side is now the actual payoff from following the recommendation. For a measurable mixed deviation, represent its kernel by a function of the recommendation and a private uniform draw. At every fixed draw the section is a Borel pure deviation. Integrating the pure inequalities over the draw proves the mixed Bayesian Nash inequalities. This constructs an exact implementation.

### Closure at a Region B target

The admissible laws form a weakly compact set. The state-marginal restriction is closed under weak convergence, $\Delta=0$ almost surely is equivalent to the closed restriction $\int\Delta\,d\nu=0$, and each deviation inequality has a continuous moment. The surplus map is continuous, so the image of this compact set is compact in the surplus plane. Every equilibrium supplies a law in the set. If a target in Region B is a limit of equilibrium surplus pairs, it belongs to the compact image and the direct construction implements it. Exact implementation implies closure membership, including when closure is taken relative to Region B.

## Interpretation, boundaries and limits of the test

The intermediary uses information to shape what a firm expects about the buyer and the rival offers given its own recommended price. Localizing the deviation tests to that recommendation prevents a loss at one recommendation from offsetting a profitable deviation at another. The purchase label makes rounding and the limit continuous, while the ability to undercut supplies the revenue restriction that makes the efficient choice valid in the resulting equilibrium.

At $c=0$, nonnegativity forces $C=0$ almost surely. The competing maximum is then zero for every firm and $T_i=\theta_i$. Applying (1) at each constant price gives $\int R_i\,d\nu\ge\sup_{p\in P}p\,\mu\{\theta_i\ge p\}$, hence $s\ge U$. Together with $s\le W$, this would place the pair on the excluded vertical segment between $(0,U)$ and $(0,W)$. This recovers the zero-consumer-surplus restriction discussed by Elliott and coauthors. The line $c+s=W$ within the benchmark inequalities belongs to the excluded segment from $(0,W)$ to $(W-L,L)$. At any remaining boundary target in B, including on $s=L$ when that target lies in B, the tests retain their weak inequalities and the same proof applies. [Elliott, Galeotti, Koh and Li, §4.4](https://academic.oup.com/restud/advance-article/doi/10.1093/restud/rdag067/8709777)

A target that fails has an infeasible system at some finite depth. With the exact right-hand sides, that failure has a finite linear infeasibility certificate by Farkas’s lemma. Feasibility through a chosen depth leaves later requirements open. The characterization supplies neither a terminating positive test nor a uniform depth bound.

### A worked example on the lower boundary

This calculation illustrates the criterion in a two-firm market. The Lean theorem checks the general criterion. The arithmetic in this example is separate.

Give equal probability to the six states consisting of
$$
(1,1/2),\qquad (1/2,0),\qquad (1/4,0)
$$
and their coordinate reversals. These states have unique favorites. For either firm, at $0\le q\le 1/2$ the first two states favoring the firm contribute $(3/2-2q)/6$ to the left side of aggregate incentive compatibility, already at least the right side $q/6$. Above $1/2$ the right side vanishes.

Send constant messages and let both firms charge $1/2$. Holding the rival's price at $1/2$, each firm faces the six deviation thresholds
$$
1,\quad 1/2,\quad 1/4,\quad 0,\quad 0,\quad 0.
$$
The first threshold is $1$ because the rival's offer gives zero utility in the state where the firm is valued at $1$. Even granting every weak win, the highest possible profits in the price intervals $(0,1/4]$, $(1/4,1/2]$ and $(1/2,1]$ are bounded by $1/8$, $1/6$ and $1/6$, respectively. At $1/2$ the firm sells in its first two favorite states, including a tie with the outside option resolved in favor of buying. It earns $1/6$. No pure deviation improves on that payoff, so no mixture can improve on it either.

The buyer gains $1/2$ in two states and zero in the others. Thus $(c,s)=(1/6,1/3)$. The average favorite value is $W=7/12$. For each firm the positive value differences are $1/2,1/2,1/4$, giving security revenue $1/6$. The positive own values are $1,1/2,1/2,1/4$, giving monopoly revenue $1/4$. Hence $L=1/3$ and $U=1/2$. Since both $W$ and $U$ exceed $L$, the excluded hull meets $s=L$ only at $(W-L,L)=(1/4,1/3)$. The implemented pair lies in Region B, so this market passes every test at that pair.

## Lean correspondence and correction history

In namespace `FE229`, the headline statement is `FE229.resolution`, with qualifications `FE229.lawDecomposition`, `FE229.uniqueFavorite`, `FE229.aggregateIC` and `FE229.RegionB`. The programs and intermediate laws are `FE229.FiniteTest` and `FE229.Lifted`. Within the same namespace, the private source declarations `lifted_finite` and `finite_lifted` give the two grid arguments. `bne_test` gives the weighted necessity inequality. `hat_localization`, `strict_to_weak` and `lifted_envelope` recover (1), and `efficient_profit_eq` and `direct_BNE` justify the efficient rule and mixed obedience. `attainable_closed` supplies the closure step used at the qualified target.

Correction history. Initial version.

[Prior work](review/prior.md)
