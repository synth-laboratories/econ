# Approximate pure equilibria in weighted congestion games

**Previous solution · 30 October 2026 · [SOMEBODYJUN/co-work-anl · A Linear Nonexistence Bound for Approximate Pure Nash Equilibria in Weighted Congestion Games](https://github.com/SOMEBODYJUN/co-work-anl/blob/057468b3fbfe99cd6ed32cfa099734a9ab3a4055/archives/weighted-congestion/papers/linear-article-assets/linear_threshold_article.tex)**

The earlier draft gives the same Θ(d) result and a stronger asymptotic lower bound of d/10 for d ≥ 2²⁰. Its Git history traces the construction to October 16. The manuscript omits author names. Its proof and peer-review status have not been independently verified here. See the [October 16 construction](https://github.com/SOMEBODYJUN/co-work-anl/blob/6fea2ee6b5117033eb3b522853f18a31cf396c6f/research/current/weighted_congestion/linear_degree_allstate_lower_bound.md). Dates refer to Git records.

## 1. The economic question and the result

Consider an economy in which finitely many agents compete for congestible resources. Each agent has a fixed demand and must allocate that demand by choosing a single feasible bundle of resources. The cost of using a resource depends on the total demand placed upon it. Agents internalize the latency they experience, while their choices also affect the costs experienced by other users.

When demands differ across agents, the existence of a pure Nash equilibrium becomes problematic. A natural question is how much multiplicative slack in individual optimality suffices to restore a universal existence guarantee.

The answer grows linearly with the maximum degree of the latency polynomials.

**Theorem.** Let $\alpha^*(d)$ denote the least real number $\alpha\geq 1$ such that every finite weighted atomic congestion game with nonnegative-coefficient polynomial latencies of degree at most $d$ admits an $\alpha$-approximate pure Nash equilibrium. Then $\alpha^*(d)$ exists for every nonnegative integer $d$, and
$$
\boxed{\frac{d}{128}<\alpha^*(d)\leq d+1
\qquad\text{for every }d\geq16.}
$$
Consequently,
$$
\boxed{\alpha^*(d)=\Theta(d).}
$$

The upper bound follows from minimizing an aggregate cost function whose marginal changes approximate individual incentives. The lower bound requires a family of games in which the incentives of many differently weighted players impose mutually incompatible restrictions on every candidate equilibrium.

The formal declaration `resolution` states attainment at every degree and eventual two-sided linear bounds with existentially quantified positive constants. Its proof uses the constants $1/128$ and $2$, with threshold $16$. The sharper displayed inequalities follow from `FE222.leastFactor_linear_lower` and `FE222.leastFactor_upper`. Attainment is established by `FE222.leastFactor_isLeast`.

## 2. Economic primitives and equilibrium

Let $I$ and $E$ be finite nonempty sets of players and resources. Player $i\in I$ has weight $w_i>0$ and a nonempty strategy family
$$
S_i\subseteq 2^E.
$$
A pure strategy specifies the entire bundle of resources used by that player. The empty bundle is admissible whenever it belongs to the player's strategy family.

Each resource $e$ has latency
$$
\ell_e(x)=\sum_{k=0}^{d}a_{ek}x^k,
\qquad a_{ek}\geq0.
$$

At a feasible profile $s\in\prod_i S_i$, the load on resource $e$ is
$$
x_e(s)=\sum_{i:e\in s_i}w_i.
$$
Player $i$'s cost is
$$
C_i(s)=\sum_{e\in s_i}\ell_e(x_e(s)).
$$

Weights determine congestion. Every user of a given resource experiences the same latency, regardless of individual weight. Multiplication of each player's entire cost by that player's positive weight would preserve the unilateral incentive inequalities, although the formal model uses the unweighted latency sum above.

For $\alpha\geq1$, a feasible profile is an **$\alpha$-approximate pure Nash equilibrium** if
$$
C_i(s)\leq\alpha C_i(t_i,s_{-i})
\qquad
\forall i\in I,\quad\forall t_i\in S_i.
\tag{1}
$$

Thus no player can reduce her cost by a factor strictly exceeding $\alpha$. The inequality formulation also handles zero costs. In particular, a player with an available zero-cost deviation must incur zero equilibrium cost.

The quantifier order is essential. Every game must admit one profile satisfying all the deviation inequalities simultaneously. That profile may depend on the game, while the approximation guarantee may depend only on $d$.

Write
$$
\mathcal U_d=
\{\alpha\geq1\mid\text{every admissible game admits such a profile}\}.
$$
Initially define $\alpha^*(d)=\inf\mathcal U_d$. We will establish that this infimum is attained.

These primitives correspond to `FE222.Game`, `latency`, `Game.Feasible`, `Game.load`, `Game.toll`, `Game.cost`, `Game.IsApprox`, `Universal`, and `leastFactor`.

## 3. The upper bound through aggregate cost

Define the resource energy
$$
F_e(x)=x\ell_e(x)
      =\sum_{k=0}^{d}a_{ek}x^{k+1}
$$
and the aggregate function
$$
\Phi(s)=\sum_{e\in E}F_e(x_e(s)).
\tag{2}
$$
Rearranging finite sums gives
$$
\Phi(s)=\sum_{i\in I}w_iC_i(s).
$$

Economically, this is total latency weighted by demand. A player's private cost omits the congestion externality imposed on other users. The crucial observation is that the polynomial degree bounds the discrepancy between the player's weighted private cost and the corresponding change in aggregate cost.

### 3.1 Marginal inequalities

For $x,w\geq0$ and every integer $k\geq0$,
$$
w(x+w)^k
\leq (x+w)^{k+1}-x^{k+1}
\leq (k+1)w(x+w)^k.
\tag{3}
$$

The proof proceeds by induction. The case $k=0$ is immediate. For the induction step, use
$$
\begin{aligned}
(x+w)^{k+2}-x^{k+2}
={}&w(x+w)^{k+1}\\
&+x\big((x+w)^{k+1}-x^{k+1}\big).
\end{aligned}
$$
The second term is nonnegative, proving the lower bound. Applying the preceding upper bound and $x\leq x+w$ proves the new upper bound.

Multiply (3) by $a_{ek}\geq0$, sum over $k$, and use $k+1\leq d+1$. We obtain
$$
w\ell_e(x+w)
\leq F_e(x+w)-F_e(x)
\leq(d+1)w\ell_e(x+w).
\tag{4}
$$

In particular, the marginal aggregate cost of admitting an additional user is bounded above by $d+1$ times that user's weighted latency.

The relevant declarations are `energy`, `power_marginal`, and `polynomial_marginal`.

### 3.2 From resource changes to unilateral incentives

Fix a player $i$ and a feasible deviation producing profile $s'=(t_i,s_{-i})$. For each resource, hold fixed the load generated by all other players.

There are four possibilities.

- On a newly entered resource, the upper bound in (4) applies.
- On an abandoned resource, the lower bound in (4) implies an aggregate cost reduction of at least the player's former weighted latency.
- On a retained resource, the load and the player's latency are unchanged. The aggregate cost change is zero, which is bounded above by $d$ times the player's nonnegative weighted latency.
- On a resource used under neither strategy, both contributions vanish.

Summing the resulting inequalities yields
$$
\Phi(s')-\Phi(s)
\leq w_i\big((d+1)C_i(s')-C_i(s)\big).
\tag{5}
$$

Since the feasible profile space is finite and nonempty, choose a global minimizer $s^*$ of $\Phi$. Every feasible unilateral deviation then satisfies
$$
\begin{aligned}
0
&\leq\Phi(t_i,s^*_{-i})-\Phi(s^*)\\
&\leq w_i\big((d+1)C_i(t_i,s^*_{-i})-C_i(s^*)\big).
\end{aligned}
$$
Strict positivity of $w_i$ gives
$$
C_i(s^*)\leq(d+1)C_i(t_i,s^*_{-i}).
$$

This proves
$$
d+1\in\mathcal U_d.
\tag{6}
$$

The argument never divides by an individual cost or resource load. Consequently, it applies without additional positivity assumptions on latency.

It also establishes that every global minimizer of demand-weighted total latency is a $(d+1)$-approximate pure Nash equilibrium.

The formal bridge is developed in `Game.rest`, `Game.load_split`, `Game.load_update`, `Game.resource_change`, `Game.approx_of_min`, `Game.exists_approx`, and `universal_upper`.

### 3.3 Example — why the minimizer need only be approximately stable

Consider two players of weights $2$ and $1$, each choosing between a resource with latency $x^2$ and a resource with constant latency $10$.

| Weight-2 player's choice | Weight-1 player's choice | Individual costs | $\Phi$ |
|---|---|---:|---:|
| Quadratic | Quadratic | $(9,9)$ | 27 |
| Quadratic | Constant | $(4,10)$ | 18 |
| Constant | Quadratic | $(10,1)$ | 21 |
| Constant | Constant | $(10,10)$ | 30 |

At the aggregate minimizer, the smaller player can reduce her cost from $10$ to $9$ by joining the quadratic resource. Her entry increases the larger player's latency from $4$ to $9$.

The aggregate minimizer therefore fails exact individual optimality, while satisfying the degree-based approximation guarantee. This example illustrates the externality behind the upper-bound proof. It does not establish the asymptotic lower bound.

## 4. Why the least universal factor exists

For a fixed game and an arbitrary profile $s\in(2^E)^I$, define
$$
K_s=\{\alpha\in\mathbb R\mid
s\text{ is feasible and satisfies (1)}\}.
$$

An infeasible profile gives the empty set. For a feasible profile, every individual deviation imposes a closed inequality in $\alpha$. Indeed, the set
$$
\{\alpha\in\mathbb R\mid
C_i(s)\leq\alpha C_i(t_i,s_{-i})\}
$$
is closed by continuity. Their intersection $K_s$ is therefore closed.

The real parameters for which that game admits a feasible profile satisfying all the deviation inequalities form the finite union
$$
\bigcup_s K_s,
$$
which is closed. Intersecting these closed sets over all admissible games and imposing $\alpha\geq1$ establishes that $\mathcal U_d$ is closed.

By (6), it is nonempty. It is bounded below by $1$. Its infimum therefore belongs to it, proving
$$
\alpha^*(d)=\min\mathcal U_d.
$$

This attainment argument matters for the strict lower bound. Excluding every universal factor at or below a threshold excludes the least factor itself from that interval.

The corresponding declarations are `universal_closed`, `leastFactor_isLeast`, and `leastFactor_upper`.

## 5. The lower bound and its economic architecture

Fix $d\geq16$ and suppose, toward a contradiction, that a universal factor $\alpha\geq1$ satisfies
$$
128\alpha\leq d.
\tag{7}
$$

The construction uses binary decisions. One distinguished player, called the **root**, has weight $1$. There are
$$
N=d^d
$$
chains, each consisting of $d$ rows containing $d$ players apiece. Thus the game has $1+d^{d+2}$ players.

Number rows from $t=0$ at the terminal end to $t=d-1$ immediately below the root. Write
$$
v_{t,r,j}
$$
for the player at level $t$, in chain $r$, and at position $j$, where
$$
0\leq t<d,\qquad
0\leq r<N,\qquad
0\leq j<d.
$$
All these players are distinct.

Extend the notation by setting
$$
v_{d,r,j}=\mathrm{root}
\qquad\text{for every }r,j.
$$

Parent position $k$ of row $(t,r)$ is occupied by $v_{t+1,r,k}$. Thus each row has $d$ parent positions. For $t<d-1$, these positions belong to distinct players in the next higher row. For $t=d-1$, all $d$ positions belong to the same root.

Every player at level $t<d$ has weight
$$
W_t=(2d)^{-(d-t)}.
$$
Writing $W_d=1$ for the root's weight, we have
$$
W_{t+1}=2dW_t.
$$
Each designated parent therefore weighs $2d$ times as much as one member of the row.

Each player chooses a bit in $\{0,1\}$. Let $c$ denote the root's chosen bit.

The construction creates three interacting incentives under condition (7).

1. Whenever a terminal row contains members choosing $c$, at least one such member has a unilateral deviation violating approximate optimality.
2. If an entire row chooses $1-c$, then any occurrence of $c$ in the row immediately above it similarly yields a member of that higher row with a deviation violating approximate optimality.
3. Once every row immediately below the root chooses $1-c$, the root itself has a deviation violating approximate optimality.

The first two implications require selecting a particular player. A member who agrees with the root may individually prefer to stay because switching can create substantial congestion on resources shared with other members of her row.

Carefully ordered pair resources ensure that a suitable deviator exists whenever a row violates the required restriction.

The construction is described by `Lower.ChainId`, `Person`, `vertex`, `vertex_top`, `playerWeight`, `weight_step`, `rowScale`, and `totalCost`. In the remainder of the lower-bound discussion, declaration names are relative to `FE222.Lower`.

## 6. Realizing binary incentives with congestion resources

A binary description alone would be insufficient. Arbitrary profile-dependent charges need not arise from congestion games.

For a finite nonempty player set $I$, call an incidence rule any function
$$
r:I\times\{0,1\}\longrightarrow\{0,1\}.
$$
Associate with it a resource having latency $a_rx^d$, where $a_r\geq0$. Player $i$ uses this resource under bit $b$ precisely when $r(i,b)=1$.

At a binary profile $s$, the resource's load is
$$
L_r(s)=\sum_{i:r(i,s_i)=1}w_i.
$$
A system of charges $P_i(s)$ is realizable if there are fixed nonnegative coefficients satisfying
$$
P_i(s)=\sum_r a_r r(i,s_i)L_r(s)^d
\qquad\text{for every }s,i.
\tag{8}
$$

This is the definition `Built`, using `Rule`, `flow`, and `raw`. Realizability is preserved under finite sums and nonnegative scaling. Resources with identical incidence rules can be combined by adding their coefficients.

The indispensable implication is `Built.equilibrium`. Given (8), define the two available bundles of each player by
$$
B_i(b)=\{r\mid r(i,b)=1\}.
$$
The resource set consists of all incidence rules on $I$. It is finite and nonempty, and rules that are unnecessary for the construction may receive coefficient zero.

Universality produces an approximate equilibrium in this ordinary congestion game. Choose a representing bit for each equilibrium bundle. Replacing one player's bit replaces exactly that player's bundle, so the resulting binary profile satisfies
$$
P_i(s)\leq\alpha P_i(s[i\leftarrow b])
\qquad\forall i,b,
\tag{9}
$$
where $s[i\leftarrow b]$ denotes the profile obtained by replacing only player $i$'s bit with $b$.

The argument requires no injectivity assumption on the action maps. Here the full encoding includes rules distinguishing the two bits even when their coefficients vanish.

Thus a contradiction to (9) for realizable charges establishes a genuine congestion-game lower bound. All resource coefficients are fixed before any candidate profile or deviation is examined.

## 7. The resources associated with one row

Write
$$
q=\frac34,\qquad \varepsilon_n=q^n.
$$
For positions $j=0,\ldots,d-1$, define two opposite rankings,
$$
\rho_0(j)=j,\qquad \rho_1(j)=d-1-j,
$$
and position coefficients
$$
g_j=q^j+q^{d-1-j},
\qquad M=\sum_{j=0}^{d-1}g_j.
$$
The geometric series gives
$$
0<M\leq8,\qquad g_j\geq q^d.
\tag{10}
$$
Indeed, each of the two geometric sums contributing to $M$ is at most $4$.

A row at level $t$ has incoming scale
$$
A_t=\left(\frac d4\right)^{d-t-1}.
$$
The first row immediately below the root has scale $1$, and moving one row toward the terminal end multiplies the scale by $d/4$. In particular,
$$
A_t=A_{t+1}\frac d4
\qquad(0\leq t<d-1).
$$

For a row of scale $A$, define
$$
S_j=A\frac d4g_j.
\tag{11}
$$
This will be the relevant cost scale for player $j$ arising from the next lower row or the terminal resources.

### 7.1 Resources shared with parents

Fix row $(t,r)$, and abbreviate $A=A_t$ and $W=W_t$. Its members weigh $W$, and each designated parent weighs $2dW$.

For every parent position $k$, introduce two resources indexed by bits $b$, with latency
$$
Ag_k\left(\frac{x}{3dW}\right)^d.
$$

The designated parent $v_{t+1,r,k}$ uses the resource indexed by its own bit. Every member of row $(t,r)$ uses the resource indexed by the complement of her own bit. No other players use these resources.

For a row profile $v=(v_0,\ldots,v_{d-1})$ of bits, write
$$
n_b(v)=|\{j\mid v_j\neq b\}|,
\qquad
H(a)=\left(\frac{2d+a}{3d}\right)^d.
$$
A parent choosing $b$ consequently pays
$$
Ag_kH(n_b(v)).
\tag{12}
$$

If every row member opposes that parent, the resource is fully loaded and the parent pays $Ag_k$. If every member agrees with the parent, the parent is alone and pays $Ag_k(2/3)^d$.

A row member uses one resource for every parent position. If the parent in position $k$ chooses bit $p_k$, the member's charge from that position is
$$
Ag_k
\left(
\frac{2d\,\mathbf 1_{\{p_k=1-v_j\}}+n_{1-v_j}(v)}
{3d}
\right)^d.
$$

The member's total cost on these resources is therefore bounded above by
$$
8A H(n_{1-v_j}(v)),
\tag{13}
$$
because each parent contributes at most $2dW$ and $M\leq8$.

When the row is immediately below the root, all parent positions have the same designated player. The root incurs the sum of their charges. In particular, a fully loaded first row contributes
$$
\sum_{k=0}^{d-1}g_k=M
$$
to the root's cost because the first-row scale is one.

The relevant declarations include `curve`, `listPrice`, `parentCost`, `memberCost`, `member_bounds`, `parent_full`, `parent_alone`, `built_row`, and `distribute_root`.

### 7.2 Ordered pair resources

For each pair $j<k$ in the row, introduce a resource with latency
$$
dA\left(\frac{x}{2W}\right)^d.
$$

Player $j$ uses it when choosing $0$, and player $k$ uses it when choosing $1$. Consequently, the pair generates the following charges.

| Bits $(v_j,v_k)$ | Charge to $j$ | Charge to $k$ |
|---|---:|---:|
| $(0,0)$ | $dA2^{-d}$ | $0$ |
| $(0,1)$ | $dA$ | $dA$ |
| $(1,0)$ | $0$ | $0$ |
| $(1,1)$ | $0$ | $dA2^{-d}$ |

Let $F_j(v)$ be player $j$'s total pair-resource cost, defined by `duel` and `fight`.

Equivalently,
$$
F_j(v)=
\sum_{\substack{k\\\rho_{v_j}(j)<\rho_{v_j}(k)}}
\begin{cases}
dA2^{-d},&v_k=v_j,\\
dA,&v_k\neq v_j.
\end{cases}
$$

The ranking $\rho_b$ identifies the positions with which a player choosing $b$ potentially shares these resources. Reversing the bit reverses the ranking. This property permits selection of a player whose pair costs become exponentially small after switching.

The resource implementation is proved in `built_pairBill_lt`, `built_pairBill`, `built_fight`, and `built_row`. The formal construction sums over both orders of each pair and multiplies by $1/2$, thereby counting each pair once.

### 7.3 Accounting for each player's total cost

A non-root player participates in the resources of her own row as a member. She also participates either as a parent of the next lower row or as a terminal player on a resource shared with the root.

The complete accounting is as follows.

| Player type | Cost components |
|---|---|
| Terminal member, $t=0$ | Incoming parent resources, pair resources within her row, one terminal link |
| Internal member, $1\leq t<d$ | Incoming parent resources, pair resources within her row, one parent resource for the next lower row |
| Root | Parent resources for every first row across all chains, terminal links across all positions |

For a row member, call the charge from the next lower row or the terminal link her **outside cost**. Her total cost is the sum of this outside cost, her incoming parent-resource cost, and her pair-resource cost.

The formal definition `memberCost` combines the last two components. The identities `total_leaf`, `total_internal`, and `total_root` establish the complete accounting at every profile, including profiles obtained by unilateral deviations.

## 8. The local forcing argument

The central lemma concerns a fixed row at a fixed candidate equilibrium. Let $A>0$ be its scale, let $v$ be its bit profile, and fix a bit $c$.

For each member $j$, let $v^{(j)}$ denote the row profile obtained by assigning bit $1-c$ to $j$ while leaving all other members unchanged. The corresponding deviation in the complete game changes only that player's bit.

**Local forcing lemma.** Suppose $d\geq16$, $\alpha\geq1$, and $128\alpha\leq d$. For every position $j$ with $v_j=c$, suppose that

- its current outside cost is at least $S_j$, and
- its outside cost following its own unilateral switch to $1-c$ is at most $\varepsilon_dS_j$.

If the profile satisfies approximate optimality for every member of the row, then
$$
v_j=1-c\qquad\text{for every }j.
$$

Uniform outside-cost bounds ensure that they apply to the minimum-rank member selected in the proof. Bounds for an arbitrary member choosing $c$ would not suffice.

The numerical argument is formalized in `force_list`. The declaration `force_row` applies it to actual unilateral updates of the complete player profile.

### 8.1 Quantitative estimates

For $d\geq16$,
$$
d q^d\leq1,
\qquad
d^2 2^{-d}\leq q^d.
\tag{14}
$$

To verify the first inequality, observe that
$$
16\left(\frac34\right)^{16}<1
$$
and that the successive ratio is
$$
\frac{(d+1)q^{d+1}}{dq^d}
=\frac{d+1}{d}\frac34<1
\qquad(d\geq16).
$$

For the second inequality, divide by $q^d>0$ to obtain the equivalent bound
$$
d^2\left(\frac23\right)^d\leq1.
$$
At $d=16$,
$$
16^2\left(\frac23\right)^{16}<1,
$$
and the successive ratio is
$$
\frac{(d+1)^2(2/3)^{d+1}}{d^2(2/3)^d}
=\left(\frac{d+1}{d}\right)^2\frac23<1
\qquad(d\geq16).
$$

Both inequalities therefore follow by induction.

Together with (7), the first bound in (14) gives
$$
\alpha\varepsilon_d
\leq\frac{d q^d}{128}
\leq\frac1{128}
\leq\frac14.
\tag{15}
$$

We also need a bound on the congestion curve. For $0\leq a<d$, set $x=2d+a$. Bernoulli's inequality gives
$$
\left(1+\frac1x\right)^d\geq1+\frac dx.
$$
Consequently,
$$
\frac{H(a)}{H(a+1)}
=\left(1+\frac1x\right)^{-d}
\leq\frac{x}{x+d}
\leq\frac34,
$$
where the final inequality uses $x\leq3d$.

Since $H(d)=1$, iteration yields
$$
H(a)\leq q^{d-a}
\qquad(0\leq a\leq d).
\tag{16}
$$
In particular, the identity
$$
\rho_c(j)+1+\rho_{1-c}(j)=d
$$
implies
$$
H(\rho_c(j)+1)
\leq q^{\rho_{1-c}(j)}
\leq g_j.
\tag{17}
$$

These estimates correspond to `small`, `alpha_eps`, `bernoulli_scaled`, `curve_step`, `curve_tail`, and `curve_rank`.

### 8.2 Selecting a profitable deviator

Suppose some member chooses $c$. Select $j$ with smallest $\rho_c(j)$ among all such members. Let
$$
v'=v^{(j)}.
$$

Every potential pair partner of $j$ after switching occurs earlier in the original ranking. Indeed,
$$
\rho_{1-c}(j)<\rho_{1-c}(k)
\quad\Longleftrightarrow\quad
\rho_c(k)<\rho_c(j).
$$

By minimality of $j$, all these earlier players already choose $1-c$. Consequently, every pair resource used by $j$ after switching has only one user. From (14) and (10),
$$
F_j(v')
\leq d^2A2^{-d}
\leq Aq^d
\leq Ag_j.
\tag{18}
$$

This is `fight_after`.

Next, we must control congestion on the resources shared with parents. Put
$$
z=H(n_c(v')).
$$
After switching, player $j$ chooses $1-c$, so (13) bounds her incoming parent-resource cost by $8Az$.

There are two cases.

**Case 1. Some player later than $j$ in the $c$-ranking already chooses $1-c$.**

Player $j$ currently shares a pair resource with that player, implying
$$
F_j(v)\geq dA.
$$
Since $n_c(v')\leq d$ and $H(d)=1$, we have $z\leq1$. Hence
$$
dAz\leq F_j(v).
$$

**Case 2. Every later player chooses $c$.**

After the switch, only player $j$ and players earlier in the original ranking can oppose $c$. There are at most $\rho_c(j)+1$ such positions. Monotonicity of $H$ and (17) give
$$
z\leq H(\rho_c(j)+1)\leq g_j.
$$
Therefore,
$$
dAz\leq dAg_j.
$$

Combining the cases gives
$$
dAz\leq dAg_j+F_j(v).
\tag{19}
$$

This is `curve_guard`, with the counting argument supplied by `count_after`.

The economic role of the pair resources is now apparent. A switch that could create substantial incoming congestion is accompanied by a sufficiently large current pair cost. Otherwise, the player's position directly bounds her new incoming cost.

### 8.3 Contradicting approximate optimality

Let $O_j$ and $D_j$ denote the selected player's current and deviating total costs.

The assumed outside-cost bounds, nonnegativity of the incoming parent-resource cost, and (13) imply
$$
O_j\geq S_j+F_j(v),
\tag{20}
$$
and
$$
D_j\leq\varepsilon_dS_j+8Az+F_j(v').
\tag{21}
$$

Each term on the right of (21) can be controlled separately.

By (15),
$$
\alpha\varepsilon_dS_j\leq S_j/4.
$$

By (18), (7), and (11),
$$
\alpha F_j(v')
\leq\alpha Ag_j
\leq\frac{dAg_j}{16}
=\frac{S_j}{4}.
$$

Finally, (7) and (19) give
$$
\begin{aligned}
8\alpha Az
&\leq\frac{dAz}{16}\\
&\leq\frac{dAg_j}{16}+\frac{F_j(v)}{16}\\
&\leq S_j/4+F_j(v).
\end{aligned}
$$

Adding these inequalities produces
$$
\alpha D_j
\leq\frac34S_j+F_j(v)
<S_j+F_j(v)
\leq O_j,
$$
where strictness follows from $S_j>0$.

This contradicts approximate optimality for the selected player. Every member must therefore choose $1-c$.

The argument proves that a row containing any members choosing $c$ admits at least one violating deviation under the stated outside-cost assumptions. Other members choosing $c$ may have no incentive to switch. The minimum-rank selection is what guarantees the required deviation.

## 9. Closing the chains and forcing every row

### 9.1 Terminal resources

At the terminal end, connect the root to all terminal players across chains having the same position $j$. For each position introduce two resources, indexed by bits, with latency
$$
B_jx^d,
\qquad
B_j=\left(\frac d4\right)^dg_j.
$$

Both the root and the terminal players $v_{0,r,j}$, over all chains $r$, use the resource indexed by their own bit.

The total terminal weight in position $j$ is
$$
d^d(2d)^{-d}=2^{-d}\leq\frac12.
\tag{22}
$$

Fix a purported approximate equilibrium $s$, and let $c=s_{\mathrm{root}}$.

For every terminal player choosing $c$, her terminal resource carries the root's unit weight. She therefore faces load at least one and pays at least $B_j$ on that resource.

Following her own unilateral switch to $1-c$, the root remains on its original resource. The load on the alternative terminal resource is at most $1/2$, including the deviating player's weight. Her new terminal charge is consequently at most
$$
B_j\left(\frac12\right)^d
\leq\varepsilon_d B_j.
$$

Since the incoming scale of the terminal row is
$$
A_0=\left(\frac d4\right)^{d-1},
$$
we have
$$
B_j=A_0\frac d4g_j=S_j.
$$

The outside-cost assumptions of the local forcing lemma therefore hold for every terminal member currently choosing $c$. Applying the lemma to each terminal row establishes
$$
s_{v_{0,r,j}}=1-c
\qquad\forall r,j.
$$

Every terminal player must oppose the root in the purported approximate equilibrium.

### 9.2 Propagation toward the root

Suppose every member of row $(t,r)$ chooses $1-c$, where $t+1<d$. Consider its parent row $(t+1,r)$, whose incoming scale is
$$
A=A_{t+1}.
$$

For every player $v_{t+1,r,j}$ choosing $c$, all members of the lower row oppose her. By (12), her outgoing parent resource is fully loaded, and her charge on that resource is
$$
A_tg_j
=A_{t+1}\frac d4g_j
=S_j.
$$

Following her unilateral switch to $1-c$, the lower row remains unchanged. All its members now agree with her, leaving her alone on the alternative parent resource. Her outgoing charge becomes
$$
A_tg_j\left(\frac23\right)^d
\leq\varepsilon_dS_j.
$$

These are precisely the outside-cost bounds required by the local forcing lemma. Hence every member of row $(t+1,r)$ must also choose $1-c$.

Induction establishes
$$
s_{v_{t,r,j}}=1-c
\qquad
\forall t<d,\quad\forall r,j.
$$

Importantly, this induction concerns **one fixed purported equilibrium**. No player actually moves during the induction. Each hypothetical unilateral deviation supplies a necessary restriction on the original profile.

Realizability of the complete game is established by `built_level`, `built_links`, and `built_total`. The exact cost identities `total_leaf`, `total_internal`, and `total_root` ensure that all relevant charges have been included at every profile, including deviating profiles.

The induction uses `leaf_weight_sum`, `terminal_bounds`, `force_terminal`, `force_from_next`, and `force_chain`.

## 10. The root contradiction

Every member of every first row now chooses $1-c$. All the root's first-row resources are therefore fully loaded.

Define
$$
R=d^dM>0.
$$

Because the first-row scale equals one, the root pays $g_k$ for each parent position $k$ of each chain. Summing across all positions and chains gives a first-row cost of exactly
$$
\sum_{r=0}^{d^d-1}\sum_{k=0}^{d-1}g_k
=d^dM=R.
$$

The root's terminal costs are nonnegative, so its current total cost satisfies
$$
C_{\mathrm{root}}(s)\geq R.
\tag{23}
$$

Let the root alone switch to $1-c$, producing profile $s'$. All first-row members now agree with the root, leaving it alone on its newly selected first-row resources. Its first-row cost falls to
$$
R\left(\frac23\right)^d
\leq R\varepsilon_d.
$$

On each terminal resource used by the root, the total load is at most
$$
1+2^{-d}\leq2,
$$
using (22) and the root's unit weight. Thus the root's entire terminal cost after switching is bounded by
$$
\begin{aligned}
\sum_{j=0}^{d-1}B_j2^d
&=\left(\frac d4\right)^dM2^d\\
&=d^dM2^{-d}\\
&\leq R\varepsilon_d.
\end{aligned}
$$

The switched root cost consequently satisfies
$$
C_{\mathrm{root}}(s')\leq2R\varepsilon_d.
$$

Approximate stability and (15) would imply
$$
\begin{aligned}
R
&\leq C_{\mathrm{root}}(s)\\
&\leq\alpha C_{\mathrm{root}}(s')\\
&\leq2\alpha R\varepsilon_d\\
&\leq R/2,
\end{aligned}
$$
an impossibility because $R>0$.

This explains the choice of $d^d$ chains. Their multiplicity makes the root's aggregate first-row exposure sufficiently large, while the rapidly declining player weights keep aggregate terminal demand small.

The construction is a finite weighted congestion game with positive weights, binary strategy choices, and latencies of the form $a_e x^d$ with $a_e\ge 0$. Under (7), it cannot admit an $\alpha$-approximate pure Nash equilibrium. This contradicts universality.

The final contradiction is formalized by `first_full`, `first_alone`, `root_terminal`, `root_clash`, and `impossible`.

## 11. Conclusion, scope, and attribution

### 11.1 The asymptotic order

For $d\geq16$, `Lower.impossible` excludes universality whenever $128\alpha\leq d$. Applying this exclusion to the attained least factor gives
$$
\frac d{128}<\alpha^*(d).
$$

For $16\leq d<128$, this inequality already follows from $\alpha^*(d)\geq1$. The substantive construction excludes a nonempty range of admissible approximation factors beginning at $d=128$.

Combining the bounds,
$$
\frac1{128}d
\leq\alpha^*(d)
\leq d+1
\leq2d
\qquad(d\geq16),
$$
which proves the claimed asymptotic order with precisely the constants used in the proof of `resolution`.

Hence
$$
\boxed{\alpha^*(d)=\Theta(d).}
$$

The result concerns worst-case existence over unrestricted finite game sizes and arbitrary positive real weights. The lower-bound family uses extremely large populations and weight ratios, even though its resources require only degree-$d$ monomials.

### 11.2 A supplementary observation about bounded populations

The unrestricted population size plays an important role in the result. An elementary additional argument gives a degree-independent approximation guarantee when the number of players is bounded.

This observation is separate from the supplied Lean formalization.

Suppose a game has at most $n$ players, where $n\geq1$. Let
$$
m_e(s)=|\{i\mid e\in s_i\}|
$$
denote the number of users of resource $e$, and define
$$
\Psi(s)=\sum_e m_e(s)\ell_e(x_e(s)).
$$

Consider a player of weight $w$ entering a resource with existing load $x$. Suppose that the resource has $m$ users after entry. Its contribution to $\Psi$ increases by
$$
m\ell_e(x+w)-(m-1)\ell_e(x).
$$

Nonnegativity and monotonicity of the latency imply
$$
\begin{aligned}
\ell_e(x+w)
&\leq m\ell_e(x+w)-(m-1)\ell_e(x)\\
&\leq n\ell_e(x+w).
\end{aligned}
$$

For an abandoned resource, the corresponding decrease is at least the departing player's former latency. Retained and unused resources give zero change.

The same unilateral-deviation argument as in §3 therefore yields
$$
\Psi(s')-\Psi(s)
\leq nC_i(s')-C_i(s).
$$
A global minimizer of $\Psi$ is an $n$-approximate pure Nash equilibrium.

The closedness argument of Section 4 applies to the intersection restricted to games with at most $n$ players, so the least factor exists. Writing $\alpha^*(d;n)$ for the least universal factor over games with at most $n$ players, we obtain
$$
1\leq\alpha^*(d;n)\leq\min\{n,d+1\}.
$$

For every fixed positive population bound $n$, it follows that
$$
\alpha^*(d;n)=\Theta(1)
\qquad\text{as }d\to\infty.
$$

### 11.3 Limitations

The formalized theorem establishes the asymptotic order of the least universal approximation factor in the unrestricted model. Its bounds do not determine the optimal leading constant or characterize the dependence on additional restrictions such as bounded weight ratios.

The upper-bound proof establishes that a global minimizer of demand-weighted total latency is a $(d+1)$-approximate equilibrium. It gives no general welfare guarantee for arbitrary approximate equilibria.

Equation (5) implies that each unilateral improvement by a factor strictly exceeding $d+1$ decreases the potential. Because the game is finite, repeatedly taking such steps until none remains yields a $(d+1)$-approximate equilibrium. This gives no polynomial time bound or convergence guarantee for unrestricted better responses.

### 11.4 Attribution and evidentiary scope

The asymptotic-order question is attributed in the supplied materials to Christodoulou, Gairing, Giannakopoulos, Poças and Waldmann, [Section 7 of arXiv:2002.07466](https://arxiv.org/pdf/2002.07466#page=21).

The main proof presented here reconstructs the supplied FE-222 Lean source, including its particular lower-bound construction and numerical constants. The bounded-population observation in §11.2 is an independent supplementary argument.

There is no material ambiguity in the mathematical scope as stated. This is an offline exposition based on inspection of the supplied argument. It makes no claim of priority, human approval, independent verification of the external attribution, Lean kernel verification, inspection of the output of `#print axioms resolution`, or independent Comparator replay.
