# Maximum posterior polarization in an odd population

*Research note · FE-226*

## 1. The economic problem

A population of $n$ agents faces a common binary uncertainty. The state is $\theta\in\{0,1\}$, with common prior $\Pr(\theta=1)=\mu$. An information designer chooses a joint distribution of the state and private signals, subject only to the prescribed state marginal. Agent $i$ observes $S_i$ and forms the Bayesian posterior
$$
X_i=\Pr(\theta=1\mid S_i).
$$

Signals may be arbitrarily correlated, including conditional on the state. There is no symmetry requirement. The designer seeks to maximize expected disagreement within the realized population.

Writing
$$
M=\frac1n\sum_{i=1}^n X_i,\qquad
D=\frac1n\sum_{i=1}^n(X_i-M)^2,
$$
the problem is to determine
$$
V_n(\mu)=\sup_{\mathcal I}\mathbb E_{\mathcal I}[D]
$$
for every odd $n\ge3$ and every $\mu\in[0,1]$, and to establish whether the supremum is attained.

The motivating question is attributed to Itai Arieli and Yakov Babichenko, *A Population’s Feasible Posterior Beliefs*, §4 following Proposition 2 (2022 preprint, 2024 publication), [original source](https://arxiv.org/pdf/2202.01846#page=14).

The distinction between individual informativeness and collective disagreement is essential. Full revelation maximizes each agent’s posterior variance around the prior, yet produces zero disagreement because everyone learns the same state. A designer seeking polarization must generate heterogeneous beliefs while preserving their simultaneous consistency with a single underlying state.

The supplied proof resolves the problem through a quadratic decomposition, a characterization of when its upper bound can be reached, and a finite optimization with a matching dual certificate throughout the remaining open intervals.

The economic formulation follows `question.md`, lines 11–13. Unless otherwise indicated, declaration names and line numbers below refer to `Solution.lean`.

## 2. Statement of the result

Write
$$
n=2k+1,\qquad
p=\min\{\mu,1-\mu\},\qquad
Q=\frac n2,\qquad
a=Qp,\qquad
U=\frac{p(1-p)}4.
$$

Complementing both the state and all posteriors preserves disagreement. Hence it suffices to solve the problem at the reduced prior $p\le1/2$.

Define
$$
u=\frac{(k+1)p}{1+kp}.
$$

For $k\ge2$, introduce the contact levels
$$
a_j=\frac{j}{2((k-1)j+1)},\qquad j=1,2,\ldots,
$$
and corresponding reduced contact priors
$$
p_j=\frac{a_j}{Q}=\frac{2a_j}{n}.
$$

**Theorem.** For every odd integer $n\ge3$ and every binary prior $\mu\in[0,1]$, the maximum expected cross-sectional posterior variance is given by the following rule.

| Region | Maximum $V_n(\mu)$ |
|---|---|
| $knp\le1$ | $\displaystyle U-\frac{p(1-p)}{n^2}\left(\frac12-ku\right)^2$ |
| $k\ge2$ and $a_m<a<a_{m+1}$ for some $m\ge1$ | $\displaystyle \frac p4-\frac{F_{k,m}(p)}{n^2}$ |
| All remaining priors | $\displaystyle U$ |

Here $F_{k,m}(p)$ is the explicitly bounded tree optimization defined in Section 6. Its minimum exists.

The universal ceiling $U$ is attained exactly when at least one of the following conditions holds.

- $p=0$.
- $a\ge1/2$.
- $k\ge2$ and $(k-1)a\ge1/2$.
- $k\ge2$ and $a=a_j$ for some positive integer $j$.

For $k\ge2$, the contact sequence increases strictly to
$$
a_\infty=\frac1{2(k-1)}.
$$
For $k\ge2$, the equality region consists of the degenerate priors, isolated positive contacts, and the entire central region beginning at the accumulation point.

The first positive contact is
$$
a_1=\frac1{2k},\qquad p_1=\frac1{kn}.
$$
At that prior $ku=1/2$, so the small-prior formula agrees with the ceiling. The formulas also agree at $p=0$.

For three agents, the small-prior and central regions exhaust the domain. The transition occurs at $p=1/3$.

Every maximum is attained on a finite probability space using finite private posterior messages.

The formal statement is `resolution` (8051–8092). Its value function is `oddValue` (7976–7984), with the region definitions `CeilingRegion` and `InGap` (3201–3211). Exhaustiveness follows from `prior_cases` (3382–3410) and `indexed_gap_iff` (7953–7960). The assembly of the three branches is `odd_maximum` (7987–8003).

In an open gap, the index has the explicit formula
$$
\boxed{
m=\left\lfloor
\frac{a}{1/2-(k-1)a}
\right\rfloor.
}
$$
`InGap.index` (7937–7949) establishes positivity of the denominator and correctness of this expression.

The formula for the gap region is exact and finite-dimensional. The formalization does not supply an elementary closed-form evaluation of its minimum.

## 3. Bayesian feasibility and the fundamental identity

### Arbitrary private information

The proof accommodates arbitrary probability spaces. Each agent’s information is represented by a sub-$\sigma$-algebra $\mathcal F_i$. The state is measurable, binary almost surely, and has expectation $\mu$. Each posterior $X_i$ is privately measurable and belongs to $[0,1]$ almost surely.

Bayesian feasibility requires
$$
\mathbb E[(X_i-\theta)g]=0
$$
for every $\mathcal F_i$-measurable, essentially bounded real random variable $g$.

This is the bounded-test characterization of conditional expectation. Taking indicators gives the familiar Bayesian identity on every private event. Taking $g=1$ gives
$$
\mathbb E[X_i]=\mu.
$$

Every private signal generates such a sub-$\sigma$-algebra. Conversely, a sub-$\sigma$-algebra can be represented by an identity signal into the underlying sample space equipped with that information structure.

These requirements appear in `Model` (77–89), `Model.private_event` (1024–1056), and `Model.posterior_mean` (1059–1064).

Moreover, `Model.withPosteriorSignals` (102–124) shows that privately transmitting the posterior coordinates themselves preserves feasibility and the joint state-posterior distribution. Every test measurable from the posterior was already measurable from the original private information.

This observation will allow the finite optimizers to be implemented using posterior messages alone.

### The quadratic identity

Let
$$
S=\sum_iX_i,\qquad
L=S-Q(\theta+\mu).
$$

Direct expansion gives
$$
n^2D+L^2
=n\sum_i(X_i-\theta)(X_i-\mu)
+\frac{n^2}{4}(\theta-\mu)^2.
$$

Each summand in the first term has expectation zero by Bayesian calibration with $g=X_i-\mu$. The binary state has variance $\mu(1-\mu)$. Thus
$$
\boxed{
\mathbb E[D]
=\frac{\mu(1-\mu)}4
-\frac1{n^2}\mathbb E[L^2].
}
\tag{1}
$$

This is `variance_decomposition` (48–65) followed by `Model.expected_decomposition` (170–238), including the necessary integrability arguments.

Equation (1) immediately establishes the universal ceiling $U$. More importantly, it identifies its precise equality condition. At the reduced prior $p$, the ceiling is attained if and only if
$$
S=
\begin{cases}
a,&\theta=0,\\
Q+a,&\theta=1
\end{cases}
\qquad\text{almost surely}.
\tag{2}
$$

This equivalence is `Model.ceiling_iff` (317–342).

The almost-sure qualification matters. Bayesian posteriors and expected rewards are unaffected by permissible modifications on null events. In the explicit finite constructions below, the stronger pointwise equality holds on every designated exact row.

Economically, individual Bayesian consistency fixes the relationship between posterior second moments and their covariance with the state. The remaining loss depends on the distance between the aggregate posterior and the particular state-dependent targets in (2).

Conditional predictability by itself is insufficient. Full revelation makes $S=n\theta$ deterministic conditional on the state, but generally places it away from the required targets.

### An equivalent uncentered loss

At the reduced prior, posterior means imply
$$
\mathbb E[S-Q\theta]=np-Qp=Qp=a.
$$

Expanding the centered square in (1) therefore yields
$$
\boxed{
\mathbb E[D]
=\frac p4-\frac1{n^2}
\mathbb E[(S-Q\theta)^2].
}
\tag{3}
$$

This uncentered loss is particularly convenient because it mixes linearly across information structures with different priors. The corresponding finite-table identity is `Gap.table_formula` (3583–3612).

Complementation is formalized in `Model.flip` and `Model.flip_reward` (285–315). The transfer of a finite maximum from the reduced prior to the original prior is `FiniteMaximum.of_reduced` (3560–3569).

## 4. Small priors

### Construction

Divide agents into a group of $k+1$ and a group of $k$. Fully inform the latter group.

In state one, all $k+1$ members of the first group receive posterior $u$. In state zero, select one member of that group uniformly to receive $u$, with all others receiving zero.

For positive reduced priors, Bayes’ rule gives each member of the first group
$$
\Pr(\theta=1\mid u)
=\frac{p}{p+(1-p)/(k+1)}
=\frac{(k+1)p}{1+kp}.
$$

The posterior sums are consequently
$$
S_0=u,\qquad S_1=k+(k+1)u.
$$

Setting
$$
\delta=\frac12-ku,
$$
elementary algebra gives
$$
S-Q(\theta+p)=\delta(p-\theta).
$$

Substitution into (1) establishes the reward
$$
U-\frac{p(1-p)}{n^2}\delta^2.
$$

At $p=0$, the construction degenerates to posterior zero almost surely.

`pooled_attains` (568–676) constructs the calibrated finite table. The construction is feasible for every prior. Its optimality requires the small-prior restriction.

### A general dual bound

Suppose a measurable function $g$, bounded on $[0,1]$, satisfies
$$
tB\le
\left(\sum_i x_i-Qt-r\right)^2
+\sum_i(t-x_i)g(x_i)
\tag{4}
$$
for every binary $t$ and every posterior profile $x\in[0,1]^n$.

Integration eliminates the final sum by calibration. Since $S-Q\theta$ has mean $a$,
$$
\mathbb E[(S-Q\theta-r)^2]
=\mathbb E[L^2]+(a-r)^2.
$$

It follows that
$$
\boxed{
\mathbb E[L^2]\ge pB-(a-r)^2.
}
\tag{5}
$$

This is `Model.dual_loss_bound` (1068–1139). The argument applies to arbitrary private information structures.

### The small-prior certificate

For $p>0$ and $knp\le1$, choose
$$
r=\sqrt{2ku^3},\qquad
g(x)=\frac{(x-r)_+^2}{\max\{r,x\}},
$$
where $z_+=\max\{z,0\}$.

The parameter restriction implies $2ku\le1$, hence $0<r\le u$. The test is continuous and bounded on the posterior interval.

Set
$$
B=\left(\frac12+r\right)^2+
(k+1)\bigl(3ku^2-2r-r^2\bigr).
$$

In state zero, (4) reduces to
$$
\sum_i(x_i-r)_+^2
\le\left(\sum_i x_i-r\right)^2,
$$
which follows by aggregating nonnegative coordinates and taking positive parts.

The state-one inequality is more demanding. Its objective consists of a squared sum deviation and individual charges
$$
c(x)=(1-x)g(x).
$$

When the total posterior sum exceeds $k$, the proof raises the $k$ largest coordinates to one and proportionally reduces the remaining coordinates, preserving the sum. Monotonicity of $g$ ensures that the aggregate charge cannot increase. Smaller total sums are covered directly by the square.

The problem is thereby reduced to $k+1$ free entries, with objective
$$
\left(\sum_i x_i-\frac12-r\right)^2
+\sum_i c(x_i).
$$

Compactness supplies a minimizer. If its free entries sum to at least one, the square and nonnegativity of the charges suffice. Otherwise, a finite-difference comparison excludes coexistence of an entry strictly between zero and $r$ with an entry strictly between $r$ and one.

If all entries are at most $r$, the bound follows from their total sum. In the remaining case, every positive entry is at least $r$.

For such an active entry,
$$
c(x)=(1+2r)x-x^2+\frac{r^2}{x}-(2r+r^2).
$$

Consequently, after expanding the square, the individual quadratic and linear terms cancel. The remaining terms consist of cross products, reciprocal terms and constants.

Suppose there are $h+1$ active entries, with $1\le h\le k$. The key pairwise inequality is
$$
\begin{aligned}
&(k+1)\bigl(3ku^2-2r-r^2\bigr)\\
&\quad\le
(h+1)\left[
hxy+
\frac12\left(\frac{r^2}{x}-2r-r^2\right)
+\frac12\left(\frac{r^2}{y}-2r-r^2\right)
\right]
\end{aligned}
$$
for positive active values $x,y$.

The proof uses $r^2=2ku^3$, the reciprocal inequality
$$
\frac1x+\frac1y\ge\frac2{\sqrt{xy}},
$$
and a scalar estimate controlling the difference between $h$ and $k$.

Averaging over ordered distinct pairs gives the required aggregate bound. Equality is possible when all $k+1$ free entries equal $u$. Separate estimates cover zero or one active entry.

The relevant declarations are `Small.Cut.at_one`, `at_cut` and `missing` (1225–1273), `Small.zero_profile` (1297–1324), `pair_arithmetic` through `active_bound` (1328–1465), `no_mixed` and `reduced_bound` (1532–1659), and `Small.one_profile` (1684–1756).

Finally, `Small.dual_value` (1760–1769) establishes
$$
pB-(a-r)^2
=p(1-p)\left(\frac12-ku\right)^2.
$$

Equation (5) therefore matches the construction’s loss exactly.

`Model.small_upper` (1780–1832) and `small_maximum` (1837–1853) complete this branch, handling $p=0$ separately.

## 5. When can the ceiling be attained?

The exact-row problem (2) combines an arithmetic restriction on each profile with a matching restriction across states.

### Matching posterior occurrences

In a finite collection of weighted rows, let $w_1(x)$ and $w_0(x)$ denote the aggregate occurrence weights of posterior $x$ in the respective states. An occurrence is counted separately for each position containing that posterior.

Calibration requires
$$
(1-x)w_1(x)=xw_0(x).
\tag{6}
$$

Thus each unit of state-one occurrence weight at an interior posterior $x$ requires
$$
\frac{1-x}{x}
$$
units of state-zero occurrence weight.

The proof constructs collections of weighted rows satisfying this balance in aggregate. Uniformly randomizing positions through $n$ assignments, arranged so that each agent receives each position exactly once, converts aggregate balance into individual calibration.

Normalization then recovers the desired prior. Indeed, if the normalized state-one mass is $q$, calibration gives $\mathbb E[S]=nq$, while the exact row sums give $\mathbb E[S]=Qq+a$. Hence $q=a/Q=p$.

The relevant declarations are `exactRows_of_weights` (725–780), `Matching.turn` and its permutation identities (1982–2014), and `Matching.Batch.finish` (2095–2136).

### Central priors

For $1/2\le a<1$, define
$$
b_0=\frac1{2k},\qquad c_0=\frac{a-1/2}{k}.
$$

The following four rows suffice. The third and fourth columns represent groups of $k$ agents each.

| State | Distinguished agent | First group | Second group | Unnormalized weight |
|---|---:|---:|---:|---:|
| 1 | $a$ | $b_0$ | $1$ | $ab_0(1-c_0)$ |
| 1 | $1$ | $1$ | $c_0$ | $ac_0(1-b_0)$ |
| 0 | $a$ | $0$ | $0$ | $(1-a)b_0(1-c_0)$ |
| 0 | $0$ | $b_0$ | $c_0$ | $a(1-b_0)(1-c_0)$ |

Every row satisfies (2), and the weights satisfy individual calibration. The construction remains valid when $c_0=0$, in which case one row has zero weight.

For larger $a$, the construction proceeds inductively by adding a fully informed agent and an uninformed agent. Their combined posterior is $\theta+p$, precisely the adjustment required when population size increases by two.

In the induction step, removing those two agents reduces the target from $a$ to $a-p$. Whenever $a\ge1$, the inequality $p\le1/2$ ensures $a-p\ge1/2$, allowing the induction to continue.

See `central_base_rows` (862–941) and `central_rows` (945–967).

### The extended central region

For $k\ge3$, there is an additional central interval below $a=1/2$.

The proof constructs state-one rows with $k$ pure ones and $k+1$ remaining positions totaling $a+1/2$. It reserves three positions for two alternative triples having the same sum.

The triple construction covers every sum in
$$
(3a/2,2a].
$$

To illustrate how the matching works, write the desired triple sum as $(2-v)a$, where $0\le v<1/2$.

For $0<v\le1/3$, set
$$
y=va,\qquad x=a-y,\qquad b_0=a/2.
$$
The two triples are
$$
(x,b_0,b_0),\qquad (x,x,y).
$$
Both have the required sum.

Writing $\rho(z)=(1-z)/z$, assign relative weights $1$ and $\lambda$, where
$$
\lambda=\frac{\rho(x)}{\rho(y)-2\rho(x)}.
$$
The denominator is positive. This choice ensures
$$
\lambda\rho(y)=(1+2\lambda)\rho(x).
$$
The required occurrences of $x$ and $y$ can therefore be matched together in zero rows containing the pair $(x,y)$. Occurrences of $b_0$ are matched by zero rows containing two copies of $b_0$.

At $v=0$, the single triple $(a,a/2,a/2)$ suffices.

For $1/3<v<1/2$, the proof uses
$$
s=a/6,\qquad z=4s,\qquad
y=(v-1/3)a,\qquad x=a-y-s,
$$
with triples
$$
(x,s,z),\qquad (x,x,y).
$$
The additional zero rows use $(x,y,s)$, $(z,s,s)$, and six copies of $s$, with nonnegative weights determined by the matching equations.

The other $k-2$ positions can be filled using $a,a/2,a/n$, each independently matchable by a zero row containing respectively one, two, or $n$ copies.

Inductively, with $r$ additional positions, the attainable sums cover
$$
\left(\frac{3a}{2}+\frac{ra}{n},\;2a+ra\right].
$$

Taking $r=k-2$, this interval contains the required sum $a+1/2$ whenever
$$
(k-1)a\ge\frac12,\qquad a<\frac12.
$$

In particular, the construction includes the accumulation point $a_\infty$.

The matching identities and constructions appear in `Matching.match_three` and `extra_rows` (2386–2462), `balanced_three` (2464–2533), `balanced_fill` (2538–2588), and `Matching.extended_rows` (2592–2616).

### Isolated contacts

Consider the remaining positive range
$$
0<a<\frac12,\qquad
d=\frac12-(k-1)a>0.
$$

The degenerate case $a=0$ is already covered by the endpoint construction.

Suppose the ceiling is attained. In state zero, every posterior coordinate is at most $a$ almost surely, because the nonnegative coordinates sum to $a$.

Calibration then restricts state-one coordinates to values at most $a$ or exactly one, almost surely. Indeed, a posterior strictly between $a$ and one would require positive state-zero occurrence weight in that interval.

For a state-one profile satisfying these restrictions and the exact sum, there must be precisely $k$ pure ones.

There cannot be $k+1$ or more, because
$$
Q+a=k+\frac12+a<k+1.
$$
There cannot be $k-1$ or fewer, because even $k-1$ ones and $k+2$ entries at $a$ would give
$$
k-1+(k+2)a<k+\frac12+a.
$$
The last inequality follows from $a<1/2$ and $d>0$.

The other $k+1$ entries must sum to $a+1/2$.

For any one of these entries $x_i$, this implies
$$
x_i=d+\sum_{j\ne i}(a-x_j),
\tag{7}
$$
where the sum ranges over the other nonpure positions. In a zero row, correspondingly,
$$
a-x_i=\sum_{j\ne i}x_j.
\tag{8}
$$

These identities explain the arithmetic structure. Alternating between (7) and (8) propagates restrictions on small entries in increments of $d$. Eventually, every surviving zero-row coordinate must be a nonnegative integer multiple of $d$.

The zero-row sum must therefore satisfy $a=jd$ for some positive integer $j$. Solving gives
$$
a=\frac{j}{2((k-1)j+1)}.
$$

For $k=1$, no such positive multiple lies in $0<a<1/2$. For $k\ge2$, these are exactly the isolated contacts.

Conversely, when $a=jd$, a finite chain realizes the required rows. Each state-one row uses $k$ ones, $k-1$ copies of $a$, and two entries summing to $a+d$. Singleton zero rows match the ordinary copies of $a$.

Starting with the pair $(d,a)$, an unmatched entry $x$ is linked through a zero-row pair $(x,a-x)$ to the next state-one pair $(x+d,a-x)$. Equation (6) determines positive successive weights. After $j$ state-one rows, the outstanding entry equals $a$ and can be matched by a singleton.

`Matching.contact_node`, `contact_chain`, and `contact_rows` (2206–2310) formalize this construction.

### Strict exclusion between contacts

For unrestricted signals, the preceding arithmetic argument requires a measure-theoretic justification. Individual posterior values may have zero probability, making literal matching of atoms insufficient.

The proof establishes a stronger conclusion than failure of exact attainment. At every fixed prior outside the ceiling region, there is a strictly positive reward margin below the ceiling that applies uniformly to all admissible information structures.

Define the restriction
$$
P_L(x)\quad\Longleftrightarrow\quad
x\ge L
\ \text{or}\
x\in d\mathbb N,
$$
where $\mathbb N$ includes zero.

The formalization calls these predicates `Pass` and `Multiple` (2672–2678).

A continuous nonnegative function whose zero set encodes $P_{md}$ is obtained recursively from
$$
f_0(x)=\max\{-x,0\},\qquad
f_{m+1}(x)=x^2f_m(x-d).
$$
For $d>0$,
$$
f_m(x)=0
\quad\Longleftrightarrow\quad
P_{md}(x).
$$

Suppose all coordinates of an exact zero row satisfy $P_L$. Equation (8) shows that each deficit $a-x_i$ also satisfies $P_L$. A sum of nonnegative terms satisfying the restriction either reaches $L$ or is a multiple of $d$.

Calibration propagates the corresponding deficit restriction to the one rows, allowing the pure posterior one. Equation (7) then advances the coordinate restriction to $P_{L+d}$. A second calibration step transfers it back to the zero rows, allowing the pure posterior zero.

After any integer $m>a/d$, every coordinate of a surviving zero row must be a multiple of $d$. If $a\notin d\mathbb N$, no such zero row exists.

The formal argument performs these steps on compact sets of candidate profiles using continuous tests. For a given test $g$, define the calibration score
$$
\operatorname{score}_g(t,x)
=\sum_i(t-x_i)g(x_i).
$$

When a nonnegative test vanishes on every coordinate in one state, an appropriate choice of sign produces a nonnegative score on the remaining candidate rows. Its zero set imposes the propagated restriction in the opposite state, apart from that state’s pure posterior.

Successive restrictions can be combined using a compactness argument. If continuous $f,g$ on a compact set satisfy $f\ge0$ everywhere and $g>0$ wherever $f=0$, some positive constant $C$ makes $Cf+g>0$ throughout the set.

Once all zero rows have been eliminated, the constant test $g=1$ has strictly positive score on the remaining exact one rows. Combining the preceding tests produces a continuous separator for the entire exact-row set.

Finally, combining that separator with the squared residual and minimizing over the compact binary state-profile domain yields a continuous test $g$ and a constant $\varepsilon>0$ such that
$$
\left(\sum_i x_i-Qt-a\right)^2
+\sum_i(t-x_i)g(x_i)
\ge\varepsilon
\tag{9}
$$
pointwise.

Direct integration of (9) would give
$$
\mathbb E[L^2]\ge\varepsilon.
$$

The formal proof takes a slightly weaker route. It uses $t\varepsilon\le\varepsilon$ to apply `Model.dual_loss_bound` with $r=a$ and $B=\varepsilon$. This gives
$$
\mathbb E[L^2]\ge p\varepsilon
$$
and hence the formal reward bound
$$
\mathbb E[D]\le U-\frac{p\varepsilon}{n^2}<U.
$$

Positivity of $p$ is essential in this final step.

The relevant declarations are `Exclusion.gate` and `gate_zero` (2720–2774), `zero_step` and `one_step` (2776–2842), `combine` (2846–2876), `prune` and `iterate` (2928–3063), `exclude_exact` (3067–3100), `strict_price` (3112–3155), and `uniform_gap` (3159–3189).

The reduction to positive, noncontact priors is `outside_data` (3247–3286). The resulting general exclusion theorem is `off_ceiling_strict` (3288–3295).

Thus even a sequence of increasingly complicated information structures cannot approach the ceiling at a fixed prior outside the equality region.

## 6. The exact optimization inside an open gap

Suppose $k\ge2$ and $a_m<a<a_{m+1}$. Define the vertex budget
$$
B=40n^3(m+1).
$$

Consider all finite trees with at most $B$ vertices and maximum degree at most $n$. Assign each vertex $v$ a binary state $t_v$ and a nonnegative weight $w_v$, with adjacent states opposite and
$$
\sum_v w_v=1.
$$

An edge joining a zero vertex and a one vertex carries a common posterior $x_e\in[0,1]$ satisfying
$$
w_1(1-x_e)=w_0x_e.
\tag{10}
$$

When the endpoint weights have positive sum, this fixes
$$
x_e=\frac{w_1}{w_0+w_1}.
$$

If both endpoint weights vanish, any label in $[0,1]$ satisfies the edge equation. If precisely one endpoint has positive weight, the label equals that endpoint’s state.

At vertex $v$, each incident edge occupies one posterior position. Fill the remaining $n-\deg(v)$ positions with the vertex’s own state. Thus the posterior sum is
$$
S_v=(n-\deg(v))t_v+\sum_{e\ni v}x_e.
$$

Each tree produces an outcome
$$
q=\sum_vw_vt_v,\qquad
C=\sum_vw_v(S_v-Qt_v)^2.
$$

Let $\mathcal T_{k,m}$ be the set of these pairs. Define
$$
\boxed{
F_{k,m}(p)=
\min_{\substack{(q_1,C_1),(q_2,C_2)\in\mathcal T_{k,m}\\
0\le\lambda\le1\\
\lambda q_1+(1-\lambda)q_2=p}}
\bigl[\lambda C_1+(1-\lambda)C_2\bigr].
}
\tag{11}
$$

Single trees are included by allowing a mixture weight of zero or one.

This is an exact finite-dimensional optimization. For each fixed $k,m$, only finitely many tree shapes and binary state assignments need be considered. The vertex weights, edge labels and mixture weights remain continuous variables.

### Existence of the minimum

`Gap.Fan` (3753–3765) defines the recursive tree representation. A root has $n$ available positions. Every nonroot vertex has $n-1$ additional positions after accounting for its incoming edge.

`Gap.trees` (4003–4005) imposes normalization and the vertex bound. The recursive representation counts proper descendants separately from the root, so the membership condition $b+1\le B$ includes the root (`mem_trees`, 4015–4020).

`Gap.budget` and `Gap.family` (4170–4182) specify the gap-dependent family.

The edge equations are closed constraints, including at zero weights. The bounded tree family is compact, as is its set of two-component mixtures.

Pure-state singleton trees supply the outcomes
$$
(0,0),\qquad (1,Q^2).
$$
Their mixtures are feasible at every prior in $[0,1]$. The optimization slice is therefore nonempty.

Consequently, the infimum is attained.

These facts appear in `compact_trees` (4007–4013), `singleton_mem` (4039–4044), `segments`, `slice`, `leastLoss` and `Optimal` (4051–4061), and `tree_optimum` (4115–4123).

### Economic implementation

Every such tree is economically feasible.

For any posterior test $g$, the contributions of the two ends of an edge to aggregate calibration sum to
$$
\bigl[w_1(1-x_e)-w_0x_e\bigr]g(x_e)=0.
$$

Pure positions contribute zero. This argument accommodates repeated labels and zero-weight vertices.

Randomizing the assignments of positions converts the aggregate identity into individual calibration. Mixtures preserve the calibration equations even when their component priors differ.

`Gap.Fan.packet` (3807–3845), `Gap.Packet.plan` (3678–3744), `tree_plan` (4022–4037), and `segment_attains` (4097–4113) establish the implementation. The underlying finite-table realization is `Table.realize` (493–524).

By (3), the minimizing mixture achieves
$$
\frac p4-\frac{F_{k,m}(p)}{n^2}.
$$

The remaining question is whether an unrestricted information structure can do better.

## 7. Why the finite optimization is globally sharp

The central difficulty is extending an inequality valid for bounded trees to an inequality valid for every posterior profile. Feasibility of the tree constructions alone would establish only a lower bound on the economic maximum.

The argument below gives the explicit recursive certificate, its analytic invariants, and the principal estimates used to prove the extension. The longer scalar inequalities and finite case analyses are outlined with references to their formal proofs.

### 7.1. A supporting inequality for the tree family

Write
$$
F=F_{k,m}(p).
$$

Minimality against two-tree mixtures implies that, for any individual tree outcomes with $q_1<p<q_2$,
$$
\frac{F-C_1}{p-q_1}
\le
\frac{C_2-F}{q_2-p}.
$$

Otherwise their mixture at $p$ would improve the minimum.

Taking the supremum of the left slopes supplies a supporting slope $s$ satisfying
$$
C\ge F+s(q-p)
\tag{12}
$$
for every individual tree.

The adjacent contact constructions belong to the bounded family, providing the outcomes
$$
(p_m,a_m^2),\qquad (p_{m+1},a_{m+1}^2).
$$
They lie on opposite sides of $p$.

These facts are `Gap.Optimal.support` (4144–4166), `contact_mem` (4819–4836), and `endpoints` (4838–4839).

The independent strict ceiling exclusion of Section 5 applies to the feasible minimizing mixture. Consequently,
$$
F>(Qp)^2.
$$
This is `Gap.gap_floor` (4231–4246), using `forest_attainment` and `forest_strict` (4194–4207).

Comparing (12) with the adjacent contact outcomes gives
$$
a_m^2\le sp-F\le a_{m+1}^2.
$$

Set
$$
r=\sqrt{sp-F},\qquad
R=\frac{r}{1/2-(k-1)r},\qquad
W=2((k-1)R+1).
$$

Then
$$
m\le R\le m+1,\qquad Wr=R.
$$

In particular, $R\ge1$. Define
$$
H=W^2s-2WRQ.
$$

The supporting inequality becomes
$$
\boxed{
Hq\le W^2C-2WRQq+R^2
}
\tag{13}
$$
for every individual tree, with equality at $(p,F)$.

Moreover,
$$
Hp=W^2\bigl(F-(Qp)^2\bigr)+(WQp-R)^2>0,
$$
so $H>0$.

The intercept and scaling arguments appear in `intercept_limits` and `scale_parameter` (4250–4294), followed by `Gap.supporting_cut` (4308–4375).

### 7.2. The required extension

The goal is a measurable posterior test $g$, bounded on $[0,1]$, satisfying
$$
\boxed{
tH\le
\left[W\left(\sum_i x_i-Qt\right)-R\right]^2
+\sum_i(t-x_i)g(x_i)
}
\tag{14}
$$
for every binary $t$ and every profile $x\in[0,1]^n$.

The formalization calls this property `Quoted` (4379–4385). The proposition `PriceExtension` (4389–4391) asserts that every supporting bound of the form (13), with the stated parameter restrictions, admits such a test.

The proof of this proposition occupies the main part of the gap argument. It is subsequently discharged by `Gap.price_extension` (7915–7920).

Work in scaled posterior units
$$
y=Wx,\qquad 0\le y\le W.
$$

Across an edge with interior label $y$, the ratios of opposite-state vertex weights are
$$
\alpha(y)=\frac{W-y}{y},\qquad
\beta(y)=\frac{y}{W-y}.
$$

Here $\alpha(y)$ is the weight of a zero child per unit weight of a one parent. The reverse ratio is $\beta(y)$.

The construction uses $\alpha(y)$ only when $y>0$, and $\beta(y)$ only when $y<W$. Thus an edge into a zero child can have $y=W$, giving the child zero weight. An edge into a one child can have $y=0$, again giving zero weight. Pure positions can also be filled directly without adding a child.

These conventions preserve the original edge equations without requiring division by zero. See `toZero`, `toOne` and `leafCost` (4520–4524), and `Offers.attachZero`, `attachOne` and `leaf` (4571–4617).

A zero leaf attached to a one vertex through label $y>0$ has relative cost
$$
\ell(y)=\alpha(y)(y-R)^2.
\tag{15}
$$

### 7.3. The two thresholds and the recursive prices

Define the small-label cutoff
$$
c=\frac R2+\frac16.
$$

Choose $T>0$ satisfying
$$
WR^2=2(k-1)(R+T)^3,
\tag{16}
$$
and set
$$
b=2(k-1)(R+T).
$$

Such a $T$ exists. The defining cubic is below $WR^2$ at zero and reaches or exceeds it by $T=1$.

The resulting parameters satisfy
$$
0<c\le R,\qquad
2R\le b<W,\qquad
4c\le W.
$$

The minimizing actions will use the closed intervals
$$
[0,c],\qquad [c,b],\qquad [b,W].
$$

The relevant definitions and bounds are `Scalar.Window`, `band` and `window_exists` (4993–5031), `Window.band_ge` and `band_lt` (5058–5124), and `Pricing.Setup.cut_pos` through `four_cut` (5694–5709).

Let $G(x)$ denote a continuous candidate state-one price for a small scaled label $x\in[0,c]$. Continuity on the compact choice sets justifies the minima in (18) and (19). Its corresponding state-zero credit is
$$
A_G(x)=\beta(x)G(x)
=\frac{x}{W-x}G(x).
\tag{17}
$$

In particular, $A_G(0)=0$.

For an incoming label $y$, define the minimized zero-vertex cost
$$
\boxed{
J_G(y)=
\min_{z\in[0,c]^{2k}}
\left\{
\left(y+\sum_{j=1}^{2k}z_j-R\right)^2
-\sum_{j=1}^{2k}A_G(z_j)
\right\}.
}
\tag{18}
$$

A one vertex connected to this zero vertex incurs the relative charge $\alpha(y)J_G(y)$ whenever $y>0$.

For a small incoming label $x$, the one vertex has $2k$ remaining positions. The recursive completion uses $k$ upper entries $v_i\in[b,W]$ and $k$ intermediate entries $y_i\in[c,b]$.

Define
$$
\boxed{
\begin{aligned}
D_G(x)=
\min_{\substack{v\in[b,W]^k\\y\in[c,b]^k}}
\bigg\{&
\left(x+\sum_{i=1}^k v_i+
\sum_{i=1}^k y_i-WQ-R\right)^2\\
&+\sum_{i=1}^k\ell(v_i)
+\sum_{i=1}^k\alpha(y_i)J_G(y_i)
\bigg\}.
\end{aligned}
}
\tag{19}
$$

Each upper entry terminates in a zero leaf. Each intermediate entry leads to a zero vertex whose remaining positions use small labels as in (18).

The formal definition performs the minimization jointly over $v$, $y$, and the $k$ arrays of zero-vertex child labels, each belonging to $[0,c]^{2k}$. Independent minimization of those arrays gives (19).

The update is
$$
\boxed{
(\mathcal A G)(x)=
\begin{cases}
\displaystyle
\max\left\{H-D_G(x),\frac{H-1}{2}\right\},
&k=2,\\[6pt]
H-D_G(x),&k\ge3.
\end{cases}
}
\tag{20}
$$

Start with $G_0=0$ and iterate
$$
G_{j+1}=\mathcal A G_j.
$$

The additional floor for five agents is needed in the analysis of profiles with too many upper entries.

The formal definitions appear in `Pricing.credit`, `zeroBill`, `middle`, `Action`, `room`, `objective`, `due`, `raw`, `advance` and `stage` (5541–5659). The identity
$$
WQ+R=kW+kR+1
\tag{21}
$$
relates the displayed square to the formal definition of `offset` (`sum_identity`, 6651–6654).

### 7.4. Uniform bounds and the price invariant

Finite stabilization requires quantitative bounds on both the supporting constant $H$ and the iterated prices.

Define
$$
\gamma=\frac1{4\max\{1,c\}},\qquad
A_*=\frac1{10(W-1)}.
$$

The supporting bound (13) implies
$$
0<H\le\frac8{45},\qquad
H\le\gamma-\frac34\gamma^2.
\tag{22}
$$

For five agents, it also implies
$$
H\le\frac{(R-1)^2}{2}.
\tag{23}
$$

These are consequences of explicit bounded-tree tests.

For the general estimate, the proof chooses a chain whose number of state-one vertices is a nearest integer to $R$. Adjusting its terminal labels gives
$$
\max\{1,c\}H\le\frac8{45}.
$$
Together with $0<\gamma\le1/4$, this implies (22).

For $k=2$, a smaller star with a one root, two pure positions, and three zero leaves carrying the common scaled label
$$
y=R-\frac{R-1}{6}
$$
gives (23).

See `LowerBound.chain_test` through `preliminary` (4857–4929), `LowerBound.five` (4931–4954), `gamma_bounds` and `LowerBound.gamma_estimate` (4961–4987). The conditions are collected in `Pricing.Setup` and established in `setup_exists` (5510–5528).

The invariant imposed on a candidate price $G$ is continuity together with
$$
\boxed{
G(x)\le\gamma x,\qquad
A_G(x)\ge-A_*
\quad\text{for }0\le x\le c.
}
\tag{24}
$$

This is the predicate `Pricing.Good` (5554–5557).

The upper bound controls the possible benefit of introducing children. The lower bound limits the cost of trial continuations used to compare against a minimizer.

Since $4c\le W$,
$$
\beta(c)\le\frac13.
$$
Consequently, (24) implies
$$
A_G(x)\le\frac{x}{12}
\qquad(0\le x\le c).
\tag{25}
$$

For $x\in[0,c]$ and $y\in[c,b]$, it also gives
$$
\alpha(y)A_G(x)\le\gamma x.
\tag{26}
$$

These estimates are `credit_twelfth` and `weighted_credit` (5825–5847).

The initial function $G_0=0$ satisfies the invariant. The next two subsections explain why the update preserves it and why the iteration stabilizes.

### 7.5. The tangent argument

For $0\le t\le T$, define
$$
K_t=\frac{W}{(R+t)^2},
$$
$$
\tau_t=\left(K_t\left(R+\frac t2\right)-1\right)t,
\qquad
\rho_t=(K_tR-1)t^2.
$$

The key tangent identity is
$$
\boxed{
y\left[
\ell(y)-\bigl(2\tau_t(y-R)-\rho_t\bigr)
\right]
=(y-R-t)^2(K_tR^2-y).
}
\tag{27}
$$

Equation (16) implies $K_tR^2\ge b$. Thus for $0<y\le b$,
$$
\ell(y)\ge2\tau_t(y-R)-\rho_t,
$$
with equality at $y=R+t$.

This is `Scalar.Window.tangent_identity`, `tangent` and `touch` (5152–5173).

A useful extension permits additional nonnegative labels at a zero vertex. If $0<y\le b$ and $s\ge0$, then
$$
\alpha(y)(y+s-R)^2
\ge2\tau_t(y+s-R)-\rho_t.
\tag{28}
$$
When $y+s\le b$, this follows from the tangent inequality and monotonicity of $\alpha$. Beyond $b$, the endpoint slope supplies the extension (`Window.shifted`, 5196–5213).

For a minimizing action in (19), let $z_{ij}$ be the child labels belonging to its intermediate zero vertices. Write
$$
\sigma=\sum_{i=1}^k\sum_{j=1}^{2k}z_{ij}.
$$

Combining (26) and (28) bounds each intermediate continuation from below by
$$
2\tau_t(y_i-R)-\rho_t
+(2\tau_t-\gamma)\sum_jz_{ij}.
$$

Define the scalar function
$$
E_t(v)=2\tau_tv-\tau_t^2-k\rho_t
$$
and its upper envelope
$$
\Phi(v)=\max_{0\le t\le T} E_t(v).
$$

Summing the intermediate bounds, using $\sum_i v_i\le kW$, and completing the square yields the central minimization estimate
$$
\boxed{
\operatorname{objective}_G(x;v,y,z)
\ge E_t(1-x)+(2\tau_t-\gamma)\sigma.
}
\tag{29}
$$

Here the objective is the joint expression in (19) before minimizing the child arrays.

The formal proof is `Pricing.Setup.middle_tangent` and `objective_lower` (5849–5884).

Several properties of the scalar envelope are needed.

For $v\ge0$, a maximizing parameter can be chosen to satisfy
$$
\tau_t+kt=\min\{v,1\}.
\tag{30}
$$

For $0\le v\le1$,
$$
\frac{v^2}{3}\le\Phi(v)\le\frac{2v^2}{3}.
\tag{31}
$$

The function is nondecreasing and superadditive on nonnegative arguments,
$$
\Phi(v)+\Phi(w)\le\Phi(v+w)
\qquad(v,w\ge0).
\tag{32}
$$

The formalization establishes these properties through `Window.phi_spec`, `phi_mono`, `phi_add`, `phi_lower` and `phi_upper` (5282–5374).

It also proves
$$
\tau_t^2+k\rho_t\le3\tau_t^2,
\tag{33}
$$
and that every $\tau\in[0,1/3]$ is attained by some parameter $t\in[0,T]$ (`Window.fee`, 5146–5149, and `tilt_range`, 5224–5228).

### 7.6. Preservation of the invariant and finite stabilization

First consider preservation of the upper bound in (24). Choose a tangent with $\tau_t=\gamma/2$. The coefficient of $\sigma$ in (29) vanishes. By (33),
$$
D_G(x)\ge\gamma(1-x)-\frac34\gamma^2.
$$
Using (22),
$$
H-D_G(x)\le\gamma x.
$$
The five-agent floor also satisfies this upper bound on the small-label interval.

For the lower credit bound, two explicit trial continuations are useful.

**Incoming labels at most one.** For $0\le x\le1$, choose $t$ satisfying
$$
\tau_t+kt=1-x.
$$
Take every upper entry equal to $W$, every intermediate entry equal to $R+t$, and all child labels equal to zero.

This trial has cost $\Phi(1-x)$, so
$$
D_G(x)\le\Phi(1-x)\le\frac23(1-x)^2.
\tag{34}
$$

Since
$$
x(1-x)^2\le\frac4{27},
$$
multiplication by $\beta(x)$ shows that the updated credit is at least $-A_*$.

**Incoming labels above one.** For $1<x\le c$, take all upper entries equal to $W$, one intermediate entry equal to $R+1-x$, and the remaining intermediate entries equal to $R$.

Place a single child of label $x-1$ at the exceptional intermediate vertex. All other child labels are zero.

The relevant squared deviations vanish. The invariant on the child credit gives
$$
D_G(x)\le\alpha(R+1-x)A_*\le\frac3{50}.
\tag{35}
$$

The inequality $x\le R+1-x$ ensures that the updated credit again remains above $-A_*$.

Continuity follows from minimization of continuous functions over the fixed compact action set, followed by the continuous maximum operation when $k=2$.

These arguments appear in `early_trial`, `due_early`, `due_late` and `late_bound` (5888–6011), `raw_cap`, `advance_cap`, `advance_safe` and `good_advance` (6013–6083), and `good_stage` (6085–6095).

Thus every iterate satisfies (24).

The next step establishes that every minimizing action has either
$$
\boxed{
\sigma=0
\quad\text{or}\quad
\sigma\le x-\frac1{32}.
}
\tag{36}
$$

For $x\le1/2$, choose the maximizing tangent for $1-x$. By (30) and `Scalar.Window.tilt_linear`, $kt\le 2\tau_t$ and $1/2\le1-x=\tau_t+kt\le3\tau_t$. Since $\gamma\le1/4$, the difference below is at least $1/3-1/4=1/12$. In particular,
$$
2\tau_t-\gamma>0.
$$

If $\sigma>0$, (29) would give a cost strictly exceeding $\Phi(1-x)$, contradicting the trial in (34).

For $x>1/2$, suppose instead that $\sigma>x-1/32$. Choose a tangent with $\tau_t=1/3$. Equations (29) and (33) imply
$$
D_G(x)\ge\frac13-\gamma x-\frac1{48}.
$$

When $x\le1$, this contradicts (34), using $\gamma\le1/4$. When $x>1$, it contradicts (35), using $\gamma c\le1/4$.

This proves the decrease estimate (`Pricing.Setup.decrease`, 6099–6137).

Every positive child label is at most the total $\sigma$. Therefore a minimizing action at $x$ depends only on preceding prices at positive labels no larger than $x-1/32$. Zero labels have zero credit independently of the price function.

Comparing minimizing actions in both directions shows that agreement of two admissible price functions on this smaller interval implies agreement of their updates at $x$.

Induction now gives
$$
G_j(x)=G_{j+1}(x)
\qquad\text{whenever}\qquad
0\le x\le c,\quad x<j/32.
$$

Choose any integer $j>32c$. Then $G=G_j$ is an exact fixed point throughout the small-label interval,
$$
G(x)=(\mathcal A G)(x),\qquad 0\le x\le c.
$$

This is `compare_due`, `advance_eq`, `stage_stable` and `stable_exists` (6142–6203).

The recursion thus stabilizes after finitely many iterations. No limiting fixed-point argument or measurable selection of an infinite family of minimizers is required.

### 7.7. Expanding prices into bounded trees

Fix a stable price $G$.

An incomplete tree still owes its parent a calibration term. For a unit-weight parent in state $t$ with $j$ filled positions and unscaled sum $s$, write $M,q,L$ for the descendant mass, state-one mass and uncentered loss. The branch cost is

$$
W^2L-2WR(Qq+jt-s)+R^2M-Hq.
$$

The adjustment $jt-s$ records the open connection. The two attachment identities preserve it as subtrees are joined. Once the root is completed, the matching calibration terms cancel and normalization divides by a positive total mass. See `Gap.branchCost`, `Offers.attachZero`, `Offers.attachOne` and `Offers.root_outcome`.

For a small label $x$ at which the floor in (20) does not strictly raise the price, the fixed-point identity gives
$$
G(x)=H-D_G(x).
$$

A minimizing action therefore represents a one vertex whose net continuation cost, including its subtraction of $H$, is $-G(x)$. Attaching that vertex to a zero parent multiplies the cost by $\beta(x)$, giving precisely
$$
-A_G(x).
$$

At each step choose a minimizing action that realizes the unraised price, decreases child load and has no raised positive children. The expansion lemma supplies such a choice, with the exceptional five-agent case explained in §7.8. Expanding those children recursively gives a finite tree. Equation (36) controls both the depth and the total number of vertices.

More precisely, define
$$
\Lambda=32k(2k)n.
$$

A small position with label $x$ whose price has not been raised can be realized using at most
$$
n+\Lambda x
\tag{37}
$$
additional vertices.

To see the accounting, a terminal expansion uses one new one vertex and at most $2k$ zero vertices. An expansion with positive children introduces at most $k(2k)$ further small positions. Their fixed allowances of $n$ vertices each are paid for by the decrease of at least $1/32$ in their total label, since
$$
\frac{\Lambda}{32}=k(2k)n.
$$

This is formalized in `vertexRate` and `child_budget` (6603–6627), `small_tree_step` and `small_tree` (6689–6735).

The expansion argument is applied to two potential violations.

- A zero root whose $n$ entries are all small and whose total credit exceeds its squared deviation.
- A one root with $k$ upper and $k+1$ intermediate entries whose total cost is less than $H$.

In the first case, (25) bounds the total small-label sum by $2R$ whenever there is a violation.

In the second case, choose minimizing zero branches for the $k+1$ intermediate entries. The corresponding tangent estimate gives the lower bound
$$
\frac29-\frac{2R}{3}+\frac5{12}\sigma
$$
on the root cost. A cost below $H\le8/45$ again implies $\sigma\le2R$ (`root_load`, 6801–6832).

The total descendant count in either expansion is bounded by
$$
n+n^3+\Lambda\sigma.
$$

Since $\sigma\le2R$ and $R\le m+1$, adding the root gives
$$
1+n+n^3+2\Lambda R
\le40n^3(m+1)=B.
$$

This accounting is `root_budget` (6741–6754).

The expanded tree begins with root weight one. All descendant weights are nonnegative. Normalization therefore scales its net cost by a strictly positive factor. A negative net cost would contradict the tree bound (13).

The normalization and contradiction are formalized in `Offers.root_outcome` and `LowerBound.root` (4641–4671), and in `zero_root`, `one_root_clear` and `one_root` (7071–7149).

### 7.8. The five-agent floor

One additional issue arises when $k=2$.

The floor in (20) can produce
$$
G(x)=\frac{H-1}{2}>H-D_G(x).
$$

Such a price is called raised in the formalization. It cannot automatically be realized at its quoted cost by the preceding expansion.

The proof first shows that if a raised label exists anywhere in $[0,c]$, then
$$
k=2,\qquad R<\frac54,\qquad H<\frac1{64}.
\tag{38}
$$

The argument combines the five-agent star bound (23) with the sharper scalar trial estimate
$$
\Phi(1)\le
\frac38+\frac{3}{16(R+1/4)}.
$$

A further tangent comparison establishes that in this exceptional regime
$$
G(x)<0\qquad(0\le x\le c).
$$

These are `Scalar.Window.five_trial` (5407–5421), `Pricing.Setup.exceptional_bounds` and `exceptional_negative` (6230–6295).

Negativity has two consequences.

First, every small credit is nonpositive, so an all-small zero root cannot violate its price inequality.

Second, every small price that has not been raised admits a minimizing continuation with zero total child label. In this regime $c<1$, and the trial in (34) attains the scalar lower bound when the credit cap is replaced by zero. Thus no raised descendant is needed in expanding those prices.

The remaining concern is a hypothetical violating one root whose minimizing intermediate branches contain raised children.

For each such branch, the proof removes every raised positive child and transfers its label to the incoming intermediate edge. This preserves the zero-vertex sum. If the transferred total is $d'$, the branch cost falls by at least $d'/4$.

The quantitative bounds in (38) ensure that the modified intermediate labels remain admissible. They also ensure that the increase in the root square is covered by the aggregate saving in branch costs.

More explicitly, let $X$ be the original root deviation, $D'\ge0$ the total transferred label, $U'\ge0$ the upper-leaf expense, and $M,M'$ the original and modified intermediate expenses. The proof establishes
$$
M'\ge0,\qquad M'+D'/4\le M.
$$
Together with
$$
X^2+U'+M<H<1/64,
$$
these inequalities imply
$$
(X+D')^2+U'+M'<H.
$$

Thus any violating one root can be replaced by another violating root whose positive children all admit exact expansion. The bounded-tree contradiction then applies.

The relevant declarations are `terminal_minimum` and `expansion` (6299–6342), `exceptional_middle`, `raised_charge` and `clear_middle` (6836–6949), `transfer_square` (6951–6958), and `clear_root` (6969–7017).

### 7.9. Covering every posterior profile

It remains to show that the special root inequalities and scalar estimates cover the entire profile domain.

Write $J=J_G$. Define the prices at the two ends of a scaled posterior label by
$$
P_0(y)=
\begin{cases}
A_G(y),&0\le y\le c,\\
J(y),&c<y\le W,
\end{cases}
$$
and
$$
P_1(y)=
\begin{cases}
G(y),&0\le y\le c,\\
\alpha(y)J(y),&c<y\le W.
\end{cases}
$$

The cutoff itself uses the small-price convention.

For $y\ge b$, the empty continuation minimizes the zero-vertex cost,
$$
J(y)=(y-R)^2.
\tag{39}
$$
Indeed, any positive additional child sum increases the square by enough to cover the possible credit in (25). Hence the state-one charge on upper labels is the leaf cost $\ell(y)$.

For $c\le y\le R$, a trial with one child of label $R-y$ gives
$$
J(y)\le A_*\le\frac1{30}.
\tag{40}
$$

These facts appear in `large_above` and `large_below` (6393–6417). The endpoint price definitions are `zeroPrice` and `onePrice` (7153–7158).

#### State zero

The required inequality is
$$
\sum_iP_0(y_i)
\le\left(\sum_i y_i-R\right)^2.
\tag{41}
$$

Partition the profile according to the number of labels strictly above $c$.

**No such labels.** This is precisely the all-small zero-root inequality established by bounded-tree expansion.

**Exactly one such label.** The remaining $2k$ labels constitute an admissible continuation in (18). The minimizing property of $J$ gives (41).

**At least two such labels.** Let $h\ge2$ be their number, let $s$ be the sum of the remaining small labels, and put
$$
d'=\sum_{y_i>c}(y_i-R)_+.
$$

The estimates (39)–(40), together with the empty-continuation upper bound $J(y)\le(y-R)^2$, imply
$$
\sum_{y_i>c}P_0(y_i)\le \frac h{30}+(d')^2.
$$

The small coordinates contribute at most $s/12$. Meanwhile,
$$
\sum_i y_i-R\ge\frac h6+d'+s.
$$

The elementary inequality
$$
\frac h{30}+(d')^2+\frac{s}{12}
\le\left(\frac h6+d'+s\right)^2
$$
completes the argument.

This is `large_group`, `many_squares` and `Pricing.Setup.zero_profile` (7201–7305).

#### State one

The required inequality is
$$
H\le
\left(\sum_i y_i-WQ-R\right)^2
+\sum_iP_1(y_i).
\tag{42}
$$

For the exhaustive partition, classify the coordinates as
$$
\begin{array}{ll}
\text{small}&0\le y\le c,\\
\text{intermediate}&c<y\le b,\\
\text{upper}&b<y\le W.
\end{array}
$$

The closed intervals used for minimization in (19) remain valid for these groups.

Suppose there are $h$ upper entries, $l$ intermediate entries and $s$ small entries $z_i$, so that
$$
h+l+s=2k+1.
$$

For any tangent parameter satisfying $\tau_t\ge\gamma/2$, the intermediate charges admit the lower bound
$$
\alpha(y)J(y)\ge2\tau_t(y-R)-\rho_t.
$$

Completing the square as before gives the following lower bound on the right-hand side of (42),
$$
\begin{aligned}
\sum_{i=1}^sG(z_i)
&+2\tau_t
\left[
1-R+(k-h)(W-R)
+\sum_{i=1}^s(R-z_i)
\right]\\
&-\tau_t^2-l\rho_t.
\end{aligned}
\tag{43}
$$

This is `large_tangent` (6469–6480) followed by `row_tangent` (7454–7488).

The proof divides into three cases.

**Fewer than $k$ upper entries.** Choose $\tau_t=1/3$. The term $(k-h)(W-R)$ supplies sufficient positive slack. Each small entry satisfies
$$
G(z)+\frac23(R-z)\ge0.
$$
The remaining scalar bounds give (42).

**Exactly $k$ upper entries.** There are three subcases.

- With no small entries, the one-root inequality of Section 7.7 applies.
- With exactly one small entry $x$, the fixed-point inequality $G(x)\ge H-D_G(x)$ and the minimizing definition of $D_G$ give (42).
- With at least two small entries, define
  $$
  v=1-R+\sum_i(R-z_i).
  $$
  The cutoff implies $v\ge2/3$. The scalar estimates and superadditivity of $\Phi$ give
  $$
  H\le\Phi(v)+\sum_iG(z_i).
  $$
  A maximizing tangent for this $v$ has sufficient slope to apply (43). Since $l\le k$ and $\rho_t\ge0$, equation (43) dominates the required expression.

**At least $k+1$ upper entries.** Select $k+1$ of them. Let $X$ denote the total scaled sum deviation and let $V$ be the sum of the selected entries’ deficits from $W$. Then
$$
X+V\ge k-1.
$$

For $k\ge3$, every selected upper leaf satisfies
$$
\ell(y)\ge(k-1)(W-y),
$$
and each remaining entry has state-one price at least $-2/3$. These estimates, together with the root square, give (42).

For $k=2$, the proof uses the sharper five-agent inequality
$$
X^2+\sum_{\text{selected}}\ell(y)\ge1.
$$
The two remaining entries each have price at least $(H-1)/2$. Their combined contribution is therefore at least $H-1$, completing the bound.

The corresponding formal arguments are `linear_small`, `small_phi`, `two_small`, `small_collection`, `few_upper` and `many_small` (7490–7626), followed by `price_min`, `large_leaf`, `five_leaf`, `five_sum` and `many_upper` (7629–7784).

The exhaustive assembly is `grouped` and `Pricing.Setup.one_profile` (7823–7908). It permits repeated labels, zero labels, pure ones and both threshold values.

### 7.10. A single measurable posterior test

The two endpoint prices are represented by the single test
$$
g(x)=
\begin{cases}
\displaystyle\frac{W G(Wx)}{W-Wx},&Wx\le c,\\[8pt]
\displaystyle\frac{W J(Wx)}{Wx},&Wx>c.
\end{cases}
\tag{44}
$$

The denominators are bounded away from zero on their respective regions. On the first region $W-Wx\ge W-c>0$, and on the second $Wx>c>0$.

The functions $G$ and $J$ are continuous. Consequently, $g$ is Borel measurable and bounded on $[0,1]$, even if the two formulas disagree at the cutoff.

For $y=Wx$,
$$
xg(x)=P_0(y),\qquad
(1-x)g(x)=P_1(y).
$$

These identities hold at the pure endpoints as well. In particular,
$$
P_0(0)=0,\qquad P_1(W)=0.
$$

Equations (41) and (42) therefore establish (14) on the whole binary state-profile domain.

The relevant declarations are `posteriorTest` and `test_scaling` (7311–7337), `test_data` (7339–7370), `quoted_of_one` (7387–7424), and `Gap.price_extension` (7915–7920).

### 7.11. Returning to economics

Integrating (14) eliminates the price terms by individual Bayesian calibration. Therefore every admissible information structure at the reduced prior satisfies
$$
Hp\le
W^2\mathbb E[(S-Q\theta)^2]-2WRQp+R^2.
$$

Equality in (13) at the minimizing mixture outcome gives
$$
Hp=W^2F-2WRQp+R^2.
$$

Since $W>0$, comparison yields
$$
\mathbb E[(S-Q\theta)^2]\ge F.
$$

Equation (3) supplies the matching upper bound
$$
\mathbb E[D]\le\frac p4-\frac{F}{n^2}.
$$

The formal proof implements this integration by applying `Model.dual_loss_bound` to the rescaled test $g/W^2$, with shift $R/W$ and coefficient $H/W^2$. The resulting centered-loss inequality is
$$
\mathbb E[L^2]\ge F-(Qp)^2.
$$

This is `Gap.quote_upper` (4393–4434).

The logical dependency is important. The construction of the supporting line uses the independent strict ceiling exclusion and the feasibility of the bounded-tree optimizer. The price-extension theorem is then proved from the supporting inequality, the explicit bounded-tree tests and the recursive estimates.

Finally, `maximum_of_extension` (4439–4450), `maximum_of_prices` (4850–4853), and `Gap.gap_maximum` (7924–7927) combine finite attainment with the unrestricted upper bound.

The final theorem has no outstanding price-extension hypothesis.

## 8. Examples and attainment

### Three agents

For $n=3$, we have $k=1$. The first positive contact is $p=1/3$, where the central construction begins. There are no intervening gaps.

At $p=1/5$, the pooled posterior is
$$
u=\frac{2p}{1+p}=\frac13.
$$

The ceiling is $1/25$, and the small-prior loss is
$$
\frac{p(1-p)}9\left(\frac12-\frac13\right)^2
=\frac1{2025}.
$$

Thus
$$
\boxed{
V_3(1/5)=\frac1{25}-\frac1{2025}
=\frac{16}{405}.
}
$$

`three_maximum` (1857–1872) covers all three-agent priors.

### Five agents

For $n=5$, we have $k=2$. The first two positive contacts are
$$
p_1=\frac1{10},\qquad p_2=\frac2{15}.
$$

At their midpoint $p=7/60$,
$$
a=\frac7{24},\qquad
d=\frac12-a=\frac5{24}.
$$

Hence
$$
m=\left\lfloor\frac{a}{d}\right\rfloor
=\left\lfloor\frac75\right\rfloor=1.
$$

Mixing the two endpoint constructions gives the feasible reward
$$
U-\frac{(p-p_1)(p_2-p)}4
=\frac{370}{14400}.
$$

The ceiling is
$$
U=\frac{371}{14400}.
$$

Consequently,
$$
\boxed{
\frac{370}{14400}
\le V_5(7/60)<\frac{371}{14400}.
}
$$

The exact value is specified by (11), with a budget of
$$
B=40\cdot5^3\cdot2=10{,}000
$$
vertices per tree.

The endpoint chord is a feasible benchmark, as established by `InGap.finite_lower` (3530–3548). Its optimality is not asserted. The optimization permits other trees and mixtures.

### Degenerate priors

At $\mu=0$ or $1$, the state is constant almost surely. Every posterior equals that state almost surely, yielding
$$
V_n(0)=V_n(1)=0.
$$

This is consistent with `endpoint_maximum` (686–695) and all applicable branches of the value formula.

### Finite support in the gap construction

In every open gap, the implementation uses at most two trees, each with at most $B$ vertices and degree at most $n$.

The packet construction introduces one row per vertex. Its elementary operations use the empty type, a singleton and disjoint unions (`Gap.Packet.zero`, `single` and `add`, 3630–3676).

Randomizing positions uses $n$ assignments per vertex (`Gap.Packet.plan`, 3678–3744). Mixing the component tables uses their disjoint union (`Table.mixture`, 3442–3499).

The displayed implementation therefore uses at most
$$
\boxed{
2nB=80n^4(m+1)
}
$$
elementary outcomes, including any zero-weight rows retained in the representation.

For the five-agent midpoint example, this gives at most
$$
2\cdot5\cdot10{,}000=100{,}000
$$
elementary outcomes.

This is a bound inferred from the construction. Each agent’s private posterior message takes only finitely many values on that space.

The formal assertion `FiniteSignalAttains` itself requires finiteness without specifying a numerical cardinality. The tree budget depends on the gap index, and the theorem supplies no uniform support bound independent of that index.

## 9. Scope and verification limitations

### What the formal result establishes

`FiniteAttains` (373–376) asserts the existence of a finite probability space and a Bayesian model on it achieving the specified reward.

`FiniteMaximum` (380–384) combines this finite witness with an upper bound over arbitrary probability spaces. Its upper-bound quantifier places no finite-support, symmetry, exchangeability or conditional-independence restriction on competing information structures.

`FiniteSignalAttains` (388–392) additionally requires each private information structure to be generated by the corresponding posterior message. `FiniteAttains.posterior_signals` (394–397) obtains this property from any finite attaining model.

The set `rewards` (8008–8011) collects attainable expected rewards on ordinary sample spaces. `FiniteMaximum.supremum` (8013–8021) first uses the finite witness to establish membership of the proposed maximum in that set. The universal upper bound then supplies the reverse supremum inequality.

This establishes nonvacuity as well as equality with the supremum.

The final declaration `resolution` (8051–8092) quantifies over every odd integer $n\ge3$ and every $\mu\in[0,1]$. It sets $k=\lfloor n/2\rfloor$, proves $n=2k+1$, and establishes the value, finite attainment, unrestricted upper bound, supremum equality, private posterior-message implementation, ceiling characterization, and exact gap optimization.

### Interpretation of variance

The objective uses the realized population mean and divisor $n$, as specified in `question.md`, lines 11–13, and implemented by `mean` and `dispersion` (32–36).

Replacing the divisor $n$ by $n-1$ rescales the result by
$$
\frac n{n-1}.
$$

Centering beliefs on the prior instead produces a different objective,
$$
\mathbb E\left[\frac1n\sum_i(X_i-\mu)^2\right].
$$
Its maximum is $\mu(1-\mu)$, since every posterior has mean $\mu$ and satisfies $X_i^2\le X_i$ almost surely. Full revelation attains that alternative bound.

These observations appear as explanatory comments at lines 8043–8046. The formal theorem concerns the stipulated within-population variance.

### Mathematical and computational limitations

The open-gap solution is an exact bounded optimization with continuous variables. The formal proof establishes existence of a minimum, unrestricted economic sharpness and finite implementation.

It supplies no general elementary closed form for the minimum, computational efficiency guarantee, uniqueness theorem for optimizers, or uniform gap-independent support bound.

Section 7 gives the recursive certificate and the principal estimates supporting its validity. Several extended polynomial comparisons and finite case analyses are summarized there. Their complete formal derivations are in the cited declarations.

### Verification record

The independently computed SHA256 digest of the supplied source matches the specified digest exactly.

```text
86f024c7fa85b027677472a173eebe16896d100a5c7049a9cd2ba268b23631b9
```

Static inspection found no `sorry`, `admit`, custom axiom declaration, `unsafe` declaration or `native_decide` shortcut in the supplied source.

The supplied `compiler.log`, line 25, reports the following axiom dependencies for `resolution`.

```text
propext
Classical.choice
Quot.sound
```

The remaining reported messages are tactic-linter warnings and a platform warning.

The historical Harbor `compiled_only` grade was zero. A separate offline replay was reported to have passed on identical bytes. These are distinct verification records.

This exposition is based on read-only static inspection of the supplied question, Lean source and compiler log, together with independent arithmetic checks of the numerical examples. I did not execute the Lean source, independently replay Comparator, inspect imported libraries or consult external sources.

A compiler pass alone cannot establish that an informal economic interpretation faithfully represents a formal theorem. The correspondence here rests on inspection of the actual objective, model, calibration conditions, quantifiers, finite witnesses and proof dependencies behind `resolution`.

## Conclusion

The formal result establishes an attained maximum for every odd population size of at least three and every binary prior in the stated economic model.

The quadratic identity isolates the loss from the universal ceiling. Exact matching constructions characterize the priors at which this loss vanishes. At small priors, an explicit pooled construction and matching dual inequality give a closed formula.

Inside each remaining open gap, the value is determined by a bounded optimization over mixtures of at most two weighted trees. The recursive price construction extends its supporting inequality to every Bayesian posterior profile, establishing sharpness against arbitrary correlated private information structures.

Together, these arguments determine maximum expected posterior polarization throughout the specified domain and establish finite private-signal attainment.
