# The price of enforcing disclosure constraints after every signal

*Lean checked · Human review pending*

## 1. The question and the result

How much value can a sender lose when disclosure constraints must hold after every signal realization, instead of holding on average across realizations?

The question arises in the constrained Bayesian persuasion model of Yakov Babichenko, Inbal Talgam-Cohen and Konstantin Zabarnyi, *Bayesian Persuasion under Ex Ante and Ex Post Constraints* (2020), particularly Assumption 5.2, Theorem 5.3 and Proposition 5.5, [pp. 13–15](https://arxiv.org/pdf/2012.03272#page=14). The working question asks whether the factor $M^m$, where $m$ counts constraints and $M$ controls the payoff loss from pooling two beliefs, is sharp.

Under the optimal-value interpretation specified below, **the answer is negative for every $m\ge2$ and $M>1$**. The exact replacement bound is attained by a finite persuasion instance with $m+1$ states, a uniform prior, linear constraints and a continuous, convex, piecewise-linear sender payoff.

Set
$$
n=m+1,\qquad a=M^{-1},\qquad h=\lfloor\log_2 n\rfloor.
$$

**Theorem.** Fix an integer $m\ge2$ and a real number $M>1$. Over all admissible instances with feasible ex ante disclosure and strictly positive ex post value,
$$
\boxed{\max\frac{A}{B}=\frac{n}{S_n}<M^m,}
$$
where
$$
S_n=
\begin{cases}
(2^{h+1}-n)a^h+2(n-2^h)a^{h+1},
&1<M\le2,\\[5pt]
\displaystyle\sum_{j=1}^{n-2}a^j+2a^{n-1},
&M>2.
\end{cases}
$$

Here $A$ and $B$ are the optimal ex ante and ex post expected sender payoffs for the same economic primitives.

The proof has two central ideas. First, every finite ex ante feasible policy admits a decomposition into components for which pools of at most $m+1$ posteriors suffice. Second, binary pooling can be organized to protect valuable payoff contributions from repeated losses. A matching construction turns the resulting uniform pooling guarantee into the exact economic bound.

In the matching instance, full revelation achieves the ex ante optimum, while complete concealment is the unique ex post feasible posterior law.

The corresponding principal declarations in the supplied Lean source are `sharp_maximum`, `sharpScore_formula`, `sup_ratios_lt` and `resolution`. Section 9 records the verification checks.

## 2. Economic primitives and the meaning of sharpness

Let $\Omega$ be an arbitrary finite, nonempty state space and let
$$
\Delta(\Omega)=
\left\{x\in\mathbb R^\Omega:
x_i\ge0,\ \sum_{i\in\Omega}x_i=1\right\}.
$$
A prior $p\in\Delta(\Omega)$ represents the receiver's initial beliefs.

A disclosure policy is represented by a Borel probability distribution $\mu$ over posterior beliefs. Writing $X\sim\mu$, Bayes plausibility requires
$$
\mathbb E_\mu[X]=p.
$$
Thus disclosure can redistribute beliefs across signal realizations while preserving their unconditional average.

The sender's reduced-form payoff is a nonnegative, upper semicontinuous function
$$
u:\Delta(\Omega)\longrightarrow\mathbb R_+.
$$
It satisfies, for every $x,y\in\Delta(\Omega)$ and every $\lambda\in[0,1]$,
$$
\lambda u(x)+(1-\lambda)u(y)
\le M u\bigl(\lambda x+(1-\lambda)y\bigr).
\tag{1}
$$

Economically, (1) limits the cost of suppressing information. If two signal realizations induce beliefs $x$ and $y$, replacing them by their conditional average retains at least a fraction $a=1/M$ of their original expected payoff.

There are exactly $m$ continuous convex cost functions
$$
f_i:\Delta(\Omega)\longrightarrow\mathbb R
$$
with real thresholds $c_i$. Define the ex ante value by
$$
A=\sup_{\mu}
\left\{\mathbb E_\mu[u(X)]:
\mathbb E_\mu[X]=p,\ 
\mathbb E_\mu[f_i(X)]\le c_i\ \forall i
\right\}.
$$

For the ex post problem, define the feasible posterior set
$$
F=\{x\in\Delta(\Omega):f_i(x)\le c_i\ \forall i\},
$$
and let
$$
B=\sup_{\mu}
\left\{\mathbb E_\mu[u(X)]:
\mathbb E_\mu[X]=p,\ 
\operatorname{supp}(\mu)\subseteq F
\right\}.
$$

Both suprema range over unrestricted Borel probability laws on the posterior simplex.

The support is topological. A posterior belongs to it when every open neighborhood has positive probability. This definition accommodates continuous as well as discrete signal distributions.

The simplex has a countable basis of open sets, so every Borel probability law assigns probability one to its support. Moreover, continuity of the costs makes $F$ closed. Consequently, ex post feasibility is equivalent here to satisfying all the constraints almost surely.

Ex post feasibility implies ex ante feasibility. Conversely, if an ex ante feasible policy exists, Jensen's inequality gives
$$
f_i(p)\le\mathbb E_\mu[f_i(X)]\le c_i.
$$
Consequently, complete concealment is ex post feasible, although it can be costly.

We restrict attention to instances with a feasible ex ante policy and $B>0$, so the ratio is well defined. Upper semicontinuity on the compact simplex ensures that payoffs are bounded above.

### What sharpness means

There is an important ambiguity in asking whether a disclosure bound is sharp. One might ask about the performance of a particular procedure for converting ex ante policies into ex post policies. Alternatively, one might ask about the ratio of the two optimal values, allowing the sender to redesign disclosure completely.

The theorem answers the latter question. Define
$$
\mathcal R_{m,M}
=
\left\{
\frac AB:
\begin{array}{l}
\text{the instance satisfies the stated assumptions,}\\
\text{an ex ante feasible law exists, and }B>0
\end{array}
\right\}.
$$

The working question is whether
$$
\sup\mathcal R_{m,M}=M^m.
$$

This formulation permits sharpness through a limiting sequence of instances. The theorem establishes the stronger conclusion that $\mathcal R_{m,M}$ has a greatest element, strictly below $M^m$.

**Declaration trace.** `simplex`, `Posterior`, `Problem`, `Problem.mean`, `Problem.supportFeasible`, `Problem.antePayoffs`, `Problem.postPayoffs`, `Problem.A`, `Problem.B` and `ratios` encode these primitives and quantifiers. The support arguments correspond to `ae_support_points` and `Problem.support_of_zero`.

## 3. Reducing arbitrary disclosure policies to finite representations

The first obstacle is that a feasible policy may have infinitely many posterior realizations. The proof needs a finite representation that preserves feasibility exactly, even when constraints bind.

Write
$$
f(x)=(f_1(x),\ldots,f_m(x))
$$
and introduce the truncated hypograph
$$
K=\{(x,f(x),t):
x\in\Delta(\Omega),\ 0\le t\le u(x)\}.
$$

This set records a belief, its true costs and a payoff level that the sender can weakly exceed at that belief.

### Compactness and measurability

The set $K$ is compact. Upper semicontinuity makes the hypograph of $u$ closed, boundedness supplies a common upper ceiling for $t$, and continuity of the cost functions allows their coordinates to be appended through a continuous map.

The distinction between the hypograph and the graph matters. An upper semicontinuous payoff can jump upward, so its graph need not be closed. The truncated hypograph retains the compactness needed below.

Upper semicontinuity also implies Borel measurability because the strict sublevel sets of $u$ are open. The posterior coordinates and cost functions are continuous. Hence the joint vector
$$
\bigl(X,f(X),u(X)\bigr)
$$
is measurable and bounded, so its expectation exists under every Borel probability law on the simplex.

### Exact finite representation

By Carathéodory's theorem, every point in the convex hull of a subset of a $d$-dimensional real vector space can be represented as a convex combination of at most $d+1$ points of that subset.

The underlying argument is elementary. If a convex combination has more than $d+1$ positively weighted points, their augmented coordinate vectors are linearly dependent. Perturbing the weights along a dependence until one vanishes preserves the represented point. Repeating gives the desired support bound.

It follows that $\operatorname{co}(K)$ is compact. Indeed, the combinations of at most $d+1$ points of $K$ form a finite union of continuous images of compact sets.

For any posterior law,
$$
\bigl(\mathbb E[X],\mathbb E[f(X)],\mathbb E[u(X)]\bigr)
\in\operatorname{co}(K).
\tag{2}
$$

To see this, suppose the expectation lay outside the compact convex hull. The finite-dimensional separation theorem would provide a linear functional $L$ and a real number $b$ such that
$$
L(z)\le b
\quad\text{for every }z\in\operatorname{co}(K),
$$
while
$$
L\bigl(\mathbb E[X],\mathbb E[f(X)],\mathbb E[u(X)]\bigr)>b.
$$

Every realized vector belongs to $K$. Taking expectations of the first inequality and using linearity contradicts the second.

Now fix an ex ante feasible law. By (2), there are finitely many beliefs $x_j$, probability weights $w_j$, and numbers $0\le t_j\le u(x_j)$ such that
$$
\sum_jw_jx_j=p,\qquad
\sum_jw_jf(x_j)=\mathbb E[f(X)],
$$
and
$$
\sum_jw_jt_j=\mathbb E[u(X)].
$$

Replacing each $t_j$ by $u(x_j)$ weakly increases the objective while preserving every cost moment and the prior. Every ex ante feasible law therefore admits a finite ex ante feasible replacement with at least its payoff.

At this stage the finite support bound can depend on the number of states. The next reduction removes that dependence from the economic comparison.

**Declaration trace.** `Problem.bounded_u`, `Problem.closed_hypograph`, `Problem.cap`, `Problem.compact_cap`, `thin_moments`, `compact_finite_hull`, `Problem.measurable_data`, `Problem.integrable_data`, `Problem.mean_mem` and `Problem.cap_to_post`.

## 4. Why pools of at most $m+1$ posteriors suffice

Fix a finite ex ante feasible policy with weights $w_j$ and beliefs $x_j$. Let
$$
g_j=f(x_j),\qquad b=\sum_jw_jg_j\le c,
$$
where vector inequalities hold coordinatewise.

Consider the polytope
$$
\mathcal W(b)=
\left\{v\ge0:
\sum_jv_j=1,\quad
\sum_jv_jg_j=b
\right\}.
$$

Every weight vector in this polytope has the same expected costs as the original policy.

Suppose $w$ has more than $m+1$ positive coordinates. The corresponding vectors
$$
(1,g_j)\in\mathbb R^{m+1}
$$
are linearly dependent. Hence there exists a nonzero direction $d$, supported on those coordinates, satisfying
$$
\sum_jd_j=0,\qquad \sum_jd_jg_j=0.
$$

The first equality ensures that $d$ has both positive and negative entries. Consequently, one can move in either direction until a positive weight first reaches zero. For suitable $r,t>0$, both
$$
w^-=w-rd,\qquad w^+=w+td
$$
belong to $\mathcal W(b)$ and have smaller supports. Moreover,
$$
w=\frac{t}{r+t}w^-+\frac{r}{r+t}w^+.
\tag{3}
$$

Iterating this construction decomposes $w$ into a convex combination
$$
w=\sum_\ell\alpha_\ell v^\ell,
$$
where each $v^\ell$ is a probability vector supported on at most $m+1$ inputs and satisfies
$$
\sum_jv_j^\ell g_j=b.
$$

The indispensable point is that these component distributions may have different posterior means. Define
$$
z_\ell=\sum_jv_j^\ell x_j.
$$
There is no requirement that $z_\ell=p$ individually.

Convexity gives
$$
f_i(z_\ell)
\le \sum_jv_j^\ell f_i(x_j)
=b_i\le c_i.
$$
Each component can therefore be replaced by a single ex post feasible posterior $z_\ell$.

Recombination restores Bayes plausibility:
$$
\sum_\ell\alpha_\ell z_\ell
=\sum_jw_jx_j=p.
$$

Suppose pooling any collection of at most $n=m+1$ beliefs guarantees a payoff fraction $\rho>0$. Then
$$
u(z_\ell)\ge
\rho\sum_jv_j^\ell u(x_j).
$$
Averaging over components yields
$$
\sum_\ell\alpha_\ell u(z_\ell)
\ge \rho\sum_jw_ju(x_j).
\tag{4}
$$

This proves that a local pooling guarantee extends to every finite ex ante policy. Section 3 extends it to arbitrary posterior laws.

The separation of cost preservation from prior preservation is what makes the final bound independent of $|\Omega|$. Requiring every component to preserve the original prior would introduce additional moment equations.

The $m+1$ bound concerns the size of each pool in the decomposition. Different instances may admit smaller pools, and the recombined ex post policy may have more than $m+1$ support points.

**Declaration trace.** `moment_direction`, `vanishing_step`, `convex_between_shifts`, `sparse_moments` and `finite_upgrade`. The supplied source implements the decomposition through induction on membership in a convex target containing both the posterior mean and the guaranteed payoff.

## 5. Optimal binary pooling

We now determine a uniform fraction of payoff that can always be retained while pooling at most $n$ beliefs.

### The binary pooling operation

For two beliefs with nonnegative masses $r,s$, their pooled belief is
$$
z=\frac{rx+sy}{r+s}
$$
when $r+s>0$. Multiplying (1) by the total mass gives
$$
(r+s)u(z)\ge a\bigl(ru(x)+su(y)\bigr).
\tag{5}
$$

The same operation preserves unnormalized belief mass and weakly lowers each total cost:
$$
(r+s)z=rx+sy
$$
and
$$
(r+s)f_i(z)\le rf_i(x)+sf_i(y).
$$

When both masses vanish, all three requirements hold trivially for any choice of $z$ in the simplex.

### The binary-tree score

Repeated pooling can be represented by a rooted full binary tree, with one original contribution at each leaf and one pooling operation at each internal node.

An original contribution $w_ju(x_j)$ at depth $d_j$ receives a guaranteed multiplier $a^{d_j}$. Thus a particular tree and assignment of contributions give the lower bound
$$
\sum_j a^{d_j}w_ju(x_j)
$$
on the total payoff after pooling.

For $k\ge1$, define
$$
S_k=\max_T\sum_{\ell\in\operatorname{Leaves}(T)}
a^{d_\ell},
$$
where the maximum ranges over rooted full binary trees with exactly $k$ leaves and $d_\ell$ denotes the depth of leaf $\ell$.

The score maximizes the **unweighted sum of leaf discounts**. It determines the best uniform guarantee obtainable from these tree discounts when contributions can be assigned to leaves. Particular collections of unequal contributions may admit better pooling arrangements.

Examining the two subtrees at the root gives
$$
S_0=0,\qquad S_1=1,
$$
and, for $k\ge2$,
$$
S_k=a\max_{1\le i<k}(S_i+S_{k-i}).
\tag{6}
$$

The zero entry is a convention that will also be useful in the matching construction.

### Assigning valuable contributions to favorable subtrees

We claim that every collection of at most $k$ inputs, with arbitrary nonnegative masses, can be pooled while retaining at least $S_k/k$ of its original total payoff.

The claim is immediate for $k=1$. For the inductive step, choose an optimal split $i+j=k$ in (6), ordering the children so that
$$
\frac{S_i}{i}\ge\frac{S_j}{j}.
$$

Assign the $i$ largest weighted payoff contributions to the first child and the remaining contributions to the second. If fewer than $k$ inputs are present, fill the unused places with zero-mass contributions.

Let $X$ and $Y$ denote the respective sums of original weighted payoffs. The assignment ensures
$$
\frac Xi\ge\frac Yj,
$$
or equivalently,
$$
jX\ge iY.
$$

By induction within each subtree and then (5), the final total payoff is at least
$$
a\left(\frac{S_i}{i}X+\frac{S_j}{j}Y\right).
$$

The difference between this expression and the desired guarantee is
$$
\begin{aligned}
& a\left(\frac{S_i}{i}X+\frac{S_j}{j}Y\right)
-\frac{S_k}{k}(X+Y)\\[3pt]
&\qquad=
\frac{a}{i+j}
\left(\frac{S_i}{i}-\frac{S_j}{j}\right)(jX-iY)
\ge0,
\end{aligned}
$$
where the equality uses (6).

This establishes the claim, including collections smaller than the stated capacity.

For equal positive contributions, the retained fraction certified by any tree is exactly its total discount divided by $k$. Hence no larger uniform fraction can be certified by the leaf-discount calculation alone. Section 7 establishes that this limitation is also attained by an admissible economic instance.

For unequal contributions, an alternative tree can yield a stronger guarantee. For example, take $a=2/3$, $k=4$, and contributions
$$
\left(\frac34,\frac1{12},\frac1{12},\frac1{12}\right).
$$
A balanced tree gives the lower bound $4/9$. A comb placing the largest contribution at depth one gives
$$
\frac34a+\frac1{12}a^2+\frac2{12}a^3
=\frac{95}{162}>\frac12.
$$
The distinction concerns the lower bounds obtained from repeated applications of (5). The pooled posterior itself is always the weighted average of the original beliefs.

### From pooling to optimal values

Combining the uniform pooling guarantee with (4), every achievable ex ante payoff $v$ admits an ex post payoff of at least $S_n v/n$. Hence
$$
B\ge\frac{S_n}{n}A,
\qquad
\frac AB\le\frac n{S_n}.
\tag{7}
$$

The passage to suprema is valid without assuming the existence of an ex ante optimizer. For every achievable $v$, the transfer implies
$$
v\le\frac{nB}{S_n},
$$
so the same inequality holds for its supremum.

The constructed ex post laws are mixtures of feasible point masses. More generally, continuity of costs makes every strict violation set
$$
\{x:f_i(x)>c_i\}
$$
open. A law assigning zero probability to such a set cannot have a support point inside it. This establishes feasibility throughout the topological support.

**Declaration trace.** `PoolRules.merge`, `CanPool.join`, `ScoreSpec`, `top_partition`, `split_rate_le`, `score_pool`, `Problem.retains_score`, `Problem.realizable_hull`, `Problem.support_of_zero`, `Problem.transfer`, `Problem.ratio_le` and `sharp_upper`. The supplied source characterizes the score through its recursion and attaining splits. The binary-tree interpretation explains that characterization.

## 6. Solving the recursion and establishing the strict gap

The optimal tree score has two regimes, separated by $a=1/2$, equivalently $M=2$.

For $a>1/2$, a balanced tree attains the optimal score. For $a<1/2$, a comb attains it. At $a=1/2$, every full binary tree attains the same score.

### The balanced regime, $a>1/2$

For each integer $h\ge0$, define the affine function
$$
L_h(k)=(2^{h+1}-k)a^h+
2(k-2^h)a^{h+1}.
$$

For $2^h\le k\le2^{h+1}$, this is the score of a tree obtained by splitting $k-2^h$ leaves of a complete depth-$h$ tree. The resulting tree has
$$
2^{h+1}-k
$$
leaves at depth $h$ and
$$
2(k-2^h)
$$
leaves at depth $h+1$.

To verify optimality, observe that
$$
L_{h+1}(k)-L_h(k)
=(1-a)(2a-1)a^h(2^{h+1}-k).
\tag{8}
$$

When $a>1/2$, the coefficient of $2^{h+1}-k$ is strictly positive. The difference is positive below the dyadic boundary, zero at the boundary and negative above it.

Consequently, for fixed $k$, the line corresponding to the dyadic interval containing $k$ is a minimum of all the affine extensions. More precisely, if
$$
2^h\le k\le2^{h+1},
$$
then
$$
L_h(k)\le L_j(k)\qquad\text{for every }j\ge0.
$$

Let
$$
D_k=\min_{j\ge0}L_j(k)
$$
for positive integers $k$.

The identity
$$
L_{h+1}(i+j)=a\bigl(L_h(i)+L_h(j)\bigr)
$$
implies
$$
D_{i+j}\ge a(D_i+D_j).
$$

Indeed, choose $h$ so that
$$
2^{h+1}\le i+j<2^{h+2}.
$$
Then
$$
\begin{aligned}
D_{i+j}
&=L_{h+1}(i+j)\\
&=a\bigl(L_h(i)+L_h(j)\bigr)\\
&\ge a(D_i+D_j).
\end{aligned}
$$

Equality holds for the split
$$
i=\lfloor k/2\rfloor,\qquad j=\lceil k/2\rceil,
$$
because both children lie in the preceding dyadic interval, including its endpoints.

Together with $D_1=1$, this verifies (6). Thus, for $h=\lfloor\log_2 k\rfloor$,
$$
S_k=(2^{h+1}-k)a^h+
2(k-2^h)a^{h+1}.
$$

### The threshold, $a=1/2$

At $a=1/2$, the right-hand side of (8) is identically zero. Direct substitution gives
$$
L_h(k)=1
$$
for every $h$ and $k$.

In fact, every full binary tree has total discount one. A one-leaf tree has score one, and joining any two trees of score one gives
$$
\frac12(1+1)=1.
$$
Induction on the tree therefore proves the claim.

Consequently,
$$
S_k=1\qquad(k\ge1).
$$

The balanced formula remains valid at $a=1/2$, which explains the weak inequality $1<M\le2$ in the theorem.

### The comb regime, $a<1/2$

Define
$$
C_1=1,\qquad C_{k+1}=a(1+C_k).
$$
This corresponds to a tree obtained by repeatedly joining a single leaf to the preceding tree.

Induction gives $C_k\le1$. We verify that
$$
a(C_i+C_j)\le C_{i+j}
\qquad(i,j\ge1).
\tag{9}
$$

For $i=1$, equality follows from the recursion. Given (9) for $i$, use
$$
\begin{aligned}
C_{i+1}+C_j
&=a(1+C_i)+C_j\\
&\le1+a(C_i+C_j)\\
&\le1+C_{i+j}.
\end{aligned}
$$

The first inequality follows from
$$
(1-a)(1-C_j)\ge0.
$$
Multiplying by $a$ completes the induction.

The split $1+(k-1)$ attains equality, establishing (6). Expanding the recursion gives
$$
S_k=C_k=\sum_{j=1}^{k-2}a^j+2a^{k-1}
\qquad(k\ge2).
$$

These regimes yield the theorem's closed form.

### Why the improvement over $M^m$ is uniform

The strict improvement follows directly from the score interpretation.

A comb with $n\ge3$ leaves has depths
$$
1,2,\ldots,n-2,n-1,n-1.
$$

Every corresponding discount is at least $a^{n-1}$, and at least one is strictly greater because $0<a<1$. Since $S_n$ maximizes the total discount over all tree shapes,
$$
S_n\ge\sum_{j=1}^{n-2}a^j+2a^{n-1}
>na^{n-1}.
$$

Combining this with (7) gives
$$
\sup\mathcal R_{m,M}
\le\frac n{S_n}
<a^{-(n-1)}
=M^m.
\tag{10}
$$

The intervening bound depends only on $m$ and $M$. It rules out even a sequence of admissible ratios converging to $M^m$.

The supplied Lean source also develops an independent proof of the strict gap through the comb guarantee
$$
R_0=1,\qquad
R_{k+1}=a\left(R_k+\frac{1-R_k}{k+2}\right).
$$

For a pool of at most $k+2$ inputs, the largest weighted payoff contribution accounts for at least $1/(k+2)$ of total payoff. Placing it at the shallowest leaf and recursively pooling the others yields this guarantee.

The source derives
$$
a^k\le R_k\le1,
\qquad R_k>a^k\quad(k\ge2),
$$
and therefore
$$
\sup\mathcal R_{m,M}\le\frac1{R_m}<M^m.
$$
This argument establishes the strict gap independently of the closed-form optimal score.

**Declaration trace.** `levelLine_diff`, `levelLine_min`, `levelLine_join`, `balancedScore_spec`, `combTotal_join`, `chainScore_spec`, `sharpScore_spec`, `sharpScore_formula`, `combRate_spec`, `comb_pool`, `comb_inverse_lt` and `sup_ratios_lt`.

## 7. Constructing an instance that attains the bound

The remaining task is to show that no universally better comparison than (7) is possible.

Take $n=m+1$ states indexed by $0,\ldots,m$, with uniform prior
$$
p_i=\frac1n.
$$
Impose the linear constraints
$$
f_i(x)=x_0-x_i\le0,\qquad i=1,\ldots,m.
\tag{11}
$$

### Why ex post feasibility forces complete concealment

Every Bayes-plausible policy satisfies the constraints ex ante with equality, since
$$
\mathbb E[X_0-X_i]=p_0-p_i=0.
$$

Ex post, the posterior probability of state $0$ must be weakly smaller than every other coordinate. Hence an ex post feasible law satisfies
$$
X_i-X_0\ge0\quad\text{almost surely}
$$
for every $i=1,\ldots,m$.

Bayes plausibility and the uniform prior imply
$$
\mathbb E[X_i-X_0]=0.
$$

A nonnegative random variable with zero expectation vanishes almost surely. Consequently,
$$
X_i=X_0\quad\text{almost surely}
$$
for every $i$.

There are finitely many coordinates, so these equalities hold simultaneously with probability one. Since the coordinates sum to one,
$$
X_0=X_1=\cdots=X_m=\frac1n
\quad\text{almost surely}.
$$

Thus **complete concealment is the unique ex post feasible posterior law**.

The constraints leave the sender entirely unrestricted under ex ante enforcement and eliminate every informative posterior law under ex post enforcement. To attain the proposed bound, it remains to construct a payoff satisfying (1) for which full revelation has value one and concealment has value $S_n/n$.

### A payoff built from feasible linear offers

Define the set of coefficient vectors
$$
\mathcal O=
\left\{w\in\mathbb R^n:
w_i\ge-1\ \forall i,\quad
\sum_{i\in T}w_i\le S_{|T|}
\ \forall T\subseteq\Omega
\right\},
$$
and let
$$
u(x)=\max_{w\in\mathcal O}x\cdot w.
\tag{12}
$$

Each vector $w$ describes a linear payoff offer across states. The sender receives the value of the best available offer at the posterior $x$.

Singleton restrictions imply
$$
w_i\le S_1=1.
$$
Thus $\mathcal O$ is a closed, bounded polytope.

It is nonempty and contains a strictly positive constant offer. Indeed, induction using (6) gives
$$
S_k\ge ka^k.
$$

For the induction step, use
$$
S_{k+1}\ge a(S_k+1)
\ge a(ka^k+a^k)
=(k+1)a^{k+1},
$$
where $a^k\le1$.

Since $k\le n$,
$$
ka^n\le ka^k\le S_k,
$$
so the vector with every coordinate equal to $a^n$ is feasible. Consequently,
$$
0<a^n\le u(x)\le1
$$
on the simplex. Negative auxiliary coefficients do not generate negative sender payoffs.

The maximum in (12) exists by compactness. As a maximum of linear forms, $u$ is convex.

It is also continuous and piecewise linear. One way to see this is that a linear functional on a nonempty compact polytope achieves its maximum at a vertex, and the polytope has finitely many vertices.

The supplied Lean source follows a related direct argument. It selects a representative for each realizable collection of binding inequalities. If a maximizer $w$ and another feasible offer $v$ share those binding inequalities, then a sufficiently short extrapolation
$$
w+t(w-v),\qquad t>0,
$$
remains feasible. A strictly inferior value at $v$ would produce a strictly higher value at the extrapolated offer, contradicting maximality. Thus finitely many representatives suffice to express $u$ as a maximum of linear forms.

### Verifying the global pooling assumption

Take any $v,w\in\mathcal O$ and define
$$
z_i=a\max\{v_i,w_i\}.
$$

The coordinate lower bounds are preserved because
$$
z_i\ge-a\ge-1.
$$

For any subset $T$, partition it into
$$
L=\{i\in T:v_i\ge w_i\},
\qquad
R=\{i\in T:w_i>v_i\}.
$$

Then
$$
\begin{aligned}
\sum_{i\in T}z_i
&=a\left(\sum_{i\in L}v_i+\sum_{i\in R}w_i\right)\\
&\le a(S_{|L|}+S_{|R|})\\
&\le S_{|T|}.
\end{aligned}
$$

The last inequality follows from (6) when both parts are nonempty. If one part is empty, it follows from $S_0=0$, $S_k\ge0$ and $a<1$.

Thus $z\in\mathcal O$.

Choose $v$ and $w$ maximizing (12) at $x$ and $y$, respectively. Because posterior coordinates are nonnegative,
$$
x\cdot z\ge au(x),\qquad y\cdot z\ge au(y).
$$

It follows that
$$
\begin{aligned}
u(\lambda x+(1-\lambda)y)
&\ge(\lambda x+(1-\lambda)y)\cdot z\\
&\ge a\bigl(\lambda u(x)+(1-\lambda)u(y)\bigr).
\end{aligned}
$$

This verifies (1) for every posterior pair and mixing weight. The same recursion that governs the upper bound makes the matching payoff admissible.

### Computing the ex ante value

At every pure belief $e_i$, consider the offer paying $1$ in state $i$ and $-1$ elsewhere.

The singleton restrictions hold. Every subset containing at least two states has a nonpositive total under this offer, so its subset restriction also holds.

Hence the offer is feasible and
$$
u(e_i)=1.
$$

Full revelation induces each pure belief with probability $1/n$. It is ex ante feasible and achieves the global payoff ceiling. Therefore
$$
A=1.
$$

### Computing the ex post value

Complete concealment is the unique ex post feasible posterior law, so
$$
B=u(p).
$$

The offer restriction for the full state space gives
$$
u(p)=\frac1n\max_{w\in\mathcal O}\sum_iw_i
\le\frac{S_n}{n}.
$$

For the reverse inequality, apply the pooling guarantee of Section 5 to the $n$ pure beliefs, each with mass $1/n$. Their average is $p$, and their original total payoff is one. Hence
$$
u(p)\ge\frac{S_n}{n}.
$$

Consequently,
$$
B=u(p)=\frac{S_n}{n}>0.
\tag{13}
$$

The constructed instance achieves
$$
\frac AB=\frac n{S_n}.
$$

Together with (7) and (10), this proves the theorem.

### The affine bound used in the Lean source

The uniqueness argument above gives a direct economic explanation of the construction. The supplied Lean proof of `extremal_post` obtains the same value through an affine upper bound, without separately establishing uniqueness.

For an ex post feasible posterior $x$, we have $x_i\ge x_0$ for every state. For any feasible offer,
$$
\begin{aligned}
x\cdot w
&=\sum_i(x_i-x_0)w_i+x_0\sum_iw_i\\
&\le\sum_i(x_i-x_0)+x_0S_n\\
&=1+x_0(S_n-n).
\end{aligned}
$$

Maximizing over offers preserves this affine upper bound. Every ex post feasible law therefore satisfies
$$
\mathbb E[u(X)]
\le1+\mathbb E[X_0]\, (S_n-n)
=\frac{S_n}{n}.
$$

For unrestricted Borel laws, this integration step uses the fact that almost every realization lies in the topological support. The complement of the support is covered by countably many open basis elements of measure zero.

Finally, transferring the full-revelation payoff through the universal guarantee yields an ex post feasible law with payoff at least $S_n/n$, establishing equality and attainment.

**Declaration trace.** `offers`, `envelope`, `ScoreSpec.floor_bound`, `ScoreSpec.constant_offer`, `ScoreSpec.vertex_offer`, `ScoreSpec.max_offer`, `ScoreSpec.envelope_pair`, `ScoreSpec.envelope_convex`, `ScoreSpec.envelope_piecewise`, `ScoreSpec.envelope_continuous`, `ScoreSpec.envelope_min_bound`, `ae_support_points`, `Problem.affine_mean_bound`, `extremalProblem`, `extremal_ante`, `extremal_post` and `sharp_maximum`.

## 8. Example and economic implications

### Two constraints

With two constraints, $n=3$. There is only one full binary tree shape up to exchanging children, giving
$$
S_3=a+2a^2.
$$

Accordingly,
$$
\boxed{\max\frac AB=\frac{3M^2}{M+2}.}
$$

For example, take $M=3$. The matching instance has three equiprobable states and constraints
$$
x_0\le x_1,\qquad x_0\le x_2.
$$

Its score is
$$
S_3=\frac13+\frac29=\frac59.
$$

Full revelation and complete concealment give the respective optimal values
$$
A=1,\qquad B=\frac5{27},
$$
and therefore
$$
\frac AB=\frac{27}{5}=5.4.
$$

The proposed factor $M^2$ equals $9$.

This calculation is an exact specialization of the general result, corresponding to `ScoreSpec.three` and `two_constraints` in the supplied source.

### Growth with the number of constraints

The general result also changes the economic interpretation of adding constraints.

For fixed $1<M<2$, the balanced tree has leaves at depths $h$ and $h+1$, where $h=\lfloor\log_2 n\rfloor$. Its average discount therefore satisfies
$$
a^{h+1}\le\frac{S_n}{n}\le a^h.
$$

Taking reciprocals gives
$$
M^h\le\frac n{S_n}\le M^{h+1}.
$$

Since $2^h\le n<2^{h+1}$, it follows that
$$
\frac n{S_n}=\Theta\left(n^{\log_2 M}\right).
$$

At $M=2$, every full binary tree has score one, so the worst-case ratio is exactly
$$
\frac n{S_n}=n.
$$

For fixed $M>2$, the comb score satisfies
$$
S_n=\sum_{j=1}^{n-2}a^j+2a^{n-1}
\longrightarrow\frac{a}{1-a}
=\frac1{M-1}.
$$

Thus
$$
\frac n{S_n}\sim(M-1)n.
$$

The three regimes can be summarized as follows.

| Payoff parameter | Worst-case ratio as $n=m+1$ grows |
|---|---:|
| $1<M<2$ | $\Theta(n^{\log_2 M})$ |
| $M=2$ | $n$ exactly |
| $M>2$ | $\sim(M-1)n$ |

For every fixed $M>1$, the exact worst-case ratio grows at most linearly in the number of constraints. This is substantially smaller than the exponential benchmark $M^m$.

These asymptotic statements are analytic consequences of the closed-form score. They are derived here separately from the supplied Lean declarations.

## 9. Scope, attribution and verification limits

The economic question and benchmark are attributed to Yakov Babichenko, Inbal Talgam-Cohen and Konstantin Zabarnyi, *Bayesian Persuasion under Ex Ante and Ex Post Constraints* (2020). This exposition reconstructs the argument in the supplied Lean source, culminating in `resolution`. It makes no claim of historical priority.

The result concerns unrestricted Borel posterior distributions, a common prior, continuous convex disclosure costs and the stated global pairwise condition on sender payoffs.

The comparison allows the sender to optimize disclosure separately under the two enforcement regimes. It does not separately establish a theorem about signal kernels, receiver incentive constraints, computational efficiency or the approximation ratio of a prescribed conversion algorithm. Changing those requirements can change the underlying question.

The proof is analytic throughout. No simulation or numerical extrapolation is used as evidence for the theorem.

The supplied Lean source states a greatest-element result, the corresponding supremum identity, the strict uniform gap and the closed-form score. The declaration references throughout this manuscript identify the intended correspondence between the mathematical argument and that source.

Several explanatory observations are developed directly in this exposition, including the binary-tree interpretation of the recursion, the short proof of the strict gap using leaf depths, the uniqueness of complete concealment in the matching instance and the asymptotic growth rates.

### Prior work and verification

[Yakov Babichenko, Inbal Talgam-Cohen and Konstantin Zabarnyi](https://arxiv.org/pdf/2012.03272v2#page=14) proved the general bound and gave the matching example at M = 2 with a uniform prior and coordinate constraints. Their tightness result for a particular conversion algorithm concerns a different ratio. The result here optimizes both policies and establishes the attained maximum across the parameter range.

The binary tree objective is the uniform-weight case of exponential prefix coding. See [Michael B. Baer, §I](https://arxiv.org/abs/cs/0701011). The economic argument links that score to disclosure and constructs a payoff attaining the bound.

The uniform-prior construction appears in Appendix E, Proposition 5.5(3) of the source paper. [Baer’s generalized Huffman analysis](https://arxiv.org/pdf/cs/0702059) treats the underlying discounted tree optimization. [Dilworth, Howard and Roberts](https://arxiv.org/abs/math/0011239) connect code lengths to additive approximate convexity. This comparison uses a multiplicative pooling condition.

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.
