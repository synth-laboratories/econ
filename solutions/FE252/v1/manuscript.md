# Fair selection under monotone hazard rates
## A counterexample to simultaneous constant-factor approximation

*Research note · FE-252*

### Abstract

Consider a Bayesian selection problem in which an intermediary designs independent local experiments about candidates’ values, and a receiver selects the candidate with the highest posterior expected value. Fairness is evaluated through the lower-tail sums of candidates’ ex ante expected utilities. Each lower-tail sum has its own optimal signaling benchmark.

**There is no universal constant-factor approximation to all these benchmarks simultaneously.** For every number $n\ge 2$ of candidates, the construction below gives an instance with independent, absolutely continuous, monotone-hazard-rate distributions supported on $[1,2]$ for which any simultaneous approximation factor $C\ge 1$ must satisfy
$$
C\ge \frac{n-1}{128}.
$$
This is the quantitative bound stated in the supplied Lean development. Retaining a tighter intermediate inequality gives the stronger mathematical bound
$$
C\ge \frac{n-1}{64}.
$$

The proof exploits the receiver’s option to select a distinguished candidate whose prior mean is close to the common upper bound. This option imposes a common constraint on the expected utilities attainable by all other candidates. Carefully designed binary experiments allow different fairness benchmarks to use that constraint in different ways. Geometrically separated upper endpoints make the resulting benchmark requirements incompatible with any single policy of constant approximation quality.

## 1. Economic environment and the question

There are $n\ge 2$ candidates, indexed by a finite set $N$. Candidate $a$ has a privately realized value $v_a$ drawn from a known probability distribution $\mu_a$. Values are mutually independent, although their distributions may differ.

For some finite $V>1$, every distribution is absolutely continuous with respect to Lebesgue measure, assigns probability one to $[1,V]$, and satisfies the continuous monotone-hazard-rate (MHR) condition. Writing
$$
S_a(x)=\Pr(v_a>x)
$$
for its survival function, the condition requires that the positive domain
$$
\{x\in\mathbb R:S_a(x)>0\}
$$
be convex and that $\log S_a$ be concave there.

The intermediary commits ex ante to an information policy. A policy consists of a public lottery over signaling schemes, drawn independently of the values. After observing the values, the intermediary implements the selected scheme through its prescribed local experiments.

Conditional on the publicly announced scheme, candidate $a$'s signal is drawn from a probability kernel depending only on $v_a$. These local draws are conditionally independent given the values.

The receiver observes the realized scheme and the entire signal vector. The receiver must select exactly one candidate and maximizes expected selected value. Randomized tie-breaking among exact posterior maximizers is permitted. Any such randomization depends only on the receiver’s observable information and independent auxiliary randomness.

Measurable signal spaces and randomization are allowed whenever the relevant conditional expectations and utilities are well defined.

Let $A$ denote the selected candidate. Candidate $a$'s ex ante utility is
$$
U_a=\mathbb E[v_a\mathbf 1\{A=a\}].
$$
Thus utility accounts for both the probability of selection and the value conditional on selection.

For a utility vector $U$, define
$$
L_k(U)=
\min_{\substack{T\subseteq N\\ |T|=k}}
\sum_{a\in T}U_a,
\qquad k=1,\ldots,n.
$$
This equals the sum of the $k$ smallest coordinates of $U$. In particular, $L_1$ measures the welfare of the worst-off candidate, while $L_n$ measures aggregate welfare.

Let $F(\mu)$ be the set of utility vectors achievable by admissible policies, and define
$$
\operatorname{OPT}_k(\mu)
=\sup_{U\in F(\mu)}L_k(U).
$$

The question asks whether there is a finite absolute constant $C\ge1$ such that every admissible instance admits some $U\in F(\mu)$ satisfying
$$
L_k(U)\ge \frac{\operatorname{OPT}_k(\mu)}{C}
\qquad (k=1,\ldots,n).
$$

Two features of the quantifiers are essential.

First, the benchmark may choose a different policy for every $k$, whereas the approximating policy must serve every $k$.

Second, the public lottery is averaged into the utility vector before its coordinates are sorted. Consequently, lotteries can improve fairness by distributing opportunities across candidates.

There is no common bound on $n$ or $V$, and no computational efficiency requirement.

### Main theorem

For every $n\ge2$, there exists an instance with $n$ independent, absolutely continuous MHR candidate values supported on $[1,2]$ such that every simultaneous approximation factor $C\ge1$ satisfies
$$
\boxed{C\ge\frac{n-1}{128}.}
$$

In particular, no universal constant-factor approximation exists.

The proof below also establishes the stronger bound $C\ge(n-1)/64$ for the same instances. Section 7 explains the difference between this refinement and the constant in the supplied Lean theorem.

## 2. The obstruction in economic terms

Write $m=n-1$. Designate one candidate by $\star$, and index the remaining candidates, called challengers, by
$$
i=0,\ldots,m-1.
$$

The distinguished candidate has upper endpoint $2$ and prior mean $2-s$, where $s>0$ is small. Challenger $i$ has upper endpoint $2-d_i$, where
$$
s\le d_i\le\frac1{16}.
$$
The gaps $d_i$ decrease geometrically with the index.

Because the receiver can always select the distinguished candidate, the expected value obtained under an optimal response to any information policy must be at least $2-s$. Selecting challenger $i$ entails a shortfall of at least $d_i$ relative to the common upper bound of two.

The receiver’s expected shortfall therefore constrains the total amount of challenger selection, with a larger cost attached to candidates whose upper endpoints are lower.

The proof establishes two facts.

First, every feasible policy satisfies the common budget
$$
\sum_{i=0}^{m-1}d_iU_i\le 2s.
\tag{1}
$$

Second, for each challenger $i$, there exists an admissible experiment giving that challenger utility at least
$$
\frac{s}{8d_i},
\tag{2}
$$
while preserving substantial utility for the distinguished candidate.

Each challenger can therefore receive utility on the order of the entire available budget divided by its own gap. Public lotteries over these experiments generate large separate lower-tail benchmarks.

The central comparison will be
$$
\underbrace{\sum_{r=0}^{m-1}d_rL_{r+1}(U)}_{\displaystyle\le4s}
\qquad\text{and}\qquad
\underbrace{\sum_{r=0}^{m-1}d_r
\operatorname{OPT}_{r+1}(\mu)}_{\displaystyle\ge ms/16}.
$$

The first bound holds for every single feasible utility vector. The second bound exploits the ability to choose a separate policy for each rank.

Geometric separation makes both estimates possible. It limits how heavily any individual challenger contributes to the weighted sum of lower-tail requirements, while allowing every separate benchmark to demand a substantial share of the common budget.

A simultaneous approximation must reconcile these two estimates. Their ratio grows linearly with the number of challengers.

## 3. Construction of the prior distributions

Choose
$$
d_i=2^{-(i+4)},\qquad s=2^{-(m+4)}.
$$
These parameters satisfy
$$
0<s\le d_i\le\frac1{16},
\qquad
2d_j\le d_i\quad\text{whenever }i<j.
\tag{3}
$$

Indeed, consecutive gaps differ by a factor of two, and $s$ is half the smallest challenger gap.

### 3.1 A family of continuous MHR distributions

Consider a distribution with parameters $1<c<b$ and $0<p<1$. Place probability mass $p$ uniformly on $(1,c]$ and the remaining mass $1-p$ uniformly on $(c,b]$. Its density is
$$
f(x)=
\begin{cases}
\dfrac{p}{c-1},&1<x\le c,\\[6pt]
\dfrac{1-p}{b-c},&c<x\le b,\\[6pt]
0,&\text{otherwise}.
\end{cases}
$$

Suppose the density increases weakly across the cut,
$$
\frac{p}{c-1}\le \frac{1-p}{b-c}.
\tag{4}
$$

The resulting probability law is absolutely continuous and supported on $[1,b]$. Its survival function is
$$
S(x)=
\begin{cases}
1,&x\le1,\\[4pt]
1-p+\dfrac{p}{c-1}(c-x),&1<x\le c,\\[8pt]
\dfrac{1-p}{b-c}(b-x),&c<x\le b,\\[8pt]
0,&x>b.
\end{cases}
$$

The survival function is continuous and piecewise affine. Its consecutive slopes up to $b$ are
$$
0,\qquad -\frac{p}{c-1},\qquad
-\frac{1-p}{b-c}.
$$
Condition (4) makes these slopes weakly decreasing. Hence survival is concave on $(-\infty,b]$.

Its positive domain is the convex interval $(-\infty,b)$. For any $x,y<b$ and $\lambda\in[0,1]$, concavity gives
$$
S(\lambda x+(1-\lambda)y)
\ge \lambda S(x)+(1-\lambda)S(y)>0.
$$
Monotonicity and concavity of the logarithm then imply
$$
\begin{aligned}
\log S(\lambda x+(1-\lambda)y)
&\ge
\log\bigl(\lambda S(x)+(1-\lambda)S(y)\bigr)\\
&\ge
\lambda\log S(x)+(1-\lambda)\log S(y).
\end{aligned}
$$

Thus the distribution satisfies the specified MHR condition. The survival function vanishes at and above $b$, consistently with log-concavity on its positive domain.

### 3.2 The distinguished candidate and the challengers

Use the preceding family with the following parameters.

| Candidate | Cut $c$ | Upper endpoint $b$ | Lower-interval mass $p$ |
|---|---:|---:|---:|
| Distinguished $\star$ | $2-s$ | $2$ | $s$ |
| Challenger $i$ | $2-2d_i$ | $2-d_i$ | $1/2$ |

For the distinguished candidate, the two densities are
$$
\frac{s}{1-s}
\quad\text{and}\quad
\frac{1-s}{s}.
$$
Since $0<s\le1/16$, the first density is smaller than the second.

For challenger $i$, the corresponding densities are
$$
\frac1{2(1-2d_i)}
\quad\text{and}\quad
\frac1{2d_i}.
$$
Since $0<d_i\le1/16$, these densities also satisfy (4).

Every marginal is therefore an absolutely continuous MHR probability distribution assigning probability one to $[1,2]$.

The conditional means of the distinguished candidate on the lower and upper intervals are respectively
$$
\ell_\star=\frac32-\frac{s}{2},
\qquad
h_\star=2-\frac{s}{2}.
$$
Their difference is exactly $1/2$. Consequently,
$$
\begin{aligned}
\mathbb E[v_\star]
&=s\ell_\star+(1-s)h_\star\\
&=h_\star-\frac{s}{2}\\
&=2-s.
\end{aligned}
\tag{5}
$$

For challenger $i$, the corresponding conditional means are
$$
\ell_i=\frac32-d_i,
\qquad
h_i=2-\frac32d_i.
\tag{6}
$$
Its unconditional mean is therefore
$$
\bar v_i=\frac{\ell_i+h_i}{2}
=\frac74-\frac54d_i<\frac74.
\tag{7}
$$

Draw all candidate values independently from these laws. This completes the specification of the instance.

## 4. A universal constraint on feasible utilities

Fix any admissible signaling scheme for the constructed instance. We first analyze a single publicly announced scheme and subsequently average over the public lottery.

Let $Z$ denote the signal vector, and write
$$
X_a=\mathbb E[v_a\mid Z]
$$
for the posterior expected value of candidate $a$. Let
$$
W_a=\Pr(A=a\mid Z)
$$
be the conditional probability that the receiver selects $a$.

Receiver optimality requires
$$
W_a\ge0,\qquad \sum_aW_a=1,
$$
and
$$
W_a>0\implies X_a=\max_bX_b
$$
almost surely.

Because the receiver’s randomization uses only the observed signals, the announced scheme, and independent auxiliary randomness, the selection decision is conditionally independent of the hidden values given the receiver’s information. Within the fixed scheme, this gives
$$
\begin{aligned}
\mathbb E[v_a\mathbf1_{\{A=a\}}\mid Z]
&=\mathbb E[v_a\mid Z]\Pr(A=a\mid Z)\\
&=X_aW_a.
\end{aligned}
$$
Taking expectations yields the utility identity
$$
U_a=\mathbb E[W_aX_a].
$$

The prior support bounds imply
$$
0\le X_\star\le2,\qquad
0\le X_i\le2-d_i.
$$
Whenever challenger $i$ receives positive selection probability, optimality implies
$$
X_\star\le X_i\le2-d_i.
$$
It follows that $d_i\le2-X_\star$ on that event. Multiplying by selection probabilities and summing yields
$$
\sum_i d_iW_i
\le (2-X_\star)\sum_iW_i
\le2-X_\star.
$$

Taking expectations and using (5),
$$
\begin{aligned}
\sum_i d_i\Pr(A=i)
&\le2-\mathbb E[X_\star]\\
&=2-\mathbb E[v_\star]\\
&=s.
\end{aligned}
\tag{8}
$$

Every selected value is at most two. Hence
$$
U_i=\mathbb E[W_iX_i]\le2\mathbb E[W_i].
$$
Combining this inequality with (8) proves
$$
\boxed{\sum_i d_iU_i\le2s.}
\tag{9}
$$

One can also establish (9) directly from the pointwise weighted posterior-payoff inequality
$$
\sum_i d_iW_iX_i
\le 2(2-X_\star).
$$
Indeed, whenever $W_i>0$,
$$
d_iX_i\le2d_i\le2(2-X_\star).
$$
Multiplying by $W_i$ and summing gives the desired inequality. This direct argument is the route taken in the supplied Lean development.

The budget survives arbitrary admissible public lotteries. Conditional on each publicly drawn scheme, the prior mean and endpoint restrictions remain unchanged. Averaging the conditional utility vectors preserves the linear inequality.

The argument also establishes $0\le U_a\le2$ for every candidate. All the relevant lower-tail benchmarks are therefore finite.

### 4.1 The role of the formal signaling representation

The Lean structure `Scheme` specifies local kernels, an observation law satisfying a product rule, posterior scores, and selection probabilities. Its field `bayes` imposes probability and first-moment identities on every measurable local signal event through tests against affine functions of the value.

In the economic model, independence of candidate values and locality of the experiments imply that, conditional on the announced scheme, other candidates’ signals add no information about a candidate’s value once that candidate’s own signal is known. Thus posterior scores can be expressed as functions of individual signals.

The formal utility definition integrates the product of the posterior score and the conditional selection probability. The conditional-expectation calculation above explains why this is the appropriate economic utility.

The universal budget requires only posterior support bounds, preservation of the distinguished candidate’s prior mean, and receiver optimality. In particular, its economic derivation does not depend on the specific binary experiments constructed below.

## 5. An implementable experiment targeting one challenger

Fix challenger $i$. We construct a scheme under which this candidate occasionally defeats the distinguished candidate, while every other challenger remains uncompetitive.

Define
$$
q_i=\frac{s}{4d_i}.
\tag{10}
$$
By (3),
$$
s\le q_i\le\frac14.
$$
Consequently,
$$
\alpha_i=\frac{q_i-s}{1-s}
$$
is a valid probability.

### 5.1 The local experiments

The distinguished candidate sends a binary signal according to the following rule.

* Every value in the lower interval generates the pooled signal.
* Every value in the upper interval generates the pooled signal with probability $\alpha_i$.
* All remaining realizations generate the complementary signal.

The pooled signal has probability
$$
s+(1-s)\alpha_i=q_i.
$$

The target challenger $i$ reveals which of its two intervals contains its value. Its upper signal occurs with probability $1/2$.

Every other challenger sends a constant signal.

All randomization is local. In particular, the distinguished candidate’s pooling decision does not depend on the target’s realized value. The two nonconstant signals are independent because the underlying values and the local randomization are independent.

### 5.2 Posterior means and receiver incentives

The distinguished candidate’s complementary signal reveals that the value lies in the upper interval. Because randomization is constant within that interval, the posterior mean is $h_\star$.

The pooled signal combines the entire lower-interval mass with upper-interval mass $q_i-s$. Bayes’ rule gives the posterior mean
$$
\begin{aligned}
X_\star^{P}
&=\frac{s\ell_\star+(q_i-s)h_\star}{q_i}\\
&=h_\star-\frac{s}{2q_i}\\
&=2-\frac{s}{2}-2d_i.
\end{aligned}
\tag{11}
$$

This calculation explains the choice of $q_i$. Pooling creates a signal whose posterior discount relative to $h_\star$ is precisely twice the target’s endpoint gap.

The target’s upper posterior is $h_i=2-3d_i/2$. Comparing with (11),
$$
h_i-X_\star^{P}
=\frac{s+d_i}{2}>0.
$$
The target therefore defeats the distinguished candidate when it reports its upper interval and the distinguished candidate sends the pooled signal.

On the complementary signal,
$$
h_\star-h_i=\frac{3d_i-s}{2}>0,
$$
where the strict inequality follows from $0<s\le d_i$. Even the target’s upper realization cannot secure selection in this case.

The distinguished candidate’s lowest possible posterior satisfies
$$
2-\frac{s}{2}-2d_i\ge\frac74.
$$
By (7), every silent challenger has posterior mean below $7/4$. The target’s lower posterior is also below $7/4$.

These comparisons exhaust the receiver’s decision problem.

| Distinguished signal | Target signal | Selected candidate |
|---|---|---|
| Pooled | Upper | Challenger $i$ |
| Pooled | Lower | Distinguished $\star$ |
| Complementary | Upper | Distinguished $\star$ |
| Complementary | Lower | Distinguished $\star$ |

The receiver selects challenger $i$ precisely when its upper signal coincides with the distinguished candidate’s pooled signal. In every other case the receiver selects $\star$.

All comparisons determining the winner are strict. The construction therefore requires no favorable tie-breaking.

### 5.3 Selection probabilities and utilities

Independence gives
$$
\Pr(A=i)=q_i\cdot\frac12
=\frac{s}{8d_i}.
\tag{12}
$$
The distinguished candidate wins with probability $1-q_i/2$.

Let $g^{(i)}$ denote the utility vector generated by this scheme. Since every value is at least one,
$$
g_i^{(i)}\ge\frac{s}{8d_i},
\qquad
g_\star^{(i)}\ge1-\frac{q_i}{2}\ge\frac12.
\tag{13}
$$

In fact, the target is selected only on its upper signal, so its exact utility is
$$
g_i^{(i)}
=\frac{s}{8d_i}\left(2-\frac32d_i\right).
$$
Every other challenger receives zero utility.

The weaker estimates in (13) suffice for the benchmark argument.

## 6. Separate lower bounds for the fairness benchmarks

Recall that $n=m+1$. Write the rank of interest as $k=r+1$, where
$$
r\in\{0,\ldots,m-1\}.
$$
The index $r$ counts the challengers that the benchmark construction can leave with zero utility while still guaranteeing a positive value of $L_{r+1}$.

Fix such an $r$. Define the remaining gap mass
$$
D_r=\sum_{i=r}^{m-1}d_i.
$$
Geometric separation implies
$$
d_r\le D_r\le2d_r.
\tag{14}
$$
Indeed,
$$
D_r
\le d_r\sum_{j=0}^{m-1-r}2^{-j}
\le2d_r.
$$

Consider the public lottery over targeting schemes with probabilities
$$
w_i^{(r)}=
\begin{cases}
d_i/D_r,&i\ge r,\\
0,&i<r.
\end{cases}
$$
The weights are nonnegative and sum to one.

Let
$$
U^{[r]}=\sum_iw_i^{(r)}g^{(i)}
$$
be the ex ante utility vector of this lottery.

For every challenger $i\ge r$, nonnegativity and (13) yield
$$
\begin{aligned}
U_i^{[r]}
&\ge w_i^{(r)}g_i^{(i)}\\
&\ge\frac{d_i}{D_r}\frac{s}{8d_i}\\
&=\frac{s}{8D_r}\\
&\ge\frac{s}{16d_r}.
\end{aligned}
\tag{15}
$$

The choice of lottery weights compensates for the differences in targeting effectiveness. A challenger with a larger gap receives a proportionately larger probability of being targeted.

More precisely, the lottery equalizes the selection probabilities of the eligible challengers at $s/(8D_r)$. Their utilities may differ because their conditional values upon selection differ.

The distinguished candidate also receives at least $1/2$. Since $s\le d_r$,
$$
\frac{s}{16d_r}\le\frac1{16}<\frac12.
$$
Thus only challengers $0,\ldots,r-1$ can fall below the utility floor in (15).

Every subset of $r+1$ candidates must contain at least one candidate meeting the floor. Since all remaining utilities are nonnegative, its total utility is at least that floor.

Taking the minimum over such subsets gives
$$
L_{r+1}(U^{[r]})\ge\frac{s}{16d_r}.
$$
The lottery is an admissible policy, so
$$
\boxed{\operatorname{OPT}_{r+1}(\mu)
\ge\frac{s}{16d_r}.}
\tag{16}
$$

A different lottery may be used for each $r$. No assumption that any benchmark supremum is attained is needed.

## 7. Why one policy cannot serve every rank

Take any feasible utility vector $U$. The first $r+1$ challengers form a particular subset of cardinality $r+1$. By the minimum-subset representation of lower-tail welfare,
$$
L_{r+1}(U)\le\sum_{i=0}^{r}U_i.
\tag{17}
$$

This comparison requires no assumption that challenger indices are ordered by realized utility. Their indices reflect the ordering of endpoint gaps.

Multiply (17) by $d_r$, sum over ranks, and interchange the finite sums. We obtain
$$
\begin{aligned}
\sum_{r=0}^{m-1}d_rL_{r+1}(U)
&\le\sum_{r=0}^{m-1}d_r\sum_{i=0}^{r}U_i\\
&=\sum_{i=0}^{m-1}U_i\sum_{r=i}^{m-1}d_r\\
&=\sum_{i=0}^{m-1}D_iU_i\\
&\le2\sum_{i=0}^{m-1}d_iU_i.
\end{aligned}
\tag{18}
$$
The final inequality uses (14) and nonnegativity of each $U_i$.

Each challenger appears in several initial subsets, but its total weight across those subsets is at most twice its own endpoint gap. This is where geometric separation controls the cost of aggregating the rank requirements.

Combining (18) with the universal budget (9) gives
$$
\boxed{
\sum_{r=0}^{m-1}d_rL_{r+1}(U)\le4s.
}
\tag{19}
$$

Suppose now that $U$ simultaneously achieves approximation factor $C\ge1$. By (16), every rank under consideration satisfies
$$
d_rL_{r+1}(U)
\ge\frac{d_r\operatorname{OPT}_{r+1}(\mu)}{C}
\ge\frac{s}{16C}.
$$
Summing these $m$ inequalities gives
$$
\sum_{r=0}^{m-1}d_rL_{r+1}(U)
\ge\frac{ms}{16C}.
\tag{20}
$$

Combining (19) and (20), and cancelling $s>0$, yields
$$
\frac{m}{16C}\le4.
$$
Consequently,
$$
\boxed{C\ge\frac{m}{64}=\frac{n-1}{64}.}
\tag{21}
$$

### 7.1 The quantitative bound in the supplied Lean development

The supplied Lean development establishes the budget
$$
\sum_i d_iU_i\le2s
$$
in `feasible_budget`.

Its general theorem `factor_bound` is formulated under the weaker budget hypothesis
$$
\sum_i d_iU_i\le4s.
$$
When applying that theorem to the constructed instance, `factor_bound_for_designs` derives the weaker hypothesis from the available $2s$ estimate.

With this relaxation, the weighted upper bound becomes
$$
\sum_{r=0}^{m-1}d_rL_{r+1}(U)\le8s.
$$
Combining it with (20) yields
$$
\frac{m}{16C}\le8,
\qquad\text{hence}\qquad
\boxed{m\le128C.}
\tag{22}
$$

This is the finite obstruction stated in `Gaps.obstruction`. The stronger inequality (21) follows from retaining the tighter budget throughout the same mathematical argument. It is an additional quantitative corollary of the estimates in the supplied development.

### 7.2 Failure of every universal constant

Fix any proposed universal real constant $C\ge1$. Choose a positive integer
$$
m>128C.
$$
The constructed instance has $m+1$ candidates and satisfies every distributional assumption with $V=2$.

A simultaneous $C$-approximation would contradict (22). Therefore, for every $C\ge1$, some admissible instance with the fixed common bound $V=2$ admits no simultaneous $C$-approximation.

Equivalently,
$$
\boxed{\neg\,\texttt{FairSelection.HasUniversalFactor}.}
$$

This is the statement of the final Lean theorem `resolution`.

Only ranks $1,\ldots,n-1$ were needed. Failure on these ranks already rules out the guarantee covering all $n$ ranks. $\square$

## 8. A numerical illustration

Take three challengers and one distinguished candidate. The prescribed parameters are
$$
(d_0,d_1,d_2)=\left(\frac1{16},\frac1{32},\frac1{64}\right),
\qquad s=\frac1{128}.
$$

The individual targeting experiments have the following probabilities.

| Target | Pooled signal probability | Target selection probability |
|---|---:|---:|
| $0$ | $1/32$ | $1/64$ |
| $1$ | $1/16$ | $1/32$ |
| $2$ | $1/8$ | $1/16$ |

For the benchmark $L_2$, take $r=1$. The remaining gap mass is
$$
D_1=\frac1{32}+\frac1{64}=\frac3{64}.
$$
The public lottery targets challengers $1$ and $2$ with probabilities $2/3$ and $1/3$, respectively.

Their ex ante selection probabilities become
$$
\frac23\cdot\frac1{32}
=\frac13\cdot\frac1{16}
=\frac1{48}.
$$

Each therefore receives utility at least $1/48$. The distinguished candidate also exceeds this level. Challenger $0$ receives zero.

The exact utilities illustrate the difference between selection probabilities and value-weighted utilities.

Whenever challenger $1$ is selected, its conditional expected value is
$$
h_1=2-\frac32\cdot\frac1{32}
=\frac{125}{64}.
$$
Similarly,
$$
h_2=2-\frac32\cdot\frac1{64}
=\frac{253}{128}.
$$
Thus
$$
U_1=\frac1{48}\frac{125}{64}
=\frac{125}{3072},
$$
and
$$
U_2=\frac1{48}\frac{253}{128}
=\frac{253}{6144}.
$$

Although their selection probabilities coincide, challenger $2$ receives slightly higher utility because its conditional value upon selection is higher.

Since $U_0=0$, $U_1<U_2$, and $U_\star\ge1/2$, the two smallest utilities sum to
$$
\boxed{L_2=\frac{125}{3072}.}
$$
This exceeds both the selection-probability lower bound $1/48$ and the general benchmark guarantee
$$
\frac{s}{16d_1}=\frac1{64}.
$$

The lottery has $L_1=0$. Within this family of targeting lotteries, positive worst-candidate welfare requires assigning positive probability to targeting challenger $0$. Indeed, each challenger can win only in the branch targeting that challenger.

Other admissible policies can achieve positive worst-candidate welfare without using these targeting experiments. For example, consider full revelation of every candidate’s value. Each candidate has positive probability of exceeding $3/2$, and every other candidate has positive probability of falling below $3/2$. Independence implies that each candidate has a strictly positive probability of being the unique winner. Hence full revelation gives $L_1>0$.

The targeting lottery illustrates how relaxing the rank objective allows the constructed benchmark policies to concentrate selection opportunities on challengers with smaller gaps.

All calculations in this example are exact. The asymptotic impossibility follows from the preceding inequalities and requires no simulation.

## 9. Scope, interpretation, and limitations

### 9.1 Common support bound

The construction interprets “supported on $[1,V]$” in its conventional containment sense. Every marginal assigns probability one to that interval. This is the interpretation encoded by `IsInstance` in the supplied Lean development.

The distinguished candidate has full support $[1,2]$, while challenger $i$ has full support $[1,2-d_i]$. Thus the challengers have strictly smaller individual upper endpoints.

A requirement that every marginal have full support exactly equal to $[1,V]$ would exclude these witnesses. The present argument leaves that variant unresolved. In particular, the common utility budget relies on the strictly positive gaps between the challenger endpoints and the distinguished candidate’s endpoint.

### 9.2 Continuous MHR

The constructed distributions have absolutely continuous cumulative distribution functions and log-concave survival functions. Their densities have upward jumps at interior cuts.

This is consistent with the continuous MHR convention in the question and in `continuousMHR`. Additional requirements such as continuous densities or smooth hazard rates would change the admissible class and require further analysis.

### 9.3 Public randomization and timing

The intermediary commits to the information policy before observing realized values. The public choice of scheme is independent of those values.

This timing preserves the same prior in every branch of the public lottery. Utilities are averaged across branches before the lower-tail sums are evaluated.

Allowing the intermediary to choose and publicly announce a scheme as a function of realized values would introduce an additional information channel. Such a model would require a separate specification of admissible policies and posterior beliefs.

### 9.4 Quantitative conclusion

The argument supplies a worst-case linear lower bound on the required approximation factor. The supplied Lean theorem gives
$$
C\ge\frac{n-1}{128}.
$$
Retaining the tighter intermediate budget gives
$$
C\ge\frac{n-1}{64}.
$$

Neither constant is claimed to be optimal. The qualitative conclusion already follows from either bound with the common value bound fixed at $V=2$.

### 9.5 Formal representation

The supplied Lean development describes the independent prior through marginal probability laws. It describes signaling through local kernels, observation laws satisfying a product rule, affine Bayes identities, posterior scores, and selection probabilities.

The development does not establish a general equivalence theorem with a fully constructed joint probability space carrying all values, signals, public randomization, and receiver randomization. Its public-lottery representation requires integrability of branch utilities without separately requiring joint measurability of the entire family of schemes.

The economic impossibility argument does not require such a general equivalence theorem.

* The universal budget applies directly to every genuine admissible economic policy by conditional expectation, posterior support bounds, and receiver optimality.
* The separate benchmark witnesses are implementable finite lotteries of explicitly specified binary experiments.

These two facts establish the necessary upper and lower bounds directly in the stated economic model.

### 9.6 Verification status

The correspondence with Lean in this note is based on static examination of the supplied source text. The quantitative distinction between $1/128$ and $1/64$ follows from the hypotheses and inequalities appearing in that text.

An offline Lean replay of the submitted file passed. The axiom check for `resolution` reported only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](review/decision.md) for its scope.

## Appendix A. Correspondence with the supplied Lean development

The following table identifies the principal declarations corresponding to the mathematical argument. Unless otherwise indicated, declarations belong to the `FairSelection` namespace.

| Mathematical content | Lean declarations |
|---|---|
| One distinguished candidate and $m$ challengers | `Candidate` |
| Lower-tail welfare and its separate benchmarks | `lowerTail`, `benchmark` |
| Simultaneous approximation and universal quantifiers | `Simultaneous`, `HasUniversalFactor` |
| Continuous MHR and marginal support containment | `continuousMHR`, `IsInstance` |
| Local experiments, observation laws, posterior scores, and receiver optimality | `Scheme`, `Design` |
| Posterior-payoff utility and public lotteries | `Scheme.utility`, `Design.utility`, `feasible` |
| Geometrically separated endpoint gaps | `separated_parameters`, `Gaps.available` |
| Uniform measures of prescribed mass and their first moments | `slab`, `slab_mass`, `slab_ac`, `slab_survival`, `slab_firstMoment` |
| Two-piece probability laws and support | `TwoPiece.law`, `TwoPiece.law_probability`, `TwoPiece.law_ac`, `TwoPiece.supported` |
| Survival function and MHR verification | `TwoPiece.survival`, `TwoPiece.profile_concave`, `TwoPiece.mhr` |
| Distinguished and challenger distributions | `Gaps.base`, `Gaps.rival`, `Gaps.pieces`, `Gaps.prior` |
| Validity of the constructed instance at $V=2$ | `Gaps.endpoint`, `Gaps.caps`, `Gaps.valid` |
| Distinguished mean and conditional means | `TwoPiece.mean`, `Gaps.base_mean`, `Gaps.base_high`, `Gaps.base_drop` |
| Preservation of prior means and posterior support bounds | `Scheme.prior_mean`, `Scheme.affine_nonneg`, `Scheme.posterior_interval` |
| Pointwise weighted posterior-payoff inequality | `selection_estimate` |
| Integration over observations and public lotteries | `average_estimate`, `Scheme.estimate`, `Design.estimate`, `feasible_estimate` |
| Universal challenger utility budget $\sum_i d_iU_i\le2s$ | `feasible_budget` |
| Binary experiments and local Bayes identities | `Trial`, `Trial.kernel`, `Trial.bayes` |
| Revealing and constant experiments | `Trial.reveal`, `Trial.silent` |
| Pooling probability and upper-interval randomization | `Gaps.pool`, `Gaps.extra`, `Gaps.pool_bounds`, `Gaps.extra_mem` |
| Distinguished experiment and complete local experiment family | `Gaps.baseTrial`, `Gaps.experiment` |
| Posterior calculations | `Gaps.score_none`, `Gaps.score_self`, `Gaps.score_other`, `Gaps.score_none_lower`, `Gaps.score_self_lower` |
| Posterior-optimal selection rule | `Gaps.pick`, `Gaps.pick_maximal`, `Gaps.winRule` |
| Four-cell observation law and independence | `Gaps.pair_factor`, `Gaps.signalLaw`, `Gaps.signal_marginal`, `Gaps.signal_independent` |
| Admissible targeting designs | `Gaps.targetScheme`, `Gaps.target` |
| Target and distinguished selection probabilities | `Gaps.target_probability`, `Gaps.base_probability` |
| Utility lower bounds from selection probabilities | `Gaps.win_le_utility` |
| Geometric bounds on remaining gap mass | `tailMass`, `separated_sum_le`, `tailMass_le`, `tailMass_pos` |
| Finite public lotteries | `mix`, `public_mix` |
| Lower-tail floor from covering all but $r$ candidates | `lowerTail_cover` |
| Separate benchmark lotteries and passage to the supremum | `target_lottery`, `lowerTail_le_benchmark` |
| Initial subsets of challengers | `initialBlock`, `initialBlock_card`, `lowerTail_le_initial` |
| Weighted comparison through the tail-mass expression | `weighted_lowerTail_le` |
| Final use of geometric separation and the relaxed budget | `tailMass_le`, `factor_bound` |
| Finite obstruction $m\le128C$ for the constructed designs | `factor_bound_for_designs`, `Gaps.necessary_bound`, `Gaps.obstruction` |
| Counterexamples with fixed common bound $V=2$ | `counterexample_at_two` |
| Negation of the universal-factor statement | `resolution` (root namespace) |

Three distinctions are useful when comparing the exposition with the Lean source.

First, `selection_estimate` establishes a weighted posterior-payoff inequality directly. Equation (8) in the exposition gives an alternative intermediate argument through selection probabilities.

Second, `weighted_lowerTail_le` establishes the comparison
$$
\sum_r d_rL_{r+1}(U)\le\sum_iD_iU_i.
$$
The subsequent bound by $2\sum_i d_iU_i$ additionally uses `tailMass_le` and nonnegativity of the utilities, as in the calculation within `factor_bound`.

Third, the supplied final obstruction uses the relaxed budget $4s$. The stronger coefficient $1/64$ in this exposition follows mathematically from the tighter $2s$ budget established by `feasible_budget`. The supplied final theorem retains the coefficient $1/128$.

## Attribution

The motivating question is adapted to the continuous MHR setting from Siddhartha Banerjee, Kamesh Munagala, Yiheng Shen, and Kangning Wang, *Majorized Bayesian Persuasion and Fair Selection* (2024 preprint, SODA 2025), [§6, PDF p. 23](https://arxiv.org/pdf/2410.11798#page=23).

The counterexample presented here reconstructs the supplied FE-252 proof for the stated pilot formulation, with the quantitative refinement explained in Section 7. This private offline research note makes no claim of historical priority.

## Conclusion

Monotone hazard rates and a fixed common value bound do not suffice for simultaneous constant-factor approximation of all lower-tail welfare benchmarks.

The receiver’s incentive constraint creates a common budget for challenger utilities. Different ranks can separately demand a substantial share of that budget through suitable public lotteries over local binary experiments. Geometric separation of the challenger endpoints ensures that these demands accumulate across ranks.

With $n$ candidates, the supplied Lean theorem gives a necessary approximation factor of at least $(n-1)/128$, and the tighter intermediate estimate yields $(n-1)/64$. In either case, the required simultaneous approximation factor grows at least linearly in the number of candidates, even when $V=2$.
