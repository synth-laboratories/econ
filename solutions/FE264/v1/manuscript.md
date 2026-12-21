# FE-264 · Greedy persuasion with an initially uninformed sender

*Checked in Lean 4.36.0 · Human review pending*

**Source and attribution.** The economic question is motivated by Itai Arieli, Yakov Babichenko, Dimitry Shaiderman and Xianwen Shi, [*Persuading while Learning*](https://arxiv.org/pdf/2407.13964#page=22) (2024), §2.1, Definition 2, §4.1 and §4.3, p. 22, together with the uniform-grid discussion in §5.3, p. 26 of the 2025 seminar version. This exposition reconstructs the argument in the supplied Lean development for the precise pilot formulation of FE-264.

## 1. The question and the result

A sender gradually acquires private information about an uncertain state. She would like a receiver to adopt as early as possible, but adoption requires sufficiently favorable posterior beliefs. The sender can commit to a policy governing when she recommends adoption.

An appealing policy is to persuade as much of the population of currently active histories as possible at every date. This is the greedy policy. Its immediate benefit is clear because the sender discounts future adoption. Its potential disadvantage is that persuading today consumes favorable histories that could support persuasion tomorrow.

Does the immediate benefit always dominate when beliefs follow a symmetric random walk on a uniform grid and the initial belief is deterministic?

**The answer is no.** Moreover, failure occurs for every discount factor in the open unit interval, provided the other primitives can be chosen appropriately.

### Theorem 1. Failure of universal greedy optimality

For every integer $m\geq 3$, every discount factor $0<\delta<1$, and every finite or infinite horizon containing date 3, consider the initial belief and adoption threshold

$$
X_1=\frac{2}{m},
\qquad
\ell=\frac{2+\delta/4}{m}.
$$

There exists a greedy policy. There also exists a feasible policy recommending adoption only at dates 2 and 3 which is globally optimal among all feasible randomized stopping policies and strictly outperforms every greedy policy.

Consequently, greedy adoption is not universally optimal under the stated primitives.

The distinction between the universal question and this stronger result matters. A single admissible counterexample suffices to resolve the former. The theorem additionally identifies a family of counterexamples covering every discount factor and arbitrarily long horizons.

The universal assertion appears in Lean as `Persuasion.UniversalGreedyOptimality`. The parameterized result is `Persuasion.counterexamples`. The final declaration `resolution` derives the negation of the universal assertion. Appendix A gives the detailed correspondence between the mathematical argument and the Lean declarations.

## 2. Economic primitives and information

Fix an integer $m\geq2$. The sender's posterior belief $X_t$ belongs to the grid

$$
\mathcal G_m
=
\left\{0,\frac1m,\ldots,\frac{m-1}{m},1\right\}.
$$

The initial belief is deterministic, commonly known, and satisfies

$$
0<X_1<\ell<1.
$$

The adoption threshold $\ell$ need not belong to the grid.

At every interior grid point, the belief moves one step upward or downward with equal probability. Both endpoints are absorbing. In particular, the belief process is a martingale.

The sender observes the entire realized belief history privately. Before observing the subsequent realizations of the process, she commits to a randomized stopping time $\tau$. Stopping means recommending adoption. The receiver observes the timing of the recommendation and the preceding silence, but does not observe the sender's private belief history.

The horizon is $T\in\{1,2,\ldots\}\cup\{\infty\}$. The sender may never recommend adoption, represented by $\tau=\infty$.

A policy is feasible when every positive-probability recommendation satisfies the receiver's adoption constraint,

$$
\mathbb E[X_t\mid\tau=t]\geq\ell.
$$

The sender maximizes

$$
V(\tau)
=
\sum_{t\leq T}\delta^t\Pr(\tau=t),
\qquad 0<\delta<1.
$$

Never recommending yields zero.

The obedience constraint pools all histories recommending at the same date. The sender can therefore include some histories with beliefs below the threshold by combining them with sufficiently favorable histories. This pooling possibility is central to the counterexample.

### 2.1. Grid units

It is convenient to measure beliefs in grid units. Write

$$
I_t=mX_t,\qquad j=mX_1,\qquad L=m\ell.
$$

The process $I_t$ takes integer values between $0$ and $m$, while $L$ may be any real number satisfying

$$
0<j<L<m.
$$

The obedience constraint becomes

$$
\mathbb E[I_t\mid\tau=t]\geq L.
$$

Let $H_t$ denote the entire observed history of indices through date $t$.

### 2.2. Behavioral stopping rules

Represent a policy by conditional stopping probabilities

$$
\sigma_t(h)\in[0,1],
$$

where $h$ is the sender's observed history and the sender has survived to date $t$.

For a finite horizon, we adopt the standing convention

$$
\sigma_t(h)=0
\qquad\text{for every }t>T\text{ and every history }h,
$$

including unreachable histories. We may continue the underlying belief process beyond the horizon for accounting purposes. This convention allows finite- and infinite-horizon policies to be treated using the same recursions and infinite sums.

The behavioral representation permits arbitrary dependence on earlier beliefs. It also captures randomized stopping times that use correlated private randomization across dates.

To see this, take any randomized stopping time $\tau$ generated by the observed belief history and private randomness independent of the belief process. Define

$$
\sigma_t(h)
=
\Pr(\tau=t\mid H_t=h,\tau\geq t)
$$

whenever the conditioning event has positive probability. On null histories, choose arbitrary probabilities in $[0,1]$, subject to the finite-horizon convention.

Let $P(h'\mid h)$ be the transition probability from history $h$ to a successor history $h'$. Because the sender's private randomness is independent of the belief process and the stopping decision is nonanticipating,

$$
\begin{aligned}
&\Pr(H_{t+1}=h',\tau\geq t+1)\\
&\qquad=
\Pr(H_t=h,\tau\geq t)
\bigl(1-\sigma_t(h)\bigr)P(h'\mid h).
\end{aligned}
$$

In particular, conditional on the observed history, the decision to continue does not change the distribution of the next belief.

Now implement the probabilities $\sigma_t(h)$ using fresh independent private coins at each date. The resulting behavioral rule satisfies the same recursion, starting from the same deterministic initial history. Induction therefore establishes equality of the active history distributions at every finite date.

The two policies consequently induce identical recommendation masses and identical belief-weighted recommendation masses at every date. They have the same feasibility properties and the same payoff.

Conversely, fresh independent coins implement any behavioral stopping rule with probabilities in $[0,1]$. Thus optimization over behavioral rules captures the full class of randomized stopping times in the pilot formulation. Correlation in the sender's private randomness across dates provides no additional attainable payoff.

### 2.3. Active distributions and greedy persuasion

For a function $f$ of the current history, define the unconditional active integral

$$
A_t^\sigma(f)
=
\mathbb E\!\left[
\mathbf 1_{\{\tau\geq t\}}f(H_t)
\right].
$$

The active distribution records the probability mass of histories that have survived to the current decision.

The unconditional mass recommending at date $t$ is

$$
p_t=A_t^\sigma(\sigma_t),
$$

and feasibility requires

$$
L p_t\leq A_t^\sigma(I_t\sigma_t).
\tag{1}
$$

The cross-multiplied form remains meaningful when no recommendation occurs.

A greedy policy maximizes the feasible recommendation mass at each allowed date, given its own surviving distribution. It selects higher current beliefs first and uses the same stopping probability across active histories with the same current belief. If a positive mass at a lower belief is selected, every active history at a strictly higher belief must be selected with probability one.

More precisely, at each allowed date $t$, every history-dependent current stopping probability $w(h)\in[0,1]$ satisfying

$$
L A_t^\sigma(w)\leq A_t^\sigma(I_t w)
$$

must satisfy

$$
A_t^\sigma(w)\leq A_t^\sigma(\sigma_t).
$$

The greedy policy itself must also be feasible and respect the stated priority and uniformity requirements. Its current comparison therefore includes every feasible history-dependent stopping probability, even when the competing choice does not satisfy those additional requirements.

## 3. The economic mechanism

Consider $m\geq3$, a horizon containing date 3, an initial index $j=2$, and a threshold slightly above it,

$$
L=2+a,\qquad 0<a<1.
$$

The upper bound on $a$ ensures that index 3 lies strictly above the adoption threshold. A stronger restriction will enter the global optimality argument.

At date 2 the sender learns whether her index has fallen to 1 or risen to 3.

Greedy persuasion uses every history at 3 to support immediate adoption, together with as many histories at 1 as obedience permits. Only histories at 1 survive. One period later, their indices can be 0 or 2. Both are below the threshold, so persuasion becomes impossible at date 3.

The sender can instead retain a small proportion of favorable histories at date 2. These histories make it possible to persuade at date 3, including histories that have recovered from index 1 to index 2.

A numerical preview illustrates the mechanism. Take

$$
m=3,\qquad
\delta=\frac12,\qquad
a=\frac18,\qquad
T=\infty.
$$

The following table compares greedy persuasion with the alternative constructed in Section 7.

| Quantity | Greedy | Alternative |
|---|---:|---:|
| Date-2 stopping probability at index 1 | $7/9$ | $91/119$ |
| Date-2 stopping probability at index 3 | $1$ | $117/119$ |
| Date-2 recommendation mass | $8/9$ | $104/119$ |
| Date-3 recommendation mass | $0$ | $8/119$ |

The alternative sacrifices a small amount of immediate persuasion. By retaining an unconditional mass of $1/119$ at index 3, it can subsequently persuade that mass together with $7/119$ of histories that recover to index 2.

The economic issue is whether the additional mass persuaded at date 3 compensates for the reduction in date-2 persuasion. A complete answer must also account for greedy persuasion at every subsequent date, especially when the horizon is infinite.

Two inequalities accomplish this. The first bounds the total probability of adoption using the martingale property. The second describes the trade-off between persuasion at dates 2 and 3.

## 4. An aggregate persuasion budget

For any feasible policy, the martingale property gives

$$
A_t^\sigma(I_t\sigma_t)
+
A_{t+1}^\sigma(I_{t+1})
=
A_t^\sigma(I_t).
\tag{2}
$$

To see this, separate the active histories into those that stop and those that continue. Stopping removes their current belief-weighted mass. For surviving histories, the conditional expectation of tomorrow's index equals today's index.

More explicitly,

$$
\begin{aligned}
A_{t+1}^\sigma(I_{t+1})
&=
A_t^\sigma\!\left(
(1-\sigma_t)\mathbb E[I_{t+1}\mid H_t]
\right)\\
&=
A_t^\sigma\bigl((1-\sigma_t)I_t\bigr),
\end{aligned}
$$

which gives (2).

Summing (2) through any finite date $N$ yields

$$
\sum_{t=1}^{N}A_t^\sigma(I_t\sigma_t)
+
A_{N+1}^\sigma(I_{N+1})
=j.
$$

The surviving term is nonnegative. Applying obedience at each date therefore gives

$$
L\sum_{t=1}^{N}p_t\leq j.
\tag{3}
$$

This inequality holds for every finite prefix, including prefixes of infinite-horizon policies. Since the partial sums of the recommendation masses are nondecreasing,

$$
\sum_{t\geq1}p_t\leq\frac{j}{L}.
$$

For the proposed family, the aggregate persuasion budget is

$$
\boxed{B=\frac{2}{2+a}.}
\tag{4}
$$

Economically, each unit of adoption probability requires at least $L$ units of expected index per unit of mass. The sender begins with exactly two units of expected index. Learning redistributes this quantity across histories while preserving its expectation.

The finite-prefix argument avoids imposing any assumption that stopping eventually occurs.

## 5. The joint constraint on early persuasion

Suppose henceforth that $m\geq3$, the horizon contains date 3, $j=2$, $L=2+a$, and

$$
0<a<\frac{\delta}{2+\delta}.
\tag{5}
$$

In particular, $a<1/3$, because $0<\delta<1$.

No feasible rule can recommend with positive probability at date 1, since its deterministic index is $2<L$. Accordingly, every feasible policy begins date 2 with equal masses at indices 1 and 3.

Write $u$ and $v$ for the respective conditional stopping probabilities at these indices. Let

$$
p=\Pr(\tau=2)=\frac{u+v}{2},
\qquad
q=\Pr(\tau=3).
$$

The quantities $u$ and $v$ are conditional stopping probabilities within their respective branches. The quantities $p$ and $q$ are unconditional probabilities measured relative to the original population of histories.

Date-2 obedience requires

$$
(2+a)p\leq\frac{u+3v}{2}=p+v.
$$

Equivalently,

$$
(1+a)p\leq v\leq1.
\tag{6}
$$

The upper bound $p\leq1/(1+a)$ follows immediately. The more informative observation is that using the upper branch today restricts tomorrow's persuasion.

At date 3, descendants of the lower branch have indices 0 and 2. They cannot contribute positive excess belief above index 2.

The upper branch behaves in one of two ways.

- When $m=3$, index 3 is absorbing. Each surviving unit contributes at most one unit of expected excess above 2.
- When $m>3$, index 3 moves to 2 or 4 with equal probabilities. Even selecting only favorable descendants produces expected excess of at most $\frac12(4-2)=1$ per surviving unit.

These bounds permit arbitrary history-dependent selection at date 3.

The surviving upper-branch mass is $(1-v)/2$. Consequently, the total excess above index 2 among date-3 recommendations is at most $(1-v)/2$. In the notation of Section 2,

$$
A_3^\sigma\bigl((I_3-2)\sigma_3\bigr)
\leq\frac{1-v}{2}.
$$

Obedience requires at least $aq$ units of excess. Hence

$$
2aq\leq1-v.
\tag{7}
$$

Adding (6) and (7) produces the second essential constraint,

$$
\boxed{(1+a)p+2aq\leq1.}
\tag{8}
$$

It captures how the supply of favorable histories limits persuasion across the two earliest possible recommendation dates.

## 6. Greedy persuasion exists and misses date 3

At date 2, greedy persuasion sets

$$
v_G=1,\qquad u_G=\frac{1-a}{1+a}.
$$

This choice satisfies obedience with equality and achieves the largest possible mass under (6),

$$
p_G=\frac{1}{1+a}.
\tag{9}
$$

Equation (8) then forces

$$
q_G=0.
\tag{10}
$$

This conclusion applies to every greedy implementation. Indeed, the displayed date-2 choice is available to every such implementation, so maximality forces attainment of the upper bound in (9). No particular continuation policy is needed for (10).

It remains to establish that an actual greedy policy exists throughout the horizon. Otherwise, a claim about every greedy policy could be vacuous.

Consider the following policy. On every allowed odd calendar date, it recommends nobody. On every allowed even calendar date, its conditional stopping probability is

$$
\sigma_t(h)=
\begin{cases}
0,&I_t(h)=0,\\[2mm]
r,&I_t(h)=1,\\[2mm]
1,&I_t(h)\geq2,
\end{cases}
\qquad
r=\frac{1-a}{1+a}.
$$

After a finite horizon, it recommends nobody at every history.

The active distribution alternates between two forms on the allowed dates. Odd dates have support contained in $\{0,2\}$. Even dates have support contained in $\{0,1,3\}$, with equal arriving masses at 1 and 3.

The induction begins at index 2. Each surviving index-2 history generates equal arrivals at 1 and 3. The even-date policy removes all histories at 3, while surviving index-1 histories subsequently move to 0 or 2. Previously absorbed zero histories remain at zero.

On odd dates, positive persuasion is impossible because every active belief lies below the threshold.

On even dates, let $c$ denote the common arriving mass at 1 and 3. The proposed rule recommends mass

$$
c(1+r)=\frac{2c}{1+a}.
$$

Its index-weighted recommendation mass is

$$
c(r+3).
$$

The identity

$$
(1+a)r=1-a
$$

implies

$$
r+3=(2+a)(1+r).
$$

Thus obedience holds with equality.

For any candidate history-dependent stopping probability $w$, obedience implies

$$
(1+a)A_t^\sigma(w)
\leq A_t^\sigma((I_t-1)w)
\leq 2c.
$$

The second inequality follows because index-0 histories contribute nonpositively, index-1 histories contribute zero, and index-3 histories contribute at most twice their arriving mass.

The proposed rule attains $2c/(1+a)$. It is therefore maximal even against arbitrary history-dependent current choices. It also respects priority and uniform splitting.

This establishes the existence of a greedy policy for every horizon in the proposed family, including the infinite horizon.

## 7. Constructing the optimal alternative

The aggregate budget and the joint constraint suggest seeking a policy satisfying both with equality,

$$
p^*+q^*=\frac{2}{2+a},
\qquad
(1+a)p^*+2aq^*=1.
\tag{11}
$$

Section 8 will explain why the discounted objective favors this intersection under condition (5).

Solving gives

$$
\boxed{
q^*=\frac{a}{(1-a)(2+a)},
\qquad
p^*=1-(2-a)q^*.
}
\tag{12}
$$

These are candidate recommendation masses. Their implementability requires a separate argument because the two inequalities alone need not characterize every feasible distribution of stopping dates.

Define a policy $D$ with the following conditional stopping probabilities.

| Date | Current index | Stopping probability |
|---|---:|---:|
| 1 | Any | $0$ |
| 2 | 3 | $1-2aq^*$ |
| 2 | Any other index | $1-4(1-a)q^*$ |
| 3 | 0 | $0$ |
| 3 | Positive | $1$ |
| Later | Any | $0$ |

Only indices 1 and 3 are reachable at date 2. The prescription at the other indices agrees with the total rule defined in Lean.

Condition (5) implies $0<a<1/3$. In particular,

$$
(1-a)(2+a)>\frac43,
$$

so

$$
0<q^*
=\frac{a}{(1-a)(2+a)}
<\frac14.
$$

It follows that

$$
0<4(1-a)q^*<1,
\qquad
0<2aq^*<1.
$$

All prescribed probabilities therefore belong to $[0,1]$.

### 7.1. Date-2 implementation

At date 2 the policy retains unconditional masses

$$
2(1-a)q^*
\quad\text{at index }1,
\qquad
aq^*
\quad\text{at index }3.
$$

The factors of two arise because each branch initially has mass $1/2$.

The retained masses sum to $(2-a)q^*$, leaving recommendation mass

$$
1-(2-a)q^*=p^*.
$$

The index-weighted recommendation mass at date 2 equals

$$
\begin{aligned}
2-\bigl[2(1-a)+3a\bigr]q^*
&=2-(2+a)q^*\\
&=(2+a)p^*,
\end{aligned}
$$

where the final equality follows from (11). Thus date-2 obedience binds.

### 7.2. Date-3 implementation

At date 3, half the surviving lower branch reaches index 2 and the other half reaches zero. Every descendant of the upper branch has a positive index, including when index 3 is absorbing.

The policy therefore recommends mass

$$
(1-a)q^*+aq^*=q^*.
$$

Every surviving history with positive index is included in these recommendations. By the martingale property, the resulting index-weighted mass is

$$
2(1-a)q^*+3aq^*=(2+a)q^*.
$$

Date-3 obedience also binds. The only remaining histories have index zero.

The constructed policy is feasible, exhausts the aggregate budget by date 3, and earns

$$
\boxed{V_D=\delta^2p^*+\delta^3q^*.}
\tag{13}
$$

## 8. Global optimality and strict dominance

Consider any feasible policy $\sigma$, with recommendation masses $p,q$ at dates 2 and 3.

### 8.1. Bounding continuation payoffs

All later recommendations receive discount weight at most $\delta^4$. Their combined mass cannot exceed $B-p-q$. Therefore,

$$
V_\sigma
\leq
\delta^2p+\delta^3q+\delta^4(B-p-q).
\tag{14}
$$

For an infinite horizon, this follows by applying the bound to each finite prefix and passing to the limit. The discounted series converges because each recommendation mass lies in $[0,1]$ and the geometric discount series converges.

The same inequality applies to finite horizons under the convention that all stopping probabilities vanish after the horizon. It remains valid when $T=3$, in which case the continuation payoff is zero.

### 8.2. Why the intersection is optimal

The right-hand side of (14) can be rewritten as

$$
\delta^4B+
\delta^2(1-\delta)
\bigl[(1+\delta)p+\delta q\bigr].
$$

Since $\delta^2(1-\delta)>0$, maximizing this upper bound amounts to maximizing the linear objective

$$
(1+\delta)p+\delta q.
$$

Every feasible policy satisfies the two constraints

$$
p+q\leq B,
\qquad
(1+a)p+2aq\leq1.
$$

These define a linear programming problem whose feasible region contains all attainable pairs of early recommendation masses.

The constraints have outward normal vectors

$$
(1,1)
\qquad\text{and}\qquad
(1+a,2a).
$$

The objective vector admits the decomposition

$$
\boxed{
(1+\delta,\delta)
=
\frac{1}{1-a}(1+a,2a)
+
\frac{\delta-(2+\delta)a}{1-a}(1,1).
}
$$

Both coefficients are strictly positive under condition (5).

This decomposition explains the choice of the intersection in (11). The objective is a positive linear combination of the left-hand sides of the two constraints. Consequently, a pair attaining both upper bounds simultaneously maximizes the linear objective.

It also explains the parameter restriction. The coefficient on the aggregate budget is strictly positive precisely when

$$
(2+\delta)a<\delta.
$$

The constructed policy attains both constraints with equality and earns its entire payoff by date 3. Its actual payoff therefore attains the upper bound in (14). This establishes global optimality.

The same argument yields a quantitative comparison that will establish strict dominance over greedy persuasion.

### 8.3. A quantitative payoff comparison

Write

$$
\Delta p=p^*-p,\qquad \Delta q=q^*-q.
$$

The aggregate budget implies

$$
\Delta p+\Delta q\geq0.
\tag{15}
$$

Since the proposed policy exhausts the joint constraint, (8) gives

$$
(1+a)\Delta p+2a\Delta q\geq0.
\tag{16}
$$

Subtracting (14) from (13) and using $B=p^*+q^*$ yields

$$
V_D-V_\sigma
\geq
\delta^2(1-\delta)
\bigl[(1+\delta)\Delta p+\delta\Delta q\bigr].
$$

Applying the objective-vector decomposition from Section 8.2 gives

$$
\begin{aligned}
&(1-a)\bigl[(1+\delta)\Delta p+\delta\Delta q\bigr]\\
&\quad=(1+a)\Delta p+2a\Delta q\\
&\qquad+\bigl[\delta-(2+\delta)a\bigr]
(\Delta p+\Delta q).
\end{aligned}
$$

The first term on the right is nonnegative by (16). The coefficient of the second term is strictly positive by (5). Consequently,

$$
\boxed{
\begin{aligned}
(1-a)(V_D-V_\sigma)
\ \geq\ &
\delta^2(1-\delta)
\bigl[\delta-(2+\delta)a\bigr]\\
&{}\cdot\bigl[B-p-q\bigr].
\end{aligned}}
\tag{17}
$$

This inequality proves global optimality because its right-hand side is nonnegative for every feasible policy.

It also establishes that any feasible policy leaving a strictly positive amount of the aggregate persuasion budget unused by the end of date 3 earns strictly less than $D$.

### 8.4. Strict dominance over every greedy policy

For a greedy policy, equations (9) and (10) imply

$$
\begin{aligned}
B-p_G-q_G
&=
\frac{2}{2+a}-\frac1{1+a}\\
&=
\frac{a}{(2+a)(1+a)}
>0.
\end{aligned}
$$

Every factor required for strictness in (17) is positive. Thus

$$
\boxed{V_D>V_G}
$$

for every greedy implementation, regardless of its subsequent behavior.

Finally, choosing $a=\delta/4$ satisfies condition (5), since

$$
(2+\delta)\frac{\delta}{4}<\delta
$$

for every $0<\delta<1$.

The corresponding initial belief and threshold are admissible for every $m\geq3$, because

$$
0<2<2+\frac{\delta}{4}<3\leq m.
$$

Dividing by $m$ yields

$$
0<X_1=\frac2m
<
\ell=\frac{2+\delta/4}{m}
<1.
$$

This establishes Theorem 1. $\square$

## 9. An exact numerical counterexample

The final Lean declaration specializes the family to

$$
m=3,\qquad
\delta=\frac12,\qquad
T=\infty,
\qquad
X_1=\frac23,\qquad
\ell=\frac{17}{24}.
$$

In grid units,

$$
a=\frac18,\qquad L=\frac{17}{8}.
$$

Greedy persuasion at date 2 stops every index-3 history and $7/9$ of index-1 histories. Its recommendation mass is $8/9$. It recommends nobody at date 3.

For the alternative, equation (12) gives

$$
q^*
=
\frac{1/8}{(7/8)(17/8)}
=
\frac8{119},
$$

and

$$
p^*
=
1-\frac{15}{8}\frac8{119}
=
\frac{104}{119}.
$$

The two policies have the following outcomes.

| Quantity | Greedy | Alternative |
|---|---:|---:|
| Date-2 stopping probability at index 1 | $7/9$ | $91/119$ |
| Date-2 stopping probability at index 3 | $1$ | $117/119$ |
| Date-2 recommendation mass | $8/9$ | $104/119$ |
| Date-3 recommendation mass | $0$ | $8/119$ |

The alternative retains unconditional masses $14/119$ at index 1 and $1/119$ at index 3.

At date 3, half the surviving index-1 histories reach index 2. The remaining half reach zero. Since $m=3$, the surviving index-3 histories remain at index 3.

The alternative recommends adoption to all surviving histories at positive indices. The conditional mean of this recommendation is

$$
\frac{2(7/119)+3(1/119)}{8/119}
=
\frac{17}{8}.
$$

The corresponding date-2 conditional mean is

$$
\frac{1(91/119)+3(117/119)}
{91/119+117/119}
=
\frac{17}{8}.
$$

Both recommendation events therefore meet the adoption threshold exactly.

The alternative earns

$$
\begin{aligned}
V_D
&=
\frac14\frac{104}{119}
+
\frac18\frac8{119}\\
&=
\frac{27}{119}.
\end{aligned}
$$

The aggregate persuasion budget is

$$
B=\frac{2}{17/8}=\frac{16}{17}.
$$

Even granting greedy the entire remaining budget at date 4 gives

$$
\begin{aligned}
V_G
&\leq
\frac14\frac89
+
\frac1{16}\left(\frac{16}{17}-\frac89\right)\\
&=
\frac{23}{102}.
\end{aligned}
$$

The strict improvement is therefore at least

$$
\boxed{
V_D-V_G
\geq
\frac{27}{119}-\frac{23}{102}
=
\frac1{714}>0.
}
$$

This is an exact analytical comparison. It requires neither simulation nor a numerical approximation of the infinite-horizon continuation value.

The quantity $1/714$ is a lower bound on the improvement. The comparison does not require computing the exact infinite-horizon greedy payoff.

## 10. Scope, interpretation and limitations

The conclusion concerns the universal claim in the supplied pilot. Formally, that claim is

$$
\forall G\,\forall\sigma,\qquad
\operatorname{Greedy}_G(\sigma)
\Longrightarrow
\operatorname{Optimal}_G(\sigma).
$$

The declaration `resolution` refutes it by obtaining a greedy policy and a strictly superior feasible alternative from the infinite-horizon numerical instance. The explicit greedy existence argument ensures that the counterexample is nonvacuous.

Several qualifications govern the interpretation.

### Threshold placement

The construction uses a threshold strictly between grid points. The pilot explicitly permits this. A variant requiring the threshold itself to belong to the grid remains outside this argument.

### Discount-factor quantifiers

Every discount factor admits a counterexample, with the threshold chosen as a function of that discount factor. The proof does not establish failure for a single fixed choice of all other primitives simultaneously across every discount factor.

### Grid and horizon restrictions

The counterexample family requires $m\geq3$ and at least three dates. These are restrictions on the constructed witnesses. The universal proposition includes such witnesses, so its refutation requires no characterization of smaller grids or shorter horizons.

### Receiver incentives

Feasibility consists of obedience upon receiving an adoption recommendation. Additional incentives concerning actions after silence, alternative disclosure opportunities, or a receiver's strategic stopping problem are not imposed by the pilot. Introducing such constraints would change the economic problem.

### Private randomization and information

The sender may condition on the complete observed belief history and use private randomization independent of the belief process. Section 2.2 establishes the behavioral representation under these assumptions.

If the sender had access to additional information predictive of future belief transitions, the conditional transition argument in that section would require reconsideration.

### Formal representation and verification

The supplied Lean development works directly with discrete histories, conditional stopping probabilities and recursively defined active distributions. It establishes optimality over all feasible behavioral rules in that representation.

The correspondence with randomized stopping times on an underlying probability space is an interpretive mathematical bridge supplied in Section 2.2. It lies outside the explicit Lean formalization.

An offline replay checked the submitted Lean file and its theorem dependencies. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The economic interpretation requires a separate review. No Comparator replay or human sign-off is recorded here.

The result resolves the stated uniform-grid question with unrestricted interior thresholds. No claim about historical priority follows from this proof.

### Economic conclusion

Favorable posterior histories have an intertemporal value. A policy that consumes all available favorable histories immediately can eliminate tomorrow's opportunity to persuade.

In the constructed family, preserving a carefully chosen fraction of those histories allows the sender to exhaust the entire attainable persuasion budget by date 3. The resulting gain survives discounting and dominates every feasible continuation following greedy persuasion at date 2.

The optimal rule sacrifices some adoption at date 2 and exhausts the persuasion budget at date 3. Its strict advantage is in discounted adoption. An increase in the eventual probability of adoption is unnecessary.

---

## Appendix A. Correspondence with the Lean development

Lean stage $n$ corresponds throughout to calendar date $n+1$. A finite horizon with $T$ calendar dates is represented by `Horizon.finite (T - 1)`. In particular, `G.T.allows 2` means that the horizon contains date 3.

Unless otherwise indicated, the declarations below belong to the namespace `Persuasion`.

### A.1. Primitives, histories and policy criteria

| Mathematical object | Lean declaration |
|---|---|
| Horizon and allowed stages | `Horizon`, `Horizon.allows`, `Horizon.allows_mono` |
| Economic primitives | `Game` |
| Initial belief and adoption threshold | `Game.prior`, `Game.threshold` |
| Private history and its extension | `Hist`, `root`, `Hist.next` |
| Current index | `idx` |
| One-period transition operator | `step` |
| Martingale property | `step_idx` |
| Behavioral stopping rule | `Rule` |
| Valid conditional stopping probabilities | `IsCoin` |
| Active distribution | `Game.active` |
| Recommendation mass | `Game.mass` |
| Obedience condition (1) | `Game.accepts` |
| Feasibility and closure after the horizon | `Game.Feasible`, `Game.Feasible.closed` |
| Positive-mass active histories | `Game.live` |
| Greedy policy criteria | `Game.Greedy` |
| Discounted payoff | `Game.payoff` |
| Global optimality | `Game.Optimal` |

The probabilistic representation argument in Section 2.2 explains the relationship between the formal behavioral model and the randomized-stopping-time formulation of the economic question.

### A.2. Aggregate and joint persuasion bounds

| Mathematical result | Lean declaration |
|---|---|
| One-period moment accounting (2) | `Game.moment_step` |
| Finite-prefix moment identity | `Game.stopped_moment` |
| Aggregate bound (3) | `Game.stopped_mass_bound` |
| Budget formulation (4) | `Game.prefix_budget` |
| Impossibility of date-1 persuasion | `Game.no_initial_stop` |
| Date-2 active distribution | `Game.date_two_start`, `Game.date_two_active` |
| Date-2 obedience characterization (6) | `Game.date_two_accepts` |
| Date-2 mass bound | `Game.date_two_bound` |
| Date-3 active distribution | `Game.date_three_start` |
| Lower-branch excess bound | `Game.low_step_moment` |
| Upper-branch excess bound | `Game.high_step_moment` |
| Joint constraint (8), using (7) | `Game.joint_bound` |

The upper-branch argument includes the absorbing endpoint $m=3$. Both branchwise bounds permit history-dependent stopping probabilities.

### A.3. Parameter restrictions and greedy existence

| Mathematical result | Lean declaration |
|---|---|
| Counterexample assumptions, including (5) | `Game.Window` |
| Implication $3a<1$ | `Game.Window.small` |
| Positivity of $1-a$ | `Game.Window.oneMinus` |
| Greedy splitting rate | `Game.rate` |
| Rate bounds and identity | `Game.Window.rateBounds`, `Game.Window.rateEq` |
| Even-date stopping probabilities | `Game.topCoin`, `Game.topCoin_valid` |
| Greedy rule with horizon restriction | `Game.front` |
| Odd-date support property | `Game.QuietStage` |
| Even-date paired arrivals | `Game.PairedStage` |
| Alternating distribution argument | `Game.Window.stages` |
| Single-stage maximality criterion | `Game.maximal_from_test` |
| Existence and feasibility of the greedy rule | `Game.Window.greedy` |
| Every greedy rule misses date 3, equation (10) | `Game.Window.greedy_skips` |

The date-2 mass identity (9) follows from the attainable greedy rate, the date-2 mass bound and current maximality. The proof of `Game.Window.greedy_skips` uses the same comparison.

### A.4. Construction and implementation of the optimal alternative

| Mathematical result | Lean declaration |
|---|---|
| Candidate masses (12) | `Game.qStar`, `Game.pStar` |
| Defining identity for $q^*$ | `Game.Window.qEq` |
| Bounds on $q^*$ | `Game.Window.qBounds` |
| Binding joint constraint in (11) | `Game.Window.tight` |
| Binding aggregate budget in (11) | `Game.Window.budget` |
| Date-2 stopping probabilities | `Game.splitAtTwo` |
| Validity of the date-2 probabilities | `Game.Window.splitCoin` |
| Date-3 stopping probabilities | `Game.stopPositive` |
| Complete alternative policy | `Game.deviation` |
| Silence after date 3 | `Game.deviation_silent` |
| Active distributions at dates 2 and 3 | `Game.Window.atTwo`, `Game.Window.atThree` |
| Date-2 recommendation mass and moment | `Game.Window.massTwo`, `Game.Window.meanTwo` |
| Date-3 recommendation mass and moment | `Game.Window.massThree`, `Game.Window.meanThree` |
| Feasibility of the alternative | `Game.Window.feasible` |
| Payoff identity (13) | `Game.Window.value` |

### A.5. Global optimality and universal refutation

| Mathematical result | Lean declaration |
|---|---|
| Recommendation masses lie in $[0,1]$ | `Game.mass_nonneg`, `Game.mass_le_one` |
| Convergence of the discounted payoff series | `Game.discounted_summable` |
| Finite-prefix payoff bound | `Game.prefix_payoff` |
| Full payoff bound (14) | `Game.payoff_upper` |
| Positivity of the supporting coefficient | `Game.Window.coefficient_pos` |
| Quantitative comparison (17) | `Game.Window.value_gap` |
| Global optimality of the alternative | `Game.Window.optimal` |
| Strict dominance over every greedy rule | `Game.Window.better` |
| Universal assertion | `Persuasion.UniversalGreedyOptimality` |
| Parameterized counterexample family, Theorem 1 | `Persuasion.counterexamples` |
| Negation of universal greedy optimality | `resolution` |

The linear programming interpretation in Section 8.2 explains the algebra underlying `Game.Window.value_gap`. The exact fractions in Section 9 are obtained by specializing the displayed formulas to the parameter values used in `resolution`. The final Lean declaration establishes the contradiction to universal optimality directly through the parameterized theorem.
