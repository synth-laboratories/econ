# FE-209 — A definable stochastic game with a nondefinable Shapley operator

*Research exposition · Graduate microeconomics*

## 1. The question and the result

Jérôme Bolte, Stéphane Gaubert and Guillaume Vigeral (2015) raise a question concerning the preservation of definability under the construction of a Shapley operator.[^1] In the formulation considered here, the question is whether every definable zero-sum stochastic game admits an o-minimal expansion of its underlying structure in which its entire mixed-strategy Shapley operator is definable.

**The answer is negative under the specified mixed-strategy interpretation.** There exists a two-state stochastic game with compact semialgebraic action spaces, continuous semialgebraic rewards and continuous semialgebraic transition probabilities whose Shapley operator is undefinable in every o-minimal expansion of the ordered real field.

The example satisfies considerably stronger numerical restrictions than the question requires. Rewards belong to $[0,1]$, and every transition probability belongs to $[1/4,3/4]$. Both players attain their respective security levels at every continuation vector.

The central observation is that an economically meaningful comparison between the two state values recovers an infinite discrete sequence. For the constructed operator $T$,

$$
\boxed{
\{t\in(0,1]:T(0,t)_0=T(0,t)_1\}
=
\{2^{-n}:n\in\mathbb N\}.
}
$$

Here and throughout, $\mathbb N=\{0,1,2,\ldots\}$.

An o-minimal structure cannot define this subset of the real line. Consequently, it cannot define the graph of $T$.

The construction also establishes a quantitative result about strategic complexity. **In state zero, at continuation vector $(0,2^{-n})$, the minimum cardinality of a finite set carrying an optimal maximizing probability is exactly $n+1$.** The same conclusion holds at every continuation vector satisfying $v_1-v_0=2^{-n}$, because changing the common continuation level adds an action-independent constant to the payoff.

In state one, every row probability is optimal. The minimum support size there is always one.

The principal formal results are `counterexample_over`, `IsShapley.coincidence_iff`, `sharp_support` and the concluding theorem `resolution`.

## 2. Economic environment

Consider a zero-sum stochastic game with state space

$$
S=\{0,1\}.
$$

At each state, the maximizing player chooses a row action

$$
a=(x,r)\in A=[0,1]^2,
$$

and the minimizing player chooses a column action

$$
c=(b,y,p)\in B=[0,1]^3.
$$

The maximizing player receives the current reward $g(s,a,c)$. Conditional on the state and actions, the next state has distribution $P(\cdot\mid s,a,c)$.

For a continuation vector $v=(v_0,v_1)\in\mathbb R^2$, the relevant one-stage payoff is

$$
G_s(v,a,c)
=
g(s,a,c)+\sum_{j=0}^1 P(j\mid s,a,c)v_j.
$$

Write $\Delta(A)$ and $\Delta(B)$ for the spaces of all Borel probability measures on the two action spaces. Players randomize independently. The Shapley operator is therefore

$$
T(v)_s
=
\max_{\mu\in\Delta(A)}
\min_{\nu\in\Delta(B)}
\int_{A\times B}G_s(v,a,c)\,
d(\mu\otimes\nu).
$$

There is no restriction on the cardinality of either player's support. The continuation vector is unrestricted, regardless of whether it can arise along a particular equilibrium history.

These specifications resolve two important ambiguities in the motivating question.

* **The optimization is over mixed strategies.** Pure-action max-min optimization on compact definable action spaces has a direct first-order description. Allowing arbitrary probability measures introduces an additional mathematical difficulty.
* **Definability concerns the entire operator.** A single o-minimal expansion must define the graph of $T$ over all continuation vectors. The expansion may depend on the game.

The economic question concerns the regularity of the optimization operation as continuation values vary. In particular, can strategic randomization introduce complexity absent from the underlying rewards and transitions?

The example shows that it can. Its mechanism exploits the ability to distribute probability across an increasing number of actions as the continuation difference approaches zero.

## 3. Construction of the primitives

The column player has three instruments. The coordinate $b$ tests how probability is distributed across scales. The coordinate $y$ tests the location of certain row actions that we will call return actions. The coordinate $p$ tests their total probability.

For $0<t\le 1$, the maximizing player can neutralize all three instruments by combining two neighboring collections of actions associated with successive powers of one half. The construction begins with a family of functions that makes this cancellation possible.

### 3.1 A family of tent functions

For real $b$ and $x$, define

$$
\tau_b(x)=\max\{0,\min\{x-b/2,b-x\}\}.
$$

For $b>0$, this is a triangular function supported on $[b/2,b]$, positive throughout its interior. Its peak occurs at $3b/4$, where its height is $b/4$.

Two properties drive the construction. First, for $b\in[0,1]$,

$$
\tau_b(0)=\tau_b(1)=0.
$$

Second, simultaneous contraction of both arguments gives

$$
\tau_{b/2}(x/2)=\frac12\tau_b(x).
$$

The column player can use $b$ to test whether the row player's chosen $x$ lies within a particular interval. The row player can exploit the scaling identity to arrange cancellation across successive intervals.

The tent function is continuous and piecewise linear in its two arguments. Its definition makes sense for arbitrary real parameters, although the column player's feasible choices of $b$ are restricted to $[0,1]$.

### 3.2 Rewards and transitions

Introduce the functions

$$
\begin{aligned}
U(a,c)
&=(1-r)\tau_b(x/2)-\tau_b(x)\\
&\quad-rx(x-y)+pr,\\[2mm]
D(a,c)
&=r(x-y)-p/2.
\end{aligned}
$$

In state zero, set

$$
g(0,a,c)=\frac12+\frac{U(a,c)}6
$$

and

$$
\begin{aligned}
P(0\mid0,a,c)&=\frac12-\frac{D(a,c)}6,\\
P(1\mid0,a,c)&=\frac12+\frac{D(a,c)}6.
\end{aligned}
$$

State one provides a benchmark independent of strategic behavior,

$$
g(1,a,c)=\frac12,
\qquad
P(0\mid1,a,c)=P(1\mid1,a,c)=\frac12.
$$

These are legitimate economic primitives. The elementary bounds

$$
-3\le U(a,c)\le3,
\qquad
-\frac32\le D(a,c)\le\frac32
$$

follow from the unit-cube restrictions and the bounds on the tent functions.

For example, expanding the expression for $U$ gives

$$
U=(1-r)\tau_b(x/2)-\tau_b(x)-rx^2+rxy+pr.
$$

Each unsigned term belongs to $[0,1]$, which immediately supplies the stated bounds. Similarly, $D=rx-ry-p/2$ satisfies the required inequalities.

Hence rewards lie in $[0,1]$, transition probabilities lie in $[1/4,3/4]$, and each transition row sums to one.

The primitives involve polynomial operations, rational constants, minima and maxima. Their graphs are semialgebraic, and they are continuous on compact action spaces. In particular, the game is definable over the ordered real field itself.

The formal result `admissible_game` establishes the corresponding admissibility conditions for every definability system considered in the Lean development.

## 4. Reduction to an auxiliary zero-sum game

Let

$$
t=v_1-v_0,
\qquad
C(v)=\frac{1+v_0+v_1}{2}.
$$

After substituting the transition probabilities, the two stage payoffs become

$$
G_0(v,a,c)=C(v)+\frac16H(t,a,c),
\qquad
G_1(v,a,c)=C(v),
$$

where

$$
\begin{aligned}
H(t,a,c)
={}&(1-r)\tau_b(x/2)-\tau_b(x)\\
&+r(x-y)(t-x)+p(r-t/2).
\end{aligned}
$$

Indeed,

$$
H(t,a,c)=U(a,c)+tD(a,c).
$$

This identity explains why the auxiliary parameter $t$ is economically admissible. It enters the stage payoff through the relative attractiveness of the two successor states. Neither primitive takes a continuation vector as an argument.

Write $Z(t)$ for the mixed-strategy value of the auxiliary game with payoff $H(t,\cdot,\cdot)$. Once existence is established,

$$
\boxed{
\begin{aligned}
T(v)_0&=C(v)+\frac{Z(t)}6,\\
T(v)_1&=C(v).
\end{aligned}
}
$$

Thus the strategic value difference is exactly $Z(t)/6$.

The reduction also makes the roles of the column instruments transparent. In the expected auxiliary payoff, the coefficient of $p$ is

$$
\mathbb E_\mu[r]-\frac t2,
$$

while the coefficient of $y$ is

$$
\mathbb E_\mu[r(x-t)].
$$

For a row strategy using only $r=0$ and $r=1$, the first expression compares the probability of a return action with $t/2$. When that probability is positive, the second compares the conditional mean location of return actions with $t$.

The remaining task is to compute $Z$. The proof does so by constructing matching security strategies for both players.

## 5. The value on successive dyadic intervals

Define

$$
q_n=2^{-n},\qquad n=0,1,2,\ldots.
$$

For a given $n$, write

$$
l=q_{n+1},\qquad u=q_n.
$$

In particular, $u=2l$. The key assertion is that whenever $l\le t\le u$,

$$
\boxed{
Z(t)=-\frac t2(t-l)(u-t).
}
\tag{1}
$$

This expression vanishes at the two endpoints and is strictly negative throughout the interior. Establishing both security inequalities is essential.

### 5.1 The maximizing player's strategy

Define three types of pure row actions,

$$
h_k=(q_k,0),\qquad
e_k=(q_k,1),\qquad
o=(0,0).
$$

We call these the halving, return and idle actions.

For an integer $m\ge0$, consider the unnormalized collection of actions

$$
h_0,h_1,\ldots,h_{m-1},e_m.
$$

Call this collection *path $m$*. A path describes a finite mixture within a single stage game. Its terminology imposes no intertemporal sequence of moves. In particular, path zero consists solely of $e_0$.

Holding the column action fixed, a halving action gives

$$
H(t,h_k,c)
=
\tau_b(q_{k+1})-\tau_b(q_k)-pt/2.
$$

Summing over $k=0,\ldots,m-1$, all intermediate tent terms cancel. Since $q_0=1$ and $\tau_b(1)=0$, the sum is

$$
\tau_b(q_m)-mpt/2.
$$

The return action contributes

$$
-\tau_b(q_m)+(q_m-y)(t-q_m)+p(1-t/2).
$$

Consequently, the total payoff of path $m$ is

$$
L_m(t,c)
=
(q_m-y)(t-q_m)
+p\left(1-\frac{(m+1)t}{2}\right).
\tag{2}
$$

The entire dependence on $b$ has disappeared. This cancellation holds simultaneously against every pure column action.

#### Choosing the mixing weights

The row player combines paths $n+1$ and $n$. Assign weight $\alpha$ to each action occurrence in the first path and weight $\beta$ to each occurrence in the second. Any remaining probability will be assigned to the idle action.

The two return actions are located at $l$ and $u$, with respective probabilities $\alpha$ and $\beta$.

To eliminate dependence on $p$, the total probability of return actions must equal $t/2$. To eliminate dependence on $y$, their conditional mean location must equal $t$. These requirements give

$$
\alpha+\beta=\frac t2,
\qquad
\alpha l+\beta u=\frac{t^2}{2}.
$$

Solving the two equations yields

$$
\alpha=\frac t2\frac{u-t}{u-l},
\qquad
\beta=\frac t2\frac{t-l}{u-l}.
$$

These weights are nonnegative and satisfy

$$
\alpha+\beta=\frac t2,
\qquad
\alpha(t-l)=\beta(u-t).
\tag{3}
$$

#### Verifying the probability budget

The probability budget requires care because the paths have different lengths. Their combined mass is

$$
M=(n+2)\alpha+(n+1)\beta.
$$

The elementary estimate

$$
(k+1)q_k\le1
\tag{4}
$$

holds for every $k$. The base case is immediate. If the estimate holds at $k$, then

$$
(k+2)q_{k+1}
=
\frac{(k+1)q_k+q_k}{2}
\le1.
$$

Therefore,

$$
M\le(n+2)\frac t2
\le(n+2)q_{n+1}\le1.
$$

Assign the remaining probability $1-M$ to $o$. Overlapping occurrences of an action receive the sum of their assigned weights.

This produces a genuine probability measure on $A$.

#### Computing the guaranteed payoff

Since

$$
H(t,o,c)=-pt/2,
$$

equation (2) gives the expected payoff

$$
\begin{aligned}
&\alpha L_{n+1}(t,c)+\beta L_n(t,c)
+(1-M)H(t,o,c)\\
&\quad=
\alpha(l-y)(t-l)
+\beta(u-y)(t-u)\\
&\qquad\quad+p(\alpha+\beta-t/2).
\end{aligned}
$$

The first identity in (3) eliminates the $p$-term. The second eliminates dependence on $y$.

The resulting expression is

$$
\begin{aligned}
&\alpha(l-y)(t-l)+\beta(u-y)(t-u)\\
&\qquad=-(\alpha+\beta)(t-l)(u-t)\\
&\qquad=-\frac t2(t-l)(u-t).
\end{aligned}
$$

The constructed probability therefore equalizes every pure column action at the claimed value. This proves the required lower bound.

The formal result is `row_equalizer`.

### 5.2 The minimizing player's strategy

The column player fixes

$$
y=l+u-t,
\qquad
p=(t-l)(u-t)
$$

and randomizes uniformly over

$$
b\in\{q_0,\ldots,q_n\}.
$$

This is feasible because $y\in[l,u]\subseteq[0,1]$, while $p$ is the product of two numbers in $[0,1]$.

For $m\ge0$, define the aggregate tent function

$$
F_m(x)=\sum_{k=0}^{m-1}\tau_{q_k}(x).
$$

Two inequalities control the payoff from every row deviation.

First, the scaling identity for tents and $\tau_1(x/2)=0$ for $x\in[0,1]$ give

$$
F_{n+1}(x/2)=\frac12F_n(x)
\le F_{n+1}(x).
\tag{5}
$$

Second,

$$
(n+1)(x-l)(u-x)\le F_{n+1}(x).
\tag{6}
$$

To verify (6), observe that outside $[l,u]$ its left-hand side is nonpositive. Inside that interval,

$$
\begin{aligned}
(x-l)(u-x)
&\le l\min\{x-l,u-x\}\\
&=l\tau_u(x),
\end{aligned}
$$

because both distances are at most $u-l=l$.

Equation (4) implies $(n+1)l\le1$, and $\tau_u$ is one of the nonnegative summands of $F_{n+1}$. Hence

$$
(n+1)(x-l)(u-x)
\le \tau_u(x)
\le F_{n+1}(x).
$$

The column player's choice of $y,p$ yields the algebraic identity

$$
(x-y)(t-x)+p=(x-l)(u-x).
\tag{7}
$$

Let $N=n+1$ and $F=F_{n+1}$. Using (7), the expected auxiliary payoff against an arbitrary pure row $(x,r)$ becomes

$$
\begin{aligned}
-\frac{tp}{2}
&+\frac{1-r}{N}\big[F(x/2)-F(x)\big]\\
&+\frac rN\big[N(x-l)(u-x)-F(x)\big].
\end{aligned}
$$

Both bracketed expressions are nonpositive by (5) and (6). Their coefficients are nonnegative. Hence the expected payoff is at most

$$
-\frac{tp}{2}
=
-\frac t2(t-l)(u-t).
$$

This proves the matching upper bound, including at the endpoints of the interval.

Economically, the minimizing player distributes monitoring across a finite collection of scales. The aggregate penalty simultaneously controls deviations that exploit the halving component and deviations that exploit the return component.

The formal results `column_guarantee` and `secures_interval` establish the upper bound and combine it with the maximizing player's guarantee.

## 6. From security strategies to the entire Shapley operator

### 6.1 Unrestricted mixed deviations

The preceding strategies have been checked against pure deviations. The economic model permits arbitrary Borel probabilities, so a further argument is needed.

For each fixed $t$, the function $H$ is continuous on the compact product $A\times B$. It is bounded and integrable under every product probability. Fubini's identity gives

$$
\begin{aligned}
\int_{A\times B}H(t,a,c)\,d(\mu\otimes\nu)
&=
\int_B\left(\int_A H(t,a,c)\,d\mu(a)\right)d\nu(c)\\
&=
\int_A\left(\int_B H(t,a,c)\,d\nu(c)\right)d\mu(a).
\end{aligned}
$$

Integrating the row guarantee against any column probability preserves its lower bound. Integrating the column guarantee against any row probability preserves its upper bound.

The constructed strategies therefore attain a saddle value against unrestricted mixed deviations. The finite mixtures used in the construction serve as explicit witnesses to optimality. All Borel probability measures remain available to both players.

In the Lean development, `Secures.isValue` implements the passage from pure-deviation guarantees in the auxiliary game to mixed-deviation guarantees in the stochastic stage game.

### 6.2 Attainment of the literal max-min

The literal max-min also requires an attained minimum for every row probability $\mu$.

For fixed $\mu$, define

$$
\phi_\mu(c)=\int_A G_s(v,a,c)\,d\mu(a).
$$

Uniform continuity of the stage payoff on the compact action product implies continuity of $\phi_\mu$. Consequently, $\phi_\mu$ attains its minimum at some $c^*\in B$.

For every column probability $\nu$,

$$
\int_B\phi_\mu(c)\,d\nu(c)\ge\phi_\mu(c^*).
$$

The point mass at $c^*$ achieves equality. Thus

$$
\min_{\nu\in\Delta(B)}
\int_{A\times B}G_s(v,a,c)\,d(\mu\otimes\nu)
=
\min_{c\in B}\phi_\mu(c).
$$

The matching security inequalities establish attainment of the outer maximum. The maximizing strategy guarantees at least the candidate value, and the minimizing strategy ensures that no row probability can obtain a larger minimum.

Uniqueness follows by evaluating the maximizing guarantee for one candidate value against the minimizing guarantee for another, and then reversing their roles.

The formal result `maxMinOperator_iff` establishes the equivalence, for this game, between the attained max-min formulation and the formulation using matching mixed-strategy guarantees.

### 6.3 Continuation differences outside the dyadic intervals

For completeness, the auxiliary game also has explicit values outside $(0,1]$.

**When $t\le0$.** The row action $(0,0)$ gives

$$
H(t,(0,0),c)=-pt/2\ge0.
$$

The column action $(0,0,0)$ gives

$$
H(t,(x,r),(0,0,0))=rx(t-x)\le0.
$$

Hence $Z(t)=0$.

**When $t\ge1$.** The row action $(1,1)$ gives

$$
H(t,(1,1),c)
=
(1-y)(t-1)+p(1-t/2).
$$

The first term is nonnegative, so this action guarantees

$$
\min\{0,1-t/2\}.
$$

For the matching upper bound, consider the column action $(0,1,p)$. Against any row action,

$$
\begin{aligned}
H(t,(x,r),(0,1,p))
&=r(x-1)(t-x)+p(r-t/2)\\
&\le p(1-t/2).
\end{aligned}
$$

Choosing $p=0$ when $1\le t\le2$ and $p=1$ when $t\ge2$ establishes the desired upper bound.

Thus

$$
Z(t)=\min\{0,1-t/2\}
\qquad\text{for }t\ge1.
$$

### 6.4 The complete operator

Every $t\in(0,1]$ belongs to a dyadic interval because $q_n\downarrow0$. Combining the preceding results gives the complete auxiliary value,

$$
\boxed{
Z(t)=
\begin{cases}
0,&t\le0,\\[1mm]
-\dfrac t2(t-q_{n+1})(q_n-t),
&q_{n+1}\le t\le q_n,\quad n\in\mathbb N,\\[2mm]
\min\{0,1-t/2\},&t\ge1.
\end{cases}
}
\tag{8}
$$

The formulas agree wherever their domains overlap.

Consequently, the unique Shapley operator on all of $\mathbb R^2$ is

$$
\boxed{
T(v)=
\left(
\frac{1+v_0+v_1}{2}+\frac{Z(v_1-v_0)}6,\,
\frac{1+v_0+v_1}{2}
\right).
}
\tag{9}
$$

The piecewise formula follows from `secures_nonpos`, `secures_interval`, `secures_large`, `covering_interval` and `IsShapley.eval`. Existence and uniqueness follow from `exists_shapley` and `IsShapley.unique`.

## 7. A worked example

Take $v=(0,3/8)$. Then $t=3/8$ belongs to the interval with endpoints $l=1/4$ and $u=1/2$.

The row construction gives

$$
\alpha=\beta=\frac3{32}.
$$

Path two consists of $h_0,h_1,e_2$, while path one consists of $h_0,e_1$. Combining these paths and the idle action produces the following distribution.

| Row action | Probability |
|---|---:|
| $(1,0)$ | $6/32$ |
| $(1/2,0)$ | $3/32$ |
| $(1/4,1)$ | $3/32$ |
| $(1/2,1)$ | $3/32$ |
| $(0,0)$ | $17/32$ |

The minimizing player chooses

$$
y=\frac38,\qquad p=\frac1{64},
$$

and assigns equal probability to $b=1$ and $b=1/2$.

The auxiliary value is

$$
Z(3/8)
=
-\frac{3}{16}\frac18\frac18
=
-\frac3{1024}.
$$

The benchmark value is

$$
C(0,3/8)=\frac{11}{16}.
$$

Consequently,

$$
T(0,3/8)_0=\frac{11}{16}-\frac1{2048},
\qquad
T(0,3/8)_1=\frac{11}{16}.
$$

At either neighboring endpoint, $1/4$ or $1/2$, the two state values coincide. This exact calculation illustrates the pattern that repeats at every smaller dyadic scale.

## 8. The definability obstruction

An expansion of the ordered real field is **o-minimal** if every definable subset of the real line is a finite union of intervals and points. Definability here allows real parameters.

Suppose that some o-minimal expansion defines the entire graph

$$
\Gamma_T
=
\{(v_0,v_1,w_0,w_1):T(v_0,v_1)=(w_0,w_1)\}.
$$

Consider the unary relation

$$
E=
\{t\in\mathbb R:0<t\le1,\ \exists z\in\mathbb R\;(0,t,z,z)\in\Gamma_T\}.
$$

Polynomial substitution, intersection and existential projection preserve definability. Hence $E$ would be definable in the same structure.

By construction,

$$
T(0,t)_0-T(0,t)_1=\frac{Z(t)}6.
$$

At every $q_n$, equation (1) gives $Z(q_n)=0$. Conversely, if $q_{n+1}<t<q_n$, all three factors in

$$
\frac t2(t-q_{n+1})(q_n-t)
$$

are strictly positive. The value difference is therefore strictly negative.

It follows that

$$
\boxed{
E=\{q_n:n\in\mathbb N\}
=\{1,1/2,1/4,1/8,\ldots\}.
}
\tag{10}
$$

The restriction $0<t\le1$ matters. Equation (8) shows that the state values also coincide for other continuation differences, including all $t\le0$ and all $t\in[1,2]$. Intersecting with $(0,1]$ isolates the infinite discrete sequence.

This sequence cannot be a finite union of order-convex subsets of $\mathbb R$. To see this, suppose an order-convex subset of $E$ contains two distinct members $q_m<q_n$. Then $m\ge n+1$, so

$$
q_m\le q_{n+1}
<
\frac{q_{n+1}+q_n}{2}
<
q_n.
$$

Order convexity would require the subset to contain the displayed midpoint. That midpoint lies strictly between consecutive dyadic values and is absent from $E$.

Each order-convex subset of $E$ can therefore contain at most one member of the sequence. Finitely many such subsets cannot cover the infinite set $E$.

This contradicts o-minimality.

**The graph of $T$ is undefinable in every o-minimal expansion of the ordered real field.**

The argument applies even to an expansion selected after observing the game and its operator. Adding definable functions cannot remove the contradiction because the required closure properties persist in every expansion.

The formal results `IsShapley.coincidence_iff` and `graph_impossible` establish the coincidence characterization and the resulting impossibility theorem.

## 9. Why optimal support sizes grow

The construction yields a separate result about the extent of strategic randomization.

For a probability measure $\mu$ on $A$, say that a finite set $F\subseteq A$ *carries* $\mu$ if

$$
\mu(F)=1.
$$

This formulation measures the minimum number of actions needed to carry all the probability mass. It also permits comparison with optimal strategies that have infinite support.

**Proposition.** In state zero, at continuation vector $v=(0,q_n)$, the minimum cardinality of a finite set carrying an optimal maximizing probability is exactly $n+1$.

Equivalently,

$$
\boxed{
\min\left\{
|F|:
\begin{array}{l}
F\subseteq A\text{ is finite},\\
\mu(F)=1\text{ for some optimal row probability }\mu\\
\text{in state zero at }v=(0,q_n)
\end{array}
\right\}=n+1.
}
\tag{11}
$$

### 9.1 An optimal strategy using $n+1$ actions

At $t=q_n$, equation (2) becomes

$$
L_n(q_n,c)
=
p\left(1-\frac{(n+1)q_n}{2}\right).
$$

Equation (4) implies

$$
1-\frac{(n+1)q_n}{2}\ge0.
$$

The uniform probability on path $n$,

$$
\mu_n=
\frac1{n+1}
\left(
\sum_{k=0}^{n-1}\delta_{h_k}
+\delta_{e_n}
\right),
$$

therefore guarantees a nonnegative auxiliary payoff against every pure column action.

The auxiliary value at $q_n$ is zero. By the mixed-payoff reduction and the extension to arbitrary mixed deviations, $\mu_n$ is optimal in state zero at $v=(0,q_n)$.

The strategy uses $n+1$ distinct actions, establishing the upper bound.

### 9.2 Disjoint bands of row actions

For the lower bound, define the auxiliary test functions

$$
B_k(x)=\tau_{4q_k/3}(x).
$$

Their positive regions among feasible row coordinates are

$$
I_k=
\left(\frac{2q_k}{3},\frac{4q_k}{3}\right)
\cap[0,1].
$$

These regions are pairwise disjoint. Indeed, the upper endpoint of the unrestricted interval for $k+1$ equals the lower endpoint of the unrestricted interval for $k$,

$$
\frac{4q_{k+1}}3=\frac{2q_k}3.
$$

Neither unrestricted interval contains this common endpoint.

Notice that $B_0(x)=\tau_{4/3}(x)$, even though a feasible column action must satisfy $b\le1$. This causes no difficulty. The tent function is defined for arbitrary real parameters, and $B_0$ serves as an auxiliary test function. Every actual column deviation used below has a feasible parameter $b$.

Let $\mu$ be any optimal row probability in state zero at $v=(0,q_n)$. Since the corresponding auxiliary value is zero, optimality is equivalent to

$$
\int_A H(q_n,a,c)\,d\mu(a)\ge0
\qquad\text{for every }c\in B.
\tag{12}
$$

The formal result `dyadic_optimal_iff` establishes this equivalence.

### 9.3 Positive mass in the last band

Choose the column action

$$
b=0,\qquad y=q_n,\qquad p=(q_n/3)^2.
$$

Every coordinate belongs to $[0,1]$, and $p>0$.

The resulting auxiliary payoff satisfies

$$
\begin{aligned}
H(q_n,a,c)
&=-r(x-q_n)^2+p(r-q_n/2)\\
&=r\left(x-\frac{2q_n}{3}\right)
\left(\frac{4q_n}{3}-x\right)
-\frac{pq_n}{2}.
\end{aligned}
$$

The quadratic bound used in Section 5.2 applies with

$$
l'=\frac{2q_n}{3},
\qquad
u'=\frac{4q_n}{3}=2l'.
$$

It gives

$$
\left(x-\frac{2q_n}{3}\right)
\left(\frac{4q_n}{3}-x\right)
\le \frac{2q_n}{3}B_n(x)
\le B_n(x).
$$

Since $0\le r\le1$ and $B_n(x)\ge0$,

$$
H(q_n,a,c)\le B_n(x)-\frac{pq_n}{2}.
$$

Taking expectations and applying (12) yields

$$
\boxed{
\mathbb E_\mu[B_n(x)]\ge\frac{pq_n}{2}>0.
}
\tag{13}
$$

Thus an optimal row probability must assign positive mass to the last band.

### 9.4 Propagating the lower bound to earlier bands

For any $k\ge0$, choose

$$
b=\frac{4q_{k+1}}3,\qquad
y=q_n,\qquad
p=0.
$$

This is a feasible column action because

$$
0<b=\frac{2q_k}{3}\le\frac23.
$$

In particular, the deviation used to obtain information about $B_0$ has $b=2/3$.

The scaling identity gives

$$
\tau_b(x/2)=\frac12 B_k(x),
\qquad
\tau_b(x)=B_{k+1}(x).
$$

Consequently,

$$
\begin{aligned}
H(q_n,a,c)
&=\frac{1-r}{2}B_k(x)-B_{k+1}(x)
-r(x-q_n)^2\\
&\le B_k(x)-B_{k+1}(x).
\end{aligned}
$$

Optimality and equation (12) imply

$$
\mathbb E_\mu[B_k(x)]
\ge
\mathbb E_\mu[B_{k+1}(x)].
\tag{14}
$$

Combining (13) and (14) establishes

$$
\mathbb E_\mu[B_k(x)]>0
\qquad\text{for every }k=0,\ldots,n.
$$

### 9.5 Counting the required actions

Each $B_k$ is nonnegative. Positive expectation implies positive probability of its positive region,

$$
\mu\bigl(\{(x,r)\in A:x\in I_k\}\bigr)>0.
$$

Every set carrying all the mass of $\mu$ must intersect each of these $n+1$ disjoint regions. The intersections require at least $n+1$ distinct actions.

This argument applies to every optimal Borel probability, including probabilities with infinite support. In particular, every finite set carrying an optimal row probability has cardinality at least $n+1$.

Together with the uniform path strategy, this proves equation (11). The formal result is `sharp_support`.

### 9.6 State dependence and the common continuation level

The formal definition `optimalSupportSizes` concerns state zero and the continuation vector

$$
\operatorname{axis}(q_n)=(0,q_n).
$$

The result extends immediately to arbitrary vectors with the same continuation difference. For any $d\in\mathbb R$, the stage identity from `stage_eq` and the corresponding mixed-payoff identity imply

$$
G_s(v+(d,d),a,c)=G_s(v,a,c)+d.
$$

Every mixed payoff increases by the same amount, so the set of optimal row probabilities remains unchanged.

Consequently, the minimum support size in state zero is $n+1$ whenever

$$
v_1-v_0=q_n.
$$

In state one, the payoff is independent of both players' actions. Every row probability is optimal there, including every point mass. The minimum support size is therefore one at every continuation vector.

### 9.7 The connection with definability

The sharp support result explains why a familiar finite-dimensional approach to definability cannot succeed in this example.

Suppose there were a fixed positive integer $K$ such that, at every state and continuation vector, some optimal maximizing probability were carried by at most $K$ actions. Write

$$
\Delta_K=
\left\{
(\lambda_1,\ldots,\lambda_K)\in[0,1]^K:
\sum_{i=1}^K\lambda_i=1
\right\}.
$$

The value could then be computed as

$$
T(v)_s=
\max_{\substack{(a_1,\ldots,a_K)\in A^K\\
\lambda\in\Delta_K}}
\min_{c\in B}
\sum_{i=1}^K\lambda_iG_s(v,a_i,c).
\tag{15}
$$

Allowing zero weights accommodates strategies using fewer than $K$ actions. The reduction to pure column deviations follows from Section 6.2.

Equation (15) describes a finite-dimensional optimization problem with definable feasible sets and a definable objective. Its attained extrema can be expressed by first-order quantification over real tuples. The graph of $T$ would therefore be definable in the original structure.

The example rules out such a uniform support bound. The exact calculation in equation (11) quantifies how the required support grows.

Unbounded support requirements alone would be insufficient to prove nondefinability. The independent coincidence-set argument in Section 8 supplies that conclusion.

## 10. Logical scope, nonvacuity and limitations

### 10.1 The scope of the negative answer

The result addresses the following formulation of the motivating question.

> Given a finite-state zero-sum stochastic game with compact definable action sets and continuous definable rewards and transitions, does there exist an o-minimal expansion of the underlying structure in which the entire mixed-strategy Shapley operator is definable?

The construction gives a negative answer even when the underlying primitives are semialgebraic and the transition probabilities are uniformly bounded away from zero and one.

The same fixed game works over every o-minimal base considered in the formalization. Moreover, the impossibility argument excludes every o-minimal expansion satisfying the specified closure properties, independently of its relationship to the original base.

The quantifiers are important. An expansion may be selected specifically for this game after its operator is known. It must still define the entire graph in a single structure, and the coincidence-set argument rules this out.

### 10.2 The existence of an o-minimal base

In conventional model theory, the standard quantifier-elimination theorem for real closed fields supplies the o-minimality of the ordered real field.

The supplied Lean development uses an extensional presentation of definability. It constructs a system of predicates determined by finitely many polynomial signs, establishes its closure under the required operations and proves its unary o-minimality.

It then deduces o-minimality of the smallest definability system in that presentation. This establishes nonvacuity of the formal negative answer. There is an o-minimal base in which the game's primitives are definable.

Appendix A explains the relationship between this construction and the usual model-theoretic formulation.

### 10.3 The complete operator and finite-horizon values

The distinction between the entire operator and the continuation vectors encountered in a particular dynamic problem is substantive.

For this example, if $v=(d,d)$, then $v_1-v_0=0$ and $Z(0)=0$. Equation (9) gives

$$
T(d,d)=(d+1/2,d+1/2).
$$

Consequently,

$$
T^m(0,0)=(m/2,m/2)
$$

for every nonnegative integer $m$.

Under the usual total-payoff finite-horizon recursion with zero terminal payoff, the $m$-stage average values therefore satisfy

$$
\frac1mT^m(0,0)=(1/2,1/2)
\qquad(m\ge1).
$$

The complete continuation operator is nondefinable even though these finite-horizon average values are constant.

This calculation is a direct consequence of the explicit operator formula. It illustrates why the scope of the definability question matters.

### 10.4 Boundaries of the conclusion

Three boundaries delimit the result.

* **Mixed strategies are essential to the formulation.** Pure-action max-min optimization over definable compact sets admits a direct first-order description. The present result concerns unrestricted independent probability measures.
* **The object is the complete continuation operator.** The argument establishes no general impossibility theorem about asymptotic values, discounted-value limits or definable selections of optimal strategies.
* **The formal presentation has a specific scope.** Its extensional definition of expansions suffices for the contradiction. A general translation theorem from arbitrary first-order languages into that presentation lies outside the supplied development.

The economic lesson is that even elementary, bounded and continuous stochastic primitives can generate infinitely many distinct regions of strategic adjustment. The equality of the two state values records these adjustments in a form incompatible with unary o-minimality.

---

## Appendix A. The formal treatment of definability

### A.1 Definability systems

The Lean structure `RealExpansion` represents an expansion of the ordered real field through its definable relations in finite arities.

It requires the following properties.

1. Polynomial inequalities with arbitrary real parameters are definable.
2. Definable relations are closed under intersection and complementation.
3. Substitution of polynomial terms preserves definability.
4. Existential projection of a real coordinate preserves definability.

The predicate `RealExpansion.Extends` expresses inclusion of definable relations. In particular, $S$ extends $R$ when every relation definable in $R$ is also definable in $S$.

The predicate `RealExpansion.OMinimal` requires every definable unary relation to be a finite union of order-convex subsets of $\mathbb R$. Singletons are included among the order-convex subsets.

Ordinary first-order expansions of the ordered real field, with real parameters allowed, satisfy these closure requirements. They are sufficient for the graph argument because the only operations needed to recover the coincidence set are polynomial substitution, Boolean operations and existential projection.

### A.2 The minimal system

The formal definition `orderedField` takes the intersection of all definability systems represented by `RealExpansion`.

For a predicate $P$ of finite arity, its defining condition is

$$
\texttt{orderedField.Defines}(P)
\quad\Longleftrightarrow\quad
\forall R:\texttt{RealExpansion},\ R.\texttt{Defines}(P).
$$

Every such system therefore extends `orderedField`.

The result `orderedField_ominimal_iff` establishes

$$
\texttt{orderedField.OMinimal}
\quad\Longleftrightarrow\quad
\exists R:\texttt{RealExpansion},\ R.\texttt{OMinimal}.
$$

The forward implication uses `orderedField` itself as a witness. For the reverse implication, every unary relation definable in the minimal system is definable in any proposed o-minimal witness.

It is consequently enough to construct one o-minimal definability system satisfying the closure requirements.

### A.3 Polynomial signs and existential projection

The supplied development constructs such a witness using polynomial signs.

The predicate `QE.QFree` describes relations whose truth is determined by the signs of finitely many polynomial terms. The comparison `QE.SameSign` distinguishes negative, zero and positive values by recording both weak comparisons with zero.

For unary predicates, the argument is elementary. Each nonzero polynomial has finitely many roots. Between consecutive roots, its sign is constant. A finite family of polynomials therefore partitions the real line into finitely many order-convex regions on which every relevant sign is fixed.

This establishes `QE.QFree.unary`.

Existential projection requires a more substantial argument. The proof first parametrizes the real line by

$$
z=\frac{2w-1}{w(1-w)},
\qquad 0<w<1.
$$

This map is surjective onto $\mathbb R$. Its denominator is strictly positive on the open unit interval, so clearing denominators preserves polynomial signs.

The projection problem is thereby reduced to the transfer of realizable sign patterns for finite families of univariate polynomials whose coefficients depend polynomially on the remaining parameters.

The transfer argument proceeds by degree induction. Several auxiliary constructions handle the effects of parameter specialization.

* Leading-term truncation handles the disappearance of a leading coefficient.
* Polynomial pseudo-division supplies lower-degree representatives of signs at roots.
* Degree-decreasing derivative polynomials control behavior between roots.
* Secant and intermediate-value arguments establish the required interior sign comparisons.

These steps ensure that finitely many polynomial sign tests on the parameters suffice to determine whether the original existential condition is satisfied.

The resulting projection theorem allows the construction of `QE.signExpansion`. Its definable predicates satisfy `QE.QFree`, and `QE.QFree.unary` supplies unary o-minimality.

Applying `orderedField_ominimal_iff` then yields `QE.orderedField_ominimal`.

### A.4 Relationship to conventional semialgebraicity

The ordinary mathematical description of the game's primitives as semialgebraic follows directly from their explicit formulas.

The formal development separately establishes their definability in every `RealExpansion` and constructs an o-minimal witness through polynomial signs. These results establish the existence of an admissible o-minimal base within the chosen formal presentation.

The supplied file does not explicitly prove an equivalence between `orderedField.Defines` and a conventional syntactic definition of semialgebraicity. Nor does it provide a general translation theorem for arbitrary first-order languages.

Neither equivalence is needed for the coincidence-set contradiction. The closure properties used in Section 8 hold in the conventional model-theoretic setting as well.

---

## Appendix B. Lean declaration guide

The following guide identifies the declarations in the supplied `FE209` source corresponding to the principal arguments. Names are relative to the `FE209` namespace unless otherwise indicated.

### B.1 Economic environment and primitives

| Mathematical content | Lean declarations |
|---|---|
| States and continuation vectors | `State`, `V` |
| Action spaces | `Coord`, `A`, `B`, `compact_actions` |
| Unrestricted probability measures | `MixedAction`, `mixedAction_probability` |
| Tent functions and scaling | `tent`, `tent_nonneg`, `tent_at_zero`, `tent_at_one`, `tent_mem`, `tent_half` |
| Primitive formulas | `rawU`, `rawSlope`, `reward`, `transition` |
| Numerical restrictions | `rawU_bounds`, `rawSlope_bounds`, `reward_bounds`, `transition_bounds`, `transition_total` |
| Continuity | `continuous_reward`, `continuous_transition`, `continuous_H`, `continuous_stage` |
| Definability of the primitives | `ByTerms`, `RealExpansion.defines_rowCube`, `RealExpansion.defines_columnCube`, `RealExpansion.defines_reward`, `RealExpansion.defines_transition` |
| Admissibility | `AdmissibleGame`, `admissible_game` |

### B.2 Stage-game reduction and security strategies

| Mathematical content | Lean declarations |
|---|---|
| Stage and mixed payoffs | `stage`, `mixed`, `H`, `baseline`, `auxiliaryMixed` |
| Reduction identities | `stage_eq`, `mixed_eq` |
| Dyadic sequence and bounds | `q`, `q_zero`, `q_succ`, `q_pos`, `q_mem`, `q_mass` |
| Row actions and paths | `halveAction`, `returnAction`, `idle`, `pathSum` |
| Telescoping identities | `sum_halves`, `pathSum_H`, `idle_H` |
| Realization of finite weighted measures | `Weights`, `Weights.empty`, `Weights.point`, `Weights.add`, `Weights.scale`, `Weights.sum_range`, `Weights.prob`, `weights_path` |
| Row mixture and lower bound | `loss`, `path_funding`, `two_returns`, `row_equalizer` |
| Aggregate tent estimates | `tentTotal`, `tentTotal_half`, `tentTotal_contract`, `quadratic_tent`, `tentTotal_dominates` |
| Column strategy and upper bound | `columnAt`, `column_total`, `column_estimate`, `column_guarantee` |
| Matching guarantees | `Secures`, `secures_pure`, `secures_interval` |
| Remaining continuation differences | `secures_nonpos`, `secures_large`, `covering_interval`, `exists_secures` |
| Endpoint and interior values | `secures_dyadic`, `interval_strict_loss` |

### B.3 Mixed deviations, attainment and uniqueness

| Mathematical content | Lean declarations |
|---|---|
| Integrability | `integrable_continuous_compact`, `integrable_H`, `mean_slice_integrable` |
| Continuity of integrated payoffs | `continuous_mean`, `continuous_mean_swap` |
| Product-measure integration | `compact_expectation_nonneg`, `compact_expectation`, `compact_expectation_rev` |
| Extension to mixed deviations | `auxiliary_lower`, `auxiliary_upper`, `Secures.isValue` |
| Attained saddle values | `IsValue`, `IsValue.unique`, `IsShapley` |
| Existence and evaluation | `exists_shapley`, `IsShapley.unique`, `IsShapley.eval` |
| Literal max-min formulation | `IsMaxMin`, `IsMaxMinOperator` |
| Attainment of the inner minimum | `againstColumn`, `continuous_againstColumn`, `mixed_by_column`, `exists_minimum` |
| Equivalence of value formulations | `IsValue.isMaxMin`, `IsMaxMin.unique`, `maxMinOperator_iff` |

### B.4 Definability obstruction

| Mathematical content | Lean declarations |
|---|---|
| Continuation axis | `axis`, `axis_zero`, `axis_one` |
| State-value difference | `IsShapley.axis_gap` |
| Exact coincidence set | `IsShapley.coincidence_iff` |
| Dyadic separation | `q_strictAnti`, `gap_not_dyadic` |
| Failure of unary o-minimality | `FiniteIntervals`, `dyadic_not_finiteIntervals` |
| Definability systems | `RealTerm`, `RealExpansion`, `RealExpansion.OMinimal`, `RealExpansion.Extends` |
| Graph substitution and projection | `operatorGraph`, `graphProbe`, `graphProbe_term`, `graphProbe_iff` |
| Impossibility theorem | `graph_impossible`, `counterexample_over` |

### B.5 Sharp support requirements

| Mathematical content | Lean declarations |
|---|---|
| Optimal row probabilities | `IsOptimalRow` |
| State-zero dyadic value | `dyadic_maxMin`, `mixed_axis_zero` |
| Characterization by pure column tests | `dyadic_optimal_iff` |
| Optimal uniform path strategy | `uniform_path_optimal` |
| Auxiliary band functions | `bandTent`, `bandTent_nonneg`, `bandTent_integrable` |
| Expected-payoff tests | `optimal_test` |
| Positive expected tent heights | `band_mean_last`, `band_mean_step`, `band_mean_positive` |
| Disjointness of positive bands | `band_location`, `band_index_unique` |
| Lower bound for full-measure sets | `optimal_distinct_actions`, `optimal_support_lower` |
| Exact minimum finite support size | `optimalSupportSizes`, `sharp_support` |

In particular, `optimalSupportSizes` uses `IsOptimalRow 0 (axis (q n)) μ`. The state qualification and continuation vector in equation (11) follow this definition directly.

### B.6 O-minimal base and final theorem

| Mathematical content | Lean declarations |
|---|---|
| Minimal definability system | `orderedField`, `extends_orderedField`, `orderedField_ominimal_iff` |
| Finite polynomial sign determination | `QE.SameSign`, `QE.Determined`, `QE.QFree` |
| Unary o-minimality | `QE.diagonal_finite_roots`, `QE.finiteIntervals_of_cuts`, `QE.QFree.unary` |
| Reduction of projection to sign transfer | `QE.chart`, `QE.chart_surjective`, `QE.chart_fraction`, `QE.chart_sign`, `QE.OpenTransfer`, `QE.QFree.project_from_transfer` |
| Degree reduction and signs at roots | `QE.strip_leading`, `QE.cancel_leading`, `QE.root_remainder`, `QE.exists_hull` |
| Transfer induction | `QE.transfer_insert`, `QE.transfer_by_degree`, `QE.transfer_of_gap_rule` |
| Secant and gap arguments | `QE.diff_exists`, `QE.exists_secants`, `QE.old_signs`, `QE.ordered_ends`, `QE.secants_gap_rule` |
| Construction of the o-minimal witness | `QE.signExpansion`, `QE.orderedField_ominimal_of_gap_rules`, `QE.orderedField_ominimal` |
| Combined conclusion | `_root_.resolution` |

The concluding theorem `resolution` combines four assertions.

1. The minimal ordered-field definability system is o-minimal.
2. For every o-minimal base, the fixed game is admissible, has a unique attained mixed max-min operator, and admits no o-minimal extension defining that operator's entire graph.
3. Every such operator has the exact dyadic coincidence set in equation (10).
4. The minimum finite support size in state zero at $(0,2^{-n})$ is $n+1$.

The worked example, the extension of the support conclusion to arbitrary common continuation levels, the finite-dimensional observation in Section 9.7 and the finite-horizon calculation in Section 10.3 are mathematical consequences explained in this exposition.

---

**Attribution and verification.** The motivating question is attributed to Bolte, Gaubert and Vigeral. The precise formulation addressed here is the supplied FE-209 pilot scope. The construction and declaration references follow the supplied `FE209` Lean source, and the mathematical arguments have been checked against its displayed definitions and theorem statements. The worked example uses exact arithmetic. No simulation is needed for the proof.

A separate offline Lean 4.36.0 check reports only `propext`, `Classical.choice` and `Quot.sound` for `resolution`. Human review remains pending. No priority claim is made.

[^1]: Jérôme Bolte, Stéphane Gaubert and Guillaume Vigeral (2015), [*Definable zero-sum stochastic games*, p. 3](https://arxiv.org/pdf/1301.1967#page=3). The question addressed in this exposition is the working formulation specified by FE-209.
Editorial note. This version incorporates the four clarifications from the second review. The original manuscript and review remain in the traces.
