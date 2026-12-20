# FE-107 · Persuasion with diminishing returns

*Human review pending*

**Attribution.** The working question builds on a direction proposed by Jia, Wang and Xu, [*Persuasion by Parts*, §5](https://arxiv.org/pdf/2611.02845#page=23). This exposition reconstructs the argument in the supplied Lean development, culminating in `resolution`. It concerns the stated working formulation and its economic interpretations. A guide to the corresponding Lean declarations appears in Appendix A.

## 1. The economic question

A sender wishes to persuade a receiver to accept a proposal. The consequences of acceptance depend on several independent sources of uncertainty. The sender can commit to an information policy before uncertainty resolves.

A joint information policy can condition its messages on the entire realized state. A product information policy faces a decentralization constraint. Each source generates a message using its own realization and independent private randomization. The receiver observes the entire message profile before deciding whether to accept.

How much persuasion power survives this restriction?

The answer depends on the structure of the source spaces and the permitted local messages.

**Theorem (ordered-source guarantee).** Suppose there are finitely many independent sources. Each source takes values in a linearly ordered measurable space $A_i$, with probability law $\mu_i$. Suppose that each order relation

$$
\{(x,y)\in A_i\times A_i:x\leq y\}
$$

is jointly measurable. Let the receiver's realized payoff difference between acceptance and rejection be a measurable, increasing, submodular function on the product of the source spaces, integrable under the product prior.

For every $0<q\leq1$, if the supremum of joint persuasion success over measurable experiments is at least $q$, there exists a product experiment with **finite local message alphabets** and success probability at least

$$
\boxed{\frac{q^4}{2^{22}}.}
$$

Here and throughout, increasing means weakly increasing. Both acceptance and rejection at indifference are covered, provided the same convention governs the joint benchmark and the product experiment.

The guarantee is uniform over the number of sources, their marginal distributions and the payoff function. The experiment itself may depend on these primitives and on $q$.

For finite sources, each local experiment needs at most as many messages as its source has possible outcomes. In particular, two messages per source suffice for independent binary sources. The finite theorem permits arbitrary marginal probabilities, including zero-probability outcomes.

Two qualifications are essential.

- **Incomparable outcomes.** If each source can supply one of several incomparable bundles, even a bounded monotone submodular valuation of the realized union need not admit any positive uniform product guarantee. Two independent sources suffice for this failure.
- **A universal two-message cap.** If each local experiment is restricted to at most two messages, a positive uniform guarantee can fail even for independent ordered ternary sources and an additional independent binary source.

The meaning of a uniform guarantee also matters. Write $J$ for the joint supremum and $P^*$ for the supremum over the permitted product experiments. The principal formulation asks whether there exists a function $h$, positive on $(0,1]$, such that

$$
J\geq q\quad\Longrightarrow\quad P^*\geq h(q)
$$

uniformly over instances.

The positive theorem supplies $h(q)=q^4/2^{22}$, with an actual product experiment attaining the stated lower bound. Both counterexamples refute this formulation under their respective restrictions. Section 9 explains what they additionally establish about bounds expressed as functions of the exact value $J$.

## 2. Primitives and Bayesian obedience

Let $I$ be a finite index set. Initially, each source takes values in a finite chain $A_i$, with probability law $\mu_i$. The state is

$$
X=(X_i)_{i\in I}\in A=\prod_i A_i,
\qquad
P=\bigotimes_i\mu_i.
$$

Write $P(x)=\prod_i\mu_i(x_i)$ for its probability mass. Zero-probability outcomes are permitted.

Normalize the receiver's rejection payoff to zero and write $f(x)$ for the realized payoff difference from acceptance. The assumptions are monotonicity,

$$
x\leq y\quad\Longrightarrow\quad f(x)\leq f(y),
$$

and the lattice submodularity inequality

$$
f(x\wedge y)+f(x\vee y)\leq f(x)+f(y),
$$

where meet and join are coordinatewise minimum and maximum.

Economically, improving one source generates a weakly smaller incremental benefit when the other sources are already more favorable.

The sender receives one upon acceptance and zero otherwise.

A finite joint experiment is a stochastic kernel $K(m\mid x)$. A product experiment has the restricted form

$$
K(m\mid x)=\prod_i K_i(m_i\mid x_i).
$$

The sender may design the local kernels together ex ante. Their implementation uses independent local randomization and no common random seed.

For each message define its probability and payoff numerator by

$$
p_m=E[K(m\mid X)],
\qquad
b_m=E[K(m\mid X)f(X)].
$$

Whenever $p_m>0$, the receiver's posterior expected payoff difference is $b_m/p_m$.

Under **weak acceptance**, the receiver accepts whenever this expectation is nonnegative. Under **strict acceptance**, the receiver accepts whenever it is positive.

Consequently, the acceptance test at positive-probability messages is $b_m\geq0$ under weak acceptance and $b_m>0$ under strict acceptance. Null messages contribute zero to success under either convention.

Writing $W$ for the appropriate acceptance test, the sender's success probability is

$$
\operatorname{Succ}(K)
=\sum_m p_m\mathbf1_{\{W(b_m)\}}.
$$

### 2.1. The joint benchmark as an incentive certificate

Given a joint experiment, let

$$
g(x)=\Pr(\text{acceptance}\mid X=x).
$$

Summing the payoff numerators over accepted messages gives

$$
0\leq g\leq1,\qquad
E[gf]\geq0,\qquad
E[g]=\operatorname{Succ}(K).
$$

Under strict acceptance, the additional implication

$$
E[g]>0\quad\Longrightarrow\quad E[gf]>0
$$

holds.

Call a function satisfying the relevant inequalities an *obedience certificate*.

Conversely, given such a function, the sender can send an acceptance recommendation with probability $g(x)$ and a second message with probability $1-g(x)$.

The acceptance recommendation has probability $E[g]$ and payoff numerator $E[gf]$. Whenever its probability is positive, the recommendation is obedient under the specified acceptance convention.

The receiver might also accept after the second message. This can only increase the sender's payoff.

Thus the joint supremum over finite-message experiments satisfies

$$
J=\sup\{E[g]:g\text{ is an obedience certificate}\}.
$$

There is no need to impose a separate rejection-obedience constraint for this characterization. Every experiment generates a certificate of exactly its success probability, and every certificate generates an experiment with at least its certified success probability.

In particular, if $J\geq q>0$, some certificate satisfies

$$
E[g]>q/2.
$$

Otherwise $q/2$ would be an upper bound on all joint success probabilities. The deliberate slack accommodates an unattained supremum, which is especially relevant under strict acceptance.

### 2.2. A binary example

Two independent projects succeed with probability $1/4$ each. The receiver values having at least one successful project at one and pays $3/4$ upon acceptance. The realized payoff difference is

$$
f(x_1,x_2)=\mathbf1_{\{x_1+x_2\geq1\}}-\frac34.
$$

This payoff is increasing and submodular.

Under weak acceptance, full revelation succeeds with probability

$$
1-\left(\frac34\right)^2=\frac7{16}.
$$

A joint experiment can pool all states containing a success with enough unsuccessful states to make the posterior probability of at least one success exactly $3/4$.

The largest possible accepted mass is

$$
\frac{7/16}{3/4}=\frac7{12}.
$$

Indeed, every obedient certificate must satisfy

$$
\frac34 E[g]
\leq E[g\mathbf1_{\{X_1+X_2\geq1\}}]
\leq\frac7{16},
$$

and the proposed pooling rule attains equality.

Now consider a binary product experiment. Each project sends a favorable message after every success and with probability $1/9$ after failure.

The probability of a favorable local message is

$$
\frac14+\frac34\cdot\frac19=\frac13.
$$

Its posterior probability of local success is therefore

$$
\frac{1/4}{1/3}=\frac34.
$$

An unfavorable message reveals failure. The receiver accepts whenever at least one favorable message arrives, producing success probability

$$
1-\left(\frac23\right)^2=\frac59.
$$

The three success probabilities are summarized below.

| Experiment | Acceptance probability |
|---|---:|
| Full revelation | $7/16$ |
| Proposed binary product experiment | $5/9$ |
| Optimal joint experiment | $7/12$ |

This example illustrates how independent local pooling can recover much of the joint value. The general theorem establishes a considerably more conservative worst-case guarantee.

## 3. The main idea and the payoff budget

Joint persuasion can pool rare, highly profitable states with more numerous states in which acceptance generates a modest loss. Independent local signals can reveal the entire state, but generally cannot implement arbitrary joint pooling rules. The proof therefore seeks individual source realizations that can support profitable pooling across a substantial collection of ordinary states.

The central mathematical difficulty is to show that enough such realizations exist, uniformly in the number of sources.

Set

$$
t=\frac q4,\qquad
\eta=\frac{t^2}{128},\qquad
U=E[f_+],
$$

where $f_+=\max\{f,0\}$.

Our target is

$$
\eta^2
=\left(\frac{(q/4)^2}{128}\right)^2
=\frac{q^4}{2^{22}}.
$$

Choose an obedience certificate with

$$
E[g]>q/2=2t.
$$

Full revelation is a product experiment. If its success probability reaches $\eta^2$, the result follows immediately. Henceforth suppose it falls short. Under either acceptance convention, this implies

$$
\Pr(f>0)<\eta^2. \tag{1}
$$

### 3.1. The zero-upside case

Suppose $U=0$. Then $f\leq0$ almost surely. Since

$$
gf\leq f_+
$$

pointwise and $E[gf]\geq0$, we must have $gf=0$ almost surely.

Consequently, $g=0$ wherever $f<0$, up to null sets. A positive certificate requires weak acceptance, since strict obedience would imply $E[gf]>0$.

Under weak acceptance, revelation achieves

$$
\Pr(f\geq0)\geq E[g]>2t\geq\eta^2.
$$

This resolves the boundary case.

### 3.2. Ordinary states

Suppose $U>0$ and define

$$
d=\frac Ut>0.
$$

Call a state ordinary if $f(x)\geq-d$.

The pointwise inequality

$$
g(x)f(x)+dg(x)
\leq f_+(x)+d\mathbf1_{\{f(x)\geq-d\}}
$$

follows by considering the two regions $f(x)\geq-d$ and $f(x)<-d$.

On the first region, use $gf\leq f_+$ and $g\leq1$. On the second, the left side is $g(f+d)\leq0$.

Taking expectations and using obedience yields

$$
dE[g]\leq U+d\Pr(f\geq-d).
$$

Since $E[g]>2t$ and $U=dt$, we obtain

$$
\Pr(f\geq-d)>t. \tag{2}
$$

We now have three facts that drive the construction.

1. Failure of full revelation to reach the target implies that positive payoffs are rare.
2. Joint obedience implies that a substantial collection of states has losses bounded by $d$.
3. The choice of $d$ makes the expected positive payoff exactly $dt$.

Sections 4 and 5 convert these facts into information about individual source realizations. Section 6 uses that information to construct independent local experiments.

## 4. A dimension-free upper-tail estimate

Write

$$
T(v)=\Pr(f(X)>v),
\qquad
S=\Pr(f(X)\geq-d).
$$

For a coordinate $i$ and value $y\in A_i$, define

$$
f_{i,y}(x)=f(x_{-i},y).
$$

This substitution is meaningful even when $\mu_i(y)=0$. It evaluates the payoff with coordinate $i$ fixed at $y$. Taking an expectation or a tail probability under the product law then averages over the remaining coordinates.

Define the aggregate frequency of exceptional conditional tails by

$$
C(v)=\sum_i\Pr_{Y_i\sim\mu_i}
\left(
\Pr_X(f_{i,Y_i}(X)>v)>\eta
\right).
$$

This quantity sums individual probabilities and differs in general from the probability of their union.

The crucial estimate is

$$
t^2T(2v+d)
\leq\frac{t^2}{4}T(v)+4C(v),
\qquad v\geq0. \tag{3}
$$

It says that the upper tail contracts rapidly unless individual source values frequently produce unusually large conditional tail probabilities.

Its proof has three components.

### 4.1. Splitting on an auxiliary grid

First consider a product distribution under which every coordinate atom has probability at least $1/m$, with $m\geq1$.

The grid estimate is

$$
T(2v+d)S^2\leq4mT(v)^2. \tag{4}
$$

The proof uses positive association. For increasing functions $u,w$ of independent ordered coordinates,

$$
E[uw]\geq E[u]E[w].
$$

On one chain, this follows by averaging

$$
(u(x)-u(y))(w(x)-w(y))\geq0
$$

over two independent draws. Conditioning on a coordinate and applying induction to the remaining coordinates extends the inequality to products. The conditional averages remain increasing functions of the other coordinates.

#### A stronger induction statement

The induction underlying (4) compares two functions $F,G$, representing lower and higher fixed coordinate values.

Require $G$ to be increasing and submodular, and require the gap $G-F$ to be decreasing. Explicitly, whenever $x\leq y$,

$$
G(y)-F(y)\leq G(x)-F(x).
$$

These properties survive fixing another coordinate to ordered values in the two functions. To see the gap property, fix values $a_0\leq b_0$. The new gap can be written as

$$
\begin{aligned}
&G(x_{-i},b_0)-F(x_{-i},a_0)\\
&\quad=
G(x_{-i},b_0)-G(x_{-i},a_0)\\
&\qquad+
G(x_{-i},a_0)-F(x_{-i},a_0).
\end{aligned}
$$

The first difference decreases as the remaining coordinates rise, by submodularity of $G$. The second decreases by the original gap condition.

Write

$$
r=\Pr(G>2v+d),\qquad b=\Pr(G>v),
$$

$$
s=\Pr(F\geq-d),\qquad p=\Pr(F>v).
$$

For $a\geq0$, under the auxiliary bound $r\leq ma$, the induction proves

$$
r(as-p)\leq ma^2b. \tag{5}
$$

We induct on the number of remaining coordinates on which $G$ depends.

#### The base case

When $G$ is constant, either $r=0$, making (5) immediate, or $r=b=1$, since $v\leq2v+d$.

In the latter case,

$$
r(as-p)\leq ra\leq ma^2=ma^2b,
$$

where the second inequality uses $r\leq ma$.

#### The stopping case

Consider the upward closure $D$ of the event

$$
\{F\geq-d,\ G\leq v\}.
$$

If $y\in D$ and $G(y)>2v+d$, some $x\leq y$ satisfies

$$
G(x)-F(x)\leq v+d.
$$

The decreasing-gap condition gives

$$
G(y)-F(y)\leq v+d,
$$

and therefore $F(y)>v$.

Both $D$ and $\{G>2v+d\}$ are increasing events. Association implies

$$
r\Pr(D)
\leq\Pr(D\cap\{G>2v+d\})
\leq p.
$$

Moreover,

$$
s\leq b+\Pr(D).
$$

Combining these inequalities yields

$$
rs\leq rb+p.
$$

When $r\geq a$, multiply by $a$ and use $ap\leq rp$ to obtain

$$
r(as-p)\leq arb.
$$

The auxiliary cap $r\leq ma$ now proves (5).

#### The recursive case

Suppose $r<a$. Fix another coordinate $i$.

For any value $y$, its conditional upper-tail probability satisfies

$$
R(y):=\Pr(G_{i,y}>2v+d)\leq mr<ma,
$$

because the fixed atom has probability at least $1/m$.

Define

$$
D_0(x)=a\Pr(F_{i,x}\geq-d)-\Pr(F_{i,x}>v)
$$

and

$$
B(y)=ma^2\Pr(G_{i,y}>v).
$$

The induction hypothesis applies to every ordered pair of fixed values $x\leq y$, giving

$$
R(y)D_0(x)\leq B(y).
$$

We must average these triangular inequalities to recover (5).

#### The ordered averaging argument

The required averaging principle is the following.

Suppose $R$ is increasing and nonnegative on a chain, and

$$
R(y)D_0(x)\leq B(y)
\qquad\text{whenever }x\leq y.
$$

Then

$$
E[R]E[D_0]\leq E[B].
$$

For the proof, take $x\leq y$.

If $D_0(x)\leq D_0(y)$, monotonicity gives

$$
\begin{aligned}
R(y)D_0(x)+R(x)D_0(y)
&\leq R(x)D_0(x)+R(y)D_0(y)\\
&\leq B(x)+B(y).
\end{aligned}
$$

If $D_0(x)>D_0(y)$, the triangular inequality bounds the first crossed product by $B(y)$, while nonnegativity of $R(x)$ gives

$$
R(x)D_0(y)\leq R(x)D_0(x)\leq B(x).
$$

Thus in either case,

$$
R(y)D_0(x)+R(x)D_0(y)\leq B(x)+B(y).
$$

Average over two independent draws from the coordinate law. Symmetry gives

$$
2E[R]E[D_0]\leq2E[B].
$$

This argument permits $D_0$ to take negative values.

In the present application, $R$ is increasing because $G$ is increasing. Averaging the pinned probabilities recovers the original probabilities, so

$$
E[R]=r,\qquad E[D_0]=as-p,\qquad E[B]=ma^2b.
$$

This completes the induction.

#### Recovering the grid estimate

Take $F=G=f$, so $s=S$ and $p=b=T(v)$.

If $S=0$, (4) is immediate. If $T(v)=0$, then $T(2v+d)=0$, so (4) again holds.

Otherwise choose

$$
a=\frac{2T(v)}S.
$$

The auxiliary cap is satisfied because

$$
r=T(2v+d)\leq T(v)\leq aS\leq ma,
$$

using $S\leq1\leq m$.

Substituting into (5) gives

$$
rT(v)\leq ma^2T(v).
$$

Cancel $T(v)>0$ and multiply by $S^2$ to obtain

$$
T(2v+d)S^2\leq4mT(v)^2.
$$

This proves (4).

### 4.2. Removing the minimum-atom restriction

The original marginal laws need not satisfy any lower bound on atom probabilities. We remove that restriction by introducing a random auxiliary grid.

For each source independently, draw $m$ independent candidate values from its actual marginal. Conditional on this array, choose a uniform index independently in every row.

The resulting index grid satisfies the atom restriction. Ordering each row's indices by their candidate values, with ties resolved by index, preserves monotonicity and submodularity of the induced payoff. Repeated candidate values cause no difficulty.

For a function $H$, let $\widehat H$ denote its conditional average over the uniform index grid. Put

$$
\rho=\frac1m
$$

and define

$$
E_i(H)=\operatorname{Var}_{Y_i}
\big(E_X[H(X_{-i},Y_i)]\big).
$$

The empirical product satisfies

$$
E[\widehat H]=E[H]
$$

and

$$
E[\widehat H^2]
\leq(E[H])^2+\rho\sum_i E_i(H)+\rho^2E[H^2]. \tag{6}
$$

The outer expectations on the left are over the candidate array.

#### The second-moment recursion

Define the coordinate-averaging operator

$$
(P_iH)(x)=E_{Y_i}[H(x_{-i},Y_i)]
$$

and write

$$
Q(H)=E[\widehat H^2].
$$

Fix all candidate rows except row $i$. Conditional on those rows, the grid average is an empirical mean of $m$ independent evaluations of a function of $Y_i$.

For any function $u$ and independent draws $Y_1,\ldots,Y_m$ from its underlying law,

$$
E\left[\left(\frac1m\sum_{j=1}^m u(Y_j)\right)^2\right]
=(E[u])^2+\rho E[(u-E[u])^2].
$$

Applying this identity to row $i$ and averaging over the other rows gives the exact recursion

$$
\boxed{
Q(H)=Q(P_iH)
+\rho E_{Y_i}
Q\big(H(\cdot_{-i},Y_i)-P_iH\big).
}
$$

Both functions appearing inside $Q$ on the right are independent of the original coordinate $x_i$. The recursion therefore removes one coordinate at a time.

To understand its repeated application, observe that each step separates a coordinate average from a centered remainder. The corresponding ordinary second moments satisfy

$$
\begin{aligned}
E[H^2]
&=E[(P_iH)^2]\\
&\quad+E_{Y_i}E_X[
(H(X_{-i},Y_i)-P_iH(X))^2].
\end{aligned}
$$

Thus the squared norms of the two components add to the original squared norm.

Iterating over coordinates produces three classes of terms.

- Averaging every coordinate produces the constant component $(E[H])^2$.
- Centering exactly one coordinate $i$ and averaging all the others produces $\rho E_i(H)$.
- Centering two or more coordinates produces a factor at most $\rho^2$, since $0\leq\rho\leq1$.

The total squared norm of the remaining components is bounded by $E[H^2]$. This proves (6).

The crucial feature is that the aggregate contribution of all higher-order interactions carries the single factor $\rho^2$, independently of the number of sources.

#### Averaging the grid estimate

Apply (4) conditionally to the candidate array.

Let

$$
H=\mathbf1_{\{f>v\}},
\qquad
H_R=\mathbf1_{\{f>2v+d\}},
\qquad
H_S=\mathbf1_{\{f\geq-d\}}.
$$

For every candidate array,

$$
\widehat H_R\,\widehat H_S^{\,2}
\leq4m\widehat H^{\,2}.
$$

The grid averages of $H_R$ and $H_S$ are increasing functions of the original, unsorted candidate values. Since the latter average is nonnegative, its square is also increasing.

Association across the independent candidate draws and Jensen's inequality give

$$
\begin{aligned}
E[\widehat H_R\,\widehat H_S^{\,2}]
&\geq E[\widehat H_R]E[\widehat H_S^{\,2}]\\
&\geq E[\widehat H_R](E[\widehat H_S])^2\\
&=T(2v+d)S^2.
\end{aligned}
$$

Taking $b=T(v)$, we have $E[H^2]=b$. Equation (6) therefore gives

$$
T(2v+d)S^2
\leq4m\left(b^2+\rho\sum_i E_i(H)+\rho^2b\right). \tag{7}
$$

The candidate array is solely a mathematical device. It introduces no shared randomization into the eventual product experiment.

### 4.3. Controlling the single-coordinate terms

Let

$$
a_i(y)=E_X[H(X_{-i},y)].
$$

Then $0\leq a_i\leq1$, $E[a_i(X_i)]=b$, and

$$
E_i(H)=E[(a_i(X_i)-b)^2].
$$

For $b\leq\eta^2$ and $4\eta\leq1$, the required estimate is

$$
\sum_i E_i(H)\leq4\eta b+C(v). \tag{8}
$$

Define the truncated deviations and their centered versions by

$$
U_i=(a_i-b)\mathbf1_{\{a_i\leq\eta\}},
\qquad
Z_i=U_i-E[U_i].
$$

Evaluate these functions at their respective independent coordinates and write

$$
L=\sum_i E[U_i^2],
\qquad
W=\sum_i Z_i,
\qquad
D=\sum_i Z_i^2.
$$

Because squared deviations are bounded by one,

$$
E[(a_i-b)^2]
\leq E[U_i^2]+\Pr(a_i>\eta).
$$

Consequently,

$$
\sum_i E_i(H)\leq L+C(v).
$$

It remains to prove $L\leq4\eta b$.

#### The first and diagonal moments

Conditioning on coordinate $i$ gives

$$
\begin{aligned}
E[HZ_i]
&=E[a_iZ_i]\\
&=E[a_iU_i]-bE[U_i]\\
&=E[(a_i-b)U_i]\\
&=E[U_i^2].
\end{aligned}
$$

The last equality follows directly from the truncation rule. Summing over coordinates yields

$$
E[HW]=L.
$$

For the diagonal terms, use

$$
Z_i^2\leq2U_i^2+2(E[U_i])^2.
$$

Since $a_iU_i^2\leq\eta U_i^2$,

$$
\begin{aligned}
E[HZ_i^2]
&=E[a_iZ_i^2]\\
&\leq2\eta E[U_i^2]+2b(E[U_i])^2\\
&\leq2(\eta+b)E[U_i^2].
\end{aligned}
$$

Thus

$$
E[HD]\leq2(\eta+b)L.
$$

#### The cross terms

The $Z_i$ are independent and centered. Fix any ordering of the finite index set. Then

$$
W^2-D=2\sum_{i<j}Z_iZ_j.
$$

Distinct unordered pairs are orthogonal. In the expectation of their product, at least one centered independent variable appears exactly once.

It follows that

$$
\begin{aligned}
E[(W^2-D)^2]
&=4\sum_{i<j}E[Z_i^2]E[Z_j^2]\\
&\leq2\left(\sum_i E[Z_i^2]\right)^2\\
&\leq2L^2,
\end{aligned}
$$

where the last step uses

$$
E[Z_i^2]=\operatorname{Var}(U_i)\leq E[U_i^2].
$$

#### Bounding the truncated variance

If $L=0$, the desired bound is immediate. Suppose $L>0$.

Expanding the nonnegative square

$$
E[(\eta(W^2-D)-LH)^2]\geq0
$$

gives

$$
2\eta L E[H(W^2-D)]
\leq\eta^2E[(W^2-D)^2]+L^2E[H^2].
$$

Using the cross-term estimate and $E[H^2]=b\leq\eta^2$, we obtain

$$
E[H(W^2-D)]\leq\frac32\eta L.
$$

Since $4\eta\leq1$ and $b\leq\eta^2$, we also have $4b\leq\eta$. Combining the estimates yields

$$
\begin{aligned}
E[HW^2]
&\leq2(\eta+b)L+\frac32\eta L\\
&\leq4\eta L.
\end{aligned}
$$

Finally, expand

$$
E[H(W-4\eta)^2]\geq0.
$$

Using $E[HW]=L$ gives

$$
8\eta L
\leq E[HW^2]+16\eta^2b
\leq4\eta L+16\eta^2b.
$$

Therefore

$$
L\leq4\eta b,
$$

which establishes (8).

### 4.4. Completing the tail recurrence

Choose a positive integer $m$ with

$$
1\leq m\eta\leq2.
$$

For example, $m=\lceil1/\eta\rceil$ works because $\eta\leq1$.

Then

$$
\rho=\frac1m\leq\eta
$$

and, whenever $b\leq\eta^2$,

$$
mb\leq m\eta^2\leq2\eta.
$$

Substituting (8) into (7) gives

$$
\begin{aligned}
T(2v+d)S^2
&\leq4m\left(b^2+\rho(4\eta b+C(v))+\rho^2b\right)\\
&=4\left(mb^2+4\eta b+C(v)+\rho b\right)\\
&\leq4\left(7\eta b+C(v)\right).
\end{aligned}
$$

For every $v\geq0$, equation (1) implies

$$
b=T(v)\leq T(0)<\eta^2.
$$

Moreover, (2) gives $S>t$, and

$$
28\eta=\frac{28t^2}{128}\leq\frac{t^2}{4}.
$$

We conclude that

$$
t^2T(2v+d)
\leq\frac{t^2}{4}T(v)+4C(v),
$$

proving (3).

## 5. From upper tails to usable local information

### 5.1. Conditional quantiles

For every $i,y$, choose the largest attainable payoff value $w_i(y)$ satisfying

$$
\Pr(f_{i,y}\geq w_i(y))>\eta.
$$

Such a value exists because the state space is finite and $\eta<1$.

These quantiles satisfy the exact equivalence

$$
\Pr(f_{i,y}>v)>\eta
\quad\Longleftrightarrow\quad
v<w_i(y).
$$

Indeed, if $v<w_i(y)$, the event $\{f_{i,y}\geq w_i(y)\}$ is contained in $\{f_{i,y}>v\}$.

Conversely, if the latter event has probability greater than $\eta$, its smallest attainable payoff value exceeds $v$ and satisfies the defining probability requirement. Maximality of $w_i(y)$ gives the result.

The distinction between strict and weak inequalities handles atoms.

Consequently,

$$
C(v)=\sum_i\Pr(w_i(X_i)>v).
$$

### 5.2. Integrating the recurrence

Define the aggregate expected quantile excess

$$
V=\sum_i E[(w_i(X_i)-d)_+].
$$

Integrate (3) over $v\geq d$. The layer-cake identity gives

$$
\int_d^\infty T(v)\,dv=E[(f-d)_+]
$$

and

$$
\begin{aligned}
\int_d^\infty T(2v+d)\,dv
&=\frac12\int_{3d}^\infty T(u)\,du\\
&=\frac12 E[(f-3d)_+].
\end{aligned}
$$

Similarly,

$$
\int_d^\infty C(v)\,dv=V.
$$

We obtain

$$
\frac{t^2}{2}E[(f-3d)_+]
\leq\frac{t^2}{4}E[(f-d)_+]+4V.
$$

Because the underlying spaces are finite, these integrals can equivalently be evaluated by exact finite sums over a common collection of payoff and quantile breakpoints. This is how the supplied Lean development implements the integration.

Now

$$
E[(f-d)_+]\leq E[f_+]=dt
$$

and

$$
E[(f-3d)_+]\geq dt-3dT(0).
$$

The second inequality follows from

$$
f_+\leq3d\mathbf1_{\{f>0\}}+(f-3d)_+.
$$

Rarity gives

$$
12T(0)<12\eta^2
=\frac{12t^4}{128^2}\leq t,
$$

using $0<t\leq1$.

Hence

$$
E[(f-3d)_+]\geq\frac34dt.
$$

Substitution into the integrated recurrence yields

$$
\frac38dt^3\leq\frac14dt^3+4V.
$$

Therefore

$$
\boxed{V\geq\frac{dt^3}{32}.} \tag{9}
$$

This bound ensures that the useful conditional quantiles collectively have substantial expected excess above $d$. It permits that excess to be concentrated on arbitrarily rare source values.

### 5.3. Why the quantiles are useful

Fix a coordinate $i$ and a value $y$ with

$$
w=w_i(y)>d.
$$

Consider the event

$$
B=\{f_{i,y}-f<w\}.
$$

This event is increasing.

To verify this, take $x\leq z$ and suppose $x\in B$.

If $z_i\geq y$, monotonicity gives

$$
f_{i,y}(z)-f(z)\leq0<w.
$$

Otherwise $x_i\leq z_i<y$. Submodularity and monotonicity imply

$$
f_{i,y}(z)-f(z)
\leq f_{i,y}(x)-f(x)<w.
$$

While insertion improves the payoff, its gain weakly decreases as the original state improves. Once the original coordinate reaches the inserted value, the gain is nonpositive.

The event

$$
A=\{f_{i,y}\geq w\}
$$

is also increasing, and the quantile property ensures $\Pr(A)>\eta$.

Moreover,

$$
A\cap B\subseteq\{f>0\}.
$$

By association,

$$
\Pr(A)\Pr(B)
\leq\Pr(A\cap B)
\leq\Pr(f>0)<\eta^2.
$$

It follows that $\Pr(B)<\eta$.

Outside $B$, the insertion gain is at least $w$. In particular, if $f\geq-d$, then

$$
f_{i,y}\geq f+w\geq w-d.
$$

Combining this observation with (2) gives

$$
\boxed{
\Pr(f\geq-d,\ f_{i,y}\geq w-d)>t-\eta.
} \tag{10}
$$

Thus every valuable local realization supports a favorable payoff comparison on a substantial set of ordinary states.

## 6. Constructing the product experiment

The quantile estimates identify profitable local pooling opportunities. We now assign probabilities to those opportunities while maintaining stochastic feasibility at every source realization.

### 6.1. Local weights

Set

$$
\delta=\frac{t^3}{256}.
$$

For each coordinate and value, define

$$
\alpha_i(y)=\mathbf1_{\{w_i(y)>d\}},
\qquad
\lambda_i(y)=\frac{(w_i(y)-d)_+}{2d}.
$$

Let

$$
D_*=\sum_i E[\alpha_i(X_i)+\lambda_i(X_i)],
\qquad
\beta=\frac{\delta}{D_*}.
$$

Equation (9) gives

$$
D_*\geq\frac{V}{2d}
\geq\frac{t^3}{64}
=4\delta.
$$

Therefore

$$
0<\beta\leq\frac14.
$$

Assign local weights

$$
h_i(y)=\beta\alpha_i(y),
\qquad
\ell_i(y)=\beta\lambda_i(y).
$$

These weights satisfy

$$
\sum_i E[h_i(X_i)+\ell_i(X_i)]=\delta.
$$

Furthermore, for every $i,z$,

$$
h_i(z)+E[\ell_i(X_i)]
\leq\beta+\delta\leq1.
$$

The second inequality is precisely the feasibility condition needed for the local experiment below.

Call $y$ active at source $i$ if $h_i(y)+\ell_i(y)>0$. Activity implies $w_i(y)>d$.

### 6.2. The local signaling rule

At source $i$, use two distinct kinds of messages.

- A truthful message revealing a value $z$.
- A tagged ordered pair $(x_i,y)$, representing an ordinary value and a favorable value.

When the realized source value is $z$, send the tagged pair $(x_i,y)$ with probability

$$
\mu_i(x_i)h_i(y)\mathbf1_{\{z=y\}}
+
\mu_i(y)\ell_i(y)\mathbf1_{\{z=x_i\}}.
$$

Both terms apply when $x_i=y=z$.

Summing over all ordered pairs gives

$$
h_i(z)+E[\ell_i(X_i)].
$$

Use the remaining probability

$$
1-h_i(z)-E[\ell_i(X_i)]
$$

to reveal $z$ truthfully.

Every row is stochastic by the feasibility inequality. Each source uses its own realization and independent private randomization.

### 6.3. Message probabilities and profitability

Consider message profiles containing exactly one tagged pair, at coordinate $i$, with all other coordinates revealed.

For a vector $x$ and value $y$, let the corresponding announcement consist of the pair $(x_i,y)$ at source $i$ and truthful messages $x_j$ at every $j\ne i$.

Define

$$
R_i(x)=\prod_{j\ne i}
\left(1-h_j(x_j)-E[\ell_j(X_j)]\right).
$$

This is the probability of all other sources revealing their indicated ordinary values, conditional on those values being realized.

The announcement can arise through two contributions. The underlying state can be $x$, with the ordinary term of the local kernel used at source $i$, or $x$ with its $i$-th coordinate replaced by $y$, with the favorable term used there.

Independence gives the announcement's exact probability

$$
\boxed{
p_{i,y,x}
=P(x)\mu_i(y)R_i(x)
\big(h_i(y)+\ell_i(y)\big).
}
$$

Its payoff numerator is

$$
\boxed{
b_{i,y,x}
=P(x)\mu_i(y)R_i(x)
\big(h_i(y)f_{i,y}(x)+\ell_i(y)f(x)\big).
}
$$

These identities remain valid when $x_i=y$ and when some prior atoms have zero probability.

For an active $y$, consider the event

$$
E_{i,y}
=\{f(x)\geq-d,\ f_{i,y}(x)\geq w_i(y)-d\}.
$$

On this event,

$$
\begin{aligned}
&h_i(y)f_{i,y}(x)+\ell_i(y)f(x)\\
&\quad\geq
\beta(w_i(y)-d)
-\beta\frac{w_i(y)-d}{2d}\,d\\
&\quad=\frac{\beta}{2}(w_i(y)-d)>0.
\end{aligned}
$$

The receiver therefore strictly benefits from acceptance on every positive-probability announcement counted this way.

The profitability argument works under either tie convention.

### 6.4. Interference from other sources

The remaining issue is that other sources may themselves send tagged pairs.

Write

$$
u_j(z)=h_j(z)+E[\ell_j(X_j)].
$$

This is the probability that source $j$ uses a tagged message conditional on its realization $z$.

Since $0\leq u_j\leq1$,

$$
1-R_i(x)
\leq\sum_{j\ne i}u_j(x_j)
\leq\sum_j u_j(x_j).
$$

For every state event $E$, it follows that

$$
\begin{aligned}
E[R_i\mathbf1_E]
&\geq\Pr(E)-\sum_j E[u_j(X_j)]\\
&=\Pr(E)-\sum_j E[h_j(X_j)+\ell_j(X_j)]\\
&=\Pr(E)-\delta.
\end{aligned}
$$

This estimate permits arbitrary dependence between $E$ and the realization-specific revelation probabilities.

Applying it to $E_{i,y}$ and using (10), every active value $y$ satisfies

$$
E[R_i\mathbf1_{E_{i,y}}]>t-\eta-\delta.
$$

### 6.5. Counting successful announcements

The counted announcements are disjoint. A message profile with exactly one tagged pair uniquely determines the tagged coordinate $i$, its favorable value $y$, and the entire ordinary vector $x$, including its entry at coordinate $i$.

Consequently, we may sum their success contributions without double counting.

For each active $i,y$, the message-mass formula gives

$$
\begin{aligned}
\sum_{x\in E_{i,y}}p_{i,y,x}
&=\mu_i(y)(h_i(y)+\ell_i(y))
E[R_i\mathbf1_{E_{i,y}}]\\
&\geq\mu_i(y)(h_i(y)+\ell_i(y))
(t-\eta-\delta).
\end{aligned}
$$

Inactive values have zero weight and contribute nothing. Summing over all coordinates and values gives

$$
\begin{aligned}
\Pr(\text{product success})
&\geq
\sum_{i,y}\mu_i(y)(h_i(y)+\ell_i(y))
(t-\eta-\delta)\\
&=(t-\eta-\delta)\delta.
\end{aligned}
$$

This calculation explains how the aggregate probability expenditure $\delta$ becomes persuasion success.

Finally, because $0<t\leq1$,

$$
t-\eta-\delta
=t-\frac{t^2}{128}-\frac{t^3}{256}
\geq\frac t2.
$$

Therefore

$$
\begin{aligned}
(t-\eta-\delta)\delta
&\geq\frac{t^4}{512}\\
&\geq\frac{t^4}{128^2}\\
&=\eta^2
=\frac{q^4}{2^{22}}.
\end{aligned}
$$

This completes the finite ordered-source proof before message reduction.

## 7. Message complexity and binary sources

### 7.1. Reducing the local alphabets

The tagged experiment initially uses many labels. We now show that any finite product experiment can be replaced by one with at most $|A_i|$ messages at each source $i$, without reducing its success probability.

Fix the experiments at every source except $i$. Regard the local kernel $K_i$ as a matrix with rows indexed by source states and columns indexed by messages.

Multiply each column $m$ by a nonnegative weight $w_m$, subject to the row constraints

$$
\sum_m w_mK_i(m\mid z)=1
\qquad\text{for every }z\in A_i.
$$

The original experiment corresponds to $w_m=1$ for all messages.

For any complete message profile whose local entry is $m$, both its probability and its payoff numerator are multiplied by $w_m$.

If $w_m>0$, its acceptance decision is unchanged. If $w_m=0$, its success contribution vanishes. Thus, with the other experiments fixed, total success is a linear function of the column weights,

$$
\sum_m w_m c_m,
$$

where $c_m$ is the original aggregate success contribution of profiles using local message $m$.

Suppose more than $|A_i|$ nonzero columns remain. Linear dependence supplies a nonzero direction $d_m$ satisfying

$$
\sum_m d_mK_i(m\mid z)=0
\qquad\text{for every }z.
$$

Discarding identically zero columns first, the direction must have both positive and negative entries, because all kernel entries are nonnegative.

Orient the direction so that

$$
\sum_m d_mc_m\geq0.
$$

Move along it by setting

$$
w'_m=w_m+\theta d_m,
\qquad
\theta=\min_{d_m<0}\frac{w_m}{-d_m}.
$$

Every new weight is nonnegative, every row constraint is preserved, and at least one column disappears. The objective weakly increases.

Repeating this operation leaves at most $|A_i|$ active messages. Applying the argument successively to every source gives the desired product experiment.

The reduction uses no monotonicity or submodularity assumption. It applies to arbitrary finite product experiments and either acceptance convention.

### 7.2. Binary sources and set valuations

Suppose each source is binary. Let

$$
S(x)=\{i:x_i=1\}
$$

be the set of high outcomes.

Let $V$ be an increasing submodular set valuation and $c$ a fixed cutoff. The receiver's payoff difference is

$$
f(x)=V(S(x))-c.
$$

Because

$$
S(x\wedge y)=S(x)\cap S(y)
$$

and

$$
S(x\vee y)=S(x)\cup S(y),
$$

set submodularity implies

$$
\begin{aligned}
f(x\wedge y)+f(x\vee y)
&=V(S(x)\cap S(y))+V(S(x)\cup S(y))-2c\\
&\leq V(S(x))+V(S(y))-2c\\
&=f(x)+f(y).
\end{aligned}
$$

Monotonicity follows immediately from monotonicity of $V$.

The finite theorem and the support reduction therefore give the following corollary.

**Corollary (binary set valuations).** For arbitrary independent binary marginal laws, an increasing submodular valuation of the realized high outcomes, and a fixed receiver cutoff, joint value at least $q>0$ implies the existence of a product experiment using at most two messages per source and achieving success at least $q^4/2^{22}$.

The receiver's cutoff is unchanged.

## 8. Extension to measurable sources

We now allow each $A_i$ to be an arbitrary linearly ordered measurable space. The index set $I$ remains finite.

Suppose that every comparison relation

$$
\{(x,y)\in A_i\times A_i:x\leq y\}
$$

is measurable in the product sigma-algebra. Let

$$
P=\bigotimes_i\mu_i
$$

and suppose $f$ is measurable, increasing, submodular and integrable under $P$.

The objective is to construct a product experiment with finite local alphabets, even when the source spaces are infinite and the joint benchmark permits arbitrary measurable message spaces.

### 8.1. Measurable experiments and obedience

A measurable joint experiment consists of a stochastic kernel $K$ from the state space to a measurable message space $M$, its message marginal $\nu$, and a measurable, integrable posterior payoff function $u$.

For every measurable message event $E$,

$$
\nu(E)=\int K(E\mid x)\,dP(x)
$$

and

$$
\int K(E\mid x)f(x)\,dP(x)
=\int_E u(m)\,d\nu(m).
$$

The second identity expresses Bayesian consistency of the posterior expected payoff difference.

Let $A_{\mathrm{acc}}$ be the receiver's acceptance region, determined by the sign of $u$ under the selected tie convention. Define

$$
g(x)=K(A_{\mathrm{acc}}\mid x).
$$

Then $g$ is measurable, takes values in $[0,1]$, and satisfies

$$
E[g]=\nu(A_{\mathrm{acc}}),
\qquad
E[gf]=\int_{A_{\mathrm{acc}}}u\,d\nu\geq0.
$$

Under strict acceptance the last integral is positive whenever the acceptance region has positive probability.

Thus the measurable joint supremum again supplies an obedience certificate with

$$
G:=E[g]>q/2.
$$

On a finite discrete state space, arbitrary measurable messages confer no additional joint value. Every such experiment yields a finite-state certificate, and the two-message recommendation construction implements at least its certified mass. Conversely, every finite experiment defines a measurable experiment with the same success probability.

### 8.2. Obtaining strict numerical slack

The approximation argument must preserve the receiver's original cutoff. We therefore seek numerical inequalities with enough slack to survive finite approximation.

Write

$$
U=E[f_+].
$$

If $U=0$, the zero-upside argument gives weak acceptance and

$$
\Pr(f\geq0)>q/2.
$$

This case requires retaining states exactly at the payoff boundary.

Suppose $U>0$. Choose

$$
d=\frac{2U}{G}>0.
$$

The payoff-budget argument of Section 3 gives

$$
dG\leq U+d\Pr(f\geq-d).
$$

Since $U=dG/2$,

$$
\Pr(f\geq-d)\geq\frac G2>\frac q4.
$$

We also have

$$
U=\frac{dG}{2}>\frac{dq}{4}.
$$

Hence either the weak-acceptance boundary case holds or there is a $d>0$ such that

$$
\boxed{
\Pr(f\geq-d)>q/4,
\qquad
E[f_+]>dq/4.
} \tag{11}
$$

These strict inequalities will allow finite reference sets to preserve the required weak inequalities.

### 8.3. Positive upper cones

The key measure-theoretic fact is the following.

**Lemma.** Every measurable event $E$ of positive product probability contains a point $z$ such that

$$
P(E\cap\uparrow z)>0,
\qquad
\uparrow z=\{x:z\leq x\}.
$$

The proof begins with one chain.

Take two independent draws from the chain. Every pair of points in $E$ is comparable in at least one orientation. Thus

$$
E\times E
\subseteq
\{(z,x)\in E\times E:z\leq x\}
\cup
\{(z,x)\in E\times E:x\leq z\}.
$$

The two sets on the right are measurable and have the same product measure by symmetry. Since $P(E)^2>0$, each has positive measure. Tonelli's theorem supplies a point $z\in E$ whose upper section inside $E$ has positive measure.

Joint measurability of the order relation justifies this argument. Measurability of individual upper rays alone would be a weaker assumption.

To extend the property to products, suppose it holds on two ordered probability spaces with laws $P_1,P_2$. Let $E$ have positive measure in their product and write

$$
E_x=\{y:(x,y)\in E\}.
$$

Retain the points

$$
D=\{(x,y)\in E:P_2(E_x\cap\uparrow y)>0\}.
$$

The set $D$ is measurable by joint measurability of the relevant comparison relation and measurability of section integrals.

Whenever $E_x$ has positive measure, the corresponding section $D_x$ also has positive measure. Otherwise, removing the null set $D_x$ from $E_x$ and applying the upper-cone property would produce a point that should have belonged to $D_x$.

Tonelli's theorem therefore gives positive product measure to $D$.

Choose $y$ such that the horizontal section

$$
D^y=\{x:(x,y)\in D\}
$$

has positive $P_1$-measure. The upper-cone property in the first space supplies $z\in D^y$ such that

$$
P_1(D^y\cap\uparrow z)>0.
$$

For every $x$ in this last set,

$$
P_2(E_x\cap\uparrow y)>0.
$$

Integrating these positive vertical sections gives

$$
(P_1\otimes P_2)
\big(E\cap(\uparrow z\times\uparrow y)\big)>0.
$$

Moreover, $(z,y)\in E$. This proves the product property.

Induction gives the lemma for finitely many independent chains.

### 8.4. Finite lower approximations

Let $H$ be a nonnegative, increasing, measurable and integrable function on the product space.

Call a measurable nonnegative function $k$ a *finitely witnessed lower approximation* of $H$ if there exists a finite reference set $S$ such that

$$
k(x)>0
\quad\Longrightarrow\quad
\exists z\in S,\quad z\leq x,\quad k(x)\leq H(z).
$$

Monotonicity ensures

$$
0\leq k(x)\leq H(x).
$$

In particular, every such approximation is integrable.

We claim that for every real number $r<E[H]$, there exists a finitely witnessed lower approximation $k$ satisfying

$$
E[k]>r.
$$

Let $B$ be the supremum of the integrals of all finitely witnessed lower approximations. The zero function is admissible, and $B\leq E[H]$.

Choose a sequence $k_n$ of admissible approximations satisfying

$$
E[k_n]>B-\frac1{n+1}.
$$

Fix a rational number $a$. Consider the event

$$
E_a=\{x:a<H(x),\ k_n(x)\leq a\text{ for every }n\}.
$$

Suppose $P(E_a)>0$. The upper-cone lemma supplies $z\in E_a$ such that

$$
F=E_a\cap\uparrow z
$$

has positive probability.

On $F$, every $k_n$ is at most $a$, while $H(z)>a$. Consequently,

$$
k_n+(H(z)-a)\mathbf1_F
$$

is another admissible approximation, obtained by adding $z$ to the finite witness set.

Its integral exceeds $E[k_n]$ by the fixed positive amount

$$
P(F)(H(z)-a).
$$

For sufficiently large $n$, this contradicts the definition of $B$. Thus $P(E_a)=0$.

There are countably many rational levels. Outside a common null set, whenever $a<H(x)$ is rational, some $k_n(x)$ exceeds $a$.

Define the running maxima

$$
K_n(x)=\max_{0\leq j\leq n}k_j(x).
$$

Each $K_n$ has a finite witness set, obtained by taking the union of the corresponding finite sets. Moreover,

$$
K_n(x)\uparrow H(x)
$$

almost surely.

By monotone convergence,

$$
E[H]=\lim_{n\to\infty}E[K_n]\leq B.
$$

Therefore $B=E[H]$, proving the claim.

### 8.5. Preserving the threshold evidence

Apply the approximation result first to an increasing threshold indicator

$$
H(x)=\mathbf1_{\{f(x)\geq v\}}.
$$

Whenever $r<\Pr(f\geq v)$, we obtain a finite reference set $S$ and a measurable event $E$ of probability at least $r$ such that every $x\in E$ dominates some $z\in S$ with

$$
f(z)\geq v.
$$

Indeed, take $E=\{k>0\}$. Since $k\leq1$, its probability is at least $E[k]$.

The weak inequality in the threshold indicator preserves states lying exactly on the payoff boundary.

Apply the approximation result also to

$$
H=f_+.
$$

Whenever $r<E[f_+]$, there is an integrable nonnegative lower approximation $k$ with $E[k]>r$ and a finite reference set such that every positive value $k(x)$ is certified by some $z\leq x$ satisfying

$$
k(x)\leq f(z).
$$

Using the strict slack from Section 8.2 and taking the union of the finite reference sets supplies one common finite collection of profiles.

In the zero-upside case, it witnesses weakly acceptable mass at least $q/2$. In the positive-upside case, it witnesses ordinary-state mass at least $q/4$ and expected positive payoff at least $dq/4$.

### 8.6. Rounding to a finite ordered grid

Let $S$ be the common finite reference set. For each coordinate define its finite collection of reference values

$$
S_i=\{z_i:z\in S\}.
$$

Choose a bottom grid point $a_i$ that is either strictly below every element of $S_i$ or a genuine least element of $A_i$.

Such a choice is always possible. If the source has a least element, use it. Otherwise, any nonempty finite collection has a minimum, and the absence of a least element supplies a strictly smaller point. For an empty reference collection, an arbitrary source value suffices.

Form the finite chain

$$
B_i=S_i\cup\{a_i\}.
$$

Round an input $x_i$ to the largest grid point weakly below it, using $a_i$ as a fallback if no such point exists. Equivalently, define

$$
C_i(x_i)
=\max\big(\{a_i\}\cup\{b\in B_i:b\leq x_i\}\big).
$$

These finite labels are measurable because their fibers can be expressed using finitely many measurable upper rays.

If $a_i$ is not a genuine least element, designate its entire bottom label as exceptional. Otherwise no local label is exceptional.

For a grid profile $b=(b_i)_i$, let $N(b)$ be the number of exceptional coordinates. Define the rounded payoff table

$$
F(b)=f(b)-L N(b),
$$

where $L\geq0$ will be chosen below and grid points are identified with their representatives in the original source spaces.

The table is increasing. Its first term is increasing and $N$ is decreasing.

The penalty is modular because it is a sum of one-coordinate functions. Hence

$$
N(b\wedge b')+N(b\vee b')
=N(b)+N(b').
$$

Submodularity of $f$ therefore implies submodularity of $F$.

Most importantly, if $z\in S$ and $z\leq x$, then every rounded coordinate is at least its reference value $z_i$. No coordinate is exceptional, since an exceptional bottom point lies strictly below every reference value in its coordinate.

It follows that

$$
F(C(x))\geq f(z),
\qquad C(x)=(C_i(x_i))_i.
$$

Thus the penalty never damages the retained reference evidence.

### 8.7. Choosing the penalty

For every grid profile $b$, let

$$
C_b=\{x:C(x)=b\}.
$$

We seek a finite $L\geq0$ satisfying the cellwise integral inequality

$$
\boxed{
P(C_b)F(b)\leq\int_{C_b}f\,dP
\qquad\text{for every }b.
} \tag{12}
$$

If $N(b)=0$, ordinary downward rounding gives $b\leq x$ throughout $C_b$. Monotonicity yields

$$
f(b)\leq f(x)
$$

on that cell, proving (12).

If $P(C_b)=0$, both sides of (12) are zero. No conditional mean on a null cell is needed.

For the remaining cells, $P(C_b)>0$ and $N(b)>0$. It suffices to choose $L$ at least as large as

$$
\frac{P(C_b)f(b)-\int_{C_b}f\,dP}
{P(C_b)N(b)}.
$$

There are finitely many grid cells, and integrability of $f$ makes all these expressions finite. A common nonnegative $L$ therefore exists.

This argument accommodates integrable payoffs without a common lower bound.

### 8.8. Applying the finite theorem and lifting the experiment

The local labels are independent under the original product prior. Their joint law is the finite product of their marginal label laws.

Write $\nu$ for this finite product law. The reference evidence transfers to the rounded table.

In the zero-upside case, weak acceptance holds and

$$
\Pr_\nu(F\geq0)\geq q/2.
$$

Full revelation of the grid labels therefore suffices.

In the positive-upside case, the transferred inequalities are

$$
\Pr_\nu(F\geq-d)\geq t,
\qquad
E_\nu[F_+]\geq dt,
\qquad
t=q/4.
$$

These inequalities are sufficient for the finite construction. To see why, set

$$
D=\frac{E_\nu[F_+]}{t}.
$$

Then $D\geq d>0$, and consequently

$$
\Pr_\nu(F\geq-D)
\geq\Pr_\nu(F\geq-d)
\geq t.
$$

We have also restored the exact normalization

$$
E_\nu[F_+]=Dt.
$$

If revelation of the grid labels already succeeds with probability at least $\eta^2$, use it. Otherwise the rare-positive-payoff argument of Sections 4–6 applies with $D$ in place of $d$.

In either case we obtain finite local kernels on the grid achieving success at least $q^4/2^{22}$.

Implement these kernels on the original spaces by first computing the local label $C_i(x_i)$. Each local message likelihood is measurable in its own source.

For every message profile $m$, the induced message probability is exactly the finite-grid probability,

$$
\int K(m\mid C(x))\,dP(x)
=\sum_b P(C_b)K(m\mid b).
$$

Its actual payoff numerator satisfies

$$
\begin{aligned}
\int K(m\mid C(x))f(x)\,dP(x)
&=\sum_b K(m\mid b)\int_{C_b}f\,dP\\
&\geq\sum_b K(m\mid b)P(C_b)F(b),
\end{aligned}
$$

by (12).

Thus every positive-probability message accepted in the finite problem remains acceptable under the original prior and payoff. Additional messages may become acceptable.

The lifted experiment achieves at least the finite success probability under either tie convention. Its local alphabets are finite, and the receiver evaluates the original payoff difference at the original cutoff.

This proves the measurable ordered-source guarantee.

## 9. Two interpretations that reverse the conclusion

The source question leaves open what constitutes an independent source and which local messages are permitted. These choices affect the answer.

### 9.1. Incomparable source outcomes

Consider an integer $n>4$. Let two independent sources choose uniform indices

$$
i,j\in\{1,\ldots,n\}.
$$

Each supplies one singleton item from its own disjoint block. Within either source, the possible singleton bundles are incomparable by inclusion.

Put

$$
r=\frac1n,\qquad B=n^4,
$$

and consider the payoff table

$$
F(i,j)=\mathbf1_{\{i=j\}}-2r-B\mathbf1_{\{j<i\}}.
$$

The order on the indices specifies the entries of the table. It does not represent an economic ordering of the source outcomes.

#### The joint benchmark

The diagonal has probability $r$. The strictly upper triangle has probability

$$
\frac{1-r}{2}.
$$

For any $k$ with

$$
r\leq k\leq\frac12,
$$

consider a joint recommendation rule that accepts the diagonal and recommends acceptance on the upper triangle with probability

$$
\alpha=\frac{k-r}{(1-r)/2}.
$$

The inequalities on $k$ ensure $0\leq\alpha\leq1$.

The certified acceptance mass is $k$, and its payoff numerator is

$$
r-2rk=2r\left(\frac12-k\right).
$$

Thus the certificate is obedient under weak acceptance for every such $k$, and under strict acceptance whenever $k<1/2$.

Conversely, any obedience certificate satisfies

$$
\begin{aligned}
0
&\leq E[gF]\\
&=E[g\mathbf1_{\{i=j\}}]-2rE[g]
-BE[g\mathbf1_{\{j<i\}}]\\
&\leq r-2rE[g].
\end{aligned}
$$

Hence $E[g]\leq1/2$.

The joint supremum is therefore exactly

$$
J=\frac12
$$

under either tie convention. Weak acceptance attains this value with two messages, and strict acceptance approaches it.

#### The geometry of successful product posteriors

Under a product experiment, write $a=(a_i)$ and $b=(b_j)$ for the two local posterior vectors.

Independence of the prior and the local experiments implies that the posterior of the two indices factors as $a_i b_j$.

Acceptance requires

$$
\sum_i a_i b_i
-2r-B\sum_{j<i}a_i b_j
\geq0.
$$

In particular,

$$
\sum_i a_i b_i\geq2r. \tag{13}
$$

Call a posterior atom substantial if its mass is at least $r/4$.

No reversed pair $j<i$ can satisfy both

$$
a_i\geq r/4,\qquad b_j\geq r/4.
$$

Indeed, the penalty contributed by that pair alone would be at least

$$
B(r/4)^2
=\frac{n^2}{16}>1,
$$

where the final inequality uses $n>4$. The entire diagonal reward is at most one, making acceptance impossible.

It follows that any index $i$ substantial in both posterior vectors must be the rightmost substantial atom of $a$ and the leftmost substantial atom of $b$.

There can be at most one such common index.

The diagonal terms outside the common substantial index have at least one factor below $r/4$. Their total contribution is at most

$$
\frac r4\sum_i a_i+\frac r4\sum_i b_i=\frac r2.
$$

By (13), a common substantial index must therefore exist. At this index,

$$
a_i b_i\geq2r-\frac r2\geq r.
$$

Consequently,

$$
a_i\geq\sqrt r
\qquad\text{or}\qquad
b_i\geq\sqrt r.
$$

Thus a successful product profile requires one posterior to assign unusually large probability to an index determined by the other posterior alone.

#### Bounding product success

Bayes plausibility gives

$$
E[a_i]=E[b_i]=r
$$

for every index $i$.

By Markov's inequality,

$$
\Pr(a_i\geq\sqrt r)\leq\sqrt r,
\qquad
\Pr(b_i\geq\sqrt r)\leq\sqrt r.
$$

Let $L_i$ be the event that $i$ is the leftmost substantial atom of $b$, and let $R_i$ be the event that $i$ is the rightmost substantial atom of $a$.

The $L_i$ are disjoint, as are the $R_i$. Moreover, the two local posterior vectors are independent under the ex ante message distribution.

The probability that the first posterior assigns mass at least $\sqrt r$ to the index marked by the second is therefore at most

$$
\begin{aligned}
\sum_i\Pr(a_i\geq\sqrt r)\Pr(L_i)
&\leq\sqrt r\sum_i\Pr(L_i)\\
&\leq\sqrt r.
\end{aligned}
$$

The reverse orientation has the same bound. Taking their union gives

$$
\boxed{
\Pr(\text{product success})
\leq2\sqrt r=\frac2{\sqrt n}.
} \tag{14}
$$

#### Realization by a bounded submodular valuation

It remains to realize the payoff table through an increasing submodular valuation of the union of the two realized bundles.

Let the ground set consist of two disjoint blocks,

$$
\{L_1,\ldots,L_n\}
\quad\text{and}\quad
\{R_1,\ldots,R_n\}.
$$

The realized bundles are

$$
T_{ij}=\{L_i,R_j\}.
$$

They form an antichain under inclusion.

Put $M=1-2r$ and define, for every subset $S$ of the ground set,

$$
H(S)=M-\sum_{i,j}(M-F(i,j))
                  \mathbf1_{\{S\subseteq T_{ij}\}}.
$$

All coefficients $M-F(i,j)$ are nonnegative.

For each fixed set $T$, the principal lower-set indicator

$$
S\longmapsto\mathbf1_{\{S\subseteq T\}}
$$

is decreasing and supermodular. Indeed,

$$
\begin{aligned}
\mathbf1_{\{S\subseteq T\}}+\mathbf1_{\{S'\subseteq T\}}
&\leq\mathbf1_{\{S\cap S'\subseteq T\}}\\
&\quad+\mathbf1_{\{S\cup S'\subseteq T\}}.
\end{aligned}
$$

Deducting nonnegative multiples of these indicators from a constant makes $H$ increasing and submodular.

Because the realized bundles form an antichain, exactly one lower-set indicator is active at each $T_{ij}$. Hence

$$
H(T_{ij})=F(i,j).
$$

To normalize the valuation, observe that

$$
H(\varnothing)\leq H(S)\leq M
$$

for every $S$. There is a reversed pair, and its payoff is $-2r-B<-M$, so $H(\varnothing)<-M$.

Set

$$
c=\frac1{2(-H(\varnothing))}>0,
\qquad
V(S)=\frac12+cH(S).
$$

Then $V$ is increasing and submodular, takes values in $[0,1]$, and satisfies

$$
V(T_{ij})-\frac12=cF(i,j).
$$

Positive rescaling of the payoff difference preserves the receiver's acceptance decisions under either tie convention.

We have therefore constructed a bounded monotone submodular valuation with a fixed cutoff of $1/2$, joint supremum exactly $1/2$, and product success bounded above by $2/\sqrt n$.

#### Arbitrary measurable local signals

The obstruction extends beyond finite local message alphabets.

For a finite prior $P$ and arbitrary state-conditional message probability measures $K_i$, let the unconditional message law be

$$
R=\sum_i P(i)K_i.
$$

For every positive-prior state $i$, the measure $K_i$ is absolutely continuous with respect to $R$. Radon–Nikodym derivatives provide posterior masses

$$
a_i(m)=P(i)\frac{dK_i}{dR}(m)
$$

almost everywhere. These masses sum to one almost everywhere and may be completed on the exceptional null set by assigning the prior.

They satisfy the Bayes identities

$$
\int_E a_i(m)\,dR(m)=P(i)K_i(E)
$$

for every measurable message event $E$.

For two independent local experiments, the corresponding change-of-measure identities factor. The product of the two local posterior vectors is a Bayesian posterior for the full message pair.

Any other integrable posterior payoff satisfying the same eventwise Bayes identities agrees almost everywhere. Its acceptance probability is therefore unchanged, including at indifference.

The preceding posterior argument applies to arbitrary measurable local signals.

For every $\varepsilon>0$, choosing $n>4$ sufficiently large gives an instance with

$$
J=\frac12,
\qquad
P^*<\varepsilon.
$$

This refutes even a pointwise positive guarantee $P^*\geq h(J)$ for an arbitrary positive function $h$, since the joint value is fixed throughout the family.

The items within each source are mutually exclusive. The binary independent-item theorem therefore remains intact.

### 9.2. A universal two-message cap

Consider $n\geq1$ independent uniform ternary sources

$$
X_i\in\{0,1,2\},
\qquad i=1,\ldots,n,
$$

and an independent fair bit

$$
Y\in\{0,1\}.
$$

All source spaces are chains under their natural orders.

A state $x=(x_1,\ldots,x_n,y)$ wins when

$$
\sum_{i=1}^n x_i+y>n.
$$

The reflection

$$
(x_1,\ldots,x_n,y)
\longmapsto
(2-x_1,\ldots,2-x_n,1-y)
$$

preserves prior probabilities and complements the score to $2n+1$.

Since the score is integral, reflection exchanges winners and losers. Exactly half of the states win.

#### The payoff functions and joint benchmark

Define

$$
f_\gamma(x)
=\gamma-\sum_{z:\,z\text{ loses}}\mathbf1_{\{x\leq z\}},
$$

where the order is coordinatewise, including the bit.

This payoff deducts one unit for every losing profile coordinatewise above the realized profile.

The principal lower-set argument from Section 9.1 applies on the product lattice. It shows that $f_\gamma$ is increasing and submodular.

Every winning profile has payoff $\gamma$, since no losing profile can dominate a winner. Every losing profile has payoff at most $\gamma-1$, since it contributes its own penalty.

Use different payoff functions for the two tie conventions, choosing

$$
\gamma=
\begin{cases}
0,&\text{under weak acceptance},\\[2mm]
\displaystyle\frac12\left(\frac1{12}\right)^{n+1},
&\text{under strict acceptance}.
\end{cases}
$$

Under weak acceptance, revelation succeeds on exactly the winners. All payoff differences are nonpositive, so the zero-upside argument shows that the joint optimum is exactly

$$
J_n^{\mathrm{weak}}=\frac12.
$$

Under strict acceptance, the positive bonus makes every winner strictly acceptable upon revelation. Consequently,

$$
J_n^{\mathrm{strict}}\geq\frac12.
$$

This lower bound suffices for the uniform guarantee question.

#### Posterior levels

Restrict every ternary source to at most two local messages. The independent bit may use an arbitrary finite message alphabet.

For a local ternary message $m_i$, let its posterior level be

$$
L_i(m_i)
=\min\left\{k\in\{0,1,2\}:
\Pr(X_i\leq k\mid m_i)>\tau\right\},
$$

where $0\leq\tau<1/3$.

At $\tau=0$, this is the minimum point in the posterior support.

By definition,

$$
\Pr(X_i\leq L_i(m_i)\mid m_i)>\tau.
$$

We first show that

$$
\boxed{
E[L_i]\leq\frac{2}{3(1-\tau)}.
} \tag{15}
$$

Bayes plausibility gives

$$
E[\Pr(X_i=0\mid m_i)]=\frac13.
$$

Since $\tau<1/3$, some positive-probability message must have posterior probability of zero exceeding $\tau$. This message has level zero.

There are at most two labels, so at most one remaining label can contribute positively to $E[L_i]$.

Let $p$ be the probability of such a remaining label and let its posterior probabilities be $a_0,a_1,a_2$. Bayes plausibility implies

$$
pa_k\leq\frac13
\qquad(k=0,1,2).
$$

If the label has level one, then $a_0\leq\tau$, giving

$$
p(1-\tau)\leq p(a_1+a_2)\leq\frac23.
$$

Its contribution to the expected level is therefore at most $2/[3(1-\tau)]$.

If the label has level two, then $a_0+a_1\leq\tau$, giving

$$
p(1-\tau)\leq pa_2\leq\frac13.
$$

Its contribution $2p$ is again at most $2/[3(1-\tau)]$.

This proves (15).

#### A necessary condition for acceptance

Consider any positive-probability complete message profile $m$, including the bit's message.

The posterior of the ternary coordinates factors into the local posteriors. In particular, the simultaneous event

$$
E_m=\{X_i\leq L_i(m_i)\text{ for every }i\}
$$

has conditional probability

$$
\Pr(E_m\mid m)
=\prod_{i=1}^n
\Pr(X_i\leq L_i(m_i)\mid m_i).
$$

This probability is strictly positive for $\tau=0$ and at least $\tau^n$ for positive $\tau$.

The event uses realizations **at or below** their posterior levels. At $\tau=0$, the probability of a realization strictly below its level would be zero.

Suppose

$$
\sum_{i=1}^n L_i(m_i)<n.
$$

On $E_m$, the ternary sum is then strictly below $n$. Since it is integral and the bit contributes at most one, the full score is at most $n$, regardless of the bit's realization.

The state must therefore lose on $E_m$. The payoff satisfies

$$
f_\gamma\leq\gamma-\mathbf1_{E_m}.
$$

Taking posterior expectations gives

$$
\boxed{
E[f_\gamma\mid m]
\leq\gamma-
\prod_{i=1}^n
\Pr(X_i\leq L_i(m_i)\mid m_i).
}
$$

Under weak acceptance, choose $\tau=0$ and $\gamma=0$. The right side is strictly negative because the product is positive.

Under strict acceptance, choose $\tau=1/12$. The bonus satisfies

$$
0<\gamma
=\frac12\left(\frac1{12}\right)^{n+1}
<\left(\frac1{12}\right)^n.
$$

The right side is again strictly negative.

Under either specification, acceptance therefore requires

$$
\sum_{i=1}^n L_i(m_i)\geq n. \tag{16}
$$

This condition is independent of the bit's message.

#### Concentration of independent levels

The local messages are independent ex ante. Hence their posterior levels are independent random variables taking values in $[0,2]$.

Suppose

$$
E[L_i]\leq1-d
$$

for every $i$, with $d>0$.

Each level has variance at most four, so

$$
\operatorname{Var}\left(\sum_iL_i\right)
=\sum_i\operatorname{Var}(L_i)\leq4n.
$$

If the sum reaches $n$, it exceeds its mean by at least $dn$. Chebyshev's inequality gives

$$
\Pr\left(\sum_iL_i\geq n\right)
\leq\frac{4n}{d^2n^2}
=\frac4{d^2n}.
$$

By (16), this also bounds the product success probability.

For weak acceptance, $\tau=0$ gives

$$
E[L_i]\leq\frac23=1-\frac13.
$$

Therefore

$$
\boxed{
P_n^{*,\mathrm{weak}}\leq\frac{36}{n}.
}
$$

For strict acceptance, $\tau=1/12$ gives

$$
E[L_i]\leq\frac8{11}=1-\frac3{11}.
$$

Hence

$$
\boxed{
P_n^{*,\mathrm{strict}}\leq\frac{484}{9n}.
}
$$

Here the suprema range over product experiments with at most two labels per ternary source and any finite alphabet for the bit.

#### What the counterexample establishes

For every $\varepsilon>0$, choose an integer $n>54/\varepsilon$. The same dimension works for both tie conventions, with their respective payoff functions.

The resulting instances satisfy

$$
J_n^{\mathrm{weak}}=\frac12,
\qquad
J_n^{\mathrm{strict}}\geq\frac12,
$$

while

$$
P_n^{*,\mathrm{weak}}<\varepsilon,
\qquad
P_n^{*,\mathrm{strict}}<\varepsilon.
$$

Consequently, under either convention there is no positive uniform guarantee of the form

$$
J\geq q\quad\Longrightarrow\quad P^*\geq h(q)
$$

when all local experiments must use at most two messages.

The weak-acceptance family additionally rules out arbitrary positive pointwise bounds $P^*\geq h(J)$, because its joint value is exactly $1/2$.

For strict acceptance, the supplied formal result establishes the joint lower bound $J_n^{\mathrm{strict}}\geq1/2$. It does not establish equality. Thus this family alone does not rule out every conceivable pointwise bound involving an arbitrary positive, nonmonotone function of the exact joint value. It does rule out such bounds when $h$ is nondecreasing.

## 10. Scope and limitations

The working question has different answers under different interpretations of the source spaces and communication constraints.

| Model | Conclusion |
|---|---|
| Independent measurable chains with jointly measurable order comparisons and an integrable measurable increasing submodular payoff difference | A finite-message product experiment achieves at least $q^4/2^{22}$ whenever $J\geq q>0$ |
| Independent finite chains | The same guarantee holds with at most $|A_i|$ local messages at source $i$ |
| Independent binary sources with a monotone submodular set valuation and fixed cutoff | The same guarantee holds with at most two messages per source |
| Independent sources supplying incomparable bundles | Product success can approach zero at joint value exactly $1/2$, even with arbitrary measurable local signals |
| Independent ternary sources with a two-message cap and an additional independent bit | Product success can approach zero while joint value remains at least $1/2$ |

The positive result concerns a binary receiver decision, posterior expectations of realized payoff differences, finitely many independent ordered sources, and stochastic local experiments.

Submodularity applies to the realized payoff difference on the product lattice. The proof does not require a positive lower bound on marginal atom probabilities, bounded payoffs in the measurable case, or attainment of the joint supremum.

The argument establishes existence without establishing computational efficiency or sharpness of the quartic bound. The measurable construction establishes finiteness of the local alphabets without supplying an instance-independent cardinality bound.

The two-message obstruction concerns a universal cap of two. It does not resolve the corresponding question for every larger fixed cap.

Infinite populations of sources, arbitrary multi-action receivers, correlated priors, and alternative restrictions on signaling remain outside the established result.

The economic conclusion is that diminishing returns on independent chains force enough locally identifiable favorable information to sustain a positive amount of decentralized persuasion. The counterexamples identify the importance of both the economic ordering of the source outcomes and the communication capacity available to each source.

---

## Appendix A. Guide to the Lean development

The supplied development works primarily in the namespace `Persuasion`. The following declarations correspond to the main mathematical steps. Names within subsidiary namespaces are qualified where useful.

### A.1. Probability laws, experiments and obedience

| Declaration | Mathematical role |
|---|---|
| `Law`, `Law.avg`, `Law.prob` | Finite probability laws, expectations and event probabilities |
| `Kernel`, `prior`, `productPolicy` | Stochastic experiments and independent product policies |
| `willing`, `accepted_iff_posterior` | Acceptance conventions and posterior interpretation |
| `messageMass`, `payoffWeight`, `success` | Message probabilities, payoff numerators and persuasion success |
| `Diminishing`, `DecreasingGap` | Lattice submodularity and the decreasing-gap condition |
| `jointRule_certificate` | Derivation of an obedience certificate |
| `Certificate.recommend_success` | Two-message implementation of certified mass |
| `finiteJointSup_value` | Characterization of the finite joint supremum |
| `certificate_of_finite_value` | Extraction of a certificate with slack |
| `Certificate.no_upside`, `Certificate.good_mass` | Zero-upside and ordinary-state reductions |

### A.2. Association and the upper-tail estimate

| Declaration | Mathematical role |
|---|---|
| `Law.chain_association`, `association`, `event_association` | Positive association on independent ordered sources |
| `Law.ordered_cross` | Averaging triangular inequalities |
| `DecreasingGap.pinned` | Preservation of the gap condition under ordered substitutions |
| `split_high` | Stopping estimate using upward closure |
| `grid_aux`, `grid_splitting` | Deterministic grid induction |
| `iid_square`, `moment_split` | Empirical second moments and coordinate decomposition |
| `grid_square_step`, `grid_moments` | Empirical-product recursion and moment bound |
| `grid_array_pointwise`, `array_association`, `averaged_grid` | Conditional grid estimate and averaging over candidate arrays |
| `truncation_bounds`, `centered_cross_moment` | Truncated deviations and orthogonality |
| `clipped_score_bound`, `singleton_estimate` | Dimension-free control of single-coordinate terms |
| `finite_tail_bound`, `finite_tail_recurrence` | Upper-tail bound for arbitrary finite marginal laws |

### A.3. Quantiles and the product experiment

| Declaration | Mathematical role |
|---|---|
| `exists_upper_quantile`, `exists_quantiles` | Conditional quantiles with exact strict-tail tests |
| `Quantiles.count_eq` | Representation of exceptional conditional tails |
| `TailSum.exact_levels`, `integrate_recurrence` | Exact finite layer summation |
| `quantile_volume` | Aggregate lower bound on quantile excess |
| `gain_shortfall_up`, `quantile_gain` | Profitable insertion comparisons on ordinary states |
| `prepare_offers` | Construction and feasibility of local weights |
| `Offer.send`, `Offer.kernel` | Tagged local experiment |
| `ordinary_survives`, `profitable_ordinary` | Residual revelation and profitable ordinary mass |
| `ticketMap_injective` | Disjointness of single-pair announcements |
| `announce_joint_atom`, `announce_mass`, `announce_payoff` | Exact announcement probabilities and payoff numerators |
| `announce_contribution`, `offers_success` | Aggregation of successful announcements |
| `guarantee_arithmetic`, `finite_rare_policy` | Numerical bound in the rare-positive-payoff case |

### A.4. Finite guarantees and message complexity

| Declaration | Mathematical role |
|---|---|
| `finite_ordered_certificate` | Finite guarantee from an obedience certificate |
| `finite_ordered_value`, `finite_ordered_supremum` | Finite guarantee from the joint benchmark |
| `column_relation`, `improving_direction`, `shrink_columns` | Linear dependence and support elimination |
| `scaled_contribution`, `thin_multilinear` | Column scaling and successive local reductions |
| `product_support_reduction` | Support reduction for arbitrary finite product experiments |
| `finite_ordered_bounded` | Finite guarantee with local state-count bounds |
| `binaryDifference_properties`, `binary_set_guarantee` | Binary set valuations and two-message policies |

### A.5. Measurable experiments and approximation

| Declaration | Mathematical role |
|---|---|
| `JointExperiment`, `JointExperiment.bayes` | Measurable experiments and eventwise Bayesian consistency |
| `JointExperiment.certificate`, `certificate_of_joint_sup` | Measurable obedience certificates and supremum slack |
| `discrete_joint_sup` | Agreement of the finite and measurable joint benchmarks on discrete finite states |
| `MeasuredCertificate.thresholds`, `thresholds_of_joint_sup` | Strict numerical slack for approximation |
| `rich_chain`, `RichCones.prod`, `positive_cones_pi` | Positive upper cones on independent measurable chains |
| `FiniteLower`, `lower_sequence_covers`, `finite_lower_integral` | Approximation from below using finite reference sets |
| `finite_mass_witness`, `finite_upside_witness` | Finite evidence for probability and upside bounds |
| `reference_evidence_of_thresholds` | Common finite collection of references |
| `exists_anchor`, `makeRounding` | Finite measurable ordered rounding |
| `rounded_monotone`, `rounded_diminishing`, `rounded_keeps` | Preservation of payoff structure and reference evidence |
| `Label.exists_penalty`, `rounded_lower_table` | Cellwise integral lower bounds |
| `finite_ordered_thresholds` | Finite guarantee from threshold inequalities |
| `Label.product_law`, `Label.lift_success`, `product_from_labels` | Lifting finite experiments to the original measurable sources |
| `measurable_ordered_guarantee` | Complete measurable ordered-source guarantee |

### A.6. The counterexamples

| Declaration | Mathematical role |
|---|---|
| `principal_supermodular`, `lowerTable_diminishing` | Construction of submodular payoffs from principal lower sets |
| `Crossing.uniform_parameters` | Parameter inequalities for $n>4$ |
| `Crossing.joint_exact`, `Crossing.joint_weak_attained` | Joint value and weak attainment in the incomparable-bundle family |
| `Crossing.posterior_constraints`, `Crossing.common_mark` | Restrictions on successful product posteriors |
| `Crossing.product_posterior_bound`, `Crossing.finite_product_bound` | Product success bounds |
| `Crossing.lattice_realization`, `Crossing.bundle_failure` | Bounded submodular valuation and incomparable-bundle obstruction |
| `Signal.exists_bayes`, `Signal.Bayes.pair`, `Signal.Bayes.hit_eq` | Measurable posterior construction, factorization and invariance to posterior versions |
| `Crossing.BundleFailure.signals`, `Crossing.BundleFailure.all_signals` | Obstruction for arbitrary measurable local signals |
| `Capped.half_wins`, `Capped.penalty_diminishing` | Symmetry and submodularity of the capped family |
| `Capped.reveal_half`, `Capped.joint_lower`, `Capped.weak_joint_exact` | Joint benchmarks for the capped family |
| `Capped.level_mean_le` | Expected posterior level under a two-message cap |
| `Capped.simultaneous`, `Capped.necessary_level` | Simultaneous outcomes at or below the levels and the necessary acceptance condition |
| `Capped.sum_deviation`, `Capped.product_small` | Concentration of independent posterior levels |
| `Capped.weak_rate`, `Capped.strict_rate` | Explicit $36/n$ and $484/(9n)$ bounds |
| `Capped.Failure`, `Capped.capped_failure` | Quantified failure of the two-message guarantee |

The final declaration `resolution` combines the measurable, finite and binary positive results with the two counterexample families.

## Appendix B. Verification and attribution

Jia, Wang and Xu established the quadratic guarantee for additive payoffs and the obstruction for XOS payoffs in [Persuasion by Parts](https://arxiv.org/abs/2611.02845). Section 5 asks about monotone submodular payoffs. The ordered-source bound and the two changes of assumptions above address this direction.

Harbor compiled the source offline. A second offline check of the identical file with `-Dpp.fullNames=true` resolved the short name `choice` in the first log. The [axiom report](traces/replay.txt) for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review remains pending. No Comparator replay or priority claim is implied.
