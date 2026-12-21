# FE-209 — A definable stochastic game with a nondefinable Shapley operator

## Setting and result

Bolte, Gaubert and Vigeral (2015) raise a question about whether definability survives strategic optimization in stochastic games. Under the unrestricted mixed-strategy interpretation, the answer is **negative**. There exists a two-state zero-sum stochastic game with compact semialgebraic action spaces, continuous semialgebraic rewards in $[0,1]$ and transition probabilities in $[1/4,3/4]$ whose entire Shapley operator is undefinable in every o-minimal expansion of the ordered real field.

At each state, the maximizer chooses $a=(x,r)\in[0,1]^2$ and the minimizer chooses $c=(b,y,p)\in[0,1]^3$. Both may independently randomize over arbitrary Borel probability measures. Given continuation values $v=(v_0,v_1)$, the Shapley operator is

$$
T(v)_s=\max_\mu\min_\nu
\mathbb E_{\mu\otimes\nu}\left[g_s+\sum_jP_{sj}v_j\right].
$$

The crux is that optimal randomization requires increasingly many actions as the continuation difference approaches zero. The resulting state-value comparison recovers an infinite discrete sequence.

## Construction

Define the triangular function

$$
\tau_b(x)=\max\{0,\min\{x-b/2,b-x\}\}
$$

and let

$$
\begin{aligned}
U&=(1-r)\tau_b(x/2)-\tau_b(x)-rx(x-y)+pr,\\
D&=r(x-y)-p/2.
\end{aligned}
$$

State zero has reward $1/2+U/6$ and transition probabilities $1/2-D/6,\ 1/2+D/6$. State one has constant reward and transition probabilities equal to $1/2$. The bounds $|U|\le3$ and $|D|\le3/2$ establish admissibility.

Writing $t=v_1-v_0$ and $C=(1+v_0+v_1)/2$, substitution gives

$$
T(v)=\left(C+\frac{Z(t)}6,C\right),
$$

where $Z(t)$ is the mixed value of the auxiliary payoff

$$
H=(1-r)\tau_b(x/2)-\tau_b(x)
+r(x-y)(t-x)+p(r-t/2).
$$

## Deriving the value

Let $q_n=2^{-n}$, $l=q_{n+1}$ and $u=q_n$. For $l\le t\le u$, matching security strategies establish

$$
\boxed{Z(t)=-\frac t2(t-l)(u-t).}
$$

The maximizer constructs a finite collection of actions consisting of $(q_k,0)$ for $k<m$, followed by $(q_m,1)$. Summing their payoffs telescopes the tent terms, leaving

$$
(q_m-y)(t-q_m)+p[1-(m+1)t/2].
$$

Assign each action occurrence in collections $n+1$ and $n$ respective weights

$$
\alpha=\frac t2\frac{u-t}{u-l},
\qquad
\beta=\frac t2\frac{t-l}{u-l}.
$$

The remaining probability goes to $(0,0)$. Feasibility follows from $(k+1)q_k\le1$. Since $\alpha+\beta=t/2$ and $\alpha l+\beta u=t^2/2$, both column instruments $p,y$ cancel, yielding the claimed payoff against every column action.

For the matching upper bound, the minimizer chooses $y=l+u-t$, $p=(t-l)(u-t)$, and randomizes uniformly over $b=q_0,\ldots,q_n$. Let $F(x)=\sum_{k=0}^n\tau_{q_k}(x)$. Tent scaling and triangular geometry imply

$$
F(x/2)\le F(x),\qquad
(n+1)(x-l)(u-x)\le F(x).
$$

Together with $(x-y)(t-x)+p=(x-l)(u-x)$, these inequalities bound every row payoff above by $-tp/2$. Integration extends both guarantees to arbitrary mixed deviations. Both players attain their security levels. Outside these intervals, pure strategies establish $Z(t)=0$ for $t\le0$ and $Z(t)=\min\{0,1-t/2\}$ for $t\ge1$.

## Definability and strategic complexity

The value vanishes at every dyadic endpoint and is strictly negative between consecutive endpoints. Consequently,

$$
\boxed{\{t\in(0,1]:T(0,t)_0=T(0,t)_1\}
=\{2^{-n}:n=0,1,\ldots\}.}
$$

A definable operator graph would make this set definable by substitution and existential projection. O-minimality requires every definable subset of the real line to be a finite union of intervals and points, contradicting the displayed equality.

Moreover, whenever $v_1-v_0=2^{-n}$, the minimum optimal maximizing support in state zero is **exactly $n+1$**. The uniform mixture over collection $n$ attains this bound. Column deviations force every optimal probability to charge each of the $n+1$ disjoint bands $(2q_k/3,4q_k/3)$, establishing necessity.

The impossibility concerns the complete mixed-strategy operator. Indeed, $T^m(0,0)=(m/2,m/2)$, so finite-horizon average values remain constant despite the operator’s nondefinability.