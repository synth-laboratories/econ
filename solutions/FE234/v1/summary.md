# The price of enforcing disclosure constraints after every signal

## Setting and result

In Bayesian persuasion, a sender chooses what information to disclose about a finite state space. A disclosure policy induces a distribution over posterior beliefs $X$, subject to Bayes plausibility, $\mathbb E[X]=p$, where $p$ is the prior.

Suppose the sender faces $m$ continuous convex disclosure costs $f_i$, with thresholds $c_i$. Under **ex ante enforcement**, each constraint holds on average, $\mathbb E[f_i(X)]\le c_i$. Under **ex post enforcement**, every posterior in the policy’s support must satisfy $f_i(X)\le c_i$. Let $A$ and $B$ denote the respective optimal expected sender payoffs.

The sender’s nonnegative, upper semicontinuous payoff $u$ satisfies
$$
u(\lambda x+(1-\lambda)y)
\ge \frac1M\bigl[\lambda u(x)+(1-\lambda)u(y)\bigr].
$$
Thus pooling two signals retains at least $1/M$ of their expected payoff.

Babichenko, Talgam-Cohen and Zabarnyi (2020) established the benchmark $A/B\le M^m$. **The exact worst-case ratio is strictly smaller** for every $m\ge2$ and $M>1$.

Writing $n=m+1$, $a=M^{-1}$ and $h=\lfloor\log_2 n\rfloor$, the sharp result is
$$
\boxed{\max\frac AB=\frac n{S_n}<M^m,}
$$
where
$$
S_n=
\begin{cases}
(2^{h+1}-n)a^h+2(n-2^h)a^{h+1},
&1<M\le2,\\[4pt]
\displaystyle\sum_{j=1}^{n-2}a^j+2a^{n-1},
&M>2.
\end{cases}
$$

## The crux — separating costs from beliefs

The exponential benchmark allows every payoff contribution to suffer $m$ successive pooling losses. The improvement comes from controlling both the number of beliefs pooled together and how often each contribution is discounted.

First, Carathéodory’s theorem applied to the compact truncated hypograph
$$
\{(x,f(x),t):0\le t\le u(x)\}
$$
reduces any feasible policy to finite support while preserving its prior and expected costs and weakly increasing its payoff.

Next, decompose its probability weights into extreme points of the polytope
$$
\left\{v\ge0:\sum_jv_j=1,\quad
\sum_jv_jf(x_j)=b\right\},
$$
where $b$ is the original expected cost vector. Each extreme point has at most $m+1$ positive coordinates because there are only $m+1$ moment equations.

The crucial freedom is that components may have different posterior means. Convexity makes each component’s mean ex post feasible, while recombining the components restores the original prior.

## Deriving the optimal pooling guarantee

Represent successive pairwise pooling operations by a full binary tree. A payoff contribution at leaf depth $d$ retains a guaranteed fraction $a^d$. The maximum total leaf discount therefore satisfies
$$
S_1=1,\qquad
S_k=a\max_{1\le i<k}(S_i+S_{k-i}).
$$

Randomly assigning contributions to an optimal tree gives each contribution expected discount $S_k/k$. Consequently, some assignment retains at least that fraction of total payoff. Padding smaller pools with zero masses yields
$$
B\ge\frac{S_n}{n}A.
$$

Splitting a leaf at depth $d$ changes the score by $(2a-1)a^d$. When $M<2$, splitting shallow leaves maximizes gains, producing a balanced tree. When $M>2$, splitting deepest leaves minimizes losses, producing a comb. At $M=2$, every tree scores one. Counting leaf depths gives the stated formula. The comb alone guarantees $S_n>na^{n-1}$, establishing the strict improvement.

## Attainment and scope

Take $n$ equiprobable states and impose $x_0\le x_i$ for $i=1,\ldots,m$. Every policy satisfies these constraints ex ante. Ex post, each difference $X_i-X_0$ is nonnegative with zero expectation, forcing complete concealment.

Define the continuous, convex, piecewise-linear payoff
$$
u(x)=\max_w\left\{x\cdot w:
w_i\ge-1,\quad
\sum_{i\in T}w_i\le S_{|T|}
\ \forall T\ne\varnothing\right\}.
$$
The score recursion ensures that feasible offers $v,w$ generate another feasible offer $a\max(v,w)$, coordinatewise, proving the pooling condition. Pure beliefs earn one, while the full-set restriction and pooling guarantee give $u(p)=S_n/n$. Thus full revelation achieves $A=1$, and concealment yields $B=S_n/n$, attaining the bound.

The result compares separately optimized policies over unrestricted Borel posterior laws with feasible ex ante disclosure and $B>0$. For fixed $M$, the worst-case loss grows at most linearly in the number of constraints.

## Prior work

[Yakov Babichenko, Inbal Talgam-Cohen and Konstantin Zabarnyi](https://arxiv.org/pdf/2012.03272v2#page=14) proved the general bound and gave the matching example at M = 2 with a uniform prior and coordinate constraints. Their tightness result for a particular conversion algorithm concerns a different ratio. The result here optimizes both policies and establishes the attained maximum across the parameter range.

The binary tree objective is the uniform-weight case of exponential prefix coding. See [Michael B. Baer, §I](https://arxiv.org/abs/cs/0701011). The economic argument links that score to disclosure and constructs a payoff attaining the bound.
