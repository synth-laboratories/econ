# How many prizes should a risk-taking contest award?
*An exact counterexample to the lower-cutoff conjecture under positive drift*

**The result.** An organizer seeking to maximize the expected performance of the runner-up can strictly prefer awarding a single prize to awarding either two or three equal prizes. This provides an exact counterexample to the conjecture that some optimal equal-prize scheme always rewards at least as many contestants as the target rank.

### Setting and problem

In the risk-taking contest model of Nutz and Zhang (2022), each of $n$ contestants privately observes an independent Brownian motion with drift $\mu$, volatility $\sigma$, and initial wealth $x_0>0$, absorbed at zero. Contestants choose when to stop, and their stopped values determine their ranks.

The organizer allocates a unit prize budget subject to
$$
R_1\geq\cdots\geq R_n=0,\qquad \sum_iR_i=1,
$$
and maximizes the expected $k$th-highest performance. A cutoff of size $j$ awards $1/j$ to each of the first $j$ finishers.

The **lower-cutoff conjecture** asserts that, for every admissible parameter tuple, some cutoff with $k\leq j\leq n-1$ maximizes the objective over all feasible prize vectors.

### The counterexample

Take
$$
n=4,\quad k=2,\quad x_0=\log\frac{400}{301},
\quad \sigma=1,\quad\mu=\frac12.
$$
These parameters satisfy the positive-drift restriction
$$
0<\mu<\frac{\sigma^2}{2x_0}\log\frac{n}{n-1},
$$
since $400/301<4/3$.

Under the stipulated symmetric equilibrium, performance at quantile $y$ is
$$
Q_R(y)=\frac{\sigma^2}{2\mu}L(\lambda g_R(y)),
\quad L(z)=-\log(1-z),
$$
where $\lambda=n(1-e^{-2\mu x_0/\sigma^2})$ and $g_R(y)$ is the expected prize at that quantile.

Here the scale factor equals one and $\lambda=a=99/100$. Counting how many of the three rivals exceed quantile $y$ gives the cutoff prize polynomials
$$
g_1=y^3,\qquad
g_2=\frac32y^2-y^3,\qquad
g_3=y-y^2+\frac13y^3.
$$

### The crux

The equilibrium transformation is strictly convex, with $L''(z)=(1-z)^{-2}$. Winner-take-all therefore generates especially large performances at high quantiles when exposure approaches one. Sharing prizes can improve performance at lower quantiles. The challenge is to establish that the upper-tail gains survive averaging over the runner-up’s distribution.

The second-highest of four independent uniform draws is at most $y$ precisely when at most one draw exceeds $y$. Its distribution function is consequently
$$
y^4+4(1-y)y^3=4y^3-3y^4.
$$
Differentiating and using monotonicity of the equilibrium quantile gives the exact objective
$$
V_j=\mathcal M(L(ag_j)),\qquad
\mathcal M(h)=\int_0^1 12y^2(1-y)h(y)\,dy.
$$

Interestingly, before applying the logarithmic transformation,
$$
\mathcal M(g_2)=\frac{11}{35}>
\mathcal M(g_3)=\frac{31}{105}>
\mathcal M(g_1)=\frac27.
$$
Equilibrium convexity reverses both comparisons with winner-take-all.

### Exact proof strategy

Replace the logarithm with polynomial bounds
$$
P(z)=z+\frac{z^2}{2}+z^4,\qquad
Q(z)=\frac{26z+6z^2+24z^3}{25}.
$$
The derivative factorizations
$$
(L-P)'=\frac{z^2(1-2z)^2}{1-z},
\qquad
(Q-L)'=\frac{(1-2z)(1-6z)^2}{25(1-z)}
$$
establish $P\leq L$ on $[0,1)$ and $L\leq Q$ on $[0,1/2]$, since all three functions vanish at zero.

The lower bound applies throughout the winner-take-all support. Both competing cutoffs satisfy $ag_j\leq99/200$, so the upper bound applies throughout their supports.

Every resulting polynomial integral is rational because
$$
\mathcal M(y^m)
=12\left(\frac1{m+3}-\frac1{m+4}\right)
=\frac{12}{(m+3)(m+4)}.
$$
Expanding and integrating term by term yields
$$
\begin{aligned}
V_1&\geq\frac{2a}{7}+\frac{a^2}{15}+\frac{a^4}{20}
=\frac{5547177207}{14000000000},\\
V_2&\leq\frac{4475122443}{11375000000},\\
V_3&\leq\frac{249289491}{710937500}.
\end{aligned}
$$

Consequently,
$$
\boxed{\max\{V_2,V_3\}<\frac{79}{200}<V_1.}
$$

### Conclusion and scope

The only eligible cutoffs award two or three prizes. A feasible winner-take-all allocation strictly defeats both, excluding even the possibility that either ties for the global maximum.

**The lower-cutoff conjecture is false.** The proof takes the equilibrium law as given. [Nutz and Zhang, Proposition 3.12](https://arxiv.org/pdf/2102.03417#page=13) ensure that some cutoff is optimal under positive drift. Combining their result with the two strict comparisons establishes that winner-take-all is globally optimal in this example. That last implication uses their theorem outside Lean. The full set of optimizers and the parameter region where the comparison reverses remain separate questions.
