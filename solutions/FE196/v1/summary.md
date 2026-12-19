# Blackwell-connectedness and the limits of competitive persuasion

### Setting and result

In competitive Bayesian persuasion, two senders simultaneously choose experiments before observing the state. A receiver observes both experiments and their realizations, then updates by Bayes’ rule. Each sender evaluates the resulting distribution $x$ of posterior beliefs through an expected payoff $x[v]=\int v(q)\,dx(q)$. Collusion maximizes aggregate sender welfare,

$$
W(x)=x[v]+x[w].
$$

Can collusion produce strictly more information than competition? Write $y\succeq_B x$ if $y$ is a mean-preserving spread of $x$, meaning that coupled posteriors $Q\sim x$ and $Q'\sim y$ satisfy $\mathbb E[Q'\mid Q]=Q$.

An environment is **Blackwell-connected** if each sender can unilaterally implement every feasible refinement of the current outcome, holding the other sender’s experiment fixed.

Connectedness is sufficient but unnecessary for the following guarantee. For every pair of posterior payoff functions admitting a unique collusive optimum $c$, and every pure Nash equilibrium outcome $x$,

$$
\boxed{c\not\succ_B x.}
$$

The crux is that expected welfare is linear in posterior distributions. Some feasible refinements can never uniquely maximize welfare, so their unilateral accessibility may be irrelevant.

### Constructing the environment

Take three equally likely states with prior $p=(1/3,1/3,1/3)$. Each sender selects a probability triple $a=(a_n,a_m,a_r)$ over three nested technologies: silence, revelation of the partition $\{\{1,2\},\{3\}\}$, and full revelation. Technology selection is state-independent and observable. This defines a convex menu of stochastic experiments.

Writing $u=(1/2,1/2,0)$ and $e_i$ for certainty of state $i$, the corresponding posterior laws are

$$
N=\delta_p,\quad
M=\tfrac23\delta_u+\tfrac13\delta_{e_3},\quad
R=\tfrac13\sum_{i=1}^3\delta_{e_i}.
$$

Conditional independence and nesting imply that the finest realized report determines the posterior. Thus

$$
T(a,b)=d_nN+d_mM+d_rR,
$$
$$
d_n=a_nb_n,\qquad d_r=a_r+b_r-a_rb_r,\qquad
d_m=1-d_n-d_r.
$$

One sender can remain silent while the other selects any lottery. Hence the feasible set is exactly $\operatorname{co}\{N,M,R\}$.

### Why the guarantee survives

For every feasible law,

$$
W(x)=d_nW(N)+d_mW(M)+d_rW(R).
$$

A convex combination cannot exceed its largest component. Consequently, every unique collusive optimum belongs to $\{N,M,R\}$.

Whenever both senders can separately implement $c$ from equilibrium, their Nash inequalities imply

$$
c[v]\le x[v],\qquad c[w]\le x[w].
$$

Adding gives $W(c)\le W(x)$, contradicting uniqueness whenever $c\ne x$.

Silence $N$ cannot strictly dominate any outcome because it is minimally informative. Full revelation $R$ is always unilaterally available. For the intermediate law $M$, consider the convex function $F(q)=(q_1-q_2)^2$. Conditional Jensen’s inequality implies that $M\succeq_B x$ requires

$$
\tfrac23d_r=x[F]\le M[F]=0.
$$

Thus $a_r=b_r=0$. Either sender can then implement $M$ by choosing deterministic partial revelation. This exhausts all possible unique optima.

### Where connectedness fails

Consider the profile $a=(1,0,0)$, $b=(1/2,1/2,0)$. Its outcome and a feasible refinement are

$$
x=\tfrac12N+\tfrac12M,\qquad
y=\tfrac12N+\tfrac12R.
$$

Splitting posterior $u$ equally into $e_1,e_2$ establishes $y\succeq_B x$. Since $y[F]=1/3>x[F]=0$, dominance is strict.

Holding $b$ fixed, implementing $y$ requires $a_n/2=1/2$ and $a_r=1/2$, violating the probability constraint. Connectedness therefore fails.

This profile is itself an equilibrium for $v(q)=q_3(1-q_3)$ and $w(q)=0$. Welfare equals $2d_n/9$, uniquely maximized at $N$, while the first sender’s unilateral payoff is $a_n/9$, maximized by silence.

The inaccessible refinement satisfies $W(y)=[W(N)+W(R)]/2$, precluding unique optimality. **Uniqueness is essential to the argument.** The result covers pure choices of stochastic experiments, excludes strict dominance by collusion, and leaves unrestricted collusive ties and mixed-strategy competition unresolved.