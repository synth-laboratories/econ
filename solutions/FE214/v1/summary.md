# Exact Nash equilibrium in random win–lose games at square-root density

### Setting and result

Consider a two-player simultaneous-move game with $n$ actions per player and payoff matrices $A,B\in\{0,1\}^{n\times n}$. All $2n^2$ entries are independent Bernoulli$(p)$ variables. Both players observe the realized game. Can its statistical structure make exact Nash equilibrium computation efficient on average while preserving correctness on every input?

**Theorem.** A single deterministic bit program terminates on every realization and returns an exact rational Nash equilibrium. For fixed $0<\alpha\leq\beta<\infty$, uniformly over

$$
\alpha\leq p\sqrt n\leq\beta,
$$

its expected running time is $O(n^2\log(n+1))$, with worst-case running time $2^{O(n)}$. The program requires no knowledge of $p$. Its implementation bounds yield the sharper consequence $\mathbb E_pT_n=\Theta(n^2)$.

### The computational crux

A cell where both players receive one immediately supplies a pure equilibrium. Independence gives the probability of finding no such cell as

$$
\Pr(W)=(1-p^2)^{n^2}\leq e^{-\alpha^2n}.
$$

This exponential decay can absorb a polynomial second search. It may be insufficient to absorb an exponential fallback, particularly when $\alpha$ is small. The central challenge is obtaining a substantially stronger failure bound.

### Certifying small-support equilibria

Construct a bipartite graph connecting row and column actions whenever at least one player wins. Its edge probability is $q=2p-p^2$. Search for a square with alternating payoffs

$$
\begin{pmatrix}
(1,0)&(0,1)\\
(0,1)&(1,0)
\end{pmatrix}
$$

or the reversed pattern. Require that each selected pair has exactly the opposite pair as its common neighbors.

Uniform mixing over the selected actions gives each supported action payoff $1/2$. Every outside row misses at least one selected column, so its expected payoff is at most $1/2$. The symmetric argument applies to outside columns. Thus neither player can profitably deviate.

Let $Y$ count these certified squares. Each square admits two alternating patterns and must pass $2(n-2)$ independent outside-action tests. Consequently,

$$
m=\mathbb EY=
2\binom n2^2[p(1-p)]^4(1-q^2)^{2(n-2)}.
$$

If $p\sqrt n\to c>0$, then $m/n^2\to c^4e^{-8c^2}/2$. Uniformly on each fixed band, $m\geq an^2$ for some $a>0$.

### Controlling the probability of failure

Certificates overlap, making their dependence the main probabilistic difficulty. The common-neighbor restriction ensures that each certified row pair uniquely determines its column pair and conversely. Changing cell $(i,j)$ therefore changes $Y$ by at most the sum of its incident degrees, excluding that cell.

Expose cells sequentially and form the conditional-expectation martingale for $Y$. Writing $h_t$ for the conditional expected incident-degree sum, the exponential-moment penalty per exposure is

$$
\lambda h_t^2,\qquad \lambda=s^2e^{2ns}q.
$$

The factor $q$ captures the rarity of nonempty cells. Binomial degree-excess bounds control the accumulated penalty, yielding

$$
\Pr(Y=0)\leq
\exp\{-sm/2+O_\beta(n)\}
$$

whenever $16n^2\lambda\leq1$. Choosing $s=\log n/(16n)$ satisfies this condition eventually and gives

$$
\boxed{\Pr(Y=0)\leq e^{-\delta n\log n}}
$$

for some band-dependent $\delta>0$.

### Exact fallback and scope

If both searches fail, enumerate complementary systems using

$$
M=\begin{pmatrix}0&A+J\\(B+J)^\top&0\end{pmatrix},
$$

where $J$ is all ones. Seek nonzero $z\geq0$ satisfying $Mz\leq\mathbf1$ and $z_i(1-(Mz)_i)=0$. A lexicographic pivot-parity argument guarantees a feasible complementary basis, including under degeneracy. Exact integer elimination and verification recover a solution whose separately normalized blocks form an equilibrium.

Charging every bit operation gives

$$
\mathbb ET_n\leq512n^2+
n^{O(1)}e^{-\alpha^2n}
+2^{O(n)}e^{-\delta n\log n}
=512n^2+o(1)
$$

as an upper bound. The prescribed stack-output convention requires at least $n^2$ transitions, establishing quadratic expected complexity.

The formal Lean theorem states the logarithmic upper bound. The quadratic refinement follows from its implementation estimates. The result covers every positive finite limiting constant $c$, extending beyond the requested pilot interval $e^{-52}2^{-8}<c<0.977$. Correctness holds universally, while the average-time guarantee excludes the sparser regime $p\asymp1/n$.
