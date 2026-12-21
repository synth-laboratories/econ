# FE-232 · Is continuity necessary for the log-likelihood-ratio cost characterization?

### Setting and exact result

Pomatto, Strack and Tamuz (2023) characterize information costs through expected log-likelihood ratios. Their Appendix A raises the question of whether continuity is indispensable. **On the full finite-moment domain, continuity can be omitted.**

Let $\Theta$ be a finite set of at least two states. An experiment consists of mutually absolutely continuous signal laws $(\mu_i)_{i\in\Theta}$ on an arbitrary measurable space. Write $\ell_{ij}=\log(d\mu_i/d\mu_j)$. Admit every experiment satisfying

$$
\mathbb E_{\mu_i}\!\left[\prod_{j\ne i}|\ell_{ij}|^{a_j}\right]<\infty
$$

for every state $i$ and every choice of nonnegative integer exponents.

A finite, nonnegative cost satisfies three axioms if and only if it admits the representation

$$
\boxed{C(\mu)=\sum_{i\ne j}\beta_{ij}
D_{\mathrm{KL}}(\mu_i\Vert\mu_j)}
$$

with unique, experiment-independent coefficients $\beta_{ij}\geq0$. The coefficients may be asymmetric.

The axioms are invariance under equality of posterior distributions under the uniform prior, additivity across conditionally independent experiments, and proportional pricing of dilution, where an experiment runs with probability $\alpha$ and otherwise produces an uninformative null signal.

### The crux and proof strategy

Additive functional equations admit pathological solutions. Moreover, identifying prices on point masses leaves diffuse distributions undetermined without additional regularity. The proof derives the necessary regularity from positivity, finiteness and the richness of the experiment domain.

Fix a reference state $o$, define $X_j=\log(d\mu_j/d\mu_o)$, and let $p$ denote the law of $X$ under $\mu_o$. State $i$ induces the tilted law $w_i p$, where $w_i(x)=e^{x_i-x_o}$. Normalization requires $h_i(p):=\int w_i\,dp=1$. Posterior invariance induces a price $P$ satisfying

$$
P(p*q)=P(p)+P(q),\qquad
P((1-t)\delta_0+tp)=tP(p).
$$

**First, derive mixture affinity.** Geometric repetition produces an admissible law

$$
G=(1-t)\sum_{m\geq0}t^mp^{*m}
=(1-t)\delta_0+t(p*G).
$$

Consequently, $(1-t)P(G)=tP(p)$. Factoring the geometric repetition of a mixture into geometric repetitions and a diluted continuation yields

$$
P(\lambda p+(1-\lambda)q)
=\lambda P(p)+(1-\lambda)P(q).
$$

This argument uses exact measure identities throughout.

**Second, recover linearity.** Adding compensating point masses equalizes tilted masses, allowing a positive additive extension to unnormalized measures. Separating its state components gives $P(p)=\sum_iD_i(p)$ on normalized laws, with

$$
D_i(p*q)=h_i(p)D_i(q)+h_i(q)D_i(p).
$$

Positivity forces boundedness on measures whose tilted moments are uniformly bounded by one. Otherwise, a geometrically scaled countable sum would have finite moments but dominate measures of arbitrarily large price.

This yields $|D_i(p)|\leq B_i h_i(p)$ on the unit ball. Taking $N$-fold convolutions improves the bound to $B_i h_i(p)/N$ on balls of radius $1/N$ centered at zero. Hence $a_i(x)=D_i(\delta_x)/w_i(x)$ is additive and continuous at zero, therefore linear.

**Third, extend beyond point masses.** Translation and finite partitions establish

$$
D_i(p)=\int a_i(x)w_i(x)\,p(dx)
$$

on bounded supports. For unbounded supports, the admissible measure $\|x\|p(dx)$ dominates $N$ times the tail beyond radius $N$, forcing the remaining discrepancy to vanish.

Expanding each linear functional in coordinate differences $X_i-X_j$ gives the claimed representation with initially signed coefficients. To isolate $\beta_{ij}$, use binary signal probabilities $1/2$ in state $i$, $e^{-t}$ in state $j$, and $e^{-\sqrt t}$ elsewhere. Dividing cost by $t$ and taking $t\to\infty$ yields $\beta_{ij}/2$, proving nonnegativity and uniqueness.

### Converse and scope

Each ordered divergence is nonnegative, additive under independence and linear under dilution. Posterior invariance follows from Bayes’ rule, since for posterior law $\pi$,

$$
D_{\mathrm{KL}}(\mu_i\Vert\mu_j)
=|\Theta|\int b_i\log(b_i/b_j)\,\pi(db).
$$

The characterization requires neither assumed continuity nor monotonicity under strict Blackwell dominance. Its scope is the full finite-moment domain. Restricted domains, including exclusively finite-support experiments, require separate analysis.

## Prior work

[Luciano Pomatto, Philipp Strack and Omer Tamuz](https://arxiv.org/pdf/1812.04211v4#page=40) established the characterization with continuity and asked whether that axiom was necessary. Their Appendix H treats the bounded binary case with monotonicity. [Davide Bordoli and Ryota Iijima](https://arxiv.org/html/2509.00229v1#A3.SS3.SSS3) treated bounded experiments with finitely many states under monotonicity.

**Earlier FrontierEcon result.** [FE001](https://frontierecontheory.com/#p1) allowed unbounded likelihood ratios but required Blackwell monotonicity. FE232 only requires equal costs for Blackwell-equivalent experiments. The same characterization follows from weaker assumptions.
