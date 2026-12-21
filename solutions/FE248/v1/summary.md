# Additive risk statistics on arbitrary payoff distributions

### Setting and result

An economic agent faces monetary exposures whose payoffs may include both gains and losses. A natural principle of risk accounting is that combining independent exposures should add their individual risks. Variance satisfies this principle whenever second moments are finite. Can any nontrivial, nonnegative statistic retain this property while assigning finite risk to every payoff distribution?

Let $\mathcal P$ denote all Borel probability measures on $\mathbb R$, and let $\mu*\nu$ denote the distribution of the sum of independent payoffs with laws $\mu$ and $\nu$.

**Theorem.** Every function $A:\mathcal P\to\mathbb R$ satisfying
$$
A(\mu)\geq0,\qquad A(\mu*\nu)=A(\mu)+A(\nu)
$$
for all $\mu,\nu\in\mathcal P$ is identically zero.

The result requires no continuity, measurability or stochastic monotonicity of $A$, and no moment restrictions on payoffs.

### The crux of the proof

Fix an arbitrary exposure $\mu$. Independent additivity assigns a portfolio of $k$ copies risk $kA(\mu)$. If $A(\mu)>0$, this grows without bound.

The key mathematical insight is that **one probability law can simultaneously bound the risks of any countable collection of exposures**. Specifically, for every sequence $(\nu_n)$, there exists a single law $\rho$ such that, for each $n$, some probability laws $\eta_n,\xi_n$ satisfy
$$
\rho*\xi_n=\nu_n*\eta_n*\xi_n.
$$

Applying additivity and cancelling the finite quantity $A(\xi_n)$ gives
$$
A(\rho)=A(\nu_n)+A(\eta_n)\geq A(\nu_n).
$$

The auxiliary background risk $\xi_n$ makes the distributional identity possible. Only its numerical risk needs to be cancelled.

### Constructing the simultaneous bound

The construction begins with an exact smoothing identity. Define finite measures $M_s$, for $s>0$, with densities
$$
f_s(x)=\frac{1-\cos(sx)}{Cx^2},
\qquad C=\int_{\mathbb R}\frac{1-\cos x}{x^2}\,dx.
$$

A change of variables gives total mass $s$. The cosine addition formula yields the Fourier transform
$$
\widehat M_s(t)=(s-|t|)_+.
$$
Consequently, setting $U=M_2$ and $V=M_1$, the triangular frequency profiles imply
$$
U*V=V*V+V.
$$

Thus the signed measure $K=U-V$ satisfies $K*V=V$.

Let $D_c$ denote rescaling payoffs by $c>0$. For any law $\nu$, the signed discrepancy
$$
E_c=(D_c\nu)*K-K
$$
has total variation tending to zero as $c\downarrow0$. Indeed, translations of an integrable density converge in $L^1$, and dominated convergence permits averaging over arbitrary payoff distributions without imposing moment conditions.

Since $E_c*V=(D_c\nu)*V-V$, inverse rescaling produces a probability law $\xi$ and an arbitrarily small signed measure $D$ satisfying
$$
(\delta_0+D)*\xi=\nu*\xi.
$$

For each $\nu_n$, choose such a correction $D_n$ with total variation at most $4^{-(n+1)}$. Aggregate their variation measures into
$$
B=\sum_{n\geq0}|D_n|,\qquad T=\sum_{k\geq1}B^{*k}.
$$
Writing $m$ for total mass, we have $m(B)\leq1/3$, so $m(T)\leq1/2$ and $T=B+T*B$.

Define
$$
S_n=(B-D_n)+T*(B+D_n).
$$
Both summands are positive because $B\geq|D_n|$. The renewal identity gives $S_n=T+T*D_n-D_n$, hence $m(S_n)=m(T)$ and
$$
(\delta_0-S_n)*\xi_n
=(\delta_0-T)*\nu_n*\xi_n.
$$

For any positive measure $Q$ of mass below one, the normalized geometric convolution series
$$
\Gamma(Q)=(1-m(Q))\sum_{k\geq0}Q^{*k}
$$
is a probability law. Inverting the preceding convolution factors through these series gives the desired simultaneous bound with $\rho=\Gamma(T)$ and $\eta_n=\Gamma(S_n)$.

### Conclusion and scope

Apply the bound to $\nu_n=\mu^{*(n+1)}$. Then
$$
(n+1)A(\mu)\leq A(\rho)<\infty
$$
for every $n$. Nonnegativity forces $A(\mu)=0$. Since $\mu$ was arbitrary, $\boxed{A\equiv0}$.

The unrestricted domain is essential. The smoothing law $V$ has infinite second moment, explaining why variance survives on its conventional domain. The theorem leaves open the corresponding questions for signed statistics and does not establish impossibility when infinite values are permitted.

*Question attributed to Fritz, Mu and Tamuz, Monotone Additive Statistics on Heavy-tailed Convolution Semigroups (2026), §7. Proof based on the FE-248 formulation.*

## Prior work

[Tobias Fritz, Xiaosheng Mu and Omer Tamuz](https://arxiv.org/pdf/1912.01733v6#page=18) proved a result under stochastic monotonicity and asked in Section 7 whether nonnegativity alone rules out nonzero additive statistics. The result here covers arbitrary distributions, including heavy tails. It leaves the signed-valued question open.

**Classical precedents.** [Ruzsa and Székely (1983)](https://doi.org/10.1007/BF01352002) studied convolution smoothing. Their [1985 paper, Sections 3–4](https://doi.org/10.1007/BF02451431) already gives the local cancellation and Fourier techniques that also provide a route to this conclusion. [Mattner (2004)](https://doi.org/10.1007/s00440-004-0354-y) ruled out nontrivial continuous homomorphisms. We present a formalized answer without a continuity assumption and make no claim that the smoothing method is new.

[Mark Whitmeyer](https://arxiv.org/abs/2608.10883) addressed the separate second question in Section 7, about convex order and distributions with finite second moment.
