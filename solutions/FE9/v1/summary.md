# Network common learning: A combinatorial characterization

**Scope of this result** · [October revision](https://jake-zhang.com/papers/glocal.pdf#page=13)

The October revision gives a characterization for bounded-degree trees without leaves. It also considers more general signals. The result here concerns the July symmetric binary model only.

### Setting and economic problem

Consider a countably infinite, connected, locally finite, undirected simple graph $G=(V,E)$. Each individual occupies a vertex and receives a private binary signal about an equally likely fundamental $\theta\in\{H,L\}$. Signals are conditionally independent and correct with probability $p>1/2$. At radius $r$, individual $x$ observes all labeled signals in the ball $B_r(x)$.

Individual Bayesian learning follows as neighborhoods expand. Coordination requires something stronger. Individuals must become confident that their neighbors know the fundamental, that their neighbors possess corresponding confidence in their own neighbors, and so on through arbitrarily many orders of belief.

Write $b=1-p$, and represent an observation by its set $S$ of low signals. For imperfect signals, the posterior probability of $H$ is

$$
\pi_x(S)=
\frac{(p/b)^{|B_r(x)|-2|S|}}
{1+(p/b)^{|B_r(x)|-2|S|}}.
$$

Let $F_x^0$ hold universally. Recursively, $F_x^{n+1}$ holds when the conditional probability of $H$ jointly with every neighbor satisfying $F_y^n$ is at least $q$. Define $C_{r,q,x}=\bigcap_n F_x^n$. **Network common learning** requires

$$
\Pr_H(C_{r,q,x})\longrightarrow1
\quad\text{for every }x\in V,\ q\in(0,1).
$$

### The exact result

Fix any origin $o$. For every $1/2<p<1$, network common learning holds if and only if

$$
\boxed{
\forall K\in\mathbb N_{>0},\ \exists R,\ \forall r\ge R,
\qquad \Gamma(G,o,r,K)\ge1-p.
}
$$

The invariant $\Gamma$ depends exclusively on graph geometry and finite subset counts. Perfect signals guarantee network common learning on every graph in the class.

### Constructing the invariant

The central difficulty is that neighboring observations overlap. A single realization of the additional shell $A_r(x)=B_{r+1}(x)\setminus B_r(x)$ determines all neighbors’ observations simultaneously.

Represent higher-order failures by finite rooted trees whose branches follow graph walks. Each node at $x$ carries a demand $D_x\subseteq B_r(x)$, identifying low signals sufficient to propagate failure.

A leaf carries any demand of size

$$
d_K(x)=\max\left\{0,\left\lceil
\frac{|B_r(x)|-K}{2}\right\rceil\right\}.
$$

An internal node with child pairs $(y,D_y)$ retains

$$
D_x=B_r(x)\cap\bigcup_yD_y.
$$

Its shell requirement accepts subsets $R\subseteq A_r(x)$ completing at least one child demand, meaning $D_y\setminus B_r(x)\subseteq R$ for some child. At the origin, a final requirement accepts observations containing any demand from a finite collection of rooted trees.

For each requirement $P$ on a set $A$ of size $m$, define

$$
\lambda(P,j)=
\frac{\#\{S\subseteq A:|S|=j,\ P(S)\}}
{\binom mj}.
$$

A layer qualifies when $\lambda(P,j)\ge1/K$. Its score is $(j-K\sqrt m)/m$. The invariant $\Gamma$ is the infimum, over finite constructions, of the maximum qualifying score needed across all requirements, choosing each requirement’s lowest qualifying score.

### Why the characterization works

Posterior odds imply that an observation contains a leaf demand exactly when its posterior is at most

$$
h_K=\frac{(p/b)^K}{1+(p/b)^K}\longrightarrow1.
$$

Higher-order failures propagate through the tree whenever the shell completes a child demand with sufficiently large probability.

The decisive step converts probabilities into counts. For increasing requirements and $X\sim\mathrm{Binomial}(m,b)$,

$$
\mu_b(P)=\mathbb E[\lambda(P,X)],
$$

where $\mu_b$ denotes independent inclusion with probability $b$. Layer fractions increase with cardinality. If no qualifying layer satisfies $j<bm+K\sqrt m$, Chebyshev’s inequality gives

$$
\mu_b(P)\le K^{-1}+(4K^2)^{-1}.
$$

Conversely, shifting inclusion probability to $\min\{1,b+(K+1)/\sqrt m\}$ and applying a second-moment likelihood-ratio bound yields

$$
\mu_b(P)\ge
\frac{e^{-(K+1)^2/[b(1-b)]}}{4K^2}
$$

whenever such a layer exists. Both estimates are uniform in set size and tree depth.

Consequently, persistent learning failure generates finite obstructions for one fixed $K$, while recurring obstructions prevent learning at a fixed threshold. Finiteness makes obstruction existence equivalent to $\Gamma<b$, establishing the exact weak boundary inequality.

### Scope and implications

Connectivity makes testing one origin sufficient. The criterion accommodates arbitrary variation in finite degrees and requires no uniform growth assumption. Since $\Gamma$ is precision-independent, learning persists at every higher precision. The characterization is exact for the stated signal model, although unrestricted tree depth leaves efficient computation unresolved.
