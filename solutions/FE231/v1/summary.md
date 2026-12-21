# FE-231 · Risk after assortative matching under uncertainty

**Historical conjecture · Published result under stronger assumptions** · [Chade and Eeckhout · Proposition 4](https://doi.org/10.1016/j.jet.2026.106146) · 19 February 2026

Chade and Eeckhout’s 2026 article omits the earlier conjecture and proves a conditional risk ranking under stronger shape restrictions. This counterexample addresses only the historical conjecture under the weaker increase-in-risk assumption. The published theorem stands.

### A counterexample to the binary-type conditional risk conjecture

*Based on the conjecture preceding Proposition 2 in Hector Chade and Jan Eeckhout’s [Stochastic Sorting](https://www.janeeckhout.com/wp-content/uploads/SS.pdf#page=12).*

**Setting and conjecture.** Two populations match before their payoff-relevant characteristics are realized. Each individual has an ex-ante type $L$ or $H$, with common low-type share $p=1-\gamma\in(0,1)$. Conditional on matched types, realizations are independent and supported on $[0,1]$.

The low type faces greater risk. Writing $A_P(t)=\int_0^t F_P(v)\,dv$, the increase-in-risk order is

$$
P_L\succeq_R P_H
\iff
\mathbb E_L[Z]=\mathbb E_H[Z]
\quad\text{and}\quad A_L(t)\ge A_H(t)\ \forall t.
$$

Let $K_z$ denote the partner’s conditional distribution given realization $z$. The conjecture proposes cutoffs $0<a<b<1$ separating tails $T=(0,a)\cup(b,1)$ from middle $M=(a,b)$. For almost every $(s,m)\in T\times M$, positive assortative matching (PAM) should imply $K_s\succeq_R K_m$, while negative assortative matching (NAM) should imply the reverse.

**Exact result.** A single pair of strictly positive, strictly concave polynomial densities, used in both populations, defeats this conjecture for every interior type share, both matching rules and both conditioning directions. The primitive risk inequality is strict at every interior threshold, and the primitive CDFs cross exactly once, at $1/2$. Every admissible cutoff pair and every conditional version admits positive-probability violations.

### The crux and Bayesian reduction

Risk ordering constrains accumulated probability mass. Inference about type depends on pointwise relative densities.

Let $l,h$ denote the type densities and $c$ the probability of matching two low types. Matching equal or opposite uniform ranks gives

$$
c_{\rm PAM}=p,\qquad c_{\rm NAM}=\max\{2p-1,0\}.
$$

With $d(z)=pl(z)+(1-p)h(z)$, Bayes’ rule gives the posterior probability of a low-type partner,

$$
q(z)=\frac{cl(z)+(p-c)h(z)}{d(z)}.
$$

Since $K_z=q(z)P_L+(1-q(z))P_H$,

$$
A_{K_z}=A_H+q(z)(A_L-A_H).
$$

Conditional risk therefore increases with $q$. Subtracting posteriors yields

$$
q(s)-q(m)=
\frac{(c-p^2)h(s)h(m)}{d(s)d(m)}
[R(s)-R(m)],\qquad R=\frac lh.
$$

The coefficient $c-p^2$ is positive under PAM and negative under NAM. This sign reversal exactly offsets the conjecture’s reversed comparison. Both rules consequently require

$$
\boxed{R(m)\le R(s).}
$$

### Constructing the counterexample

Set $u=z(1-z)$, $v=u(1-2z)$, and define

$$
B=v^3(1-81v^2),\qquad
h=\frac56+u,\qquad l=h+\varepsilon B'.
$$

Choose a fixed sufficiently small $\varepsilon>0$. Polynomial boundedness and $h''=-2$ ensure positivity and strict concavity. Since $B(0)=B(1)=0$, both densities integrate to one. Symmetry gives both mean $1/2$.

The CDF difference is $\varepsilon B$. Because $v^2\le1/108$, its sign is positive below $1/2$ and negative above. Antisymmetry makes its total integral zero. Hence

$$
A_L(t)-A_H(t)=\varepsilon\int_0^t B(z)\,dz>0
\quad(0<t<1).
$$

Yet differentiation gives

$$
B'=3v^2(1-6u)(1-135v^2),
$$

implying $R(1-z)=R(z)$ and

$$
R(1/5)<R(0)=R(1/2)=1<R(1/4).
$$

### Why every partition fails

Suppose likelihood-ratio separation holds on the closed regions. If the middle contains $1/2$, comparison with $1/5$ forces $a<1/5$. Then $1/4$ belongs to the middle, contradicting comparison with $0$.

Otherwise, reflection sends the middle into a tail. Separation and symmetry imply $R(x)\le R(1-y)=R(y)$ for every two middle points. Interchanging them forces constancy on an interval, impossible for this nonconstant ratio of polynomials.

Continuity extends each strict violation into an open rectangle of interior observations. Positive marginal density gives that rectangle positive product probability. Conditional versions agree almost everywhere, so changing versions cannot eliminate these violations.

**Scope.** The result refutes the pairwise conditional risk guarantee under the binary-type pilot formulation. It leaves comparisons of pooled tail and middle distributions open.
