# Zhu’s two-arc posterior law is coherent and nonextreme

## Setting and result

Two Bayesian decision makers share a common prior over an uncertain economic environment. Each observes different information and reports a posterior probability, $X$ or $Y$, of the same event $A$. An econometrician observes only the joint distribution of these reports.

A joint law is **coherent** if some common-prior model generates it. It is **extreme** if it cannot be expressed as a nontrivial convex combination of distinct coherent laws.

Consider the distribution introduced by Theodore Zhu (2022). On $I=[0,1]$, define
$$
U(x)=\sqrt{1-x^2},\qquad R(x)=1-x,\qquad L=R\circ U\circ R.
$$
Draw $X$ uniformly on $I$, then draw
$$
Y=\begin{cases}
U(X)&\text{with probability }X,\\
L(X)&\text{with probability }1-X.
\end{cases}
$$
The resulting law $\mu$ is supported on two circular arcs.

**Theorem.** The law $\mu$ is coherent and nonextreme. There exist distinct coherent laws $\nu,\rho$ and $0<t<1$ such that
$$
\boxed{\mu=t\nu+(1-t)\rho.}
$$
Both components preserve the original success prior of $1/2$.

## Establishing coherence

Interpret the upper branch as success and the lower branch as failure. Their respective probability masses are
$$
\alpha(dx)=x\,dx,\qquad \beta(dx)=(1-x)\,dx.
$$
Since $\alpha+\beta=dx$, the first report is uniform and satisfies $P(A\mid X)=X$.

For the second report, the crucial identities are
$$
U_\#\alpha=\alpha,\qquad L_\#\beta=\beta,
$$
where $\#$ denotes pushforward. Indeed, $U$ is a decreasing involution, so for $s\in I$,
$$
(U_\#\alpha)([0,s])
=\int_{U(s)}^1x\,dx
=\frac{1-U(s)^2}{2}
=\frac{s^2}{2}.
$$
This equals $\alpha([0,s])$. Reflection exchanges $\alpha$ and $\beta$, giving the second identity through $L=RUR$.

Consequently, $Y$ is also uniform, with success mass $y\,dy$. Thus $P(A\mid Y)=Y$, establishing coherence.

## The crux of nonextremality

The geometry of the arcs generates a nontrivial binary event that either agent can recover from their own posterior. Conditioning on this shared information preserves both agents’ calibration.

To construct the event, let
$$
B=(3/5,4/5),\qquad T=R\circ U,
$$
and define
$$
E=\bigcup_{n\geq0}T^{-n}(B),\qquad S=E\cup R(E).
$$
Here $E$ contains points whose forward iterates eventually enter $B$. Continuity makes $S$ Borel measurable.

The map $U$ exchanges the endpoints of $B$, so $U(B)=B$. Moreover,
$$
x\in E\iff x\in B\ \text{or}\ Tx\in E,
\qquad T(Ux)=Rx.
$$
Combining these identities gives
$$
\begin{aligned}
Ux\in S
&\iff x\in B\ \text{or}\ Rx\in E\ \text{or}\ Tx\in E\\
&\iff x\in S.
\end{aligned}
$$
Since $S$ is reflection-invariant, it is also invariant under $L=RUR$. Hence
$$
\mathbf1_S(X)=\mathbf1_S(Y).
$$

The event has strictly intermediate probability. It contains $B$, while $T(x)\leq x$ implies $E\subseteq(3/5,1]$. Consequently, $S$ excludes $(1/2,3/5)$.

## Decomposition and scope

Let $K=\{X\in S\}=\{Y\in S\}$ and $t=P(K)$. Define
$$
\nu=\mathcal L((X,Y)\mid K),\qquad
\rho=\mathcal L((X,Y)\mid K^c).
$$
Both laws remain coherent. Indeed, if $Z=P(A\mid\mathcal J)$ and $K\in\mathcal J$, then for every $D\in\mathcal J$,
$$
\int_D Z\,dP_K
=\frac{\int_{D\cap K}Z\,dP}{P(K)}
=P_K(D\cap A).
$$
Apply this identity separately to each agent and each conditioning event.

The components are mutually singular, and total probability yields the claimed mixture. Furthermore, reflection invariance gives
$$
\int_F x\,dx=\frac{\lambda(F)}2,
\qquad F\in\{S,S^c\},
$$
so both conditional success probabilities remain $1/2$.

**The economic implication is that distinct populations can exhibit different distributions of posterior beliefs while sharing the same underlying success rate.** Nonextremality therefore holds even with the prior fixed. The decomposition changes the marginal distributions of reports, leaving extremality under separately imposed uniform-marginal constraints unresolved.

*Source: Theodore Zhu, [Some Problems on the Convex Geometry of Probability Measures](https://escholarship.org/uc/item/8001f519), UC Berkeley, 2022, §3.7, pp. 64–65.*

## Prior work

[Theodore Zhu, §3.7](https://escholarship.org/uc/item/8001f519) established coherence and uniform marginals, and suggested a decomposition along zigzag orbits. The arc construction draws on [Dubins and Pitman, Lemma 2](https://doi.org/10.1007/BF00538887). Zhu proved extremality with fixed uniform marginals using a theorem of [Seethoff and Shiflett](https://doi.org/10.1007/BF00533599).

[Cichomski and Osękowski, Theorem 1.8](https://doi.org/10.1017/jpr.2024.1) characterized extremality through uniqueness and minimality. Their [work on atomless laws](https://doi.org/10.1007/s10959-024-01370-0) relates invariant sets to minimality. Here the specific step is constructing a nontrivial invariant set for Zhu’s two arcs and conditioning on it and its complement. The two resulting laws retain the original prior.
