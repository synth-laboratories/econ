# Zhu’s two-arc posterior law is coherent and nonextreme

*Lean checked · Human review pending*

## 1. The economic question

Consider two Bayesian decision makers who share a prior probability over an uncertain economic environment. Both are interested in the occurrence of the same event $A$, such as the success of an investment, but each observes different information. Their posterior probabilities of success are random variables $X$ and $Y$.

An econometrician observes the joint distribution of these posterior beliefs, without observing the underlying state space or the information available to either decision maker. Which joint distributions are consistent with such a Bayesian model? Among those that are consistent, which are extreme points of the resulting convex set?

The particular distribution considered here comes from Theodore Zhu’s *Some Problems on the Convex Geometry of Probability Measures* (UC Berkeley dissertation, 2022), §3.7, pp. 64–65, equations (3.137)–(3.145), and the question preceding Figure 3.4.

Define three maps on the unit interval $I=[0,1]$ by
$$
U(x)=\sqrt{1-x^2},\qquad R(x)=1-x,
\qquad L(x)=1-\sqrt{1-(1-x)^2}.
$$
In particular,
$$
L=R\circ U\circ R.
$$

Draw $X$ uniformly on $I$. Conditional on $X=x$, draw $Y$ according to
$$
Y=
\begin{cases}
U(x),&\text{with probability }x,\\
L(x),&\text{with probability }1-x.
\end{cases}
$$
Write $\mu$ for the resulting joint law of $(X,Y)$.

The support consists of two circular arcs connecting $(0,1)$ and $(1,0)$. The upper arc lies on the circle centered at the origin, while the lower arc lies on the circle centered at $(1,1)$.

**Theorem.** The law $\mu$ is coherent and is not an extreme point of the convex set of all coherent posterior laws. Indeed, there exist distinct coherent laws $\nu,\rho$ and a weight $t\in(0,1)$ such that
$$
\boxed{\mu=t\nu+(1-t)\rho.}
$$
The two components can be realized with the same prior probability of success, $1/2$, as the original law.

The central observation is that the geometry of the two arcs generates a nontrivial binary piece of information recoverable from either posterior separately. Conditioning on its realization produces the desired decomposition.

The formal conclusion is `Zhu.resolution`. The stronger assertion concerning the priors is established separately by `Zhu.split_priors`.

## 2. Coherence and extremality

Let $(\Omega,\mathcal F,P)$ be a probability space, let $A\in\mathcal F$ be the event of interest, and let $\mathcal G,\mathcal H\subseteq\mathcal F$ represent the two decision makers’ information.

A probability law $\gamma$ on $I^2$ is **coherent** if there exist such primitives for which
$$
X=E_P[\mathbf 1_A\mid\mathcal G],
\qquad
Y=E_P[\mathbf 1_A\mid\mathcal H]
$$
and
$$
\mathcal L_P(X,Y)=\gamma.
$$

Let $\mathcal C$ denote the collection of all coherent laws. The witnessing probability space, event, information fields, and prior probability may vary across members of $\mathcal C$. Neither agent’s information must contain the other’s.

Every coherent law satisfies the familiar Bayes-plausibility restriction
$$
E_P[X]=E_P[Y]=P(A).
$$
The full conditional-expectation identities impose additional restrictions. In particular, each agent’s forecast must be calibrated on every event in that agent’s information field.

For an information field $\mathcal J$, a $\mathcal J$-measurable, almost surely unit-valued report $Z$ is a posterior precisely when
$$
\int_D Z\,dP=P(D\cap A)
\qquad\text{for every }D\in\mathcal J.
\tag{1}
$$

This characterization will be used throughout the proof.

The set $\mathcal C$ is convex. Given two witnessing models, one can draw a model index according to a mixing probability, disclose that index to both agents, and then run the selected model. Each agent retains the posterior prescribed by that model. The unconditional distribution of the two reports is the corresponding mixture.

A law $\gamma\in\mathcal C$ is **extreme** if every representation
$$
\gamma=t\nu+(1-t)\rho,
\qquad
\nu,\rho\in\mathcal C,\quad 0<t<1,
$$
implies $\nu=\rho=\gamma$.

Economically, extremality rules out an interpretation of the observed distribution as a nondegenerate mixture of distinct coherent distributions of beliefs.

The Lean declarations `IsPosterior`, `Realizes`, and `Coherent` formalize the underlying Bayesian model. The declarations `mixture` and `Extreme` implement the convex-geometric definition. Measures are represented on $\mathbb R^2$, with `Coherent.unit_square` establishing that coherent laws assign zero mass outside $I^2$.

## 3. Constructing a coherent model

The first task is to verify that the sampling rule itself admits a common-prior interpretation.

Let $\lambda$ denote Lebesgue probability measure on $I$. Introduce two finite measures
$$
\alpha(B)=\int_B x\,dx,
\qquad
\beta(B)=\int_B(1-x)\,dx
$$
for Borel subsets $B\subseteq I$.

Their sum is the uniform distribution,
$$
\alpha+\beta=\lambda,
\tag{2}
$$
and each has total mass $1/2$.

Take the state space to be
$$
\Omega=I\times\{0,1\}.
$$
Define the probability measure $P$ through
$$
P(B\times\{1\})=\alpha(B),
\qquad
P(B\times\{0\})=\beta(B).
$$

The second coordinate records whether the underlying event occurs. Specifically, let
$$
A=I\times\{1\}.
$$

Define the reports by
$$
X(x,b)=x,
\qquad
Y(x,b)=
\begin{cases}
U(x),&b=1,\\
L(x),&b=0.
\end{cases}
$$
Give the first agent information $\mathcal G=\sigma(X)$ and the second agent information $\mathcal H=\sigma(Y)$.

For every Borel test set $D\subseteq I^2$, this construction gives
$$
\begin{aligned}
P((X,Y)\in D)
={}&\int_0^1\mathbf 1_D(x,U(x))x\,dx\\
&+\int_0^1\mathbf 1_D(x,L(x))(1-x)\,dx.
\end{aligned}
\tag{3}
$$
This is precisely the specified sampling law.

In the supplied development, the measures are `uniform`, `hitMass`, and `missMass`. The state-space construction appears in `tag`, `success`, `sample`, `firstReport`, and `secondReport`. Equation (3) is `target_apply`, and the resulting joint law is `target`.

### The first agent

For every Borel $B\subseteq I$,
$$
P(X\in B)=\alpha(B)+\beta(B)=\lambda(B)
$$
and
$$
P(A\cap\{X\in B\})=\alpha(B)
=\int_B x\,d\lambda(x).
$$

Consequently,
$$
P(A\cap\{X\in B\})
=\int_{\{X\in B\}}X\,dP.
$$
Every event in $\sigma(X)$ is the inverse image of a Borel set under $X$. Equation (1) therefore proves
$$
X=P(A\mid\sigma(X))
\quad P\text{-almost surely}.
$$

This argument corresponds to `first_law`, `first_success_law`, and `first_posterior`.

### A useful calibration criterion

The same reasoning applies to any measurable report $Z$ satisfying
$$
\mathcal L_P(Z)=\lambda,
\qquad
P(A\cap\{Z\in B\})=\alpha(B)
$$
for every Borel $B$.

The first identity supplies the distribution of reports. The second supplies the distribution of reports weighted by the occurrence of success. Together they establish calibration on $\sigma(Z)$.

This is the content of `posterior_of_maps`. It reduces the remaining coherence argument to two measure-preservation identities for the arcs.

## 4. Why the second report is calibrated

For a measurable map $f$ and measure $\eta$, write $f_\#\eta$ for the pushforward measure,
$$
(f_\#\eta)(B)=\eta(f^{-1}(B)).
$$

We will prove
$$
U_\#\alpha=\alpha,
\qquad
L_\#\beta=\beta.
\tag{4}
$$

The distinction between the two weighted measures is essential. The upper branch must transport the success mass correctly, and the lower branch must transport the failure mass correctly.

### Invariance of the success measure

The upper map is decreasing on $I$, takes values in $I$, and satisfies
$$
U(U(x))=x.
$$
Accordingly, for $s\in I$,
$$
U(x)\le s
\quad\Longleftrightarrow\quad
x\ge U(s).
$$

It follows that
$$
\begin{aligned}
(U_\#\alpha)([0,s])
&=\int_{U(s)}^1x\,dx\\
&=\frac{1-U(s)^2}{2}\\
&=\frac{s^2}{2}\\
&=\alpha([0,s]).
\end{aligned}
$$

Both measures are finite and supported on $I$. Equality on these initial intervals determines the measures on all Borel sets. Thus
$$
U_\#\alpha=\alpha.
$$

The formal development proves the involution and order properties in `upper_upper`, `upper_anti`, and `upper_le_iff`. The interval calculation is established through `reflect_interval`, `twice_hit_interval`, and `hit_interval_upper`, culminating in `upper_invariant`.

### Invariance of the failure measure

Reflection preserves the uniform distribution and exchanges the success and failure measures. Indeed,
$$
(R_\#\alpha)(B)
=\int_0^1\mathbf 1_B(1-x)x\,dx
=\int_B(1-y)\,dy
=\beta(B).
$$
Since reflection is an involution, $R_\#\beta=\alpha$ as well.

Using $L=R\circ U\circ R$, we obtain
$$
\begin{aligned}
L_\#\beta
&=R_\#U_\#R_\#\beta\\
&=R_\#U_\#\alpha\\
&=R_\#\alpha\\
&=\beta.
\end{aligned}
$$

These identities are formalized by `uniform_reflected`, `reflected_hit`, and `lower_invariant`.

### Completing coherence

For every Borel $B\subseteq I$, equation (4) gives
$$
\begin{aligned}
P(Y\in B)
&=(U_\#\alpha)(B)+(L_\#\beta)(B)\\
&=\alpha(B)+\beta(B)\\
&=\lambda(B).
\end{aligned}
$$

Moreover,
$$
P(A\cap\{Y\in B\})
=(U_\#\alpha)(B)
=\alpha(B).
$$

The calibration criterion now yields
$$
Y=P(A\mid\sigma(Y))
\quad P\text{-almost surely}.
$$

Both reports are therefore posteriors of the same event under the same probability measure. Their joint law is $\mu$, establishing
$$
\boxed{\mu\in\mathcal C.}
$$

The relevant closing declarations are `second_posterior_of_invariance`, `second_posterior`, `coherent_of_posteriors`, and `target_coherent`.

## 5. The key to nonextremality

Suppose there is a Borel set $S\subseteq I$ satisfying
$$
0<\lambda(S)<1
\tag{5}
$$
and
$$
\mathbf 1_S(X)=\mathbf 1_S(Y)
\quad P\text{-almost surely}.
\tag{6}
$$

Each agent can then determine the realization of the same binary random variable from that agent’s own posterior.

This observation has an immediate economic implication. Selecting observations according to this binary variable preserves the information needed for each agent’s calibration. The two resulting populations can therefore support coherent posterior laws separately.

The mathematical challenge is to produce such an $S$ for Zhu’s particular distribution.

Because the support follows the two graphs, it suffices to construct a set satisfying
$$
x\in S
\quad\Longleftrightarrow\quad U(x)\in S
\quad\Longleftrightarrow\quad L(x)\in S
\tag{7}
$$
for every $x\in I$.

In other words, membership must survive movement along either arc.

## 6. Constructing the common event

Begin with the open interval
$$
B=\left(\frac35,\frac45\right).
$$

The endpoints are chosen because
$$
U\left(\frac35\right)=\frac45,
\qquad
U\left(\frac45\right)=\frac35.
$$
Since $U$ is decreasing and involutive,
$$
U(B)=B.
\tag{8}
$$

Equivalently, the interval can be written
$$
B=\left\{x\in I:x>\frac35,\ U(x)>\frac35\right\}.
$$
This symmetric description makes its invariance transparent.

Next define
$$
T=R\circ U,
\qquad
T(x)=1-\sqrt{1-x^2}.
$$
Let
$$
E=\bigcup_{n=0}^{\infty}T^{-n}(B),
\qquad
S=E\cup R(E).
\tag{9}
$$
Here $T^{-n}(B)$ denotes the inverse image of $B$ under the $n$-fold iterate of $T$. Thus $E$ consists of points whose forward iterates eventually enter $B$.

The set $S$ also includes the reflections of all such points.

These constructions correspond respectively to `band`, `stepDown`, `reaches`, and `commonSet`.

### Measurability

The map $T$ is continuous, so each iterate is continuous. Since $B$ is open, $E$ is a countable union of open sets. Reflection preserves openness, giving the measurability of $S$.

The formal declarations are `isOpen_band`, `isOpen_reaches`, and `isOpen_commonSet`.

### Invariance under both arcs

By construction,
$$
Rx\in S\quad\Longleftrightarrow\quad x\in S.
\tag{10}
$$

Two additional identities drive the argument. First, the definition of eventual entry gives
$$
x\in E
\quad\Longleftrightarrow\quad
x\in B\ \text{or}\ Tx\in E.
\tag{11}
$$
Second, the involution property of $U$ gives
$$
T(Ux)=R(U(Ux))=Rx.
\tag{12}
$$

Combining these identities,
$$
\begin{aligned}
Ux\in S
&\Longleftrightarrow Ux\in E\ \text{or}\ R(Ux)\in E\\
&\Longleftrightarrow Ux\in B\ \text{or}\ T(Ux)\in E
                         \ \text{or}\ Tx\in E\\
&\Longleftrightarrow x\in B\ \text{or}\ Rx\in E
                         \ \text{or}\ Tx\in E\\
&\Longleftrightarrow x\in E\ \text{or}\ Rx\in E\\
&\Longleftrightarrow x\in S.
\end{aligned}
\tag{13}
$$

Since $L=RUR$, invariance under $R$ and $U$ immediately implies invariance under $L$:
$$
Lx\in S
\Longleftrightarrow U(Rx)\in S
\Longleftrightarrow Rx\in S
\Longleftrightarrow x\in S.
$$

This proves (7). Under the sampling model, $Y$ always follows one of the two arcs, so (6) follows.

The corresponding formal chain is `upper_band`, `reaches_iff`, `reflect_common`, `upper_common`, `lower_common`, and `common_event_ae`.

### Positive probability on both sides

An invariant set would be useless for the decomposition if it were null or had full measure. Both possibilities can be excluded directly.

First, $B\subseteq E\subseteq S$, because zero iterations are permitted. Hence
$$
\lambda(S)\ge\frac15.
\tag{14}
$$

For the complementary bound, observe that
$$
T(x)\le x\qquad(x\in I).
\tag{15}
$$
Indeed, both sides of
$$
\sqrt{1-x^2}\ge1-x
$$
are nonnegative, and squaring reduces the inequality to
$$
2x(1-x)\ge0.
$$

Every forward orbit of $T$ is consequently weakly decreasing. If an iterate enters $B$, the starting point must exceed $3/5$. Therefore
$$
E\subseteq(3/5,1].
$$

For any $x\in(1/2,3/5)$, both $x$ and $1-x$ are at most $3/5$. Neither belongs to $E$, so
$$
\left(\frac12,\frac35\right)\subseteq S^c.
$$
It follows that
$$
\lambda(S^c)\ge\frac1{10}>0.
\tag{16}
$$

Together, (14) and (16) establish the strictly interior mixing weight required in (5).

These steps are formalized by `stepDown_le`, `reaches_gt`, `commonSet_contains`, `commonSet_gap`, and `common_mass_positive`.

### Example

Take a first report of $x=0.7$. Since $0.7\in B$, the common binary variable equals one. The second agent may observe either
$$
U(0.7)=\frac{\sqrt{51}}{10}\approx0.7141
$$
or
$$
L(0.7)=1-\frac{\sqrt{91}}{10}\approx0.0461.
$$

The first value lies in $B$. For the second value, its reflection satisfies
$$
T\left(\frac{\sqrt{91}}{10}\right)=0.7\in B.
$$
Hence the lower report also belongs to $S$.

By contrast, a first report of $0.55$ lies in the established gap, so both possible second reports belong to $S^c$.

The example illustrates how agents with substantially different numerical beliefs can nevertheless recognize the same binary event. The general conclusion follows from the exact invariance argument.

## 7. Conditioning preserves coherence

It remains to establish rigorously that the common event generates coherent components.

Suppose $Z=P(A\mid\mathcal J)$, and let $K\in\mathcal J$ have positive probability. Define the conditional probability measure
$$
P_K(D)=\frac{P(D\cap K)}{P(K)}.
$$

For every $D\in\mathcal J$,
$$
\begin{aligned}
\int_D Z\,dP_K
&=\frac1{P(K)}\int_{D\cap K}Z\,dP\\
&=\frac{P(D\cap K\cap A)}{P(K)}\\
&=P_K(D\cap A).
\end{aligned}
$$
The middle equality uses $D\cap K\in\mathcal J$.

The report remains measurable and almost surely bounded under $P_K$. Thus
$$
Z=P_K(A\mid\mathcal J).
\tag{17}
$$

This is the conditioning principle formalized by `IsPosterior.condition`, with normalized restriction defined by `conditioned` and its probability property established in `conditioned_probability`.

Apply the principle to
$$
K_X=\{X\in S\},
\qquad
K_Y=\{Y\in S\}.
$$

The first event belongs to $\sigma(X)$, and the second belongs to $\sigma(Y)$. Equation (6) gives
$$
P(K_X\triangle K_Y)=0.
$$

Consequently,
$$
P_{K_X}=P_{K_Y}.
$$
This equality of conditional measures is important because membership of $K_X$ in the second agent’s information field need not hold literally. Each agent can use the event measurable in that agent’s own information field, and the resulting conditional models coincide.

Under this common conditional probability measure, both original reports remain posteriors of $A$. Applying the same argument to the complements establishes the corresponding conclusion for the other component.

The formal treatment of almost-sure equality appears in `conditioned_congr`. The construction and coherence of the component laws are `component` and `component_coherent`.

## 8. The explicit decomposition

Let
$$
t=\lambda(S),
\qquad
D_S=\{(x,y)\in I^2:x\in S\}.
$$

Define two probability laws on $I^2$ by
$$
\nu(D)=\frac{\mu(D\cap D_S)}{t},
\qquad
\rho(D)=\frac{\mu(D\cap D_S^c)}{1-t}.
\tag{18}
$$

These are the joint distributions of the posterior reports under the two conditional models constructed above. In particular,
$$
\nu,\rho\in\mathcal C.
$$

For every Borel set $D$,
$$
\begin{aligned}
t\nu(D)+(1-t)\rho(D)
&=\mu(D\cap D_S)+\mu(D\cap D_S^c)\\
&=\mu(D).
\end{aligned}
$$
Hence
$$
\mu=t\nu+(1-t)\rho.
$$

Furthermore,
$$
\nu(D_S)=1,\qquad \rho(D_S)=0,
$$
whereas $\mu(D_S)=t\in(0,1)$.

The components are therefore distinct from each other and from the target. Indeed, they are mutually singular.

The mixture formula is established by `target_first`, `component_apply`, `uniform_split`, and `target_split`. The declaration `separated_components` assembles the coherent witnesses, the strict inequalities on the weight, the mixture identity, and the separating Borel event.

A single such decomposition contradicts the universal condition defining extremality. Together with the independent coherence argument, this proves
$$
\boxed{\mu\in\mathcal C
\quad\text{and}\quad
\mu\notin\operatorname{ext}(\mathcal C).}
$$

This is precisely `Zhu.resolution`.

## 9. The decomposition preserves the prior

The pilot permits different priors across components. The constructed decomposition satisfies a stronger restriction.

For any reflection-invariant Borel set $F\subseteq I$, the identity $R_\#\alpha=\beta$ implies
$$
\alpha(F)=\beta(F).
$$
Together with (2), this gives
$$
\alpha(F)=\frac{\lambda(F)}2.
$$

Whenever $\lambda(F)>0$,
$$
P(A\mid X\in F)
=\frac{\alpha(F)}{\lambda(F)}
=\frac12.
$$

Both $S$ and $S^c$ are reflection-invariant. Hence
$$
P(A)
=P(A\mid X\in S)
=P(A\mid X\notin S)
=\frac12.
$$

Economically, the common binary variable distinguishes populations with different distributions of beliefs while leaving the unconditional incidence of success unchanged. The decomposition therefore remains valid in the convex subset of coherent laws with prior $1/2$.

The corresponding declarations are `hit_of_reflection`, `conditioned_prior`, and `split_priors`.

## 10. Scope, attribution, and limitations

The consequential distinction in the working formulation concerns marginal restrictions. The uniform first marginal specifies the target law. The proof also establishes that its second marginal is uniform.

The component laws have different marginals. For instance, their first marginals are
$$
\nu_X(B)=\frac{\lambda(B\cap S)}{\lambda(S)},
\qquad
\rho_X(B)=\frac{\lambda(B\cap S^c)}{\lambda(S^c)}.
$$

This variation is admissible in the stated problem. Zhu already proved extremality when both marginals must remain uniform. The decomposition here changes those marginals and therefore applies to the larger class of coherent laws.

The use of real-plane measures in the formalization creates no substantive support issue. Likewise, for ordinary mathematical purposes, a witnessing model can be reduced to the canonical distribution of $(X,Y,\mathbf1_A)$, with information generated separately by each report. Calibration survives this reduction by the conditional-expectation identity. The explicit witnesses here already live on a particularly simple state space.

The argument is constructive and analytic. It requires no simulation, numerical search, or approximation to establish nonextremality. It does not characterize all decompositions of the two-arc law or establish a general necessary-and-sufficient criterion for extremality.

**Attribution.** The motivating distribution and question are attributed to Theodore Zhu, *Some Problems on the Convex Geometry of Probability Measures*, University of California, Berkeley, 2022, §3.7, pp. 64–65, equations (3.137)–(3.145), and the question preceding Figure 3.4. [Dissertation](https://escholarship.org/uc/item/8001f519).

### Prior work and verification

[Theodore Zhu, §3.7](https://escholarship.org/uc/item/8001f519) established coherence and uniform marginals, and suggested a decomposition along zigzag orbits. The arc construction draws on [Dubins and Pitman, Lemma 2](https://doi.org/10.1007/BF00538887). Zhu proved extremality with fixed uniform marginals using a theorem of [Seethoff and Shiflett](https://doi.org/10.1007/BF00533599).

[Cichomski and Osękowski, Theorem 1.8](https://doi.org/10.1017/jpr.2024.1) characterized extremality through uniqueness and minimality. Their [work on atomless laws](https://doi.org/10.1007/s10959-024-01370-0) relates invariant sets to minimality. Here the specific step is constructing a nontrivial invariant set for Zhu’s two arcs and conditioning on it and its complement. The two resulting laws retain the original prior.

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for Zhu.resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.
