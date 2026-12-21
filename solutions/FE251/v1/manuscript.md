# FE-251 · Can nonlinear aggregation outperform linear extremization?

*Mathematical exposition · FE251*

## 1. The economic question and the result

A decision maker must forecast a real-valued outcome using the forecasts of several informed experts. Each expert reports a Bayesian posterior mean. The decision maker knows the prior mean but does not know the joint distribution of the outcome and the experts’ signals.

The central economic difficulty is informational redundancy. When experts possess largely overlapping information, their average forecast may already incorporate nearly everything they collectively know. When they possess distinct information, averaging may substantially understate the implications of their combined evidence. An aggregator who knew the information structure could adjust for this distinction. A robust aggregator must choose a rule that performs well across all permitted information structures.

A particularly simple rule moves the average forecast away from the prior by a fixed multiplicative factor. Could a nonlinear rule improve the worst-case guarantee by responding to the realized configuration of forecasts, including their dispersion, agreement, or relative magnitudes?

The supplied argument gives a negative answer under the stated pilot formulation.

**Theorem.** For every $k\geq 3$, under the projective-substitutes condition specified below, the supremum of the greatest real guarantees of Borel-measurable aggregation rules equals the supremum of the greatest real guarantees of fixed linear extremization rules. Moreover, some fixed linear coefficient attains this common optimum. Every real rate uniformly guaranteed by any Borel-measurable aggregation rule is bounded above by this optimum.

The argument establishes a stronger comparison of attainable rates. For every positive integer $k$, every real performance rate attainable uniformly by a measurable rule is attainable uniformly by a fixed linear rule. Establishing that the common supremum is itself attainable requires an additional argument.

The distinction between uniform and distribution-specific performance is essential. Nonlinear aggregation can exploit features of particular information structures. The theorem concerns what an aggregator can guarantee without knowing which admissible information structure generated the reports.

## 2. Economic primitives and the robust objective

Fix a set $N=\{1,\ldots,k\}$ of experts, where $k>0$. An information structure consists of a probability space, a square-integrable real outcome $Y$, and signals $S_1,\ldots,S_k$. Write

$$
\mathcal F_A=\sigma(S_i:i\in A),\qquad
Y_A=\mathbb E[Y\mid\mathcal F_A],
\qquad
\mu=\mathbb E[Y].
$$

The empty coalition has trivial information, so $Y_\varnothing=\mu$. Expert $i$ reports

$$
x_i=Y_{\{i\}}.
$$

Signals may contain information beyond their associated reports. In particular, pooling the underlying signals can be more informative than pooling the reported posterior means.

The formalization represents each signal by its generated sub-$\sigma$-algebra. It specifies versions of the relevant conditional expectations through their $L^2$ projection characterization. A square-integrable variable $X$ is a conditional mean of $Y$ given $\mathcal F$ when it is $\mathcal F$-measurable and satisfies

$$
\mathbb E[(Y-X)H]=0
$$

for every square-integrable $\mathcal F$-measurable variable $H$.

For coalitions $A,B\subseteq N$, define

$$
D(A,B)=
\mathbb E\!\left[
\left(Y_B-\mathbb E[Y_B\mid\mathcal F_A]\right)^2
\right].
$$

This quantity measures the remaining uncertainty of coalition $A$ about the forecast of coalition $B$.

An information structure is **admissible** if

$$
D(A,B)\geq D(A\cup\{i\},B\cup\{i\})
\tag{1}
$$

for every $A,B\subseteq N$ and every $i\in N$.

Thus, giving both coalitions access to the same additional signal weakly reduces the first coalition’s expected squared error in predicting the second coalition’s forecast. The condition covers overlapping and incomparable coalitions, as well as cases in which the additional expert already belongs to either coalition.

The decision maker observes exactly $(\mu,x_1,\ldots,x_k)$. A deterministic aggregation rule is a Borel-measurable function

$$
g:\mathbb R^{k+1}\longrightarrow\mathbb R.
$$

Its estimate is $X_g=g(\mu,x_1,\ldots,x_k)$. Expert identities remain observable, so asymmetric rules are permitted.

Under quadratic loss, define the value of a square-integrable estimate $X$ by

$$
v(X)=\mathbb E[(Y-\mu)^2]-\mathbb E[(Y-X)^2].
$$

The benchmark is the value of jointly observing all underlying signals,

$$
V=v(Y_N)=\mathbb E[(Y_N-\mu)^2]\geq0.
\tag{2}
$$

The equality follows from the orthogonality of the conditional-expectation residual to every square-integrable $\mathcal F_N$-measurable variable.

A rule **guarantees** $r\in\mathbb R$ if, under every admissible law, its estimate is square-integrable and

$$
v(X_g)\geq rV.
\tag{3}
$$

Since the target is square-integrable, the square-integrability requirement on the estimate is equivalent to finite expected squared loss.

The rule is chosen before the law. In particular, the quantifier order for attainability of a rate is

$$
\exists g\quad\forall\text{ admissible laws}.
$$

Retaining the inequality in (3) avoids dividing by zero when the benchmark vanishes.

For a fixed rule $g$, let

$$
\mathcal R(g)
=
\{r\in\mathbb R:g\text{ guarantees }r\}.
$$

When this set has a greatest element, that element is the rule’s **greatest guarantee**.

Some measurable rules possess no real lower rate. For example, consider the rule

$$
g(\mu,x_1,\ldots,x_k)=\mu+1
$$

and the admissible law with $Y\equiv0$ and trivial signals. Under this law,

$$
V=0,\qquad v(X_g)=-1.
$$

The inequality in (3) fails for every real $r$. Consequently, $\mathcal R(g)=\varnothing$.

Section 9 establishes that every measurable rule with a nonempty set of real lower rates possesses a greatest guarantee.

The comparison class consists of the rules

$$
L_d=\mu+d(\bar x-\mu),
\qquad
\bar x=\frac1k\sum_{i=1}^k x_i,
\qquad d\in\mathbb R.
$$

The coefficient may depend on $k$ and must remain fixed across laws. Although coefficients above one have the familiar interpretation of extremization, the optimization permits every real coefficient.

Define the sets of attainable real rates by

$$
\begin{aligned}
\mathrm{allRates}(k)
&=
\{r\in\mathbb R:
  \exists \text{ measurable }g
  \text{ with }r\in\mathcal R(g)\},\\
\mathrm{linearRates}(k)
&=
\{r\in\mathbb R:
  \exists d\in\mathbb R
  \text{ with }r\in\mathcal R(L_d)\}.
\end{aligned}
$$

These sets include every attainable lower rate. The sets of greatest guarantees used in the final optimization will be considered separately.

**Declaration trace.** The formal primitives are `Law`, `IsConditionalMean`, `Law.info`, `Law.D`, and `Law.Admissible`. The observation and decision restrictions appear in `Rule`, `Law.predict`, `Law.reportInfo`, and `linearRule`. The objective and quantifier order appear in `Law.Achieves`, `Guarantees`, `ruleRates`, `allRates`, and `linearRates`. Equation (2) follows from `Law.fore_value`. The finite-loss equivalence is `Law.finite_loss_iff`.

## 3. An example of the economic tradeoff

Consider three experts and two admissible information structures, each with prior zero and benchmark one.

In the first, all experts observe the same mean-zero, unit-variance target perfectly. Every report equals $Y$, and therefore

$$
v(L_d)=2d-d^2.
$$

The optimal coefficient for this law is $d=1$. Moving further from the prior counts common information excessively.

In the second, let $\varepsilon_1,\varepsilon_2,\varepsilon_3$ be independent, mean-zero, unit-variance random variables, and set

$$
Y=\frac{\varepsilon_1+\varepsilon_2+\varepsilon_3}{\sqrt3}.
$$

Expert $i$ observes only $\varepsilon_i$. Consequently,

$$
x_i=\frac{\varepsilon_i}{\sqrt3},
\qquad
\bar x=\frac{Y}{3},
$$

and

$$
v(L_d)=\frac{2d}{3}-\frac{d^2}{9}.
$$

Here the optimal coefficient is $d=3$. Averaging substantially attenuates the combined evidence.

Both laws satisfy (1). In the common-information law, adding an expert to both coalitions makes the resulting prediction error zero. In the independent-information law,

$$
Y_B=\frac1{\sqrt3}\sum_{j\in B}\varepsilon_j
$$

and

$$
\mathbb E[Y_B\mid\mathcal F_A]
=
\frac1{\sqrt3}\sum_{j\in A\cap B}\varepsilon_j.
$$

It follows that

$$
D(A,B)=\frac{|B\setminus A|}{3},
$$

which weakly decreases under simultaneous addition of an expert.

The best fixed coefficient against these two laws alone is $d=3/2$, giving value $3/4$ under each. Indeed, their weighted sum of values, with weights $1$ and $3$, is

$$
(2d-d^2)
+
3\left(\frac{2d}{3}-\frac{d^2}{9}\right)
=
4d-\frac43d^2
\leq3.
$$

Any coefficient guaranteeing $r$ against both laws must therefore satisfy $4r\leq3$.

A nonlinear rule might distinguish these two particular laws from the pattern of reports. For example, suppose the target in the first law and the independent components in the second law are Gaussian. Unanimity occurs almost surely in the first law and with probability zero in the second. A measurable rule that uses $d=1$ under unanimity and $d=3$ otherwise predicts the target perfectly under both laws.

The proof must therefore explain why the entire admissible class prevents such adaptation from improving the uniform guarantee.

The example illustrates the economic tradeoff. It does not determine the optimum over the full admissible class. Section 9 returns to the example after establishing the general theorem.

## 4. The proof strategy and moment reduction

For any information structure $W$, introduce the centered report average

$$
Z=\bar x-\mu
$$

and the three moments

$$
V=v(Y_N),\qquad
p=\mathbb E[(Y-\mu)Z],\qquad
b=\mathbb E[Z^2].
$$

Write

$$
m(W)=(V,p,b).
$$

Expanding squared loss gives

$$
\begin{aligned}
v(L_d)
&=\mathbb E[(Y-\mu)^2]
  -\mathbb E[(Y-\mu-dZ)^2]\\
&=2dp-d^2b.
\end{aligned}
\tag{4}
$$

For a proposed guarantee $r$, define the surplus

$$
s_m(r,d)=2dp-d^2b-rV,
\qquad m=(V,p,b).
\tag{5}
$$

A coefficient achieves $r$ on this law precisely when its surplus is nonnegative. Square-integrability holds automatically for every fixed linear coefficient.

The relevant set of moment triples is

$$
S_k=
\{m(W):W\text{ is an admissible law with }k\text{ experts}\}.
$$

The proof proceeds through two complementary arguments.

First, suppose some measurable rule guarantees $r$. The proof constructs special admissible laws on which the conditional mean given all reports is linear. These laws reproduce, up to a common positive scale, arbitrary nonnegative weighted combinations of the moments of two original admissible laws.

This construction implies the following **weighted pairwise test**.

$$
\boxed{
\begin{gathered}
\forall m,n\in S_k,\quad
\forall u,v\geq0,\quad
\exists d\in\mathbb R,\\
u s_m(r,d)+v s_n(r,d)\geq0.
\end{gathered}
}
\tag{6}
$$

The weights need not sum to one. The coefficient in (6) may initially depend on both moment triples and both weights.

The restriction $m,n\in S_k$ is essential. Arbitrary triples in $\mathbb R^3$ need not satisfy the moment restrictions implied by admissibility. For instance, taking $m=n=(1,0,0)$ would make the weighted surplus strictly negative for every $d$ whenever $r>0$ and $u+v>0$.

Second, a scalar optimization argument converts (6) into the existence of a single coefficient satisfying

$$
s_m(r,d)\geq0
\qquad\text{for every }m\in S_k.
$$

The difficult economic and probabilistic step is the construction behind (6). It must preserve all the information restrictions while making linear prediction optimal among measurable estimates on the constructed law.

**Declaration trace.** Equations (4) and (5) correspond to `Law.linear_value`, `Moments.surplus`, and `Law.linear_achieves`. The reduction through (6), including the restriction to moments of admissible laws, is `linear_of_pair_tests`.

## 5. Representing information structures by projection diagrams

Work in the real Hilbert space $L^2$, with inner product

$$
\langle U,W\rangle=\mathbb E[UW].
$$

Center all variables by the prior. Represent the target by $t=Y-\mu$, and introduce vectors

$$
f_A=Y_A-\mu,
\qquad
h_{A,B}=\mathbb E[Y_B\mid\mathcal F_A]-\mu.
$$

The proof records these vectors in a finite list called a **diagram**.

For unified notation, let $q$ denote either the target label $*$ or a coalition $B$. Define the source vectors and observation vectors by

$$
y_* =t,\quad y_B=f_B,
\qquad
o_{A,*}=f_A,\quad o_{A,B}=h_{A,B}.
$$

An abstract diagram consists of a target vector and this family of observation vectors in a real inner product space. Its source vectors are determined by the target and the coalition forecasts.

Three conditions define a **valid diagram**.

First, every observation associated with the empty coalition is zero,

$$
o_{\varnothing,q}=0
\qquad\text{for every }q.
$$

Second, for every $C\subseteq A$ and every pair of source labels $q,s$,

$$
\langle y_q-o_{A,q},o_{C,s}\rangle=0.
\tag{7}
$$

For a diagram obtained from an information structure, this follows because $o_{C,s}$ is observable to coalition $A$, while $o_{A,q}$ represents the conditional expectation of the corresponding source.

Third, the squared distances

$$
D_F(A,B)=\|f_B-h_{A,B}\|^2
$$

satisfy

$$
D_F(A\cup\{i\},B\cup\{i\})
\leq D_F(A,B)
$$

for every $A,B\subseteq N$ and $i\in N$.

The diagram also retains the performance moments. Writing

$$
a=\frac1k\sum_i f_{\{i\}},
$$

define

$$
m(F)=(V_F,p_F,b_F)
=
\left(
\|f_N\|^2,\,
\langle t,a\rangle,\,
\|a\|^2
\right).
\tag{8}
$$

For the diagram associated with an admissible law $W$, these moments agree exactly with $m(W)$, and $D_F(A,B)=D(A,B)$.

Although the original probability space may be arbitrarily complicated, only finitely many vectors enter these identities. Their linear span is finite-dimensional. Restricting attention to that span preserves every relevant inner product, squared distance, and performance moment.

This representation initially provides necessary conditions on information structures. Its eventual usefulness depends on proving that transformed diagrams can themselves be implemented by genuine individual signals.

**Declaration trace.** The representation is developed in `RealForm`, `Diagram`, `Diagram.Valid`, `Law.diagram_valid`, `Law.diagram_moments`, and `Law.finite_representation`. The finite-dimensional restriction is `Diagram.trim`.

## 6. Combining and symmetrizing the projection data

Take two valid diagrams $F,G$ and nonnegative weights $u,v$.

An ordinary probabilistic mixture of the original laws presents a difficulty. The realized reports might reveal which component law generated the observations. A nonlinear aggregator could exploit that information to choose different coefficients in different components. The example in Section 3 illustrates precisely this possibility.

The proof instead combines the projection data and subsequently constructs a new probability law with the required prediction properties.

Replace every corresponding pair of vectors $x_F,x_G$ by

$$
(\sqrt u\,x_F,\sqrt v\,x_G)
$$

in the orthogonal direct sum of their spaces.

The inner product of any two resulting vectors is

$$
\begin{aligned}
&\left\langle
(\sqrt u\,x_F,\sqrt v\,x_G),
(\sqrt u\,y_F,\sqrt v\,y_G)
\right\rangle\\
&\hspace{2em}
=u\langle x_F,y_F\rangle
+v\langle x_G,y_G\rangle.
\end{aligned}
$$

Consequently, (7) remains satisfied, and every projective-substitutes inequality remains valid. The new moment triple is exactly

$$
u m(F)+v m(G).
$$

Next, take the orthogonal direct sum over all $k!$ permutations of expert labels. In each component, apply the same permutation to every coalition index, including coalition labels identifying the sources of second projections.

The resulting diagram remains valid. Since each permutation preserves the full coalition and permutes the singleton forecasts, its moment triple is

$$
k!\bigl(u m(F)+v m(G)\bigr).
\tag{9}
$$

The advantage of this symmetrization is that regression on the average now satisfies every individual regression equation.

Let $t,a,f_{\{i\}}$ denote the symmetrized vectors. Choose

$$
d=
\begin{cases}
\dfrac{\langle t,a\rangle}{\|a\|^2},
& a\neq0,\\[6pt]
0,&a=0.
\end{cases}
$$

By construction,

$$
\langle t-da,a\rangle=0.
$$

Permutation symmetry makes

$$
\langle t-da,f_{\{i\}}\rangle
$$

identical across experts. Indeed, exchanging any two expert labels simply reindexes the summands in the direct sum.

The average of these inner products is

$$
\frac1k\sum_i
\langle t-da,f_{\{i\}}\rangle
=
\langle t-da,a\rangle
=0.
$$

Each must therefore equal zero,

$$
\langle t-da,f_{\{i\}}\rangle=0
\quad\text{for every }i.
\tag{10}
$$

These equations remain valid when the report covariance matrix is singular.

At this point, $da$ is the orthogonal projection of $t$ onto the linear span of the report vectors. A measurable rule could still exploit nonlinear relationships in a probability law realizing these vectors. The next construction ensures that $da$ also represents the conditional mean given the entire report vector.

**Declaration trace.** The weighted construction is `Diagram.combine_valid` and `Diagram.combine_moments`. Symmetrization and regression are `Diagram.orbit_valid`, `Diagram.orbit_moments`, and `Diagram.orbit_regression`. Their joint role is formalized in `linear_of_diagram_tests`, which also restricts the resulting diagram to its finite-dimensional span.

## 7. Realizing the diagram as a genuine information structure

The central part of the proof establishes the following result.

**Realization lemma.** Let $F$ be a finite-dimensional valid diagram satisfying the individual regression equations (10) at coefficient $d$. There exist an admissible information structure $W$ and a constant $c>0$ such that

$$
m(W)=c\,m(F)
$$

and

$$
\mathbb E_W[Y\mid\mu,x_1,\ldots,x_k]
=
L_d.
$$

Moreover, the construction gives a zero prior and realizes every coalition forecast and second projection through the same family of individual signals.

The main challenge is to distribute information among experts so that every coalition has the prescribed conditional expectations.

Imagine assigning a separate numerical observation to each coalition for each source it must predict. Giving those observations directly to coalitions would leave unanswered how they arise from pooling individual signals. The proof resolves this problem by distributing masked versions of the observations among the experts.

Each expert receives a common list of masked entries and a private collection of masks. A coalition can recover the observations assigned to itself and its subcoalitions by combining its members’ masks. For entries assigned to other coalitions, at least one required mask is missing.

The missing masks provide the freedom to change the underlying state while keeping everything the observing coalition sees unchanged. The proof uses this freedom to reverse each prediction residual without changing the coalition’s information. That symmetry establishes the desired conditional expectations.

A separate reflection then establishes linear conditional-mean optimality given the reports alone.

### 7.1 A reflection-invariant sample

Equip the finite-dimensional diagram space $E$ with the norm induced by its inner product. Draw a point $U$ uniformly from its closed unit ball, using additive Haar measure normalized to assign the ball mass one and restricted to that ball.

Assign each vector $x\in E$ the random variable

$$
X_x=\langle x,U\rangle.
$$

The assignment is linear in $x$. Each coordinate is bounded on the ball and therefore square-integrable.

For any nonzero vector $w$, reflection across the hyperplane perpendicular to $w$ is given by

$$
T_w z=z-2\frac{\langle w,z\rangle}{\|w\|^2}w.
$$

This transformation is a linear involution preserving the norm. In particular, it preserves the unit ball and its uniform probability distribution.

It satisfies

$$
X_w(T_wU)=-X_w(U)
$$

and, whenever $x\perp w$,

$$
X_x(T_wU)=X_x(U).
$$

For $w=0$, use the identity transformation.

The familiar orthogonal invariance of uniform measure on a Euclidean ball suffices for the argument here. Appendix A reproduces the direct measure-preservation argument used in the supplied Lean source.

Reflection symmetry gives

$$
\mathbb E[X_x]=0.
$$

It also implies that perpendicular vectors produce uncorrelated coordinates. Reflecting in the direction of one vector reverses the sign of the product while preserving its distribution.

Every nonzero coordinate has strictly positive second moment because it is nonzero on a nonempty open subset of the ball. Furthermore, equal-length vectors have equal second moments. If $\|x\|=\|y\|$, then

$$
\langle x-y,x+y\rangle=0,
$$

so

$$
0
=
\mathbb E[(X_x-X_y)(X_x+X_y)]
=
\mathbb E[X_x^2]-\mathbb E[X_y^2].
$$

When $E$ contains a nonzero vector $e$, put

$$
c=\frac{\mathbb E[X_e^2]}{\|e\|^2}>0.
$$

Scaling $e$ to match the length of any given $x$ gives

$$
\mathbb E[X_x^2]=c\|x\|^2.
$$

Polarization therefore yields

$$
\mathbb E[X_xX_y]=c\langle x,y\rangle
\qquad\text{for all }x,y\in E.
\tag{11}
$$

In dimension zero, any positive scale suffices.

Equation (11) ensures that the random coordinates reproduce every inner product of the diagram up to the same positive factor. The reflection identities will provide the stronger conditional-expectation properties needed below.

**Declaration trace.** The construction uses `RealForm.mirror`, `involution_restrict_preserving`, `SymmetricSample.positive_direction`, `RealForm.orthogonal_scale`, `SymmetricSample.exists_of_flips`, `SymmetricSample.ball_sample`, and `symmetric_sample_exists`.

### 7.2 Implementing coalition observations through individual signals

We must now create one signal for each expert such that pooling these same signals produces the required conditional expectations for every coalition simultaneously.

Give every diagram observation a label

$$
\ell=(C,q).
$$

The numerical coordinate assigned to this label is $X_{o_{C,q}}$.

#### Encoding real observations

Let

$$
G=
(\mathbb Z/2\mathbb Z)^{\mathbb Q}
\times
(\mathbb Z/2\mathbb Z)^{\mathbb Q}.
$$

This is the compact additive group of all pairs of rationally indexed bit arrays, with coordinatewise addition modulo two and the product topology.

Encode each real number $x$ by

$$
e(x)=
\left(
(\mathbf 1_{\{r<x\}})_{r\in\mathbb Q},
(\mathbf 1_{\{r<-x\}})_{r\in\mathbb Q}
\right).
$$

The encoding is measurable because each coordinate is measurable. Its image need not be a subgroup of $G$. The entire group will be used for masking.

To define a measurable decoder on every element of $G$, including arrays that do not encode real numbers, put

$$
M(z)=
\sup\left(
\{0\}\cup
\{r\in\mathbb Q_{\geq0}:z(r)=1\}
\right)
\in[0,\infty].
$$

Define

$$
\rho(a)=
\begin{cases}
a,&a<\infty,\\
0,&a=\infty.
\end{cases}
$$

The decoder is

$$
\operatorname{dec}(z_+,z_-)
=
\rho(M(z_+))-\rho(M(z_-)).
$$

Including zero in the supremum handles arrays with no marked nonnegative rationals. The convention $\rho(\infty)=0$ gives a real-valued decoder even when an arbitrary array marks an unbounded set of rationals.

Countability of the rationals gives measurability of $M$, and hence of the decoder. Rational density gives

$$
M\bigl((\mathbf 1_{\{r<x\}})_{r\in\mathbb Q}\bigr)
=
\max\{x,0\}.
$$

Consequently,

$$
\operatorname{dec}(e(x))
=
\max\{x,0\}-\max\{-x,0\}
=x.
$$

The decoder is therefore a measurable left inverse of the encoding.

#### Sharing the encoded observations

Write

$$
s_\ell=e(X_{o_{C,q}}).
$$

Independently of $U$, draw an entire array of masks

$$
z=(z_{\ell j})_{\ell,j}
$$

according to normalized Haar probability on the product group of all such arrays. This distribution is invariant under every translation of the full mask array.

Every expert receives the same public list

$$
P_\ell=s_\ell+\sum_{j\in C}z_{\ell j}
$$

and privately receives their own column $(z_{\ell i})_\ell$.

Thus expert $i$'s signal is

$$
S_i=
\left(
(P_\ell)_\ell,\,
(z_{\ell i})_\ell
\right).
$$

**The public list is shared among the experts and is unavailable to the aggregator.** The aggregator observes only the prior and the individual posterior-mean reports. Neither the public list nor the private mask columns are supplied as additional inputs to the aggregation rule.

A nonempty coalition $A$ can recover every entry labeled by $C\subseteq A$. Its members collectively possess all masks appearing in the corresponding sum. They can therefore compute

$$
P_\ell-\sum_{j\in C}z_{\ell j}
=s_\ell
$$

and apply the decoder to recover $X_{o_{C,q}}$.

Empty-coalition observations are already zero by diagram validity.

Recovery alone does not establish that the coalition has the intended conditional expectations. The public list could potentially disclose additional predictive information through relationships among entries. The proof addresses this possibility by constructing transformations that preserve everything the coalition observes while reversing the relevant prediction residual.

### 7.3 Verifying the conditional expectations

The mask correction can first be understood through a concrete example.

Suppose a label belongs to $C=\{1,2\}$, while the observing coalition is $A=\{1,3\}$. The public entry is

$$
P=s+z_1+z_2.
$$

Coalition $A$ observes the public entry and the private masks of experts 1 and 3. It lacks expert 2’s private mask.

Suppose a reflection of the underlying sample changes $s$ to $s'$. Replace expert 2’s mask for this label by

$$
z_2'=z_2+s-s'.
$$

The new public entry is

$$
s'+z_1+z_2'
=
s'+z_1+(z_2+s-s')
=P.
$$

Every private mask held by coalition $A$ remains unchanged. Thus the reflection and mask correction together leave the coalition’s observations for this label exactly as they were.

The general construction applies this idea simultaneously to every label.

Fix a coalition $A$ and source $q$. Define its diagram residual

$$
w=y_q-o_{A,q}.
$$

By (7), $w$ is perpendicular to every observation labeled by a subcoalition of $A$. Reflect the underlying sample in direction $w$.

The reflection negates $X_w$ and preserves every coordinate $X_{o_{C,s}}$ labeled by a coalition $C\subseteq A$.

For a label $\ell=(C,s)$ with $C\nsubseteq A$, the reflected coordinate may change. Choose one member

$$
j_\ell\in C\setminus A
$$

and adjust that member’s mask for this label by the difference between the original and reflected codes. Leave every other mask for this label unchanged.

For a label with $C\subseteq A$, the reflected code equals the original code, so no adjustment is necessary.

These corrections leave the entire public list unchanged. They also leave every private mask held by coalition $A$ unchanged. Because the mask array has a separate coordinate for each label and expert, all corrections can be performed simultaneously, including for overlapping coalitions.

The joint transformation of the sample and mask array has the form

$$
(U,z)\longmapsto
(T_wU,z+\delta(U)),
$$

where $\delta(U)$ is the measurable array of mask corrections.

This transformation preserves probability. For each fixed original sample point, the mask adjustment is a translation of the noise array, whose distribution is translation invariant. Integration over the reflection-invariant base distribution then establishes joint measure preservation.

More explicitly, let $P$ denote the base probability and $Q$ the mask probability. For any bounded measurable test function $\varphi$,

$$
\begin{aligned}
&\int_E\int
\varphi(T_wu,z+\delta(u))\,dQ(z)\,dP(u)\\
&\quad=
\int_E\int
\varphi(T_wu,z)\,dQ(z)\,dP(u)\\
&\quad=
\int_E\int
\varphi(u,z)\,dQ(z)\,dP(u).
\end{aligned}
$$

The first equality uses translation invariance of $Q$, and the second uses reflection invariance of $P$.

Now let $H$ be any square-integrable variable measurable with respect to coalition $A$'s information. Since the joint transformation fixes every signal held by $A$, it fixes $H$. It also negates $X_w$. Consequently,

$$
\mathbb E[X_wH]
=
-\mathbb E[X_wH]
=0.
$$

Since the coalition can recover $X_{o_{A,q}}$, this is precisely the defining projection characterization of

$$
\mathbb E[X_{y_q}\mid\mathcal F_A]
=
X_{o_{A,q}}.
\tag{12}
$$

Taking $q=*$ verifies the coalition forecasts,

$$
Y=X_t,\qquad Y_A=X_{f_A}.
$$

Taking $q=B$ verifies the second projections,

$$
\mathbb E[Y_B\mid\mathcal F_A]
=
X_{h_{A,B}}.
$$

Both conclusions use the same individual signals.

Equation (11) now gives

$$
\begin{aligned}
D_W(A,B)
&=
\mathbb E[(X_{f_B}-X_{h_{A,B}})^2]\\
&=
c\|f_B-h_{A,B}\|^2\\
&=
cD_F(A,B).
\end{aligned}
$$

Thus all squared distances entering the projective-substitutes inequalities are multiplied by $c>0$. Every diagram inequality survives, and the constructed law is admissible.

The performance moments scale by the same factor. Since the prior is zero and the report average is $X_a$,

$$
\begin{aligned}
V_W&=\mathbb E[X_{f_N}^2]
=c\|f_N\|^2,\\
p_W&=\mathbb E[X_tX_a]
=c\langle t,a\rangle,\\
b_W&=\mathbb E[X_a^2]
=c\|a\|^2.
\end{aligned}
$$

Hence

$$
m(W)=c\,m(F).
$$

**Declaration trace.** The encoding and mask mechanism appear in `SharedSignal.cutSize`, `SharedSignal.cutDecode`, `SharedSignal.cutDecode_encode`, `SharedSignal.cutDecode_measurable`, `SharedSignal.send`, `SharedSignal.recover`, `SharedSignal.shift`, `SharedSignal.send_fixed`, and `SharedSignal.sharing_exists`. Probability preservation is established by `skew_preserving`, `SharedSignal.mask_probability`, and `SharedSignal.mask_probability_image`. The conditional-expectation and admissibility conclusions are `Sharing.conditional`, `Sharing.law`, `Sharing.law_distance`, `Sharing.law_admissible`, and `Sharing.law_moments`.

### 7.4 Why nonlinear aggregation cannot improve on the constructed law

Consider the report-regression residual

$$
w=t-da.
$$

Equation (10) says that $w$ is perpendicular to every individual report vector. Reflecting the base sample in direction $w$ therefore preserves the entire ordered report vector and negates the regression residual.

For this step, the masks can remain unchanged. The transformation need only preserve the information available to the aggregator, which consists of the prior and the reports. It may change the public list and the underlying expert signals.

The constructed prior is zero, and

$$
L_d=dX_a=X_{da}.
$$

Every measurable function of the prior and reports remains fixed under the reflection. Repeating the preceding orthogonality argument gives

$$
\mathbb E[Y\mid\mu,x_1,\ldots,x_k]=L_d.
\tag{13}
$$

This completes the realization lemma.

Equation (13) is the indispensable bridge from linear regression to unrestricted measurable prediction. The individual normal equations establish optimality within the linear span of the reports. The reflection establishes orthogonality to every square-integrable measurable function of those reports.

For any competing square-integrable estimate $X_g$ based on those observations, conditional-expectation orthogonality yields

$$
\mathbb E[(Y-X_g)^2]
=
\mathbb E[(Y-L_d)^2]
+
\mathbb E[(X_g-L_d)^2].
$$

Hence

$$
v(L_d)-v(X_g)
=
\mathbb E[(X_g-L_d)^2]
\geq0.
$$

If $g$ guarantees $r$ uniformly, it does so on the constructed law. The linear estimate therefore achieves $r$ there as well.

Apply the realization lemma to the weighted, symmetrized diagram of Section 6. For any two original admissible laws with moment triples $m,n\in S_k$ and any $u,v\geq0$, the constructed law has moments

$$
ck!(um+vn).
$$

Since surplus is linear in the three moment coordinates,

$$
\begin{aligned}
0
&\leq s_{ck!(um+vn)}(r,d)\\
&=ck!\bigl(u s_m(r,d)+v s_n(r,d)\bigr).
\end{aligned}
$$

Dividing by the strictly positive factor $ck!$ proves the weighted pairwise test (6).

No symmetry or linearity assumption has been imposed on the original competing rule.

**Declaration trace.** Equation (13) is `Sharing.law_regression`. The realization lemma corresponds to `Sharing.realizes` and `SharedSignal.realize_with_bit`, together with `symmetric_sample_exists`. The loss decomposition is `IsConditionalMean.pythagoras`, and its economic implication is `Law.linear_achieves_of_conditional`. The realization argument is assembled in `rates_eq_of_realization` and `rates_eq_of_samples`.

## 8. Obtaining one coefficient for every law

The coefficient furnished by (6) may initially depend on the pair of moment triples and their weights. We must establish the stronger conclusion that one coefficient works for every admissible law.

Fix the candidate rate $r$. For each moment triple $m=(V,p,b)\in S_k$ with $b>0$, completing the square gives

$$
b\,s_m(r,d)
=
p^2-brV-(bd-p)^2.
$$

Testing a single admissible law in (6), by taking $m=n$, $u=1$, and $v=0$, shows that some coefficient has nonnegative surplus. Consequently, the discriminant

$$
\Delta_m=p^2-brV
$$

is nonnegative.

The set of satisfactory coefficients for this moment triple is therefore the closed interval

$$
I_m=
\left[
\frac{p-\sqrt{\Delta_m}}{b},
\frac{p+\sqrt{\Delta_m}}{b}
\right].
$$

### 8.1 Pairwise intersection

Suppose two such intervals were disjoint, with $I_m$ strictly to the left of $I_n$. Choose $x$ in the gap.

Both surpluses are strictly negative at $x$,

$$
s_m(r,x)<0,
\qquad
s_n(r,x)<0.
$$

Moreover, $x$ lies to the right of the maximizer of the first surplus and to the left of the maximizer of the second. Thus

$$
p_m-b_mx<0,
\qquad
p_n-b_nx>0.
$$

Choose positive weights

$$
u=p_n-b_nx,\qquad
v=b_mx-p_m.
$$

These weights make the first-order terms cancel,

$$
u(p_m-b_mx)+v(p_n-b_nx)=0.
$$

Define the weighted surplus

$$
Q(d)=u s_m(r,d)+v s_n(r,d).
$$

Expanding around $x$ gives

$$
Q(d)
=
Q(x)-(ub_m+vb_n)(d-x)^2.
$$

Hence $x$ is a global maximizer of $Q$. Yet

$$
Q(x)
=
u s_m(r,x)+v s_n(r,x)<0.
$$

Every coefficient therefore produces a strictly negative weighted surplus, contradicting (6).

Thus every pair of positive-$b$ intervals associated with moment triples in $S_k$ intersects.

### 8.2 A common point for the entire family

Let

$$
S_k^+=\{m\in S_k:b_m>0\}.
$$

Write $\ell_m$ and $h_m$ for the lower and upper endpoints of $I_m$.

Pairwise intersection implies

$$
\ell_n\leq h_m
\qquad\text{for all }m,n\in S_k^+.
$$

If $S_k^+$ is nonempty, the set of lower endpoints is nonempty and bounded above by every upper endpoint. Define

$$
d^*=\sup_{n\in S_k^+}\ell_n.
$$

For every $m\in S_k^+$,

$$
\ell_m\leq d^*\leq h_m.
$$

The coefficient $d^*$ consequently belongs to every interval, even when the family is infinite.

If $S_k^+$ is empty, choose $d^*=0$.

### 8.3 Zero report variance

Finally, consider an admissible law with $b=0$. Since

$$
b=\mathbb E[Z^2]=0,
$$

we have $Z=0$ almost surely and therefore $p=0$.

Such a law’s surplus is simply

$$
s_m(r,d)=-rV,
$$

independent of the coefficient. The individual test from (6) already ensures its nonnegativity. Thus these moment triples impose no additional restriction on the common coefficient.

We have obtained one coefficient valid simultaneously across all admissible laws,

$$
\exists d^*\in\mathbb R
\quad
\forall m\in S_k,\qquad
s_m(r,d^*)\geq0.
$$

It follows that

$$
\mathrm{allRates}(k)\subseteq\mathrm{linearRates}(k).
$$

Every linear rule is continuous and therefore measurable, giving the reverse inclusion. Consequently,

$$
\boxed{\mathrm{allRates}(k)=\mathrm{linearRates}(k)}
$$

for every $k>0$.

This establishes equality of the entire sets of attainable real rates.

**Declaration trace.** The interval argument is `Moments.scaled_surplus`, `Moments.surplus_nonneg_iff`, `Moments.weighted_max`, `Moments.intervals_overlap`, and `Moments.common_coefficient`. Degeneracy is handled by `Law.p_zero_of_b_zero` and `Moments.common_coefficient_nonneg`. The resulting equality is `attainable_rates_eq`.

## 9. Attainment and greatest guarantees

### 9.1 Attainment of the optimal rate

Equality of attainable-rate sets does not by itself establish that the optimal rate is attained.

Let

$$
R=\sup\mathrm{allRates}(k).
$$

The prior-only rule $d=0$ guarantees zero. A unanimous-information example with positive benchmark bounds every attainable rate above by one. Indeed, when every expert observes the target perfectly, the pooled forecast equals the target, and no estimate can attain a greater value.

Thus $R$ is a well-defined real number satisfying

$$
0\leq R\leq1.
$$

For any fixed finite-dimensional valid diagram $F$ satisfying the individual regression equations at coefficient $d$, the realization argument establishes

$$
rV_F\leq 2dp_F-d^2b_F
$$

for every $r\in\mathrm{allRates}(k)$.

The right-hand side is fixed for this diagram and coefficient. Since $V_F\geq0$, the inequality remains valid at the supremum,

$$
RV_F\leq 2dp_F-d^2b_F.
$$

When $V_F>0$, this follows by dividing by $V_F$ and taking the supremum. When $V_F=0$, the left-hand side vanishes for every $r$, including $R$, and the nonemptiness of $\mathrm{allRates}(k)$ ensures that the right-hand side is nonnegative.

The diagram reduction and interval argument can therefore be applied directly at $R$. They yield a single coefficient $d^*$ satisfying

$$
R\in\mathcal R(L_{d^*}).
$$

This establishes attainment without requiring convergence of a sequence of optimizing coefficients.

### 9.2 Greatest guarantees of individual rules

It remains to connect attainable lower rates with the greatest guarantees requested in the question.

Consider a measurable rule $g$ for which $\mathcal R(g)$ is nonempty. Every member of this set is bounded above by one. Define

$$
R_g=\sup\mathcal R(g).
$$

For every admissible law,

$$
rV\leq v(X_g)
\qquad\text{for all }r\in\mathcal R(g).
$$

Since $V\geq0$, taking the supremum gives

$$
R_gV\leq v(X_g).
$$

The square-integrability requirement already holds under every admissible law because $g$ possesses at least one real lower rate.

Consequently,

$$
R_g\in\mathcal R(g),
$$

so $R_g$ is the greatest guarantee of $g$.

Every fixed linear coefficient has a real lower rate. To establish this, the projection identities imply the moment bounds

$$
0\leq b\leq p\leq V.
$$

The first inequality is immediate. For each expert, conditional-expectation orthogonality gives

$$
\mathbb E[(Y-\mu)(x_i-\mu)]
=
\mathbb E[(x_i-\mu)^2].
$$

Consequently,

$$
p=\frac1k\sum_i\mathbb E[(x_i-\mu)^2].
$$

Convexity of the square gives

$$
\begin{aligned}
b
&=
\mathbb E\!\left[
\left(\frac1k\sum_i(x_i-\mu)\right)^2
\right]\\
&\leq
\frac1k\sum_i\mathbb E[(x_i-\mu)^2]\\
&=p.
\end{aligned}
$$

Each individual forecast is measurable with respect to the pooled information. Conditional-expectation optimality therefore gives

$$
\mathbb E[(x_i-\mu)^2]
=
v(x_i)
\leq v(Y_N)=V.
$$

Averaging yields $p\leq V$.

Now put

$$
\alpha_d=\min\{0,2d-d^2\}.
$$

Using the moment bounds,

$$
\begin{aligned}
v(L_d)
&=2dp-d^2b\\
&\geq (2d-d^2)p\\
&\geq \alpha_d p\\
&\geq \alpha_d V.
\end{aligned}
$$

The last inequality uses $\alpha_d\leq0$ and $p\leq V$.

Thus every linear rule guarantees at least

$$
\min\{0,2d-d^2\},
$$

including when the benchmark is zero. Every linear coefficient consequently possesses a greatest real guarantee.

### 9.3 Equality of the optimization objectives

Define the sets of actual greatest guarantees by

$$
\begin{aligned}
\mathrm{measurableGuarantees}(k)
=\{r\in\mathbb R:\;&
\exists\text{ measurable }g
\text{ with }r=\max\mathcal R(g)\},\\
\mathrm{linearGuarantees}(k)
=\{r\in\mathbb R:\;&
\exists d\in\mathbb R
\text{ with }r=\max\mathcal R(L_d)\}.
\end{aligned}
$$

In the first definition, the maximum must exist. A rule whose set of real lower rates is empty contributes no element.

The coefficient $d^*$ obtained in Section 9.1 guarantees $R$. Since $R$ is an upper bound on every attainable real rate of every measurable rule, the greatest guarantee of $L_{d^*}$ is exactly $R$.

Both optimization classes therefore contain $R$, and neither contains a larger greatest guarantee. It follows that

$$
\boxed{
\begin{aligned}
\sup\mathrm{measurableGuarantees}(k)
&=\sup\mathrm{linearGuarantees}(k)\\
&=R\\
&=\max\mathcal R(L_{d^*}).
\end{aligned}
}
$$

Furthermore, for every measurable rule $g$ and every real rate $r$ that it guarantees,

$$
r\leq R.
$$

This proves the stated theorem for every $k\geq3$.

**Declaration trace.** Nonvacuity and boundedness are `zero_mem_linearRates`, `Diagram.unanimous_bound`, `rate_le_one`, and `allRates_bounded`. Attainment is established through `Diagram.surplus_of_rate` and `sup_rate_linear`. The passage to greatest guarantees uses `Diagram.moment_bounds`, `linear_finite_floor`, `greatest_rule_rate`, `linear_has_guarantee`, `IsRuleGuarantee`, `measurableGuarantees`, and `linearGuarantees`. The final statement is `resolution`.

### 9.4 Returning to the three-expert example

The weighted pairwise test gives a concrete implication for the two laws in Section 3.

Their moment triples are

$$
m=\left(1,1,1\right),
\qquad
n=\left(1,\frac13,\frac19\right).
$$

Suppose a measurable rule guarantees $r$ uniformly over all admissible three-expert information structures.

Applying (6) with $u=1$ and $v=3$ gives some coefficient $d$ such that

$$
0\leq
(2d-d^2-r)
+
3\left(\frac{2d}{3}-\frac{d^2}{9}-r\right).
$$

Rearranging,

$$
4r\leq4d-\frac43d^2.
$$

Since

$$
\max_{d\in\mathbb R}
\left(4d-\frac43d^2\right)
=3,
$$

we obtain

$$
\boxed{
\sup\mathrm{measurableGuarantees}(3)
=
\sup\mathrm{linearGuarantees}(3)
\leq\frac34.
}
$$

Every real rate uniformly guaranteed by a measurable three-expert rule is therefore at most $3/4$.

The construction behind this bound makes the economic mechanism particularly transparent. The combined moments before symmetrization and realization are

$$
m+3n
=
\left(4,2,\frac43\right).
$$

Symmetrization and realization multiply all three coordinates by the same positive factor. The optimal report-based coefficient on the constructed law is consequently

$$
d=\frac{p}{b}
=
\frac{2}{4/3}
=
\frac32.
$$

Since this linear estimate is the conditional mean given all the reports, it achieves the greatest value available to any square-integrable measurable estimate based on those reports.

Its value relative to the pooled-information benchmark is

$$
\begin{aligned}
\frac{\max_d(2dp-d^2b)}{V}
&=\frac{p^2}{bV}\\
&=\frac{2^2}{(4/3)\cdot4}\\
&=\frac34.
\end{aligned}
$$

The common positive scale cancels from this ratio.

A nonlinear rule can predict perfectly under both Gaussian examples considered in Section 3 when those are the only possible laws. The realization argument generates an additional admissible law on which even the optimal measurable prediction based on the entire report vector captures only three quarters of the pooled-information value.

This is an upper bound derived from the general argument. Its sharpness over the full admissible class has not been established here.

## 10. Scope, attribution, and limitations

The underlying research question is attributed to Eric Neyman and Tim Roughgarden, [*Are You Smarter Than a Random Expert? The Robust Aggregation of Substitutable Signals*](https://arxiv.org/pdf/2111.03153#page=20) (2021, revised 2022), §4.4, PDF p. 20. This note reconstructs the argument in the supplied FE-251 Lean source under the stated pilot formulation.

Several scope qualifications matter.

- **Information structures.** The proof permits unrestricted signal spaces. The realization uses countably many binary coordinates to encode real observations exactly. A restriction to finite-valued signals would require a separate argument.

- **Projective substitutes.** Admissibility imposes the simultaneous-addition inequality for every pair of coalitions and every expert, including incomparable and overlapping coalitions. The theorem addresses this precise formulation. Changing the collection of required inequalities changes the admissible class and would require checking the corresponding argument.

- **Aggregation rules.** The comparison concerns deterministic Borel-measurable functions of the prior and ordered individual reports. Expert identities remain observable. Additional knowledge about the information structure or access to the underlying signals could change the economic problem.

- **Known prior.** The rule receives the prior mean as an input and must work uniformly across admissible laws. The linear coefficient is fixed for a given number of experts. The realization argument uses zero-prior laws to establish its upper bounds.

- **Guarantees.** The definition retains zero-benchmark laws and requires finite squared loss under every admissible law. The formalization uses sets of real rates and defines a rule’s greatest guarantee through the existence of a greatest real rate. Rules with no real lower rate contribute no element to the set of greatest guarantees. Assigning such rules an extended-real guarantee of $-\infty$ gives an equivalent interpretation of the optimization problem.

- **Quantitative conclusions.** The proof establishes equality and attainment. It supplies neither a closed-form optimal coefficient nor a general numerical formula for the common optimum as a function of $k$. The three-expert upper bound in Section 9.4 is a mathematical consequence of the weighted pairwise test and is presented separately from the formal theorem. The examples and calculations are analytical. No simulation is used.

- **Formal evidence.** Conditional expectations are specified through their standard $L^2$ projection characterization. This exposition uses the usual mathematical existence and interpretation of conditional expectations. An offline Lean replay of the submitted file passed. The axiom check for `resolution` reported only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](review/decision.md) for its scope.

The economic conclusion is that projective substitutes leave sufficient freedom in the adversary’s choice of information structure to make a fixed linear extremization optimal in the robust problem.

The realization argument makes that conclusion possible. It converts the geometry of posterior projections into actual signal structures on which the entire observable report vector admits a linear conditional mean. The scalar interval argument then converts those distribution-specific prediction bounds into a single ex ante decision rule. The attainment argument ensures that this rule achieves the common optimal guarantee.

**Under the stated pilot formulation, nonlinear aggregation cannot strictly improve on the best fixed linear extremization guarantee for any $k\geq3$.**

---

## Appendix A. Reflection invariance from translation invariance

Section 7.1 uses the invariance of uniform probability on a finite-dimensional Euclidean ball under reflection. The supplied Lean argument establishes this property directly from translation invariance and involutivity.

The proof is useful because it avoids choosing coordinates or invoking a determinant formula for the change of variables.

Let $H$ be additive Haar measure on the finite-dimensional real vector space $E$, normalized so that the closed unit ball

$$
B=\{z\in E:\|z\|\leq1\}
$$

satisfies $H(B)=1$.

Let $T:E\to E$ be a measurable linear involution satisfying

$$
T^2=I
$$

and preserving the norm. Every reflection $T_w$ used in Section 7.1 has these properties.

We will show that $T$ preserves the probability measure $H|_B$.

### A.1 Three elementary changes of variables

For a measurable function $f:E\to E$, define

$$
S_f(x,y)=(y,x+f(y)).
$$

Each $S_f$ preserves product Haar measure $H\otimes H$. Indeed, the coordinate swap preserves the product measure, and the subsequent translation of one coordinate by a measurable function of the other preserves the measure by translation invariance and iterated integration.

Consider the composition

$$
S_T\circ S_{-T}\circ S_T.
$$

The first transformation gives

$$
(x,y)\longmapsto(y,x+Ty).
$$

The second gives

$$
\begin{aligned}
(y,x+Ty)
&\longmapsto
(x+Ty,y-T(x+Ty))\\
&=(x+Ty,-Tx),
\end{aligned}
$$

where the last equality uses linearity and $T^2=I$.

The third gives

$$
\begin{aligned}
(x+Ty,-Tx)
&\longmapsto
(-Tx,x+Ty+T(-Tx))\\
&=(-Tx,Ty).
\end{aligned}
$$

Consequently, the transformation

$$
D(x,y)=(-Tx,Ty)
$$

preserves $H\otimes H$.

### A.2 Recovering invariance of Haar measure

Let $A\subseteq E$ be measurable.

Since $T$ preserves the norm,

$$
-Tx\in B
\quad\Longleftrightarrow\quad
x\in B.
$$

Therefore,

$$
D^{-1}(B\times A)
=
B\times T^{-1}(A).
$$

Product-measure preservation gives

$$
\begin{aligned}
H(B)H(A)
&=(H\otimes H)(B\times A)\\
&=(H\otimes H)
  \bigl(D^{-1}(B\times A)\bigr)\\
&=H(B)H(T^{-1}(A)).
\end{aligned}
$$

Because $H(B)=1$,

$$
H(T^{-1}(A))=H(A).
$$

Thus $T$ preserves Haar measure on the ambient space.

### A.3 Restriction to the unit ball

Finally, $T^{-1}(B)=B$. Hence, for every measurable $A$,

$$
\begin{aligned}
(H|_B)(T^{-1}(A))
&=H(T^{-1}(A)\cap B)\\
&=H(T^{-1}(A\cap B))\\
&=H(A\cap B)\\
&=(H|_B)(A).
\end{aligned}
$$

This proves that $T$ preserves the uniform probability distribution on the closed unit ball, as required in Section 7.1.

**Declaration trace.** The product-measure argument is `skew_preserving` and `involution_restrict_preserving`. The reflection identities are `RealForm.mirror_neg`, `RealForm.mirror_fix`, `RealForm.mirror_involutive`, and `RealForm.mirror_square`. Their application to the uniform ball distribution appears in `SymmetricSample.ball_sample`.
