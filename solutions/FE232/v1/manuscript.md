# FE-232 · Is continuity necessary for the log-likelihood-ratio cost characterization?

*Lean checked · Human review pending*

## 1. The question and the result

Luciano Pomatto, Philipp Strack and Omer Tamuz, in [*The Cost of Information: The Case of Constant Marginal Costs* (2023)](https://arxiv.org/pdf/1812.04211v4#page=40), characterize information costs through expected log-likelihood ratios. Their Theorem 1 and the conjecture in Appendix A motivate a natural question. Does the continuity assumption perform an indispensable economic function, or can the remaining axioms already determine the cost?

For the full finite-moment domain specified below, **continuity can be omitted**. Invariance under posterior equivalence, additivity across conditionally independent experiments, and linearity under dilution characterize precisely the nonnegative weighted sums of ordered Kullback–Leibler divergences.

The central difficulty is regularity. Additive functional equations can admit pathological solutions, and knowing the value of a functional on finitely supported distributions generally says little about its value on arbitrary distributions without further assumptions. The proof addresses both difficulties by exploiting the richness of the experiment domain and the requirement that every admissible experiment have a finite, nonnegative cost.

This exposition reconstructs the argument in the supplied Lean source. Declaration names identify the corresponding formal steps.

## 2. Economic environment

Let $\Theta$ be a finite set of states, with $n=|\Theta|\geq 2$. An experiment $\mu$ consists of a measurable signal space $(S,\mathcal S)$ and a probability measure $\mu_i$ on that space for each state $i\in\Theta$.

The measures are mutually absolutely continuous. Consequently, the log-likelihood ratio

$$
\ell_{ij}(s)=\log\frac{d\mu_i}{d\mu_j}(s)
$$

is finite almost surely under every state.

An experiment is admissible if, for every state $i$ and every collection of nonnegative integer exponents $(a_j)_{j\ne i}$,

$$
\mathbb E_{\mu_i}
\left[\prod_{j\ne i}|\ell_{ij}|^{a_j}\right]<\infty.
$$

The domain contains **every** experiment satisfying these conditions. Signals may be continuous, likelihood ratios may be unbounded, and the original measurable space need not be standard Borel.

A cost $C$ assigns a finite nonnegative real number to each admissible experiment. It satisfies three economic axioms.

1. **Posterior invariance.** Experiments inducing the same distribution of posterior beliefs under the uniform prior have equal cost.

2. **Independent additivity.** If two experiments are conducted independently conditional on the state, then
   $$
   C(\mu\otimes\nu)=C(\mu)+C(\nu),
   $$
   where the state-$i$ signal law is $\mu_i\otimes\nu_i$.

3. **Dilution linearity.** Suppose a state-independent randomization runs $\mu$ with probability $\alpha$ and otherwise reports a distinct, uninformative null symbol. The resulting experiment has cost
   $$
   C(\operatorname{Dil}_{\alpha}\mu)=\alpha C(\mu),
   \qquad 0\leq\alpha\leq1.
   $$

Independent additivity captures constant marginal costs of additional independent observations. Dilution linearity prices a reduction in the probability of acquiring information proportionally. Posterior invariance makes the informational content of an experiment decisive for its price.

These primitives are formalized in `FE232.Experiment`, `Cost`, `IsPosterior`, and `ThreeAxioms`.

### Theorem

The three axioms hold if and only if there exists a unique collection of coefficients $\beta_{ij}\geq0$, indexed by distinct ordered pairs of states, such that every admissible experiment satisfies

$$
\boxed{
C(\mu)=
\sum_{i\in\Theta}\sum_{j\ne i}
\beta_{ij}
\mathbb E_{\mu_i}
\left[\log\frac{d\mu_i}{d\mu_j}\right].
}
$$

Equivalently,

$$
C(\mu)=\sum_{i\ne j}\beta_{ij}D_{\mathrm{KL}}(\mu_i\Vert\mu_j).
$$

The coefficients are fixed across all experiments and signal spaces. They may be asymmetric. Setting $\beta_{ii}=0$ gives a unique matrix.

The formal statement is `resolution`. Its necessity direction is `FE232.unique_nonnegative_rates`.

## 3. Expressing experiments in likelihood coordinates

Fix a reference state $o\in\Theta$ once and for all. Associate with each signal the vector

$$
X(s)=(X_j(s))_{j\in\Theta},
\qquad
X_j(s)=\log\frac{d\mu_j}{d\mu_o}(s).
$$

Almost surely, $X_o=0$, and the change-of-measure formula gives

$$
\ell_{ij}(s)=X_i(s)-X_j(s).
$$

Write $V=\mathbb R^\Theta$, equipped with the supremum norm, and define

$$
w_i(x)=e^{x_i-x_o}.
$$

Let $p$ be the distribution of $X$ under $\mu_o$. Its distribution under $\mu_i$ is the tilted measure

$$
p_i(dx)=w_i(x)p(dx).
$$

In particular,

$$
h_i(p):=\int_V w_i(x)\,p(dx)=1
\qquad\text{for every }i.
$$

The uniform-prior posterior associated with $x$ is

$$
b_i(x)=\frac{w_i(x)}{\sum_k w_k(x)}.
$$

Bayes' rule therefore implies that the original experiment and the experiment with signal $x$ and state laws $p_i$ induce identical posterior distributions. Posterior invariance equates their costs.

The proof works on the larger collection $\mathcal A$ of positive measures $p$ on $V$ satisfying

$$
M_{i,k}(p):=\int_V w_i(x)\|x\|^k\,p(dx)<\infty
$$

for every $i$ and integer $k\geq0$. Call a measure **normalized** when all its tilted masses $h_i(p)=M_{i,0}(p)$ equal one.

This enlargement introduces no additional restriction on the economic domain. Indeed, since $X_o=0$,

$$
\|X\|\leq 2\max_j|X_i-X_j|,
$$

so the original moment assumptions control every norm moment in state $i$. Conversely, each product of absolute coordinate differences of total degree $k$ is bounded by $2^k\|x\|^k$. Every normalized member of $\mathcal A$ consequently realizes an admissible experiment.

The relevant declarations are `Experiment.coords_model`, `Experiment.integrable_coords_norm`, `Experiment.reference`, `LogModel.posterior_map`, and `LogLaw.realize`.

### The operations on laws

Write multiplication of measures for convolution, denoted $p*q$, and let $1=\delta_0$. Since

$$
w_i(x+y)=w_i(x)w_i(y),
$$

we have

$$
h_i(p*q)=h_i(p)h_i(q).
$$

Convolution corresponds to adding independent vectors of log-likelihoods. The binomial estimate

$$
M_{i,k}(p*q)
\leq
\sum_{j=0}^{k}\binom{k}{j}
M_{i,j}(p)M_{i,k-j}(q)
$$

establishes closure of $\mathcal A$.

Denote the induced price on normalized laws by $P$. The economic axioms imply

$$
P(p*q)=P(p)+P(q),
\qquad
P((1-t)1+tp)=tP(p).
$$

In particular, $P(1)=0$.

The passage to these equations is justified by constructing the actual product and null-branch experiments and verifying posterior equivalence. This is the content of `LogLaw.product_model`, `branch_model`, and `induced_rules`.

## 4. Geometric repetition implies full mixture affinity

Dilution directly prices a lottery between an informative experiment and no information. A lottery between two informative experiments requires a separate argument.

For a normalized law $p$, take $0\leq t<1$ and put $u=1-t$. Consider

$$
G=\sum_{m=0}^{\infty}ut^m p^{*m}.
$$

Economically, the experiment repeats $p$ a geometrically distributed number of times, with a probability $u$ of stopping before each additional observation.

Admissibility is essential. For the partial sums, the convolution moment estimate yields, inductively in $k$, bounds of the form

$$
M_{i,k}(G_{N+1})
\leq A_{i,k}+tM_{i,k}(G_N),
$$

where $A_{i,k}<\infty$ depends on already bounded lower moments and the moments of $p$. The coefficient on the highest moment is exactly $t<1$. Hence the partial sums are uniformly bounded at every order. Monotone convergence establishes $G\in\mathcal A$.

The measure satisfies the exact identity

$$
G=u1+t(p*G).
$$

Applying $h_i$ proves normalization. Applying dilution and independent additivity gives

$$
P(G)=t[P(p)+P(G)],
$$

and therefore

$$
uP(G)=tP(p). \tag{1}
$$

No limiting assertion about prices has been used.

Now take normalized $p,q$, weights $x,y\geq0$ with $x+y=1$, and set

$$
m=xp+yq,\qquad
t=\frac12,\qquad a=tx,\qquad b=ty,\qquad v=t+b.
$$

Construct geometric laws $H,J$ satisfying

$$
H=t1+a(p*H)+b(q*H),
\qquad
J=v1+a(p*J).
$$

Equation (1) gives

$$
P(H)=P(m),\qquad vP(J)=aP(p).
$$

The decisive measure identity is

$$
H=J*\left(\frac{t}{v}1+\frac{b}{v}(q*H)\right).
\tag{2}
$$

To verify it, expand $J*H$ using each of the two defining recursions. Both expansions contain $a(p*J*H)$. Cancelling that common finite measure and dividing by $v$ gives (2).

The expression in parentheses is a dilution, since $t+b=v$. Thus

$$
P(H)=P(J)+\frac bv[P(q)+P(H)].
$$

Multiplication by $v$ and substitution yield

$$
tP(H)=aP(p)+bP(q).
$$

Consequently,

$$
\boxed{P(xp+yq)=xP(p)+yP(q).}
\tag{3}
$$

This is affinity for revealed state-independent mixtures of arbitrary experiments. It has been derived solely from the axioms and the availability of geometric repetitions.

The corresponding declarations are `geomPartial_bounded`, `geom_sum_finite`, `LogLaw.geometric`, `geometric_price`, `geometric_factor`, and `mixture_price_of_geometric`.

## 5. Extending the price and separating states

The next objective is to obtain a functional defined on individual point masses and arbitrary positive measures. Most such measures fail the normalization constraints.

Call $p$ balanced if all its tilted masses coincide. If their common value is $a>0$, define

$$
B(p)=aP(p/a),
$$

and set $B(0)=0$. Mixture affinity implies that $B$ is additive and positively homogeneous on balanced measures.

Any strictly positive vector of desired tilted masses $v$ can be realized by the measure

$$
v_o\delta_{(\log v_j)_j}.
$$

Choose correction measures $c_j$ satisfying

$$
h_i(c_j)=
\begin{cases}
1&i=j,\\
2&i\ne j.
\end{cases}
$$

Define

$$
r(p)=\sum_jh_j(p)c_j.
$$

A direct calculation gives

$$
h_i(p+r(p))=2\sum_jh_j(p),
$$

independently of $i$. We can therefore define

$$
L(p)=B(p+r(p)).
$$

This functional is finite, additive, positively homogeneous and nonnegative throughout $\mathcal A$. Moreover, normalized laws all receive the same correction, so

$$
L(p)=P(p)+L(1)
\qquad\text{whenever }h_i(p)=1\text{ for every }i.
\tag{4}
$$

This positive extension is constructed in `positive_extension_of_geometric`.

### The cross identity

Suppose $x,y,z,w\in\mathcal A$ satisfy

$$
h_i(x)=h_i(y),\qquad h_i(z)=h_i(w)
$$

for every state. Then

$$
L(x*z)+L(y*w)=L(x*w)+L(y*z).
\tag{5}
$$

To see why, first observe that balanced measures $p,q$ of common masses $a,b$, respectively, satisfy

$$
L(p*q)+abL(1)=aL(q)+bL(p).
$$

This follows by normalization, independent additivity and (4). Apply this identity to the four products formed from the balanced corrections of $x,y$ and $z,w$. Equal mass vectors receive identical corrections. Taking the alternating sum cancels every correction term and proves (5).

This is `extension_cross`.

### State-specific components

Choose marker measures $d_i$ with

$$
h_j(d_i)=1+\mathbf 1_{\{i=j\}}.
$$

For concise algebra, write $m_i=d_i-1$, using formal differences of positive measures. Additivity permits evaluating these expressions by differences of real numbers. The formal source performs the same calculations using positive measures throughout.

Define

$$
D_i(p)=L(m_i*m_i*p)-h_i(p)L(m_i*m_i).
\tag{6}
$$

The tilted mass vector of $m_i$ is the $i$-th coordinate vector. Equation (5) says that $L$ annihilates products of two formal differences whose tilted masses all vanish.

In particular, both

$$
m_i*(p-h_i(p)1)
\quad\text{and}\quad
m_i*(q-h_i(q)1)
$$

have zero tilted masses. Expanding their product under $L$ gives the Leibniz rule

$$
\boxed{
D_i(p*q)=h_i(p)D_i(q)+h_i(q)D_i(p).
}
\tag{7}
$$

Furthermore, $\sum_i m_i*m_i-1$ has zero tilted masses. For normalized $p$, the same is true of $p-1$. Applying (5) again yields

$$
\sum_iD_i(p)=L(p)-L(1)=P(p).
\tag{8}
$$

The declarations `statePart`, `statePart_mul`, and `sum_statePart` implement this separation.

## 6. Recovering regularity from positivity

This is the central analytical part of the proof. We must show that each $D_i$ is integration against a linear function of the log coordinates.

### A boundedness principle

Let $F$ be any finite, nonnegative, additive, positively homogeneous functional on $\mathcal A$. Then $F$ is uniformly bounded on

$$
\mathcal U=\{p:M_{j,k}(p)\leq1
\text{ for all }j,k\}.
$$

Otherwise, by scaling measures with arbitrarily large values of $F$, we could construct $z_n$ satisfying

$$
M_{j,k}(z_n)\leq2^{-(n+1)}
\quad\text{for all }j,k,
\qquad F(z_n)>n.
$$

The measure $z=\sum_n z_n$ belongs to $\mathcal A$, because each tilted moment is bounded by the convergent geometric series. For every $n$, write $z=z_n+q_n$ with $q_n\in\mathcal A$. Positivity implies

$$
F(z)\geq F(z_n)>n,
$$

contradicting finiteness.

Only finite additivity of $F$ enters this argument. The countable sum constructs a single dominating measure.

This is `geometric_domination` and `bounded_unit_moments`.

### Small-support estimates

Fix a state $i$. On the unit ball,

$$
w_j(x)\|x\|^k\leq e^2w_i(x)
$$

for every $j,k$. The boundedness principle, applied to positive functionals of the form $p\mapsto L(v*p)$, controls the terms in (6). Consequently, there exists $B_i<\infty$ such that

$$
|D_i(p)|\leq B_i h_i(p)
$$

whenever $p$ is supported in the unit ball.

If $p$ is supported in the ball of radius $1/N$, its $N$-fold convolution is supported in the unit ball. Iterating (7) gives

$$
D_i(p^{*N})=Nh_i(p)^{N-1}D_i(p).
$$

Applying the unit-ball estimate and cancelling the mass factor gives

$$
\boxed{
|D_i(p)|\leq\frac{B_i}{N}h_i(p).
}
\tag{9}
$$

The zero-mass case is immediate.

For point masses, define

$$
a_i(x)=\frac{D_i(\delta_x)}{w_i(x)}.
$$

Equation (7) and $\delta_x*\delta_y=\delta_{x+y}$ imply

$$
a_i(x+y)=a_i(x)+a_i(y).
$$

Equation (9) implies continuity at zero. Hence $a_i$ is a continuous real-linear functional on $V$, by rational homogeneity and approximation of real scalars by rationals.

The declarations are `statePart_unit_bound`, `leibniz_pow`, `statePart_small_bound`, and `continuous_point_slope`.

## 7. From point masses to arbitrary distributions

The point-mass calculation suggests

$$
D_i(p)=\int_V a_i(x)w_i(x)\,p(dx).
\tag{10}
$$

Establishing this for diffuse and unbounded laws requires additional work.

Define the discrepancy

$$
R(p)=D_i(p)-\int_Va_i(x)w_i(x)\,p(dx).
$$

The integral is finite because $a_i$ is linear and the first tilted norm moment exists.

Suppose $p$ is supported in a sufficiently small ball around $x$. Translate it to the origin by setting $q=\delta_{-x}*p$. Equation (7) gives

$$
D_i(p)-h_i(p)a_i(x)=w_i(x)D_i(q).
$$

Using (9), we obtain, uniformly in the center $x$,

$$
|D_i(p)-h_i(p)a_i(x)|
\leq\frac{\varepsilon}{2}h_i(p)
$$

when the radius is sufficiently small. Linearity and continuity give the corresponding estimate for the integral. Therefore

$$
|R(p)|\leq\varepsilon h_i(p).
\tag{11}
$$

For bounded support, compactness of closed balls in finite-dimensional $V$ provides a finite cover by such small balls. Successive measurable restrictions produce a disjoint partition. Adding (11) across the partition gives the same estimate for the entire measure. Since $\varepsilon>0$ is arbitrary, $R(p)=0$.

For unbounded support, the explicit expression (6) and positivity of $L$ provide a finite nonnegative additive majorant $F$ satisfying

$$
|R(p)|\leq F(p).
$$

Indeed, one can use the sum of the positive terms bounding the absolute value in (6), together with the integral of $|a_i|$.

Define the radial measure

$$
p^\sharp(dx)=\|x\|p(dx).
$$

It belongs to $\mathcal A$, since its moment of order $k$ is the corresponding moment of $p$ of order $k+1$.

Let $v_N$ be the restriction of $p$ to $\{\|x\|>N\}$. The bounded-support result implies $R(p)=R(v_N)$. Moreover, $p^\sharp$ dominates $Nv_N$ as a measure. Thus

$$
N|R(p)|
\leq NF(v_N)
\leq F(p^\sharp)<\infty.
$$

The right-hand side is independent of $N$. Hence $R(p)=0$, proving (10).

This argument is formalized in `statePart_near`, `finite_ball_estimate`, `zero_of_local_bound`, `radialLaw`, `zero_of_inside_zero`, and `statePart_eq_integral`.

Combining (8) and (10), then returning to the original signals, yields

$$
C(\mu)=\sum_i\mathbb E_{\mu_i}[a_i(X)].
\tag{12}
$$

The linear functionals are fixed across experiments. This is `experiment_integral_price`.

## 8. Ordered coefficients and their signs

For each $j$, define the vector

$$
b_j(k)=\mathbf 1_{\{o=j\}}-\mathbf 1_{\{k=j\}}.
$$

Whenever $x_o=0$, direct coordinatewise calculation gives

$$
x=\sum_{j\ne i}(x_i-x_j)b_j.
$$

Applying $a_i$ and defining $\beta_{ij}=a_i(b_j)$ for $j\ne i$, equation (12) becomes

$$
C(\mu)=\sum_{i\ne j}\beta_{ij}
\mathbb E_{\mu_i}[\ell_{ij}].
$$

At this stage the coefficients are real. The declarations `reference_basis_expansion`, `reference_slope_expansion`, and `signed_representation` establish this conclusion.

### Why every coefficient must be nonnegative

Write

$$
A_i(x)=\sum_{j\ne i}\beta_{ij}(x_i-x_j).
$$

The signed formula defines an additive homogeneous functional

$$
V_\beta(p)=\sum_i\int w_i(x)A_i(x)\,p(dx)
$$

on arbitrary positive coordinate measures.

Apply the earlier balancing correction to $\delta_x$. Its corrected measure is a positive multiple of a normalized law, and therefore has nonnegative $V_\beta$. Multiplying the resulting inequality by $e^{x_o}$ yields constants $r_i=V_\beta(c_i)$ satisfying

$$
0\leq\sum_i e^{x_i}\bigl(A_i(x)+r_i\bigr)
\qquad\text{for every }x\in V.
\tag{13}
$$

Fix a column $j$ and any strictly positive weight vector $v$. Substitute

$$
x_k=\log v_k-t\mathbf 1_{\{k=j\}},
\qquad t\geq0.
$$

For $i\ne j$, the exponential weight remains $v_i$, while $A_i(x)$ has slope $\beta_{ij}$ in $t$. The $j$-th row has the form

$$
v_je^{-t}(b+tc),
$$

which is bounded above uniformly over $t\geq0$.

Consequently, (13) would fail for sufficiently large $t$ if

$$
\sum_{i\ne j}v_i\beta_{ij}<0.
$$

Thus this weighted sum is nonnegative for every strictly positive $v$. Increasing any one weight without bound, while fixing the others at one, proves

$$
\beta_{ij}\geq0
\qquad(i\ne j).
$$

This is the argument of `LogLaw.exp_test`, `suppressed_row_slope`, `nonneg_of_positive_weights`, and `represented_rate_nonnegative`.

Uniqueness follows from the same test. If $\beta$ and $\gamma$ represent the same cost, their difference represents zero on every normalized law. Applying the sign argument to both differences gives $\beta_{ij}-\gamma_{ij}\geq0$ and its reverse. Hence every off-diagonal coefficient agrees (`represented_rate_unique`).

## 9. Converse and economic example

Each ordered divergence is finite by the moment assumptions. It is nonnegative because

$$
e^{-\ell_{ij}}\geq1-\ell_{ij},
\qquad
\mathbb E_{\mu_i}[e^{-\ell_{ij}}]=1.
$$

It is posterior invariant as well. If $\pi$ denotes the posterior distribution under the uniform prior, Bayes' rule gives

$$
D_{\mathrm{KL}}(\mu_i\Vert\mu_j)
=n\int b_i\log\frac{b_i}{b_j}\,\pi(db).
$$

Conditional independence adds log-likelihood ratios, and dilution multiplies their expected values by the probability of running the experiment. Every nonnegative weighted sum therefore satisfies all three axioms.

The converse is `axioms_of_representation`, with explicit examples supplied by `rateCost_axioms`.

### Example — asymmetric costs of discrimination

Take two states and a binary signal with laws

$$
\mu_1=(3/4,1/4),
\qquad
\mu_2=(1/2,1/2).
$$

Then

$$
D_{\mathrm{KL}}(\mu_1\Vert\mu_2)
=\frac34\log3-\log2,
$$

and

$$
D_{\mathrm{KL}}(\mu_2\Vert\mu_1)
=\log2-\frac12\log3.
$$

With $\beta_{12}=2$ and $\beta_{21}=1$, the cost is

$$
C(\mu)=\log(3/2).
$$

Two conditionally independent observations cost $2\log(3/2)$. Running one observation with probability $1/3$ costs $\frac13\log(3/2)$.

The asymmetry permits different marginal prices for evidence favoring the two states. The axioms impose no symmetry requirement.

## 10. Scope, attribution and limitations

The economic conclusion depends materially on the **full finite-moment domain**. Geometric repetitions, dominating sums of measures, and radial reweighting are all used to construct admissible auxiliary laws. The argument does not establish the same conclusion on an arbitrary restricted domain, including a domain consisting solely of finite-support experiments.

The working formulation also specifies the meaning of Blackwell equivalence through equality of posterior distributions under the uniform prior. The proof establishes the characterization under precisely that convention. It does not separately prove equivalence between posterior-law equality and mutual garbling on completely arbitrary measurable spaces.

No monotonicity assumption under strict Blackwell dominance enters the necessity argument. No continuity assumption on the economic cost enters it either. The continuity needed for the auxiliary linear functionals is derived from positivity, finiteness and convolution.

The question and its economic motivation are attributed to Pomatto, Strack and Tamuz. The particular argument presented here follows the supplied FE-232 Lean development and its theorem `resolution`. This is an exposition of that development, without a claim of historical priority or Comparator replay.

The substantive lesson is that the domain itself supplies considerable regularity. A cost defined finitely and nonnegatively on every admissible experiment must remain compatible with geometric repetition, concentration of signals, and the reweighting of arbitrarily distant likelihood realizations. Together with the three economic axioms, these requirements determine the ordered log-likelihood-ratio representation.

### Prior work and verification

[Luciano Pomatto, Philipp Strack and Omer Tamuz](https://arxiv.org/pdf/1812.04211v4#page=40) established the characterization with continuity and asked whether that axiom was necessary. Their Appendix H treats the bounded binary case with monotonicity. [Davide Bordoli and Ryota Iijima](https://arxiv.org/html/2509.00229v1#A3.SS3.SSS3) treated bounded experiments with finitely many states under monotonicity.

**Earlier FrontierEcon result.** [FE001](https://frontierecontheory.com/#p1) allowed unbounded likelihood ratios but required Blackwell monotonicity. FE232 only requires equal costs for Blackwell-equivalent experiments. The same characterization follows from weaker assumptions.

The [October 2026 revision by Bordoli and Iijima](https://drive.google.com/file/d/1mNnJhvVGjMtfa8_3rBzgpmMokn4l-tyb/view?usp=sharing) retains the bounded domain and monotonicity assumption. For a related characterization by monotone derivations on finite matrices, see [Farooq, Fritz, Haapasalo and Tomamichel, Proposition 14](https://arxiv.org/pdf/2301.07353#page=20).

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.
