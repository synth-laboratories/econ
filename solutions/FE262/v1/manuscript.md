# FE-262 — Failure of stationary uniqueness at small discounts
### A fixed-primitives counterexample in heterogeneous evolutionary mean field games

*Research note · Offline analysis*

## 1. The question and the result

Does sufficiently patient behavior ensure uniqueness of a stationary mean field equilibrium when the economic primitives are held fixed?

The answer is **no under the stated pilot assumptions**. There exists a single admissible game with two distinct stationary solution pairs at arbitrarily small positive discount rates. The initial distribution, utility function, utility bound, action space, and type space remain unchanged throughout the construction.

The counterexample exploits the interaction between two equilibrium conditions. The stationary distribution responds to differences in individual values, while individual values depend on opportunities to move toward actions with higher values. Population-dependent utility allows these conditions to support two different self-consistent distributions at the same discount rate.

One equilibrium is balanced between two actions and features complete indifference. The other places a larger share of the population on the more valuable action. Along the second equilibrium branch, the value difference shrinks as the discount approaches zero, but the population remains increasingly concentrated on the preferred action.

The proof is constructive and algebraic. It verifies both stationary equations on their full required domains, including actions receiving zero probability.

## 2. Economic environment

### 2.1 Actions, types, and population distributions

Agents have types $y\in I=[0,1]$ and occupy actions $x\in\Omega=[0,1]$. A population profile

$$
m=(m_y)_{y\in I}
$$

assigns a Borel probability measure on the action space to each type. The distribution $m_y$ describes the population shares associated with the different actions within type $y$.

The model requires continuity of this assignment in total variation. For a finite signed Borel measure $\lambda$, use the convention

$$
\|\lambda\|_{\mathrm{TV}}
=
\sup_{\substack{f\text{ Borel}\\ |f|\leq 1}}
\left|\int_\Omega f\,d\lambda\right|.
$$

For families of signed measures, define

$$
\|m-n\|_{\mathrm{F}}
=
\sup_{y\in I}\|m_y-n_y\|_{\mathrm{TV}}.
$$

There is no factor of one-half in either definition.

The initial profile $\mu^0$ is fixed and satisfies the same probability and continuity requirements. It provides the reference distribution entering the stationary population equation.

The corresponding Lean declarations are `Action`, `Agent`, `BorelTest`, `tvDistance`, `familyTV`, and `Profile`.

### 2.2 Utility and discounting

The instantaneous utility function is

$$
U:\Omega\times I\times\mathcal B_2\longrightarrow[0,M],
$$

where $M>0$ is finite and

$$
\mathcal B_2
=
\left\{\nu:
\sup_{y\in I}\|\nu_y\|_{\mathrm{TV}}\leq 2
\right\}
$$

is the prescribed ball of families of finite signed measures.

Utility must have a common continuous, nondecreasing modulus of continuity in action and type, vanishing at zero. It must also be uniformly Lipschitz in the population argument under the family norm.

These conditions permit substantial population feedback. In particular, the assumptions impose no monotonicity restriction on the way an agent's utility responds to changes in the population.

A primitive specification consists of

$$
G=(\mu^0,U,M)
$$

together with the required regularity properties. The discount rate $\delta>0$ is subsequently chosen.

This separation is important. A family of counterexamples obtained by changing the utility function whenever the discount changes would leave the fixed-primitives question unresolved.

The Lean structure `Primitives` encodes this ordering. Its fields contain no discount parameter.

### 2.3 Stationary equilibrium

A stationary solution at discount $\delta$ consists of a population profile $m$ and a continuous value function

$$
\Phi:\Omega\times I\longrightarrow[0,M].
$$

Define the average value within type $y$ by

$$
A_y=\int_\Omega\Phi(z,y)m_y(dz).
$$

The first equilibrium condition determines the stationary action distribution. For every type $y$ and Borel set $E\subseteq\Omega$,

$$
\boxed{
m_y(E)
=
\int_E
\frac{\delta}
{\delta-\Phi(x,y)+A_y}
\,\mu_y^0(dx).
}
\tag{1}
$$

The denominator must be strictly positive $\mu_y^0$-almost everywhere, and the density must be integrable.

Equation (1) gives an explicit economic relationship between relative values and population shares. An action with value above its type average receives a density greater than one relative to the initial distribution. An action with value below the average receives a density below one.

The literal density formulation also implies $m_y\ll\mu_y^0$. An equilibrium cannot acquire an additional singular component outside the initial distribution.

The second equilibrium condition determines individual values. Writing $[a]_+=\max\{a,0\}$, it requires

$$
\boxed{
\Phi(x,y)
=
U(x,y,m)
+
\frac{1}{2\delta}
\int_\Omega
[\Phi(z,y)-\Phi(x,y)]_+^2
\,m_y(dz).
}
\tag{2}
$$

This equation holds for every action and every type.

The integral captures the continuation benefit associated with opportunities to move toward higher-value actions. Only positive value improvements contribute. The distribution of potential improvements is itself endogenous through $m_y$.

The two equations therefore form a fixed-point problem. Values determine the relative stationary densities, and stationary densities enter both current utility and the continuation benefit.

The declarations `average` and `Solution` encode these conditions, including continuity, bounds, denominator positivity, and integrability.

## 3. The precise uniqueness assertion

Let $\operatorname{Sol}_G^\delta(m,\Phi)$ denote satisfaction of all stationary solution requirements.

The proposition under consideration is

$$
\begin{aligned}
\forall G\quad &\exists d>0\quad
\forall\delta\in(0,d)\quad
\forall(m,\Phi),(n,\Psi),\\
&
\operatorname{Sol}_G^\delta(m,\Phi)
\land
\operatorname{Sol}_G^\delta(n,\Psi)\\
&\qquad\Longrightarrow
\left(\forall y,\ m_y=n_y\right)
\land
\left(\forall x,y,\ \Phi(x,y)=\Psi(x,y)\right).
\end{aligned}
\tag{3}
$$

Its Lean declaration is `EventualUniqueness`.

The threshold may depend on the entire primitive specification. Consequently, observing multiplicity at one particular discount would be insufficient, even if that discount were numerically very small.

To refute (3), it suffices to exhibit a fixed $G^*$ satisfying

$$
\forall d>0\quad
\exists\delta\in(0,d)
\quad\text{with two distinct stationary solutions.}
\tag{4}
$$

The proof establishes precisely this statement. It requires neither a general existence theorem nor a characterization of every stationary equilibrium.

## 4. Constructing the fixed game

Let $D_a$ denote the Dirac probability measure concentrated at action $a$. For $q\in[0,1/2]$, introduce the probability law

$$
\lambda_q=(1-q)D_0+qD_1.
$$

The initial profile is identical across types,

$$
\boxed{\mu_y^0=\lambda_{1/2}
=\frac12D_0+\frac12D_1.}
\tag{5}
$$

Thus each type initially assigns equal mass to the two endpoint actions. The action space remains the entire unit interval.

For a family of signed measures $\nu$, define the population statistic

$$
s(\nu)=
\max\left\{
0,\min\left\{\nu_0(\{1\}),\frac12\right\}
\right\}.
\tag{6}
$$

This statistic observes the mass at action $1$ among agents of type $0$, then projects the resulting number onto $[0,1/2]$.

Define

$$
g(q)=4q(1-2q).
\tag{7}
$$

The fixed utility specification is

$$
\boxed{
U(x,y,\nu)
=
2-g(s(\nu))x
-
(1-2s(\nu))^2x^2.
}
\tag{8}
$$

Set $M=4$.

The economic interpretation is particularly transparent at the endpoints. Writing $s=s(\nu)$,

$$
U(0,y,\nu)=2,
$$

whereas

$$
U(1,y,\nu)=1+4s^2.
$$

Action $0$ delivers a constant instantaneous payoff. Action $1$ becomes more attractive as its population statistic increases, reaching parity with action $0$ at $s=1/2$.

This feedback creates room for two self-consistent outcomes. A balanced population supports indifference, while a population assigning less mass to action $1$ generates an instantaneous payoff disadvantage for that action.

The exact polynomial coefficients will make this feedback consistent with the stationary value equation.

The construction appears in `law`, `clip`, `gap`, `valueAt`, `payoffAt`, and `fixedGame`.

## 5. Verifying admissibility of the primitives

The counterexample must satisfy the regularity assumptions throughout the prescribed signed-measure domain. Verification only along the proposed equilibrium profiles would leave a gap.

### 5.1 Population dependence

The indicator

$$
f_1(x)=\mathbf 1_{\{1\}}(x)
$$

is a Borel function bounded in absolute value by one. Consequently,

$$
\begin{aligned}
|\nu_0(\{1\})-\eta_0(\{1\})|
&=
\left|\int f_1\,d(\nu_0-\eta_0)\right|\\
&\leq \|\nu_0-\eta_0\|_{\mathrm{TV}}\\
&\leq \|\nu-\eta\|_{\mathrm F}.
\end{aligned}
$$

Projection onto a closed interval is nonexpansive. Applying this observation to (6) gives

$$
|s(\nu)-s(\eta)|
\leq\|\nu-\eta\|_{\mathrm F}.
\tag{9}
$$

The use of a particular type is legitimate because the family norm controls deviations at every individual type.

The relevant declarations are `massTest`, `test_le_familyTV`, and `clip_lipschitz`.

### 5.2 Bounds

For $q\in[0,1/2]$,

$$
0\leq g(q)\leq 1,
\qquad
0\leq(1-2q)^2\leq1.
$$

The upper bound on $g$ is conservative but convenient.

For every $x\in[0,1]$,

$$
0\leq 2-g(q)x-(1-2q)^2x^2\leq2.
$$

The proposed utility therefore lies in the required interval $[0,4]$. The prospective affine value function $2-g(q)x$ also lies in this interval.

These estimates correspond to `gap_nonneg`, `gap_le`, and `scalar_bounds`.

### 5.3 Continuity in actions and types

Write

$$
u(q,x)=2-g(q)x-(1-2q)^2x^2.
$$

For $x,z\in[0,1]$,

$$
u(q,x)-u(q,z)
=
\left[g(q)+(1-2q)^2(x+z)\right]\,(z-x).
$$

The bracket lies between zero and three. Hence

$$
|u(q,x)-u(q,z)|\leq3|x-z|.
$$

Utility is independent of the evaluating agent's type. It follows that

$$
|U(x,y,\nu)-U(z,v,\nu)|
\leq3\max\{|x-z|,|y-v|\}.
$$

A common admissible modulus is therefore $\omega(t)=3t$ for nonnegative distances $t$.

This is the content of `payoff_action_lipschitz` and the modulus field of `fixedGame`.

### 5.4 Lipschitz continuity in the population

For $q,r\in[0,1/2]$, direct factorization yields

$$
\begin{aligned}
u(q,x)-u(r,x)
=(q-r)\big[
&(8(q+r)-4)x\\
&+(4-4(q+r))x^2
\big].
\end{aligned}
$$

Because $q+r\in[0,1]$, each coefficient inside the bracket has absolute value at most four. Since $x,x^2\leq1$,

$$
|u(q,x)-u(r,x)|\leq8|q-r|.
$$

Combining this inequality with (9) proves

$$
|U(x,y,\nu)-U(x,y,\eta)|
\leq8\|\nu-\eta\|_{\mathrm F}.
$$

Thus the same uniform Lipschitz constant works over the entire signed ball.

The Lean proof uses `payoff_statistic_lipschitz` to establish this field of `fixedGame`.

The initial profile is a constant family of probability measures, so its total-variation continuity follows immediately. All primitive requirements are now satisfied independently of $\delta$.

## 6. The main idea and the candidate solutions

Consider the following family of stationary candidates, indexed by $q\in(0,1/2]$,

$$
\boxed{
m_y^q=\lambda_q,
\qquad
\Phi_q(x,y)=2-g(q)x.
}
\tag{10}
$$

The parameter $q$ describes the equilibrium mass at action $1$. Its appearance in the candidate value function represents endogenous population dependence.

Every candidate profile is constant across types and hence continuous in total variation. Every candidate value function is jointly continuous in action and type.

Moreover,

$$
s(m^q)=q,
$$

because the mass at action $1$ is exactly $q$ and clipping leaves this number unchanged. Consequently,

$$
U(x,y,m^q)
=
2-g(q)x-(1-2q)^2x^2.
\tag{11}
$$

This identity connects the scalar calculations to the fixed utility function defined on the full population domain.

The strategy behind the construction is to choose an affine value function. Since its highest value occurs at action $0$, the squared positive improvement from an arbitrary action $x$ to action $0$ is proportional to $x^2$. A quadratic term in utility can therefore cancel the continuation benefit exactly.

The remaining task is to ensure that the discount required for this cancellation also generates the desired stationary population weights.

The Lean declarations `constantProfile`, `candidateValue`, `candidate_continuous`, `massTest_law`, and `candidate_utility` establish these preliminary connections.

## 7. The balanced equilibrium

Take $q=1/2$. Then

$$
g(1/2)=0,
\qquad
(1-2q)^2=0.
$$

It follows that

$$
\Phi_{1/2}(x,y)=U(x,y,m^{1/2})=2
$$

for every action and type.

The average value is $A_y=2$. Consequently, for any $\delta>0$, the stationary density equals

$$
\frac{\delta}{\delta-2+2}=1.
$$

Equation (1) therefore reproduces the initial profile.

All actions have equal value, so every positive value improvement is zero. The continuation term in (2) vanishes identically.

We have established that

$$
\boxed{
\left(m_y=\tfrac12D_0+\tfrac12D_1,\ 
\Phi(x,y)=2\right)
}
$$

is a stationary solution at **every positive discount**.

Economically, the balanced distribution sustains the instantaneous payoff equality that makes the population indifferent across all actions.

## 8. The second equilibrium branch

Fix $0<q<1/2$ and select the discount

$$
\boxed{\delta=8(1-q)q^2.}
\tag{12}
$$

This is strictly positive. We now verify that the pair in (10) solves both stationary equations for the same fixed game.

### 8.1 Average value and stationary density

Under the candidate distribution,

$$
\begin{aligned}
A_y
&=(1-q)\Phi_q(0,y)+q\Phi_q(1,y)\\
&=(1-q)2+q(2-g(q))\\
&=2-qg(q).
\end{aligned}
\tag{13}
$$

The stationary density denominator at action $x$ is consequently

$$
\begin{aligned}
D_q(x)
&=\delta-\Phi_q(x,y)+A_y\\
&=\delta+(x-q)g(q).
\end{aligned}
\tag{14}
$$

At action $0$, substitution of (7) and (12) gives

$$
\begin{aligned}
D_q(0)
&=8(1-q)q^2-4q^2(1-2q)\\
&=4q^2.
\end{aligned}
$$

At action $1$,

$$
\begin{aligned}
D_q(1)
&=8(1-q)q^2
+4q(1-q)(1-2q)\\
&=4q(1-q).
\end{aligned}
$$

Both expressions are strictly positive. Moreover, $g(q)\geq0$, so (14) implies

$$
D_q(x)\geq D_q(0)>0
\qquad\text{for every }x\in[0,1].
$$

This proves a stronger positivity property than the almost-everywhere condition required by the model.

The endpoint densities are

$$
\frac{\delta}{D_q(0)}=2(1-q),
\qquad
\frac{\delta}{D_q(1)}=2q.
\tag{15}
$$

Since the initial law assigns probability one-half to each endpoint, reweighting gives exactly the proposed stationary probabilities.

More explicitly, for any Borel set $E$,

$$
\begin{aligned}
\int_E\frac{\delta}{D_q(x)}\,\mu_y^0(dx)
&=
\frac12\,2(1-q)\mathbf1_E(0)
+\frac12\,2q\mathbf1_E(1)\\
&=(1-q)\mathbf1_E(0)+q\mathbf1_E(1)\\
&=m_y^q(E).
\end{aligned}
$$

The density is integrable because it has finite values at both atoms of the initial distribution. Its integral over the full action space is one.

This establishes the literal density equation on every Borel set, with no additional singular component.

The formal argument proceeds through `candidate_average`, `left_density`, `right_density`, `denominator_pos`, `integrable_law`, and `law_density`.

### 8.2 The value equation at every action

Fix an arbitrary $x\in[0,1]$ and type $y$.

The value improvement associated with action $0$ is

$$
\Phi_q(0,y)-\Phi_q(x,y)=g(q)x\geq0.
$$

The corresponding difference for action $1$ is

$$
\Phi_q(1,y)-\Phi_q(x,y)
=g(q)(x-1)\leq0.
$$

Thus only the mass at action $0$ contributes to the continuation benefit. Using the candidate distribution,

$$
\begin{aligned}
&\frac{1}{2\delta}
\int_\Omega
[\Phi_q(z,y)-\Phi_q(x,y)]_+^2
\,m_y^q(dz)\\
&\qquad=\frac{(1-q)g(q)^2x^2}{2\delta}.
\end{aligned}
$$

Substituting the definitions of $g(q)$ and $\delta$ gives

$$
\begin{aligned}
\frac{(1-q)g(q)^2x^2}{2\delta}
&=
\frac{16(1-q)q^2(1-2q)^2x^2}
{16(1-q)q^2}\\
&=(1-2q)^2x^2.
\end{aligned}
\tag{16}
$$

Combining (11) and (16),

$$
\begin{aligned}
&U(x,y,m^q)
+\frac{1}{2\delta}
\int_\Omega
[\Phi_q(z,y)-\Phi_q(x,y)]_+^2m_y^q(dz)\\
&=2-g(q)x-(1-2q)^2x^2
+(1-2q)^2x^2\\
&=2-g(q)x\\
&=\Phi_q(x,y).
\end{aligned}
$$

The quadratic continuation benefit cancels the quadratic utility term exactly.

Crucially, this calculation applies to every interior action $x\in(0,1)$, despite the population assigning those actions zero probability. The value equation is therefore satisfied on the entire action-type square.

The central algebraic declaration is `scalar_value_equation`. The theorem `branch_solution` combines it with the measure identities, continuity, bounds, and positivity conditions to construct a complete stationary solution.

## 9. Arbitrarily small discounts and the contradiction

Let $d>0$ be any proposed uniqueness threshold for the fixed game.

Choose

$$
q=\min\left\{\frac14,\frac d8\right\},
\qquad
\delta=8(1-q)q^2.
\tag{17}
$$

Then

$$
0<q\leq\frac14<\frac12.
$$

Furthermore, since $q<1$ and $q\leq d/8$,

$$
0<\delta\leq8q^2<8q\leq d.
$$

At this single discount, Sections 7 and 8 provide two stationary solutions,

$$
(m^{1/2},\Phi_{1/2})
\quad\text{and}\quad
(m^q,\Phi_q).
$$

Their distributions differ at every type. In particular,

$$
m_y^q(\{1\})=q
<
\frac12
=m_y^{1/2}(\{1\}).
$$

The two solution pairs therefore violate the equality required by (3).

Because $d>0$ was arbitrary, no sufficiently small positive threshold can restore uniqueness for this fixed game.

The formal selection of the discount appears in `small_branches`. The theorem `distinct_laws` separates the probability measures using the singleton mass test. Finally, `resolution` applies the hypothesized uniqueness property to `fixedGame` and derives the contradiction.

Hence

$$
\boxed{\neg\operatorname{EventualUniqueness}.}
$$

## 10. An exact numerical example

Take $q=1/4$. The second-branch discount is

$$
\delta=8\left(\frac34\right)\left(\frac14\right)^2
=\frac38.
$$

At this discount, the two stationary solutions have the following characteristics.

| Quantity | Balanced solution | Second solution |
|---|---:|---:|
| Mass at action $0$ | $1/2$ | $3/4$ |
| Mass at action $1$ | $1/2$ | $1/4$ |
| Value function | $2$ | $2-x/2$ |
| Average value | $2$ | $15/8$ |
| Density at action $0$ | $1$ | $3/2$ |
| Density at action $1$ | $1$ | $1/2$ |

For the second solution, instantaneous utility is

$$
U(x,y,m^{1/4})=2-\frac{x}{2}-\frac{x^2}{4}.
$$

Consider the unoccupied interior action $x=1/2$. Its instantaneous utility is $27/16$, and its continuation benefit is $1/16$. Their sum is

$$
\frac{27}{16}+\frac1{16}
=\frac74
=\Phi_{1/4}(1/2,y).
$$

This example illustrates the full-domain value calculation in exact arithmetic. The proof of arbitrarily small discount multiplicity comes from (17).

## 11. Economic interpretation

The construction highlights a distinction between the convergence of individual values and the convergence of equilibrium distributions.

Along the second branch, as $q\downarrow0$,

$$
\delta=8(1-q)q^2\longrightarrow0
$$

and the endpoint value difference satisfies

$$
\Phi_q(0,y)-\Phi_q(1,y)
=4q(1-2q)\longrightarrow0.
$$

Indeed, $\Phi_q$ converges uniformly to the constant value function $2$ of the balanced equilibrium.

The stationary population behaves differently. The second branch converges to $D_0$, while the balanced branch remains at $\lambda_{1/2}$. Under the stated total-variation convention,

$$
\|\lambda_q-\lambda_{1/2}\|_{\mathrm{TV}}
=1-2q\longrightarrow1.
$$

Thus the two equilibrium value functions become arbitrarily close while their associated population distributions remain substantially separated.

The reason lies in the discount-sensitive stationary density. A shrinking value difference can still generate a large redistribution when the discount shrinks sufficiently quickly. At the same time, the factor $1/(2\delta)$ amplifies squared improvement opportunities in the value equation.

The fixed utility function coordinates these two effects. Patient agents can have nearly identical continuation-adjusted values across actions even when instantaneous utility differences and population imbalances remain economically significant.

This mechanism explains why regularity and boundedness alone do not deliver the proposed uniqueness conclusion.

## 12. Scope, limitations, and attribution

### Scope of the counterexample

The principal interpretive ambiguity concerns the word *heterogeneous*. The pilot formulation permits type-dependent primitives and distributions but does not require genuine variation across types. The constructed game belongs to this admissible class because its type-independent utility evaluations and constant profiles satisfy every stated regularity condition.

The population statistic does distinguish a particular type. Such evaluation is continuous under the prescribed supremum norm over types.

Additional assumptions could materially change the question. The present construction leaves open formulations requiring genuine cross-type variation, atomless initial distributions, full-support initial laws, dependence exclusively through type-averaged populations, or suitable monotonicity conditions on population feedback.

The counterexample also establishes no equilibrium selection or dynamic stability result. It demonstrates multiplicity of stationary solutions and does not classify all possible equilibria.

### Formal correspondence and evidentiary limits

The supplied Lean development represents signed measures extensionally through integrals against bounded Borel tests, with a difference of two finite positive measures witnessing each representation. This is mathematically consistent with the conventional signed-measure domain through the decomposition of finite signed measures into positive and negative parts.

The source does not supply a separate formal equivalence theorem between these representations. The mathematical justification of that correspondence is therefore part of the interpretation of the formalization.

An offline Lean replay of the submitted file passed. The axiom check for `resolution` reported only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](review/decision.md) for its scope. This example uses exact identities throughout.

### Attribution

The underlying economic setting is attributed to Hidekazu Yoshioka, Motoh Tsujimura, and Tomohiro Tanaka, *Non-exchangeable evolutionary and mean field games and their applications* (2025, journal volume 2026), particularly §2.1, §3.3, equations (24)–(25), Remark 6, and §5, p. 29.

[Source paper, arXiv:2506.02644, p. 29](https://arxiv.org/pdf/2506.02644#page=29)

FE-262 is the supplied fixed-primitives, small-discount adaptation of that setting. This exposition presents the particular counterexample encoded in the supplied `FE262` development and its theorem `resolution`. It makes no priority claim concerning the broader literature.

**Conclusion.** Under the exact pilot assumptions, a single fixed admissible game admits distinct stationary solution pairs at arbitrarily small positive discounts. The proposed eventual at-most-one property is false.
