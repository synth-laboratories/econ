# FE-189 · Multiple stationary Bayesian equilibria on a fixed observation network

*Private research exposition*

## 1. Question and result

Consider a society in which successive cohorts of agents learn about a changing economic fundamental. Each agent receives a private signal and observes the estimates reported by selected members of earlier cohorts. Agents understand the information structure and use Bayes’ rule. The observation network remains fixed over time.

Does every such network admit exactly one stationary linear equilibrium?

The question is motivated by Krishna Dasaratha, Benjamin Golub and Nir Hak (2023), [*Learning from Neighbors about a Changing State*](https://bengolub.net/wp-content/uploads/2021/11/LNCS3.pdf#page=11), and the equilibrium concept associated with Proposition 1. We study the stationary conditional-mean formulation specified in FE-189, allowing directed observation networks and unrestricted real linear coefficients.

**Theorem.** There exists a fixed directed observation network with 8,000 locations, memory one, strictly positive private-signal noise variances and state persistence $\rho=1/20$ that admits at least three distinct stationary linear Bayesian equilibria. All three equilibria can be constructed on the same probability space, with exactly the same state process and primitive shocks. At every date and every location in one designated sector, their induced estimates are pairwise distinct up to almost-sure equality.

Consequently, universal uniqueness fails under the specified formulation.

Conditional expectation is unique once the information sigma-algebra is fixed. Here the network determines which predecessors an agent observes, while the random variables reported by those predecessors depend on their equilibrium strategies. Different equilibria can therefore generate different information sigma-algebras even when every primitive shock is held fixed.

The economic mechanism is endogenous variation in the informational content of observed actions. An agent’s report combines information about the current state with information inherited from earlier cohorts. Averaging reports across many agents reduces independent private noise while preserving their common inherited information. The importance of this inherited component can differ substantially across equilibria.

Heterogeneity in private-signal precision creates an additional opportunity for inference. Different groups transmit inherited information with different coefficients. Agents observing both groups can exploit these differences by assigning a negative regression coefficient to one group’s reports, partially removing correlated inherited information from the other group’s reports. The resulting informational feedback supports several internally consistent configurations of Bayesian behavior.

The proof constructs equilibria through a scalar fixed-point problem. Three further arguments are indispensable. Each candidate fixed point must generate a well-defined stationary stochastic process, its proposed covariance structure must be verified under that process, and its reports must be optimal given every individual observation available to an agent.

The supplied Lean development uses the namespace `FE189` and concludes with the global theorem `resolution`. Appendix A describes the probability-space construction. Appendix B provides a correspondence between the mathematical argument and the principal Lean declarations. Appendix C explains how to reproduce the supplementary numerical bounds.

## 2. Economic environment

Time is indexed by $t\in\mathbb Z$. The fundamental follows the stationary Gaussian autoregression

$$
\theta_t=\rho\theta_{t-1}+u_t,
\qquad
u_t\sim N(0,1),
$$

where innovations are independent across dates and independent of the preceding state. Set

$$
\rho=\frac1{20},
\qquad
V=\operatorname{Var}(\theta_t)
=\frac1{1-\rho^2}
=\frac{400}{399}.
$$

The population consists of four sectors $A,B,C,D$, each containing $N=2000$ locations. A location is a pair $(i,j)$, where $i$ denotes its sector and $j\in\{1,\ldots,N\}$.

At each date, a new agent at location $(i,j)$ receives the signal

$$
s_{ij,t}=\theta_t+\varepsilon_{ij,t},
\qquad
\varepsilon_{ij,t}\sim N(0,\sigma_i^2).
$$

All private errors are mutually independent across locations and dates and independent of the state innovations.

The network and private variances are given in the following table.

| Sector | Locations | Private variance $\sigma_i^2$ | Observes all preceding reports in |
|---|---:|---:|---|
| $A$ | 2,000 | 120 | $C,D$ |
| $B$ | 2,000 | 360 | $C,D$ |
| $C$ | 2,000 | 520 | $A$ |
| $D$ | 2,000 | 520 | $B$ |

Every observation concerns date $t-1$. Agents in $A$ and $B$ each observe 4,000 individual reports, while agents in $C$ and $D$ each observe 2,000.

Write $S_i$ for the set of sectors observed by sector $i$. Given a report process $a$, the agent’s information sigma-algebra is

$$
\mathcal I_{ij,t}(a)
=
\sigma\!\left(
s_{ij,t},
\{a_{kl,t-1}:k\in S_i,\ 1\leq l\leq N\}
\right).
$$

The dependence on $a$ makes explicit how equilibrium behavior enters the information structure.

The agent chooses a real-valued estimate $a_{ij,t}$ to minimize expected squared error. The equilibrium optimality condition is

$$
a_{ij,t}
=\mathbb E[\theta_t\mid\mathcal I_{ij,t}(a)]
\quad\text{almost surely}.
$$

This characterization follows from the conditional squared-error decomposition. For a fixed information sigma-algebra $\mathcal I$, let

$$
m=\mathbb E[\theta_t\mid\mathcal I].
$$

Then every square-integrable, $\mathcal I$-measurable estimate $a'$ satisfies

$$
\begin{aligned}
\mathbb E[(\theta_t-a')^2\mid\mathcal I]
={}&\mathbb E[(\theta_t-m)^2\mid\mathcal I]\\
&+(a'-m)^2.
\end{aligned}
$$

Thus the conditional mean is uniquely optimal up to almost-sure equality for the given information set.

A stationary linear equilibrium additionally requires a time-invariant linear decision rule at each location and strict joint stationarity of the state, primitive shocks and reports. Linear coefficients may be arbitrary real numbers. In particular, an agent may assign negative coefficients to observed reports.

The formal definition represents an agent’s information by a finite vector containing the private signal and the preceding report profile, with unobserved entries replaced by zeros. This representation generates exactly the information available to the agent.

The formal conditional-mean requirement uses the defining integral property of conditional expectation. The report must agree almost surely with a measurable function of the observation vector, and its integral must agree with that of the state on every event generated by that vector. Both the state and report must be integrable.

For the remainder of the exposition, we suppress the dependence of $\mathcal I_{ij,t}$ on the candidate report process whenever the process is clear from context.

## 3. The social projection and the private update

Throughout the provisional covariance calculations, we seek causal solutions in which every inherited projection is generated by primitive shocks dated no later than the projection itself. Section 7 constructs such solutions and verifies their moments.

This assumption is important on a doubly infinite timeline. Stationarity alone does not establish that an inherited projection is independent of future innovations.

Begin with a hypothetical centered social projection $X_{t-1}$ of the preceding state, constructed from reports at date $t-1$. Suppose its explained variance is $g$, so that

$$
\operatorname{Var}(X_{t-1})
=\operatorname{Cov}(X_{t-1},\theta_{t-1})
=g.
$$

The equality of these moments is the familiar projection identity. Necessarily $0\leq g\leq V$.

Causality and independence of fresh shocks give

$$
\operatorname{Cov}(X_{t-1},u_t)=0
$$

and hence

$$
\operatorname{Cov}(X_{t-1},\theta_t)
=\rho g.
$$

The candidate social prediction of the current state is $\rho X_{t-1}$. Its prediction-error variance is

$$
\begin{aligned}
L(g)
&=\operatorname{Var}(\theta_t-\rho X_{t-1})\\
&=V-\rho^2g.
\end{aligned}
$$

Since $V=1+\rho^2V$,

$$
L(g)\geq1
\qquad (0\leq g\leq V).
$$

The innovation in the fundamental therefore places a positive lower bound on uncertainty even when the preceding state is perfectly inferred.

Combining the social prediction with the private signal gives the candidate Bayesian estimate

$$
a_{ij,t}
=w_i(g)s_{ij,t}
 +(1-w_i(g))\rho X_{t-1},
$$

where

$$
w_i(g)=\frac{L(g)}{L(g)+\sigma_i^2}.
$$

Indeed, the private signal relative to the social prediction has variance $L(g)+\sigma_i^2$, and its covariance with the prediction error is $L(g)$. These formulas use the independence of the fresh private error from both the state and the inherited projection.

Define

$$
b_i(g)=\frac{\rho\sigma_i^2}{L(g)}.
$$

The identity

$$
w_i(g)b_i(g)=(1-w_i(g))\rho
$$

allows the estimate to be written as

$$
a_{ij,t}
=w_i(g)\bigl(\theta_t+b_i(g)X_{t-1}
                     +\varepsilon_{ij,t}\bigr).
$$

Because $w_i(g)>0$, an observer who knows the strategy can divide the sector-average report by its private-signal coefficient. The resulting normalized average is

$$
Y_{i,t}
=\theta_t+b_i(g)X_{t-1}+\bar\varepsilon_{i,t},
$$

where

$$
\bar\varepsilon_{i,t}
=\frac1N\sum_{j=1}^N\varepsilon_{ij,t},
\qquad
n_i:=\operatorname{Var}(\bar\varepsilon_{i,t})
=\frac{\sigma_i^2}{N}.
$$

In this example,

$$
(n_A,n_B,n_C,n_D)
=\left(\frac3{50},\frac9{50},
       \frac{13}{50},\frac{13}{50}\right).
$$

This normalization exposes the informational trade-off. Averaging substantially reduces independent private noise. The common inherited estimate survives averaging intact, and its coefficient depends on the sector’s signal precision and the quality of social information.

The variance of the inherited component in the normalized report is

$$
b_i(g)^2g.
$$

This quantity will be particularly useful for understanding the differences between equilibria.

### Notation for the network construction

| Symbol | Interpretation |
|---|---|
| $Y_{i,t}$ | Normalized average report from sector $i$ |
| $X_t$ | Projection of $\theta_t$ inferred jointly from $C,D$ |
| $Z_{A,t},Z_{B,t}$ | Projections of $\theta_t$ inferred separately from $A,B$ |
| $g$ | Explained variance of $X_t$ |
| $h_A,h_B$ | Explained variances of $Z_{A,t},Z_{B,t}$ |
| $H$ | Covariance between the intermediate projections |
| $k_A,k_B$ | Single-group regression coefficients |
| $r_A,r_B$ | Paired regression coefficients on $Y_C,Y_D$ |
| $q$ | Two-period feedback coefficient |

## 4. Closing the network through two regressions

Sectors $A$ and $B$ observe identical groups. We seek equilibria in which they use the same social projection $X_{t-1}$. Their different private variances nevertheless generate different reports.

The network transmits inherited information around a two-period cycle. Its timing is summarized by

$$
X_{t-2}
\longrightarrow
\begin{cases}
Y_{A,t-1}\longrightarrow Z_{A,t-1}\\
Y_{B,t-1}\longrightarrow Z_{B,t-1}
\end{cases}
\longrightarrow
\begin{cases}
Y_{C,t}\\
Y_{D,t}
\end{cases}
\longrightarrow X_t.
$$

The projection $X_{t-2}$ enters the reports of $A$ and $B$ at date $t-1$. Those reports determine the intermediate projections used by $C$ and $D$ at date $t$. Their reports then determine $X_t$.

The scalar parameter $g$ represents the explained variance of the projection at the beginning of this cycle. In a stationary solution, the projection produced at the end of the cycle must reproduce that explained variance.

For now, $g\in[0,V]$ is a trial parameter. The following calculations describe the moments required by the proposed symmetric construction. Section 7 verifies that the constructed processes possess these moments.

### 4.1. What $C$ and $D$ learn

For $i\in\{A,B\}$, define

$$
B_i(g)=V+\rho b_i(g)g
$$

and

$$
T_i(g)
=V+\bigl(2\rho b_i(g)+b_i(g)^2\bigr)g+n_i.
$$

These are the proposed covariance of $Y_{i,t}$ with $\theta_t$ and the proposed variance of $Y_{i,t}$, respectively. We use $T_i$ for the variance denominator denoted by `D` in the Lean source.

The single-observation regression coefficient and explained variance are

$$
k_i(g)=\frac{B_i(g)}{T_i(g)},
\qquad
h_i(g)=\frac{B_i(g)^2}{T_i(g)}.
$$

Define the intermediate projections

$$
Z_{A,t}=k_A(g)Y_{A,t},
\qquad
Z_{B,t}=k_B(g)Y_{B,t}.
$$

These supply the social information used by sectors $C$ and $D$, respectively, at date $t+1$.

The denominators are strictly positive. Moreover,

$$
VT_i(g)-B_i(g)^2
=L(g)g\,b_i(g)^2+Vn_i>0.
$$

Consequently,

$$
0\leq h_i(g)<V,
$$

so these intermediate explained variances are legitimate inputs to the private-update formulas.

The Lean declaration `h_mem` establishes the closed-interval inclusion $h_i(g)\in[0,V]$. The strict upper bound follows immediately from `projection_slack` and the positivity of $Vn_i$.

The regression identities

$$
k_iT_i=B_i,
\qquad
k_iB_i=h_i,
\qquad
k_i^2T_i=h_i
$$

give the proposed moments

$$
\operatorname{Var}(Z_{i,t})
=\operatorname{Cov}(Z_{i,t},\theta_t)
=h_i.
$$

The two intermediate projections are correlated. Their proposed covariance is

$$
\begin{aligned}
H(g)
={}&k_A(g)k_B(g)\\
&\times\left[
V+\bigl\{\rho(b_A(g)+b_B(g))
+b_A(g)b_B(g)\bigr\}g
\right].
\end{aligned}
$$

The shared state and inherited projection generate this covariance. The independent sector-average errors contribute no cross term.

### 4.2. What $A$ and $B$ learn in return

Since $C$ and $D$ have identical private variances, define

$$
p_A(g)=b_C(h_A(g)),
\qquad
p_B(g)=b_C(h_B(g)).
$$

The second expression also equals $b_D(h_B(g))$.

The normalized reports of these sectors are

$$
\begin{aligned}
Y_{C,t}&=\theta_t+p_A(g)Z_{A,t-1}
                        +\bar\varepsilon_{C,t},\\
Y_{D,t}&=\theta_t+p_B(g)Z_{B,t-1}
                        +\bar\varepsilon_{D,t}.
\end{aligned}
$$

Suppress the argument $g$ temporarily. The proposed covariance vector between the current state and these observations is

$$
v=
\begin{pmatrix}
v_A\\
v_B
\end{pmatrix}
=
\begin{pmatrix}
V+\rho p_Ah_A\\
V+\rho p_Bh_B
\end{pmatrix}.
$$

Their proposed covariance matrix is

$$
M=
\begin{pmatrix}
d_A&o\\
o&d_B
\end{pmatrix},
$$

with

$$
d_i=V+(2\rho p_i+p_i^2)h_i+n_C
$$

and

$$
o=V+\rho(p_Ah_A+p_Bh_B)+p_Ap_BH.
$$

Here the indices $A$ and $B$ identify the two paths through the network. The first path passes through $A$ and then $C$, while the second passes through $B$ and then $D$.

The paired regression takes the form

$$
X_t=r_A Y_{C,t}+r_B Y_{D,t},
\qquad
\begin{pmatrix}r_A\\r_B\end{pmatrix}=M^{-1}v.
$$

Writing

$$
\Delta=d_Ad_B-o^2,
$$

its coefficients are

$$
r_A=\frac{v_Ad_B-v_Bo}{\Delta},
\qquad
r_B=\frac{v_Bd_A-v_Ao}{\Delta}.
$$

Section 6 establishes that $\Delta>0$ throughout the trial interval.

The corresponding normal equations are

$$
r_Ad_A+r_Bo=v_A,
\qquad
r_Ao+r_Bd_B=v_B.
$$

The explained variance generated by this regression is

$$
\begin{aligned}
F(g)
&=v^\top M^{-1}v\\
&=\frac{v_A^2d_B+v_B^2d_A-2v_Av_Bo}{\Delta}.
\end{aligned}
$$

Within the proposed symmetric construction, covariance consistency requires

$$
\boxed{F(g)=g.}
$$

We subsequently show that every interior solution generates a stationary Bayesian equilibrium. The construction does not establish that every stationary linear equilibrium on this network must arise from this scalar equation.

## 5. Three solutions of the covariance equation

Define the determinant-cleared discrepancy

$$
G(g)=v_A^2d_B+v_B^2d_A-2v_Av_Bo-g\Delta.
$$

This is `gap` in the Lean source.

All the functions entering $G$ are continuous on $[0,V]$. The lower bound on $L$, positivity of $T_i$, and inclusion $h_i(g)\in[0,V]$ ensure that every intermediate division is well-defined.

### 5.1. Exact sign changes

The following exact rational inequalities follow by substitution.

| Trial value $g$ | Rational bounds on $G(g)$ | Sign |
|---|---:|:---:|
| $0$ | $604<G(g)<605$ | $+$ |
| $1/50$ | $-40<G(g)<-39$ | $-$ |
| $1/5$ | $4<G(g)<5$ | $+$ |
| $400/399$ | $-14<G(g)<-13$ | $-$ |

For example,

$$
G(0)=\frac{940716634124800}{1556687914929}>0.
$$

The supplied Lean development establishes the four sign assertions by rational normalization. The tighter displayed bounds have also been checked independently using exact rational arithmetic.

By continuity and the intermediate value theorem, there exist three roots satisfying

$$
0<g_1<\frac1{50}<g_2<\frac15<g_3<V.
$$

The existence argument requires neither simulation nor a numerical convergence assumption.

Two issues remain. Clearing the determinant must preserve the fixed-point equation, and the covariance solutions must generate genuine stationary processes. A common variance identity resolves both.

### 5.2. Numerical location of the roots

For economic interpretation, additional exact rational evaluations give opposite endpoint signs in each of the following open intervals.

| Root | Lower endpoint | Upper endpoint | Endpoint signs of $G$ |
|---|---:|---:|:---:|
| Low | 0.011310103 | 0.011310104 | $+,-$ |
| Intermediate | 0.077726395 | 0.077726396 | $-,+$ |
| High | 0.318368020 | 0.318368021 | $+,-$ |

Every terminating decimal in this table denotes an exact rational number.

We may therefore choose the three roots from these narrower intervals. Further rational evaluations, described in Appendix C, give sufficiently precise brackets to justify the rounded quantities below.

| Root | $g$ | $h_A(g)$ | $h_B(g)$ |
|---|---:|---:|---:|
| Low | 0.011310 | 0.686243 | 0.211474 |
| Intermediate | 0.077726 | 0.270192 | 0.043571 |
| High | 0.318368 | 0.095089 | 0.015880 |

Here “low” and “high” refer to the explained variance of the social projection available to sectors $A$ and $B$.

The ordering reverses for the intermediate projections. When the reports reaching $A$ and $B$ reveal relatively little, their own normalized reports can be highly informative to $C$ and $D$. Conversely, more informative social inputs to $A$ and $B$ can substantially reduce the information their successors extract about the current state.

These narrower intervals and decimal approximations supplement the formal existence proof. They make no claim about the uniqueness of the root within any displayed interval.

## 6. Positive definiteness and stability

The two-period cycle described in Section 4 permits a common algebraic treatment of the regression determinant and the stability of the stochastic recursion.

### 6.1. A residual variance identity

Consider an arbitrary linear combination

$$
Q_t=\alpha Y_{C,t}+\beta Y_{D,t}.
$$

Define

$$
\ell_i=p_i k_i
$$

and collect its coefficients as

$$
\begin{aligned}
a&=\alpha+\beta,\\
m&=\alpha\ell_A+\beta\ell_B,\\
f&=\alpha\ell_A b_A+\beta\ell_B b_B.
\end{aligned}
$$

Expanding the two stages of social learning gives

$$
Q_t=a\theta_t+m\theta_{t-1}
       +fX_{t-2}+\eta_t,
$$

where

$$
\begin{aligned}
\eta_t={}&
\alpha\ell_A\bar\varepsilon_{A,t-1}
+\beta\ell_B\bar\varepsilon_{B,t-1}\\
&+\alpha\bar\varepsilon_{C,t}
+\beta\bar\varepsilon_{D,t}.
\end{aligned}
$$

The four independent private-average contributions have total variance

$$
\mathcal N(\alpha,\beta)
=(\alpha\ell_A)^2n_A
+(\beta\ell_B)^2n_B
+(\alpha^2+\beta^2)n_C.
$$

In particular,

$$
\mathcal N(\alpha,\beta)>0
\qquad\text{whenever }(\alpha,\beta)\neq(0,0).
$$

Let

$$
\mathcal P=
\begin{pmatrix}\alpha&\beta\end{pmatrix}
M
\begin{pmatrix}\alpha\\\beta\end{pmatrix},
\qquad
K=\alpha v_A+\beta v_B.
$$

These represent the proposed variance of $Q_t$ and its covariance with $\theta_t$.

To make the calculation explicit, set

$$
J=Vm+\rho gf.
$$

The covariance and variance expansions are

$$
K=Va+\rho J
$$

and

$$
\mathcal P
=Va^2+2\rho aJ+Vm^2+2\rho gmf+gf^2
  +\mathcal N(\alpha,\beta).
$$

Consequently,

$$
\begin{aligned}
V\mathcal P-K^2
={}&V^2m^2+2V\rho gmf+Vgf^2\\
&-\rho^2J^2+V\mathcal N(\alpha,\beta).
\end{aligned}
$$

Using $J=Vm+\rho gf$ and rearranging gives

$$
\boxed{
\begin{aligned}
V\mathcal P-K^2
={}&g(V-g)f^2\\
&+(1-\rho^2)
 \left[(Vm+\rho gf)^2+(gf)^2\right]\\
&+V\mathcal N(\alpha,\beta).
\end{aligned}
}
$$

This identity is central to the proof. It is an algebraic identity in the trial parameter and coefficients, so its use does not presuppose an equilibrium realization.

### 6.2. Positive definiteness

For every nonzero $(\alpha,\beta)$,

$$
V\mathcal P-K^2>g(V-g)f^2\geq0.
$$

It follows that

$$
V\mathcal P>K^2\geq0.
$$

Since $V>0$, we obtain $\mathcal P>0$.

Thus $M$ is positive definite throughout the trial interval. In particular,

$$
d_A>0,
\qquad
\Delta=d_Ad_B-o^2>0.
$$

The determinant conclusion can also be obtained directly by evaluating the quadratic form at $(\alpha,\beta)=(-o,d_A)$, which gives

$$
\mathcal P=d_A\Delta>0.
$$

Consequently,

$$
G(g)=\Delta(g)\bigl(F(g)-g\bigr),
$$

and every root of $G$ is a genuine solution of $F(g)=g$.

### 6.3. Stability of the two-period recursion

Now specialize to an interior root $g$ and choose

$$
(\alpha,\beta)=(r_A,r_B).
$$

The normal equations give

$$
\mathcal P=K,
$$

and the fixed-point condition gives

$$
K=F(g)=g.
$$

Therefore

$$
\mathcal P=K=g.
$$

The regression coefficients cannot both vanish because $g>0$.

Define the resulting two-period feedback coefficient

$$
q=r_A\ell_A b_A+r_B\ell_B b_B.
$$

The strict variance inequality becomes

$$
g(V-g)q^2<Vg-g^2=g(V-g).
$$

Since $0<g<V$,

$$
\boxed{|q|<1.}
$$

Economically, the independent private errors guarantee enough residual variation to bound the transmission of inherited information around the network.

This establishes stability of the stochastic recursion associated with each root. It makes no assertion about convergence of an iteration that searches for roots of $F(g)=g$.

### 6.4. Negative social weights and the economic mechanism

The paired regression coefficients and feedback coefficients at the three selected roots are approximately as follows.

| Root | $r_A$ on $Y_C$ | $r_B$ on $Y_D$ | Feedback $q$ |
|---|---:|---:|---:|
| Low | −0.000163 | 0.009099 | 0.868068 |
| Intermediate | −0.039396 | 0.123732 | 0.729772 |
| High | −0.199606 | 0.530831 | 0.362635 |

These values are supplementary calculations from the regression formulas.

The coefficient signs can be certified without knowing the roots exactly. Define the two regression numerators

$$
N_A=v_Ad_B-v_Bo,
\qquad
N_B=v_Bd_A-v_Ao.
$$

Direct rational interval evaluation over the entire corresponding root intervals in Section 5.2 gives the following conservative enclosures.

| Root interval | Bounds on $N_A$ | Bounds on $N_B$ |
|---|---:|---:|
| Low | $(-3.320,-3.319)$ | $(185.285,185.286)$ |
| Intermediate | $(-32.081,-32.080)$ | $(100.754,100.755)$ |
| High | $(-13.874,-13.873)$ | $(36.895,36.896)$ |

Since $\Delta>0$, these bounds establish

$$
r_A<0<r_B
$$

throughout each of the three narrow intervals.

**All three selected equilibria use negative social weights.**

To see why, recall that

$$
r_A=\frac{v_Ad_B-v_Bo}{\Delta}.
$$

Since $\Delta>0$, the coefficient on $Y_C$ is negative whenever

$$
v_A<\frac{o}{d_B}v_B.
$$

Equivalently, the residual obtained by projecting $Y_C$ on $Y_D$ has negative covariance with the state. Indeed,

$$
\operatorname{Cov}\!\left(
\theta_t,
Y_{C,t}-\frac{o}{d_B}Y_{D,t}
\right)
=v_A-\frac{o}{d_B}v_B<0.
$$

Both normalized reports contain information about the current state, and both contain correlated information inherited from earlier cohorts. Their exposures to inherited information differ because the paths through $A$ and $B$ involve different private-signal variances. Subtracting a suitable amount of one report from the other helps agents distinguish current information from their common inherited component.

The sign carries through to the coefficients on individual predecessor reports. For example, an agent in sector $A$ assigns each observed sector-$C$ report the coefficient

$$
\frac{(1-w_A(g))\rho r_A(g)}
     {Nw_C(h_A(g))}.
$$

All factors except $r_A(g)$ are positive. The individual coefficient is therefore negative.

The magnitude of the inherited component also helps explain why the equilibrium configurations differ so substantially.

| Root | Private weight $w_A(g)$ | Inherited variance $b_A(g)^2g$ |
|---|---:|---:|
| Low | 0.008285 | 0.405 |
| Intermediate | 0.008283 | 2.785 |
| High | 0.008278 | 11.422 |

The private weight changes only slightly across the three roots. Meanwhile, the variance of the inherited component in the normalized sector-$A$ report increases by a factor of more than 28 between the low and high roots.

At the low root, averaging sector-$A$ reports leaves relatively little inherited variation, allowing sector $C$ to extract substantial information about the current state. The resulting sector-$C$ reports themselves contain a substantial inherited component.

At the high root, the reports of $A$ and $B$ contain much greater inherited variation, reducing the explained variances $h_A$ and $h_B$. The subsequent paired regression can then extract more information about the current state.

The interaction between inherited variation, heterogeneous exposures and the ability to use negative regression coefficients sustains the different patterns of information transmission.

The sign certificates and quantitative comparisons in this subsection are supplementary mathematical calculations. The Lean existence proof does not require them.

## 7. Constructing the stationary processes

Fix one interior root $g$. The expanded network equations imply a recursion

$$
X_t=W_t+qX_{t-2},
$$

where

$$
\begin{aligned}
W_t={}&(r_A+r_B)\theta_t
 +(r_A\ell_A+r_B\ell_B)\theta_{t-1}\\
&+r_A\ell_A\bar\varepsilon_{A,t-1}
 +r_B\ell_B\bar\varepsilon_{B,t-1}\\
&+r_A\bar\varepsilon_{C,t}
 +r_B\bar\varepsilon_{D,t}.
\end{aligned}
$$

The stability inequality established in Section 6 allows us to construct a causal stationary solution.

### 7.1. The state and social projection

Take a common probability space supporting all the independent Gaussian primitive shocks specified in Section 2.

Construct the autonomous state process first,

$$
\theta_t=\sum_{j=0}^{\infty}\rho^j u_{t-j}.
$$

Then construct

$$
X_t=\sum_{j=0}^{\infty}q^j W_{t-2j}.
$$

Both series converge in mean square. For the state, this follows from independence of the innovations and

$$
\sum_{j=0}^{\infty}\rho^{2j}
=\frac1{1-\rho^2}<\infty.
$$

For the social projection, stationarity of $W_t$ and $|q|<1$ imply

$$
\sum_{j=0}^{\infty}
\|q^jW_{t-2j}\|_2
=\frac{\|W_t\|_2}{1-|q|}<\infty.
$$

This argument does not require the $W_t$ to be independent across dates.

Separating the first term of each series verifies

$$
\theta_t=u_t+\rho\theta_{t-1}
$$

and

$$
X_t=W_t+qX_{t-2}
$$

in $L^2$, and hence almost surely for each date.

Both series are causal solutions on the entire integer timeline. No initial date or arbitrary initial belief is required.

The same state process is used for every root. The coefficients defining $W_t$ and $X_t$ vary across roots, while the underlying innovations and private errors remain identical.

### 7.2. The corresponding filter construction

The formal development first works in a Hilbert space of square-summable shock coefficients. Each coordinate identifies a primitive shock by its age and location, with a separate coordinate for the state innovation.

The lag operator is a linear isometry that shifts every coefficient back one period. Fresh shocks are orthogonal to the entire range of this operator.

The relevant general result is the following.

**Stable-filter lemma.** Let $E$ be a complete real inner-product space, let $T:E\to E$ be a linear isometry, and let $z\in E$. If $|c|<1$, the equation

$$
x=z+cTx
$$

has a solution given by

$$
x=\sum_{j=0}^{\infty}c^jT^jz.
$$

**Proof.** Because $T$ is a linear isometry,

$$
\|c^jT^jz\|=|c|^j\|z\|.
$$

Consequently,

$$
\sum_{j=0}^{\infty}\|c^jT^jz\|
=\frac{\|z\|}{1-|c|}<\infty.
$$

Completeness gives convergence of the series. Linearity and continuity of $T$ allow it to pass through the sum, giving

$$
\begin{aligned}
z+cTx
&=z+\sum_{j=0}^{\infty}c^{j+1}T^{j+1}z\\
&=x.
\end{aligned}
$$

$\square$

The linearity hypothesis is essential for this series representation. It is included explicitly in the Lean declaration `stable_filter`.

The state equation uses the one-period lag and coefficient $\rho$. The projection equation uses the two-period lag and coefficient $q$.

The development chooses one state filter shared by all roots and constructs the corresponding projection filter for each root.

The concrete probability-space implementation in the supplied Lean source realizes the coefficient arrays through a linear map into $L^1$, transferring Gaussian distributional identities through convergence in $L^1$. The source establishes the scalar Gaussian laws and the finite-dimensional invariance associated with equality of Gram matrices.

These Gaussian laws also imply the covariance interpretation of the coefficient-space inner product and the equivalent mean-square construction used above. Appendix A derives that interpretation by polarization. A separate general covariance-isometry theorem for the realized random variables is not needed in the formal argument.

### 7.3. Verifying the endogenous covariance

The construction so far imposes the state and feedback equations. It remains to establish that the resulting projection actually has the moments used to calculate its coefficients.

Write

$$
c=\operatorname{Cov}(X_t,\theta_t),
\qquad
s=\operatorname{Var}(X_t).
$$

Stationarity makes these quantities independent of $t$.

Using the state recursion, causality and independence of the fresh shocks gives

$$
\operatorname{Cov}(X_{t-2},\theta_t)=\rho^2c.
$$

Also,

$$
\operatorname{Cov}(\theta_{t-1},\theta_t)=\rho V.
$$

Consequently, taking the covariance of the feedback equation with the current state gives

$$
c=V(r_A+r_B)+\rho Vm+\rho^2qc,
$$

where

$$
m=r_A\ell_A+r_B\ell_B.
$$

The trial fixed-point identity supplies the same equation with $g$ replacing $c$,

$$
g=V(r_A+r_B)+\rho Vm+\rho^2qg.
$$

Subtracting gives

$$
(1-\rho^2q)(c-g)=0.
$$

Stability implies $1-\rho^2q>0$. Hence

$$
\boxed{c=g.}
$$

### 7.4. Verifying the endogenous variance

With the covariance established, the remaining discrepancy in the proposed variance calculations comes from $s-g$.

For example, the actual variance of a normalized report in sector $i\in\{A,B\}$ is

$$
\operatorname{Var}(Y_{i,t})
=T_i(g)+b_i(g)^2(s-g).
$$

Similarly, the actual covariance of the two normalized reports is

$$
\begin{aligned}
\operatorname{Cov}(Y_{A,t},Y_{B,t})
={}&V+\rho(b_A+b_B)g+b_Ab_Bg\\
&+b_Ab_B(s-g).
\end{aligned}
$$

To understand how this discrepancy propagates, expand the two later normalized reports directly,

$$
\begin{aligned}
Y_{C,t}
={}&\theta_t+\ell_A\theta_{t-1}
+\ell_A b_A X_{t-2}\\
&+\ell_A\bar\varepsilon_{A,t-1}
+\bar\varepsilon_{C,t},\\[4pt]
Y_{D,t}
={}&\theta_t+\ell_B\theta_{t-1}
+\ell_B b_B X_{t-2}\\
&+\ell_B\bar\varepsilon_{B,t-1}
+\bar\varepsilon_{D,t}.
\end{aligned}
$$

After establishing $c=g$, all the disputed moments arise from the variance of the single shared random variable $X_{t-2}$. Its coefficients in the two reports are respectively $\ell_A b_A$ and $\ell_B b_B$.

Every covariance involving $X_{t-2}$ and either state variable already agrees with the trial calculation. Its covariances with the displayed private errors vanish by causality and independence. Thus replacing the proposed variance $g$ by the actual variance $s$ adds precisely the outer product of the two coefficients multiplied by $s-g$.

The actual covariance matrix of $(Y_{C,t},Y_{D,t})$ is therefore

$$
M+(s-g)
\begin{pmatrix}
\ell_A b_A\\
\ell_B b_B
\end{pmatrix}
\begin{pmatrix}
\ell_A b_A&\ell_B b_B
\end{pmatrix}.
$$

Taking the variance of

$$
X_t=r_AY_{C,t}+r_BY_{D,t}
$$

now yields

$$
\begin{aligned}
s
&=
\begin{pmatrix}r_A&r_B\end{pmatrix}
M
\begin{pmatrix}r_A\\r_B\end{pmatrix}
+q^2(s-g)\\
&=g+q^2(s-g).
\end{aligned}
$$

Thus

$$
(1-q^2)(s-g)=0.
$$

Since $|q|<1$,

$$
\boxed{s=g.}
$$

We have now proved

$$
\operatorname{Var}(X_t)
=\operatorname{Cov}(X_t,\theta_t)
=g
$$

under the constructed process.

This closes the potential circularity in the covariance construction. The proposed regression moments hold under the processes generated by the proposed strategies themselves.

## 8. Bayesian optimality with individual observations

The sector-average regressions must be justified under the agents’ actual information sets. Agents observe every predecessor report from the designated sectors.

### 8.1. Implementation by local linear strategies

For each sector, define its social projection by

$$
P_{i,t}=
\begin{cases}
X_t,&i=A,B,\\
Z_{A,t},&i=C,\\
Z_{B,t},&i=D,
\end{cases}
$$

and its explained variance by

$$
\gamma_i=
\begin{cases}
g,&i=A,B,\\
h_A(g),&i=C,\\
h_B(g),&i=D.
\end{cases}
$$

The verified moments imply

$$
\operatorname{Var}(P_{i,t})
=\operatorname{Cov}(P_{i,t},\theta_t)
=\gamma_i.
$$

The candidate report at location $(i,j)$ is

$$
a_{ij,t}
=w_i(\gamma_i)s_{ij,t}
 +(1-w_i(\gamma_i))\rho P_{i,t-1}.
$$

Every normalized sector average can be recovered from the actual reports through

$$
Y_{i,t}
=\frac{1}{Nw_i(\gamma_i)}
  \sum_{j=1}^{N}a_{ij,t}.
$$

Hence an agent in sector $A$ or $B$ can calculate

$$
P_{i,t-1}
=r_A Y_{C,t-1}+r_B Y_{D,t-1}.
$$

An agent in sector $C$ can calculate

$$
P_{C,t-1}=k_A Y_{A,t-1},
$$

and an agent in sector $D$ can calculate

$$
P_{D,t-1}=k_B Y_{B,t-1}.
$$

All required inputs are observed. The coefficients are independent of time, and every report agrees almost surely with a measurable linear function of the agent’s private signal and the preceding reports available to that agent.

### 8.2. Orthogonality to individual predecessor reports

For each sector $i$, the normalized individual report decomposes as

$$
\frac{a_{ij,t}}{w_i(\gamma_i)}
=Y_{i,t}+
  (\varepsilon_{ij,t}-\bar\varepsilon_{i,t}).
$$

The second term is a within-sector noise contrast. Independence and equal within-sector variances give

$$
\operatorname{Cov}(\varepsilon_{ij,t},\bar\varepsilon_{i,t})
=\operatorname{Var}(\bar\varepsilon_{i,t})
=n_i.
$$

Consequently,

$$
\operatorname{Cov}
(\varepsilon_{ij,t}-\bar\varepsilon_{i,t},
 \bar\varepsilon_{i,t})=0.
$$

Each contrast is also orthogonal to the current state, inherited projections and other sectors’ contemporaneous private errors.

Every proposed social projection is a linear combination of normalized sector averages. Its residual is orthogonal to those averages by the verified normal equations.

In particular,

$$
\operatorname{Cov}(\theta_t-Z_{A,t},Y_{A,t})=0,
$$

$$
\operatorname{Cov}(\theta_t-Z_{B,t},Y_{B,t})=0,
$$

and

$$
\operatorname{Cov}(\theta_t-X_t,Y_{C,t})
=\operatorname{Cov}(\theta_t-X_t,Y_{D,t})
=0.
$$

The contrast calculation extends these identities to every individual report in the relevant observed sectors.

Thus, for every predecessor location $(k,l)$ observed by an agent in sector $i$,

$$
\operatorname{Cov}
(\theta_{t-1}-P_{i,t-1},a_{kl,t-1})=0.
$$

Causality and the state recursion then imply

$$
\begin{aligned}
&\operatorname{Cov}
(\theta_t-\rho P_{i,t-1},a_{kl,t-1})\\
&\quad=
\rho\operatorname{Cov}
(\theta_{t-1}-P_{i,t-1},a_{kl,t-1})
+\operatorname{Cov}(u_t,a_{kl,t-1})\\
&\quad=0.
\end{aligned}
$$

### 8.3. Orthogonality after the private update

Define the complete estimation residual

$$
R_{ij,t}=\theta_t-a_{ij,t}.
$$

Writing $w=w_i(\gamma_i)$, we have

$$
R_{ij,t}
=(1-w)(\theta_t-\rho P_{i,t-1})
-w\varepsilon_{ij,t}.
$$

The preceding orthogonality result and independence of fresh private noise give

$$
\operatorname{Cov}(R_{ij,t},a_{kl,t-1})=0
$$

for every observed predecessor report.

For the private signal,

$$
\begin{aligned}
\operatorname{Cov}(R_{ij,t},s_{ij,t})
&=(1-w)L(\gamma_i)-w\sigma_i^2\\
&=0,
\end{aligned}
$$

where the final equality follows from

$$
w=\frac{L(\gamma_i)}
        {L(\gamma_i)+\sigma_i^2}.
$$

The complete estimation residual is therefore orthogonal to every coordinate of the actual observation vector.

### 8.4. From orthogonality to conditional expectations

Let $\mathcal O_{ij,t}$ denote the finite observation vector containing the private signal and the observed predecessor reports, with zero padding in the unobserved coordinates.

The residual and observation vector are jointly centered Gaussian. Orthogonality implies that

$$
(R_{ij,t},\mathcal O_{ij,t})
\quad\text{and}\quad
(-R_{ij,t},\mathcal O_{ij,t})
$$

have identical covariance matrices and hence identical distributions.

For every Borel set $E$ in the observation space, this reflection symmetry gives

$$
\begin{aligned}
\mathbb E\!\left[
 R_{ij,t}\mathbf1_{\{\mathcal O_{ij,t}\in E\}}
\right]
&=
\mathbb E\!\left[
 -R_{ij,t}\mathbf1_{\{\mathcal O_{ij,t}\in E\}}
\right]\\
&=-
\mathbb E\!\left[
 R_{ij,t}\mathbf1_{\{\mathcal O_{ij,t}\in E\}}
\right].
\end{aligned}
$$

The expectation must therefore vanish. Thus

$$
\int_{\{\mathcal O_{ij,t}\in E\}}
\theta_t\,d\mathbb P
=
\int_{\{\mathcal O_{ij,t}\in E\}}
a_{ij,t}\,d\mathbb P.
$$

The report agrees almost surely with a measurable linear function of $\mathcal O_{ij,t}$. Both the report and state are integrable.

These integral identities establish

$$
\boxed{
a_{ij,t}
=\mathbb E[\theta_t\mid\mathcal I_{ij,t}]
\quad\text{almost surely}.
}
$$

The reflection argument remains valid when the observation covariance matrix is singular. This is particularly convenient for the formal representation with unobserved coordinates padded by zeros.

Every proposed report is therefore Bayesian optimal given the full information available to the agent.

## 9. Probability-space realization and stationarity

The preceding construction requires a common probability space supporting countably many independent Gaussian primitive shocks. Such a space exists by standard probability theory. The supplied Lean development also gives an explicit realization, described in Appendix A.

For the main argument, index each primitive shock by its calendar date and shock coordinate. The latter identifies either the state innovation or one of the 8,000 private errors.

A causal filter is a square-summable array of coefficients indexed by shock age and shock coordinate. To evaluate the filter at date $t$, place each coefficient of age $k$ at calendar date $t-k$.

Write $J_t$ for this embedding and $T$ for the one-period lag operator. The embedding is a linear isometry satisfying

$$
J_t(Tx)=J_{t-1}(x).
$$

For any two filters $x,y$, dates $s,t$, and common time translation $c$,

$$
\langle J_{s+c}x,J_{t+c}y\rangle
=
\langle J_sx,J_ty\rangle.
$$

Translating every date by a common integer therefore preserves the entire Gram matrix of any finite collection of state, shock and report coordinates.

The corresponding random variables are jointly centered Gaussian. Their finite-dimensional distributions are determined by these Gram matrices, so for every finite collection of coordinates and dates, a common time translation leaves the joint distribution unchanged.

Hence the constructed economy is strictly stationary.

The same probability space supports all three equilibria. They share the state filter, every state innovation and every private noise coordinate. Each equilibrium uses its own social projection filter and associated linear decision rules.

The formal admissibility condition also specifies the joint Gaussian law of the primitive shocks and the independence of future shocks from the current state through exponential-moment identities. These follow from orthogonality of distinct primitive coordinates, causality of the state filter and the Gaussian realization.

Together, these facts establish the stochastic requirements of the stationary equilibrium definition.

## 10. Distinct estimates and the conclusion

Different covariance roots could conceivably describe observationally equivalent coefficient representations. Fresh private noise rules out that possibility.

For any sector-$A$ location and any date,

$$
a_{Aj,t}
=w_A(g)(\theta_t+\varepsilon_{Aj,t})
 +(1-w_A(g))\rho X_{t-1}.
$$

The current private error is independent of both the state and the inherited projection. Hence

$$
\operatorname{Cov}(a_{Aj,t},\varepsilon_{Aj,t})
=120\,w_A(g).
$$

Since $\rho\neq0$,

$$
L(g)=V-\rho^2g
$$

is strictly decreasing in $g$. The function

$$
L\longmapsto\frac{L}{L+120}
$$

is strictly increasing for positive $L$. Consequently,

$$
g_1<g_2<g_3
\quad\Longrightarrow\quad
w_A(g_1)>w_A(g_2)>w_A(g_3).
$$

Reports generated by distinct roots have different covariances with the very same private error. They cannot be almost surely equal.

More explicitly, if $a^{(1)},a^{(2)},a^{(3)}$ denote the three report processes, then for every $t\in\mathbb Z$, every sector-$A$ member $j$, and every distinct pair $r,s\in\{1,2,3\}$,

$$
\mathbb P\!\left(
a^{(r)}_{Aj,t}\neq a^{(s)}_{Aj,t}
\right)>0.
$$

This establishes the required distinction between induced estimates up to almost-sure equality.

The Lean argument obtains the same conclusion by first separating the action vectors in coefficient space using their inner products with the fresh private-error coordinate. Injectivity of the Gaussian realization up to almost-sure equality then transfers this distinction to the realized reports.

The result is consistent with uniqueness of conditional expectation. For each equilibrium $r$,

$$
a^{(r)}_{ij,t}
=
\mathbb E\!\left[
\theta_t\mid\mathcal I_{ij,t}(a^{(r)})
\right]
\quad\text{almost surely}.
$$

At a sector-$A$ location, the distinct conditional means imply that the corresponding information sigma-algebras cannot coincide up to null events. The network is fixed throughout, while the informational content of the observed reports varies across equilibria.

We have constructed one admissible economy with 8,000 locations, a fixed directed observation network, memory one, positive private-signal noise variances and persistence $\rho=1/20$. On this economy, three pairwise distinct report processes satisfy the time-invariant linearity, strict stationarity and Bayesian conditional-mean requirements.

Therefore, universal uniqueness fails under the specified formulation. $\square$

## 11. Scope, ambiguity and limitations

The result concerns the stated FE-189 stationary conditional-mean formulation of the changing-state learning problem. Several distinctions delimit its implications.

- **Network restrictions.** The example uses directed observation and does not require agents to observe their own locations’ predecessors. A formulation imposing compulsory self-observation, an undirected network or other additional network restrictions would require a separate argument.

- **Negative social weights.** The strategy class permits unrestricted real linear coefficients. All three equilibria selected using the narrow root brackets assign negative coefficients to one group of observed reports. A formulation requiring nonnegative social weights or convex combinations of observed reports would exclude these strategies and would require a separate analysis.

- **Memory.** Memory one belongs to the permitted class of positive finite memories. A single such example refutes universal uniqueness over that class. The proof does not establish multiplicity for every memory length.

- **Symmetry and completeness.** The proof constructs equilibria using symmetry within sectors and a common social projection for sectors $A$ and $B$. It does not establish that every stationary linear equilibrium on the network has this form.

- **Number and selection of equilibria.** The construction guarantees at least three equilibria. It neither exhausts the equilibrium set nor establishes which equilibrium would emerge from a particular learning or initialization procedure.

- **Stability.** The inequality $|q|<1$ ensures that each selected equilibrium admits a stable causal stochastic realization. It gives no general conclusion about the convergence of fixed-point iteration, best-response dynamics or equilibrium selection.

- **Parameter dependence.** The example fixes a specific persistence and signal-variance profile. It supplies no general classification of networks or parameters supporting multiplicity.

- **Relationship to the motivating paper.** The counterexample resolves the working formulation stated here. Whether every additional restriction in the published formulation of Dasaratha, Golub and Hak permits this example requires a separate comparison with the original paper.

- **Unit roots.** Suppose $\rho^2=1$ and the state has finite second moments. A centered, independent innovation with unit variance implies
  $$
  \begin{aligned}
  \mathbb E[\theta_t^2]
  &=\rho^2\mathbb E[\theta_{t-1}^2]
    +2\rho\mathbb E[\theta_{t-1}u_t]
    +\mathbb E[u_t^2]\\
  &=\mathbb E[\theta_{t-1}^2]+1.
  \end{aligned}
  $$
  This contradicts stationarity. The obstruction applies to both $\rho=1$ and $\rho=-1$. The calculation requires only a zero cross moment, unit innovation second moment and equality of successive state second moments, together with the relevant integrability conditions. Nonstationary and diffuse-prior formulations remain separate questions.

The economic conclusion is that individual Bayesian optimality and fixed observation opportunities do not guarantee a unique stationary pattern of information transmission. The equilibrium information structure is itself endogenous, even when the primitive state and signal processes are held fixed.

---

## Appendix A. Explicit Gaussian realization in the Lean development

The supplied proof constructs a probability space supporting all the primitive shocks, establishes the relevant Gaussian distributional identities and realizes the stationary filters on that space.

### A.1. Independent uniform coordinates

Start with the measurable space $\mathbb R$ equipped with Lebesgue measure restricted to $(0,1)$. This is the probability measure denoted by `Sampling.uniform`.

The binary digits of a uniform variable form independent fair bits. The development specifies a deterministic convention at dyadic rationals through the functions

$$
\operatorname{digit}(x)=
\begin{cases}
0,&x<1/2,\\
1,&x\geq1/2,
\end{cases}
$$

and

$$
\operatorname{remainder}(x)
=2x-\operatorname{digit}(x).
$$

Repeated application extracts successive digits.

The proof first establishes factorization for finite patterns of distinct digit positions. Since the set of calendar-date and shock-coordinate pairs is countable, an injection assigns a disjoint infinite subsequence of digits to every such pair.

Decoding each subsequence produces a countable family of uniform random variables. A generating-class argument extends the factorization from finite digit patterns to arbitrary Borel events involving the decoded coordinates.

The resulting family has the required finite-dimensional product laws.

### A.2. The scalar Gaussian law

The scalar Gaussian probability measure is constructed by normalizing the density proportional to

$$
e^{-x^2/2}.
$$

The development establishes that the unnormalized density has positive finite mass. Its precise normalizing constant need not be evaluated.

Completing the square gives the moment-generating function

$$
\int_{\mathbb R}e^{tx}\,d\nu(x)=e^{t^2/2}.
$$

The source also establishes the characteristic function

$$
\int_{\mathbb R}e^{itx}\,d\nu(x)=e^{-t^2/2}
$$

through a complex exponential expansion with explicit remainder bounds.

A measurable generalized inverse of the distribution function transforms each independent uniform coordinate into a random variable with law $\nu$. The construction uses

$$
F_-(x)=\nu((-\infty,x))
$$

and, for $0<u<1$,

$$
Q(u)=\inf\{x:u<F_-(x)\}.
$$

The quantile is assigned an arbitrary fixed value outside $(0,1)$. The source proves that this transformation sends the uniform law to $\nu$.

Applying the transformation coordinatewise preserves the finite-dimensional product laws. The resulting coordinates are independent standard normal random variables.

### A.3. Finite and infinite Gaussian combinations

Let $(\xi_i)_{i\in I}$ denote the independent standard normal coordinates, where $I$ is the calendar index set.

For every finite set $S\subset I$ and real coefficients $(c_i)$, the scalar characteristic-function calculation establishes

$$
\sum_{i\in S}c_i\xi_i
\ \overset{d}{=}\
\sqrt{\sum_{i\in S}c_i^2}\,\xi_0,
$$

where $\xi_0$ is a fixed standard normal coordinate.

The coefficient space is

$$
\ell^2(I)
=\left\{x:I\to\mathbb R:
\sum_{i\in I}x_i^2<\infty\right\},
$$

with inner product

$$
\langle x,y\rangle=\sum_{i\in I}x_iy_i.
$$

Its Hilbert-space structure and completeness are established in the supplied development.

For $x\in\ell^2(I)$, define finite partial sums

$$
S_F(x)=\sum_{i\in F}x_i\xi_i,
\qquad F\subset I\text{ finite}.
$$

The concrete random-variable realization in the supplied source proceeds through $L^1$. For nested finite sets $F\subseteq G$, the finite Gaussian law gives

$$
\|S_G(x)-S_F(x)\|_1
=
\sqrt{\sum_{i\in G\setminus F}x_i^2}\,
\|\xi_0\|_1.
$$

Thus the partial sums form a Cauchy family in $L^1$, with finite subsets ordered by inclusion. Completeness yields a linear transformation

$$
\mathcal Z:\ell^2(I)\longrightarrow L^1(\Omega,\mu).
$$

In the source, this is `FiniteGaussian.transform`, with codomain `Lp ℝ 1 μ`.

Continuity of characteristic-function integrals under $L^1$ convergence allows equality in distribution to pass to the limit. Consequently,

$$
\mathcal Z(x)
\ \overset{d}{=}\
\|x\|_2\,\xi_0.
$$

Every resulting random variable is therefore centered Gaussian with finite second moment, and

$$
\operatorname{Var}(\mathcal Z(x))=\|x\|_2^2.
$$

The covariance interpretation used in the main exposition follows from these scalar laws and linearity. By polarization,

$$
\begin{aligned}
\operatorname{Cov}(\mathcal Z(x),\mathcal Z(y))
&=\frac12\bigl(
\operatorname{Var}(\mathcal Z(x)+\mathcal Z(y))\\
&\qquad-\operatorname{Var}(\mathcal Z(x))
-\operatorname{Var}(\mathcal Z(y))
\bigr)\\
&=\frac12\left(
\|x+y\|_2^2-\|x\|_2^2-\|y\|_2^2
\right)\\
&=\langle x,y\rangle.
\end{aligned}
$$

In particular,

$$
\|\mathcal Z(x)-\mathcal Z(y)\|_{L^2}
=\|x-y\|_2.
$$

This explains why the formal $L^1$ realization supports the equivalent mean-square reasoning in Section 7. The covariance identity is a mathematical consequence of the established Gaussian laws. The supplied source proceeds directly through scalar projection laws and Gram-matrix invariance without explicitly proving this general covariance-isometry statement for the realized random variables.

For any finite families of coefficient vectors $(x_i)$ and $(y_i)$ satisfying

$$
\langle x_i,x_j\rangle
=\langle y_i,y_j\rangle
\qquad\text{for every }i,j,
$$

every corresponding scalar linear combination has the same distribution. Equality of scalar projection laws then gives equality of the joint distributions,

$$
(\mathcal Z(x_i))_i
\ \overset{d}{=}\
(\mathcal Z(y_i))_i.
$$

This is the property encoded by `RadialField.gram`. It supplies the distributional invariance used in the reflection and stationarity arguments.

### A.4. Calendar dates and the common economy

A causal coefficient array is indexed by a nonnegative shock age and a shock coordinate. A calendar coefficient array is indexed by an integer date and a shock coordinate.

At date $t$, the coefficient of shock age $k$ is placed at calendar date $t-k$. The resulting embedding is a linear isometry.

Each primitive shock is represented by a single nonzero coefficient equal to the square root of its prescribed variance. The innovation coordinate has coefficient one, and the private-error coordinates have coefficients $\sqrt{\sigma_i^2}$.

The embedding is compatible with the lag operator. It also preserves inner products under common translations of all calendar dates.

Combining these embeddings with the Gaussian realization gives the state, shocks and reports as measurable real-valued processes on the integer timeline.

To describe the formal admissibility condition more precisely, write $\zeta_{s,j}$ for the primitive shock at date $s$ and coordinate $j$, and let $\tau_j^2$ denote its prescribed variance. For any finite collection of distinct date-coordinate pairs $(s_i,j_i)$, the relevant exponential-moment identity is

$$
\begin{aligned}
&\mathbb E\!\left[
\exp\!\left(d\theta_t+\sum_i c_i\zeta_{s_i,j_i}\right)
\right]\\
&\qquad=
\exp\!\left(
\frac{d^2V+\sum_i c_i^2\tau_{j_i}^2}{2}
\right),
\end{aligned}
$$

whenever $d=0$ or every $s_i>t$.

Taking $d=0$ specifies the joint centered independent Gaussian law of arbitrary finite collections of primitive shocks. Allowing a nonzero state coefficient when all shock dates follow $t$ additionally specifies the state marginal and its independence from future shocks.

These joint exponential-moment identities establish admissibility, while Gram-matrix invariance establishes strict stationarity.

Finally, the same calendar coordinates and state filter are used for every selected root. This gives one common economy supporting all three equilibrium report processes.

---

## Appendix B. Correspondence with the Lean development

The following table identifies the main declarations in the supplied Lean source. Except for the final theorem `resolution`, the names are relative to the namespace `FE189`.

| Mathematical component | Principal Lean declarations |
|---|---|
| Population and observation network | `Sector`, `cohortSize`, `Member`, `Site`, `Date`, `memory`, `sources`, `Observes`, `site_card` |
| Private variances and persistence | `privateVar`, `privateVar_pos`, `avgVar`, `avgVar_pos`, `rho`, `V`, `state_variance` |
| Economic and equilibrium definitions | `Economy`, `Reports`, `Economy.Admissible`, `Economy.data`, `Economy.Stationary`, `IsPosterior`, `Economy.Equilibrium` |
| Observation representation | `DataIndex`, `DecisionData`, `observeVec`, `reply`, `replyLinear` |
| Private Bayesian update | `L`, `L_ge_one`, `weight`, `weight_pos`, `b`, `weight_balance`, `weight_b` |
| Normalized reports | `estimate_normalized`, `meanVec`, `recover_normalized_average`, `readGroup` |
| Single-group regression | `B`, `D`, `k`, `h`, `D_pos`, `projection_slack`, `h_mem` |
| Single-group normal equations | `kD_eq_B`, `kB_eq_h`, `kkD_eq_h` |
| Paired regression | `H`, `p`, `v`, `diagM`, `offM`, `detM`, `numM`, `rA`, `rB` |
| Scalar discrepancy and continuity | `gap`, `cont_gap` |
| Exact rational signs | `gap_zero`, `gap_small`, `gap_middle`, `gap_upper` |
| Existence of three interior roots | `crossing`, `three_gap_roots`, `Root`, `three_roots` |
| Two-period coefficients | `load`, `mix`, `feedback`, `noiseVar`, `pairVar`, `pairCov` |
| Covariance and variance expansions | `pairCov_expansion`, `pairVar_expansion` |
| Residual variance identity | `pair_residual`, `noiseVar_pos`, `pair_strict` |
| Positive definiteness | `pairVar_pos`, `diagA_pos`, `detM_pos` |
| Paired normal equations | `paired_normal_A`, `paired_normal_B`, `paired_cov_formula`, `paired_var_eq_cov` |
| Fixed-point moments and stability | `Root.cov_fixed`, `Root.var_fixed`, `Root.nonzero`, `Root.gain`, `Root.stable` |
| Causality and fresh shocks | `ShockSpace`, `ShockSpace.u_lag`, `ShockSpace.ε_lag`, `FilterSol.state_lag` |
| Stable causal filters | `stable_filter`, `ShockSpace.output_affine`, `ShockSpace.exists_state`, `ShockSpace.exists_projection`, `simultaneous_filters` |
| Verification of actual moments | `FilterSol.state_var`, `FilterSol.x_cov`, `FilterSol.early_diag`, `FilterSol.late_diag`, `FilterSol.late_off`, `FilterSol.x_var` |
| Social projection normal equations | `FilterSol.early_orthogonal`, `FilterSol.late_orthogonal`, `FilterSol.prior_orthogonal` |
| Local linear implementation | `level`, `social`, `strategy`, `strategy_local`, `FilterSol.normalized_read`, `FilterSol.social_now`, `FilterSol.implements` |
| Individual noise contrasts | `mean_noise_one`, `mean_noise_self`, `individual_orthogonal`, `FilterSol.normalized_contrast`, `FilterSol.prior_contrast` |
| Orthogonality to actual observations | `FilterSol.prior_action_orthogonal`, `FilterSol.signal_normal`, `FilterSol.observed_normal`, `FilterSol.information_normal` |
| Measurability and conditional means | `reply_measurable`, `reflection_gram`, `RadialField.reflected_integral`, `RadialField.posterior_of_normal`, `FilterSol.field_posterior` |
| Square-summable coefficient spaces | `Coeff.space`, `Coeff.dot`, `Coeff.coefficient_limit`, `Coeff.coefficientComplete` |
| Calendar embeddings | `Coeff.shocks`, `Coeff.dated`, `Dated.shift_inner`, `Dated.fresh_past` |
| Scalar Gaussian construction | `Bell.normal`, `Bell.normal_moment`, `Bell.normal_fourier`, `Bell.normal_standard` |
| Independent uniform sampling | `Sampling.pattern_mass`, `Sampling.sample_product`, `Sampling.independent_calendar` |
| Gaussian quantile transformation | `Sampling.quantile_law`, `Sampling.quantile_product` |
| Finite Gaussian laws | `normal_projection_law`, `finiteGaussian_of_cylinders` |
| $L^1$ realization and distributional limits | `FiniteGaussian.block_cauchy`, `FiniteGaussian.transform`, `lp1_law_limit`, `FiniteGaussian.transform_law` |
| Gaussian field | `same_vector_law`, `radialFromL2`, `FiniteGaussian.field`, `FiniteGaussian.field_standard` |
| Admissibility and stationarity | `Dated.admissible`, `Dated.stationary`, `Dated.data_match`, `Dated.equilibrium` |
| Distinct equilibrium estimates | `different_private_weights`, `FilterSol.action_fresh`, `FilterSol.separate`, `RadialField.injective_ae`, `Dated.distinct` |
| Three equilibria on one economy | `three_filter_solutions`, `Dated.three_on_field`, `Coeff.three_on_calendar`, `Sampling.three_from_uniform` |
| Unit-root obstruction | `no_unit_root_variance`, `no_unit_root_process` |
| Final counterexample | `resolution` (global theorem) |

The notation $T_i$, $\mathcal N(\alpha,\beta)$, $\mathcal P$ and $K$ in this exposition corresponds to `D`, `noiseVar`, `pairVar` and `pairCov` in the source. The changes distinguish regression quantities from sector names, population size, social projections and state innovations.

Four details about the formal correspondence deserve emphasis.

1. The declaration `stable_filter` assumes a linear isometry on a complete real inner-product space.

2. The declaration `h_mem` proves $h_i(g)\in[0,V]$. The strict upper bound in Section 4.1 follows from the displayed slack identity and strictly positive private variance.

3. The concrete transformation `FiniteGaussian.transform` takes values in $L^1$. The scalar Gaussian laws and Gram-matrix invariance supply the distributional facts used by the formal proof. The covariance interpretation in Appendix A.3 follows by polarization.

4. The global theorem `resolution` asserts the existence of three equilibrium report processes on one admissible economy, with pairwise failure of almost-sure equality at every date and every sector-$A$ location. Its distinction concerns the induced estimates themselves.

The supplied development establishes the four rational sign assertions used for existence. The narrower numerical root brackets, signs of the paired regression coefficients and quantitative comparisons in Sections 5.2 and 6.4 are supplementary calculations from the displayed formulas.

---

## Appendix C. Reproducing the supplementary calculations

All parameters entering the scalar discrepancy and the regression formulas are rational. Consequently, evaluating these functions at rational trial values requires only rational arithmetic.

The calculations in this appendix use exact rational endpoints throughout. Decimal approximations are used for presentation after the relevant bounds have been established.

### C.1. Rational evaluation of the discrepancy

For a rational trial value $g$, compute the quantities in the following order,

$$
\begin{aligned}
L&=V-\rho^2g,\\
b_i&=\frac{\rho\sigma_i^2}{L},\\
B_i&=V+\rho b_i g,\\
T_i&=V+(2\rho b_i+b_i^2)g+n_i,\\
k_i&=\frac{B_i}{T_i},\\
h_i&=\frac{B_i^2}{T_i},
\end{aligned}
\qquad i=A,B.
$$

Then compute

$$
H=k_Ak_B
\left[V+\{\rho(b_A+b_B)+b_Ab_B\}g\right],
$$

$$
p_i=\frac{520\rho}{V-\rho^2h_i},
$$

$$
v_i=V+\rho p_i h_i,
$$

$$
d_i=V+(2\rho p_i+p_i^2)h_i+\frac{13}{50},
$$

and

$$
o=V+\rho(p_Ah_A+p_Bh_B)+p_Ap_BH.
$$

Finally, evaluate

$$
\Delta=d_Ad_B-o^2
$$

and

$$
G(g)=v_A^2d_B+v_B^2d_A-2v_Av_Bo-g\Delta.
$$

The resulting values at the four trial points used in the existence proof are approximately

| $g$ | $G(g)$ |
|---|---:|
| $0$ | 604.306505564 |
| $1/50$ | −39.081663017 |
| $1/5$ | 4.379727141 |
| $400/399$ | −13.007832401 |

The rational comparisons in Section 5.1 can be performed directly on the exact fractions before any decimal conversion.

### C.2. Refined rational root brackets

Starting from the intervals in Section 5.2, exact rational endpoint evaluations give the following refinements.

| Root | Lower endpoint | Upper endpoint | Endpoint signs of $G$ |
|---|---:|---:|:---:|
| Low | 0.01131010399967 | 0.01131010399968 | $+,-$ |
| Intermediate | 0.07772639545131 | 0.07772639545132 | $-,+$ |
| High | 0.31836802087803 | 0.31836802087804 | $+,-$ |

Each bracket has width $10^{-14}$.

For example, the first pair of endpoints is exactly

$$
\frac{1131010399967}{10^{14}},
\qquad
\frac{1131010399968}{10^{14}}.
$$

The endpoint sign changes and continuity establish the existence of a root in each refined interval.

Such bounds can be found by rational bisection. At each step, evaluate $G$ at the rational midpoint and retain a subinterval whose endpoint signs are opposite. Once a sufficiently small interval has been obtained, one can test enclosing decimal rational endpoints directly.

The proof of existence within the specified refined brackets requires only their endpoint sign evaluations and continuity.

### C.3. Rational interval arithmetic

For the coefficient sign certificates, replace the trial value $g$ by a closed rational interval containing a selected root.

Represent an interval by $I=[a,b]$, where $a,b\in\mathbb Q$ and $a\leq b$. For $J=[c,d]$, use the elementary interval operations

$$
I+J=[a+c,b+d],
$$

$$
I-J=[a-d,b-c],
$$

and

$$
IJ=
\left[
\min\{ac,ad,bc,bd\},
\max\{ac,ad,bc,bd\}
\right].
$$

For a positive denominator interval $0<c\leq d$, use

$$
\frac{I}{J}
=
I\left[\frac1d,\frac1c\right].
$$

A rational constant $x$ is represented by the degenerate interval $[x,x]$. Squaring may be carried out by interval multiplication.

Each operation encloses every possible result obtained from arguments in its input intervals. Repeated use of the same underlying variable can widen the resulting enclosure, but the inclusion property remains valid.

Evaluate the formulas in Appendix C.1 with these interval operations. All denominator intervals used in the reported computations have strictly positive lower endpoints.

Applied to the three intervals of width $10^{-9}$ in Section 5.2, this procedure yields the bounds on

$$
N_A=v_Ad_B-v_Bo
$$

and

$$
N_B=v_Bd_A-v_Ao
$$

reported in Section 6.4.

In particular, the upper bound for every $N_A$ is negative, and the lower bound for every $N_B$ is positive. Since Section 6 proves $\Delta>0$ throughout the entire trial domain, the coefficient signs follow rigorously.

### C.4. Rounded regression quantities

For more precise numerical evaluation, apply the same interval operations to the refined brackets of width $10^{-14}$ in Appendix C.2.

Compute

$$
r_A=\frac{N_A}{\Delta},
\qquad
r_B=\frac{N_B}{\Delta},
$$

$$
q=r_Ap_Ak_Ab_A+r_Bp_Bk_Bb_B,
$$

and

$$
w_A=\frac{L(g)}{L(g)+120}.
$$

Conservative enclosures for the feedback coefficient are

| Root | Bounds on $q$ |
|---|---:|
| Low | $(0.8680680392,\ 0.8680680394)$ |
| Intermediate | $(0.7297717995,\ 0.7297717996)$ |
| High | $(0.3626347519,\ 0.3626347520)$ |

The refined intervals also certify the rounding of $h_A,h_B,r_A,r_B,w_A$ and $b_A^2g$ in the numerical tables.

For the inherited variance comparison, even the wider intervals in Section 5.2 give

$$
0.4051532<b_A(g_1)^2g_1<0.4051534
$$

and

$$
11.4221436<b_A(g_3)^2g_3<11.4221438.
$$

Since

$$
11.4221436>28(0.4051534),
$$

the inherited variance at the high root exceeds 28 times its value at the low root.

These interval calculations establish the supplementary numerical claims using finite rational operations. No simulation is involved.

---

**Attribution and verification scope.** The motivating model and question are attributed to Dasaratha, Golub and Hak (2023). The counterexample and declaration references above reconstruct the supplied FE-189 Lean development. The rational sign bounds, refined root brackets, regression numerator enclosures and displayed numerical rounding were independently checked using exact rational arithmetic and interval evaluation for this exposition.

This account is an offline mathematical reconstruction based on static inspection of the supplied Lean source. It does not certify Lean compilation, the output of `#print axioms resolution`, or correspondence with additional restrictions that may appear in the original paper. The conclusion applies to the explicitly stated FE-189 stationary conditional-mean formulation. No priority claim is made.
