# Multiple stationary Bayesian equilibria on a fixed observation network

### Setting and result

Can a fixed observation network support several stationary patterns of Bayesian learning about a changing economic fundamental? A counterexample establishes that **at least three distinct stationary linear Bayesian equilibria can coexist**, even when agents face identical primitive shocks across equilibria.

The fundamental follows a stationary Gaussian autoregression
$$
\theta_t=\rho\theta_{t-1}+u_t,\qquad
\rho=\frac1{20},\quad u_t\sim N(0,1),\quad
V=\operatorname{Var}(\theta_t)=\frac{400}{399}.
$$

Each period, a new cohort occupies 8,000 locations divided equally among four sectors. Each agent receives a private signal $s_{ij,t}=\theta_t+\varepsilon_{ij,t}$, with independent Gaussian errors, and observes every preceding-period report from designated sectors.

| Sector | Private noise variance | Observes |
|---|---:|---|
| $A$ | 120 | $C,D$ |
| $B$ | 360 | $C,D$ |
| $C$ | 520 | $A$ |
| $D$ | 520 | $B$ |

Agents minimize expected squared error. Equilibrium requires time-invariant linear strategies, strict joint stationarity and reports satisfying
$$
a_{ij,t}=\mathbb E[\theta_t\mid\mathcal I_{ij,t}(a)].
$$

### The crux

Conditional expectations are unique given an information set. Here the information set itself depends on equilibrium behavior. The network fixes whom agents observe, while predecessors’ strategies determine what their reports reveal.

Averaging reports reduces independent private noise but preserves common inherited information. Differences in signal precision make sectors transmit that information with different coefficients. Observers can therefore subtract one sector’s reports from another’s to partially eliminate correlated inherited information. This creates feedback between the quality of social information agents receive and the quality they transmit.

### Reducing equilibrium to a scalar equation

Let $X_{t-1}$ denote the projection of the preceding state inferred jointly from sectors $C,D$, with explained variance
$$
g=\operatorname{Var}(X_{t-1})
=\operatorname{Cov}(X_{t-1},\theta_{t-1}).
$$

The social prediction $\rho X_{t-1}$ has error variance $L(g)=V-\rho^2g$. Gaussian updating gives sectors $A,B$ the decision rule
$$
a_{ij,t}=w_i s_{ij,t}+(1-w_i)\rho X_{t-1},
\qquad
w_i=\frac{L(g)}{L(g)+\sigma_i^2}.
$$

Dividing average reports by $w_i$ yields
$$
Y_{i,t}=\theta_t+b_iX_{t-1}+\bar\varepsilon_{i,t},
\qquad b_i=\frac{\rho\sigma_i^2}{L(g)}.
$$

For $i=A,B$, define
$$
B_i=V+\rho b_i g,\qquad
T_i=V+(2\rho b_i+b_i^2)g+\frac{\sigma_i^2}{2000}.
$$

The projections used by $C,D$ are $Z_{i,t}=(B_i/T_i)Y_{i,t}$, with explained variances $h_i=B_i^2/T_i$. Applying the same private update to these projections produces normalized reports $Y_C,Y_D$.

Let $M(g)$ denote their covariance matrix and $v(g)$ their covariance vector with the current state. Joint regression closes the two-period network cycle. Stationarity requires the resulting explained variance to reproduce its initial value,
$$
\boxed{F(g)=v(g)^\top M(g)^{-1}v(g)=g.}
$$

### Three roots and their realization

Independent private noise ensures that $M(g)$ is positive definite. Exact rational evaluation of the continuous discrepancy $G(g)=\det M(g)[F(g)-g]$ gives

| $g$ | $0$ | $1/50$ | $1/5$ | $400/399$ |
|---|---:|---:|---:|---:|
| Sign of $G(g)$ | $+$ | $−$ | $+$ | $−$ |

Continuity guarantees three interior roots, approximately $0.011310,\ 0.077726,\ 0.318368$.

Each root generates a recursion $X_t=W_t+qX_{t-2}$. A residual variance decomposition establishes
$$
g(V-g)q^2<g(V-g),
$$
so $|q|<1$, yielding the causal stationary solution
$$
X_t=\sum_{k\geq0}q^kW_{t-2k}.
$$

Direct covariance calculations verify the proposed moments. Individual reports differ from normalized sector averages by orthogonal private-noise contrasts. Joint Gaussianity consequently extends regression optimality to every agent’s full observation set.

Finally,
$$
\operatorname{Cov}(a_{Aj,t},\varepsilon_{Aj,t})=120w_A(g)
$$
decreases strictly with $g$. Thus the three equilibria produce pairwise distinct estimates up to almost-sure equality at every sector-$A$ location and date on the same probability space.

### Scope

Universal uniqueness fails under the stated stationary conditional-mean formulation. All three selected equilibria use negative social weights. The construction leaves open uniqueness under nonnegative-weight restrictions, compulsory self-observation or undirected networks, and establishes neither equilibrium selection nor an exhaustive equilibrium count.
