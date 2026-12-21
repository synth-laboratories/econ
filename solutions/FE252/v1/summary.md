# Fair selection under monotone hazard rates
### A counterexample to simultaneous constant-factor approximation

**Result.** For every $n\ge2$, there exists an instance with independent, absolutely continuous, monotone-hazard-rate (MHR) candidate values with supports contained in $[1,2]$ for which every simultaneous approximation factor satisfies
$$
\boxed{C\ge\frac{n-1}{128}.}
$$
Retaining a tighter intermediate estimate strengthens the bound to $(n-1)/64$. Consequently, no universal constant-factor approximation exists.

## Setting and problem

An intermediary commits to a public lottery over signaling schemes. Each scheme independently generates a local signal about each candidate’s value. After observing the scheme and signals, a receiver selects a candidate $A$ with the highest posterior expected value.

Candidate $a$’s ex ante utility and the lower-tail welfare benchmarks are
$$
U_a=\mathbb E[v_a\mathbf1\{A=a\}],\qquad
L_k(U)=\min_{|T|=k}\sum_{a\in T}U_a,\qquad
\operatorname{OPT}_k=\sup_{U\text{ feasible}}L_k(U).
$$
Thus $L_k$ sums the $k$ smallest utilities, evaluated after averaging over public randomization. Each benchmark can optimize its own policy. The question is whether one policy can simultaneously guarantee $L_k(U)\ge\operatorname{OPT}_k/C$ for every $k$.

## Construction and crux

Write $m=n-1$. Introduce a distinguished candidate $\star$ and challengers $i=0,\ldots,m-1$, with geometrically decreasing endpoint gaps
$$
d_i=2^{-(i+4)},\qquad s=2^{-(m+4)}.
$$

Each distribution places probability $p$ uniformly on $(1,c]$ and the remaining probability uniformly on $(c,b]$.

| Candidate | Cut $c$ | Endpoint $b$ | Mass $p$ |
|---|---:|---:|---:|
| Distinguished $\star$ | $2-s$ | $2$ | $s$ |
| Challenger $i$ | $2-2d_i$ | $2-d_i$ | $1/2$ |

In both cases the density increases across the cut. Hence survival is concave up to the endpoint and log-concave wherever positive, establishing MHR.

The distinguished candidate has mean $2-s$. Since the receiver can always select this candidate, optimality implies $\mathbb E[v_A]\ge2-s$. Selecting challenger $i$ incurs a shortfall of at least $d_i$ from two. Consequently,
$$
\sum_i d_i\Pr(A=i)\le s
\quad\Longrightarrow\quad
\boxed{\sum_i d_iU_i\le2s}.
$$

This common budget constrains every feasible policy. The strategy is to show that different fairness benchmarks can separately consume a substantial fraction of it.

## Targeted experiments and benchmark guarantees

Fix challenger $i$ and set $q_i=s/(4d_i)$. The distinguished candidate pools every lower-interval realization with a fraction $(q_i-s)/(1-s)$ of upper-interval realizations. The target reveals its interval. All other challengers remain silent.

The pooled signal occurs with probability $q_i$ and produces posterior mean
$$
X_\star^P=2-\frac{s}{2}-\frac{s}{2q_i}
=2-\frac{s}{2}-2d_i.
$$
The target’s upper posterior, $2-3d_i/2$, strictly exceeds this quantity. The distinguished candidate wins in every other signal configuration. Independence therefore gives the target selection probability $q_i/2=s/(8d_i)$, which also lower-bounds its utility. The distinguished candidate retains utility at least $1/2$.

For rank $r+1$, publicly randomize over targets $i\ge r$ with probabilities $d_i/D_r$, where
$$
D_r=\sum_{i=r}^{m-1}d_i\le2d_r.
$$
Every eligible challenger receives utility at least $s/(8D_r)$. Only $r$ candidates can fall below this floor, so
$$
\operatorname{OPT}_{r+1}\ge\frac{s}{16d_r}.
$$

## Aggregating the incompatible requirements

For any single feasible vector, the first $r+1$ challengers constitute a candidate subset of size $r+1$. Geometric separation and the common budget yield
$$
\begin{aligned}
\sum_{r=0}^{m-1}d_rL_{r+1}(U)
&\le\sum_r d_r\sum_{i=0}^{r}U_i\\
&=\sum_iD_iU_i\\
&\le2\sum_i d_iU_i\le4s.
\end{aligned}
$$
Simultaneous approximation requires the same weighted sum to be at least $ms/(16C)$. Comparing bounds gives
$$
\boxed{C\ge\frac{m}{64}=\frac{n-1}{64}.}
$$

The proof in Lean uses the relaxed budget $4s$ and establishes $(n-1)/128$. The tighter $(n-1)/64$ above is an additional calculation outside the checked theorem.

**Scope.** The impossibility already follows from ranks $1,\ldots,n-1$, with a fixed common value bound and strict receiver incentives in the benchmark experiments. The construction permits different upper endpoints and discontinuous densities. Whether the same conclusion holds under identical full supports or smooth density requirements remains unresolved by this argument.
