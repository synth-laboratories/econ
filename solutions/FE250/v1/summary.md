# Base-rate neglect and the shape of minimax forecast regret

### Setting and problem

Two experts forecast a binary state $\omega\in\{0,1\}$ with common prior $\Pr(\omega=1)=\mu$. Each observes a private discrete signal, with signals independent conditional on the state. Both experts give prior odds the same weight $\lambda\in[0,1]$. Writing $p_i(s)$ and $q_i(s)$ for signal probabilities conditional on states one and zero, respectively, expert $i$ reports odds

$$
\frac{r_i}{1-r_i}
=\left(\frac{\mu}{1-\mu}\right)^\lambda
\frac{p_i(s_i)}{q_i(s_i)}.
$$

At $\lambda=1$, experts are Bayesian. At $\lambda=0$, they ignore the prior entirely.

An aggregator knows $\lambda$ and observes both reports but knows neither the prior nor the experiments. Its benchmark is the Bayesian posterior $P$ conditional on both signals. Completing the square converts excess expected squared loss into expected squared posterior error. The optimal worst-case regret is therefore

$$
R(\lambda)=\inf_f\sup_W
\mathbb E_W[(f(r_1,r_2)-P)^2],
$$

where $f$ ranges over deterministic aggregation rules and $W$ over admissible information structures.

### The exact result

Writing $c=1-2\lambda$, the minimax value is

$$
\boxed{
R(\lambda)=\sup_{h>0}
\frac{(e^{2ch}-1)^2}
{4(1+e^{2ch})(1+e^{2h})}
}
$$

**Regret strictly decreases on $[0,1/2]$, reaches zero at $1/2$, and strictly increases on $[1/2,1]$.** Consequently, regret is quasiconvex, although the two sides need not be symmetric.

The economic mechanism follows directly from conditional independence. Multiplying reported odds gives

$$
\frac{P}{1-P}
=\left(\frac{\mu}{1-\mu}\right)^c
\frac{r_1r_2}{(1-r_1)(1-r_2)}.
$$

Bayesian experts collectively incorporate the prior twice. Half-weight experts collectively incorporate it exactly once, allowing the aggregator to recover $P$ without knowing $\mu$.

### The crux and proof strategy

Away from half-weight, identical reports can imply different posteriors. The central difficulty is proving that a simple pair of indistinguishable information structures captures the entire worst-case regret.

For the lower bound, define $L(t)=e^{2t}/(1+e^{2t})$, choose $\mu=L(h)$ with $h>0$, and give each expert a binary experiment. A designated signal occurs with probability $e^{-2\lambda h}$ in state one and certainty in state zero. Both experts receiving this signal report $1/2$. The event has probability and posterior

$$
M=\frac{1+e^{2ch}}{1+e^{2h}},
\qquad p=L(ch).
$$

Reversing the state labels preserves the reports and event probability while changing the posterior to $1-p$. Any common forecast incurs squared error of at least $(p-1/2)^2$ in one world. Multiplying by $M$ gives exactly the expression inside the supremum.

For the matching upper bound, let $B$ equal that supremum and write $u$ for half the logarithm of the product of reported odds. Each candidate prior coordinate $h$ implies posterior $L(u+ch)$. Construct an interval around this posterior with radius $\sqrt B\,\rho$, where, setting $a=\frac12\log(15/13)$,

$$
\rho^2=
\begin{cases}
(1-P)/(1-\mu),&h\ge a,\\
P/\mu,&h\le-a,\\
1,&|h|<a.
\end{cases}
$$

These multipliers satisfy $\mathbb E_W[\rho^2]=1$, so any forecast simultaneously belonging to all candidate intervals guarantees regret at most $B$.

The key technical lemma establishes pairwise interval overlap. Weighted arithmetic-geometric mean inequalities eliminate the common report coordinate, and convex interpolation reduces the remaining estimates to six endpoint inequalities. Pairwise overlap guarantees a common forecast, establishing sharpness.

### Strictness and scope

For fixed $h>0$, the displayed objective strictly increases as $c$ moves away from zero on either side. For $0<|c|<1$, it vanishes as $h\to0$ and $h\to\infty$, so its positive maximum occurs at a finite interior point. Evaluating any more extreme exponent at that maximizer proves strict monotonicity.

The result covers arbitrary finite or countably supported conditionally independent experiments, including heterogeneous experiments. It concerns robust aggregation under a known common weight and establishes no general welfare ranking of individual experts’ forecasting behavior.

## Prior work

[Yuqing Kong, Shu Wang and Ying Wang](https://arxiv.org/pdf/2406.13490#page=11) posed the minimax conjecture. Their Theorem 2 and Table 1 supply the lower bound and the two indistinguishable worlds. They also explain exact pooling at half weight. The contribution here is the matching upper bound for every weight, obtained by intersecting intervals of feasible forecasts. This yields the exact minimax curve and strict monotonicity on both sides of its minimum.

**Earlier solution for Bayesian forecasters.** [Evidence Press, Theorem 2](https://evidencepress.org/releases/hidden-base-rate-forecast-combination/) already gives the exact value at weight one and an explicit optimal rule, allowing more general signal spaces. Its [14 December 2026 candidate manuscript](https://doi.org/10.5281/zenodo.25212704) uses a related conditional-density bound. The manuscript is AI-assisted and has not been peer reviewed. No priority is claimed for that endpoint.
