### Counterfactual — Experts with conditionally dependent signals

Suppose both experts have the publicly known weight $\lambda=1/2$, but their private signals may now be conditionally dependent given the state.

Write $\pi_\omega(s_1,s_2)$ for the joint signal distribution conditional on state $\omega$, and $m_{i,\omega}(s_i)$ for its marginal distributions. For a publicly known parameter $\delta\in[0,1]$, admissible experiments satisfy

$$
(1-\delta)m_{1,\omega}(s_1)m_{2,\omega}(s_2)
\leq \pi_\omega(s_1,s_2)
\leq (1+\delta)m_{1,\omega}(s_1)m_{2,\omega}(s_2)
$$

for every signal pair and both states.

Each expert observes only their own signal and reports odds

$$
\frac{r_i}{1-r_i}
=\left(\frac{\mu}{1-\mu}\right)^{1/2}
\frac{m_{i,1}(s_i)}{m_{i,0}(s_i)}.
$$

The aggregator observes both reports and knows $\delta$, but knows neither the common prior nor the marginal or joint signal distributions. The benchmark remains the Bayesian posterior $P$ conditional on both signals under their actual joint distribution.

Define

$$
R_{\mathrm{dep}}(\delta)
=\inf_f\sup_W
\mathbb E_W[(f(r_1,r_2)-P)^2],
$$

where the supremum ranges over all admissible finite or countably supported information structures.

**Question.** Which precise steps of the original half-weight recovery argument and minimax proof survive or fail under this relaxation of conditional independence? Determine the exact minimax regret $R_{\mathrm{dep}}(\delta)$ for every $\delta\in[0,1]$, establish matching lower and upper bounds, and determine whether the original product-of-reported-odds aggregation rule remains minimax optimal. What strict monotonicity and convexity conclusions hold as dependence uncertainty increases?