# FE-265 · Comprehension Exercises

Answer all six questions using only [one-pager.md](one-pager.md). Each question is worth 2 points (12 points total).

## Reconstruct the argument

1. **(2 pts) Model, tail condition, and witnesses.** Specify the conditional signal laws, the agent action rule and misspecified public-odds update, the tail-exponent condition, and the definition of efficiency. State the answer to FE-265 together with the three densities $g, f_{\mathrm{in}}, f_{\mathrm{eff}}$ used at $\alpha = 1$, including how distinctness from $G$ and common tail exponent $\alpha = 1$ are verified.

2. **(2 pts) State-symmetry reduction and exact Uniform odds dynamics.** Explain why the asymmetric tie-breaking rule $q_n \ge 1 - p_{n-1}$ does not invalidate the state-symmetry reduction $W = \mathbb{E}_1[\sum_{n=1}^\infty \mathbf{1}\{a_n = 0\}]$. For $G = \mathrm{Uniform}(0,1)$, derive the exact update rules for $R_n$ and $S_n := 1/R_n$, and prove the resulting pathwise entry bounds $R_{\sigma_r} > 2$ and $S_{\tau_r} \in (2, 3]$.

3. **(2 pts) Inefficiency of $(F_{\mathrm{in}}, G)$.** Reconstruct the proof that $W = \infty$ under $f_{\mathrm{in}}(q) = \frac{1}{2} + 3q(1-q)$ and $G = \mathrm{Uniform}(0,1)$. Identify the event $E_N$, the exact threshold sequence $y_k$, the inequality bounding $J_{F_{\mathrm{in}}}(y)$ on $(0, 1/4]$, and the telescoping product yielding harmonic divergence.

4. **(2 pts) Wrong-run decomposition and uniform run-length bound for $(F_{\mathrm{eff}}, G)$.** State the pathwise wrong-run decomposition and explain how the proof bounds $\mathbb{E}_1[\mathbf{1}\{\tau_r < \infty\} L_r] \le 7\,\mathbb{P}_1(\tau_r < \infty)$ for $f_{\mathrm{eff}}(q) = 3(q^5 + (1-q)^5)$ without appealing to continuous-state strong-Markov theorems. Include the polynomial lower bound on $J_{F_{\mathrm{eff}}}(y)$, the telescoping product for $m \ge 4$, and why $\mathbb{P}_1(\sigma_r < \infty) = \mathbb{P}_1(\tau_r < \infty)$.

5. **(2 pts) Right-run escape and the $W \le 42$ bound.** Show how the proof derives the geometric decay $\mathbb{P}_1(\tau_{r+1} < \infty) \le \frac{5}{6}\mathbb{P}_1(\tau_r < \infty)$ from $I_{F_{\mathrm{eff}}}(x) \le 3x^2$ and $R_{\sigma_r} > 2$, and explain how combining the wrong-run and right-run bounds certifies $W \le 42 < \infty$.

## Required counterfactual

6. **(2 pts) Keeping the $3\times$ condescension ratio while raising $\alpha$ to $4$.** Keep the exact same tail-constant ratio $c_F / c_G = 3$ as in the efficient $\alpha = 1$ witness $(F_{\mathrm{eff}}, G)$, but raise the common tail exponent from $\alpha = 1$ to $\alpha = 4$: take $G_4$ with $G_4((0,x]) = 8x^4$ on $(0, 1/2]$ and $F = H_{4,24,\delta}$ with $F((0,x]) = 24x^4$ on $(0, \delta]$ (for admissible $\delta$, e.g. $\delta = 1/4$, where $2c\delta^4 = 3/16 < 1$). Is learning efficient or inefficient? Identify precisely which mechanism of the efficiency proof survives and which breaks—giving the asymptotic rates of both $I_F(x_k)$ during right runs and $J_F(y_k)$ during wrong runs—and state the exact threshold on $c_F / c_G$ (and $c_F$) required to restore efficiency at $\alpha = 4$.
