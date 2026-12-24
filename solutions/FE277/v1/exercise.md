# FE277 · Comprehension exercise

Answer all six questions using only [one-pager.md](one-pager.md) (2 points each; 12 points total).

## Reconstruct the argument

1. State the differential-inclusion laws for $(x, y)$ and the definitions of $\alpha$, $x_-$, and $x_+$. Explain why $x(t) \in [0, 1]$ is forward invariant for every admissible trajectory (while $y(t)$ need not remain in $[0, 1]$), and why the initial condition $(k, k)$ must be excluded from the global-convergence claim.
2. Why is $[x_-, x_+]$ a repelling Filippov sliding segment admitting genuinely non-unique trajectories, and how does the global contradiction proof of diagonal escape rule out eternal sliding, eternal chattering (even on a positive-measure Cantor set), and reaching $(k, k)$ from outside without imposing any tie-breaking selection?
3. Define the first integrals $H_\pm$ and their diagonal restrictions $g_\pm$, explain how the monotonicity profiles of $g_+$ and $g_-$ yield the continuous, strictly increasing Poincaré return map $P = G \circ F : [0, x_-] \to (0, x_-)$, and explain why every trajectory with $z(t_1) \neq 0$ returns to $x = y$ in finite time outside $[x_-, x_+]$ and thereafter crosses transversally under arbitrary tie-breaking (including boundary starts at $x \in \{0, 1\}$).
4. Starting from $g_+(b) = g_+(a)$ and $g_-(b) = g_-(a)$ at a fixed point $a \in (0, x_-)$ of $P$ with $b = F(a)$, derive the scalar equation $\Psi_k(\Delta) = 1 + 1/\alpha$ (with $\Delta = \frac{1 + \alpha}{\alpha}(b - a)$ and $h(u) = u\frac{e^{2u} + 1}{e^{2u} - 1}$), prove that $\Psi_k$ is strictly increasing on $(0, \infty)$ so $a^*$ is unique, and explain why $P^n(a_0) \to a^*$ monotonically for every $a_0 \in [0, x_-]$.
5. Give the half-periods $T_+^*, T_-^*$ and full period $T^*$ of the explicit periodic solution $(x^*, y^*)$ tracing $\Gamma = \Gamma_+ \cup \Gamma_-$, explain how both inclusions $\omega(x, y) \subseteq \Gamma$ and $\Gamma \subseteq \omega(x, y)$ follow from $a_n \to a^*$ and $b_n \to b^*$, and show why no second cycle $\Gamma' \neq \Gamma$ can exist.

## Required counterfactual

6. Replace $k \in (0, 1)$ by the boundary value $k = 1$ while keeping $s > 0$, $r > 0$ ($\alpha = r/s > 0$), and admissible trajectories on $t \ge 0$ starting in $[0, 1] \times \mathbb{R} \setminus \{(1, 1)\}$. Which parts of the proof survive (addressing $x_-$, $x_+$, forward invariance, diagonal escape, and the lower half-plane $x < y$), exactly where and why does the proof break down on the upper half-plane $x > y$, and what are the existence of cycles and the $\omega$-limit sets of admissible trajectories when $k = 1$?

[One-pager](one-pager.md) · [Summary](summary.md) · [Lean proof](lean/Solution.lean) · [Decision](review/decision.md)
