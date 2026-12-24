# Do best responders converge to a common coordination cycle?

FE277 · v1 · Literature review through 24 December 2026

**George Loginov (2022) proves that every trajectory away from $(k, k)$ converges to *some* cycle, while leaving uniqueness and initial-condition independence open as a conjecture.** In *Cyclical behavior of evolutionary dynamics in coordination games with changing payoffs*, *International Journal of Game Theory* **51** (2022), pp. 1–27 (online 2021; `arXiv:2106.08224`), Equations (2)–(3), **Proposition 1** ([manuscript pp. 14–16](https://arxiv.org/pdf/2106.08224#page=14)) establishes that under best-response dynamics coupled with the linear threshold adjustment $y' = (r/s)(x - k)$, every trajectory starting away from the rest point $(k, k)$ approaches a periodic orbit. In the **Conclusion** ([manuscript pp. 27–28](https://arxiv.org/pdf/2106.08224#page=28)), Loginov explicitly conjectures that the limiting cycle is unique and shared by all such trajectories (alongside the corresponding question for smooth evolutionary revision protocols). FE277 resolves the **best-response branch** of that conjecture across the entire parameter domain $s > 0$, $r > 0$, $k \in (0, 1)$, for all locally absolutely continuous differential-inclusion trajectories under arbitrary tie-breaking on $x = y$.

## Related mathematical context

- **Discontinuous evolutionary dynamics and Filippov inclusions.** Best-response dynamics in population games give rise to differential inclusions with discontinuous right-hand sides on indifference manifolds. Because the switching line $x = y$ here contains a repelling Filippov sliding segment $[x_-, x_+]$ with genuinely non-unique trajectories, classical smooth planar theorems (such as standard Poincaré–Bendixson or Dulac criteria) do not automatically establish global uniqueness of limit cycles without controlling sliding, chattering, boundary starts, and the Poincaré return map directly.
- **Smooth evolutionary protocols in Loginov (2022).** Loginov's paper also examines smooth revision dynamics (outside the best-response differential inclusion) for the same changing-payoff coordination game. FE277 does **not** address smooth protocols; its scope is strictly the best-response differential inclusion stated in the specification.

## Strongest objection and scope

Could Loginov's Proposition 1—or general theory for piecewise-linear planar systems with two zones—immediately force uniqueness of the cycle? Two substantive obstacles stand in the way:

1. **Unrestricted tie-breaking and repelling sliding on $x = y$.** Solutions starting on $(x_-, x_+) \setminus \{k\}$ are genuinely non-unique and can slide or meet $\{x = y\}$ on irregular sets before escaping. Any global statement covering *all* locally absolutely continuous solutions without a fixed selection rule must prove escape from $x = y$, finite-time return from arbitrary initial conditions (including $x_0 \in \{0, 1\}$ and arbitrary $y_0 \in \mathbb{R}$), and forced transversal crossings outside $[x_-, x_+]$ directly from the differential inclusion.
2. **Transcendental uniqueness of the Poincaré fixed point.** Even after constructing the monotone return map $P = G \circ F$, the fixed-point system $g_+(b) = g_+(a)$ and $g_-(b) = g_-(a)$ couples two asymmetric logarithmic equations parameterized by $k \in (0, 1)$ and $\alpha = r/s > 0$. Establishing that $P$ has only one fixed point—ruling out multiple nested cycles—requires an exact reduction, here accomplished by eliminating $(a, b)$ in favor of $\Delta = \frac{1 + \alpha}{\alpha}(b - a)$ and proving strict monotonicity of $\Psi_k(\Delta) = (1 - k)h\!\left(\frac{\Delta}{2(1 - k)}\right) + k h\!\left(\frac{\Delta}{2k}\right)$ where $h(u) = u\coth u$.

## Verification of prior art and priority disclaimer

Per the offline zero-network review protocol, no live web search was executed during review. Novelty and prior-art status are assessed from the local `impact109.csv` rescan record (as of 2026-12-21, which located no prior resolution of Loginov's best-response uniqueness conjecture) and the cited source paper above. **We make no claim of discovery priority.**

[One-pager](../one-pager.md) · [Summary](../summary.md) · [Exercise](../exercise.md) · [Lean proof](../lean/Solution.lean) · [Scope review](scope.md) · [Decision](decision.md)
