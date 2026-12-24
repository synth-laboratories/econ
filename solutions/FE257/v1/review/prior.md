# Finite-player error rate for correlated equilibria in mean-field games

FE257 · v1 · Literature review through 24 December 2026

**Paul Muller, Romuald Elie, Mark Rowland, Mathieu Laurière, Julien Perolat, Sarah Perrin, Matthieu Geist, Georgios Piliouras, Olivier Pietquin, and Karl Tuyls (2022) prove $O(N^{-1/2})$ for finitely supported correlation devices and $O(N^{-1/4})$ for general devices, leaving sharpness of the $N^{-1/4}$ rate open.** In *Learning Correlated Equilibria in Mean-Field Games*, [§5.1, pp. 31–32](https://arxiv.org/pdf/2208.10138#page=32) (`arXiv:2208.10138`), Muller et al. introduce mean-field correlated and coarse correlated equilibria driven by a correlation device $\rho$ on $\Delta(\Pi)$ and study their finite-player approximation error:

- **Theorem 24 (finitely supported $\rho$):** establishes an $O(N^{-1/2})$ finite-player approximation bound when $\rho$ has finite support on $\Delta(\Pi)$.
- **Theorem 25 (general Borel $\rho$):** extends finite-player approximation to arbitrary devices $\rho$ on $\Delta(\Pi)$ but only at the slower $O(N^{-1/4})$ rate, leaving open whether non-finitely-supported correlation devices can force an $\Omega(N^{-1/4})$ gap for CE or CCE.

FE257 settles this question in the negative: the finite-player approximation error satisfies a universal $O(N^{-1/2})$ upper bound for **every** Borel probability measure $\rho$ on $\Delta(\Pi)$, with constants independent of $\rho$ and $|\Pi|$, and an explicit non-finitely-supported $T = 1$ witness attains $\Theta(N^{-1/2})$.

## Related literature

- **Discrete-time finite-state propagation of chaos:** Coupling an interacting $N$-player mean-field game to $N$ independent McKean–Vlasov trajectories driven by the deterministic population flow is a classical paradigm in mean-field game theory and underpins finite-support approximations such as Theorem 24 of Muller et al. (2022).
- **Linear-programming selection of coarse equilibria ([arXiv:2606.20062](https://arxiv.org/abs/2606.20062)):** Recent follow-up work on computing optimal coarse correlated equilibria via linear programming, noted in the 2026-12-21 local rescan as addressing computation/selection rather than resolving the finite-player convergence rate gap in Theorem 25.

## Strongest objection and scope

Could a non-finitely-supported device $\rho$ placing mass arbitrarily close to the boundary of $\Delta(\Pi)$—where some policy types have arbitrarily small weight $\nu(\pi) \ll 1$—defeat an $O(N^{-1/2})$ rate because empirical policy counts $N_\pi = |\{i : \pi^i = \pi\}|$ fail to concentrate proportionally around $\nu(\pi)$? That obstruction arises only if one conditions on empirical policy counts $N_\pi$ or approximates $\rho$ by finitely supported measures and truncates rare policy types at threshold $\delta \asymp N^{-1/4}$.

FE257 avoids both steps by fixing $\nu \in \Delta(\Pi)$ and coupling the $N$-player system directly via an explicit maximal (total-variation) coupling to $N$ independent trajectories whose obeying states $Y_t^2, \dots, Y_t^N$ are unconditionally i.i.d. draws from the mixture distribution $m_t^\nu = \sum_{\pi \in \Pi} \nu(\pi)\mu_t^{\nu,\pi}$. Because every cross term in $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2]$ vanishes and $\mathbb{E}[\|\delta_{Y_t^i} - m_t^\nu\|_2^2] = 1 - \|m_t^\nu\|_2^2 \le 1$, the resulting $O(N^{-1/2})$ bound is completely uniform in $\nu \in \Delta(\Pi)$ and integrates against any Borel probability measure $\rho$ with zero loss in exponent. Both time-indexed policies (`Policy X A T`) and stationary policies (`X → A` with time encoded in `X`), as well as both raw gains $D_N - D_\infty$ and nonnegative incentive tolerances $\varepsilon_N - \varepsilon_\infty$, are formalized in [`../lean/Solution.lean`](../lean/Solution.lean).

Per the zero-network review constraint, no live web search was executed in the independent review. Novelty is assessed from the local `impact109.csv` rescan record (noting no prior resolution closing Theorem 25's $O(N^{-1/4})$ bound to a $\rho$-uniform $O(N^{-1/2})$ bound as of 2026-12-21) and the cited sources above. **We make no claim of discovery priority.**

[One-pager](../one-pager.md) · [Summary](../summary.md) · [Decision](decision.md) · [Scope review](scope.md)
