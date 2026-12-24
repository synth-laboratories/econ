# Condensation obstructions and small-discount evolutionary games

FE261 · v1 · Literature review through 24 December 2026

**Hidekazu Yoshioka, Motoh Tsujimura, and Tomohiro Tanaka pose the model and leave small-discount existence open.** In *Non-exchangeable evolutionary and mean field games and their applications* (2025, journal volume 2026), §2.1, §3.3 equations (24)–(25), Proposition 4, Remark 6, and [§5, p. 29](https://arxiv.org/pdf/2506.02644#page=29), they establish existence under equations (24)–(25) only in the large-discount regime. Small-discount existence for fixed admissible primitives under the literal density formulation (with no singular component) was left unresolved.

## Earlier condensation and follow-up results

- **Yoshioka et al. (2025), graphon logit model** ([arXiv:2508.12523](https://arxiv.org/abs/2508.12523)) modifies the response specification and keeps a high-discount hypothesis for uniqueness; it does not resolve FE-261 under equations (24)–(25).
- **J. F. C. Kingman (1978)**, "A simple model for the balance between selection and mutation", *Journal of Applied Probability* 15(1):1–12 (§2–3), establishes classical Bose–Einstein-like condensation of stationary distributions under *myopic* mutation-selection balance, $(\delta - u + A)m = \delta\mu^0$, with no forward-looking Bellman operator ($\Phi \equiv U$). There $\Delta = \eta$ immediately gives the integrability obstruction $\delta \ge 1/K$.
- **R. Bürger and I. M. Bomze (1996)**, "Stationary distributions under mutation-selection balance: structure and properties", *Advances in Applied Probability* 28(1):227–251, further analyze the structure and condensation properties of stationary mutation-selection distributions in the myopic setting.

## Strongest objection and scope

Could Kingman's (1978) or Bürger–Bomze's (1996) condensation bound already refute FE-261 directly? In the myopic equation ($\Phi \equiv U$), the value gap equals the utility gap ($\Delta = \eta$), making the density denominator $\delta + A - u$ directly integrable or non-integrable against $\mu^0$. In FE-261's forward-looking mean field game (equations (24)–(25)), the quadratic Bellman equation yields $\Phi \ge U$, reversing that comparison to $\Delta \le \eta$. The myopic bound therefore fails to apply directly.

The resolution here couples the Bellman equation with the support condition $x^* \in \operatorname{supp}(\mu^0_y)$ to show $\max_x \Phi(x,y) = \Phi(x^*,y) = \bar u$ and derive the quadratic lower bound $\Delta(x) \ge \sqrt{\delta^2 + 2\delta\eta(x)} - \delta$. That yields the necessary condition $\delta > 1/(2K_y(m))$, the sharper integral inequality $1 \le I(\delta)$ with exact certificate $I(1/4) = 19/24 < 1$, and nonexistence throughout $(0, \delta_*)$ for $\delta_* \approx 0.341249$—contrasting with large-$\delta$ existence for $\delta > 1/2$ in the same counterexample.

As recorded in the independent review and the `data/impact109.csv` rescan (21 December 2026), no earlier resolution of the small-discount existence question in Yoshioka–Tsujimura–Tanaka (2025/2026, §5) was located. We make no claim of priority.
