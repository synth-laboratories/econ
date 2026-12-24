# Equal tail exponents and the efficiency of social learning

FE265 · v1 · Literature review through 24 December 2026

**Arieli, Babichenko, Müller, Pourbabaee, and Tamuz (2025) characterize efficiency for unequal tail exponents and leave the equal-exponent case open.** In *The Hazards and Benefits of Condescension in Social Learning*, *Theoretical Economics* 20(1):27–56 ([DOI:10.3982/TE5743](https://doi.org/10.3982/TE5743); [EconStor PDF, p. 8](https://www.econstor.eu/bitstream/10419/320280/1/192052424X.pdf#page=8)), Theorem 1 establishes that when the true signal law $F$ and the agents' misspecified model law $G$ have *different* tail exponents ($\alpha_G \neq \alpha_F$), asymptotic learning and efficient learning are equivalent and occur precisely under mild condescension ($\alpha_G - \alpha_F \in (0, 1)$). In §3 (p. 33, immediately after Theorem 1) and note 5, the authors explicitly leave open the boundary case of equal tail exponents ($\alpha_G = \alpha_F$). FE-265 resolves that equal-exponent question affirmatively: equal tail exponents do not determine efficiency.

## Earlier social-learning efficiency results

- **Dinah Rosenberg and Nicolas Vieille (2019)**, *On the Efficiency of Social Learning*, *Econometrica* 87(6):2141–2168 ([DOI:10.3982/ECTA15195](https://doi.org/10.3982/ECTA15195)), introduce the finite-expected-errors efficiency criterion $W = \mathbb{E}[\sum_{n=1}^\infty \mathbf{1}\{a_n \neq \theta\}] < \infty$ in correctly specified sequential social learning ($F = G$) and show that for tail-regular signals with exponent $\alpha$, learning is efficient if and only if $\alpha < 1$.
- **Wade Hann-Caruthers, Vadim V. Martynov, and Omer Tamuz (2018)**, *The Speed of Sequential Asymptotic Learning*, *Journal of Economic Theory* 173:383–409 ([DOI:10.1016/j.jet.2017.11.003](https://doi.org/10.1016/j.jet.2017.11.003)), analyze the rate of convergence and wrong-herd durations in correctly specified sequential social learning ($F = G$).
- **Liu and Rahimian (2025)**, [arXiv:2502.19525](https://arxiv.org/abs/2502.19525), study sequential social learning under privacy-altered action observations rather than misspecified symmetric signal laws sharing a tail exponent.

None of the well-specified results cover misspecified updates $G \neq F$, and Arieli et al.'s Theorem 1 explicitly excludes $\alpha_G = \alpha_F$.

## Strongest objection and scope

Could the well-specified dichotomy ($\alpha < 1$ efficient, $\alpha \ge 1$ inefficient) simply persist whenever $F$ and $G$ share the same tail exponent $\alpha$? The answer is no—in *both* directions. Even when $F((0,x]) \sim c_F x^\alpha$ and $G((0,x]) \sim c_G x^\alpha$ share the exact same exponent $\alpha > 0$, misspecification rescales the step-$k$ wrong-run breaking hazard from $\frac{1}{\alpha k}$ to $\frac{c_F}{\alpha c_G k}$, while right-run error probabilities remain $O(k^{-1 - 1/\alpha})$ and summable for every $\alpha > 0$. Consequently, the leading tail-constant ratio $c_F / c_G$ flips efficiency across $\alpha$ at **every** $\alpha > 0$:

- At $\alpha \ge 1$ (where well-specified learning is inefficient), constant-factor condescension $c_F / c_G > \alpha$ restores efficiency—demonstrated cleanly and formalized in Lean at $\alpha = 1$ with $G = \mathrm{Uniform}(0,1)$ and $f_{\mathrm{eff}}(q) = 3(q^5 + (1-q)^5)$ ($W \le 42$).
- At $\alpha < 1$ (where well-specified learning is efficient), sufficient constant-factor anti-condescension $c_F / c_G < \alpha$ breaks efficiency (Theorem 2 in the prose manuscript, verified numerically across $\alpha \in \{0.3, 0.5, \dots, 5.0\}$).

Theorem 2 deliberately makes no claim on the exact critical boundary $c_F / c_G = \alpha$, where efficiency is sensitive to subleading tail terms (e.g., logarithmic factors that preserve the tail exponent $\alpha$). Theorem 1 alone suffices to settle the existential question of FE-265 and is the result formalized in [`../lean/Solution.lean`](../lean/Solution.lean).

## Priority note

In the FrontierEcon literature rescan (`data/impact109.csv`, row 149 / FE-265, as of 2026-12-21), no published or preprint resolution of Arieli et al.'s equal-exponent question was located. That record reflects an offline catalog audit rather than an exhaustive priority search. **We make no claim of discovery priority.**

[One-pager](../one-pager.md) · [Technical summary](../summary.md) · [Review decision](decision.md) · [Scope review](scope.md)
