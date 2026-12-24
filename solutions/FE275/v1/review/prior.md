# Coboundary memory rules and cooperative partners

FE275 · v1 · Prior-art review (offline; relies on 21 December 2026 rescan record)

**Nikoleta E. Glynatsi, Ethan Akin, Martin A. Nowak, and Christian Hilbe formulate the affine equalizer family and pose the question.** In *Conditional cooperation with longer memory*, PNAS (2024), p. 5, and [Supporting Information pp. 15–17, Remark 1(ii), Eq. (52), and final question on p. 17](https://pure.mpg.de/rest/items/item_3628530_4/component/file_3628531/content#page=17), they introduce the candidate affine equalizer family $\mathcal C_{n,b,c,\varepsilon}$ and ask whether every reactive-$n$ partner under positive implementation errors must belong to it. Their SI Theorem 8 treats approximate equilibria rather than exact partners at fixed $\varepsilon > 0$.

## Earlier and related results

- **Press & Dyson (2012, PNAS)** and **Akin (2016)** establish the classic memory-$1$ zero-determinant and equalizer foundations for repeated games.
- **Lesigang et al. (2025), Theorem 3.1** study best-response structure in this setting.
- **[Lesigang et al. (2026), p. 2](https://arxiv.org/pdf/2606.27653#page=2)** characterize one-lag ($n = 1$) strategies in additive games.

## Strongest objection and scope

Could earlier results already cover the counterexample? The sufficiency of the affine slice in Eq. (52) of Glynatsi, Akin, Nowak, & Hilbe (2024) is known prior art, and the $n = 1$ case is covered by Press & Dyson (2012), Akin (2016), and Lesigang et al. (2026). The distinction here lies in the nonlinear discrete-time coboundary obstruction at $n \ge 3$ under exact fixed-$\varepsilon$ partner optimality against arbitrary nominal memory-$n$ deviations (including deviations using both players' histories).

At $n = 3$, $b = 4$, $c = 1$, $\varepsilon = 1/4$, the rule $p(d_1, d_2, d_3) = \frac{1}{2} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ equalizes payoffs at $2$ against every memory-$3$ strategy, achieves $\pi_u(p, p) = 3/(1 + 2u) \to 3 = b - c$, and has nonzero cross-difference $1/4$. In the accompanying manuscript, Theorem 2 further characterizes all reactive-$n$ partners for $n \ge 1$ (showing the candidate family is exact for $n \in \{1, 2\}$ and strictly smaller for every $n \ge 3$ whenever $c/b < 1 - 2\varepsilon$); the Lean 4.36.0 formalization covers the concrete $n = 3$ disproof resolving the posed universal question.

This comparison relies on the offline `data/impact109.csv` record (row `number=275`, `key=MT17-W`), whose 2026-12-21 rescan records no matching resolution located as of 2026-12-21. No fresh online search was run for this release package. We make no claim of priority.
