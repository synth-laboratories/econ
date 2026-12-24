# Optimal truthful unit-interval covering for four agents

FE241 · v1 · Literature review through 24 December 2026

**Alexandros A. Voudouris (2026) resolves the $5/4$ bound within rank lotteries and leaves the $(9/8, 5/4)$ gap open for general rules.** In *Optimal Rank Lotteries for Truthful Unit-Interval Covering*, `arXiv:2608.24193v2`, [§6, p. 12](https://arxiv.org/pdf/2608.24193v2#page=12) and [p. 9](https://arxiv.org/pdf/2608.24193v2#page=9), Voudouris proves the $5/4$ upper bound achieved by the uniform rank lottery $\frac{1}{2}\delta_{f_2} + \frac{1}{2}\delta_{f_3}$ and establishes that $5/4$ is optimal among *rank lotteries*. For arbitrary universally strategyproof randomized rules—without restricting to rank-based selection, onto-reports, or anonymity—§6 retains an open gap between $9/8$ and $5/4$. FE241 closes that gap at $C^* = 5/4$.

## Earlier covering and strategyproofness results

- **Hervé Moulin (1980)**, *On strategy-proofness and single peakedness*, *Public Choice* 35(4):437–455, characterizes unanimous deterministic strategyproof rules on the line as generalized median (phantom) rules under single-peaked preferences.
- **Kim C. Border and James S. Jordan (1983)**, *Straightforward elections, unanimity and phantom voters*, *Journal of Economic Theory* 30(1):109–123, extend this characterization to multidimensional Euclidean settings.

Both classical theorems apply to uncapped single-peaked or Euclidean costs and do **not** govern the capped unit-interval covering cost $\min\{1, |s_i - y|\}$.

## Strongest objection and scope

Could a known characterization of deterministic strategyproof rules immediately reduce general USP lotteries to Moulin generalized medians or rank lotteries? Under capped costs, that reduction fails outright: the rules $f_p$ and $g_q$ documented in `research.md` switch between a phantom median and an order statistic once the extreme report sits at distance at least $1$ from the phantom, making them unanimous and deterministic strategyproof on all of $\mathbb{R}^4$ yet non-monotone. On separated single-anchor pairs such as $(0, \frac{9}{10}, 5, 5)$ and $(0, 0, 5, \frac{59}{10})$, $f_{49/10}$ achieves average ratio $\frac{21}{20} = 1.05 < \frac{5}{4}$, so separated-cluster bounds cannot close the gap.

FE241 avoids Moulin/Border–Jordan characterizations and avoids assuming anonymity, onto-reports, rank-based selection, or continuity, using a shared-midpoint pair $(0, 0, a, 2a)$ and $(0, a, 2a, 2a)$ over a fine grid $Q_m$ of $4m + 1$ points to force local rigidity directly from raw strategyproofness. The same construction gives the exact deterministic optimum $C_{\mathrm{det}}^* = 3/2$ and remains valid at $C^* = 5/4$ even when zero-optimum profiles are omitted from the guarantee.

Per the zero-network review constraint, no live web search was executed in the independent review. Novelty is assessed from the local `impact109.csv` rescan record (which notes no matching resolution located as of 2026-12-20) and the cited literature above. No claim of priority is made.
