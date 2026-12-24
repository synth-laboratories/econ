# Local tolls and load balancing on identical machines

FE274 · v1 · Literature review through 24 December 2026

**Dario Paccagnan, Rahul Chandan, Bryce L. Ferguson, and Jason R. Marden pose the higher-degree equality.** In their [2019 preprint (arXiv:1911.09806, §7, PDF p. 22)](https://arxiv.org/pdf/1911.09806#page=22) and *ACM Transactions on Economics and Computation* (2021) article *"Optimal Taxes in Atomic Congestion Games"*, they develop a linear-programming characterization of optimal local taxes for atomic polynomial congestion games, establish the affine ($d = 1$) equality $P_1 = Q_1 \approx 2.012067$, and conjecture that $P_d = Q_d$ holds for every degree $d \ge 2$. FE274 resolves that $d \ge 2$ conjecture in the affirmative and also includes $d = 1$ in the exact characterization $P_d = Q_d = L^*_{\le d}$.

## Earlier results on load balancing and taxes

- **Ioannis Caragiannis, Michele Flammini, Christos Kaklamanis, Panagiotis Kanellopoulos, and Luca Moscardelli** (ICALP 2006; *Algorithmica* 61(3):606–637, 2011), *"Tight Bounds for Selfish and Greedy Load Balancing"*, building on **Subhash Suri, Csaba D. Tóth, and Yunhong Zhou** (SPAA 2004; *Algorithmica* 47(1):79–96, 2007), establish the exact untolled Price of Anarchy $Q_1 \approx 2.012067$ for restricted identical-machine load balancing with linear latencies ($d = 1$) using a level-structured exact-step-1 instance and dual analysis, alongside $L_p$-norm bounds. They do not establish $P_d = Q_d$ for $d \ge 2$.
- **Ioannis Caragiannis, Christos Kaklamanis, and Panagiotis Kanellopoulos** (ESA 2006; *ACM Transactions on Algorithms* 7(1), 2010), *"Taxes for Linear Atomic Congestion Games"*, study taxation for linear ($d = 1$) atomic congestion games, including network-dependent taxes achieving Price of Anarchy $2$ and restricted taxes.
- **Vittorio Bilò and Cosimo Vinci** (EC 2016; *ACM Transactions on Economics and Computation* 7(3), 2019), *"Dynamic Taxes for Polynomial Congestion Games"*, analyze primal-dual and smoothness taxation mechanisms for atomic polynomial congestion games, including the affine local-tax value $\approx 2.012067$ and degree-$d$ bounds, without establishing $P_d = Q_d$ for $d \ge 2$.
- **Tim Roughgarden** (STOC 2009; *Journal of the ACM* 62(5), 2015), *"Intrinsic Robustness of the Price of Anarchy"*, introduces the $(\lambda, \mu)$-smoothness framework underlying the resource-level inequality used in the upper bounds.

## Scope distinctions and strongest objection

Could non-local taxes or the $d = 1$ smoothness program already close the question? **Dario Paccagnan and Martin Gairing** (EC 2021, [arXiv:2105.07480, p. 9](https://arxiv.org/pdf/2105.07480#page=9)), *"In Congestion Games, Taxes Achieve Optimal Approximation"*, allow *network-dependent* (non-local) tolls, which strictly outperform local tolls—reaching the Bell numbers $B_{d+1} = 2, 5, 15, 52, \dots$ rather than the local exact-step-1 bounds $L_d^* \approx 2.012, 5.101, 15.551, 55.452, \dots$—and therefore analyze a different model.

For local tolls, the affine equality $P_1 = Q_1 \approx 2.012067$ and the LP formulation of $P_d$ overlap directly with Paccagnan–Chandan–Ferguson–Marden (2019/2021), Caragiannis et al. (2006/2011; 2006/2010), and Bilò–Vinci (2016/2019). The present proof avoids linear programming duality and compactness by combining universal exact-step-1 equilibrium invariance against arbitrary real-valued local rules, a greedy dual recurrence directly at $L_j^*$, and a convexity-based Monotonization Lemma that simultaneously handles overlapping strategies and preserves untolled identical-machine equilibria.

We make no claim of priority.
