# Correlated signals and fair submodular persuasion

FE255 · v1 · Literature review through 24 December 2026

**Yannan Bai, Kamesh Munagala, Yiheng Shen, and Davidson Zhu pose the correlated-signals question.** In *Fair Multi-Agent Persuasion with Submodular Constraints*, [FORC 2026 (LIPIcs Vol. 368, Article 14, §5, p. 15)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol368-forc2026/LIPIcs.FORC.2026.14/LIPIcs.FORC.2026.14.pdf#page=15) and [arXiv:2511.08538 (Theorem 4.9, p. 20)](https://arxiv.org/pdf/2511.08538#page=20), they prove an $O(K) = O(\log_{1+\varepsilon} V)$ simultaneous majorization approximation under the approximate receiver against **independent** signaling benchmarks. Section 5 leaves open whether an analogous simultaneous guarantee holds against joint (correlated) persuasion policies, continuing the correlated-signals question raised in §6 of the earlier single-selection paper by Banerjee et al. (as documented in the FE-255 intake record).

## Earlier tools used in the proof

- **Polymatroid level-set optimality (Edmonds, 1970):** The characterization of maximizers of a positive linear objective over a polymatroid by tightness on cumulative upper level sets is classical. Lemma 2 of the proof re-proves it from scratch via summation by parts and the greedy ordering so the disproof depends on no external combinatorial-optimization machinery.
- **Lorenz-dominant polymatroid base (sharpness at $K = 1$ only):** The auxiliary remark that $K = 1$ ($1 < V \le 1+\varepsilon$) admits a single factor-$2$ no-information policy uses the unique lexicographically optimal (Lorenz-dominant) base of a polymatroid, established by Fujishige (1980, *Math. Oper. Res.* 5(2):186–196) and Dutta & Ray (1989, *Econometrica* 57(3):615–635). This plays no part in the disproof itself.

## Strongest objection and scope

Could the gap between Theorem 4.9 and the correlated-signals benchmark arise merely from the rounding of posterior means by the approximate receiver? No: because the rounding map $\varphi_\varepsilon$ is nondecreasing, every exact-selection maximizer also maximizes the rounded weights, so the $\frac{46}{7M} = \frac{92}{7(n-1)}$ impossibility applies verbatim to exact selection as well. Nor does the failure rely on large $K$: it begins immediately at $K = 2$ ($V = 1 + \frac{3}{2}\varepsilon$) for every $\varepsilon \in (0,1]$. On the same instance family $\mathcal{I}(M,\varepsilon)$, restricting signals to factor independently across agents drops each individual benchmark $B_t$ from $\Theta(pW_t)$ to $O(p^2W_t)$, confirming that signal correlation — not the submodular constraint alone — drives the collapse.

The FrontierEcon intake rescan of 20 December 2026 recorded no matching resolution of FE-255. No live web search was performed during the offline independent review. We make no claim of priority.
