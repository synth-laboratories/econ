# Optimizing incremental learning twice strictly raises its cost

FE281 · v1 · Literature review through 24 December 2026

**Alexander W. Bloedel and Weijie Zhong (2025) prove idempotence for unrestricted sequential learning $\Phi$ and leave general idempotence of the incremental-learning operator $I$ open.** In *The Cost of Optimally Acquired Information* (November 2025), `arXiv:2511.05466v1`, [§6.2, Table 5 and fn. 67, p. 42](https://arxiv.org/pdf/2511.05466v1#page=42), together with Definition 9 and Online Appendix B.6.1, Bloedel and Zhong introduce both the unrestricted sequential-learning cost operator $\Phi$ and the incremental-learning cost operator $I$ (defined as the supremum of $\Phi(D_{\mathcal{U}})$ over relatively open covers $\mathcal{U}$ of the feasible-prior set $B(D)$).

## What was known in the source paper

- **Unrestricted sequential learning ($\Phi$):** Bloedel and Zhong's Theorem 1 establishes that sequential learning exhausts optimization—that is, $\Phi(\Phi(D)) = \Phi(D)$ (idempotence of $\Phi$). In our analysis, Lemma 1(4) recovers this unrestricted fixed-point property $\Psi(\Phi(D)) = \Phi(D) = \Phi(\Phi(D))$ as a preliminary step from the finiteness restriction on $\mathrm{supp}(\Lambda) \setminus T$.
- **Incremental learning ($I$):** Proposition 2 and Online Appendix B.6.1 of Bloedel and Zhong (2025) establish properties of incremental learning under special or conditional hypotheses, while §6.2 (Table 5 and footnote 67, p. 42) explicitly leaves open whether $I$ satisfies general idempotence ("Exhausts Optimization"), i.e., whether $I(I(C))(\pi) = I(C)(\pi)$ holds for all direct costs $C$ vanishing on $T$ and all belief laws $\pi$.

## What FE-281 resolves

1. **Universal direction:** For every finite $|\Theta| \ge 2$, every $C \in \mathcal{D}$, and every $\pi \in R$, $I(I(C))(\pi) \ge I(C)(\pi)$ always holds, because $I(C)$ is itself an exact fixed point of $\Psi$ and $\Phi$ and $\{P\}$ covers $B(I(C))$. Thus idempotence can fail only strictly upward.
2. **Primary disproof (formalized in [../lean/Solution.lean](../lean/Solution.lean)):** For every finite $|\Theta| \ge 2$, an explicit direct cost $C$ and two-point belief law $\pi$ satisfy $I(C)(\pi) = \frac{1}{18} < +\infty = I(I(C))(\pi)$. The failure is driven by feasible-prior shrinkage $B(I(C)) \subsetneq B(C)$: an open cover in the first application eliminates macroscopic jumps that sustained a separating hyperplane in $B(C)$, disconnecting $B(I(C))$ for the outer application.
3. **Strongest objections and companion strengthenings:** One might ask whether the failure is merely an artifact of discontinuity of $C$ or of $+\infty$ values. Companion constructions (verified analytically and in exact rational arithmetic, though not formalized in Lean) rule out both objections:
   - *Weak lower semicontinuity:* An explicit weakly lower semicontinuous direct cost $C_{\mathrm{lsc}}$ on $R$ still satisfies $0 < I(C_{\mathrm{lsc}})(\pi) < 4 < +\infty = I(I(C_{\mathrm{lsc}}))(\pi)$ for every $|\Theta| \ge 2$.
   - *Strictly finite values:* For every $|\Theta| \ge 3$, excising a partial codimension-1 wall rather than a separating hyperplane yields strictly finite separation $0 < I(C)(\pi) = \frac{5}{576} < \frac{1}{48} \le I(I(C))(\pi) \le 24 < +\infty$.

## Scope of the literature check

Per the zero-network review constraint, no live web search was executed during the independent review. Novelty is assessed from the cited source paper and the local `impact109.csv` rescan record (which records no prior resolution located as of 2026-12-21). **We make no claim of discovery priority.**

Related files: [One-pager](../one-pager.md) · [Summary](../summary.md) · [Decision](decision.md) · [Scope review](scope.md) · [Lean proof](../lean/Solution.lean)
