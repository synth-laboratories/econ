# Prior-invariant sequential information costs

FE279 · v1 · Literature review through 24 December 2026

**Alexander W. Bloedel and Weijie Zhong introduce the question and the benchmark cost.** In *"The Cost of Optimally Acquired Information"* (November 2025, `arXiv:2511.05466v1`), [§5.3, p. 37, footnote 56](https://arxiv.org/pdf/2511.05466v1#page=37) ([HTML §5.3](https://arxiv.org/html/2511.05466v1#S5.SS3)), Axiom 5, Definitions 4 and 11, and Theorem 5(iii), they establish the minimal likelihood-ratio (MLR) cost $M$ as a nontrivial prior-invariant sequential-learning-proof cost and rule out restricted subclasses. In §5.3 and footnote 56, they leave open whether any non-$\lambda M$ cost satisfies these conditions, with the domain left implicit.

## Comparison with the FE279 resolution

- **Full-domain specialization.** `specs/279.md` specifies the full probability simplex $P$ including all boundary faces, the weak topology on $R=\Delta(P)$, closed topological support $\mathrm{supp}(\Lambda)$ with only $\mathrm{supp}(\Lambda)\setminus T$ required finite, mean-preserving spreads defined via continuous convex test functions, arbitrary Polish-signal experiments, and identical-support prior invariance, with no continuity or separability imposed.
- **What Theorem 1 (and Lean) establishes.** On $|\Theta|=3$ (and more generally for every $|\Theta|\ge 3$), face-scaled multiples $C_\lambda(\pi)=\lambda_{\mathrm{supp}(b(\pi))}M(\pi)$ satisfy every stated axiom while admitting no single $\lambda>0$ with $C_\lambda=\lambda M$ on $R$. The flagship witness $C^*$ ($\lambda_{\{1,2,3\}}=2$, $\lambda_F=1$ for $|F|=2$) additionally satisfies strict positivity on $R\setminus T$, permutation symmetry, uniform boundedness in $[0,2]$, posterior separability (distinct from the stronger uniform posterior separability in Bloedel & Zhong), stratum continuity, and global weak lower semicontinuity.
- **What the offline manuscript adds beyond the Lean proof.** The companion manuscript (`manuscript.md`, audited offline in `review.md` and not formalized in Lean) proves a complete classification on every finite $|\Theta|\ge 2$: every admissible cost has the form $C_\lambda$ with no continuity, measurability, or separability hypotheses. In particular, single-$\lambda$ uniqueness holds unconditionally on $|\Theta|=2$, weak lower semicontinuity holds if and only if $\lambda_G\le\lambda_F$ for $G\subseteq F$ ($|G|\ge 2$), and no admissible cost (including $M$) is weakly continuous on $R$.

## Strongest objection and scope

Could prior invariance be strengthened to pairs of priors with *different* supports, ruling out face-scaled costs? No: even the benchmark $M$ itself fails cross-support invariance. On $\Theta=\{1,2,3\}$, the binary signal $\sigma_1=\sigma_2=\delta_0$, $\sigma_3=\delta_1$ yields $M(H(\sigma,(\frac{1}{2},\frac{1}{2},0)))=0$ while $M(H(\sigma,(\frac{1}{3},\frac{1}{3},\frac{1}{3})))=1$. Restricting prior invariance to identical-support pairs is therefore unavoidable, and together with boundary saturation $h_p(r)=1$ on proper subfaces it decouples the face scales $\lambda_F$ whenever $|\Theta|\ge 3$.

Likewise, imposing global weak lower semicontinuity does not eliminate $C^*$ because $1\le 2$. On the other hand, the single-face intuition behind Bloedel & Zhong's open question matches the two-state case $|\Theta|=2$, where the offline classification confirms that dropping continuity and separability yields no non-$\lambda M$ costs.

## Priority assessment

Based on the offline audit record (`data/impact109.csv`, rescan dated 2026-12-21, cited in the independent review) and comparison with Bloedel & Zhong (November 2025, `arXiv:2511.05466v1`), no earlier explicit resolution of the full-domain question or the assumption-free classification was located. The priority audit was conducted offline rather than via live web search. We make no claim of priority.
