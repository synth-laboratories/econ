# FE255 · Review decision

**Full answer to the listed question. Human technical review pending.**

No. No absolute constant $C \ge 1$ guarantees that a single joint persuasion policy with the approximate receiver simultaneously achieves $L_k(U) \ge B_k/(CK)$ for every $k = 1,\dots,n$. For every $\varepsilon \in (0,1]$ and every integer $M \ge 2$, the explicit Star Correlated-Persuasion Bottleneck $\mathcal{I}(M,\varepsilon)$ ($n = 2M+1$, $V = 1+\frac{3}{2}\varepsilon$, $K = 2$) forces $\min_{1\le k\le n} L_k(U)/B_k < \frac{46}{7M} < \frac{7}{M}$ across all joint policies; setting $M = \lceil 14C \rceil$ refutes every $C \ge 1$.

## What to check

FE-255 asks whether there exists $C \ge 1$ such that for every valid instance and $\varepsilon \in (0,1]$, one joint policy with the approximate receiver simultaneously satisfies $L_k(U) \ge B_k/(CK)$ for all $k = 1,\dots,n$. To refute it, it suffices to exhibit for every $C \ge 1$ and $\varepsilon \in (0,1]$ an instance with $B_k > 0$ on which every approximate-receiver policy violates the bound for some $k$.

Both `FE255.fe255_disproof` (over general probability-space extensions with arbitrary signal sub-$\sigma$-algebras) and `FE255.fe255_disproof_kernels` (over literal Markov signal kernels $\kappa$ and randomized tie-breaking kernels $\tau$) prove the exact negation of that statement in Lean. The counterexample `starInstance` satisfies $0 < n = 2M+1$, $1 < V = 1+\frac{3}{2}\varepsilon$, finite nonnegative nondecreasing submodular $f$ with $f(\emptyset)=0$, and independent Borel probability marginals supported on $[1,V]$.

In `fe255_disproof`, `ApproxPolicy` permits arbitrary signal spaces, public randomization, and even $v$-dependent tie-breaking among approximate maximizers, which strictly strengthens the impossibility. In `fe255_disproof_kernels`, `KernelApproxPolicy` models arbitrary measurable signal spaces, joint Markov kernels without per-agent factorization, and randomized measurable tie-breaking via `KernelApproxPolicy.toApproxPolicy`. The benchmark $B_k$ uses `ExactPolicy`; the witness `starWitnessPolicy` uses a deterministic 1-bit `Bool`-valued signal and deterministic allocation, so the lower bound on $B_t$ holds without benchmark inflation.

Specification · [Independent statement review](scope.md)

## Prior work

Bai, Munagala, Shen, and Zhu (FORC 2026 §5; arXiv:2511.08538 Theorem 4.9) establish an $O(K)$ simultaneous guarantee against independent signaling benchmarks and leave the correlated-signals question open, continuing Banerjee et al. (§6). [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

`Solution.lean` passed two isolated Lean 4.36.0 compiles and kernel replays, with zero `sorry`, `admit`, custom axioms, `opaque`, or `unsafe` declarations.

- **Initial replay (`replay.json`):** `2026-12-24T05:27:56Z` — compile `20.48s`, replay `6.26s`, `replay_passed: true`.
- **Independent replay (`replay2.json`):** `2026-12-24T05:29:45Z` — compile `19.89s`, replay `5.73s`, `replay_passed: true`.
- **Source SHA-256:** `398181bee04a9c91439335e162f919a7f019840e622618e39341a4966e209724`
- **Olean SHA-256:** `88c42fb35b8894919a05f92e9dbae49958a507d4a174d3cd323984d31c12fb2f`
- **Axioms (`FE255.fe255_disproof` and `FE255.fe255_disproof_kernels`):** `[propext, Classical.choice, Quot.sound]`
- **Exact-arithmetic checks:** Companion script `verify.py` (exact `fractions.Fraction`) passed all structural, Simplex LP, $C = 1$ ($M = 12$, ratio $39/82 < 1/2$), adversarial, and minimax LP suites.

## Limits of the record

The formal proof certifies the exact statements `FE255.fe255_disproof` and `FE255.fe255_disproof_kernels` relative to the three standard Lean axioms. Minor non-blocking notes recorded in the independent reviews include: `B_k` inside `fe255_disproof_kernels` is defined via `ExactPolicy` rather than a separate `KernelExactPolicy` record (mathematically identical via disintegration, and `starWitnessPolicy` is a deterministic 1-bit kernel); probability/signal spaces live in `Type 0`; and no live web search was performed during the offline prior-art review. Interpretation, economic significance, and literature priority remain subject to human technical review.
