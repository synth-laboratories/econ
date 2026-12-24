# FE281 · Review decision

**Full disproof of the listed question. Human technical review pending.**

For every finite state space $\Theta$ with $|\Theta| \ge 2$, optimizing incremental learning twice does not in general leave its cost unchanged: there exist an explicit direct cost $C : R \to [0, \infty]$ vanishing on point masses $T$ and a two-point belief law $\pi \in R$ satisfying $I(C)(\pi) = \frac{1}{18}$ while $I(I(C))(\pi) = +\infty$. Universally, $I(I(C)) \ge I(C)$ always holds, so idempotence can fail only strictly upward.

## What to check

[../lean/Solution.lean](../lean/Solution.lean) formalizes all primitives of FE-281 verbatim—simplex $P = \Delta(\Theta)$ with relative Euclidean topology (`Simplex`), weak topology on Borel probability laws $R = \Delta(P)$ with matching Borel $\sigma$-algebra (`instTopologicalSpaceLaw`, `instBorelSpaceLaw`, no instance diamond), closed topological support (`measureSupport`), barycenter (`barycenter`), Giry mixture (`mixture`), mean-preserving spread (`MPS`), arbitrary (possibly non-measurable) direct costs vanishing on $T$ (`Cost`), two-round and iterated sequential operators (`Psi`, `Phi`, with `tendsto_psi_iterate_phi`), feasible-prior set (`feasiblePriors`), relatively open covers (`IsOpenCover`, `restrictCover`), and incremental cost (`I`)—and proves:

- `FE281.fe281_disproof`: `¬ (∀ (Θ : Type) [Fintype Θ] (_ : 2 ≤ Fintype.card Θ) (C : Cost Θ) (π : Law Θ), I (I C) π = I C π)`
- `FE281.fe281_disproof_forall`: for every finite `Θ : Type*` with `2 ≤ Fintype.card Θ`, there exist `C : Cost Θ` and `π : Law Θ` such that `I (I C) π ≠ I C π`
- `FE281.theorem2_any_finite`: explicit construction of `C_counter` and two-point `π_counter` proving `I C_counter π_counter = 1 / 18` and `I (I C_counter) π_counter = ⊤` for every finite `Θ` with `2 ≤ Fintype.card Θ`
- `FE281.theorem2_fin2`: specialization on `Fin 2`

**Scope note on companion results.** `Solution.lean` formalizes the primary disproof (Theorem 2 for every finite $|\Theta| \ge 2$) together with the required parts of Lemmas 1–3 and feasible-prior preservation, which completely resolves the question in the negative. The supplementary strengthenings in the companion analysis—Theorem 1(3)–(4) ($I(I(C)) \ge I(C)$), Theorem 3 (weakly lower semicontinuous cost), and Theorem 4 (strictly finite separation for $|\Theta| \ge 3$)—were audited mathematically and verified in exact rational arithmetic (`verify.py`), but are not formalized in `Solution.lean` and are not required for the disproof.

**Subtlety checked ([scope.md](scope.md)).** Because `Cost Θ` imposes no Borel measurability on `D`, `pos_measure_singleton_of_mem_support_diff_pointMasses` verifies that on any admissible `Λ`, `Λ((T ∪ F)ᶜ) = 0` with `F = measureSupport Λ.1 \ T` finite and `Λ({ρ}) > 0` for each `ρ ∈ F`, so Mathlib's lower Lebesgue integral `∫⁻ ρ, D ρ ∂Λ.1` equals the finite sum `∑_{ρ ∈ F} Λ({ρ}) D(ρ)` unconditionally even for non-Borel `D` (including `I C` inside `I (I C)`).

Independent reviews: mathematical audit verdict `verified` / `full` / `novel` and independent Lean fidelity and scope review verdict **`ACCEPT`** ([scope.md](scope.md)).

## Prior work

Alexander W. Bloedel and Weijie Zhong (November 2025), *The Cost of Optimally Acquired Information*, `arXiv:2511.05466v1`, §6.2, Table 5 and fn. 67 (p. 42), Definition 9, and Online Appendix B.6.1, prove idempotence ("Exhausts Optimization") for unrestricted sequential learning $\Phi$ (Theorem 1) and conditional incremental cases (Proposition 2, Online Appendix B.6.1), while leaving general idempotence of the incremental-learning operator $I$ open. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

[../lean/Solution.lean](../lean/Solution.lean) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` and identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `9cada5125549794ad29c61cf647d842dda0c6f289426708b290aa1b8f6cdcf81`
- `.olean` SHA-256 · `67fa1aede8f292113164555ee280349edac857ecfd7f3b05221125785dd0b7d2`
- Kernel-printed axioms (`FE281.fe281_disproof`, `FE281.fe281_disproof_forall`, `FE281.theorem2_fin2`) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-24T05:42:26Z`, `compile_seconds: 19.27`, `replay_seconds: 2.45`
- Second replay (`replay2.json`) · `2026-12-24T05:44:05Z`, `compile_seconds: 19.02`, `replay_seconds: 3.04`
- Forbidden-token scan ([scope.md](scope.md)) · zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, or `implemented_by`
- Auxiliary exact-arithmetic script (`verify.py`) · `fractions.Fraction` verification of Theorems 2, 3, and 4 passed with exit code `0` and zero warnings (`-W error`)

## Limits of the record

Kernel replay certifies the named Lean declarations against the three standard axioms only. Theorems 1(3)–(4), 3, and 4 are supported by the independent mathematical audit and exact rational Python checks rather than Lean proofs. No live web search was executed under the zero-network review constraint; literature novelty relies on the cited paper and the local `impact109.csv` rescan record (as of 2026-12-21). Economic interpretation, exposition ([../one-pager.md](../one-pager.md), [../summary.md](../summary.md)), comprehension exercise ([../exercise.md](../exercise.md), [marking-key.md](marking-key.md)), and literature comparison remain open to human scrutiny. **Human technical review pending.**
