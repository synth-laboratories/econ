# FE257 · Review decision

**Full answer to the listed question (disproof). Human technical review pending.**

No fixed finite-horizon, finite-state/action mean-field game with Euclidean-Lipschitz rewards and transitions, no Borel correlation device $\rho$ on $\Delta(\Pi)$ (finitely supported or not), and neither deviation class (CE or CCE) can satisfy $D_N - D_\infty \ge c N^{-1/4}$ (or $\varepsilon_N - \varepsilon_\infty \ge c N^{-1/4}$) for infinitely many $N$ with $c > 0$. Instead, for every fixed game, every Borel probability measure $\rho$ on $\Delta(\Pi)$, either deviation class, and all $N \ge 1$,
$$|\varepsilon_N - \varepsilon_\infty| \le |D_N - D_\infty| \le C_0 \left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2})\,C_0}{\sqrt{N}},$$
where $C_0 = C_0(T, |X|, L_r, L_p, R_{\mathrm{osc}}) < \infty$ is independent of $N$, $\nu$, $\rho$, and $|\Pi|$.

## What to check

In [`../lean/Solution.lean`](../lean/Solution.lean) (namespace `FE257`), the primary theorem `FE257.fe257_disproof` establishes the exact negated existential over all deviation classes (`DevClass.CE`, `DevClass.CCE`), all admissible games `Game X A T`, all Borel probability measures `ρ : Measure (Simplex (Policy X A T))`, and all `c > 0`:

- `FE257.theorem2_universal_bound` and `FE257.theorem2_universal_bound_tol` certify the quantitative `(1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ)` bounds for all `1 ≤ N` on both `|D_N - D_inf|` and `|eps_N - eps_inf|`.
- `FE257.fe257_disproof` proves the primary asymptotic disproof for time-indexed deterministic Markov policies `Policy X A T := Fin T → X → A`.
- `FE257.fe257_disproof_tol` proves the equivalent disproof for nonnegative mean-field incentive tolerances `eps_N = max 0 D_N` and `eps_inf = max 0 D_inf` (relevant in CCE where `D_inf` can be strictly negative).
- `FE257.fe257_disproof_stationary` proves the disproof directly for stationary Markov policies `X → A` (covering the specification's "Time may be encoded in the state" convention).

Key fidelity checks verified in [`scope.md`](scope.md):

- **Borel measurability & genuine Bochner integrability:** Because `Policy X A T` is `Fintype` and `ℝ` is second-countable, `Pi.borelSpace` and `Subtype.borelSpace` identify the measurable space on `Simplex (Policy X A T)` with the exact Borel $\sigma$-algebra. Compactness (`instCompactSpaceSimplex`) and proved continuity of all four conditional payoff integrands (`continuous_V_inf_obey_cond_gen`, `continuous_V_inf_dev_cond_gen`, `continuous_V_N_obey_cond_gen`, `continuous_V_N_dev_cond_gen`) establish `Integrable` under every probability measure `ρ`, preventing any silent `0`-integral fallback.
- **No hidden restrictions or weakened scope:** Time-dependent `(r, p)` strictly generalize time-homogeneous dynamics; finite reward oscillation `R_osc G` is derived from compactness and `r_lip` rather than assumed; omitting the "non-finitely-supported" restriction inside `¬ ∃` strictly strengthens the disproof; `empDist` averages over all $N$ players including player `0`; and `devSet` covers all maps $\Pi \to \Pi$ for `.CE` and all constant maps for `.CCE`.
- **Supplementary sharpness witness:** Proposition 3 in the mathematical manuscript ($T = 1$, $\rho = \mathrm{Unif}(\Delta(\Pi))$, exact $\Theta(N^{-1/2})$ lower bound for both CE and CCE) is verified mathematically and in exact rational arithmetic, and is not formalized in Lean (as it is supplementary context beyond the question asked).

Independent reviews: mathematical and computational audit verdict `verified` / `full` / `novel` (`review.md`) and independent Lean fidelity and scope review verdict `ACCEPT` ([`scope.md`](scope.md)).

## Prior work

Paul Muller, Romuald Elie, Mark Rowland, Mathieu Laurière, Julien Perolat, Sarah Perrin, Matthieu Geist, Georgios Piliouras, Olivier Pietquin, and Karl Tuyls (2022), *Learning Correlated Equilibria in Mean-Field Games*, `arXiv:2208.10138`, §5.1, pp. 31–32, prove $O(N^{-1/2})$ for finitely supported devices (Theorem 24) and $O(N^{-1/4})$ for general devices (Theorem 25). Related later work on linear-programming selection of coarse equilibria (`arXiv:2606.20062`) does not resolve the finite-player rate gap. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[`../lean/Solution.lean`](../lean/Solution.lean) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `62f536ed18abd9e943ade45349d2e823910a4477b4c840d458ba98336e9d9240`
- `.olean` SHA-256 · `8c88af924d04ab13aa623d71e94bcd2b740405358366702de3034c976eae413d`
- Reported axioms (`#print axioms FE257.fe257_disproof`) · `[propext, Classical.choice, Quot.sound]`
- First kernel replay (`replay.json`) · `2026-12-24T05:50:46Z`, `compile_seconds: 10.41`, `replay_seconds: 3.34`, `replay_passed: true`
- Second kernel replay (`replay2.json`) · `2026-12-24T05:52:53Z`, `compile_seconds: 18.41`, `replay_seconds: 6.53`, `replay_passed: true`
- Source inspection ([`scope.md`](scope.md)) · 2,380 lines; zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `@[extern]`, `opaque`, `sorryAx`, or `lcProof`
- Auxiliary Python verification (`verify.py`) · 6/6 test suites passed (exact `fractions.Fraction` checks of Lemmas 1–2 and Proposition 3, exact DP for $T = 2$ and $T = 3$, maximal-coupling simulation for $T = 4$, and degenerate edge cases), exit code `0`, zero warnings (noting one non-blocking audit qualification that Test 4's 20-point Gauss–Chebyshev quadrature is exact for finite-$N$ polynomials and accurate to $\sim 2.2 \times 10^{-5}$ on the kinked mean-field integrand, against a bound margin $> 3.5$)

No blind reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay certifies only the named Lean declarations against the three standard axioms `[propext, Classical.choice, Quot.sound]`. No live web search was executed during the zero-network review; literature novelty relies on the local `impact109.csv` rescan record (as of 2026-12-21) and the cited sources. The supplementary $\Theta(N^{-1/2})$ sharpness construction is verified outside Lean. Economic interpretation, presentation, and literature comparison remain open to human scrutiny. **Human technical review pending.**

[One-pager](../one-pager.md) · [Summary](../summary.md) · [Exercise](../exercise.md) · [Lean proof](../lean/Solution.lean) · [Prior work](prior.md) · [Scope review](scope.md)
