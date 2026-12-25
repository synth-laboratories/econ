# FE253 · Review decision

**Full answer to the listed question (proof). Human technical review pending.**

For every admissible choice of primitives $(\mu, v_0, \tau)$ with $v_0 > \mu$ and every fixed voting quota $q \in (0, 1]$, there exists a finite dimension threshold $k_0 = k_0(q, \tau) \ge 1$ such that for all $k \ge k_0$, the ex ante adoption probability under the population statistic $\bar{f} = \int_{[0, 1]^k} f(y)\,dy$ **strictly exceeds** the supremum of the ex ante adoption probability over all single-anecdote locations $x_0 \in [0, 1]^k$:
$$P_k^{\mathrm{stat}}(q) \;>\; \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q) \qquad \forall k \ge k_0.$$
For unanimous quota $q = 1$, strict dominance holds in **every** dimension ($k_0 = 1$). The proof requires neither a unique-crossover assumption (indeed, explicit two-scale Gaussian mixtures exhibit non-monotone finite-$k$ reversals) nor an assumed optimal anecdote location (center optimality $x_0^* = (\frac{1}{2}, \dots, \frac{1}{2})$ is proved directly).

## What to check

In [Solution.lean](../lean/Solution.lean), the two unconditional headline theorems `FE253.fe253_q_eq_one` and `FE253.fe253_main` formalize the specification verbatim with zero custom axioms:
```lean
theorem fe253_q_eq_one {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {k : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → (Fin k → ℝ) → ℝ) (hf : IsGaussianProcessOnCube P k μ τ f)
    (m_stat : Ω → (Fin k → ℝ) → ℝ)
    (hm_stat : IsCondExpVersion P k f (statIntegral k f) m_stat)
    (m_anec : (Fin k → ℝ) → Ω → (Fin k → ℝ) → ℝ)
    (hm_anec : ∀ x₀ ∈ Cube k, IsCondExpVersion P k f (fun ω => f ω x₀) (m_anec x₀)) :
    sSup ((fun x₀ => passageProb P k v₀ 1 (m_anec x₀)) '' Cube k) <
      passageProb P k v₀ 1 m_stat

theorem fe253_main {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (f : Ω → (Fin k → ℝ) → ℝ) (_hf : IsGaussianProcessOnCube P k μ τ f)
        (m_stat : Ω → (Fin k → ℝ) → ℝ)
        (_hm_stat : IsCondExpVersion P k f (statIntegral k f) m_stat)
        (m_anec : (Fin k → ℝ) → Ω → (Fin k → ℝ) → ℝ)
        (_hm_anec : ∀ x₀ ∈ Cube k, IsCondExpVersion P k f (fun ω => f ω x₀) (m_anec x₀)),
        sSup ((fun x₀ => passageProb P k v₀ q (m_anec x₀)) '' Cube k) <
          passageProb P k v₀ q m_stat
```
Inspect the supporting chain verified in [scope.md](scope.md):

- **Exact model & specification fidelity:** `Cube k`, `euclidDist`, `AdmissiblePrimitives` (`statusQuo_gt_mean`, `ContDiffOn ℝ 2 τ (Set.Ici 0)`, `pos`, `convex`, `at_zero`, `deriv_neg`, `tendsto_zero`, `valid_kernel` on `Cube k` only), `IsGaussianProcessOnCube` (Cramér–Wold finite-dimensional Gaussianity + joint measurability + path integrability), `statIntegral`, `IsCondExpVersion` (exact Kolmogorov conditional expectation, version invariance proved in `passageProb_congr_condExp`), and `passageProb` (weak voting and passage inequalities) match `specs/253.md` verbatim. The quantifier order puts `k₀ ≥ 1` before `k` and universally over all universe-polymorphic probability spaces `(Ω, P)`, processes `f`, and conditional expectation versions.
- **Center optimality & zero-axiom Schoenberg representation:** `anec_prob_le_center` proves optimality of `cubeCenter k` via coordinatewise 1D Fubini symmetrization; `psd_on_Rn` extends positive semidefiniteness from `Cube k` to all of `ℝ^d` via the $R^2$-copy isometric cube embedding; and `schoenberg_representation` proves $\tau(d) = \int_{(0, \infty)} e^{-s d^2}\,d\nu(s)$ with $\nu((0, \infty)) = 1$ from scratch via Helly selection (zero custom axioms).
- **Unified association, 4-piece `spectral_U1`, and Chebyshev + Efron–Stein concentration:** `decreasing_ratio_association` drives both `stat_strictly_dominates_q_one` (using `sqrt_M_mul_exp_lt_psi_zero`, proving $k_0 = 1$ for $q = 1$) and the $I_2$ region of `stat_strictly_dominates_q_lt_one`. `spectral_U1` certifies $U_1(s) \ge \frac{1}{3000}\min(s^2, s)$ analytically in four regimes (small-$s$ Taylor on $(0, \frac{7}{5}]$, three compact rational mid-intervals via `spectral_U1_mid`, and linear-growth tail on $[3, \infty)$). Section 7 establishes $|r_k^2 - k/12| \le K_q\sqrt{k}$ via `anecRadius_sq_chebyshev` and explicit quantile continuity $\tilde{r}_k^2 - r_k^2 \le \sqrt{2 k \delta_k / (q(1 - q - \delta_k))}$ via `efron_stein_cube` + `ramp_1d_diff_sq_le`.

Independent reviews: mathematical and Python audit verdict `verified` / `full` / `novel`, and independent Lean fidelity and scope review verdict `ACCEPT` with zero issues ([scope.md](scope.md)).

## Prior work

Arjada Bardhi and Nina Bobkova, *Anecdotes or Statistics?* (10 July 2026 draft), established the one-dimensional comparison (Proposition 4.1, PDF p. 16) and varying-correlation-length results (Proposition 4.2), and posed the high-dimensional fixed-quota dominance prediction on PDF pp. 30–31 without proof; no prior resolution was located as of 2026-12-20. The proof uses Schoenberg's (1938) and Bernstein's (1928) characterization of radial positive-definite kernels valid in all Euclidean dimensions. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`9,113` lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `a3d6a6f42a7e6fb721e53c3fb468b505f61817f80811dcf8f7109a5c3d59f64f`
- `.olean` SHA-256 · `bdcdac1b34e10b050386dd6dd2a1ee78be95f0601bb535a60bb4ebac2e82e9ed`
- Reported axioms (`FE253.fe253_main`) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-25T06:14:44Z`, `compile_seconds: 86.57`, `replay_seconds: 19.78`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-25T06:18:04Z`, `compile_seconds: 65.23`, `replay_seconds: 12.71`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `meta`, or custom syntax/macros; all 15 `decide` calls check concrete integer/natural inequalities in the kernel; only two standard non-kernel elaborator/linter options (`set_option Elab.async false`, `set_option linter.all false`) with zero kernel effect
- Auxiliary numerical & exact-arithmetic audit (`verify.py`) · pure Python stdlib (`-W error`, exit code `0`), verifying exact `fractions.Fraction` identities for Lemma 4.1, 60-digit `Decimal` re-certification of (U1)–(U5), non-vacuity of four admissible kernel families, $k = 1$ dominance of anecdotes at $q = 0.05$, and independent Lugannani–Rice saddlepoint confirmation of the non-monotone two-scale finite-$k$ reversal

No automated blind-reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies `FE253.fe253_q_eq_one` and `FE253.fe253_main` unconditionally against the three standard Lean axioms only. The auxiliary finite-$k$ non-monotonicity counterexample (two-scale Gaussian mixture) and $k = 1$ numerical comparisons are verified numerically (`verify.py` and independent saddlepoint check) rather than in Lean; neither is required for the headline theorems. No live web search was executed during the zero-network review; literature status relies on the FrontierEcon catalog metadata (`impact109.csv`, as of 2026-12-20) and cited sources. Presentation, economic interpretation, and literature attribution remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
