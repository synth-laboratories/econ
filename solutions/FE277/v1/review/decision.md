# FE277 · Review decision

**Full answer to the listed question. Human technical review pending.**

For every fixed $s > 0$, $r > 0$, and $k \in (0, 1)$, there exists a unique cycle $\Gamma \subset [0, 1] \times \mathbb{R}$ (the image of a nonconstant periodic locally absolutely continuous solution, compared as sets), and $\Gamma$ equals the $\omega$-limit set of **every** locally absolutely continuous trajectory on $t \ge 0$ starting in $[0, 1] \times \mathbb{R} \setminus \{(k, k)\}$ under the best-response differential inclusion with no fixed tie-breaking selection on $x = y$.

## What to check

In `FE277.fe277_main` ([Solution.lean](../lean/Solution.lean)), the headline theorem proves:

```lean
theorem fe277_main {s r k : ℝ} (hs : 0 < s) (hr : 0 < r) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃! Γ : Set (ℝ × ℝ),
      IsCycle s r k Γ ∧
      ∀ sol : ℝ → ℝ × ℝ, Admissible s r k sol → sol 0 ≠ (k, k) → omegaLimit sol = Γ
```

- **Inclusion and tie-breaking fidelity (`BestResponseIncl`):** Encodes `v = 1 - x` for `x > y`, `v = -x` for `x < y`, and `-x ≤ v ∧ v ≤ 1 - x` for `x = y`, imposing no selection rule on the diagonal.
- **Trajectory regularity and domain (`Admissible`):** Captures local absolute continuity on every bounded interval `[0, T]` via global `x', y' ∈ L¹_loc([0, ∞))` bound by a single outer existential shared between the integral representation and the `∀ᵐ t ∂(volume.restrict (Ici 0))` differential laws. Only `(sol 0).1 ∈ [0, 1]` is assumed; `admissible_x_mem_Icc` proves forward invariance `(sol t).1 ∈ [0, 1]` for all `t ≥ 0`, while `(sol t).2 : ℝ` remains unrestricted.
- **Cycle and limit-set fidelity (`IsCycle`, `omegaLimit`):** `IsCycle` defines a cycle as the set image `sol '' Ici 0` of a nonconstant strictly positive-period (`T > 0`) admissible solution (with no artificial exclusion of `(k, k)`). `omegaLimit` defines the exact set of sequential limits along `t_j → ∞`.
- **Non-vacuity and strong uniqueness:** `Gamma_isCycle` constructs the explicit periodic admissible witness `solStar p` (period `T* = Δ* / (k * (1 - k))`), ensuring non-vacuity. As noted in the [independent scope review](scope.md), the proof establishes `∀ Γ', IsCycle s r k Γ' → Γ' = Gamma p` directly via time-shifting, certifying uniqueness among *all* cycles in addition to the syntactic `∃!` conclusion.

Independent reviews: mathematical and computational audit verdict `verified` / `full` / `novel` (noting one non-blocking cosmetic slip in an informal slow-threshold asymptotic remark in the working notes, outside the theorem, proof, and Lean formalization), and independent Lean fidelity and scope review verdict **`ACCEPT`** ([scope.md](scope.md)).

## Prior work

George Loginov (2022; online 2021), *Cyclical behavior of evolutionary dynamics in coordination games with changing payoffs*, *International Journal of Game Theory* **51** (2022), pp. 1–27 (`arXiv:2106.08224`), Equations (2)–(3), Proposition 1 ([pp. 14–16](https://arxiv.org/pdf/2106.08224#page=14)) proves convergence of each trajectory away from $(k, k)$ to *some* cycle, while leaving uniqueness and initial-condition independence open in the Conclusion conjecture ([pp. 27–28](https://arxiv.org/pdf/2106.08224#page=28)). [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (2,943 lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` and identical digests:

- Lean version · `4.36.0`
- Source SHA-256 · `80d30859c9339e475ab40465fcb984f12c2f80d5ae4918c3ed1ce9559719b34e`
- `.olean` SHA-256 · `84d73b530dde097614f044bdc44dd1945e46806a96bd18e4a351fdf6cc7a2480`
- Reported axioms (`FE277.fe277_main`) · `[propext, Classical.choice, Quot.sound]`
- First `leanchecker` replay (`replay.json`) · `2026-12-24T05:40:53Z`, `compile_seconds: 20.51`, `replay_seconds: 2.65`
- Second `leanchecker` replay (`replay2.json`) · `2026-12-24T05:42:51Z`, `compile_seconds: 17.01`, `replay_seconds: 2.33`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, or `implemented_by`; standard Mathlib imports only
- Independent scope review ([scope.md](scope.md)) · `ACCEPT`
- Auxiliary numerical/exact verification (`verify.py`) · 6/6 test suites passed under `python3 -W error`, exit code `0` (exact `fractions.Fraction` identities and analytic derivatives; 70-pair sweep over $(\alpha, k) \in [10^{-3}, 10^6] \times [0.01, 0.99]$; grid monotonicity and monotone convergence; adversarial boundary starts and 5 distinct non-unique sliding/exiting branches from the same point on $(x_-, x_+) \setminus \{k\}$; $y$-excursion outside $[0, 1]$ at $\alpha = 1, k = 1/2$; blind fixed-step RK4 integration without analytical invariants)

## Editorial package

- [One-pager](../one-pager.md) · self-contained mathematical exposition and exact Lean statement
- [Summary](../summary.md) · concise technical note and verification digest
- [Exercise](../exercise.md) and [Marking key](marking-key.md) · 6-question (12-point) comprehension check with $k = 1$ boundary counterfactual
- [Prior work](prior.md) and [Scope review](scope.md) · literature comparison and Lean fidelity audit

No automated blind-reader/grader transcript is recorded yet in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies `FE277.fe277_main` against the three standard axioms `[propext, Classical.choice, Quot.sound]` only. No live web search was executed during the zero-network review; literature status relies on the local `impact109.csv` rescan record (as of 2026-12-21) and the cited source paper. Economic interpretation, exposition, and literature comparison remain open to human scrutiny. **Human technical review pending.**
