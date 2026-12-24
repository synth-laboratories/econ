# FE241 · Review decision

**Full answer to the listed question. Human technical review pending.**

The exact infimum over all universally strategyproof randomized rules for four-agent unit-interval covering is $C^* = 5/4$, attained as a minimum by the uniform two-rule lottery $\mu^* = \frac{1}{2}\delta_{f_2} + \frac{1}{2}\delta_{f_3}$ over the second and third order statistics $f_2(s) = s_{(2)}$ and $f_3(s) = s_{(3)}$. No anonymity, onto-reports, rank-based, continuity, or Moulin structure is assumed, and the guarantee covers all profiles including zero-optimum unanimous profiles.

## What to check

In `FE241.fe241_infimum`, the theorem proves `sInf {C : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (M : USPRule Ω), AchievesRatio M C} = (5 / 4 : ℝ)` for an arbitrary universe `u`, with nonemptiness supplied by `FE241.upper_bound` and the matching lower bound supplied by `FE241.lower_bound`.

- `FE241.upper_bound` certifies `Strategyproof f2`, `Strategyproof f3`, `expectedSC muStar.{u} s = (SC (f2 s) s + SC (f3 s) s) / 2` for every profile `s`, and `AchievesRatio muStar.{u} (5 / 4)` across all profiles including zero-optimum profiles.
- `FE241.lower_bound` proves `(5 / 4 : ℝ) ≤ C` for every `USPRule Ω` over any countably additive probability space `(Ω, [MeasurableSpace Ω], μ)` and every `C : ℝ` (with no `C ≥ 0` restriction) satisfying `AchievesRatio M C`.
- Bonus formalizations confirm invariance when zero-optimum profiles are omitted (`FE241.lower_bound_pos_opt`, `FE241.fe241_infimum_pos_opt`) and the exact deterministic infimum `3 / 2` (`FE241.det_upper_bound`, `FE241.det_lower_bound`, `FE241.det_infimum`).

Both `OPT` (via `opt_eq_min_f2_f3`) and all three infimum theorems explicitly establish nonemptiness and a lower bound, avoiding `sInf` junk-value collapse. `USPRule` requires measurability only of `ω ↦ SC (rule ω s) s` (not `ω ↦ rule ω s`), and `sc_integrable` guarantees genuine Bochner integrability since `0 ≤ SC ≤ 4`. Countable additivity is used solely to pass from `∫ X = 0` with `X ≥ 0` to `X = 0` a.e. before intersecting the finite set of `4m + 1` grid events.

Independent reviews: mathematical audit verdict `verified` / `full` / `novel` (`review.md`) and Lean fidelity and scope review verdict `ACCEPT` (`scope-review.md`).

## Prior work

Alexandros A. Voudouris (2026), *Optimal Rank Lotteries for Truthful Unit-Interval Covering*, `arXiv:2608.24193v2`, §6, proves the $5/4$ upper bound and its optimality within rank lotteries while leaving the $(9/8, 5/4)$ gap open for general universally strategyproof rules. Classical characterizations by Moulin (1980) and Border–Jordan (1983) cover uncapped costs and do not rule out non-Moulin unanimous strategyproof rules under capped costs. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

`Solution.lean` passed two independent Lean `4.36.0` compilations and kernel replays, both reporting `replay_passed: true` and the exact same hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `740ed14818f03c5f09a6d693df0fdd34bbd96c18590b1ebf865990fa7cb044e3`
- `.olean` SHA-256 · `426d25d3452abeac718806d52fbe57046f0dd0959c4e76c51cb059477651f816`
- Reported axioms (all six printed headline theorems) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-24T05:16:22Z`, `compile_seconds: 11.06`, `replay_seconds: 2.6`
- Second replay (`replay2.json`) · `2026-12-24T05:18:18Z`, `compile_seconds: 20.9`, `replay_seconds: 3.76`
- Source inspection (`scope-review.md`) · zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `partial`
- Auxiliary exact-arithmetic script (`verify.py`) · 5/5 pillars passed with `fractions.Fraction`, exit code `0`, `1.90s`, zero warnings

No automated reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies the named Lean declarations against the three standard axioms only. No live web search was executed during the zero-network review; literature priority relies on the local `impact109.csv` rescan record (as of 2026-12-20) and the cited papers. Economic interpretation, presentation, and literature comparison remain open to human scrutiny. Human technical review pending.
