# Independent Lean Fidelity & Scope Review: FE-241

**Verdict:** **`ACCEPT`**

---

## 1. Independent Kernel Replay Receipt

Executed fresh independent kernel replay:

```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE241/Solution.lean \
  --replay \
  --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE241/replay2.json
```

- **Status:** `PASS` (exit code `0`, `replay_passed: true`)
- **Lean version:** `4.36.0`
- **Timing:** `compile = 20.9s`, `replay = 3.76s`
- **Hashes:**
  - `source_sha256`: `740ed14818f03c5f09a6d693df0fdd34bbd96c18590b1ebf865990fa7cb044e3`
  - `olean_sha256`: `426d25d3452abeac718806d52fbe57046f0dd0959c4e76c51cb059477651f816`
- **Receipt:** [replay2.json](../lean/replay2.json)
- **`sorry` / custom axioms / unsafe constructs:** None (full line-by-line inspection of [Solution.lean](../lean/Solution.lean) lines 1–1661 confirms zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `partial`).
- **Axiom check (`#print axioms`):** All six printed headline theorems (`FE241.upper_bound`, `FE241.lower_bound`, `FE241.fe241_infimum`, `FE241.lower_bound_pos_opt`, `FE241.fe241_infimum_pos_opt`, `FE241.det_infimum`) depend **only** on `[propext, Classical.choice, Quot.sound]`.

---

## 2. Line-by-Line Statement Fidelity Audit vs. `specs/241.md`

Audited [Solution.lean](../lean/Solution.lean) against specs/241.md and cross-checked with review.md:

| Symbol | Location | Exact Formal Definition / Statement | Fidelity Assessment |
| --- | --- | --- | --- |
| `Profile` | [Solution.lean](../lean/Solution.lean) | `abbrev Profile := Fin 4 → ℝ` | **Exact.** 4 agents with arbitrary private starting points $s_i \in \mathbb{R}$; no ordering, distinctness, or grid restriction. |
| `cost` | [Solution.lean](../lean/Solution.lean) | `def cost (y x : ℝ) : ℝ := min 1 \|x - y\|` | **Exact.** Matches $\min\{1, |s_i - y|\}$ (argument order `cost y (s i)` verified consistent at every call site in `SC` and `Strategyproof`). |
| `SC` | [Solution.lean](../lean/Solution.lean) | `def SC (y : ℝ) (s : Profile) : ℝ := ∑ i : Fin 4, cost y (s i)` | **Exact.** Sum of the four agents' capped costs. |
| `OPT` | [Solution.lean](../lean/Solution.lean) | `noncomputable def OPT (s : Profile) : ℝ := sInf (Set.range fun y : ℝ => SC y s)` | **Exact.** Range is nonempty (`SC 0 s`) and bounded below by `0` (`sc_bddBelow`, [L137](../lean/Solution.lean)); `opt_eq_min_f2_f3` ([L286–L340](../lean/Solution.lean)) proves `OPT s = min (SC (f2 s) s) (SC (f3 s) s)`, confirming `OPT s` is an attained minimum over $y \in \mathbb{R}$ with no `sInf` junk-value risk. |
| `Strategyproof` | [Solution.lean](../lean/Solution.lean) | `∀ (s : Profile) (i : Fin 4) (x' : ℝ), cost (f s) (s i) ≤ cost (f (Function.update s i x')) (s i)` | **Exact.** Arbitrary deterministic rule $f : \mathbb{R}^4 \to \mathbb{R}$; no agent $i$ can reduce true cost at $s_i$ by misreporting $x'$ for fixed reports $s_{-i}$. |
| `USPRule` | [Solution.lean](../lean/Solution.lean) | Probability space `(Ω : Type u, [MeasurableSpace Ω], μ)` (`IsProbabilityMeasure μ`), `rule : Ω → Profile → ℝ`, `sp : ∀ ω, Strategyproof (rule ω)`, `meas : ∀ s, Measurable (fun ω => SC (rule ω s) s)` | **Exact.** Report-independent probability measure over deterministic SP rules in arbitrary universe `u` (note `Profile → ℝ : Type 0`, so even `u = 0` already includes the full space of all deterministic SP rules). Measurability is required *only* for the real-valued social cost $X_s(\omega) = \mathrm{SC}(f_\omega(s), s)$—not for $\omega \mapsto f_\omega(s)$—preventing Bochner-integral zero junk values while losing no generality (any `AEMeasurable` rule induces an identical `USPRule` on the measure completion). |
| `expectedSC` | [Solution.lean](../lean/Solution.lean) | `∫ ω, SC (M.rule ω s) s ∂M.μ` | **Exact.** Because `0 ≤ SC ≤ 4` and `M.μ` is a probability measure, `sc_integrable` ([L1410–L1415](../lean/Solution.lean)) guarantees genuine Lebesgue/Bochner integrability on every profile `s`. |
| `AchievesRatio` | [Solution.lean](../lean/Solution.lean) | `∀ s : Profile, expectedSC M s ≤ C * OPT s` | **Exact.** Quantifies over all profiles `s : Profile`, including zero-optimum constant profiles (`OPT = 0`), with unrestricted `C : ℝ`. |
| `FE241.upper_bound` | [Solution.lean](../lean/Solution.lean) | `Strategyproof f2 ∧ Strategyproof f3 ∧ (∀ s, expectedSC muStar.{u} s = (SC (f2 s) s + SC (f3 s) s) / 2) ∧ AchievesRatio muStar.{u} (5 / 4)` | **Exact.** Concrete two-rule uniform lottery `muStar` on `Coin.{u}` with verified probability measure `coinMeasure_isProb` ([L455–L459](../lean/Solution.lean)) and real-valued constant `5 / 4 : ℝ` holding on every profile (including zero-optimum profiles). |
| `FE241.lower_bound` | [Solution.lean](../lean/Solution.lean) | `∀ {Ω : Type u} [MeasurableSpace Ω] (M : USPRule Ω) (C : ℝ), AchievesRatio M C → (5 / 4 : ℝ) ≤ C` | **Exact.** Universal impossibility bound over all USP randomized rules and all `C : ℝ` (no `C ≥ 0` restriction). |
| `FE241.fe241_infimum` | [Solution.lean](../lean/Solution.lean) | `sInf {C : ℝ \| ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (M : USPRule Ω), AchievesRatio M C} = (5 / 4 : ℝ)` | **Exact.** Universe-polymorphic in `u`. Avoids nested-`sInf` empty-set collapse; set `S` is explicitly proved nonempty (`5 / 4 ∈ S` via `muStar.{u}`) and bounded below (`∀ C ∈ S, 5 / 4 ≤ C` via `lower_bound`), establishing `5 / 4` as the true attained infimum. |

Bonus theorems also audited and verified faithful:
- `FE241.lower_bound_pos_opt` ([L1500–L1558](../lean/Solution.lean)) and `FE241.fe241_infimum_pos_opt` ([L1576–L1586](../lean/Solution.lean)): confirms the exact infimum remains `5 / 4` even under `AchievesRatioPos` (`0 < OPT s → expectedSC M s ≤ C * OPT s`), handling `C ≤ 0` cleanly.
- `FE241.det_upper_bound` ([L508–L510](../lean/Solution.lean)), `FE241.det_lower_bound` ([L1591–L1644](../lean/Solution.lean)), and `FE241.det_infimum` ([L1647–L1653](../lean/Solution.lean)): confirms the exact deterministic infimum `3 / 2`.

---

## 3. Hidden Restrictions & Edge-Case Audit

| Potential Issue | Present? | Audit Finding |
| --- | --- | --- |
| Anonymity | **No** | Never assumed. `diag_ext_left` ([L1101–L1135](../lean/Solution.lean)) uses explicit `pairSwap` (`0 ↔ 2, 1 ↔ 3`) so fixed agent indices align in `det_two_profile_bound`. |
| Onto-reports / selection of reported location | **No** | Deterministic rules map `Profile → ℝ` with unrestricted real outputs. |
| Rank-based selection | **No** | Used only to construct the upper-bound witness `muStar` (`f2`, `f3`); never assumed in `USPRule` or `lower_bound`. |
| Continuity | **No** | Not assumed or imported anywhere. |
| Moulin / phantom-voter structure | **No** | Never assumed; local rigidity (`universal_push_up/down`, `pareto_lt_one`, `local_monotone`, `diag_ext_right/left`) is derived strictly from raw `Strategyproof` and unanimity on finite grid points. |
| Finite-support / discrete lottery restriction | **No** | `Ω : Type u` is an arbitrary measurable space with any countably additive probability measure `μ`. |
| `sInf` empty / unbounded-below junk value (`0`) | **No** | Both `OPT` (attained via `opt_eq_min_f2_f3`) and all three infimum theorems (`fe241_infimum`, `fe241_infimum_pos_opt`, `det_infimum`) explicitly prove nonemptiness (`hmem`) and a matching lower bound (`hlb`). Quantifying `∃ Ω _ M, AchievesRatio M C` inside a single `sInf` cleanly avoids any `sInf ∅ = 0` corruption from unbounded-ratio rules. |
| Integer / `ENNReal` division or coercions | **No** | All target constants (`5 / 4`, `3 / 2`) are typed at `ℝ`, and `(1 / 2 : ENNReal).toReal = (1 / 2 : ℝ)` is explicitly verified in `expectedSC_muStar`. |
| Measure-theoretic foundation | **Standard** | Standard countably additive probability measure (`MeasureTheory.IsProbabilityMeasure`), matching review.md: `lower_bound` intersects only `4m + 1` grid events (`Filter.eventually_all`), using countable additivity solely to pass from `∫ X = 0` with `X ≥ 0` to `X = 0` a.e. |

---

## 4. Conclusion

[Solution.lean](../lean/Solution.lean) faithfully formalizes every requirement of specs/241.md with zero hidden restrictions, zero `sInf` or Bochner-integral pitfalls, zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only, and a clean second independent kernel replay ([replay2.json](../lean/replay2.json)).

**Final Verdict:** **`ACCEPT`**
