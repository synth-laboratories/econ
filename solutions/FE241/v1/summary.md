# Mapping FE241 Lean declarations to `specs/241.md`

`specs/241.md` asks for the infimum over all universally strategyproof (USP) randomized rules of constants $C$ satisfying $\mathbb{E}[\mathrm{SC}(y,s)] \le C\,\mathrm{OPT}(s)$ on every four-agent profile $s \in \mathbb{R}^4$ (including zero-optimum profiles), where agent $i$ pays $\min\{1, |s_i - y|\}$, with no anonymity, onto-reports, or rank-based assumption.

In `Solution.lean` (Lean `4.36.0`, namespace `FE241`), the formal definitions and headline theorems map to the specification as follows:

| Spec element (`specs/241.md`) | Lean declaration | Role and fidelity note |
| --- | --- | --- |
| Four private starting points $s_i \in \mathbb{R}$ | `Profile` | `abbrev Profile := Fin 4 → ℝ` (unrestricted real profiles, L35). |
| Agent cost $\min\{1, |s_i - y|\}$ | `cost` | `def cost (y x : ℝ) : ℝ := min 1 \|x - y\|` (L38). |
| Social cost $\mathrm{SC}(y,s)$ | `SC` | `def SC (y : ℝ) (s : Profile) : ℝ := ∑ i : Fin 4, cost y (s i)` (L41). |
| Optimum $\mathrm{OPT}(s)$ | `OPT`, `sc_bddBelow`, `opt_eq_min_f2_f3` | `sInf (Set.range fun y : ℝ => SC y s)` (L44), proved nonempty and bounded below (`sc_bddBelow`, L137), and attained at `min (SC (f2 s) s) (SC (f3 s) s)` (`opt_eq_min_f2_f3`, L286–L340). |
| Deterministic strategyproofness | `Strategyproof` | `∀ s i x', cost (f s) (s i) ≤ cost (f (Function.update s i x')) (s i)` (L47–L49); arbitrary `f : Profile → ℝ`. |
| USP randomized rule | `USPRule`, `expectedSC`, `sc_integrable` | Arbitrary probability space `(Ω : Type u, [MeasurableSpace Ω], μ)` with `IsProbabilityMeasure μ`, `rule : Ω → Profile → ℝ`, `sp`, and `meas : ∀ s, Measurable (fun ω => SC (rule ω s) s)` (L55–L61). Bochner integral `expectedSC` (L66–L68) is proved genuinely integrable via `sc_integrable` (L1410–L1415). |
| Ratio guarantee on all profiles | `AchievesRatio` | `∀ s : Profile, expectedSC M s ≤ C * OPT s` (L71–L72), including zero-optimum profiles and unrestricted `C : ℝ`. |
| Upper bound ($5/4$ USP, $3/2$ det.) | `f2`, `f3`, `coinMeasure_isProb`, `muStar`, `expectedSC_muStar`, `FE241.upper_bound`, `FE241.det_upper_bound` | Uniform lottery `muStar` on `Coin.{u}` over `f2` and `f3` (`FE241.upper_bound`, L497–L505); `FE241.det_upper_bound` (L508–L510). |
| Local rigidity & two-profile bound | `universal_push_up`, `universal_push_down`, `pareto_lt_one`, `local_monotone`, `diag_ext_right`, `diag_ext_left`, `pairSwap`, `det_two_profile_bound` | First-principles proof from raw `Strategyproof` and unanimity on finite grids; `pairSwap` (`0 ↔ 2, 1 ↔ 3`, L1101–L1135) removes any anonymity requirement. |
| Universal lower bound ($C \ge 5/4$) | `FE241.lower_bound` | `(5 / 4 : ℝ) ≤ C` for any `USPRule Ω` and `C : ℝ` with `AchievesRatio M C` (L1479–L1496); intersects only the `4m + 1` grid events via `Filter.eventually_all`. |
| Exact USP infimum ($C^* = 5/4$) | `FE241.fe241_infimum` | `sInf {C : ℝ \| ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (M : USPRule Ω), AchievesRatio M C} = (5 / 4 : ℝ)` (L1562–L1572); explicitly proves nonemptiness and lower bound. |
| Positive-optimum invariance (bonus) | `AchievesRatioPos`, `FE241.lower_bound_pos_opt`, `FE241.fe241_infimum_pos_opt` | Shows the infimum remains `5 / 4` even when the ratio inequality is imposed only where `0 < OPT s` (L1500–L1558, L1576–L1586). |
| Deterministic infimum (bonus) | `FE241.det_lower_bound`, `FE241.det_infimum` | Shows the exact deterministic strategyproof infimum is `3 / 2` (L1591–L1653). |

All six printed headline theorems (`FE241.upper_bound`, `FE241.lower_bound`, `FE241.fe241_infimum`, `FE241.lower_bound_pos_opt`, `FE241.fe241_infimum_pos_opt`, `FE241.det_infimum`) depend only on `[propext, Classical.choice, Quot.sound]`, and both Lean `4.36.0` kernel replays pass (`source_sha256` `740ed14818f03c5f09a6d693df0fdd34bbd96c18590b1ebf865990fa7cb044e3`).
