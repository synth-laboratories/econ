# Independent Lean Fidelity & Scope Review · FE-274

**Verdict:** **`ACCEPT`**

---

## 1. Independent Kernel Replay Verification

Executed a fresh independent kernel replay via:
```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE274/Solution.lean \
  --replay \
  --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE274/replay2.json
```

- **Result:** `PASS` (`replay_passed: true`, Lean `4.36.0`, compile `5.43s`, replay `3.02s`).
- **Hashes ([replay2.json](../lean/replay2.json)):**
  - `source_sha256`: `6e024986ec541929c49cc4c7a09b004ae907720e5967a9d0c7f20b611b13ad45`
  - `olean_sha256`: `f8df65afa4950e6340d8012dd84e86353b92339981ecf288018f3251a21e0639`
- **Sorry / Custom Axiom Check:** Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` anywhere in [Solution.lean](../lean/Solution.lean). All three audited declarations depend strictly on the standard Lean axioms:
  - `FE274.fe274_main`: `[propext, Classical.choice, Quot.sound]`
  - `FE274.fe274_exact`: `[propext, Classical.choice, Quot.sound]`
  - `FE274.LatencyPoly.eval_pnat_injective`: `[propext, Classical.choice, Quot.sound]`

---

## 2. Line-by-Line Statement Fidelity Audit against `specs/274.md`

| Concept | Spec Requirement (274.md) | Lean Definition ([Solution.lean](../lean/Solution.lean)) | Audit |
| --- | --- | --- | --- |
| Latency polynomials | Degree $\le d$, nonnegative real coefficients, allowing the zero function | `LatencyPoly d` ([L41-L44](../lean/Solution.lean)): `coeff : Fin (d + 1) → ℝ`, `coeff_nonneg : ∀ j, 0 ≤ coeff j`; `eval` ([L52-L53](../lean/Solution.lean)) evaluates $\sum_{j=0}^d a_j x^j$; `zero d` ([L56-L58](../lean/Solution.lean)) is allowed | **Faithful.** Moreover, `LatencyPoly.eval_pnat_injective` ([L185-L202](../lean/Solution.lean)) proves injectivity of `ℓ ↦ (fun k : ℕ+ => ℓ.eval k)`, confirming that formal polynomials in `LatencyPoly d` are in canonical bijection with polynomial latency functions on $\mathbb{N}_+$. |
| Game instances | Positive finite number of unit-weight players; finite resource set; each player has a nonempty family of nonempty resource subsets; $\mathrm{OPT}(G) > 0$ | `GameData d` ([L207-L214](../lean/Solution.lean)) with `0 < numPlayers`, `numResources : ℕ`, `strategies_nonempty`, `strategy_nonempty`, `latency : Fin numResources → LatencyPoly d`; `CongestionGame d` ([L254-L255](../lean/Solution.lean)) adds `optCost_pos : 0 < optCost toGameData` | **Faithful.** Representing finite player/resource sets via `Fin numPlayers` and `Fin numResources` covers every finite instance up to relabeling while keeping `CongestionGame d : Type 0`. `numResources = 0` is automatically excluded by `0 < numPlayers` plus nonempty families of nonempty subsets, matching the spec. Zero-latency resources remain allowed whenever `optCost > 0`. |
| Load, social cost, and optimum | $x_e$ counts players selecting $e$; social cost $\sum_e x_e \ell_e(x_e)$ (tolls excluded); minimum social cost across all profiles | `load` ([L230-L231](../lean/Solution.lean)), `socialCost` ([L234-L235](../lean/Solution.lean)), `optCost` ([L238-L239](../lean/Solution.lean)) | **Faithful.** Unit weights are exact (`Finset.card`). At `load = 0`, `(0 : ℝ) * ℓ.eval 0 = 0` even for constant-term polynomials. `Profile G` is finite and nonempty (`instNonemptyStrategy`, [L224-L227](../lean/Solution.lean)), so `Finset.univ.inf'` computes the exact minimum over all strategy profiles (`optCost_le`, `le_optCost`, `exists_optProfile`). |
| Local toll rule | Assigns each latency function $\ell$ a real toll $T(\ell)(k)$ for each $k \in \mathbb{N}_+$; same rule across all instances and population sizes for fixed $d$ | `LocalRule d := LatencyPoly d → ℕ+ → ℝ` ([L258](../lean/Solution.lean)) | **Faithful.** No hidden nonnegativity, monotonicity, or linearity restriction is imposed on `T`; arbitrary real-valued local rules are quantified over in `P d`, outside the instance quantifier `G`. |
| Player cost and PNE | Minimize $\sum_{e \in s_i} (\ell_e(x_e) + T(\ell_e)(x_e))$; unilateral deviations evaluated at resulting loads; no strictly profitable deviation | `effCost` ([L261-L262](../lean/Solution.lean)), `playerCost` ([L265-L267](../lean/Solution.lean)), `IsPNE` ([L271-L273](../lean/Solution.lean)) | **Faithful.** For every `e ∈ (s i).1` (and every `e ∈ S'.1` in `Function.update s i S'`), `load ≥ 1`, so `effCost` always evaluates the `0 < k` branch `ℓ.eval k + T ℓ ⟨k, h⟩`. `playerCost G T (Function.update s i S') i` sums over `S'.1` at the exact resulting loads `load G (Function.update s i S') e` (keeping load unchanged on `S' ∩ s_i` and incrementing by `1` on `S' \ s_i`). The inequality direction `playerCost ... s i ≤ playerCost ... (update s i S') i` correctly expresses cost minimization with no strictly profitable unilateral deviation. |
| Ratio, `P d`, and `Q d` in `ENNReal` | Ratio $C(s)/\mathrm{OPT}(G)$ excluding tolls; $P_d = \inf_T \sup_{G, s \in \mathrm{PNE}(G,T)} C(s)/\mathrm{OPT}(G)$; $Q_d$ is the supremum over untolled PNEs in restricted identical-machine load balancing | `poaRatio` ([L276-L277](../lean/Solution.lean)), `rulePoA` ([L280-L281](../lean/Solution.lean)), `P` ([L284-L285](../lean/Solution.lean)), `IsRestrictedIdentical` ([L289-L292](../lean/Solution.lean)), `untolledRule` ([L295](../lean/Solution.lean)), `Q` ([L299-L301](../lean/Solution.lean)) | **Faithful.** Working in `ENNReal` avoids the `Real.sSup` unbounded-set junk value `0` flagged in review.md (e.g., for `T ℓ k = -ℓ(k)`, `rulePoA d T = ⊤`). Since `socialCost s / optCost ≥ 1 > 0`, `ENNReal.ofReal` is order-preserving and exact. `IsRestrictedIdentical` encodes the restricted identical-machine subclass directly as a predicate on `CongestionGame d` (matching *"in the following subclass"* in `specs/274.md` and canonically equivalent to a standalone `RestrictedLoadBalancingGame` structure): each player chooses a singleton `{e}` from a nonempty eligible set `E_i`, all machines share one `ℓ : LatencyPoly d` that varies freely across games, population and machine counts are unrestricted positive finite integers, and `optCost > 0` holds. |
| Main theorems | $P_d = Q_d$ for every integer $d \ge 2$ | `FE274.fe274_main` ([L1796-L1799](../lean/Solution.lean)): `∀ d : ℕ, 2 ≤ d → P d = Q d`; plus `FE274.fe274_exact` ([L1781-L1793](../lean/Solution.lean)) | **Faithful and non-vacuous.** `fe274_exact` additionally proves for all `d ≥ 1` that `P d = ENNReal.ofReal (L_le d)`, `Q d = ENNReal.ofReal (L_le d)`, and `rulePoA d (T_star d) = P d`, where `1 ≤ L_le d ≤ 2^((d+1)^2)` (`lemma1_L_star_bounds`, `one_le_L_le`). This rules out any vacuous collapse (`0 = 0` or `⊤ = ⊤`) and confirms nonemptiness of the PNE index sets for every `T` (constructively witnessed by `lemma2_universal_lower_bound`). |

---

## 3. Targeted Adversarial Checks

1. **No vacuous quantifiers or degenerate `ENNReal` suprema/infima:**
   - Every `T : LocalRule d` admits PNEs (constructively witnessed on restricted identical-machine games by `lemma2_universal_lower_bound`, [L701-L1035](../lean/Solution.lean)), so `⨆` over `IsPNE` is never vacuously `0`.
   - `LocalRule d` is nonempty, so `⨅` in `P d` is never vacuously `⊤`.
   - `IsRestrictedIdentical` forces `0 < numResources` (via `0 < numPlayers` and `E_0.Nonempty`), so `∃ ℓ, ∀ e, G.latency e = ℓ` is never vacuously satisfied on an empty machine set.
   - Constant positive latencies (`ℓ(x) = a_0 > 0`) and mixed-degree polynomials in `LatencyPoly d` are both included in `Q d` and handled explicitly in `Q_le_L_le` ([L1691-L1777](../lean/Solution.lean)).
2. **No hidden assumptions in `LocalRule`, `IsPNE`, or `IsRestrictedIdentical`:**
   - `LocalRule d` permits negative, non-monotone, and non-linear tolls; `T_star d` is proved nonnegative, cone-linear, and monotone-effective (`T_star_nonneg`, `T_star_add`, `T_star_smul`, `T_star_effective_monotone`) as properties of the witness, never assumed in the definition of `LocalRule d`.
   - Unilateral deviation loads in `IsPNE` are computed strictly via `load G (Function.update s i S') e`, faithfully handling both overlapping and disjoint strategy deviations.

---

## 4. Conclusion

[Solution.lean](../lean/Solution.lean) is a faithful, non-vacuous, axiom-clean formalization of specs/274.md that passes independent kernel replay (`replay2.json`). **Verdict: `ACCEPT`.**
