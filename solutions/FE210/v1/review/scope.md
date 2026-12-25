# FE210 Lean Fidelity & Scope Review

**Problem:** FE-210 · Balanced fair and efficient allocation  
**Target File:** [Solution.lean](../lean/Solution.lean) (3,258 lines)  
**Official Specification:** 210.md  
**Research Writeup:** research.md  
**Replay Receipts:** [replay.json](../lean/replay.json), [replay2.json](../lean/replay2.json)

## Verdict: `ACCEPT`

`Solution.lean` is a complete, faithful, escape-hatch-free Lean 4 formalization of the polynomial-time reduction from $\varepsilon$-approximate Hylland–Zeckhauser (HZ) equilibrium to balanced EF1 + balanced fPO integral allocation, establishing PPAD-hardness of pseudopolynomial-time balanced EF1 + balanced fPO for specs/210.md (including strictly positive integer valuations via the $3v + 1$ shift and divisible instances $n \mid m$). Every model definition (`FE210Instance`, `floorQuota`, `ceilQuota`, `IsBalanced`, `IsEF1`, `IsFracBalanced`, `IsFracBalancedFPO`, `IsBalancedFPO`, and all five defining conditions of `IsApproxHZEquilibrium`), the self-contained algebraic Farkas / Fourier–Motzkin duality proofs (`balanced_fpo_dual_iff`, `type_fpo_dual_exists`), the Exact Replication Reduction (Theorem 2), the $3v + 1$ strictly positive shift invariance (Corollary 1), the full Gold–Trash–Interpolation reduction (Theorem 3, Lemmas 1–3, and two-case Step 4 extraction), and both headline theorems (`fe210_disproof`, `fe210_disproof_pos_vals`) match `specs/210.md` and `research.md` with zero spec weakening, zero hidden assumptions, and uniform handling of all $n \ge 1$, $U_0 \ge 0$ (including $U_0 = 0$), and $E \ge 1$. Independent compilation and Lean kernel replay succeed with zero warnings (`replay2.json`), matching `replay.json` byte-for-byte on both `source_sha256` and `olean_sha256`, with both headline theorems depending exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Independent Kernel Replay & Axiom Audit

Command executed verbatim:
```bash
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE210/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE210/replay2.json
```

| Field | `replay.json` (First Replay) | `replay2.json` (Independent Second Replay) | Match |
| --- | --- | --- | --- |
| Exit code | `0` | `0` | Yes |
| Lean version | `4.36.0` | `4.36.0` | Yes |
| `source_sha256` | `1ce28b784b739afa5b4c9ced72e03040aca5dbff1e98569a6533ab6840e60003` | `1ce28b784b739afa5b4c9ced72e03040aca5dbff1e98569a6533ab6840e60003` | Exact match |
| `olean_sha256` | `2c6d86e01a024bf414f534cbe604ea962f4df736212e2665cf52d49a2c2d926c` | `2c6d86e01a024bf414f534cbe604ea962f4df736212e2665cf52d49a2c2d926c` | Exact match |
| `compile_seconds` | `33.57s` | `29.41s` | — |
| `replay_passed` | `true` | `true` | Yes |
| `replay_seconds` | `12.12s` | `10.83s` | — |

Confirmed `#print axioms` output (L3257–3258):
- `FE210.fe210_disproof`: `[propext, Classical.choice, Quot.sound]`
- `FE210.fe210_disproof_pos_vals`: `[propext, Classical.choice, Quot.sound]`

---

## 2. Static Escape-Hatch Audit

Scanned all 3,258 lines of [Solution.lean](../lean/Solution.lean):
- **Escape hatches:** **0 found.** Confirmed zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `meta`, `macro`, `syntax`, `elab`, `notation`, `set_option`, `lcProof`, `sorryAx`, `trustCompiler`, or `ofReduceBool`.
- **Imports (L1–20):** Exclusively standard Mathlib modules (`Algebra.BigOperators.{Field,Fin,Group.Finset.Basic,Ring.Finset}`, `Algebra.Order.BigOperators.{Group,Ring}.Finset`, `Data.Finset.{Card,Max}`, `Data.Fintype.{BigOperators,Pi,Prod,Sigma,Sum}`, `Basic.Real.Basic`, `Logic.Equiv.Fin.Basic`, and standard tactics `FieldSimp`, `Linarith`, `NormNum`, `Positivity`, `Ring`).
- **Instances, attributes, and `decide`:** Zero custom `instance` or `local instance` declarations, zero `@[...]` or `attribute` overrides, zero `class` declarations, and zero `decide` calls across the entire file.
- **Compiler diagnostics:** Zero warnings during full compilation and kernel replay.

---

## 3. Line-by-Line Mathematical Fidelity Audit Against `specs/210.md`

### 3.1 Core FE-210 Allocation Model (Lines 41–211)

Specification: *"Assign all m goods integrally to n agents with nonnegative integer additive values. Each receives floor(m/n) or ceil(m/n) items. Each agent weakly prefers her bundle to each other bundle after removal of at most one good from the other bundle. No fractional allocation with the same floor and ceiling constraints on total shares per agent can weakly improve all utilities and strictly improve one. Use time polynomial in n, m and maximum item value."*

| Definition / Lemma | Lines | Audit Result |
| --- | --- | --- |
| `FE210Instance`, `bundle`, `valOf` | L41–44, L100–105 | `FE210Instance` packages `numAgents : ℕ`, `numGoods : ℕ`, and `val : Fin numAgents → Fin numGoods → ℕ` (nonnegative integer valuations). An integral assignment of all $m$ goods to $n$ agents is a total map `A : Fin m → Fin n`, partitioning `Fin m` into disjoint bundles `bundle A i := Finset.univ.filter (fun g => A g = i)` with additive value `valOf v i S := ∑ g ∈ S, v i g`. Exact match. |
| `floorQuota`, `ceilQuota`, `ceilQuota_exact`, `floorQuota_eq_ceilQuota_of_dvd` | L47–98 | `floorQuota n m := m / n` ($\lfloor m / n \rfloor$) and `ceilQuota n m := (m + n - 1) / n` ($\lceil m / n \rceil$ for all $n \ge 1, m \ge 0$). `ceilQuota_exact` (L76–98) proves `(m : ℝ) / n ≤ ceilQuota n m < (m : ℝ) / n + 1`, and `floorQuota_le_ceilQuota` / `ceilQuota_le_floorQuota_add_one` certify `ceilQuota n m ∈ {floorQuota n m, floorQuota n m + 1}` for all $n > 0$. |
| `IsBalanced` | L109–110 | `∀ i : Fin n, floorQuota n m ≤ (bundle A i).card ∧ (bundle A i).card ≤ ceilQuota n m`. Since `ceilQuota n m ≤ floorQuota n m + 1` for $n > 0$, this is strictly equivalent to each agent receiving $\lfloor m/n \rfloor$ or $\lceil m/n \rceil$ items. Exact match. |
| `IsEF1`, `isEF1_iff_erase` | L115–159 | `∀ i j, ∃ S ⊆ bundle A j, (bundle A j \ S).card ≤ 1 ∧ valOf v i S ≤ valOf v i (bundle A i)` directly formalizes *"weakly prefers her bundle to each other bundle after removal of at most one good from the other bundle"*. `isEF1_iff_erase` (L121–159) proves strict equivalence to the standard nonempty-bundle good-removal formulation `∀ i j, (bundle A j).Nonempty → ∃ g ∈ bundle A j, valOf v i ((bundle A j).erase g) ≤ valOf v i (bundle A i)`. Exact match. |
| `fracVal`, `IsFracBalanced`, `allocToFrac`, `IsFracBalancedFPO`, `IsBalancedFPO` | L162–211 | `IsFracBalanced x` requires `x i g ≥ 0`, `∑_i x i g = 1` for every good $g$ (which automatically implies `x i g ≤ 1`, so $x \in [0, 1]^{n \times m}$), and `floorQuota n m ≤ ∑_g x i g ≤ ceilQuota n m` for every agent $i$. `allocToFrac` embeds integral `A` into $\mathcal{F}_{\mathrm{bal}}$ with exact utility preservation (`fracVal_allocToFrac`, L185–190). `IsFracBalancedFPO` and `IsBalancedFPO` forbid any $y \in \mathcal{F}_{\mathrm{bal}}$ weakly improving all agents and strictly improving at least one. Exact match to `specs/210.md`. |

### 3.2 $\varepsilon$-Approximate Hylland–Zeckhauser Equilibrium (Lines 219–231)

| Condition (Chen–Chen–Peng–Yannakakis, SODA 2022, Def. 1) | Formalization in `IsApproxHZEquilibrium` (L219–231) | Audit Result |
| --- | --- | --- |
| Nonnegativity & Unit Supply | `(∀ i g, 0 ≤ xHat i g) ∧ (∀ g : Fin n, ∑ i : Fin n, xHat i g = 1)` | Exact doubly stochastic supply constraint. |
| Unit Demand | `∀ i : Fin n, ∑ g : Fin n, xHat i g = 1` | Exact doubly stochastic demand constraint. |
| Price Nonnegativity & Normalization ($\min_g p_g = 0$) | `(∀ g : Fin n, 0 ≤ pHZ g) ∧ (∃ g0 : Fin n, pHZ g0 = 0)` | Strictly equivalent to $p^{\mathrm{HZ}} \ge 0$ and $\min_{g \in G} p^{\mathrm{HZ}}_g = 0$. |
| Approximate Budget | `∀ i : Fin n, ∑ g : Fin n, pHZ g * xHat i g ≤ 1 + ε` | Exact match. |
| Approximate Utility Optimality | `∀ i y, (∀ g, 0 ≤ y g) → (∑ g, y g = 1) → (∑ g, pHZ g * y g ≤ 1) → (∑ g, (u0 i g : ℝ) * y g) - ε ≤ ∑ g, (u0 i g : ℝ) * xHat i g` | Evaluates on the **original unshifted** utilities `u0` over all affordable unit-sum lotteries $y \in \Delta(G)$ (nonempty since $e_{g_0}$ costs $0 \le 1$). Strictly equivalent to $u^0_i \cdot \hat{x}_i \ge \mathrm{val}_{p^{\mathrm{HZ}}}(i) - \varepsilon$. |

### 3.3 Self-Contained Duality, Replication, Positive Shift & Gold–Trash–Interpolation Reduction (Lines 235–3062)

- **Section 2 — Linear Duality (`theorem_of_alternative`, `farkas_lemma`, `transportation_fpo_dual`, `balanced_fpo_dual_iff`, L235–870):** Proves the Fourier–Motzkin Theorem of the Alternative and Farkas Lemma completely from first principles on `Fin n → ℝ`, then derives `transportation_fpo_dual` (dual certificate with $w_i \ge 1$, feasibility, complementary slackness, and cardinality-threshold signs on $\alpha_i$) and Theorem 5(1) (`balanced_fpo_dual_iff`, L782–869) in both directions.
- **Section 3 — Exact Replication Reduction & $3v + 1$ Shift (L873–1309):**
  - `prefixType` / `card_prefixType_fiber` (L877–956) give an explicit computable good-to-type map with exact fiber counts $c_t$.
  - `exact_replication_reduction` (Theorem 2, L1012–1224) proves that every balanced EF1 + balanced fPO allocation $A$ of the $K$-replicated divisible instance ($m = K N'$) induces a type-level fractional allocation $x = \text{inducedTypeAlloc}\;\dots\;A$ that is exact feasible (`IsTypeFeasible`), exact type-level fPO (`IsTypeFPO`), admits a positive dual certificate (`w ≥ 1`), and satisfies $(V / K)$-EF (`IsApproxEF`).
  - `posShiftVal` (`3 * v i g + 1`), `posShiftInstance`, and `posShift_preserves_ef1_and_fpo` (Corollary 1, L1227–1307) prove exact iff preservation of `IsBalancedFPO` and soundness of `IsEF1 (posShiftVal v) A → IsEF1 v A` whenever $n > 0$ and $n \mid m$.
- **Section 4 — Gold–Trash–Interpolation Reduction (Theorem 3, L1311–3062):**
  - Parameters `paramQ`, `paramL`, `paramK`, `paramMInterp`, `paramR0`, `paramR`, `paramR'`, `paramSTop`, `paramSBot`, `paramN'` (L1324–1333) match Theorem 3 of `research.md` verbatim. Exact market balance `∑ t, gtiSupply n U E t = paramN' n U E` and `Fintype.card (GTIAgent n U E) = paramN' n U E` are proved at L1523–1532.
  - Explicit polynomial bounds are verified in `paramL_eq`, `paramK_eq`, `paramN'_poly_bound`, `paramM_poly_bound`, `paramVMax_eq` (L1436–1471):
    - $N' \le 56{,}623{,}104 \, n^9 U^3 E^6$,
    - $m = K N' \le 8{,}618{,}200{,}836{,}926{,}865{,}408 \, n^{17} U^7 E^{14}$,
    - $v_{\max} = 2 L U = 294{,}912 \, n^4 U^3 E^4$.
  - `gtiUtilityScaled` / `gtiUtilityReal` (L1535–1606) faithfully implement the $R'$ clones per agent $i \in [n]$, the star of $L - 1$ linearly interpolating agents between hub agent $0$ and each agent $i \in \{1, \dots, n - 1\}$, gold value $2 U$, trash value $0$, and integer scaling by $L$ into $\{0, \dots, 2 L U\}$.
  - **Lemma 1 (`gti_lemma1_dual_norm`, L1684–1832):** Explicitly defines `gtiNormDual` (shift by $p_{\mathrm{bot}}$, divide by $p_{\mathrm{top}} - p_{\mathrm{bot}} > 0$) and proves $p_{\mathrm{bot}} = 0$, $p_{\mathrm{top}} = 1$, $p_t \ge 0$, $\alpha_k \ge 0$, $0 < w_k \le 1 / U$, and preserved dual feasibility/complementary slackness.
  - **Lemma 2 (`gti_lemma2_spending_oscillation`, L1850–2201):** Proves symmetric upward/downward step bounds along each interpolation ray, telescopes via `Finset.range`, handles same-type clones of hub agent $0$, and derives $|p(x_{k_1}) - p(x_{k_2})| \le 4/L + 12 L/K \le \Delta_p$ and $|p(x_k) - B| \le \Delta_p$.
  - **Lemma 3 (`gti_lemma3_budget_price_weight`, L2204–2351):** Proves $B \ge 1/(2Q) > 0$, $\Delta_p \le 1/(4Q) \le B/2$, $p_g / B \le 2n$ for all $g \in G$, and $w_k / B \ge 1/(4U)$ for all $k \in N'$.
  - **Step 4 (`gtiExtractXBar`, `gtiExtractXHat`, `gtiExtractPHZ`, `gti_step4_eps_bound`, `gti_step4_xHat_props`, `gti_step4_avg_util_lb`, `gti_step4_extract_hz`, L2354–2999):** Proves exact doubly stochasticity of the rank-1 repaired clone average $\hat{x}$, $\varepsilon' \le \theta \varepsilon$, and both Case A ($\hat{p}_{\min} \le 1 - \theta$) and Case B ($\hat{p}_{\min} > 1 - \theta$, $p^{\mathrm{HZ}} \equiv 0$) conditions of `IsApproxHZEquilibrium` for the **original unshifted** utilities `u0`.
  - **Theorem 3 (`gold_trash_interpolation_reduction`, L3007–3060):** Crucially quantifies universally over **any** feasible raw dual `(w_raw, p_raw, α_raw)` of the scaled LP (not merely a non-constructive witness), certifying that any polynomial-time LP solver plus the closed-form formulas `gtiNormDual`, `gtiExtractXHat`, `gtiExtractPHZ` extracts a valid `(1 / E)`-HZ equilibrium.

### 3.4 Headline Theorems: Quantifier Order, `U_0 = 0`, Non-Vacuity & Scope (Lines 3064–3258)

1. **`reduceHZ` (L3105–3116) & `posShiftInstance` (L1231–1232):**
   - Both are explicit, **computable** functions (not `noncomputable`) depending solely on `(n, hn, u0, E, hE)` — never on the returned allocation `A`.
   - Handles all `n ≥ 1` (`n = 1` via the 1-agent, 1-good instance; `n ≥ 2` via the $K$-replicated GTI instance) and all `u0 : Fin n → Fin n → ℕ` uniformly, including `U_0 = maxUtil u0 = 0` (since `U := maxUtil u0 + 1 ≥ 1` satisfies `hU : 1 ≤ U` throughout Section 4 without needing a separate branch!).
2. **`fe210_disproof` (L3131–3221):**
   - **Quantifier order:** `∀ (n : ℕ) (hn : 1 ≤ n) (u0 : Fin n → Fin n → ℕ) (E : ℕ) (hE : 1 ≤ E)`, letting `U := maxUtil u0 + 1` and `I := reduceHZ n hn u0 E hE`:
     1. `0 < I.numAgents ∧ 0 < I.numGoods ∧ I.numAgents ∣ I.numGoods`,
     2. `I.numAgents ≤ 56623104 * n ^ 9 * U ^ 3 * E ^ 6`,
     3. `I.numGoods ≤ 8618200836926865408 * n ^ 17 * U ^ 7 * E ^ 14`,
     4. `∀ i g, I.val i g ≤ 294912 * n ^ 4 * U ^ 3 * E ^ 4`,
     5. `∀ A : Fin I.numGoods → Fin I.numAgents, IsBalanced A → IsEF1 I.val A → IsBalancedFPO I.val A → ∃ xHat pHZ, IsApproxHZEquilibrium u0 (1 / (E : ℝ)) xHat pHZ`.
   - Zero hidden hypotheses, zero spec weakenings, exact polynomial size and valuation bounds in $(n, U, E)$ (where $U = U_0 + 1$ and $\varepsilon = 1/E$).
3. **`fe210_disproof_pos_vals` (L3227–3251):**
   - Applies `posShiftInstance` ($v \mapsto 3v + 1$) to `reduceHZ n hn u0 E hE`, proving the identical size bounds, divisibility `I'.numAgents ∣ I'.numGoods`, strictly positive valuation bounds `1 ≤ I'.val i g ≤ 884736 * n ^ 4 * U ^ 3 * E ^ 4 + 1`, and the same universal HZ-extraction guarantee for every balanced EF1 + balanced fPO allocation `A` of `I'`.
4. **Transparent scope notes (non-blocking, fully faithful):**
   1. **Conditional complexity link and Turing-machine runtime:** As in `research.md`, the final implication *"pseudopolynomial balanced EF1 + balanced fPO $\implies \mathrm{PPAD} \subseteq \mathrm{P}$"* combines `fe210_disproof` with the published PPAD-completeness of inverse-polynomial $\varepsilon$-HZ on 4-valued utilities (Chen, Chen, Peng, and Yannakakis, SODA 2022, Theorem 1) and standard polynomial-time rational LP solving. Neither the external CCPY PPAD-hardness theorem nor a formal Turing-machine bit-complexity model is formalized in Lean; however, `reduceHZ` and `posShiftInstance` are explicit computable polynomial-size constructions, the dual feasibility LP has polynomial dimension and integer coefficients bounded by $2 L U$, and `gold_trash_interpolation_reduction` certifies that **every** feasible dual solution feeds into the explicit closed-form extractors `gtiNormDual`, `gtiExtractXHat`, and `gtiExtractPHZ` to yield a valid $(1/E)$-HZ equilibrium.
   2. **Non-vacuity of the oracle quantifier `∀ A, IsBalanced A → IsEF1 I.val A → IsBalancedFPO I.val A → ...`:** Existence of a balanced EF1 + balanced fPO allocation `A` on every finite additive instance (including `I` and `I'`) is an established theorem of Cookson, Shah, and Verma (2026) and the baseline premise of FE-210 (`specs/210.md`); `Solution.lean` faithfully formalizes the reduction from $\varepsilon$-HZ to any solver returning such an allocation.
   3. **Complementary positive results from `research.md`:** The supplementary $n = 2$ strongly polynomial $O(m^2 \log m)$ algorithm (Theorem 4 of `research.md`) and structural counterexamples (Theorem 5(3)) are not required for the FE-210 disproof and are appropriately omitted, while the general primal–dual characterization (Theorem 5(1), `balanced_fpo_dual_iff`) is fully formalized.

---

## 4. Issues Found

**None.** No soundness flaws, specification mismatches, axiom leaks, escape hatches, vacuous hypotheses, or hidden restrictions were found. Verdict: **`ACCEPT`**.
