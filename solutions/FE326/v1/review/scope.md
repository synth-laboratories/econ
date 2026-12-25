# Independent Lean 4.36.0 Fidelity & Scope Review — FE-326

- **Target:** [Solution.lean](../lean/Solution.lean) (8,114 lines, Lean 4.36.0)
- **Audited against:** 326.md, research.md, review.md, [replay.json](../lean/replay.json)
- **Second Replay Receipt:** [replay2.json](../lean/replay2.json)
- **Verdict:** **ACCEPT**

---

## 1. Second Independent Kernel Replay Verification (`replay2.json`)

Executed locally on this Mac:
```bash
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE326/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE326/replay2.json
```

| Check | `replay.json` | `replay2.json` | Status |
| :--- | :--- | :--- | :---: |
| Exit code | `0` | `0` | PASS |
| `lean_version` | `4.36.0` | `4.36.0` | PASS |
| `replay_passed` | `true` | `true` | PASS |
| `source_sha256` | `d488851067b6084daef847d1ba9cfca89e68a5bf34e8355a10bc7eec4893f6b1` | `d488851067b6084daef847d1ba9cfca89e68a5bf34e8355a10bc7eec4893f6b1` | **Byte-identical** |
| `olean_sha256` | `95b4b27707ae272a9ff05da535866d2327acb035d1720b91fd5da205c1a2bcdc` | `95b4b27707ae272a9ff05da535866d2327acb035d1720b91fd5da205c1a2bcdc` | **Byte-identical** |
| `compile_seconds` | `40.47` | `60.89` | PASS |
| `replay_seconds` | `8.71` | `10.05` | PASS |
| `axioms` | `["propext, Classical.choice, Quot.sound"]` | `["propext, Classical.choice, Quot.sound"]` | PASS |

---

## 2. Independent Axiom & Zero-Cheat Audit

### 2.1. Static Forbidden-Token Scan
Scanned all 8,114 lines of [Solution.lean](../lean/Solution.lean) for `\bsorry\b`, `\badmit\b`, `\baxiom\b`, `\bunsafe\b`, `\bimplemented_by\b`, `\bextern\b`, `\bnative_decide\b`, `\bpartial\b`, and `\bopaque\b`:
- **0 matches** across the entire file.
- `check_lean.py`'s broader `FIXTURE` screen (`initialize`, `macro_rules`, `run_cmd`, `run_tac`, `elab_rules`, `builtin_initialize`, `#eval`, `#run`, `IO.`, `System.`, etc.) also passed cleanly.

### 2.2. Independent `#print axioms` Audit via Scratch Importer
Compiled `Solution.lean` into a temporary directory and ran an independent Lean 4.36.0 file importing `Solution` and invoking `#print axioms` on `FE326.fe326_main` and nine individual headline/core theorems (exit code `0`):
- `FE326.fe326_main`: `[propext, Classical.choice, Quot.sound]`
- `FE326.theorem1_regime1_universal`: `[propext, Classical.choice, Quot.sound]`
- `FE326.theorem1_binary_arbitrary`: `[propext, Classical.choice, Quot.sound]`
- `FE326.theorem1_1D_interval_concave`: `[propext, Classical.choice, Quot.sound]`
- `FE326.theorem2_regime2_iff_CSI`: `[propext, Classical.choice, Quot.sound]`
- `FE326.theorem3_regime3_iff_Call`: `[propext, Classical.choice, Quot.sound]`
- `FE326.prop4_pure_vs_mixed_pbe`: `[propext, Classical.choice, Quot.sound]`
- `FE326.laminar_pure_pbe_eq_commit`: `[propext, Classical.choice, Quot.sound]`
- `FE326.structural_obstruction`: `[propext, Classical.choice, Quot.sound]`
- `FE326.averaging_principle`: `[propext, Classical.choice, Quot.sound]`

Zero `sorryAx`, zero nonstandard axioms, and zero custom axioms (including transitively through `EconCSLib.Math.LinearAlgebra.Farkas`).

---

## 3. Line-by-Line Definition & Theorem Fidelity Audit

### 3.1. Game Model Definitions (`Section 1`, [Solution.lean#L43-L544](../lean/Solution.lean))

Audited verbatim against 326.md and research.md:

| Symbol | Location | Fidelity Assessment |
| :--- | :--- | :--- |
| `EvidenceStruct` | [L47-L51](../lean/Solution.lean) | Finite `Θ, E`, `M : Θ → Finset E`, `nonempty_M : ∀ θ, (M θ).Nonempty`, `effective : ∀ e, ∃ θ, e ∈ M θ`. As verified in `specs/326.md` and `review.md`, `effective` is required for any admissible PBE belief system `supp(β(·\|m)) ⊆ M⁻¹(m)` to exist; duplicate messages (`Minv e₁ = Minv e₂`) and disconnected components are fully allowed. |
| `FullSupportPrior` | [L70-L73](../lean/Solution.lean) | Exact match: `μ : Θ → ℝ`, `pos : ∀ θ, 0 < μ θ`, `sum_one : ∑ θ, μ θ = 1`. Note `sum_one` automatically implies `Nonempty Θ`, so `[Nonempty Θ]` imposes zero restriction. |
| `ProbMeas` & `expU` | [L95-L103](../lean/Solution.lean) | Exact Borel probability measures `{ ν : Measure A // IsProbabilityMeasure ν }` with exact Lebesgue expectation `(∫⁻ f⁺ dν).toReal - (∫⁻ f⁻ dν).toReal`. For every finite or continuous-on-compact utility, `f` is bounded and measurable, so `expU` coincides identically with `E_{a ~ ν}[f(a)]`. Linearity, monotonicity, Dirac/mixture formulas, a.e. unique-maximizer extraction, and Jensen's inequality (`jensen_concave_Icc`) are all formally proved. |
| `IsSenderStrategy`, `IsPureSenderStrategy` | [L399-L406](../lean/Solution.lean) | Exact match: `σ θ e ≥ 0`, `∑ e, σ θ e = 1`, `e ∉ S.M θ → σ θ e = 0`; pure adds deterministic point mass in `S.M θ`. |
| `IsAdmissibleBelief` | [L409-L411](../lean/Solution.lean) | Exact match: `β e θ ≥ 0`, `∑ θ, β e θ = 1`, `e ∉ S.M θ → β e θ = 0` for **every** `e ∈ E` (both on-path and off-path). |
| `IsSenderBR` / `IsCommitProfile` | [L414-L424](../lean/Solution.lean) | Exact match: valid sender strategy supported on `argmax_{e' ∈ M(θ)} E_{g(e')}[u_S(θ, a)]` for every `θ ∈ Θ`. Mixed and pure sender best responses yield the exact same commitment supremum by linearity. |
| `IsPBE` & `IsPurePBE` | [L433-L449](../lean/Solution.lean) | Exact match to `specs/326.md`: (1) sender sequential rationality (`IsSenderBR`) for every `θ`, (2) admissible beliefs (`IsAdmissibleBelief`) supported on `M⁻¹(e)` for every `e`, (3) exact Bayes' rule on every message `e` with `∑ θ, μ θ * σ θ e > 0`, and (4) receiver sequential rationality against **all** `ν : ProbMeas A` for **every** `e ∈ E` (on-path and off-path). Zero hidden weakening. |
| `V_commit`, `V_PBE`, `V_pure_PBE` | [L452-L468](../lean/Solution.lean) | Exact `sSup` in `EReal` over `receiverPayoff μ uR g σ`. Using `EReal` cleanly represents empty pure-PBE sets as `⊥ = -∞` (matching `research.md` Proposition 4) while agreeing with the real supremum whenever nonempty and bounded. |

### 3.2. Graph Predicates, Strict Hierarchy & Obstruction Lemma (`Section 2`, [Solution.lean#L546-L1028](../lean/Solution.lean))

- `Adj`, `SameComp` (`Relation.ReflTransGen S.Adj`), `compTypes`, `compMsgs`: faithfully capture connected components `C = (Θ_C, E_C)` of the bipartite incidence graph `G_M` (exact under `nonempty_M` and `effective`).
- `IsNormal` ([L628-L630](../lean/Solution.lean)): verbatim match to `specs/326.md`.
- `IsLaminar` ([L633-L635](../lean/Solution.lean)): verbatim match to `research.md`.
- `SatisfiesCSI` ([L644-L647](../lean/Solution.lean)) and `satisfiesCSI_iff_componentwise` ([L656-L670](../lean/Solution.lean)): exact match to `(C_SI)`.
- `SatisfiesCall` ([L650-L653](../lean/Solution.lean)): exact match to `(C_all)`.
- Strict inclusion chain `satisfiesCall_imp_satisfiesCSI`, `satisfiesCSI_imp_isNormal`, and explicit non-vacuous counterexamples `exCSI_not_Call` (2-type full disclosure), `exNormal_not_CSI` (2-type Dye), `exAll_not_Normal` (3-type minimal non-normal): all verified.
- `structural_obstruction` (Lemma 2.1, [L821-L964](../lean/Solution.lean)) and `averaging_principle` (Averaging Principle A, [L969-L1028](../lean/Solution.lean)): both faithfully formalized with full Case 1 / Case 2 split (including duplicate-message / cheap-talk structures).

### 3.3. Theorem 1 — Regime I (`Section 3`, [Solution.lean#L1030-L3476](../lean/Solution.lean))

- `InRegime1` ([L1429-L1449](../lean/Solution.lean)): faithfully encodes `U_{1D-aff-conc}` from `research.md`—scalar measurable index `φ : A → [lo, hi]`, arbitrary bidirectional state-dependent `uS θ a = s θ * φ a + c θ` (`s θ ∈ ℝ` allowing `> 0, < 0, = 0`), bounded measurable `uR θ`, continuous concave `h θ` on `[lo, hi]`, section `γ : ℝ → ProbMeas A` matching `φ` and `uR` on `[lo, hi]`, and concave upper bound `uR θ a ≤ h θ (φ a)`.
- `theorem1_regime1_universal` ([L3265-L3384](../lean/Solution.lean)): proves `V_commit S μ uS uR = V_PBE S μ uS uR` for **every** finite `S : EvidenceStruct Θ E` (normal or non-normal!), **every** `μ : FullSupportPrior Θ`, and **every** `InRegime1 uS uR`, via full clamping (`Lemma 1.2`), credible-range realizability (`Lemma 1.1`), interior subdifferential Farkas (`regime1_level_interior`), and boundary Farkas with explicit finiteness proofs for boundary derivatives (`regime1_level_lo`, `regime1_level_hi`).
- `theorem1_binary_arbitrary` ([L3390-L3441](../lean/Solution.lean)): proves `V_commit = V_PBE` for `A = Bool` with completely arbitrary state-dependent `uS, uR : Θ → Bool → ℝ` and all finite `S, μ` (also proving non-vacuity of `InRegime1`).
- `theorem1_1D_interval_concave` ([L3447-L3476](../lean/Solution.lean)): proves `V_commit = V_PBE` for any compact interval `Set.Icc lo hi` (`lo ≤ hi`), arbitrary bidirectional linear `uS θ a = s θ * a.1 + c θ`, and continuous concave `uR θ` (also proving non-vacuity of `InRegime1` on continuous action spaces).

### 3.4. Theorem 2 — Regime II (`Section 4`, [Solution.lean#L3478-L5615](../lean/Solution.lean))

`theorem2_regime2_iff_CSI` ([L5568-L5615](../lean/Solution.lean)) faithfully formalizes **all five** Regime II classes and proves prior-quantifier invariance (`(∀ μ, ...) ↔ S.SatisfiesCSI` AND `(∃ μ, ...) ↔ S.SatisfiesCSI`) for each:
1. **`U_SI`** (`theorem2_U_SI`, [L3873-L4099](../lean/Solution.lean)): arbitrary finite `A` with `3 ≤ Fintype.card A`, state-independent `uS : A → ℝ`, arbitrary `uR : Θ → A → ℝ`. Extra actions beyond 3 are properly padded as strictly dominated copies of `a₀`.
2. **`U_multi_proj`** (`theorem2_U_multi_proj`, [L4388-L4406](../lean/Solution.lean)): `A = Fin 3`, `uS_multi_proj = (0, 1, 1)`, `uR θ 0 = 0`.
3. **`U_multi_SI_conc`** (`theorem2_U_multi_SI_conc`, [L4427-L4772](../lean/Solution.lean)): fixed compact convex cube `Cube d = [-1, 1]^d` for any `d ≥ 2` (cleanly rescaled to a fixed μ-independent action space, resolving the editorial remark in `review.md` §4.1!), linear `uS(a) = ∑ i, c i * a.1 i` (`c ≠ 0`), strictly concave quadratic `uR(θ, a) = -∑ i, (a.1 i - (v θ).1 i)^2`.
4. **`U_1D_SI_quasi`** (`theorem2_U_1D_SI_quasi`, [L5150-L5191](../lean/Solution.lean)): `UnitInterval = Set.Icc 0 1`, `uS a = a.1`, continuous strictly monotone (`StrictMono ∨ StrictAnti`, hence strictly quasiconcave) `uR θ`.
5. **`U_1D_SD_mon`** (`theorem2_U_1D_SD_mon`, [L5196-L5562](../lean/Solution.lean)): `UnitInterval`, continuous strictly increasing concave `uS θ`, continuous concave `uR θ`.

All five classes share the unified sufficiency proof `sufficiency_CSI` ([L3568-L3867](../lean/Solution.lean)), and every necessity proof bounds **all** mixed-sender, mixed-receiver PBEs for an **arbitrary** full-support prior `μ`.

### 3.5. Theorem 3 — Regime III (`Section 5`, [Solution.lean#L5617-L6806](../lean/Solution.lean))

`theorem3_regime3_iff_Call` ([L6788-L6806](../lean/Solution.lean)) faithfully formalizes **both** Regime III classes with prior-quantifier invariance (`∀ μ ↔ ∃ μ ↔ S.SatisfiesCall`):
1. **`U_all`** (`theorem3_U_all`, [L6127-L6281](../lean/Solution.lean)): arbitrary finite `A` with `3 ≤ Fintype.card A` and completely arbitrary `uS, uR : Θ → A → ℝ` (padding extra actions as strictly dominated).
2. **`U_1D_quad_bias`** (`theorem3_U_1D_quad_bias`, [L6543-L6782](../lean/Solution.lean)): `UnitInterval`, `v, b : Θ → UnitInterval`, `uS θ a = -(a.1 - (b θ).1)^2`, `uR θ a = -(a.1 - (v θ).1)^2`. Also resolves the minor multi-component wording slip noted in `review.md` §4.2 by explicitly assigning `diracProb (1/2)` to all `e ∉ S.compMsgs θ_c`.

### 3.6. Proposition 4 — Pure vs. Mixed PBE (`Section 6`, [Solution.lean#L6808-L7994](../lean/Solution.lean))

`prop4_pure_vs_mixed_pbe` ([L7980-L7994](../lean/Solution.lean)) faithfully establishes all three claims in binary acceptance (`A = Bool`, `uS_bin`, `uR_bin v`):
1. **`F3_normal`**: proven `IsNormal`, `V_pure_PBE = ⊥`, `V_commit = (1 : EReal)`, `V_PBE = (1 : EReal)` (ruling out pure-sender PBEs even with arbitrary mixed receiver strategies `g : Fin 3 → ProbMeas Bool`).
2. **`F4_normal`**: normal 4-type structure with grand message `3 ∈ M θ` for all `θ`, proven `IsNormal`, `V_pure_PBE = (0 : EReal)`, `V_commit = (1 : EReal)`, `V_PBE = (1 : EReal)`. `F4_normal_pure_pbe_eq_zero` proves `receiverPayoff = 0` for *every* pure-sender PBE allowing arbitrary mixed receiver strategies `g : Fin 4 → ProbMeas Bool` directly via `bin_seq_rat_nonneg` on `f 0`.
3. **`laminar_pure_pbe_eq_commit`**: for every laminar `S`, every full-support `μ`, and every `v : Θ → ℝ`, proves `V_pure_PBE = V_commit` via layer-cake peeling (`peel_layer_cake`) and an explicit constructive pure-sender PBE.

### 3.7. Non-Vacuity & Minor Cosmetic Observations
- **Non-vacuity:** Every quantified type and hypothesis is explicitly inhabited and non-vacuous: `EvidenceStruct` is inhabited by `exCSI_not_Call`, `exNormal_not_CSI`, `exAll_not_Normal`, `F3_normal`, `F4_normal`; `FullSupportPrior` is inhabited by `uniformPrior Θ`; `InRegime1` is inhabited by both `theorem1_binary_arbitrary` and `theorem1_1D_interval_concave`; `Cube d` and `UnitInterval` have verified `CompactSpace` and `Nonempty` instances; every necessity proof constructs explicit valid utility profiles satisfying all class hypotheses.
- **Minor non-blocking observations (no impact on validity or completeness):**
  1. In `fe326_main` ([L8035](../lean/Solution.lean)), the Regime I clause carries an unused `[MeasurableSingletonClass A]` typeclass assumption (not required by the standalone `theorem1_regime1_universal` at [L3265](../lean/Solution.lean), and satisfied by every standard finite/Borel action space).
  2. `theorem1_1D_interval_concave` is proved as a standalone theorem ([L3447](../lean/Solution.lean)) rather than restated inside `fe326_main`, where it is already implied by the general `InRegime1` clause.

---

## 4. Final Verdict

**ACCEPT**

[Solution.lean](../lean/Solution.lean) is a complete, zero-cheat, kernel-replayed Lean 4.36.0 formalization of FE-326 with 100% fidelity to 326.md and research.md, strict standard axioms `[propext, Classical.choice, Quot.sound]`, and byte-identical independent kernel replay verification in [replay2.json](../lean/replay2.json).
