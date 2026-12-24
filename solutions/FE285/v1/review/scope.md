# FE-285 · Independent Lean Fidelity & Scope Review

## Verdict

**`ACCEPT`**

[Solution.lean](../lean/Solution.lean) (6,789 lines, Lean `4.36.0`) faithfully formalizes the mathematical disproof of **FE-285** against specs/285.md with zero escape hatches, standard axioms only (`[propext, Classical.choice, Quot.sound]`), and an independent passing kernel replay ([replay2.json](../lean/replay2.json)). No hidden restrictions, vacuous quantifiers, or weakenings of the problem statement were found.

---

## 1. Independent Kernel Replay (`replay2.json`)

Executed:
```bash
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE285/Solution.lean --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE285/replay2.json
```

Receipt ([replay2.json](../lean/replay2.json)):
- **Result:** `PASS` (`replay_passed: true`, exit code `0`)
- **Lean version:** `4.36.0`
- **Timings:** `compile_seconds: 60.92`, `replay_seconds: 4.77`
- **Hashes:**
  - `source_sha256`: `301ed3485ecf37400ac35692290f9d7e40b854e8b0ea787d59626d02f9d5ccfd`
  - `olean_sha256`: `8370ddc91e341e8ddb709cf480a1d495b9efa3a59014a79e42c4221771693187`
- **Verified at:** `2026-12-24T08:10:08Z`

---

## 2. Escape-Hatch & Axiom Audit

Full-file scan and line-by-line inspection of [Solution.lean](../lean/Solution.lean):
- **Forbidden constructs:** Zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, `set_option`, `sorryAx`, `lcProof`, `macro`, `elab`, or `syntax`.
- **Directives (`#`):** Only the two axiom-printing lines at the bottom of the file:
  - [Solution.lean#L6785](../lean/Solution.lean): `#print axioms FE285.fe285_disproof` → `[propext, Classical.choice, Quot.sound]`
  - [Solution.lean#L6786](../lean/Solution.lean): `#print axioms FE285.fe285_disproof_from_e3sat` → `[propext, Classical.choice, Quot.sound]`
- **Computability separation:** All 10 `noncomputable` declarations (`optDetFEPolicy`, `OPT_FE285`, `optQCPolicy`, `OPT_QC`, `EdgeOrientation.primaryDart`, `qcToFE`, `safeCorePhase`, `safePhase`, `phase1`, `completenessPolicy`) reside strictly on the optimal-value specification and completeness-witness side. The entire hard-instance reduction and online extraction pipeline (`GK`, `gkQC`, `gkOri`, `gkEta`, `gkEmbedParam`, `gkFE`, `feToQC`, `feToQCRoot`, `stepState`, `goodSet`, `expectedPayoff`, `expectedQC`, `probGoodSetGt`) is fully computable.

---

## 3. Line-by-Line Fidelity Audit Against `specs/285.md`

| Spec Requirement (specs/285.md) | Lean Formalization ([Solution.lean](../lean/Solution.lean)) | Fidelity Check |
| --- | --- | --- |
| Finite undirected graph (general graphs) | `SGraph` ([L46](../lean/Solution.lean)), `Dart` ([L61](../lean/Solution.lean)), `[Fintype V] [DecidableEq V] [DecidableRel G.Adj]` | Exact for finite simple graphs; every edge has 2 distinct ends (`card_edgeDarts_of_mem`, `two_mul_card_edgeFinset`). Proving hardness on simple graphs of max degree `≤ 5` (`GK`, [L1928](../lean/Solution.lean), `max_deg_GK`, [L2205](../lean/Solution.lean)) is strictly stronger for a disproof. |
| Separate prize and nonnegative rational inspection cost for each end of every edge | `FEInstance` ([L341](../lean/Solution.lean)): `prize : G.Dart → FinRatDist`, `cost : G.Dart → ℚ`, `cost_nonneg` | Exact. Hard instances `gkFE` ([L2382](../lean/Solution.lean)) use one-sided inspection (`cost = 0`, `prize = dirac 0` on secondary ends), a valid subclass that strengthens the disproof while policies retain full two-sided freedom. |
| Explicitly listed finite distribution with possibly negative rational values and rational probabilities | `FinRatDist` ([L297](../lean/Solution.lean)): `support : Finset ℚ`, `prob : ℚ → ℚ`, `prob_nonneg`, `sum_prob = 1` | Exact. Allows arbitrary rational values (including negatives); `sum_prob = 1` rules out empty support. Hard instances use nonnegative `{0, w}` / `{0}` supports. |
| All `2|E|` prizes mutually independent, including the two prizes on the same edge | `evalDetPayoff` ([L390](../lean/Solution.lean)), `expectedPayoff` ([L399](../lean/Solution.lean)), `expectedPayoff_eq_product_expectation` ([L609](../lean/Solution.lean)) | Exact. `expectedPayoff_eq_product_expectation` formally proves that the recursive tree expectation equals the product-distribution expectation over all `2|E|` darts. |
| Adaptive inspection of uninspected ends; policy randomness; stopping with matching (possibly empty) on fully inspected edges; payoff = sum of both prizes on selected edges minus all inspection costs | `RandFEPolicy` ([L351](../lean/Solution.lean)), `DetFEPolicy` ([L369](../lean/Solution.lean)), `IsMatching` ([L251](../lean/Solution.lean)), `expectedPayoff_congr_obs` ([L411](../lean/Solution.lean)) | Exact. `h_uninsp : d ∉ inspected` forbids re-inspection; `h_insp` requires both darts of every `e ∈ M` to lie in `inspected`; `stop` sums `∑ d ∈ G.edgeDarts e, obs d` (both ends); every `inspect` subtracts `inst.cost d` unconditionally; `expectedPayoff_congr_obs` confirms zero dependence on uninspected entries. |
| `OPT` = largest expected payoff over all adaptive policies | `optDetFEPolicy` ([L648](../lean/Solution.lean)), `OPT_FE285` ([L752](../lean/Solution.lean)), `expectedPayoff_le_OPT_FE285` ([L755](../lean/Solution.lean)), `exists_det_eq_OPT_FE285` ([L759](../lean/Solution.lean)), `OPT_FE285_nonneg` ([L763](../lean/Solution.lean)) | Exact. `OPT_FE285` is uniquely characterized as the exact maximum attained by a deterministic policy and upper-bounding every behavioral randomized policy `RandFEPolicy inst ∅`. |
| Stage 1: Exact Query-Commit embedding (`Theorem 2`) | `embedInstance` ([L1023](../lean/Solution.lean)), `expectedPayoff_qcToFE` ([L1416](../lean/Solution.lean)), `postConflict_bound` ([L1438](../lean/Solution.lean)), `feToQC` ([L1542](../lean/Solution.lean)), `expectedPayoff_le_eta_expectedQC` ([L1747](../lean/Solution.lean)), `opt_fe285_embed_eq` ([L1761](../lean/Solution.lean)) | Exact. Proves `OPT_FE285 (embedInstance qc ori ep) = ep.η * OPT_QC qc` and computable online conversion `Val(π) ≤ η * QC(feToQCRoot π)` for every `RandFEPolicy`. |
| Stage 2: Cubic MAX-IS → QC completeness (`Theorem 3`) & soundness + sample-path IS extraction (`Theorem 4`) | `card_GV` ([L2112](../lean/Solution.lean)), `card_edges_GK` ([L2215](../lean/Solution.lean)), `TraceInv` ([L2559](../lean/Solution.lean)), `probGoodSetGt_eq_zero_of_alphaIS_le` ([L2872](../lean/Solution.lean)), `bridge_matching_bound` ([L2946](../lean/Solution.lean)), `leaf_weight_bound` ([L3068](../lean/Solution.lean)), `vertex_potential_bound` ([L3413](../lean/Solution.lean)), `soundness_bound` ([L3787](../lean/Solution.lean)), `completeness_bound` ([L5124](../lean/Solution.lean)) | Exact. Maintains `hgood_indep : K.IsIndepSet (goodSet st)` on every branch of every `RandQCPolicy`, yielding zero false positives (`q = 0`), supermartingale soundness `QC(π') ≤ 4n + C(δ) E[|𝒢'|]`, and completeness `OPT_QC ≥ 4n + (1-6δ)(1-δ)C(δ)α(K)`. |
| Stage 3: Self-contained `Gap-MAX-E3SAT(B)` → Cubic MAX-IS (`Proposition 5`) + dyadic gap & RP amplification (`Theorem 1`) | `E3CNF` ([L5192](../lean/Solution.lean)), `conflictGraph_alphaIS_eq_maxSat` ([L5306](../lean/Solution.lean)), `splitGraph_alphaIS` ([L5535](../lean/Solution.lean)), `padAllGraph_cubic` ([L5850](../lean/Solution.lean)), `padAllGraph_alphaIS` ([L5930](../lean/Solution.lean)), `proposition5_e3sat_to_cubic_is` ([L6264](../lean/Solution.lean)), `amplification_gt_half` ([L6424](../lean/Solution.lean)) | Exact. Proves `|V_K| = 60 B m`, 3-regularity, `α(K) = maxSat Φ + 24 B m`, dyadic `δ = (1/2)^k` (`k ≥ 3`), and pure-`ℚ` amplification `1 - (1 - q)^T > 1/2`. |

---

## 4. Audited Main Theorem Signatures

### `FE285.fe285_disproof` ([Solution.lean#L6460-L6491](../lean/Solution.lean))
```lean
theorem fe285_disproof (β γ : ℚ) (hβ0 : 0 < β) (hβγ : β < γ) (hγhalf : γ ≤ 1 / 2) :
    ∃ (ε₀ : ℚ) (k : ℕ) (uYES : ℚ) (T : ℕ),
      0 < ε₀ ∧ ε₀ < 1 ∧ 3 ≤ k ∧ 0 < uYES ∧ 2 ≤ T ∧
      ∀ (hδ0 : 0 < (1 / 2 : ℚ) ^ k) (hδ4 : (1 / 2 : ℚ) ^ k < 1 / 4),
      ∀ {V_K : Type} [Fintype V_K] [DecidableEq V_K]
        (K : SGraph V_K) [DecidableRel K.Adj]
        (hn : Nonempty V_K), (∀ v : V_K, K.degree v = 3) →
        let δ : ℚ := (1 / 2 : ℚ) ^ k
        let I := gkFE K δ hδ0 hδ4 hn
        let η := gkEta K δ
        let U := η * uYES * (Fintype.card V_K : ℚ)
        Fintype.card (GV K) = 10 * Fintype.card V_K ∧
        (GK K).edgeFinset.card = 12 * Fintype.card V_K ∧
        (∀ u : GV K, (GK K).degree u ≤ 5) ∧
        0 < η ∧ η < 1 ∧ 0 < U ∧
        (∀ d : (GK K).Dart, (gkOri K).primary d = false →
          I.cost d = 0 ∧ I.prize d = FinRatDist.dirac 0) ∧
        (∀ d : (GK K).Dart, ∀ x ∈ (I.prize d).support, 0 ≤ x) ∧
        OPT_FE285 I = η * OPT_QC (gkQC K δ hδ0 hδ4) ∧
        (γ * (Fintype.card V_K : ℚ) ≤ (K.alphaIS : ℚ) → U ≤ OPT_FE285 I) ∧
        ((K.alphaIS : ℚ) ≤ β * (Fintype.card V_K : ℚ) → OPT_FE285 I < (1 - ε₀) * U) ∧
        (∀ π : RandFEPolicy I ∅,
          let π' := feToQCRoot (gkQC K δ hδ0 hδ4) (gkOri K) (gkEmbedParam K δ hδ0 hδ4 hn) π
          let q := probGoodSetGt K δ hδ0 hδ4 (β * (Fintype.card V_K : ℚ)) π'
          ((K.alphaIS : ℚ) ≤ β * (Fintype.card V_K : ℚ) → q = 0) ∧
          (γ * (Fintype.card V_K : ℚ) ≤ (K.alphaIS : ℚ) →
            (1 - ε₀) * OPT_FE285 I ≤ expectedPayoff I (fun _ => 0) π →
            (γ - β) / 4 ≤ q ∧ 1 / 2 < 1 - (1 - q) ^ T))
```

### `FE285.fe285_disproof_from_e3sat` ([Solution.lean#L6696-L6721](../lean/Solution.lean))
```lean
theorem fe285_disproof_from_e3sat {B : ℕ} (hB : 3 ≤ B) (c ρ : ℚ)
    (hρ0 : 0 < ρ) (hρc : ρ < c) (hc1 : c ≤ 1) :
    ∃ (ε₀ : ℚ) (k : ℕ) (uYES : ℚ) (T : ℕ),
      0 < ε₀ ∧ ε₀ < 1 ∧ 3 ≤ k ∧ 0 < uYES ∧ 2 ≤ T ∧
      ∀ (hδ0 : 0 < (1 / 2 : ℚ) ^ k) (hδ4 : (1 / 2 : ℚ) ^ k < 1 / 4),
      ∀ {m : ℕ}, 1 ≤ m → ∀ (Φ : E3CNF m B),
        ∃ (V_K : Type) (_ : Fintype V_K) (_ : DecidableEq V_K)
          (K : SGraph V_K) (_ : DecidableRel K.Adj) (hn : Nonempty V_K),
          let δ : ℚ := (1 / 2 : ℚ) ^ k
          let I := gkFE K δ hδ0 hδ4 hn
          let η := gkEta K δ
          let U := η * uYES * (60 * (B : ℚ) * (m : ℚ))
          let β : ℚ := (24 * (B : ℚ) + (c - ρ)) / (60 * (B : ℚ))
          Fintype.card (GV K) = 600 * B * m ∧
          (GK K).edgeFinset.card = 720 * B * m ∧
          (∀ u : GV K, (GK K).degree u ≤ 5) ∧
          OPT_FE285 I = η * OPT_QC (gkQC K δ hδ0 hδ4) ∧
          (c * (m : ℚ) ≤ (maxSat Φ : ℚ) → U ≤ OPT_FE285 I) ∧
          ((maxSat Φ : ℚ) ≤ (c - ρ) * (m : ℚ) → OPT_FE285 I < (1 - ε₀) * U) ∧
          (∀ π : RandFEPolicy I ∅,
            let π' := feToQCRoot (gkQC K δ hδ0 hδ4) (gkOri K) (gkEmbedParam K δ hδ0 hδ4 hn) π
            let q := probGoodSetGt K δ hδ0 hδ4 (β * (Fintype.card V_K : ℚ)) π'
            ((maxSat Φ : ℚ) ≤ (c - ρ) * (m : ℚ) → q = 0) ∧
            (c * (m : ℚ) ≤ (maxSat Φ : ℚ) →
              (1 - ε₀) * OPT_FE285 I ≤ expectedPayoff I (fun _ => 0) π →
              ρ / (240 * (B : ℚ)) ≤ q ∧ 1 / 2 < 1 - (1 - q) ^ T))
```

**Quantifier & non-vacuity checks:**
- `ε₀, k, uYES, T` are quantified strictly outside `∀ K` (and outside `∀ m, ∀ Φ`), so the inapproximability gap `ε₀ ∈ (0, 1)`, dyadic precision `k ≥ 3`, threshold ratio `uYES > 0`, and repetition count `T ≥ 2` are true absolute constants depending only on the fixed hardness gap `(β, γ)` (or `(B, c, ρ)`).
- Proof hypotheses `hδ0 : 0 < (1/2)^k` and `hδ4 : (1/2)^k < 1/4` are non-vacuous and automatically satisfied whenever `3 ≤ k` (`(1/2)^k ≤ 1/8 < 1/4`).
- `∀ π : RandFEPolicy I ∅` quantifies over all feasible behavioral randomized adaptive policies without restriction, and the NO-instance soundness bound `OPT_FE285 I < (1 - ε₀) * U` is strict.

---

## 5. Documented Scope Boundaries (Non-Blocking)

1. **Complexity-class & runtime bridge:** As expected in standalone Lean 4 + Mathlib (which contains neither a polynomial-time Turing machine complexity library nor the PCP Theorem), the final deductions (`scalar (1 - ε₀)-OPT approximation ⇒ P = NP`, `policy-producing PTAS ⇒ NP = RP`, and explicit bit-length/runtime bounds) remain at the meta-level above `fe285_disproof` and `fe285_disproof_from_e3sat`. Every mathematical ingredient required for that bridge—constant dyadic `δ = (1/2)^k` (exact `k`-bit sampling, `O(1)` bit-length edge parameters, `O(log n)` bit-length `η`), computable `GK`, `gkFE`, `feToQCRoot`, `stepState`, `goodSet`, exact linear dimensions (`10|V_K|` / `600 B m` vertices, `12|V_K|` / `720 B m` edges), strict OPT gap separation, zero false positives (`q = 0`), and constant-run amplification `1 - (1 - q)^T > 1/2`—is formally proved.
2. **Rational policy randomization:** `RandFEPolicy.rand` ([L363-L367](../lean/Solution.lean)) uses finite rational branching weights (`Fin k → ℚ`), which strictly covers every polynomial-time randomized policy (dyadic rational coin-flip weights `⊂ ℚ`), while `OPT_FE285` already equals the exact supremum over arbitrary (even real-valued) distributions on the finite deterministic policy space.
3. **Zero-probability atom on safe edges:** For safe edges (`p = 1`), `embedInstance` uses `FinRatDist.twoPoint 1 1` (`support = {0, 1}`, `prob 0 = 0`, `prob 1 = 1`), which is a valid explicitly listed finite rational distribution with nonnegative support and identical expectation/probability behavior to `dirac 1`.
4. **Existential `V_K, K` in `fe285_disproof_from_e3sat`:** Because `exists_subcubic_by_splitting` ([L5684](../lean/Solution.lean)) iterates `V ↦ V ⊕ Fin 2`, the resulting cubic graph's vertex type depends on the excess count `s₁` and is existentially quantified in `proposition5_e3sat_to_cubic_is` and `fe285_disproof_from_e3sat`; each transformation step (`conflictGraph`, `splitGraph`, `padAllGraph`, `disjointUnion`, `replicateGraph`) is explicit and elementary (`O(Bm)` size), and `fe285_disproof` takes `I = gkFE K δ ...` directly as a computable function of `K`.
