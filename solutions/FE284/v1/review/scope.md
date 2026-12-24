# FE284 — Independent Lean Fidelity & Scope Review

## Verdict

**ACCEPT**

The Lean 4 formalization in [Solution.lean](../lean/Solution.lean) compiles and passes an independent second kernel replay with zero escape hatches, depends exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, and faithfully formalizes the disproof of specs/284.md with no hidden restrictions, no vacuous quantifiers, and no weakening of the official problem statement.

---

## 1. Independent Kernel Replay Receipt

Executed:
```bash
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE284/Solution.lean \
  --replay \
  --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE284/replay2.json
```

Receipt ([replay2.json](../lean/replay2.json)):
- `lean_version`: `4.36.0`
- `source_sha256`: `ff94cd4970e4f81a162ecd64c7bd8ed7b9a1e0325c8d2b8814fdce2c9b2cf102`
- `olean_sha256`: `3f7e10a30fbdd9546896962ab1834d692e059833d98e2e9275339e080b7ff08a`
- `compile_seconds`: `34.36`
- `replay_passed`: `true` (`replay_seconds`: `5.63`)
- `verified_at`: `2026-12-24T07:01:00Z`

---

## 2. Escape-Hatch & Axiom Audit

Full-file inspection of [Solution.lean](../lean/Solution.lean) (5,920 lines) confirms:
- **Zero escape hatches:** No occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, `set_option`, custom `macro`/`elab`/`syntax`, or meta-level overrides.
- **Imports** ([Solution.lean#L1-L14](../lean/Solution.lean)): Standard Mathlib modules only.
- **Axiom footprints** ([Solution.lean#L5915-L5918](../lean/Solution.lean), verified in replay output and [replay2.json](../lean/replay2.json)):
  - `FE284.fe284_disproof`: `[propext, Classical.choice, Quot.sound]`
  - `FE284.fe284_value_fptas_decides_clique`: `[propext, Classical.choice, Quot.sound]`
  - `FE284.fe284_det_policy_fptas_decides_clique`: `[propext, Classical.choice, Quot.sound]`
  - `FE284.fe284_rand_policy_fptas_rp_decides_clique`: `[propext, Classical.choice, Quot.sound]`

---

## 3. Line-by-Line Fidelity Audit Against specs/284.md

### 3.1 `Box`, `Instance`, and Bit-Length Encoding
- **`Box`** ([Solution.lean#L181-L188](../lean/Solution.lean)):
  ```lean
  structure Box where
    outcomes : List (ℚ × ℚ)
    prizes_nonneg : ∀ p ∈ outcomes, 0 ≤ p.1
    probs_pos : ∀ p ∈ outcomes, 0 < p.2
    probs_sum_one : (outcomes.map Prod.snd).sum = 1
    cost : ℚ
    cost_nonneg : 0 ≤ cost
  ```
  Faithfully encodes a finite rational prize distribution with explicitly listed support (`probs_pos`, `probs_sum_one`), nonnegative prizes (`prizes_nonneg`), and nonnegative rational inspection cost (`cost_nonneg`). In the constructed reduction, `vertexBox` ([Solution.lean#L2999-L3019](../lean/Solution.lean)) has strictly increasing (hence pairwise distinct) integer prizes `{0, m1, ..., m1 + 2M, B}` and `backupBox` ([Solution.lean#L3166-L3181](../lean/Solution.lean)) has distinct prizes `{0, H}`, both containing `0` with strictly positive probability.
- **`Instance`, `ratBitLen`, `Box.bitLen`, `Instance.bitLen`, `Instance.maxRatBound`** ([Solution.lean#L261-L280](../lean/Solution.lean)):
  - `Instance N` is a tuple of `N` boxes `box : Fin N → Box` evaluated under the independent product law `Instance.prob` ([Solution.lean#L323-L324](../lean/Solution.lean)).
  - `ratBitLen q := Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2` captures the exact binary length of a reduced rational; `Box.bitLen` and `Instance.bitLen` sum across every support entry and cost.
  - `Instance.maxRatBound` ([Solution.lean#L276-L280](../lean/Solution.lean)) certifies strong NP-hardness (all numerators and denominators polynomially bounded in `n`).

### 3.2 `DetPolicy`, `evalDet`, and `OPT`
- **`DetPolicy`** ([Solution.lean#L285-L288](../lean/Solution.lean)):
  ```lean
  inductive DetPolicy {N : ℕ} : Finset (Fin N) → Type
    | stopNone {S} : DetPolicy S
    | stopBox {S} (i : Fin N) : DetPolicy S
    | inspect {S} (i : Fin N) (hi : i ∈ S) (next : ℚ → DetPolicy (S.erase i)) : DetPolicy S
  ```
  Matches specs/284.md exactly:
  - Fully history-dependent adaptive decision tree (no Markov assumption built into the policy type).
  - Strictly non-anticipative (`next : ℚ → DetPolicy (S.erase i)` observes only the newly opened box's prize).
  - Inspections apply only to unopened boxes (`hi : i ∈ S`) and remove `i` from `S`.
  - Stopping allows selecting none (`stopNone`, gross reward `0` with incurred costs counted) or selecting any single box (`stopBox i`, unrestricted over opened `i ∉ S` and unopened `i ∈ S`), enforcing the "at most one box" selection bound on every realization.
- **`DetPolicy.payoff` and `evalDet`** ([Solution.lean#L297-L301](../lean/Solution.lean), [Solution.lean#L317-L330](../lean/Solution.lean)):
  - `evalDet inst π := ∑ ω : OutcomeSpace inst, inst.prob ω * π.payoff inst (inst.prize ω)` computes exact expected net payoff directly over the full product outcome space.
  - `evalDet_eq_evalOn` ([Solution.lean#L520-L533](../lean/Solution.lean)) proves equivalence with recursive conditional expectation.
- **`OPT`** ([Solution.lean#L537-L550](../lean/Solution.lean)):
  - Defined via the finite-horizon Bellman value `V inst Finset.univ 0`, and **independently verified** to equal the exact supremum (attained maximum) over all adaptive policies via `evalDet_le_OPT` ([Solution.lean#L705-L709](../lean/Solution.lean)), `exists_opt_detPolicy` ([Solution.lean#L777-L781](../lean/Solution.lean)), and `evalRand_le_OPT` ([Solution.lean#L711-L720](../lean/Solution.lean)).
  - Structural lemmas `lemma2_value_decomp` ([Solution.lean#L836-L880](../lean/Solution.lean)), `lemma1_W_eq_KWW` ([Solution.lean#L1103-L1189](../lean/Solution.lean)), and `lemma3_W_step` ([Solution.lean#L1191-L1208](../lean/Solution.lean)) are proved from first principles with no assumptions.

### 3.3 `Graph` and `regularize` (Lemma 4)
- **`Graph`** ([Solution.lean#L1212-L1243](../lean/Solution.lean)): Simple undirected graph (`symm`, `loopless`) on `Fin n`, with standard `IsClique` and `HasClique`.
- **`regularize`** ([Solution.lean#L2302-L2339](../lean/Solution.lean)): Handles all `n0 : ℕ`, `G0 : Graph n0`, and `k : ℕ` without restriction.
  - In the nontrivial regime (`4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg`), constructs the exact `G0.maxDeg`-regular gadget graph `regGadgetGraph G0` (or keeps `G0` if already regular), proved regular in `regGadget_regular` ([Solution.lean#L2107-L2115](../lean/Solution.lean)) and triangle-free on auxiliary vertices in `regGadget_no_triangle_uL` / `regGadget_no_triangle_uR` ([Solution.lean#L2117-L2164](../lean/Solution.lean)).
  - In the trivial regime (`n0 ≤ 3`, `k ≤ 2`, `k > n0`, or `G0.maxDeg < k - 1`), maps YES to `graphK4` and NO to `graphC4`.
  - Proves size bound `lemma4_regularize_size` ([Solution.lean#L2380-L2396](../lean/Solution.lean)), unconditional equivalence `lemma4_regularize_hasClique_iff` ([Solution.lean#L2398-L2413](../lean/Solution.lean)), and fixed-map nontrivial clique projection `lemma4_regularize_nontrivial_proj` ([Solution.lean#L2415-L2435](../lean/Solution.lean)).

### 3.4 `extractsClique`, `fe284_disproof`, and the 3 Complexity Corollaries
- **`extractsClique`** ([Solution.lean#L5262-L5266](../lean/Solution.lean)):
  ```lean
  def extractsClique (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1)))) : Prop :=
    π.zeroTrace.2 = .box (Fin.last cfg.n) ∧
    Fin.last cfg.n ∈ π.zeroTrace.1 ∧
    (cfg.unopenedVerts π.zeroTrace.1).card = cfg.k ∧
    cfg.G.IsClique (cfg.unopenedVerts π.zeroTrace.1)
  ```
  Decidable (`instDecidableExtractsClique`) predicate checking that simulating `π` online on the all-zeros realization (`DetPolicy.zeroTrace`, [Solution.lean#L310-L314](../lean/Solution.lean)) terminates by selecting the backup box `b* = Fin.last cfg.n` unopened, leaving a `cfg.k`-clique of unopened vertex boxes in `cfg.G`.
- **`fe284_disproof`** ([Solution.lean#L5755-L5805](../lean/Solution.lean)):
  Quantified over arbitrary `{n0 : ℕ} (G0 : Graph n0) (k : ℕ)`, bundles four non-vacuous conjuncts:
  1. Polynomial size, strong NP-hardness rational bounds (`maxRatBound (90000 * cfg.n ^ 15)`), binary bit-length bound (`bitLen ≤ 1000 * cfg.n ^ 3 * (Nat.log 2 cfg.n + 2)`), `0 < cfg.eps < 1`, and `1 / cfg.eps ≤ 10^9 * cfg.n^24`.
  2. Exact `OPT` optimality over all deterministic and finite-rational randomized policies, with deterministic attainment.
  3. Value gap: `G0.HasClique k → tauMid + 4 * eps * OPT ≤ OPT` and `¬ G0.HasClique k → OPT ≤ tauMid - 4 * eps * OPT` (with `OPT ≥ 10M + 10 ≥ 30 > 0` by `OPT_ge_backupMean`, [Solution.lean#L3411-L3413](../lean/Solution.lean)).
  4. Zero-path clique extraction: probability `0` on NO instances, probability `1` for deterministic `(1 - ε)`-optimal policies on YES instances, probability `> 7/8` for arbitrary finite-rational randomized `(1 - ε)`-optimal policies on YES instances, plus fixed vertex projection back to a `k`-clique in `G0` in the nontrivial regime.
- **Corollary 1 (`fe284_value_fptas_decides_clique`)** ([Solution.lean#L5808-L5829](../lean/Solution.lean)):
  ```lean
  theorem fe284_value_fptas_decides_clique
      (valAlg : ∀ {N : ℕ}, Instance N → (ε : ℚ) → 0 < ε → ε < 1 → ℚ)
      (hAlg : ∀ {N : ℕ} (inst : Instance N) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1),
        (1 - ε) * OPT inst ≤ valAlg inst ε h0 h1 ∧
        valAlg inst ε h0 h1 ≤ (1 + ε) * OPT inst)
      {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
      let cfg := regularize G0 k
      (cfg.tauMid ≤ valAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one) ↔ G0.HasClique k
  ```
  Faithfully shows any two-sided `(1 ± ε)` value-approximation FPTAS decides CLIQUE directly by thresholding against `tauMid`.
- **Corollary 2 (`fe284_det_policy_fptas_decides_clique`)** ([Solution.lean#L5832-L5847](../lean/Solution.lean)):
  ```lean
  theorem fe284_det_policy_fptas_decides_clique
      (polAlg : ∀ {N : ℕ}, Instance N → (ε : ℚ) → 0 < ε → ε < 1 →
        DetPolicy (Finset.univ : Finset (Fin N)))
      (hAlg : ∀ {N : ℕ} (inst : Instance N) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1),
        (1 - ε) * OPT inst ≤ evalDet inst (polAlg inst ε h0 h1))
      {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
      let cfg := regularize G0 k
      cfg.extractsClique (polAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one) ↔ G0.HasClique k
  ```
  Directly captures deterministic-policy FPTAS under the exact one-sided `(1 - ε) OPT` guarantee of specs/284.md.
- **Corollary 3 (`fe284_rand_policy_fptas_rp_decides_clique`)** ([Solution.lean#L5853-L5913](../lean/Solution.lean)):
  ```lean
  theorem fe284_rand_policy_fptas_rp_decides_clique
      {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
      {Ω_alg Ω_pol : Type} [Fintype Ω_alg] [Fintype Ω_pol]
      (w_alg : Ω_alg → ℚ) (hwa0 : ∀ a, 0 ≤ w_alg a) (hwa1 : ∑ a, w_alg a = 1)
      (w_pol : Ω_alg → Ω_pol → ℚ)
      (hwp0 : ∀ a b, 0 ≤ w_pol a b) (hwp1 : ∀ a, ∑ b, w_pol a b = 1)
      (π : Ω_alg → Ω_pol →
        DetPolicy (Finset.univ : Finset (Fin ((regularize G0 k).n + 1))))
      (hsucc :
        2 / 3 ≤ ∑ a ∈ Finset.univ.filter (fun a =>
          (1 - (regularize G0 k).eps) * OPT (regularize G0 k).inst ≤
            ∑ b, w_pol a b * evalDet (regularize G0 k).inst (π a b)), w_alg a) :
      let cfg := regularize G0 k
      let acceptProb : ℚ :=
        ∑ a : Ω_alg, w_alg a *
          ∑ b ∈ Finset.univ.filter (fun b => cfg.extractsClique (π a b)), w_pol a b
      (G0.HasClique k → 7 / 12 < acceptProb) ∧
      (¬ G0.HasClique k → acceptProb = 0)
  ```
  Handles both randomized FPTAS algorithms (succeeding with probability `≥ 2/3` over `Ω_alg`) and randomized output policies (coins `Ω_pol`), yielding exact one-sided RP error (`> 7/12 > 1/2` on YES, `0` on NO) on a single online zero-path simulation.

---

## 4. Formalization Scope Notes (Non-Blocking)

The following standard Lean/Mathlib scope boundaries are noted for completeness; none represent mathematical gaps, hidden restrictions, or spec weakenings:

1. **Complexity-class metatheory:** Mathlib does not formalize Turing-machine runtime or complexity classes (`P`, `NP`, `RP`, NP-completeness of CLIQUE). Accordingly, [Solution.lean](../lean/Solution.lean) proves the full mathematical core of the reduction: explicit polynomial bounds on box count, support size, all rational numerators/denominators, binary bit length, and `1/ε`, together with the exact decision and RP-extraction corollaries (Corollaries 1–3).
2. **`noncomputable` edge enumeration and `tauMid` presentation:** `RegInstance.edgeEquiv` ([Solution.lean#L2501](../lean/Solution.lean)) picks an enumeration of `cfg.G.edges` via `Fintype.equivFinOfCardEq`, making `cfg.inst` and `cfg.tauMid` `noncomputable` in Lean (mathematically identical to lexicographic edge ordering). Likewise, `tauMid` ([Solution.lean#L5215](../lean/Solution.lean)) references `W cfg.inst Finset.univ 0`, whose explicit polynomial-time closed form is independently proved in `W_insert_backup_eq` ([Solution.lean#L3703](../lean/Solution.lean)), and policy-FPTAS extraction (Corollaries 2–3) does not use `tauMid` at all. In `regularize`'s trivial branch ([Solution.lean#L2332](../lean/Solution.lean)), `G0.HasClique k` is invoked only under `¬(4 ≤ n0 ∧ 3 ≤ k ∧ k ≤ n0 ∧ k - 1 ≤ G0.maxDeg)`, where it is decidable in $O(n_0^2)$ time.
3. **Behavioral vs. mixed randomized policies:** Randomized policies are formalized as finite rational mixtures over `DetPolicy Finset.univ`, which exactly models every polynomial-online-work randomized executable policy (bounded coins per history over finitely many reachable histories). Moreover, `evalDet_le_OPT` ([Solution.lean#L705](../lean/Solution.lean)) and `extract_bad_subopt` ([Solution.lean#L5322](../lean/Solution.lean)) hold pointwise for every deterministic policy, so the `OPT` upper bound and Markov extraction bound extend verbatim to arbitrary probability spaces.
