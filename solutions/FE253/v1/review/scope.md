# FE253 Lean Fidelity & Scope Review

## Verdict

**`ACCEPT`**

- **Independent Kernel Replay (`replay2.json`) & Axiom Confirmation:** **PASS.** The independent second kernel replay via `check_lean.py --replay` succeeded cleanly on the optimized 9,113-line [Solution.lean](../lean/Solution.lean) (exit code `0`, `compile_seconds = 65.23`, `replay_seconds = 12.71`, `replay_passed = true`). Both `source_sha256` and `olean_sha256` in [replay2.json](../lean/replay2.json) match [replay.json](../lean/replay.json) bit-for-bit, and `#print axioms FE253.fe253_main` (L9111) outputs **only** `[propext, Classical.choice, Quot.sound]`.
- **Static Escape-Hatch & Axiom Audit:** **PASS.** Zero escape hatches, zero custom axioms, zero unsafe/meta/macro constructs across all 9,113 lines.
- **Mathematical Fidelity & Scope:** **PASS.** Every public definition and main theorem in [Solution.lean](../lean/Solution.lean) faithfully formalizes specs/253.md with no hidden restrictions, no vacuous quantifiers, and no spec weakening. The previous OOM blocker during replay is fully resolved by the proof simplifications (notably the Efron–Stein Poincaré inequality + Chebyshev radius bound in Section 7 and the analytic 4-piece `spectral_U1` proof in Section 6).

---

## 1. Independent Kernel Replay (`replay2.json`)

Command executed verbatim:
```bash
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE253/Solution.lean --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE253/replay2.json
```

Observed output:
```text
'FE253.fe253_main' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS: compile=65.2s, replay=12.7s, source_sha256=a3d6a6f42a7e, olean_sha256=bdcdac1b34e1
```

Comparison of [replay.json](../lean/replay.json) vs. [replay2.json](../lean/replay2.json):

| Field | `replay.json` | `replay2.json` | Match |
| --- | --- | --- | --- |
| `lean_version` | `4.36.0` | `4.36.0` | Exact |
| `source_sha256` | `a3d6a6f42a7e6fb721e53c3fb468b505f61817f80811dcf8f7109a5c3d59f64f` | `a3d6a6f42a7e6fb721e53c3fb468b505f61817f80811dcf8f7109a5c3d59f64f` | Exact |
| `olean_sha256` | `bdcdac1b34e10b050386dd6dd2a1ee78be95f0601bb535a60bb4ebac2e82e9ed` | `bdcdac1b34e10b050386dd6dd2a1ee78be95f0601bb535a60bb4ebac2e82e9ed` | Exact |
| `axioms` | `["propext, Classical.choice, Quot.sound"]` | `["propext, Classical.choice, Quot.sound"]` | Exact |
| `replay_passed` | `true` | `true` | Exact |
| `compile_seconds` | `86.57` | `65.23` | Pass |
| `replay_seconds` | `19.78` | `12.71` | Pass |
| `verified_at` | `2026-12-25T06:14:44Z` | `2026-12-25T06:18:04Z` | — |

---

## 2. Static Escape-Hatch & Axiom Audit

Scanned all 9,113 lines of [Solution.lean](../lean/Solution.lean) (L1–9113):

- **Escape hatches:** **0 found.** Verified zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `meta`, `sorryAx`, `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `notation`, `infix`/`prefix`/`postfix`, `initialize`/`builtin_initialize`, `run_cmd`, `run_tac`, `#eval`, `#run`, `IO.`, `System.`, or trust overrides.
- **Imports:** Only 8 standard Mathlib imports (L1–8).
- **Options (transparently noted):**
  - `set_option Elab.async false` (L15) — disables asynchronous elaboration to keep peak elaborator memory deterministic.
  - `set_option linter.all false` (L16) — disables style/unused-variable linters during compilation.
  - Both are standard non-kernel elaborator/linter options with **zero effect** on the Lean kernel or standalone `leanchecker` replay.
- **Instances & attributes:** Only two sound, non-overlapping probability measure instances (`isProbabilityMeasure_gaussianMeasure` at L346, `isProbabilityMeasure_volume_cube` at L692) and five `@[fun_prop]` annotations (L269, L273, L723, L728, L736).
- **Kernel decidability:** All 15 `decide` calls (L5688, L6040–6053, L6341–6369, L6853) check concrete integer/natural-number inequalities in the kernel (no `native_decide`).
- **Axiom check:** `#print axioms FE253.fe253_main` (L9111) confirmed by independent kernel replay to depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 3. Line-by-Line Mathematical Fidelity Audit vs. `specs/253.md`

### 3.1 `Cube` and Euclidean Geometry (L669–695)
```lean
def Cube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)                                     -- L669–670

def euclidNormSq {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (x i) ^ 2                                                       -- L675–676

noncomputable def euclidDist {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq (x - y))                                             -- L678–679
```
- `volume_cube` (L687–690) proves `(volume : Measure (Fin k → ℝ)) (Cube k) = 1`, and `isProbabilityMeasure_volume_cube` (L692–695) establishes `volume.restrict (Cube k)` as the uniform probability measure on `[0,1]^k`.
- **Verdict:** Exact match to "Citizens are uniformly distributed on `[0,1]^k`" and Euclidean norm `‖x − y‖₂`.

### 3.2 `IsPosSemidefOnCube` and `AdmissiblePrimitives` (L763–775)
```lean
def IsPosSemidefOnCube (k : ℕ) (τ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → (Fin k → ℝ)), (∀ j, x j ∈ Cube k) →
    ∀ (a : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * τ (euclidDist (x i) (x j))  -- L763–765

structure AdmissiblePrimitives (μ v₀ : ℝ) (τ : ℝ → ℝ) : Prop where
  statusQuo_gt_mean : μ < v₀                                                   -- L768
  contDiff : ContDiffOn ℝ 2 τ (Set.Ici 0)                                      -- L769
  pos : ∀ d ≥ 0, 0 < τ d                                                       -- L770
  convex : ConvexOn ℝ (Set.Ici 0) τ                                            -- L771
  at_zero : τ 0 = 1                                                            -- L772
  deriv_neg : ∀ d ≥ 0, derivWithin τ (Set.Ici 0) d < 0                         -- L773
  tendsto_zero : Tendsto τ atTop (nhds 0)                                      -- L774
  valid_kernel : ∀ k : ℕ, IsPosSemidefOnCube k τ                               -- L775
```
- **Dimension-independence:** `τ : ℝ → ℝ` is fixed independently of `k`.
- **Smoothness and derivatives on `[0, ∞)`:** `ContDiffOn ℝ 2 τ (Set.Ici 0)` imposes C² regularity only on `[0, ∞)` (right-hand derivatives at `0`, no hidden condition on `(-∞, 0)`). Under `contDiff` and `convex`, `τ'` is continuous and nondecreasing on `[0, ∞)`, so `∀ d ≥ 0, derivWithin τ (Set.Ici 0) d < 0` matches "strictly negative finite derivative".
- **Kernel validity without over-strengthening:** `valid_kernel` only requires positive semidefiniteness on `Cube k = [0,1]^k`; extension to all of `ℝ^d` is *proved* in `psd_on_Rn` (L2732) via isometric cube embedding. The `k = 0` case holds automatically from `τ 0 = 1`, introducing no restriction beyond `∀ k ≥ 1`.
- **Verdict:** Exact match to `specs/253.md`.

### 3.3 `IsGaussianProcessOnCube` and `gaussianMeasure` (L263–267, L797–805)
```lean
noncomputable def gaussianMeasure (m v : ℝ) : Measure ℝ :=
  if 0 < v then
    volume.withDensity (fun t => ENNReal.ofReal (gaussianPDF m v t))
  else
    Measure.dirac m                                                            -- L263–267

structure IsGaussianProcessOnCube {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ) (μ : ℝ) (τ : ℝ → ℝ) (f : Ω → (Fin k → ℝ) → ℝ) : Prop where
  jointly_measurable : Measurable (Function.uncurry f)                         -- L799
  integrable_paths : ∀ ω, IntegrableOn (f ω) (Cube k) volume                   -- L800
  finite_dim_gaussian : ∀ (n : ℕ) (x : Fin n → (Fin k → ℝ)), (∀ j, x j ∈ Cube k) →
    ∀ (a : Fin n → ℝ),
      P.map (fun ω => ∑ j : Fin n, a j * f ω (x j)) =
        gaussianMeasure (μ * ∑ j : Fin n, a j)
          (∑ i : Fin n, ∑ j : Fin n, a i * a j * τ (euclidDist (x i) (x j)))   -- L801–805
```
- `finite_dim_gaussian` is the exact Cramér–Wold characterization of multivariate Gaussian finite-dimensional distributions with constant mean `μ` and covariance `τ(‖x_i − x_j‖₂)`. `gaussianMeasure` handles both `v > 0` (proven mean `m` and variance `v` in `gaussianMeasure_mean_and_var`, L467–548) and degenerate `v = 0` (`Measure.dirac m`).
- `jointly_measurable` is the standard measure-theoretic formalization of a measurable stochastic process, required for `statIntegral` measurability and Tonelli/Fubini; every admissible Gaussian process admits a continuous-path (hence jointly measurable, integrable) modification.
- **Verdict:** Faithful and non-vacuous.

### 3.4 `statIntegral` (L807–808)
```lean
noncomputable def statIntegral {Ω : Type*} (k : ℕ) (f : Ω → (Fin k → ℝ) → ℝ) (ω : Ω) : ℝ :=
  ∫ y in Cube k, f ω y                                                         -- L807–808
```
- Exact population integral `∫_{[0,1]^k} f(ω, y) dy` since `volume (Cube k) = 1` and `integrable_paths ω` holds for every `ω`.
- **Verdict:** Exact match.

### 3.5 `IsCondExpVersion` (L810–817)
```lean
def IsCondExpVersion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ) (f : Ω → (Fin k → ℝ) → ℝ) (E : Ω → ℝ) (m : Ω → (Fin k → ℝ) → ℝ) : Prop :=
  Measurable (Function.uncurry m) ∧
    ∀ x ∈ Cube k,
      StronglyMeasurable[MeasurableSpace.comap E inferInstance] (fun ω => m ω x) ∧
      Integrable (fun ω => m ω x) P ∧
      ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap E inferInstance] s →
        ∫ ω in s, m ω x ∂P = ∫ ω in s, f ω x ∂P                                -- L810–817
```
- Captures the exact Kolmogorov conditional expectation `E[f(x) | E]` for every `x ∈ Cube k` with respect to `σ(E) = MeasurableSpace.comap E inferInstance` (and `σ(x₀, f(x₀)) = σ(f(x₀))` for a citizen `x₀` chosen in advance).
- Version invariance is proved in `passageProb_congr_condExp` (L2235–2308), and canonical jointly measurable versions are explicitly constructed and verified inside `passageProb_stat_eq` (L2312–2394) and `passageProb_anec_eq` (L2396–2531).
- **Verdict:** Exact match.

### 3.6 `passageProb` (L819–821)
```lean
noncomputable def passageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ) (v₀ q : ℝ) (m : Ω → (Fin k → ℝ) → ℝ) : ℝ :=
  (P {ω : Ω | ENNReal.ofReal q ≤ volume {x ∈ Cube k | v₀ ≤ m ω x}}).toReal     -- L819–821
```
- Weak inequalities for both voting (`v₀ ≤ m ω x`, "at least `v₀`") and passage (`q ≤ approving mass`, "at least `q`"), with ex ante probability `P(pass).toReal ∈ [0, 1]`.
- **Verdict:** Exact match.

### 3.7 Main Theorems: `FE253.fe253_q_eq_one` (L9074–9085) and `FE253.fe253_main` (L9091–9107)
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
      passageProb P k v₀ 1 m_stat                                              -- L9074–9085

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
          passageProb P k v₀ q m_stat                                          -- L9091–9107
```
- **Quantifier order:** `k₀ ≥ 1` depends only on `(μ, v₀, τ, q)` — chosen *before* `k` and universally over all probability spaces `(Ω, P)` (universe-polymorphic), Gaussian processes `f`, and jointly measurable conditional expectation versions `m_stat` and `m_anec`.
- **No hidden assumptions:** Neither unique crossover nor an assumed optimal anecdote location is presupposed (center optimality is proved in `anec_prob_le_center`, L2716–2728; Schoenberg's representation is proved in `schoenberg_representation`, L4335–4340).
- **Well-defined `sSup`:** In `passageProb_dom_of_spectral_dom` (L9042–9070), the image is nonempty (`cubeCenter k ∈ Cube k`) and bounded above by `1 - stdNormalCDF ((v₀ - μ) / τ (anecRadius k (cubeCenter k) q))`, so `sSup` on `ℝ` is the true supremum.
- **Proof optimizations verified:**
  - **Analytic 4-piece `spectral_U1` (L6237–6396):** Replaces heavy rational-series certificates with an analytic small-`s` Taylor bound on `(0, 7/5]`, just three compact mid-interval certificates (`[7/5, 33/20]`, `[33/20, 2]`, `[2, 3]`) via `spectral_U1_mid`, and an analytic large-`s` tail on `[3, ∞)`.
  - **Chebyshev + Efron–Stein Poincaré quantile continuity (Section 7, L7295–7859):** Uses `anecRadius_sq_chebyshev` (L7322–7401) for `|r_k^2 - k/12| ≤ K_q √k` and a direct self-contained `efron_stein_cube` Poincaré inequality (L7444–7588) + 1D ramp variance bound `ramp_1d_diff_sq_le` (L7590–7700) to prove `anecRadius_tilde_sq_sub_le` (L7702–7859), eliminating the heavier Brunn–Minkowski / Prékopa–Leindler machinery and cleanly cutting memory usage well below the 3500 MB verifier cap.
  - **Analytical core theorems:** `stat_strictly_dominates_q_one` (L6607–6610) and `stat_strictly_dominates_q_lt_one` (L8872–9038) remain completely self-contained and match `fe253_q_eq_one` and `fe253_main`.
- **Verdict:** Exact match to `specs/253.md`.
