# Independent Lean Fidelity & Scope Review — FE255 (*Fair persuasion with correlated signals*)

## Verdict

**`ACCEPT`**

`Solution.lean` faithfully formalizes every mathematical definition, quantifier, and edge case of specs/255.md, passes a fresh independent Lean 4.36.0 compile + kernel replay with zero `sorry` and only the three standard axioms `[propext, Classical.choice, Quot.sound]`, and proves the exact disproof of FE-255 under both the general σ-algebra policy model (`FE255.fe255_disproof`) and the literal Markov-kernel model (`FE255.fe255_disproof_kernels`).

---

## Independent Kernel Replay Receipt

- **Command:** `python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE255/Solution.lean --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE255/replay2.json`
- **Receipt:** [replay2.json](../lean/replay2.json)
- **Result:** `PASS` (`replay_passed: true`, Lean `4.36.0`, compile `19.89s`, replay `5.73s`)
- **Hashes:** `source_sha256 = 398181bee04a9c91439335e162f919a7f019840e622618e39341a4966e209724`, `olean_sha256 = 88c42fb35b8894919a05f92e9dbae49958a507d4a174d3cd323984d31c12fb2f`
- **Axioms:**
  - `FE255.fe255_disproof`: `[propext, Classical.choice, Quot.sound]`
  - `FE255.fe255_disproof_kernels`: `[propext, Classical.choice, Quot.sound]`
- **Integrity check:** Zero `sorry`, `admit`, custom `axiom`, `opaque`, or `unsafe` declarations anywhere in [Solution.lean](../lean/Solution.lean).

---

## Line-by-Line Statement Fidelity Audit

| Symbol | Location in [Solution.lean](../lean/Solution.lean) | Fidelity against specs/255.md |
| --- | --- | --- |
| `SubmodularFn` | [L27–32](../lean/Solution.lean) | **Exact.** Finite real-valued `f : Finset (Fin n) → ℝ` with `f ∅ = 0`, nonnegativity, monotonicity, and submodularity `f (A ∪ B) + f (A ∩ B) ≤ f A + f B`. Ground set `Fin n` (with `0 < n` in `Instance`) matches `E = {1, …, n}`. |
| `Polymatroid` | [L35–36](../lean/Solution.lean) | **Exact.** `{x | (∀ i, 0 ≤ x i) ∧ ∀ S, ∑ i ∈ S, x i ≤ F.f S}`. |
| `IsPolymatroidMax` | [L39–40](../lean/Solution.lean) | **Exact.** `x ∈ Polymatroid F` and `∑ i, w i * y i ≤ ∑ i, w i * x i` for all `y ∈ Polymatroid F`. |
| `L_k` | [L43–46](../lean/Solution.lean) | **Exact.** Minimum of `∑ i ∈ S, U i` over all `k`-element subsets `S ⊆ Fin n` (`Finset.powersetCard k univ`), which equals the sum of the `k` smallest coordinates of `U` for all `0 ≤ k ≤ n`. |
| `Instance` & `priorLaw` | [L308–325](../lean/Solution.lean) | **Exact.** Requires `0 < n`, `F : SubmodularFn n`, finite `V : ℝ` with `1 < V`, Borel probability marginals `marginal i` supported a.s. on `[1, V]`, and independent product prior `Measure.pi I.marginal`. The counterexample `starInstance` ([L831–839](../lean/Solution.lean)) uses `n = 2M + 1 ≥ 5`, `V = 1 + 3ε/2 ∈ (1, 5/2]`, independent two-point laws on `{1, V}` for `Q` and point mass `1 + 3ε/4 ∈ (1, V)` for `G`, all valid under `specs/255.md`. |
| `approxK` | [L328–329](../lean/Solution.lean) | **Exact.** `max 1 ⌈Real.log V / Real.log (1 + ε)⌉₊`. Since `V > 1` and `ε > 0`, `Real.log V / Real.log (1 + ε) > 0`, so `Nat.ceil` matches `⌈log(V)/log(1+ε)⌉` (base-invariant). |
| `approxMu` | [L332–333](../lean/Solution.lean) | **Exact (all boundaries checked).** `(1 + ε) ^ (min (approxK V ε - 1) ⌊Real.log μ / Real.log (1 + ε)⌋₊)`. For `1 < V`, `0 < ε ≤ 1`, and `K = ⌈log V / log(1 + ε)⌉ ≥ 1`, the interior powers of `1 + ε` in `(1, V)` are `(1 + ε)^1, …, (1 + ε)^{K-1}` (even when `V = (1 + ε)^K`). Left-closed intervals `[(1+ε)^j, (1+ε)^{j+1})` (`0 ≤ j ≤ K-2`) map to `(1+ε)^j`, and the final interval `[(1+ε)^{K-1}, V]` maps to `(1+ε)^{K-1}` including at `μ = V = (1+ε)^K` thanks to `min (K - 1) ·`. On `starInstance`, `K = 2` ([L842–860](../lean/Solution.lean)) and `approxMu` reduces to `if 1 + ε ≤ μ then 1 + ε else 1` ([L863–882](../lean/Solution.lean)). |
| `JointPolicy`, `postMean`, `utility` | [L338–362](../lean/Solution.lean) | **Exact & junk-free.** Arbitrary probability space `(Ω, mΩ, μ)` carrying measurable `v` with law `I.priorLaw`, signal sub-σ-algebra `mS ≤ mΩ` (subsuming arbitrary joint kernels and public randomization), and measurable a.s.-feasible `x`. Because `μ` is a probability measure (`μ.trim hmS` is finite, hence `SigmaFinite`) and `v_i ∈ [1, V]`, `v_i * x_i ∈ [0, V · F.f univ]` a.s. (`integrable_v`, `integrable_vx`, [L463–486](../lean/Solution.lean)), neither Mathlib's `condExp` (`postMean`) nor Bochner integration (`utility`) can ever hit junk `0` branches. |
| `ExactPolicy` | [L366–373](../lean/Solution.lean) | **Exact.** Adds `hx_no_peek : E[v_i \| mS ⊔ σ(x)] =ᵐ E[v_i \| mS]` and a.s. exact maximality `IsPolymatroidMax I.F (postMean · ω) (x ω)`. Verified two-sided equivalence: (i) any measurable signal kernel + public randomization + conditionally independent tie-breaking satisfies `hx_no_peek`; (ii) conversely, `hx_no_peek` does **not** inflate `B_k`, since replacing `x` by `x' = E[x \| mS]` preserves feasibility, exact optimality (by convexity of the argmax face), and every utility `E[v_i x_i] = E[μ_i x_i] = E[μ_i x'_i] = E[v_i x'_i]`, and standard-Borel disintegration of `(v, (μ, x'))` on `ℝ^n × (ℝ^n × ℝ^n)` realizes `(v, (μ, x'))` via a literal Markov kernel `(κ, τ)`. |
| `ApproxPolicy` | [L376–380](../lean/Solution.lean) | **Exact (strictly stronger in disproof polarity).** Enforces a.s. maximality under `approxMu I.V ε (postMean i ω)` and deliberately omits `hx_no_peek`. Because `ApproxPolicy` appears in negative position (`¬ ∃ C, ∀ I ε, ∃ σ : ApproxPolicy, …`), permitting even `v`-dependent tie-breaking among approximate maximizers only strengthens the impossibility theorem. |
| `KernelApproxPolicy` & `toApproxPolicy` | [L403–445](../lean/Solution.lean) | **Exact.** Directly models arbitrary measurable signal space `(S, mS)`, Markov signal kernel `κ : Kernel (Fin n → ℝ) S` (no per-agent factorization; arbitrary public randomization `(R, P_R)` is absorbed into `S × R`), and randomized measurable tie-breaking kernel `τ : Kernel S (Fin n → ℝ)`, forming `Q = (I.priorLaw ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)` with signal σ-algebra `comap (ω ↦ ω.1.2) mS`. `compProd_compProd_map_fst_fst` ([L386–399](../lean/Solution.lean)) verifies preservation of `I.priorLaw`, and `toApproxPolicy` faithfully preserves `U_i = E_Q[v_i x_i]`. |
| `B_k` | [L383–384](../lean/Solution.lean) | **Exact & junk-free.** `sSup {r | ∃ π : ExactPolicy I, r = L_k π.utility k}`. Bounded above by `k * V * F.f univ` (`exactPolicy_L_k_bddAbove`, [L488–512](../lean/Solution.lean)) and nonempty (witnessed on `starInstance` by `starWitnessPolicy`, [L1869–1905](../lean/Solution.lean)). Crucially, `starWitnessPolicy` uses a deterministic 1-bit measurable signal `sigFn : (Fin n → ℝ) → Bool` and deterministic allocation `witnessAlloc` on `Bool`, so the lower bound `star_B_lower_bound` ([L1908–2008](../lean/Solution.lean)) holds even under the narrowest deterministic-kernel exact benchmark. |
| `FE255.fe255_disproof` | [L2720–2753](../lean/Solution.lean) | **Exact.** Negates `∃ C ≥ 1, ∀ n (I : Instance n) ε ∈ (0, 1], ∃ σ : ApproxPolicy I ε, ∀ k ∈ {1, …, n}, B_k I k / (C * approxK I.V ε) ≤ L_k U(σ) k`. Quantifier order properly captures simultaneous approximation across all `k = 1, …, n`; `C * K ≥ 1 > 0` avoids division by zero; `B_k I (t.val + 1) > 0` is explicitly proved; and `star_ratio_bound` ([L2654–2716](../lean/Solution.lean)) establishes the `46 / (7M)` upper bound for every `ε ∈ (0, 1]` and every `M ≥ 2` (matching review.md). |
| `FE255.fe255_disproof_kernels` | [L2756–2766](../lean/Solution.lean) | **Exact.** Restates the full disproof directly over `KernelApproxPolicy I ε` via `KernelApproxPolicy.toApproxPolicy`. |

---

## Adversarial Scope Checks (No Blocking Issues Found)

1. **No vacuous quantifiers or degenerate instances:** Every hypothesis of `Instance` (`0 < n`, `1 < V`, Borel probability marginals supported on `[1, V]`, finite nonnegative monotone submodular `F` with `F.f ∅ = 0`) is inhabited by `starInstance M hM ε hε0 hε1` for all `M ≥ 2`, `ε ∈ (0, 1]`. All index conversions (`t : Fin M` → `k = t.val + 1 ∈ [1, M] ⊆ [1, 2M + 1]`, `(targPrefix M t).card = t.val + 1`) are verified free of off-by-one errors.
2. **No hidden restrictions on signal kernels, public randomization, or tie-breaking:** Neither `ApproxPolicy` nor `KernelApproxPolicy` assumes finite/countable signals, standard Borel signal spaces, per-agent factorization, or deterministic tie-breaking. `ApproxPolicy` uses an arbitrary probability space extension `(Ω, mΩ, μ)` with an arbitrary sub-σ-algebra `mS ≤ mΩ` and arbitrary a.s.-optimal `x`. `KernelApproxPolicy` allows arbitrary measurable `(S, mS)`, arbitrary Markov kernel `κ` conditional on the full vector `v`, and arbitrary Markov tie-breaking kernel `τ` conditional on `s` (absorbing any public randomization `R` into `S × R`).
3. **Minor non-blocking formalization notes:**
   - `B_k` inside `fe255_disproof_kernels` uses `ExactPolicy` rather than a separate `KernelExactPolicy` record. As verified above, the two suprema are mathematically identical for every `I : Instance n` (via disintegration on `ℝ^n × ℝ^n`), and the witness `starWitnessPolicy` establishing `star_B_lower_bound` is itself a deterministic 1-bit `Bool`-valued measurable signal with deterministic tie-breaking, so there is zero benchmark inflation.
   - `Ω : Type` and `S : Type` live in `Type 0` (standard for Mathlib/ZFC probability spaces and required for `B_k : ℝ` via `sSup` without universe-polymorphism lifting); the proof of `star_ratio_bound` is completely universe-agnostic.
