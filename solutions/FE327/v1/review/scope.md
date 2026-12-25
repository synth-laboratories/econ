# Independent Lean 4.36.0 Fidelity & Scope Review · FE-327

- **Target:** [Solution.lean](../lean/Solution.lean) (6,216 lines)
- **Reference Specification & Proofs:** specs/327.md, research.md, review.md
- **Verification Receipts:** [replay.json](../lean/replay.json), [replay2.json](../lean/replay2.json)
- **Verdict:** **`ACCEPT`**

---

## 1. Second Independent Kernel Replay (`replay2.json`)

Executed standalone Lean 4.36.0 compilation and `leanchecker` kernel replay locally on this Mac:

```bash
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE327/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE327/replay2.json
```

| Check | `replay.json` | `replay2.json` | Match |
| --- | --- | --- | --- |
| Exit code | `0` | `0` | PASS |
| `replay_passed` | `true` | `true` | PASS |
| `lean_version` | `4.36.0` | `4.36.0` | PASS |
| `source_sha256` | `5dc143cf7164cd221b014ff820f12fae34493aba0201aa603d12aa37cc69854e` | `5dc143cf7164cd221b014ff820f12fae34493aba0201aa603d12aa37cc69854e` | **Byte-identical** |
| `olean_sha256` | `6ff48461f534781051a322b04e008c90cfe7471394fdeacf3a09e4a43b9c94b6` | `6ff48461f534781051a322b04e008c90cfe7471394fdeacf3a09e4a43b9c94b6` | **Byte-identical** |
| `compile_seconds` | `51.71` | `53.85` | — |
| `replay_seconds` | `8.76` | `14.58` | — |

---

## 2. Independent Axiom & Zero-Cheat Audit

1. **Banned token scan** across all 6,216 lines of [Solution.lean](../lean/Solution.lean):
   - `sorry`: **0**
   - `admit`: **0**
   - `axiom `: **0**
   - `unsafe`: **0**
   - `implemented_by`: **0**
   - `extern`: **0**
   - `native_decide`: **0**
   - `partial`: **0**
   - `opaque`: **0**
   - `macro` / `elab` / `run_cmd` / `run_tac` / `initialize`: **0**
   - `set_option`: only two benign directives (`set_option Elab.async false`, `set_option linter.all false` at lines 22–23).
2. **Independent import & axiom inspection:** Compiled `Solution.lean` into a temporary `.olean` and ran an external `Audit.lean` (`import Solution`) executing `#check` and `#print axioms` on all 9 top-level theorems. Every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms):
   - `FE327.three_message_reduction_k3` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.tightness_k3_four_states` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.k3Subproblems_card_le` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.lp_decoupling_iff_k3_exact` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.lp_decoupling_iff_k3` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.subsetSum_completeness` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.subsetSum_soundness_gap` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.fe327_k_ge_4_reduction` — `[propext, Classical.choice, Quot.sound]`
   - `FE327.message_lower_bound_k4` — `[propext, Classical.choice, Quot.sound]`

---

## 3. Line-by-Line Definition & Theorem Fidelity Audit

### 3.1. Core Game & Equilibrium Model ([Solution.lean#L50-L74](../lean/Solution.lean))

- **`CheapTalkGame n k`**: Fields `μ : Fin n → ℝ`, `uS uR : Fin n → Fin k → ℝ`, `μ_nonneg : ∀ ω, 0 ≤ μ ω`, `μ_sum : ∑ ω, μ ω = 1`.
- **`IsCheapTalkEq G σ x`**: Enforces exact stochasticity of sender (`σ_nonneg`, `σ_sum = 1`) and receiver (`x_nonneg`, `x_sum = 1`), exact Sender IC (`∀ ω m m', 0 < σ ω m → ∑ a, G.uS ω a * x m' a ≤ ∑ a, G.uS ω a * x m a`), and exact unnormalized Receiver Obedience (`∀ m a a', 0 < x m a → ∑ ω, G.μ ω * σ ω m * G.uR ω a' ≤ ∑ ω, G.μ ω * σ ω m * G.uR ω a`).
- **`senderPayoff G σ x`**: `∑ ω, ∑ m, G.μ ω * σ ω m * (∑ a, G.uS ω a * x m a)`, algebraically identical to `Σ_(ω, m, a) μ(ω) σ(m | ω) ρ(a | m) u_S(ω, a)` in specs/327.md.
- **Equivalence with explicit-posterior `(M, σ, ρ, β)` in `specs/327.md`:**
  - `CheapTalkGame` allows `0 ≤ μ ω` (strictly more general than `specs/327.md`'s full-support rational prior `μ ∈ ℚ_{>0}^n`, making universal statements like `three_message_reduction_k3` and `lp_decoupling_iff_k3` strictly stronger, while all concrete game constructions `tightnessGameK3`, `subsetSumGame`, `subsetSumGamePad`, `msgBoundGameK4` have strictly positive uniform rational priors).
  - `IsCheapTalkEq` omits explicit off-path posteriors `β(· | m)`. On every full-support instance (`μ ω > 0`), this is **exact-payoff equivalent** to `(M, σ, ρ, β)` in `specs/327.md`:
    1. Every `specs/327.md` equilibrium `(M, σ, ρ, β)` immediately satisfies `IsCheapTalkEq` (multiply receiver optimality by `P(m) = ∑_ω μ(ω) σ(m | ω) ≥ 0`).
    2. Conversely, given any `IsCheapTalkEq G σ x` over `Fin M` (`M ≥ 1`), picking any on-path message `m₀` (which exists since `∑_ω μ ω = 1`) and replacing `x m` with `x m₀` and `β m` with the Bayes posterior `β m₀` on off-path messages (`P(m) = 0`) preserves `M`, `σ`, all on-path lotteries, active-lottery cardinality, and `senderPayoff` verbatim while making `x'' m` receiver-optimal under `β m ∈ Δ(Ω)` for every `m ∈ Fin M` and only shrinking the sender's deviation set `{x m'}`.
    3. Moreover, in all three explicit equilibrium constructions (`tightness_k3_four_states` Part 1, `subsetSum_completeness`, `message_lower_bound_k4` Part 1), every message in `Fin M` is strictly on-path.

### 3.2. Theorem 1 — 3-Message Optimality & Tightness for `k = 3` ([Solution.lean#L2536-L2688](../lean/Solution.lean))

- **`three_message_reduction_k3`**: Quantifies universally over all `n`, all `M ≥ 1`, all `G : CheapTalkGame n 3`, and all `IsCheapTalkEq G σ x`, producing `(σ' : Fin n → Fin 3 → ℝ, x' : Fin 3 → Fin 3 → ℝ)` satisfying `IsCheapTalkEq G σ' x' ∧ senderPayoff G σ x ≤ senderPayoff G σ' x'`. No hidden assumptions or weakenings.
- **`tightness_k3_four_states`**: `tightnessGameK3` has `n = 4`, `k = 3`, uniform prior `1 / 4`, and exact integer payoff matrices `uS = [[10,0,0],[0,10,12],[0,0,10],[0,0,10]]`, `uR = [[10,0,0],[0,10,0],[1,0,0],[0,0,1]]` matching research.md §4.2 verbatim. Proves both:
  1. Existence of a `3`-message equilibrium achieving exact payoff `55 / 6`, and
  2. `senderPayoff tightnessGameK3 σ x ≤ 5` for every `M ≤ 2` and every `IsCheapTalkEq tightnessGameK3 σ x`.

### 3.3. Theorem 2 — Decoupled `(LP1, LP2)` Characterization & `O(n^3)` Bound for `k = 3` ([Solution.lean#L2692-L4573](../lean/Solution.lean))

- **Genuine LP decoupling:**
  - `LP1Feasible G A S q` ([Solution.lean#L3554-L3559](../lean/Solution.lean)) depends strictly on `q` (nonnegativity, mass conservation `∑ m, q m ω = G.μ ω`, support mask `m ∉ A ω → q m ω = 0`, receiver obedience cones `a ∈ S m → ∑ ω, q m ω * G.uR ω a' ≤ ∑ ω, q m ω * G.uR ω a`) — zero dependence on `x`, zero bilinear products.
  - `LP2Feasible G A S x` ([Solution.lean#L3563-L3571](../lean/Solution.lean)) and `lp2Obj G A x` ([Solution.lean#L3575-L3577](../lean/Solution.lean)) depend strictly on `x` (nonnegativity, simplex sum `= 1`, support mask `a ∉ S m → x m a = 0`, indifference equalities on `A ω`, IC inequalities against `m'`, linear objective evaluated at a fixed representative `m₀(ω) ∈ A ω`) — zero dependence on `q`, zero bilinear products.
- **Complete cyclic breakpoint partition coverage (`k3Partitions`):**
  - Uses exact algebraic counterclockwise ray ordering (`upper2`, `cross2`, `rayLT`, `sameRay2`, zero trigonometry) to construct `rayConfig G` with `D ≤ n` distinct nonzero rays.
  - When `D > 0`, `k3Partitions G` takes the union of `P1 = {assignR1 n}`, `P2` (all ordered cyclic breakpoint pairs `0 ≤ b₀ ≤ b₁ < 2D`), and `P3` (all ordered cyclic breakpoint triples `0 ≤ b₀ ≤ b₁ ≤ b₂ < 2D`). When `D = 0` (all states in `Ω₀`), it outputs `{ {0}, {0,1}, {0,1,2} }`.
  - Notably, because `P2` enumerates cyclic slot pairs directly (rather than L1 bisectors of `{±c_d}`), it completely avoids the `m_u = 2` edge-case bug noted in review.md for `verify.py`, covering collinear rays, antipodal rays (`m_u = 2`), empty interior arcs, and `Ω₀` uniformly.
- **Polynomial bound (`k3Subproblems_card_le`):**
  - Proves `(k3Partitions G).card * nonemptySupportTriples3.card ≤ (1 + (2 * n + 1) ^ 2 + (2 * n + 1) ^ 3) * 343` with `nonemptySupportTriples3.card = 343 = 7^3`. The `(2 * n + 1)` term handles `n = 0` without a side condition while preserving an honest `O(n^3)` bound.
- **Exact characterizations (`lp_decoupling_iff_k3_exact`, `lp_decoupling_iff_k3`):**
  - `lp_decoupling_iff_k3_exact` proves exact payoff equality `iff` for `3`-message equilibria.
  - `lp_decoupling_iff_k3` combines `three_message_reduction_k3` with `lp_decoupling_iff_k3_exact` to prove threshold achievability `V ≤ senderPayoff` across all finite `M ≥ 1` equilibria `iff` feasibility of some `(A, S) ∈ k3Partitions G × nonemptySupportTriples3` with `V ≤ lp2Obj G A x`.

### 3.4. Theorem 3 & Corollary 5 — `SubsetSum` Reduction for All `k ≥ 4` ([Solution.lean#L4577-L6004](../lean/Solution.lean))

- **`SubsetSumInstance` & `HasSubsetSum`**: Positive integer instances (`m ≥ 3`, `∀ i, 0 < a i`, `0 < T < ∑ i, a i`), `HasSubsetSum inst := ∃ S : Finset (Fin inst.m), ∑ i ∈ S, inst.a i = inst.T`. Exact textbook `Subset Sum` on non-trivial positive instances.
- **`subsetSumGame`, `subsetSumGamePad`, `ssUSInt`, `ssURInt`**:
  - State space `Fin (2 * m + 1)`, action space `Fin k` (`k ≥ 4`), exact uniform full-support prior `1 / (2 * m + 1)`.
  - Every entry of `uS` and `uR` is an exact integer (`ℤ` cast to `ℝ`), computed by scaling the exact base tables `ssUSBase` / `ssURBase` from research.md §4.4 by `ssWeight a T ω` (`1` on guards, `T` on `ρ₀`, `a_i` on `β_i`), and padding actions `act ≥ 4` with `uS = 0` and strictly receiver-dominated `uR = -101 * w_ω < 0 ≤ uR(ω, 0)`.
- **`subsetSum_completeness`**: For every `k ≥ 4`, if `HasSubsetSum inst`, constructs an `(|S| + 1)`-message equilibrium attaining exact payoff `(3 * T - A) / (2 * m + 1)`.
- **`subsetSum_soundness_gap`**: For every `k ≥ 4`, if `¬ HasSubsetSum inst`, then for EVERY `M ≥ 1` and EVERY finite-message equilibrium `(σ, x)`, `senderPayoff ≤ (3 * T - A - 1) / (2 * m + 1)` — exact `1 / (2 * m + 1)` soundness gap.
- **`fe327_k_ge_4_reduction`**: Exact `iff` characterization for all `k ≥ 4`: `HasSubsetSum inst ↔ ∃ M ≥ 1, ∃ eq, (3 * T - A) / (2 * m + 1) ≤ senderPayoff`.

### 3.5. Proposition 4 — Linear Message-Complexity Lower Bound for `k = 4` ([Solution.lean#L6008-L6204](../lean/Solution.lean))

- **`msgBoundGameK4 m`**: `subsetSumGameCore (fun _ => 1) m 4` — `(2m + 1)` states, `4` actions, uniform prior `1 / (2m + 1)`, exact integer utilities.
- **`message_lower_bound_k4`**: For every `m ≥ 3`, proves:
  1. Existence of an `(m + 1)`-message equilibrium achieving `2 * m / (2 * m + 1)`.
  2. For every `M ≥ 1` and every equilibrium `(σ, x)` achieving `≥ 2 * m / (2 * m + 1)`, both `m + 1 ≤ ((Finset.univ.filter (fun msg : Fin M => ∃ ω, 0 < σ ω msg)).image x).card` (at least `m + 1 = (n + 1) / 2` distinct active receiver action lotteries) and `m + 1 ≤ M`. Because the prior is uniform full-support, `∃ ω, 0 < σ ω msg` is exact on-path activity, preventing message-duplication loopholes.

### 3.6. Non-Vacuity & Scope Notes

- **Non-vacuity:** Independently verified inhabited witnesses for `SubsetSumInstance` (both YES `([2,4,6], 6)` and NO `([2,4,6], 5)`), strictly positive priors (`0 < G.μ ω`) for `tightnessGameK3`, `subsetSumGamePad`, and `msgBoundGameK4`, and explicit equilibrium existence proofs inside `tightness_k3_four_states`, `subsetSum_completeness`, and `message_lower_bound_k4`.
- **Scope transparency (non-blocking):** Consistent with standard Lean formalizations of algorithmic dichotomies, the file formalizes the full mathematical core (3-message reduction, tightness, `O(n^3)` decoupled `(LP1, LP2)` iff, exact Karp reduction with `1 / (2m + 1)` gap for all `k ≥ 4`, and `(n + 1) / 2` distinct active-lottery lower bound), while Turing-machine runtime of rational LP solvers and compactness attainment of `sSup` over all equilibria (both proved in `research.md` §4.2–4.3) are outside the formal theorem statements.

---

## 4. Final Verdict

**`ACCEPT`**

All 9 top-level theorems in [Solution.lean](../lean/Solution.lean) faithfully formalize the exact mathematical claims of FE-327 (specs/327.md, research.md) with zero weakenings, zero cheats, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, and a byte-identical second independent `leanchecker` kernel replay ([replay2.json](../lean/replay2.json)).
