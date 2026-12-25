# FE206 Lean Fidelity & Scope Review

**Problem:** FE-206 · Efficient on-the-fly sampling of optimal persuasion  
**Target File:** [Solution.lean](../lean/Solution.lean) (5,870 lines)  
**Official Specification:** 206.md  
**Research Writeup:** research.md  
**Replay Receipts:** [replay.json](../lean/replay.json), [replay2.json](../lean/replay2.json)

## Verdict: `ACCEPT`

`Solution.lean` is a complete, faithful, escape-hatch-free Lean 4 formalization of the disproof of FE-206 in specs/206.md. Every model definition, obedience/optimality condition, binary encoding-size bound, parsimonious reduction, and optimal-face separation theorem matches `specs/206.md` and `research.md` with zero spec weakening, zero vacuous hypotheses, and zero hidden restrictions. Independent compilation and Lean kernel replay succeed cleanly (`replay2.json`), matching `replay.json` byte-for-byte on both `source_sha256` and `olean_sha256`, with all six headline theorems depending exclusively on the three standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 1. Independent Kernel Replay & Axiom Audit

Command executed verbatim:
```bash
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE206/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE206/replay2.json
```

| Field | `replay.json` (First Replay) | `replay2.json` (Independent Second Replay) | Match |
| --- | --- | --- | --- |
| Exit code | `0` | `0` | Yes |
| Lean version | `4.36.0` | `4.36.0` | Yes |
| `source_sha256` | `5ef29c1bb14fb4111c8cff7caa838cf9cc0c9766854ea7fe52253452e53c26a6` | `5ef29c1bb14fb4111c8cff7caa838cf9cc0c9766854ea7fe52253452e53c26a6` | Exact match |
| `olean_sha256` | `0c84f8f330b8e0f0efd05636235dd31dd80403934461a25409248cf1979a45ce` | `0c84f8f330b8e0f0efd05636235dd31dd80403934461a25409248cf1979a45ce` | Exact match |
| `compile_seconds` | `67.99s` | `70.5s` | — |
| `replay_passed` | `true` | `true` | Yes |
| `replay_seconds` | `9.34s` | `10.28s` | — |

Confirmed `#print axioms` output (L5863–5868):
- `FE206.fe206_disproof`: `[propext, Classical.choice, Quot.sound]`
- `FE206.fe206_exact_sampler_decides_3sat_threshold`: `[propext, Classical.choice, Quot.sound]`
- `FE206.theorem1_exact_separation`: `[propext, Classical.choice, Quot.sound]`
- `FE206.theorem2_tv_separation`: `[propext, Classical.choice, Quot.sound]`
- `FE206.theorem3_bicriteria_separation`: `[propext, Classical.choice, Quot.sound]`
- `FE206.lemma5_parsimonious_3sat_to_subsetSum`: `[propext, Classical.choice, Quot.sound]`

---

## 2. Static Escape-Hatch Audit

Scanned all 5,870 lines of [Solution.lean](../lean/Solution.lean):
- **Escape hatches:** **0 found.** Confirmed zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `meta`, `macro`, `syntax`, `elab`, `notation`, `set_option`, `lcProof`, `sorryAx`, `trustCompiler`, or `ofReduceBool`.
- **Imports (L1–10):** Only standard Mathlib modules (`LocallyConvex.Separation`, `Normed.Module.Convex`, `Fintype.BigOperators`, `Algebra.BigOperators.Field`, and standard tactics).
- **Instances:** Only 6 sound, non-overlapping instances (`instNeZeroNumActions` L39, `instNeZeroNumTypes` L42, `instDecidablePredIsNon2` L2147, `instDecidablePredIsBoolV` L2154, `instDecidableSatClause` L5122, `instDecidableSatCNF` L5130); zero `local instance` overrides.
- **Decidability (`decide`):** All 18 uses of `decide` are pure kernel-checked decidable propositions over finite types (`Fin 5` / `Bool` / `ℕ`), with zero compiler-trust axioms.
- **Non-blocking linter notes:** Lean emitted minor cosmetic linter warnings during compilation (unused variable `hK2` at L2614, redundant `try`/simp arguments at L2663–2700, L3045, L3097, L3262–3292, L5384, L5459, and `simpa` replaceable by `simp` at L5697). None affect soundness, theorem statements, or kernel replay.

---

## 3. Line-by-Line Mathematical Fidelity Audit Against `specs/206.md`

### 3.1 Core Persuasion Model & Encoding Size (Lines 28–321)

Specification: *"Single Bayesian receiver choosing one of n actions. Inputs are explicit finite rational marginals and the realized type of each action, with sender and receiver payoffs encoded by types. ... Runtime is polynomial in the encoded input size. ... The sender observes all types and recommends an action. For each recommendation of positive probability, following it must maximize the receiver’s conditional expected payoff. Maximize ex ante expected sender payoff among such policies."*

| Definition | Lines | Audit Result |
| --- | --- | --- |
| `PersuasionInstance` | L28–37 | Explicit finite actions `numActions > 0`, finite nonempty per-action type spaces `numTypes i > 0`, strictly positive rational marginals `marginal i t > 0` summing to `1`, and rational type-encoded payoffs `receiverPayoff i t`, `senderPayoff i t : ℚ`. Strict positivity of marginals is standard for explicit support and strengthens a disproof/hardness result by avoiding degenerate zero-probability types. |
| `Profile`, `priorProbQ`, `priorProb` | L46–79 | Product state space `∀ i, Fin (I.numTypes i)` with independent product prior `∏ i, I.marginal i (θ i)`, proved strictly positive (`priorProb_pos`, L61) and summing to `1` (`sum_priorProb`, L76). Exact match. |
| `IsNormalized` | L82–84 | Receiver and sender payoffs in `[0, 1] ∩ ℚ`. Proving hardness on `[0, 1]`-normalized instances with `≤ 5` types per action strengthens the disproof. |
| `natBitLen`, `intBitLen`, `ratBitLen`, `encodingSize` | L87–100 | `natBitLen n := Nat.log2 n + 1` (exact binary bit-length, `1` for `0` and `⌊log₂ n⌋ + 1` for `n ≥ 1`), `intBitLen z := natBitLen z.natAbs + 1`, `ratBitLen q := intBitLen q.num + natBitLen q.den` (reduced `ℚ` numerator + denominator), and `encodingSize I := ∑ i, ∑ t, (ratBitLen (marginal i t) + ratBitLen (receiverPayoff i t) + ratBitLen (senderPayoff i t))`. Exact standard binary encoding size (any `O(k)` header bits for `numActions`/`numTypes` are strictly dominated by `encodingSize I`). |
| `Policy`, `IsValidPolicy` | L104–116 | Randomized direct recommendation map `φ : Fin I.numActions → Profile I → ℝ` with `φ i θ ≥ 0` and `∑ i, φ i θ = 1` at every realized profile `θ`. Exact match. |
| `actionProb`, `condReceiverPayoff`, `IsPersuasive`, `isPersuasive_iff_linear` | L119–180 | `IsPersuasive φ` requires `I.IsValidPolicy φ` and, for every `i` with `0 < I.actionProb φ i` (`∑ θ, p(θ) φ i θ > 0`), `I.condReceiverPayoff φ i j ≤ I.condReceiverPayoff φ i i` for all `j` — literally verbatim to `specs/206.md`. `isPersuasive_iff_linear` proves exact equivalence with the $n(n-1)$ linear IC inequalities, including the zero-probability recommendation case. |
| `senderUtility`, `OPT`, `IsOptimal`, `exists_isOptimal`, `isOptimal_iff` | L183–284 | `senderUtility φ = ∑ θ, p(θ) ∑ i, φ i θ * s_i(θ_i)`, `OPT = sSup {v | ∃ φ, IsPersuasive φ ∧ senderUtility φ = v}`, `IsOptimal φ ↔ IsPersuasive φ ∧ senderUtility φ = OPT`. Compactness + nonemptiness (`exists_persuasive` via full-information receiver best response, L195–214) unconditionally prove `exists_isOptimal` (L231–274) and equivalence with pairwise dominance (`isOptimal_iff`, L276–284). |
| `tvDist`, `priorAvgTV`, `IsApproxPersuasive`, `IsApproxOptimal` | L287–321 | Standard total variation distance `(1/2) ∑_i |p i - q i|`, prior-average TV distance `∑_θ p(θ) d_TV(φ(·\|θ), ψ(·\|θ))`, ex ante `γ`-approximate persuasiveness, and `η`-approximate optimality, matching `research.md` Theorems 2–3 verbatim. |

### 3.2 LP Reduction, Strong Duality & Affine Invariance (Lines 345–1077)

- **`reduction_opt_eq` (L417–556):** Proves exact equality `I.OPT = I.OPT_red` and optimality of `φ 0` for `(R-LP)` whenever `2 ≤ I.numActions`, `s_0 > 0`, and `s_j = 0` for `j ≠ 0`, by explicitly constructing the persuasive $n$-action completion `φt`.
- **`strong_duality_of_slater` (L560–841):** Proves strong duality `∃ lam ≥ 0, I.dualObj lam = I.OPT_red` directly from first principles via Mathlib's `geometric_hahn_banach_compact_closed` and compact dual-box extraction from Slater slacks — zero unproved LP duality assumptions.
- **`complementary_slackness` (L844–910):** Proves exact primal/dual complementary slackness at every profile `θ` using `I.priorProb_pos θ`.
- **`affineNormalize` & `affineNormalize_invariance` (L915–1077):** Proves that shifting/scaling receiver payoffs by `(r + shift) / D_r` (`D_r > 0`) and scaling sender payoffs by `s / D_s` (`D_s > 0`) preserves `IsPersuasive` and `IsOptimal` identically, and scales `OPT`, `virtualValue`, and `dualObj` by `1 / D_s`.

### 3.3 Explicit Reduction Construction & Separation Theorems (Lines 1079–5087)

- **`unnormInstance` (L1200–1245), `reduceInstance` (L1248–1250), `thetaStar` (L1302–1303):**
  - `numActions = k + 2`; `numTypes i = 5` for `i ≤ k` and `1` for `i = k + 1` (all `≤ 5`).
  - `thetaStar a T K := (profileEquiv a T K).symm (4, fun _ => 1)` (`θ* = (probe, -1, ..., -1, 0)`), with `1 / 16 ≤ I.priorProb (thetaStar a T K)` proved in `priorProb_thetaStar_ge` (L1498–1524) via Bernoulli's inequality on $(1 - \frac{1}{2k})^k \ge \frac{1}{2}$.
  - `reduceInstance_isNormalized` (L1586–1672) certifies all payoffs lie in `[0, 1] ∩ ℚ`.
  - `reduceInstance_encodingSize_bound` (L2031–2058) proves the explicit polynomial bit-size bound `encodingSize ≤ 15 * (k + 2) * (4 * k * natBitLen (8 * k) + 14 * natBitLen A + 160)` via a universal denominator bound `univDen k A`.
- **Lemmas 2–4 (`dual_apriori_bounds` L2808, `dual_pinning` L3786, `phase_transition_yes` L4269, `phase_transition_no` L4540):**
  - Every intermediate constant, slack bound, pinning bound (`|λ*_j - a_j| ≤ 21 a_j / (100000 A^2)`), and phase transition (`λ*_{k+1} = 0` on YES vs. `λ*_{k+1} > 1 / (500 A)` on NO) matches `research.md` Sections 4.3–4.5 verbatim.
- **Theorems 1–3 (`theorem1_exact_separation` L4814, `theorem2_tv_separation` L4845, `theorem3_bicriteria_separation` L4887):**
  - Exact optimal-face pinning (`φ 0 θ* = 1` on YES, `0` on NO for every `I.IsOptimal φ`), prior-average TV separation (`1/2 ± 16δ` for TV distance `≤ 1/32 - δ`), and bicriteria separation (`≥ 3/4` vs. `≤ 1/4` for `η + 2104 k A γ ≤ tau k A`, where `tau k A = 1 / (64 * 10^16 * k^2 * A^5 * (8k)^k)` has `log₂(1/tau) = O(k log k + log A) = poly(|I|)`).

### 3.4 `Strict3CNF`, Parsimonious Reduction & Headline Theorems (Lines 5089–5868)

- **`Strict3CNF` (L5091–5136) and `#3SAT` / `PP`-completeness check:**
  - `StrictClause v` requires 3 literals over 3 pairwise distinct variables (`h12`, `h13`, `h23`), and `satCount φ` counts satisfying assignments `α : Fin v → Bool`.
  - **Standardness & completeness verification:** `Strict3CNF` imposes **no** complexity-theoretic weakening. Any standard 3-CNF formula $\phi_0$ reduces in deterministic polynomial time to a `Strict3CNF` formula $\phi$ with $\#\mathrm{SAT}(\phi) = 2^p \#\mathrm{SAT}(\phi_0)$ (dropping tautological clauses, deduplicating repeated literals, padding each 2-clause with 1 fresh variable into 2 strict 3-clauses, and padding each 1-clause with 2 fresh variables into 4 strict 3-clauses; see `research.md` Lemma 5(2)). Thus `Strict3CNF` preserves `NP`-completeness (`K = 1`), `PP`-completeness (`MAJ-3SAT` / general counting thresholds `1 ≤ K ≤ 2^v`), and `#P`-completeness (`#3SAT`).
  - `lemma5_parsimonious_3sat_to_subsetSum` (L5500–5666) proves the exact base-10 carry-free bijection `subsetSumCount (threeSatWeights φ) (threeSatTarget v c) = satCount φ`, along with `totalWeight ≤ 10^(v + c)`, strict weight positivity, and `threeSatTarget_le_totalWeight` (L5669–5720).
- **`fe206_disproof` (L5749–5815):**
  - **Quantifier order & non-vacuity:** Takes arbitrary `hv : 1 ≤ v`, `hc : 1 ≤ c`, `φ : Strict3CNF v c`, `hK1 : 1 ≤ K`, `hK2 : K ≤ 2 ^ v`. `I := reduce3SAT φ K` and `θstar := thetaStar3SAT φ K` are explicit constructive definitions (independent of any policy). Explicitly certifies:
    1. `[0, 1]`-normalization, `numActions = 2v + 2c + 2`, `∀ i, numTypes i ≤ 5`, `A ≤ 10^(v + c)`, and polynomial binary `encodingSize ≤ 15 * (k + 2) * (4 * k * natBitLen (8 * k) + 56 * (v + c) + 188)`;
    2. Constant probe probability `1 / 16 ≤ I.priorProb θstar` and explicit non-vacuity `∃ ψ : Policy I, I.IsOptimal ψ`;
    3. Exact optimal-face pinning for **every** `ψ` satisfying `I.IsOptimal ψ` (`K ≤ satCount φ → ψ 0 θstar = 1`, `satCount φ < K → ψ 0 θstar = 0`);
    4. Prior-average TV-close separation (Theorem 2);
    5. Weakly-polynomial bicriteria separation (Theorem 3).
- **`fe206_exact_sampler_decides_3sat_threshold` (L5827–5861):**
  - Models any finite-precision randomized on-the-fly sampler `(Ω : Type*) [Fintype Ω]` with discrete probability weights `(w : Ω → ℝ, hw_nn, hw_sum)` and action map `sampler : Ω → Profile I → Fin I.numActions` whose induced distribution across all profiles `fun i θ => ∑ ω, if sampler ω θ = i then w ω else 0` implements a single exact optimal persuasive policy (`I.IsOptimal`). This faithfully captures `specs/206.md`'s randomized implementation convention (both single-stage coin flips and two-stage randomized preprocessing).
  - Proves that on **every** positive-probability random tape `ω₀` (`0 < w ω₀`, e.g., the all-zeros tape), `sampler ω₀ (thetaStar3SAT φ K) = 0 ↔ K ≤ satCount φ`.
- **Scope boundary (standard & transparent):** As documented in `research.md` Section 6, Lean formalizes the complete mathematical reduction, encoding-size bound, optimal-face pinning, TV/bicriteria separations, and exact single-tape sampler decision equivalence; the final complexity-class separation consequence (ruling out poly-time Turing-machine samplers under `P ≠ PP`, `FP ≠ #P`, `PP ⊈ BPP`) follows immediately from `fe206_exact_sampler_decides_3sat_threshold` and `fe206_disproof`.

---

## 4. Issues Found

**None.** No soundness flaws, specification mismatches, axiom leaks, vacuous hypotheses, or hidden restrictions were found. Verdict: **`ACCEPT`**.
