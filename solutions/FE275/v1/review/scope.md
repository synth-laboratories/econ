# Independent Lean Fidelity & Scope Review — FE-275

**Verdict:** **`ACCEPT`**

**Problem:** FE-275 — *Which memory rules sustain cooperation under implementation errors?*  
**Audited files:**
- Specification: `/Users/joshuapurtell/GitHub/FrontierEcon/specs/275.md`
- Lean formalization: `/Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE275/Solution.lean` (1,092 lines)
- Prior mathematical review: `/Users/joshuapurtell/GitHub/FrontierEcon/jobs/next-5-c/work/FE275/review.md`
- Independent replay receipt: `/Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE275/replay2.json`

---

## 1. Second Independent Kernel Replay

Executed:
```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE275/Solution.lean \
  --replay \
  --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE275/replay2.json
```

- **Status:** `PASS` (`replay_passed: true`, Lean `4.36.0`, compile `4.63s`, kernel replay `2.24s`).
- **Hashes:** `source_sha256 = 80dbdddf4ce59e143b3978f673a4370ec465c0502e6277c1f1cc89c9ee7519f2`, `olean_sha256 = 76a3c65eaa9e097475febe0d7ef3d79c41247a1e0cea67a060395cd976c740`.
- **Sorry / unsafe / custom axioms:** Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` declarations anywhere in `Solution.lean`.
- **Axioms verified by kernel:**
  - `FE275.fe275_disproof`: `[propext, Classical.choice, Quot.sound]`
  - `FE275.pCounter_counterexample`: `[propext, Classical.choice, Quot.sound]`

---

## 2. Line-by-Line Statement Fidelity Audit against `specs/275.md`

| Construct (`Solution.lean`) | Spec requirement (`specs/275.md`) | Audit result |
| --- | --- | --- |
| `Action` (L48–75) & `coopInd` (L78–80) | Binary stage actions `C`, `D`; cooperation indicator `1` for `C`, `0` for `D`. | **Exact.** Two-constructor inductive with `Fintype` via `equivBool` and `Action.sum_univ`. |
| `stagePayoff` (L115–116) | Realized `C` costs player `c` and gives opponent `b`; `D` transfers nothing. | **Exact.** `b * coopInd y - c * coopInd x` for focal action `x` and opponent action `y`. |
| `effProb` (L127–133) & `actionProb` (L135–137) | Intended action independently reversed with probability `ε`. | **Exact.** `effProb u r = (1 - u) * r + u * (1 - r) = (1 - 2u) * r + u`; `actionProb u r` assigns `effProb u r` to `C` and `1 - effProb u r` to `D`. |
| `Hist n` (L85) & `swapHist` (L91) | Last `n` realized action pairs from focal player's own perspective (`a_j`, `d_j` for `j = 1,…,n` rounds ago). | **Exact.** `(Fin n → Action) × (Fin n → Action)` with `h.1 j` = focal player's action `j+1` rounds ago, `h.2 j` = opponent's action `j+1` rounds ago; `swapHist (x, y) = (y, x)` swaps perspectives involutively. |
| `Strategy n` (L88) & `IsValidStrategy` (L106–107) | Nominal memory-`n` strategy assigns a probability of intending `C` in `[0, 1]` to each history of both players' last `n` realized actions. | **Exact.** `Hist n → ℝ` with `∀ h, q h ∈ Set.Icc 0 1`. No hidden reactive or interiority restriction. |
| `IsReactive` (L110–111) | Reactive-`n` strategy uses only the opponent's last `n` actions. | **Exact.** `∀ a₁ a₂ d, p (a₁, d) = p (a₂, d)` (independent of `h.1`, depends only on `h.2`). |
| `transMat` (L174–179), `shiftVec` (L159–162), `shiftHist` (L165–166) | Simultaneous play with independent private randomization and shared independent error rate `u`; both players observe realized actions. | **Exact.** State `s = (x, y)` is Player 1's perspective; Player 1 uses `q s`, Player 2 uses `p (swapHist s)`; joint probability of realizing `(nx, ny)` is `actionProb u (q s) nx * actionProb u (p (swapHist s)) ny`; `shiftVec` places newly realized action at index `0` (1 round ago), shifts `j - 1 ↦ j`, and drops index `n - 1`. Row-stochasticity (`transMat_row_sum`) and left-multiplication (`matStep`) have matching orientation (`μ T = μ`). |
| `stationaryDist` (L651–656) & `stationaryPayoff` (L702–716) | `π_u(q, p)` is the stationary expected stage payoff of the player using `q` against `p` at shared error rate `u`; start-up play does not enter. | **Exact.** For every `u ∈ (0, 1/2)` and valid `q, p`, `transMat_pow_ge` proves `(T^n)(s, s') ≥ u^(2n) > 0` and `stationary_existsUnique` proves `∃! μ, IsStationary (transMat u q p) μ` via Doeblin `L¹`-contraction. Thus `Classical.choose` in `stationaryDist` selects the unique stationary distribution on `(0, 1/2)`. `stationaryPayoff b c u q p` averages `expStagePayoff b c u q p s = b * effProb u (p (swapHist s)) - c * effProb u (q s)` over `stationaryDist u q p` (cross-checked equal to stationary realized stage payoff in `stationaryPayoff_eq_realized`, L740–748). |
| `IsPartner` (L754–759) | Holding nominal rule `p` fixed, `lim_{u ↓ 0} π_u(p, p) = b - c`, and `π_ε(p, p) ≥ π_ε(q, p)` for every nominal memory-`n` strategy `q` (which may use both players' histories). | **Exact.** `IsValidStrategy p ∧ Tendsto (fun u => stationaryPayoff b c u p p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (b - c)) ∧ ∀ q : Strategy n, IsValidStrategy q → stationaryPayoff b c ε q p ≤ stationaryPayoff b c ε p p`. Right-hand limit `nhdsWithin 0 (Set.Ioi 0)` depends only on `u ∈ (0, 1/2)`, where `stationaryDist` is unique; `q` ranges over all valid memory-`n` strategies including non-reactive ones. |
| `oppStagePayoff` (L120–121) & `InCandidateFamily` (L764–778) | Valid probability rules with `λ₁,…,λₙ ≥ 0`, `∑ λ_j = 1`, `g_j = b a_j - c d_j`, and `p(h) = (∑ λ_j (a_j - g_j/b) + 1 - c/b - 2ε) / (1 - 2ε)` for all `h`. | **Exact.** `oppStagePayoff b c h j = b * coopInd (h.1 j) - c * coopInd (h.2 j)` matches `g_j = b a_j - c d_j` (so `a_j - g_j / b = (c/b) d_j`, properly reactive in opponent actions `h.2`). All signs, parentheses, and quantifiers match verbatim. |
| `FE275.fe275_disproof` (L1075–1086) | Negation of: *"For every admissible n,b,c,ε, must every reactive-n partner at ε have this form?"* | **Exact.** Proves `¬ (∀ n ≥ 1, ∀ b c ε, 0 < c → c < b → 0 < ε → ε < 1/2 → ∀ p : Strategy n, IsReactive p → IsPartner b c ε p → InCandidateFamily b c ε p)`. |

---

## 3. Adversarial & Scope Checks

1. **No vacuity or polarity exploits:**
   - The counterexample parameters `(n = 3, b = 4, c = 1, ε = 1/4)` strictly satisfy `1 ≤ n`, `0 < c < b`, and `0 < ε < 1/2`.
   - `pCounter` is proved both reactive (`pCounter_reactive`) and valid (`pCounter_valid`, taking values in `{1/2, 3/4, 1} ⊆ [0, 1]`).
   - `pCounter_not_in_candidate` refutes the affine formula itself via the nonzero cross-difference `p(1,1,0) - p(1,0,0) - p(0,1,0) + p(0,0,0) = 1/4 ≠ 0` (it does not rely on `¬ IsValidStrategy`, nor even on `λ_j ≥ 0` or `∑ λ_j = 1`).
   - `pCounter_payoff_eq_two` holds against every valid memory-3 strategy `q` (using both players' histories) via the exact Bellman potential `hBias(x, y) = x₁ + (1/2)x₂ + (1/2)x₃ - (1/2)x₂x₃` (`pCounter_bellman`), and `pCounter_self_payoff` proves `π_u(pCounter, pCounter) = 3 / (1 + 2u)` for all `u ∈ (0, 1/2)`, giving `lim_{u ↓ 0} π_u(pCounter, pCounter) = 3 = 4 - 1`.
2. **Scope alignment with `specs/275.md`:**
   - `specs/275.md` asks solely the universal question of whether every reactive-`n` partner at `ε` must belong to the candidate affine family across all admissible `(n, b, c, ε)`.
   - `FE275.fe275_disproof` (supported by `FE275.pCounter_counterexample`) formally and completely resolves that exact question.
   - *Informational note (non-blocking):* As planned in Track A of `review.md`, `Solution.lean` formalizes the exact disproof of the spec question (not the supplementary full characterization of all reactive-`n` partners / `n ∈ {1, 2}` tightness from `research.md` Theorem 2, which goes beyond the question posed in `specs/275.md`).

---

## 4. Final Verdict

**`ACCEPT`** — Kernel replay passes cleanly with standard axioms only, and every definition, perspective convention, Markov transition, stationary limit, candidate-family formula, and the main disproof theorem faithfully matches `specs/275.md`.
