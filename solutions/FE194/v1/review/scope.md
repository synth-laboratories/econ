# FE194 Lean Fidelity & Scope Review

**Problem:** FE-194 · Polynomial oracle complexity for simulating Bayesian agreement  
**Target File:** [Solution.lean](../lean/Solution.lean) (4,778 lines)  
**Official Specification:** 194.md  
**Research Writeup:** research.md  
**Replay Receipts:** [replay.json](../lean/replay.json), [replay2.json](../lean/replay2.json)

## Verdict: `ACCEPT`

`Solution.lean` is a complete, faithful, escape-hatch-free Lean 4 formalization of the unconditional disproof of FE-194 in specs/194.md. Every model definition (finite $n$-bit product state space, uniform prior, exact mesh/triangular-smoothing parameters, both clamped and unclamped rounding rules, exact sequential Bayesian conditioning without lookahead or off-by-one errors, arbitrary randomized centralized adaptive query trees, and exact total variation distance over all events on $(X, Y, M_1, \dots, M_T)$) and every lemma/theorem matches `specs/194.md` and `research.md` with zero spec weakening, zero vacuous hypotheses, and zero hidden restrictions. Independent compilation and Lean kernel replay succeed with zero warnings (`replay2.json`), matching `replay.json` byte-for-byte on both `source_sha256` and `olean_sha256`, with all four headline theorems depending exclusively on the three standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 1. Independent Kernel Replay & Axiom Audit

Command executed verbatim:
```bash
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE194/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE194/replay2.json
```

| Field | `replay.json` (First Replay) | `replay2.json` (Independent Second Replay) | Match |
| --- | --- | --- | --- |
| Exit code | `0` | `0` | Yes |
| Lean version | `4.36.0` | `4.36.0` | Yes |
| `source_sha256` | `682343defeb9e3de5ee7ece15a925796f58a1acd4913987a6d137e369356afdd` | `682343defeb9e3de5ee7ece15a925796f58a1acd4913987a6d137e369356afdd` | Exact match |
| `olean_sha256` | `247493416d0c8fcfc04f50a93517391d1b900422d59e9363005ed1e04967fc33` | `247493416d0c8fcfc04f50a93517391d1b900422d59e9363005ed1e04967fc33` | Exact match |
| `compile_seconds` | `36.67s` | `32.94s` | — |
| `replay_passed` | `true` | `true` | Yes |
| `replay_seconds` | `9.26s` | `14.31s` | — |

Confirmed `#print axioms` output (L4773–4776):
- `FE194.fe194_ideal_agreement_on_hard_family`: `[propext, Classical.choice, Quot.sound]`
- `FE194.fe194_query_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `FE194.fe194_expected_query_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `FE194.fe194_disproof`: `[propext, Classical.choice, Quot.sound]`

---

## 2. Static Escape-Hatch Audit

Scanned all 4,778 lines of [Solution.lean](../lean/Solution.lean):
- **Escape hatches:** **0 found.** Confirmed zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `meta`, `macro`, `syntax`, `elab`, `notation`, `set_option`, `lcProof`, `sorryAx`, `trustCompiler`, or `ofReduceBool`.
- **Imports (L1–17):** Only standard Mathlib modules (`Basic.Real.Basic`, `Data.Fintype.{BigOperators,Perm,Pi,Prod}`, `Algebra.BigOperators.{Fin,Field}`, `Algebra.Order.BigOperators.{Group,Ring}.Finset`, `Analysis.SpecialFunctions.{ExpDeriv,Log.Basic}`, `Analysis.Calculus.Deriv.{MeanValue,Pow}`, and standard tactics `Linarith`, `Ring`, `Positivity`, `FieldSimp`).
- **Instances:** Only 8 sound, non-overlapping instances (`attribute [instance] RandSimulator.fintypeCoin` L648, `Decidable (inBandInt d v)` L950, `Decidable (stepActive ...)` L966, `Decidable (gAlive ...)` L1197, `instFintypeInstance` L1242, `Decidable (compatA ...)` L1683, `Decidable (compatB ...)` L1687, `Decidable (compatRect ...)` L1691); zero `local instance` overrides.
- **Decidability (`decide`):** Only 2 pure kernel-checked decidable checks (`(1 : ℕ) % 2 ≠ 0` at L2679 and `(Finset.univ : Finset (Bool × Bool)).card = 4` at L2860), with zero compiler-trust axioms.
- **Compiler diagnostics:** Zero warnings during full compilation and kernel replay.

---

## 3. Line-by-Line Mathematical Fidelity Audit Against `specs/194.md`

### 3.1 State Space, Protocol Parameters, Triangular Smoothing & Rounding (Lines 192–399)

Specification: *"The state is a pair of n-bit strings (x,y), one known to each party. ... Compare the joint law of state and messages in total variation to alternating Bayesian reports for ⌈2/(δε²)⌉ messages. Round each posterior mean to mesh 2^(−b), b≥log₂(200/ε), then add j mesh units with probability (L−|j|)/L² for |j|≤L, choosing integer L with L·2^(−b) in [ε/50,ε/40]."*

| Definition / Lemma | Lines | Audit Result |
| --- | --- | --- |
| `BitString`, `State`, `unifPrior` | L192–216 | `BitString n := Fin n → Bool`, `State n := BitString n × BitString n` (exact $2^n \times 2^n$ state space). `unifPrior n` assigns $2^{-2n}$ to every $(x, y)$, proved strictly positive and summing to `1`. Proving a lower bound for the fixed known uniform product prior strictly strengthens the disproof over arbitrary unknown priors. |
| `SpecParams`, `conversationLen`, `log2_mesh_iff`, `exists_specParams` | L222–280 | Encodes $\varepsilon \in (0, 1)$, $\delta \in (0, 1]$, integer mesh exponent $b \in \mathbb{N}$ with $200/\varepsilon \le 2^b$ (proved equivalent to $\log_2(200/\varepsilon) \le b$ in `log2_mesh_iff`, L240–254), integer $L > 0$ with $L \cdot 2^{-b} \in [\varepsilon/50, \varepsilon/40]$, and $T = \lceil 2 / (\delta \varepsilon^2) \rceil$ (`conversationLen`, L237–238). `exists_specParams` (L256–280) constructively proves non-vacuity for every $\varepsilon \in (0, 1)$ and $\delta \in (0, 1]$. |
| `noiseOffset`, `triProb`, `triProb_pos_iff`, `triProb_sum_one` | L282–363 | `noiseOffset L k = k.1 - L` bijects `Fin (2*L + 1)` onto $\{-L, \dots, L\}$. `triProb L k = (L - |j|) / L^2` is proved non-negative, strictly positive iff $|j| \le L - 1$ (so endpoints $j = \pm L$ have probability $0$), and summing to `1` for every $L > 0$. Exact match. |
| `RoundingRule`, `reportMsg`, `msgLikelihood` | L367–399 | `RoundingRule p` captures **any** rounding map `roundIdx : ℝ → ℤ` with $|(\mathrm{roundIdx}\;\mu)/2^b - \mu| \le 2^{-b}$ for $\mu \in [0, 1]$ (covering floor, ceiling, and nearest-mesh rounding; trivially inhabited by e.g. `⌊μ · 2^b⌋`), and supports both unclamped (`clamp = false`) and `[0, 1]`-clamped (`clamp = true`) noisy reports via `reportMsg`. `msgLikelihood` sums `triProb p.L k` over all $k$ with `reportMsg p rr μ k = m`, handling clamping collisions exactly. |

### 3.2 Exact Sequential Bayesian Conditioning & Forward-Sampling Consistency (Lines 401–601)

| Definition / Lemma | Lines | Audit Result |
| --- | --- | --- |
| `alicePostMean`, `bobPostMean`, `speakerPostMean` | L401–421 | Given joint weight $w(x', y') = \Pr[(X', Y') = (x', y'), H = h]$, `alicePostMean w f x = (∑_y w(x, y) f(x, y)) / (∑_y w(x, y))` and `bobPostMean w f y = (∑_x w(x, y) f(x, y)) / (∑_x w(x, y))` compute exact conditional expectations $\mathbb{E}[f \mid X = x, H = h]$ and $\mathbb{E}[f \mid Y = y, H = h]$ (common $\Pr[H = h]$ cancels identically). `speakerPostMean w f t s` selects Alice for even 0-indexed `t` (1-indexed odd rounds $1, 3, \dots$) and Bob for odd 0-indexed `t` (1-indexed even rounds $2, 4, \dots$), using only `s.1` for Alice and `s.2` for Bob. |
| `jointWeight` | L424–431 | `jointWeight 0 s _ = D s`; `jointWeight (t + 1) s h = wprev s * msgLikelihood p rr (speakerPostMean wprev f t s) (h (Fin.last t))`, where `wprev` depends strictly on `hprev = h ∘ castSucc`. **Zero lookahead and zero off-by-one errors:** at round `t + 1`, the speaker conditions strictly on prior `D`, their own private coordinate, and the first `t` messages `h_0, ..., h_{t-1}`; on zero-weight states `wprev s = 0`, multiplication yields `0` without division-by-zero distortion. |
| `idealTranscript`, `idealWeight`, `idealTranscript_pushforward_eq_jointWeight` | L443–601 | Forward-samples $(M_1, \dots, M_T)$ from state $s$ and independent noise indices $k_1, \dots, k_T$ with product weight `idealWeight`. `idealTranscript_pushforward_eq_jointWeight` (L515–601) proves by induction that pushing `idealWeight` forward through `idealTranscript` equals `jointWeight` **identically** at every $(t, s, h)$, certifying exact internal consistency of the generative process and Bayes conditioning. |

### 3.3 Adaptive Query Model & Total Variation Distance (Lines 605–711)

Specification: *"Use the black-box value-evaluation and conditional-sampling oracles of §4 ... with any fixed constant simulation error below 1/2. ... Either party can evaluate f at any pair and sample either conditional law given any supported private string. There is no other access to the prior or f. ... Compare the joint law of state and messages in total variation to alternating Bayesian reports for ⌈2/(δε²)⌉ messages."*

| Definition / Lemma | Lines | Audit Result |
| --- | --- | --- |
| `DetQueryTree`, `.eval`, `.queries` | L605–637 | `DetQueryTree n T q` models an arbitrary adaptive deterministic oracle algorithm making at most $q$ queries to $f : \{0, 1\}^n \times \{0, 1\}^n \to \mathbb{R}$: at each step it may halt early (`halt out` for any transcript `Fin T → ℝ`) or adaptively query any pair `pt : State n` and branch arbitrarily on the real return value `f pt : ℝ`. |
| `RandSimulator`, `simWeight`, `expectedQueries` | L640–663, L4433–4434 | Models an arbitrary **centralized** randomized simulator with finite discrete coin space `(Coin, [Fintype Coin], w, hw_nonneg, hw_sum)` and `run : Coin → State n → DetQueryTree n T Q`. Passing both $(X, Y)$ simultaneously to `run` and allowing arbitrary hardcoded dependence on `Unif` strictly strengthens the lower bound over two-party distributed simulators, and under `unifPrior n` every call to the conditional-sampling oracles $\mathcal{O}_{Y|X}(x')$ and $\mathcal{O}_{X|Y}(y')$ is just an independent uniform $n$-bit draw absorbed cleanly into `Coin`. `expectedQueries` averages `((sim.run c s).queries f).length` under `simWeight = unifPrior × w`. |
| `tvDist`, `abs_sub_prob_le_tvDist`, `simTVError` | L666–711 | `tvDist` is defined as the exact supremum `sSup` of $|P(E) - Q(E)|$ over **all** events `E : α → Prop` on the outcome space `α = State n × (Fin T → ℝ)`. `abs_sub_prob_le_tvDist` proves boundedness (`≤ 1`) and soundness of `le_csSup`. `simTVError` compares the joint law of $(X, Y, \widetilde{M}_{1:T})$ against the exact ideal joint law $(X, Y, M_{1:T})$ of length $T = \lceil 2 / (\delta \varepsilon^2) \rceil$. Exact match to `specs/194.md`. |

### 3.4 Hard Family, Exact Martingale Bayes Analysis, Maximal Exit & Coupling Lemmas (Lines 719–3954)

- **Lemma 1 (`stepExp`, `stepGamma`, `raw_report_dist_lt_gamma`, `reportMsg_gt_center`, `reportMsg_lt_center`, L719–882):** Sets $d = \lceil \log_2(20/\varepsilon) \rceil \ge 5$ and $\gamma = 2^{-d} \in (\varepsilon/40, \varepsilon/20]$. Proves strict support separation $M_+ > c > M_-$ for $\mu_\pm = c \pm \gamma$ whenever $c \in [\gamma, 1 - \gamma]$, holding for **both** unclamped and `[0, 1]`-clamped reports.
- **Lemma 2 (`walkSign`, `walkValInt`, `stepActive`, `gAlive`, `Instance`, `binaryLift`, `fiberB_sum_binaryLift`, `fiberA_sum_binaryLift`, L885–1492):** Formalizes the 2-step-delayed stopped alternating martingale ($V_0 = 2^{d-1}$ in units of $\gamma$, `stepActive k := ∀ s < k, V_s ∈ [2, 2^d - 2]`, so `gAlive = stepActive (2r - 1)` inspects $V_0, \dots, V_{2r-2}$ and is independent of $\alpha_{r-1}, \beta_{r-1}, \tau$). Proves $V_k \in [0, 1]$ everywhere, $V_k \in [\gamma, 1 - \gamma]$ while active, exact `{0, 1}`-valuedness of `binaryLift`, and exact row/column fiber averages equal to $V_{2r}(\alpha, \beta)$.
- **Lemma 3 (`ideal_posterior_uniform_on_compatRect`, `fe194_ideal_agreement_on_hard_family`, `okEvent`, `ideal_okEvent_of_pos`, L1496–2380):** Proves by induction on round `t` that on every positive-probability noise sequence `ks`, the exact uncollapsed Bayesian posterior `jointWeight` is uniform on `compatRect ω α0 β0 (revealedCount t)` and `0` outside. Derives exact speaker posterior means `walkVal (min (t + 1) (2 * r))`, exact zero-disagreement agreement (`alicePostMean = bobPostMean = walkVal (2 * r)`) at all `t ≥ 2 * r`, and probability-1 satisfaction of `okEvent` at round $2r$ (0-indexed `2 * r - 1`).
- **Lemma 4 (`stoppedExp`, `sum_stoppedExp_le`, `rw_two_sided_card_le`, `parityEquiv`, `rMax`, `prob_not_gAlive_le`, L2383–2931):** Proves `cosh_avg_le_exp_half_sq` from first principles via calculus (L37–115), establishes the stopped exponential supermartingale optional-stopping inequality, proves bijectivity of `parityBits : PrefixVec r → (Fin (2*r - 2) → Bool)`, and yields $\Pr[\neg G_{\mathrm{alive}}] \le (1 - 2\eta)/3$ for all $1 \le r \le r_{\max}(p, \eta)$.
- **Lemma 5 (`flipInstance`, `binaryLift_flipInstance_eq_outside`, `prob_flip_disagree_at_point_le`, L2934–3259):** Proves that flipping $\tau$ at $u^* = (\alpha_{<r}, \beta_{<r})$ is a measure-preserving involution on `Instance n r × State n`, preserves $f_\omega$ identically outside `badRect`, and changes $f_\omega(X, Y)$ with averaged probability $\le 2\gamma$.
- **Lemma 6 (`bijection_hitFirst_card_le`, `bijection_hitFirst_root_le`, `DetQueryTree.swapQueries`, `prob_hit_badRect_le`, L3263–3909):** Pure $\mathbb{N}$ structural induction on `DetQueryTree` (zero division) proving $\Pr[E_{\mathrm{hit}}] \le 2Q(2^{n-r+1} - 1)/(2^n - Q)$ for every adaptive query tree of depth $Q < 2^n$, reducing $E_Y$ symmetrically to $E_X$ via `swapQueries`.

### 3.5 Headline Theorems: Quantifier Order, Non-Vacuity & Scope (Lines 2200, 3963, 4439, 4603)

1. **`fe194_ideal_agreement_on_hard_family` (L2200–2216):** Certifies for every valid `(p, rr)`, every `n ≥ r + stepExp p.ε`, every `ω : Instance n r`, and every state `s0`, that `f = binaryLift` is strictly `{0, 1}`-valued (`∀ s, f s = 0 ∨ f s = 1`), the exact ideal speaker posterior mean at round `t` is `walkVal (min (t + 1) (2 * r))`, and at every `t ≥ 2 * r` (in particular at `t = T = conversationLen p ≥ 2 * r`), Alice and Bob reach exact zero-disagreement agreement (`|μ_A - μ_B| = 0 ≤ ε` with probability `1 ≥ 1 - δ`).
2. **`fe194_query_lower_bound` (L3963–3970):** For **every** valid `(p, rr)` (including every $\delta \in (0, 1]$), every $\eta \in [0, 1/2)$ with $\varepsilon \le \frac{10}{3}(1 - 2\eta)$, every $r, n, Q$ with $1 \le r \le r_{\max}(p, \eta)$ and $r + d \le n$, and every `sim : RandSimulator n (conversationLen p) Q` achieving `simTVError ≤ η` on all `{0, 1}`-valued functions $f$, proves $Q \ge \frac{1 - 2\eta}{24} \cdot 2^r$. Non-vacuity of $r_{\max}$ is explicitly established by `rMax_ge` (L3912–3954).
3. **`fe194_expected_query_lower_bound` (L4439–4449):** Via `DetQueryTree.truncate` and Markov's inequality, proves $\overline{Q} \ge \frac{(1 - 2\eta)^2}{192} \cdot 2^r$ for every `sim` with arbitrary finite worst-case depth `Q_cap` (the lower bound is completely independent of `Q_cap`), TV error $\le \eta$, and expected query count $\le \overline{Q}$ on all `{0, 1}`-valued functions, whenever $\varepsilon \le \frac{5}{3}(1 - 2\eta)$ and $1 \le r \le r_{\max}(p, \eta + (1 - 2\eta)/4)$.
4. **`fe194_disproof` (L4603–4613):**
   - **Quantifier order:** `∀ η ∈ [0, 1/2), ∀ C : ℝ, ∀ deg : ℕ, ∃ (p : SpecParams) (n : ℕ), p.δ = 1 ∧ ∀ (rr : RoundingRule p) (Q : ℕ), Q ≤ C * (n + ⌈1/p.ε⌉ + ⌈1/p.δ⌉ + 1)^deg → ∀ (sim : RandSimulator n (conversationLen p) Q), ∃ f, (∀ s, f s = 0 ∨ f s = 1) ∧ η < simTVError p rr n f sim`.
   - Rules out **both** $\mathrm{poly}(1/\varepsilon, 1/\delta)$ (uniformly in $n$) and $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$ black-box simulators for every fixed constant simulation error $\eta < 1/2$, simultaneously for every valid rounding rule `rr` (clamped or unclamped), with constructive witness `(p, n)` produced via `exists_specParams`.
- **Transparent scope notes (non-blocking, fully faithful):**
  1. `fe194_disproof` witnesses `p.δ = 1` (which lies in `(0, 1]` as in `research.md`, and on which the hard family still runs $T = \lceil 2/\varepsilon^2 \rceil$ rounds and achieves probability-1 zero-disagreement agreement via `fe194_ideal_agreement_on_hard_family`); moreover, `fe194_query_lower_bound`, `fe194_expected_query_lower_bound`, and `rMax_ge` hold verbatim for **every** $\delta \in (0, 1]$ (including any strict $\delta \in (0, 1)$, where $1/\delta > 1$ only increases $T$ and $r_{\max}$).
  2. `RandSimulator` models discrete finite randomness (`[Fintype Coin]`) and finite worst-case tree depth `Q_cap` in the Las Vegas theorem (with the lower bound independent of `Q_cap`), matching the standard finite-precision / discrete-coin randomized oracle algorithm model on finite state spaces.

---

## 4. Issues Found

**None.** No soundness flaws, specification mismatches, lookahead or off-by-one bugs, axiom leaks, vacuous hypotheses, or hidden restrictions were found. Verdict: **`ACCEPT`**.
