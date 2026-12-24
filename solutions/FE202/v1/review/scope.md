# FE202 Lean Fidelity & Scope Review

**Problem:** FE-202 · Symmetric capacity of Blackwell’s binary multiplying channel  
**Target File:** [Solution.lean](../lean/Solution.lean) (4,900 lines)  
**Official Specification:** 202.md  
**Replay Receipt:** [replay2.json](../lean/replay2.json)

## Verdict: `ACCEPT`

`Solution.lean` is a complete, faithful, escape-hatch-free Lean 4 formalization of the exact problem posed in `specs/202.md`. Every operational and information-theoretic definition matches `specs/202.md` verbatim with zero hidden restrictions, zero off-by-one errors, zero base-$e$/base-$2$ mismatches, and zero vacuous quantifiers. Independent compilation and Lean kernel replay succeed cleanly with only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 1. Independent Kernel Replay & Axiom Audit

Command executed:
```bash
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE202/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE202/replay2.json
```

Receipt (`replay2.json`):
- **Lean version:** `4.36.0`
- **Source SHA-256:** `adf29c1655113626aff482f9ba9b054ba265d109134bd1301a99797d54f6a11e`
- **Olean SHA-256:** `0fbd89bb4db687b286d0da2cbaee55a4865b003e35ee3b5e6be60b656f29dd81`
- **Compile time:** `30.49s`
- **Kernel replay:** `replay_passed: true` (`9.88s`)
- **Axioms of `FE202.fe202_main`** (`#print axioms FE202.fe202_main`, line 4898):
  `[propext, Classical.choice, Quot.sound]`

Escape-hatch audit across all 4,900 lines of `Solution.lean`:
- Zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, `set_option`, `lcProof`, `csimp`, or custom macros/elaborators.
- All computational certificate checks — `ln2_lo_check` (L3193), `ln2_hi_check` (L3194), the eight rational entropy checks for `zbsWitness` (L3906–L3971), `hTree_ok` (L4351), `eTree_ok` (L4352), and `tree_ok` (L4494) — are discharged by pure kernel definitional equality (`rfl`), with zero dependence on `Lean.ofReduceBool` or `Lean.trustCompiler`.

---

## 2. Line-by-Line Fidelity Audit Against `specs/202.md`

### 2.1 Base-2 Information Theory (Lines 23–239)
- `log2` (L23): `Real.log x / Real.log 2` (base 2; bits).
- `negMulLog2` (L25): `Real.negMulLog x / Real.log 2`, proved equal to `-(x * log2 x)` with `negMulLog2 0 = 0` (`negMulLog2_zero`, L57) and `negMulLog2 1 = 0` (`negMulLog2_one`, L60).
- `h` (L27): `negMulLog2 p + negMulLog2 (1 - p)` with `h 0 = 0`, `h 1 = 0`, and `h (1/2) = 1` (`h_half`, L80), confirming units are strictly **bits**.
- `IsProbDist` (L207–L209), `law` (L211–L212), `H` (L214–L216), `H_cond` (L218–L220), `I_cond` (L222–L225): standard finite-alphabet pushforward law, Shannon entropy $H(X)$, conditional entropy $H(X \mid Z) = H(X, Z) - H(Z)$, and conditional mutual information $I(X; Y \mid Z) = H(X \mid Z) - H(X \mid Y, Z)$, all in base-2 bits.
- `condProbBool` (L227–L229), `condExp` (L231–L233), `CondIndep` (L235–L239): exact finite conditional probability, conditional expectation, and conditional independence ($P(x, y, z) P(z) = P(x, z) P(y, z)$).
- **Base-$e$ vs. base-$2$ check:** Zero mismatches. Both operational rates (`rate1`, `rate2`) and ZBS mutual informations (`zbsObj`) use `log2` / `negMulLog2` consistently (and `H_le_log2_card` for `Fin n → Bool` gives `n`, L2324–L2330).

### 2.2 Channel & Operational Symmetric Capacity (Lines 1294–1412)
Specification: *"Deterministic memoryless two-way channel with binary inputs X1 and X2 and shared output Y1=Y2=X1X2 at each use. Independent equiprobable messages, adaptive encoders using their own messages and past outputs, fixed blocklength and vanishing error, equal rates in both directions."*

| Definition | Lines | Audit Result |
| --- | --- | --- |
| `BMCCode (n : ℕ)` | L1294–L1302 | Fields: `M₁ M₂ : ℕ`, `hM₁ : 0 < M₁`, `hM₂ : 0 < M₂`, causal encoders `f₁ : ∀ t : Fin n, Fin M₁ → (Fin t.1 → Bool) → Bool`, `f₂ : ∀ t : Fin n, Fin M₂ → (Fin t.1 → Bool) → Bool`, and decoders `d₁ : Fin M₁ → (Fin n → Bool) → Fin M₂`, `d₂ : Fin M₂ → (Fin n → Bool) → Fin M₁`. Deterministic adaptive encoders match `specs/202.md` verbatim (and by averaging over randomness, randomized encoders/decoders cannot exceed deterministic capacity under average error; own past inputs $X_i^{t-1}$ are already deterministic functions of $(M_i, Y^{t-1})$). |
| `yPrefix`, `x1At`, `x2At`, `yAt`, `yFull` | L1305–L1324 | **Causality & off-by-one check:** `t : Fin n` indexes the $n$ uses as $0, \dots, n-1$. At step $t = \langle k, hk \rangle$, both `f₁` and `f₂` receive `prev = yPrefix c m₁ m₂ k : Fin k → Bool`, containing strictly the $k$ past outputs $(Y_0, \dots, Y_{k-1})$ (empty `Fin.elim0` at $k = 0$), and output `x1 && x2` ($X_1 \cdot X_2$ on `{false=0, true=1}`) is appended at index $k$ via `Fin.snoc`. `yFull` is `yPrefix c m₁ m₂ n le_rfl : Fin n → Bool` (all $n$ outputs). Zero off-by-one or lookahead errors. |
| `codeDist` | L1341–L1342 | `fun _ => 1 / ((c.M₁ : ℝ) * (c.M₂ : ℝ))` on `Fin c.M₁ × Fin c.M₂`, proved a valid distribution in `codeDist_isProbDist` (L1344–L1351). Exact independent equiprobable messages $M_1 \perp M_2$. |
| `errorProb` | L1354–L1357 | $\Pr(\hat{M}_1 \neq M_1 \lor \hat{M}_2 \neq M_2)$ using `d₂ ω.2 (yFull c ω.1 ω.2)` and `d₁ ω.1 (yFull c ω.1 ω.2)`. Average joint error probability is equivalent to vanishing marginal average errors and weaker than maximal error, so an upper bound under `errorProb` covers all standard error criteria. |
| `rate1`, `rate2`, `symRate` | L1379–L1383 | `rate1 n c := log2 c.M₁ / n`, `rate2 n c := log2 c.M₂ / n`, `symRate n c := min (rate1 n c) (rate2 n c)` in bits per channel use. Allowing `M₁ ≠ M₂` with `min(rate1, rate2)` strictly contains equal-cardinality (`M₁ = M₂`) codes, making the upper bound on `C_sym` at least as strong (and asymptotically equivalent). |
| `AchievableSymRate`, `C_sym` | L1387–L1412 | `AchievableSymRate R := 0 ≤ R ∧ ∃ codes : ∀ n : ℕ, 0 < n → BMCCode n, ∀ ε > 0, ∃ N : ℕ, ∀ n (hn : 0 < n), N ≤ n → R - ε ≤ symRate n (codes n hn) ∧ errorProb (codes n hn) ≤ ε`, and `C_sym := sSup { R : ℝ | AchievableSymRate R }`. Non-vacuous: `achievableSymRate_zero` (L1393–L1409) proves `0 ∈ {R | AchievableSymRate R}` (and simple time-sharing witnesses `1/2`, etc.); `0 < n` prevents division by zero. Moreover, `code_symRate_le_R_sym_pair_star` (L2410–L2689) establishes a uniform single-code converse `symRate n c - (h (errorProb c) + 4 * errorProb c) ≤ R_sym_pair_star` for every $n > 0$ and `c : BMCCode n` with `errorProb c ≤ 1/2`, so even subsequence/optimistic achievability obeys the identical upper bound. |

### 2.3 Exact ZBS Outer Bound Supremum (Lines 1416–1527)
Specification: *"For the exact bound take the supremum over finite U and conditionally independent Bernoulli inputs with probabilities a,b given U=u. Form an auxiliary bit B. On 00 set B=0 with probability a(1−b)/(a(1−b)+b(1−a)) (use zero for 0/0), otherwise B=1. On 01,10,11 set B to 1,0,0 respectively. Maximize the minimum of I(X_i;Y,B | X_j,U) and I(X_i;Y | X_j) across both ordered pairs i≠j, in bits."*

| Definition | Lines | Audit Result |
| --- | --- | --- |
| `ZBSConfig` | L1416–L1425 | Finite nonempty alphabet `Fin k` (`0 < k`) with `p : Fin k → ℝ` (`0 ≤ p u`, `∑ u, p u = 1`) and `a, b : Fin k → ℝ` (`a u, b u ∈ [0, 1]`). Any finite probability space $\mathcal{U}$ is isomorphic to `Fin k` for $k = |\mathcal{U}| > 0$, with zero loss of generality. |
| `bernProb` | L1427 | `if x then q else 1 - q` (`true = 1` with prob `q`, `false = 0` with prob `1 - q`). |
| `zbsP0` | L1430–L1432 | `if a * (1 - b) + b * (1 - a) = 0 then 0 else (a * (1 - b)) / (a * (1 - b) + b * (1 - a))`. On `[0, 1]²`, `a*(1-b) + b*(1-a) = 0` iff both terms vanish (`0/0` case), returning `0` as specified. Bounded in `[0, 1]` by `zbsP0_mem_Icc` (L1434–L1442). |
| `zbsBProb` | L1446–L1452 | All 8 `(x1, x2, bv)` entries verified verbatim (`false = 0`, `true = 1`): `(0,0,0) ↦ zbsP0 a b`, `(0,0,1) ↦ 1 - zbsP0 a b`, `(0,1,1) ↦ 1`, `(1,0,0) ↦ 1`, `(1,1,0) ↦ 1`, all other entries `0`. Valid conditional distribution proved by `zbsBProb_nonneg` (L1454–L1457) and `zbsBProb_sum` (L1459–L1462). |
| `ZBSState`, `zbsJoint` | L1465–L1471 | State `(u, x1, x2, y, bv) : Fin k × Bool × Bool × Bool × Bool` with probability `c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 * zbsBProb (c.a u) (c.b u) x1 x2 bv` if `y = (x1 && x2)` else `0`. Proved a valid probability distribution in `zbsJoint_isProbDist` (L1473–L1502). |
| `zbsObj` | L1505–L1509 | Projections `s.1 = U`, `s.2.1 = X₁`, `s.2.2.1 = X₂`, `s.2.2.2.1 = Y`, `s.2.2.2.2 = B`. Exact `min` of all four specified terms: `I(X₁; (Y, B) | (X₂, U))`, `I(X₂; (Y, B) | (X₁, U))`, `I(X₁; Y | X₂)`, and `I(X₂; Y | X₁)`. |
| `R_ZBS_star` | L1527 | `sSup (Set.range zbsObj)`, proved bounded above by `1` in `zbsObj_le_one` (L1511–L1521) and `bddAbove_range_zbsObj` (L1523–L1524), so `le_csSup` is sound and non-degenerate. |

---

## 3. Main Theorem Chain & Signatures

1. **Theorem 2 — Primal Converse (`C_sym_le_R_sym_pair_star`, L2692):**
   ```lean
   theorem C_sym_le_R_sym_pair_star : C_sym ≤ R_sym_pair_star
   ```
   Derived via exact rectangle conditional independence (`lemma_4_1_Z1`, `lemma_4_1_Z2`), tower identities (`lemma_4_2_A`, `lemma_4_2_tower_A`), output/input entropy bounds (`lemma_4_3_out_1`, `lemma_4_3_in_2`, and swapped mirrors), Fano's inequality (`fano_joint`), and time-sharing/terminal symmetrization (`code_symRate_le_R_sym_pair_star`, L2410).

2. **Theorem 2 — Lagrange Duality (`R_sym_pair_star_le_dual`, L2761):**
   ```lean
   theorem R_sym_pair_star_le_dual (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
       (c : ℝ → ℝ) (M : ℝ)
       (hM : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, S_sym lam c a b ≤ M) :
       R_sym_pair_star ≤ M
   ```

3. **Theorem 1A — Explicit ZBS Lower Bound (`R_ZBS_star_gt`, L4104):**
   ```lean
   theorem R_ZBS_star_gt : (64628315 : ℝ) / 100000000 < R_ZBS_star
   ```
   Witnessed by the explicit 3-point rational configuration `zbsWitness` (L3884–L3904) via directly proved closed forms `zbs_I1_eq`, `zbs_I2_eq`, `zbs_J1_eq`, `zbs_J2_eq` and kernel-verified rational `exp`/`log2` bounds.

4. **Theorem 3 — Certified Dual Upper Bound (`theorem_3_dual_bound`, L4864; `C_sym_le_bound`, L4878):**
   ```lean
   theorem theorem_3_dual_bound :
       ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
         S_sym lam0 cPoly a b ≤ (63914 : ℝ) / 100000

   theorem C_sym_le_bound : C_sym ≤ (63914 : ℝ) / 100000
   ```
   Uses `lam0 = 103 / 1250`, `cPoly u = -279/5000 - 18389/10000 * u + 503/400 * u^2`, symmetry `S_sym_comm`, and an exhaustive dyadic cover `rootTree` over the closed triangle `0 ≤ a ≤ b ≤ 1` (`coverTree_sound`, `tree_ok`, `hTree_ok`, `eTree_ok` all checked by pure kernel `rfl`).

5. **Headline Theorem (`FE202.fe202_main`, L4888–L4896):**
   ```lean
   theorem fe202_main :
       C_sym ≤ (63914 : ℝ) / 100000 ∧
       (63914 : ℝ) / 100000 < (64628315 : ℝ) / 100000000 ∧
       (64628315 : ℝ) / 100000000 ≤ R_ZBS_star ∧
       C_sym < R_ZBS_star
   ```
   Completely unconditional (zero extra hypotheses), directly certifying $C_{\mathrm{sym}} \le 0.63914 < 0.64628315 \le R_{\mathrm{ZBS}}^*$ and strict separation $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ (margin $> 0.007143$ bits).

---

## 4. Issues Found

**None.** No soundness flaws, specification mismatches, axiom leaks, off-by-one bugs, or hidden restrictions were found. Verdict: **`ACCEPT`**.
