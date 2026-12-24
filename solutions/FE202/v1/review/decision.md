# FE202 · Review decision

**Full answer to the listed question (strict inequality proof). Human technical review pending.**

The operational symmetric capacity $C_{\mathrm{sym}}$ of Blackwell’s binary multiplying channel is **strictly smaller** than the exact Zhang–Berger–Schalkwijk (1986) / Hekstra–Willems (1989) dependence-balance outer bound supremum $R_{\mathrm{ZBS}}^*$:
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;\le\; \frac{63914}{100000} \;<\; \frac{64628315}{100000000} \;\le\; R_{\mathrm{ZBS}}^*, \qquad R_{\mathrm{ZBS}}^* - C_{\mathrm{sym}} \;>\; 0.007143 \text{ bits/use}.$$
The proof establishes a genie-free single-letter symmetric-pair converse ($C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^*$), certifies $R_{\mathrm{sym\text{-}pair}}^* \le \frac{63914}{100000}$ via an explicit 4-parameter rational dual certificate and an exhaustive dyadic convexity-chord cover, and witnesses $R_{\mathrm{ZBS}}^* > \frac{64628315}{10^8}$ via an explicit 3-point rational configuration.

## What to check

In [Solution.lean](../lean/Solution.lean), the unconditional headline theorem `FE202.fe202_main` certifies all four inequalities jointly with zero extra hypotheses:
```lean
theorem fe202_main :
    C_sym ≤ (63914 : ℝ) / 100000 ∧
    (63914 : ℝ) / 100000 < (64628315 : ℝ) / 100000000 ∧
    (64628315 : ℝ) / 100000000 ≤ R_ZBS_star ∧
    C_sym < R_ZBS_star
```
Inspect the supporting chain verified in [scope.md](scope.md):

- **Exact operational & ZBS fidelity:** `BMCCode`, causal `yPrefix` (strictly past outputs `0, ..., k - 1`, zero lookahead or off-by-one), `codeDist` (independent equiprobable messages), `errorProb`, `symRate`, and `C_sym` match the specification verbatim in base-2 bits (`log2`, `negMulLog2`, `h`, with `h (1/2) = 1`); `C_sym` is non-vacuous (`achievableSymRate_zero`) and every single blocklength-$n$ code with `errorProb c ≤ 1/2` satisfies the uniform Fano converse `code_symRate_le_R_sym_pair_star`. Likewise, `ZBSConfig`, `zbsP0` (with `0/0 ↦ 0`), `zbsBProb`, `zbsJoint`, `zbsObj`, and `R_ZBS_star` match the specification verbatim and `zbsObj` is bounded above by `1`.
- **Genie-free symmetric-pair converse & duality:** `C_sym_le_R_sym_pair_star` proves $C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^*$ from exact Cartesian-product conditional independence (`lemma_4_1_Z1`, `lemma_4_1_Z2`), tower identities (`lemma_4_2_A`, `lemma_4_2_tower_A`), and coupled output/input entropy bounds (`lemma_4_3_out_1`, `lemma_4_3_in_2`); `R_sym_pair_star_le_dual` proves the symmetrized Lagrange dual upper bound for arbitrary $\lambda \in [0, 1]$ and $c : \mathbb{R} \to \mathbb{R}$.
- **Pure-kernel dual & witness certificates:** `theorem_3_dual_bound` and `C_sym_le_bound` certify $S_{\lambda_0, c}(a, b) \le \frac{63914}{100000}$ on $[0, 1]^2$ for $\lambda_0 = \frac{103}{1250}$ and $c(u) = -\frac{279}{5000} - \frac{18389}{10000}u + \frac{503}{400}u^2$ via an exhaustive dyadic cover `rootTree` over $\{0 \le a \le b \le 1\}$; `R_ZBS_star_gt` certifies $\frac{64628315}{10^8} < R_{\mathrm{ZBS}}^*$ at the explicit 3-point rational configuration `zbsWitness`. All computational checks (`ln2_lo_check`, `ln2_hi_check`, eight `zbsWitness` entropy checks, `hTree_ok`, `eTree_ok`, `tree_ok`) are discharged by pure kernel definitional equality (`rfl`), with zero dependence on `native_decide`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

Independent reviews: adversarial mathematical and exact-rational Python audit verdict `verified` / `complete` / `high`, and independent Lean fidelity and scope review verdict `ACCEPT` with zero issues ([scope.md](scope.md)).

## Prior work

Shannon (1961, p. 353) introduced Blackwell’s binary multiplying channel with inner bound $\approx 0.61695$ and outer bound $\log_2\frac{1+\sqrt{5}}{2} \approx 0.69424$ bits. Schalkwijk (1982, 1983) and Schalkwijk et al. (1995) improved achievable symmetric rates to $\approx 0.63056$–$0.63072$ bits. Zhang, Berger, and Schalkwijk (1986) introduced the auxiliary-bit outer bound and Hekstra (1988) / Hekstra and Willems (1989, §VI, pp. 44–53) framed it as the adaptive-parallel-channel dependence-balance bound $R_{\mathrm{ZBS}}^* \approx 0.64628315$ bits. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`4,900` lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `adf29c1655113626aff482f9ba9b054ba265d109134bd1301a99797d54f6a11e`
- `.olean` SHA-256 · `0fbd89bb4db687b286d0da2cbaee55a4865b003e35ee3b5e6be60b656f29dd81`
- Reported axioms (`FE202.fe202_main`) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-24T18:35:45Z`, `compile_seconds: 42.35`, `replay_seconds: 12.58`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-24T18:38:41Z`, `compile_seconds: 30.49`, `replay_seconds: 9.88`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, `set_option`, `lcProof`, `csimp`, or custom macros/elaborators; all rational certificate checks proved by pure kernel `rfl`
- Auxiliary exact-arithmetic audit (`verify.py`) · pure Python stdlib `fractions.Fraction` (zero floating-point operations in any bound or assertion), exited `0` in `1.77–1.88 s`, certifying $R_{\mathrm{ZBS}}^* \in [0.646283152424, 0.646283963857]$ (548 dyadic boxes for upper bound) and $R_{\mathrm{sym\text{-}pair}}^* \in [0.639082780447, 0.639139302037]$ (755 dyadic boxes for dual upper bound, explicit 3-level primal witness); independently stress-tested against 200 random/degenerate adaptive codes, Schalkwijk’s 1982 renewal scheme, 600+ 80-digit `Decimal` transcendental checks, and 18,875 box sample points

No automated blind-reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies `FE202.fe202_main` (proving $C_{\mathrm{sym}} \le 0.63914 < 0.64628315 \le R_{\mathrm{ZBS}}^*$ and $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$) unconditionally against the three standard Lean axioms only. The supplementary tightness bounds $R_{\mathrm{ZBS}}^* < 0.646284$ (Theorem 1B) and $R_{\mathrm{sym\text{-}pair}}^* > 0.6390827$ (Theorem 4)—neither of which is required for the strict separation $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$—are certified in exact rational arithmetic (`verify.py`) rather than Lean. No live web search was executed during the zero-network review; literature comparison relies on the FrontierEcon catalog metadata and cited papers. Presentation, interpretation, and literature attribution remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
