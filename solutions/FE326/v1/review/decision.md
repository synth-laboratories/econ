# FE326 · Review decision

**Full answer to the listed question (proof). Human technical review pending.**

We establish a **Complete Three-Regime Trichotomy** determining the exact necessary and sufficient combinatorial conditions on a finite verifiable-disclosure (evidence) structure $(\Theta, E, M)$ for commitment to have zero value ($V_{\mathrm{commit}} = V_{\mathrm{PBE}}$) across the preference hierarchy of single-sender, single-receiver evidence games. Contrary to the informal expectation that an intermediate order-theoretic relaxation of normality governs single-sender commitment equivalence, **normality is neither necessary in Regime I nor sufficient in Regimes II and III**:

1. **Regime I ($\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$, including all binary-action games $|A| = 2$ with arbitrary state-dependent $(u_S, u_R)$ and all 1D compact-interval concave-receiver games with bidirectional affine sender $u_S(\theta, a) = s(\theta)a + c(\theta)$):** $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ holds unconditionally for **every** finite evidence structure $(\Theta, E, M)$ (normal or non-normal) and every full-support prior $\mu \in \Delta^\circ(\Theta)$.
2. **Regime II (all five common-ordinal classes beyond 1D concavity: $\mathcal{U}_{\mathrm{SI}}$ for finite $|A| \ge 3$, $\mathcal{U}_{\mathrm{multi\text{-}proj}}$, $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$ on $[-1, 1]^d$ for $d \ge 2$, $\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$, $\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$):** $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ holds iff $(\Theta, E, M)$ satisfies **$\mathsf{(C_{\mathrm{SI}})}$** (every connected component $C = (\Theta_C, E_C)$ of $G_M$ has $|E_C| = 1$ or a singleton-support message for every $\theta \in \Theta_C$), with prior-quantifier invariance ($\forall \mu \in \Delta^\circ(\Theta) \iff \exists \mu \in \Delta^\circ(\Theta)$).
3. **Regime III ($\mathcal{U}_{\mathrm{all}}$ for finite $|A| \ge 3$ and $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ on $[0, 1]$):** $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ holds iff $(\Theta, E, M)$ satisfies **$\mathsf{(C_{\mathrm{all}})}$** (every connected component $C$ has $|\Theta_C| = 1$ or $|E_C| = 1$), again with prior-quantifier invariance.
4. **Proposition 4 (Pure-sender vs. mixed PBE in Regime I):** Even on a 4-type normal structure with a grand no-evidence message ($\mathcal{F}_4$), pure-sender PBEs strictly underperform commitment ($V_{\mathrm{pure\text{-}PBE}} = 0 < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$), whereas laminarity always yields a constructive pure-sender PBE attaining $V_{\mathrm{commit}}$.

## What to check

In [Solution.lean](../lean/Solution.lean), the unified headline theorem `FE326.fe326_main` (together with standalone theorems `theorem1_regime1_universal`, `theorem1_binary_arbitrary`, `theorem1_1D_interval_concave`, `theorem2_regime2_iff_CSI`, `theorem3_regime3_iff_Call`, and `prop4_pure_vs_mixed_pbe`) formalizes the complete specification verbatim:
```lean
theorem FE326.fe326_main :
    -- 1. Strict Hierarchy: (C_all) ⊂neq (C_SI) ⊂neq Normal ⊂neq All
    --    with explicit witnesses exCSI_not_Call, exNormal_not_CSI, exAll_not_Normal
    ... ∧
    -- 2. Theorem 1 (Regime I: U_{1D-aff-conc} & arbitrary binary-action corollary on Bool)
    ... ∧
    -- 3. Theorem 2 (Regime II: exact iff (C_SI) across all 5 classes + prior invariance ∀μ ↔ ∃μ)
    ... ∧
    -- 4. Theorem 3 (Regime III: exact iff (C_all) across U_all and U_1D_quad_bias + prior invariance)
    ... ∧
    -- 5. Proposition 4 (F3_normal V_pure_PBE = ⊥, F4_normal V_pure_PBE = 0 < 1, laminar V_pure_PBE = V_commit)
```
Inspect the supporting chain verified in [scope.md](scope.md):

- **Exact model & specification fidelity:** `EvidenceStruct` (finite `Θ, E`, `nonempty_M`, `effective`, allowing duplicate messages and disconnected components), `FullSupportPrior`, exact Borel `ProbMeas A` expectations (`expU` with formally proved linearity, monotonicity, unique-max extraction, and `jensen_concave_Icc`), `IsSenderBR`/`IsCommitProfile`, `IsPBE` (exact mixed-sender, mixed-receiver PBE with admissible beliefs `supp(β(· | e)) ⊆ Minv e` on and off path, Bayes' rule on path, and receiver sequential rationality against all `ν : ProbMeas A`), `IsPurePBE`, and `V_commit`/`V_PBE`/`V_pure_PBE` in `EReal` match the problem specification verbatim with zero hidden weakening.
- **Strict combinatorial hierarchy & Structural Obstruction Lemma:** `SatisfiesCall`, `SatisfiesCSI`, `IsNormal`, `IsLaminar`, inclusions `satisfiesCall_imp_satisfiesCSI` and `satisfiesCSI_imp_isNormal`, witnesses `exCSI_not_Call`, `exNormal_not_CSI`, `exAll_not_Normal`, Lemma 2.1 (`structural_obstruction`, both Case 1 and Case 2), and Averaging Principle (A) (`averaging_principle`).
- **Complete proofs across all three regimes & Proposition 4:** Theorem 1 (`InRegime1`, clamping, credible-range realizability, interior and boundary `conic_farkas` via `EconCSLib.Math.LinearAlgebra.Farkas`, plus non-vacuity via `theorem1_binary_arbitrary` and `theorem1_1D_interval_concave`); Theorem 2 (`sufficiency_CSI` and all five necessity constructions, including fixed-cube rescaling `Cube d = [-1, 1]^d` for `d ≥ 2` and extra-action padding for `|A| > 3`); Theorem 3 (`theorem3_U_all` and `theorem3_U_1D_quad_bias` across both cases with explicit off-component assignment); and Proposition 4 (`F3_normal`, `F4_normal` ruling out mixed receiver actions directly, and `laminar_pure_pbe_eq_commit` via layer-cake peeling).

Independent reviews: mathematical and exact-rational Python audit verdict `verified` / `complete` / `novel` (including independent stress-testing of Theorem 1, direct all-PBE solving, and 406-hypergraph adversarial fuzzing of Lemma 2.1), and independent Lean fidelity and scope review verdict `ACCEPT` ([scope.md](scope.md)).

## Prior work

Glazer and Rubinstein (*Econometrica* 2004; *JET* 2006) established zero value of commitment for binary persuasion games with state-independent senders; Bull and Watson (*JET* 2007) formalized hard-evidence normality; Sher (*Games and Economic Behavior* 71(2), 2011, 409–419) identified receiver concavity in state-independent $u_S$ as the driving mechanism; Hart, Kremer, and Perry (*AER* 2017) and Ben-Porath, Dekel, and Lipman (*Econometrica* 87(2), 2019, 529–566) proved zero value of commitment under normal evidence structures and simple single-dimensional or monotone preferences; and Rappoport (2024) studied verifiable-disclosure mechanisms under evidence structures. No matching complete necessary-and-sufficient characterization for general non-normal or multidimensional single-sender evidence games was located as of 2026-12-25. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`8,114` lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with byte-identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `d488851067b6084daef847d1ba9cfca89e68a5bf34e8355a10bc7eec4893f6b1`
- `.olean` SHA-256 · `95b4b27707ae272a9ff05da535866d2327acb035d1720b91fd5da205c1a2bcdc`
- Reported axioms (`FE326.fe326_main` and all 9 independently audited core theorems) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-25T08:50:05Z`, `compile_seconds: 40.47`, `replay_seconds: 8.71`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-25T08:52:01Z`, `compile_seconds: 60.89`, `replay_seconds: 10.05`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · 0 occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, or `opaque`; `check_lean.py` fixture screen passed cleanly; zero custom axioms (including transitively through `EconCSLib.Math.LinearAlgebra.Farkas`)
- Auxiliary exact-arithmetic audit (`verify.py`) · `2,152` exact `fractions.Fraction` verification cases (exit code `0`, `1.504s`) covering hierarchy counts, exact rational PBE reconstruction on non-normal structures, sufficiency/necessity checks across all classes, and `896/896` constructive laminar pure-sender PBEs, supplemented by independent adversarial tests (60 non-normal kinked/bidirectional Theorem 1 trials, direct all-PBE verification, and 406 random non-$\mathsf{(C_{\mathrm{SI}})}$ hypergraphs for Lemma 2.1)

No automated blind-reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies `FE326.fe326_main` and all standalone theorems unconditionally against the three standard Lean axioms only. Two minor non-blocking cosmetic points are documented in [scope.md](scope.md): `fe326_main`'s Regime I clause carries an unused `[MeasurableSingletonClass A]` typeclass assumption (not required by standalone `theorem1_regime1_universal` and satisfied by all standard finite/Borel spaces), and `theorem1_1D_interval_concave` is proved standalone rather than restated inside `fe326_main` (where it is implied by the `InRegime1` clause). The auxiliary best-response-only remark ($A = \mathrm{conv}\{v(\theta)\}$ on 3-type normal Dye) and deduplicated $|\Theta| \in \{2, 3\}$ catalog counts are verified algebraically and computationally rather than in Lean; neither is required for `fe326_main`. Multi-sender evidence games ($N \ge 2$), fixed-utility instance-level equivalence, and forbidden-subhypergraph characterization of pure-sender PBE beyond laminarity lie outside the single-sender scope of FE-326. Literature status reflects publicly indexed sources as of 2026-12-25. Presentation, economic interpretation, and literature attribution remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
