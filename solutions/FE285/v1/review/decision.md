# FE285 · Review decision

**Full answer to the listed question (disproof). Human technical review pending.**

No polynomial-time approximation scheme (PTAS) exists for costly two-sided matching (FE-285): there is an absolute rational constant $\varepsilon_0 \in (0, 1)$ such that, even on simple undirected graphs of maximum degree $5$ with one-sided inspection ($c_{e,2} = 0$, $X_{e,2} \equiv 0$) and nonnegative two-point distributions ($X_{e,1} \in \{0, w_e\}$), no polynomial-time algorithm can output a feasible (possibly randomized) policy with polynomial online execution time per history attaining $(1 - \varepsilon_0)\mathrm{OPT}$ unless $\mathrm{NP} = \mathrm{RP}$ (implying $\mathrm{NP} \subseteq \mathrm{BPP}$ and polynomial-hierarchy collapse to $\Sigma_2^p$), and no deterministic polynomial-time algorithm can approximate the scalar optimum $\mathrm{OPT}$ within $(1 - \varepsilon_0)$ unless $\mathrm{P} = \mathrm{NP}$. The intermediate reduction simultaneously proves the same APX-hardness for free-order, unlimited-patience weighted Query-Commit Stochastic Matching.

## What to check

In [Solution.lean](../lean/Solution.lean), two headline theorems—`FE285.fe285_disproof` (from $(\gamma, \beta)$-Gap Cubic MAX-IS) and `FE285.fe285_disproof_from_e3sat` (self-contained from $\mathrm{Gap\text{-}MAX\text{-}E3SAT}(B)$ via Proposition 5)—jointly certify all mathematical components without vacuous quantification:

- **Absolute constant quantification and restricted subclass:** `ε₀ ∈ (0, 1)`, dyadic precision `k ≥ 3` (`δ = (1/2)^k`), threshold ratio `uYES > 0`, and repetition count `T ≥ 2` are quantified strictly outside all cubic graphs `K` (and outside all `m ≥ 1`, `Φ : E3CNF m B`). The hard instances `I = gkFE K δ ...` have exact linear dimensions (`10|V_K|` / `600 B m` vertices, `12|V_K|` / `720 B m` edges), maximum degree `≤ 5`, one-sided inspection (`cost = 0`, `prize = dirac 0` on secondary darts), and nonnegative prize supports.
- **Exact `OPT_FE285` and product-independence fidelity:** `expectedPayoff_eq_product_expectation` certifies that recursive tree expectation equals the exact product-distribution expectation over all `2|E|` darts; `OPT_FE285` is proved to be attained by a deterministic policy (`exists_det_eq_OPT_FE285`) and to upper-bound every unrestricted behavioral randomized adaptive policy `RandFEPolicy I ∅` (`expectedPayoff_le_OPT_FE285`).
- **Stage 1 exact Query-Commit embedding (`Theorem 2`):** `opt_fe285_embed_eq` proves `OPT_FE285 I = η * OPT_QC` with zero multiplicative gap loss, and the computable online conversion `feToQCRoot` satisfies `expectedPayoff ≤ η * expectedQC` for every `RandFEPolicy`.
- **Stage 2–3 strict gap and one-sided-error `RP` extraction (`Theorems 3–4`, `Proposition 5`, `Theorem 1`):** Certifies `U ≤ OPT_FE285 I` on YES instances and strict `OPT_FE285 I < (1 - ε₀) * U` on NO instances; maintains the sample-path independent-set invariant `K.IsIndepSet (goodSet st)` on every branch of every `RandQCPolicy`, yielding exact zero false positives (`q = 0`) on NO instances and constant-run pure-`ℚ` amplification (`(γ - β) / 4 ≤ q` or `ρ / (240 B) ≤ q` and `1/2 < 1 - (1 - q)^T`) on YES instances.

**Formalization scope notes (non-blocking, recorded in [scope.md](scope.md)):**
1. Standard complexity-class and runtime metatheory (polynomial-time Turing machines, `P`, `NP`, `RP`, and the PCP Theorem) is not formalized in Mathlib and sits at the meta-level above `fe285_disproof` and `fe285_disproof_from_e3sat`. Every mathematical ingredient required for that bridge—constant dyadic `δ = (1/2)^k` (exact `k`-bit sampling, `O(1)` edge bit length, `O(log n)` bit length for `η`), fully computable reduction and extraction functions (`GK`, `gkFE`, `feToQCRoot`, `stepState`, `goodSet`), exact linear graph sizes, strict OPT separation, zero false positives, and `1/2 < 1 - (1 - q)^T`—is formally proved. (All 10 `noncomputable` declarations reside strictly on the optimal-value specification and completeness-witness side.)
2. `RandFEPolicy.rand` uses finite rational branching weights (`Fin k → ℚ`), which strictly covers every polynomial-time randomized policy (dyadic coin-flip weights `⊂ ℚ`), while `OPT_FE285` already equals the exact supremum over arbitrary distributions on the finite deterministic policy space.
3. For safe edges (`p = 1`), `embedInstance` uses `FinRatDist.twoPoint 1 1` (`support = {0, 1}`, `prob 0 = 0`, `prob 1 = 1`), a valid explicit finite rational distribution with nonnegative support and identical expectation/probability behavior to `dirac 1`.
4. In `fe285_disproof_from_e3sat`, the cubic graph's vertex type `V_K` is existentially quantified because iterative vertex splitting uses `V ⊕ Fin 2`; each transformation step is explicit and elementary (`O(Bm)` size), and `fe285_disproof` constructs `I = gkFE K δ ...` directly as a computable function of `K`.

Independent reviews: mathematical and exact-rational Python audit verdict `verified` / `full` / `novel`, and independent Lean fidelity and scope review verdict `ACCEPT` ([scope.md](scope.md)).

## Prior work

Bowers and Waggoner (*Matching with Nested and Bundled Pandora Boxes*, November 2024 revision, `arXiv:2406.08711v2`, §6.1 Open Problem 1, p. 20) proved a constant-factor approximation (Theorem 1) and explicitly asked whether Pandora's Matching Problem admits a PTAS or is APX-hard; Chawla, Christou, and Dang (August 2025, `arXiv:2508.20246`) gave constant-factor guarantees in a related model without resolving PTAS vs. APX-hardness. Earlier work on one-sided Pandora's Box matching (Kleinberg–Waggoner–Weyl 2016; Singla 2018), Query-Commit stochastic matching offline gaps (Chen et al. 2009; Costello–Tetali–Tripathi 2012; Gamlath–Kale–Svensson 2019), and fixed-order online stochastic matching hardness (Papadimitriou–Pollner–Saberi–Wajc 2021) did not establish APX-hardness for free-order Query-Commit matching or FE-285; Alimonti–Kann (2000) and Berman–Karpinski (1999) supply APX-completeness of cubic MAX-IS. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`6,789` lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `301ed3485ecf37400ac35692290f9d7e40b854e8b0ea787d59626d02f9d5ccfd`
- `.olean` SHA-256 · `8370ddc91e341e8ddb709cf480a1d495b9efa3a59014a79e42c4221771693187`
- Reported axioms (both printed headline theorems) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-24T08:08:11Z`, `compile_seconds: 3252.99`, `replay_seconds: 15.55`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-24T08:10:08Z`, `compile_seconds: 60.92`, `replay_seconds: 4.77`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, `set_option`, `sorryAx`, `lcProof`, `macro`, `elab`, or `syntax`
- Auxiliary exact-arithmetic audit (`verify.py`) · 7/7 test suites passed in pure Python stdlib `fractions.Fraction` (`-W error`, exit code `0`, zero floating-point arithmetic), plus independent exact-rational verification of condition (1) sharpness on a $(10, 12, 10)$ path, full two-sided MDP equality on a $1{:}100$ star and non-bipartite $K_3$ with pendant edge, and exact DP policy-tree audits on $G(K_3)$, $G(P_3)$, and $G(K_2)$

No automated blind-reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies the named Lean declarations against the three standard Lean axioms only; the complexity-class conclusions (`P ≠ NP`, `NP ≠ RP`) combine the formalized constant-gap and exact-extraction theorems with standard complexity theory (the PCP Theorem / NP-hardness of Gap Cubic MAX-IS and `Gap-MAX-E3SAT(B)`). No live web search was executed during the zero-network review; literature status relies on the local `impact109.csv` rescan record (as of 2026-12-21) and the cited papers. Economic interpretation, presentation, and literature comparison remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
