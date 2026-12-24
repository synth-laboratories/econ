# FE284 · Review decision

**Full answer to the listed question (disproof). Human technical review pending.**

No fully polynomial-time approximation scheme (FPTAS) exists for Pandora's Box with Optional (Nonobligatory) Inspection (PBNI): exact optimization is **strongly NP-hard** via a polynomial-time reduction from CLIQUE producing $N = O(n_0^2)$ boxes with polynomially bounded rational prizes, probabilities, and inspection costs and an explicit $\Omega(1/\mathrm{poly}(n_0))$ relative optimum gap. Consequently, no (deterministic or randomized) $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm can output a (possibly randomized) feasible executable policy with polynomial online work per history attaining $\ge (1-\varepsilon)\mathrm{OPT}$ unless $\mathrm{NP} = \mathrm{RP}$ (implying $\mathrm{NP} \subseteq \mathrm{BPP}$ and polynomial-hierarchy collapse to $\Sigma_2^p$), and no deterministic $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm can output a $(1-\varepsilon)$-optimal deterministic policy or a $(1\pm\varepsilon)$ value estimate unless $\mathrm{P} = \mathrm{NP}$.

## What to check

In [Solution.lean](../lean/Solution.lean), the headline theorem `FE284.fe284_disproof` (quantified over arbitrary `{n0 : ℕ} (G0 : Graph n0) (k : ℕ)` with `cfg := regularize G0 k`) jointly certifies four non-vacuous components:

- **Strong NP-hardness and polynomial bit complexity:** `cfg.inst` has polynomially bounded box count, support size, rational numerators/denominators (`maxRatBound (90000 * cfg.n ^ 15)`), binary input length (`bitLen ≤ 1000 * cfg.n ^ 3 * (Nat.log 2 cfg.n + 2)`), and accuracy parameter (`0 < cfg.eps < 1`, `1 / cfg.eps ≤ 10^9 * cfg.n^24`).
- **Exact `OPT` fidelity:** `OPT` is verified from first principles to equal the exact supremum (and attained deterministic maximum) over all unrestricted history-dependent adaptive decision trees (`DetPolicy`) and all finite-rational randomized policies (`evalDet_le_OPT`, `exists_opt_detPolicy`, `evalRand_le_OPT`), with Lemmas 1–3 proved without assumptions.
- **Value gap:** `G0.HasClique k → tauMid + 4 * eps * OPT ≤ OPT` and `¬ G0.HasClique k → OPT ≤ tauMid - 4 * eps * OPT` (with `OPT ≥ 10M + 10 ≥ 30 > 0`).
- **All-zeros witness extraction and three complexity corollaries:** Single-run online simulation on the all-zeros realization (`extractsClique`) succeeds with probability `0` on NO instances, `1` for deterministic `(1 - ε)`-optimal policies on YES instances, and `> 7/8` for arbitrary finite-rational randomized `(1 - ε)`-optimal policies on YES instances (plus fixed vertex projection back to `G0` in the nontrivial regime). This directly yields:
  - `FE284.fe284_value_fptas_decides_clique` (two-sided `(1 ± ε)` value FPTAS decides CLIQUE via `tauMid`);
  - `FE284.fe284_det_policy_fptas_decides_clique` (one-sided `(1 - ε)` deterministic-policy FPTAS decides CLIQUE via `extractsClique`);
  - `FE284.fe284_rand_policy_fptas_rp_decides_clique` (randomized algorithm succeeding w.p. `≥ 2/3` over `Ω_alg` and outputting randomized policies over `Ω_pol` achieves exact one-sided RP error: acceptance prob `> 7/12` on YES and `0` on NO).

**Formalization scope notes (non-blocking, recorded in [scope.md](scope.md)):**
1. Standard complexity-class metatheory (Turing-machine runtime, `P`, `NP`, `RP`, NP-completeness of CLIQUE) is not formalized in Mathlib; `Solution.lean` formalizes the complete mathematical core of the reduction, explicit polynomial bounds, and exact decision/RP-extraction corollaries.
2. `RegInstance.edgeEquiv` uses `Fintype.equivFinOfCardEq` (mathematically equivalent to lexicographic edge ordering), making `cfg.inst` and `cfg.tauMid` `noncomputable` in Lean; the explicit polynomial-time closed form of `W cfg.inst Finset.univ 0` inside `tauMid` is independently proved in `W_insert_backup_eq`, and policy extraction does not depend on `tauMid`.
3. Randomized policies are formalized as finite rational mixtures over `DetPolicy`, which exactly models polynomial-online-work randomized executable policies; because the `OPT` bound and bad-policy suboptimality margin hold pointwise for every deterministic policy, the Markov extraction bound extends verbatim to arbitrary probability spaces.

Independent reviews: mathematical and exact-rational Python audit verdict `verified` / `full` / `novel`, and independent Lean fidelity and scope review verdict `ACCEPT` ([scope.md](scope.md)).

## Prior work

Fu, Li, and Liu (2022/2023), *Pandora Box Problem with Nonobligatory Inspection: Hardness and Approximation Scheme* (STOC 2023, `arXiv:2207.09545v2`, §5, p. 14), proved weak NP-hardness (Theorem 3.2) and a PTAS (Theorem 4.5) while explicitly leaving the existence of an FPTAS open; Beyhaghi and Cai (STOC 2023, `arXiv:2207.09622`) independently established optimal policy structure and a PTAS without ruling out an FPTAS. Weitzman (1979), Kleinberg–Waggoner–Weyl (2016), Doval (2018), and Beyhaghi–Kleinberg (2019) supply the underlying search and optional-inspection foundations. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`5,920` lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `ff94cd4970e4f81a162ecd64c7bd8ed7b9a1e0325c8d2b8814fdce2c9b2cf102`
- `.olean` SHA-256 · `3f7e10a30fbdd9546896962ab1834d692e059833d98e2e9275339e080b7ff08a`
- Reported axioms (all 4 printed headline theorems) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-24T06:58:54Z`, `compile_seconds: 25.56`, `replay_seconds: 4.04`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-24T07:01:00Z`, `compile_seconds: 34.36`, `replay_seconds: 5.63`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, `set_option`, or custom syntax/macros
- Auxiliary exact-arithmetic audit (`verify.py`) · 5/5 test groups passed in pure Python stdlib `fractions.Fraction` (`-W error`, exit code `0`, unrestricted exact Bellman DP matched closed form identically), plus independent audit of 7 boundary regular instances ($2K_2, 3K_2, C_4, K_4$) and 980 fuzzed regularization graphs

No automated blind-reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies the named Lean declarations against the three standard Lean axioms only; the complexity-class conclusions (`P ≠ NP`, `NP ≠ RP`) combine the formalized polynomial bounds and decision/RP corollaries with standard complexity theory (NP-completeness of CLIQUE). No live web search was executed during the zero-network review; literature status relies on the local `impact109.csv` rescan record (as of 2026-12-21) and the cited papers. Economic interpretation, presentation, and literature comparison remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
