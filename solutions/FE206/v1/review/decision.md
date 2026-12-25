# FE206 · Review decision

**Full answer to the listed question (disproof). Human technical review pending.**

No polynomial-time on-the-fly sampler for exact optimal Bayesian persuasion with independent non-identical actions exists under standard complexity separations. An explicit deterministic polynomial-time parsimonious reduction maps any strict $3$-CNF formula $\phi$ on $v \ge 1$ variables and $c \ge 1$ clauses and any counting threshold $1 \le K \le 2^v$ to a $[0, 1]$-normalized persuasion instance $\tilde{I}$ with $n = 2v + 2c + 2$ actions, at most $5$ types per action, and an explicit probe profile $\theta^*$ of constant prior probability $p(\theta^*) \ge \frac{1}{16}$ such that **every** exact optimal persuasive policy $\varphi^*$ satisfies $\varphi^*_0(\theta^*) = 1$ if $\#\mathrm{SAT}(\phi) \ge K$ and $\varphi^*_0(\theta^*) = 0$ if $\#\mathrm{SAT}(\phi) < K$. Consequently, a worst-case polynomial-time exact sampler (single-stage or two-stage) implies $\mathrm{P} = \mathrm{PP}$ (hence $\mathrm{P} = \mathrm{NP} = \mathrm{PH}$) and $\mathrm{FP} = \#\mathrm{P}$; an expected polynomial-time (Las Vegas) exact sampler implies $\mathrm{PP} \subseteq \mathrm{ZPP}$ and $\#\mathrm{P} \subseteq \mathrm{FZPP}$; and either a prior-average TV-close sampler within $\frac{1}{32} - \frac{1}{\mathrm{poly}(|\tilde{I}|)}$ of an exact optimal policy (even on random draws $\theta \sim p$) or a weakly-polynomial $\mathrm{poly}(|\tilde{I}|, \log(1/\epsilon))$-time $\epsilon$-optimal, $\epsilon$-persuasive sampler implies $\mathrm{PP} \subseteq \mathrm{BPP}$ (hence $\mathrm{PH} \subseteq \mathrm{BPP}$) and $\#\mathrm{P} \subseteq \mathrm{FBPP}$.

## What to check

In [Solution.lean](../lean/Solution.lean), the headline theorem `FE206.fe206_disproof` (quantified over arbitrary `{v c : ℕ} (hv : 1 ≤ v) (hc : 1 ≤ c) (φ : Strict3CNF v c) {K : ℕ} (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ v)` with `I := reduce3SAT φ K`, `θstar := thetaStar3SAT φ K`, `k := 2 * v + 2 * c`, `A := totalWeight (threeSatWeights φ)`) jointly certifies five non-vacuous components:

- **Explicit model validity, $[0, 1]$-normalization, and polynomial binary encoding size:** `I.IsNormalized`, `I.numActions = k + 2`, `∀ i, I.numTypes i ≤ 5`, `A ≤ 10 ^ (v + c)`, and `I.encodingSize ≤ 15 * (k + 2) * (4 * k * natBitLen (8 * k) + 56 * (v + c) + 188)`.
- **Constant probe probability and non-vacuity:** `(1 / 16 : ℝ) ≤ I.priorProb θstar` and `∃ ψ : Policy I, I.IsOptimal ψ` (proved unconditionally via compactness of the persuasive polytope and full-information receiver best-response feasibility).
- **Exact optimal-face pinning (Theorem 1):** For every `ψ : Policy I` with `I.IsOptimal ψ` (where `IsPersuasive` encodes conditional-expectation obedience on positive-probability recommendations verbatim, proved equivalent to the $n(n-1)$ linear IC inequalities in `isPersuasive_iff_linear`, and strong duality is proved from first principles via `geometric_hahn_banach_compact_closed`), `K ≤ satCount φ → ψ 0 θstar = 1` and `satCount φ < K → ψ 0 θstar = 0`.
- **Prior-average TV-close separation (Theorem 2):** For every valid `ψhat` and optimal `ψstar` with `I.priorAvgTV ψhat ψstar ≤ 1 / 32 - δ`, `K ≤ satCount φ → 1 / 2 + 16 * δ ≤ ψhat 0 θstar` and `satCount φ < K → ψhat 0 θstar ≤ 1 / 2 - 16 * δ`.
- **Weakly-polynomial bicriteria separation (Theorem 3):** For every `γ ≥ 0`, `I.IsApproxPersuasive γ ψ`, `I.IsApproxOptimal η ψ` with `η + 2104 * k * A * γ ≤ tau k A`, `K ≤ satCount φ → 3 / 4 ≤ ψ 0 θstar` and `satCount φ < K → ψ 0 θstar ≤ 1 / 4`.
- **Single-tape exact sampler corollary (`FE206.fe206_exact_sampler_decides_3sat_threshold`):** For any finite probability space `(Ω, w)` (modeling single-stage or two-stage finite-precision randomized samplers) whose induced distribution implements an exact optimal persuasive policy of `reduce3SAT φ K`, every positive-probability random tape `ω₀` (`0 < w ω₀`) satisfies `sampler ω₀ (thetaStar3SAT φ K) = 0 ↔ K ≤ satCount φ`.

Also inspect the standalone formalized theorems `FE206.theorem1_exact_separation`, `FE206.theorem2_tv_separation`, `FE206.theorem3_bicriteria_separation`, and `FE206.lemma5_parsimonious_3sat_to_subsetSum`.

**Formalization scope notes (non-blocking, recorded in [scope.md](scope.md)):**
1. Standard complexity-class metatheory (Turing-machine runtime, `P`, `NP`, `PP`, `#P`, `ZPP`, `BPP`, Toda's theorem, and parsimonious Cook–Levin / clause-padding reduction to `Strict3CNF`) is not formalized in Mathlib; `Solution.lean` formalizes the complete mathematical reduction, explicit polynomial binary encoding-size bound, optimal-face pinning, TV/bicriteria separations, and single-tape exact sampler decision equivalence.
2. As noted in the research writeup, the reduction uses binary-encoded rationals of bit-length $O(k \log k + \log A)$ (matching the specification's explicit finite rational marginals and polynomial-in-encoded-size runtime); unary-encoded / strongly hard persuasion remains open.

Independent reviews: adversarial mathematical and exact-rational Python audit verdict `verified` / `complete` / `novel`, and independent Lean fidelity and scope review verdict `ACCEPT` with zero issues ([scope.md](scope.md)).

## Prior work

Shaddin Dughmi and Haifeng Xu (first preprint 2015; STOC 2016; *SIAM Journal on Computing*, online 21 October 2019, DOI `10.1137/16M1098334`, §1.3, PDF p. 4) introduced the algorithmic Bayesian persuasion framework for independent actions, proved `#P`-hardness of computing the ex ante optimal sender value $\mathrm{OPT}(I)$, gave a polynomial-time exact algorithm for i.i.d. actions and a $\mathrm{poly}(|I|, 1/\epsilon)$ bicriteria FPTAS for independent non-identical actions, and explicitly left open whether an efficient implicit on-the-fly sampler can implement an exact optimal persuasive policy. Kamenica and Gentzkow (2011) established the Bayesian persuasion model, Dughmi (2017) surveyed algorithmic information design, and Toda (1991) relates `PP` to `PH`. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`5,870` lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `5ef29c1bb14fb4111c8cff7caa838cf9cc0c9766854ea7fe52253452e53c26a6`
- `.olean` SHA-256 · `0c84f8f330b8e0f0efd05636235dd31dd80403934461a25409248cf1979a45ce`
- Reported axioms (all 6 printed headline theorems: `fe206_disproof`, `fe206_exact_sampler_decides_3sat_threshold`, `theorem1_exact_separation`, `theorem2_tv_separation`, `theorem3_bicriteria_separation`, `lemma5_parsimonious_3sat_to_subsetSum`) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-25T00:41:13Z`, `compile_seconds: 67.99`, `replay_seconds: 9.34`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-25T00:44:07Z`, `compile_seconds: 70.5`, `replay_seconds: 10.28`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `meta`, `macro`, `syntax`, `elab`, `notation`, `set_option`, `lcProof`, `sorryAx`, `trustCompiler`, or `ofReduceBool`
- Auxiliary exact-arithmetic audit (`verify.py`) · pure Python stdlib `fractions.Fraction` (zero floating-point arithmetic, exit code `0`, `63.92 s` in independent review), verifying 5/5 `3SAT -> Exact-Subset-Sum` bijections, 19/19 exact full-LP primal-dual certificates across $k \in \{1, 2, 3\}$ (up to 625 states, 20 full IC constraints) plus 2/2 for $k = 4$ (3,125 states, 30 full IC constraints), 4/4 direct unreduced full-LP optimal-face min/max uniqueness checks on $k = 1$ (75 variables, 31 constraints), and a $k = 200$ ($n = 202$ actions, $[0, 1]$-normalized, `405,663` total bits) encoding check

No automated blind-reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies all six named Lean declarations against the three standard Lean axioms only; the complexity-class consequences ($\mathrm{P} \neq \mathrm{PP}$, $\mathrm{FP} \neq \#\mathrm{P}$, $\mathrm{PP} \not\subseteq \mathrm{ZPP}$, $\mathrm{PP} \not\subseteq \mathrm{BPP}$) combine the formalized polynomial encoding-size bounds, separation theorems, and single-tape decision equivalence with standard complexity theory. Whether exact on-the-fly optimal persuasion remains hard under *unary*-bounded rational payoffs and probabilities is outside the scope of this Subset-Sum-based reduction and remains open. No live web search was executed during the zero-network review; literature comparison relies on the FrontierEcon catalog metadata and cited papers. Economic interpretation, presentation, and literature comparison remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
