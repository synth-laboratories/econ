# FE327 · Review decision

**Full answer to the listed question (complete dichotomy proof). Human technical review pending.**

For finite single-sender, single-receiver cheap-talk games with a fixed constant number of receiver actions $|A| = k \ge 3$, computing the sender-optimal equilibrium payoff $V^*_{\mathrm{CT}}$ exhibits a sharp phase transition right between $k = 3$ and $k = 4$:
- **$k = 3$ is in deterministic $\mathrm{P}$:** every $3$-action game attains $V^*_{\mathrm{CT}}$ at an exact equilibrium with at most $3$ messages (tight on a $4$-state uniform-prior integer-payoff game: $\frac{5}{2} < 5 = 5 < \frac{55}{6}$), and $V^*_{\mathrm{CT}}$ is computed in deterministic $\operatorname{poly}(n, L)$ time by solving at most $O(n^3)$ decoupled `(LP1, LP2)` subproblems over cyclic breakpoint partitions and $7^3 = 343$ support triples.
- **Every fixed $k \ge 4$ is $\mathrm{NP}$-hard:** a deterministic polynomial-time Karp reduction from `Subset Sum` maps $(a_1, \dots, a_m; T)$ ($m \ge 3$) to a $(2m + 1)$-state, $k$-action uniform-prior integer-payoff game with YES value $\frac{3T - A}{2m + 1}$ and sharp NO gap $\frac{1}{2m + 1}$, while simultaneously proving that optimal message complexity jumps discontinuously to $|M| \ge (n + 1)/2$ at $k = 4$.

## What to check

In [Solution.lean](../lean/Solution.lean), nine unconditional top-level theorems formalize the mathematical core of the dichotomy verbatim with zero custom axioms. Headline signatures:

```lean
theorem three_message_reduction_k3 {n M : ℕ} (hM : 1 ≤ M) (G : CheapTalkGame n 3)
    (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ)
    (heq : IsCheapTalkEq G σ x) :
    ∃ (σ' : Fin n → Fin 3 → ℝ) (x' : Fin 3 → Fin 3 → ℝ),
      IsCheapTalkEq G σ' x' ∧ senderPayoff G σ x ≤ senderPayoff G σ' x'

theorem tightness_k3_four_states :
    (∃ (σ : Fin 4 → Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      IsCheapTalkEq tightnessGameK3 σ x ∧ senderPayoff tightnessGameK3 σ x = 55 / 6) ∧
    (∀ (M : ℕ) (_ : M ≤ 2) (σ : Fin 4 → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ),
      IsCheapTalkEq tightnessGameK3 σ x → senderPayoff tightnessGameK3 σ x ≤ 5)

theorem k3Subproblems_card_le {n : ℕ} (G : CheapTalkGame n 3) :
    (k3Partitions G).card * nonemptySupportTriples3.card ≤
      (1 + (2 * n + 1) ^ 2 + (2 * n + 1) ^ 3) * 343

theorem lp_decoupling_iff_k3 {n : ℕ} (G : CheapTalkGame n 3) (V : ℝ) :
    (∃ (M : ℕ) (_ : 1 ≤ M) (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ),
      IsCheapTalkEq G σ x ∧ V ≤ senderPayoff G σ x) ↔
    (∃ A ∈ k3Partitions G, ∃ S ∈ nonemptySupportTriples3,
      ∃ (q : Fin 3 → Fin n → ℝ) (x : Fin 3 → Fin 3 → ℝ),
        LP1Feasible G A S q ∧ LP2Feasible G A S x ∧ V ≤ lp2Obj G A x)

theorem fe327_k_ge_4_reduction (inst : SubsetSumInstance) (k : ℕ) (hk : 4 ≤ k) :
    HasSubsetSum inst ↔
      ∃ (M : ℕ) (_ : 1 ≤ M) (σ : Fin (2 * inst.m + 1) → Fin M → ℝ) (x : Fin M → Fin k → ℝ),
        IsCheapTalkEq (subsetSumGamePad inst k hk) σ x ∧
        (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ)) / (2 * inst.m + 1 : ℕ) ≤
          senderPayoff (subsetSumGamePad inst k hk) σ x

theorem message_lower_bound_k4 (m : ℕ) (hm : 3 ≤ m) :
    (∃ (σ : Fin (2 * m + 1) → Fin (m + 1) → ℝ) (x : Fin (m + 1) → Fin 4 → ℝ),
      IsCheapTalkEq (msgBoundGameK4 m) σ x ∧
      senderPayoff (msgBoundGameK4 m) σ x = (2 * (m : ℝ)) / (2 * m + 1 : ℕ)) ∧
    (∀ (M : ℕ) (_ : 1 ≤ M) (σ : Fin (2 * m + 1) → Fin M → ℝ) (x : Fin M → Fin 4 → ℝ),
      IsCheapTalkEq (msgBoundGameK4 m) σ x →
      (2 * (m : ℝ)) / (2 * m + 1 : ℕ) ≤ senderPayoff (msgBoundGameK4 m) σ x →
      m + 1 ≤ ((Finset.univ.filter (fun msg : Fin M => ∃ ω, 0 < σ ω msg)).image x).card ∧
      m + 1 ≤ M)
```

Inspect the supporting chain verified in [scope.md](scope.md):

- **Exact model & specification fidelity:** `CheapTalkGame n k`, `IsCheapTalkEq G σ x`, and `senderPayoff G σ x` match `specs/327.md` faithfully (exact-payoff equivalence between explicit-posterior $(M, \sigma, \rho, \beta)$ and unnormalized receiver obedience on every full-support instance, with all constructed witness games—`tightnessGameK3`, `subsetSumGame`, `subsetSumGamePad`, `msgBoundGameK4`—using strictly positive uniform rational priors and exact integer utility tables, and all explicit equilibrium witnesses using strictly on-path messages).
- **Theorem 1 (`three_message_reduction_k3`, `tightness_k3_four_states`):** Universally quantified over all $n$, $M \ge 1$, $3$-action games $G$, and equilibria $(\sigma, x)$, reducing to $3$ messages via the 2D support-function extreme-point argument; tightness certifies both the exact $\frac{55}{6}$ witness and the universal $\le 5$ upper bound for every $M \le 2$.
- **Theorem 2 (`k3Subproblems_card_le`, `lp_decoupling_iff_k3_exact`, `lp_decoupling_iff_k3`):** Genuine linear decoupling (`LP1Feasible` depends strictly on $q$, `LP2Feasible` and `lp2Obj` depend strictly on $x$, zero bilinear products) with purely algebraic counterclockwise ray ordering (`upper2`, `cross2`, `rayLT`, zero trigonometry). Notably, `k3Partitions` enumerates cyclic slot pairs `P2` directly, cleanly avoiding the $m_u = 2$ L1-bisector edge case flagged during adversarial audit of the standalone `max_r=2` mode in `verify.py` (and patched in `research.md`).
- **Theorem 3, Corollary 5, and Proposition 4 (`subsetSum_completeness`, `subsetSum_soundness_gap`, `fe327_k_ge_4_reduction`, `message_lower_bound_k4`):** Exact integer uniform-prior reduction for every $k \ge 4$ via strictly receiver-dominated padding (`-101 * w_ω`), proving both exact YES attainment $\frac{3T - A}{2m + 1}$ and universal NO upper bound $\frac{3T - A - 1}{2m + 1}$ across all $M \ge 1$, plus the exact $m + 1 = \frac{n + 1}{2}$ distinct active-lottery lower bound at $k = 4$.

Independent reviews: adversarial mathematical & computational audit verdict `verified` / `complete` / `novel` (all five main claims verified; minor `r = 2` collinear/antipodal `m_u = 2` edge-case fix incorporated), and independent Lean fidelity & scope review verdict `ACCEPT` with zero blocking issues ([scope.md](scope.md)).

## Prior work

Yakov Babichenko, Inbal Talgam-Cohen, Haifeng Xu, and Konstantin Zabarnyi (*Algorithmic Cheap Talk*, ACM EC 2024, `doi:10.1145/3670865.3673604`, `arXiv:2311.09011`), building on Crawford and Sobel (1982) and Lipnowski and Ravid (2020), established $\mathrm{NP}$-hardness for general $(|\Omega|, |A|)$, linear-time solvability for $|A| = 2$, and polynomial-time solvability for constant $|\Omega|$ or transparent motives, explicitly leaving constant $|A| \ge 3$ open. Related communication-design frameworks appear in Salamanca (2021) and Koessler and Skreta (2023). No matching resolution for fixed $k \ge 3$ was located as of 2026-12-25. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`6,216` lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with byte-identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `5dc143cf7164cd221b014ff820f12fae34493aba0201aa603d12aa37cc69854e`
- `.olean` SHA-256 · `6ff48461f534781051a322b04e008c90cfe7471394fdeacf3a09e4a43b9c94b6`
- Reported axioms (all 9 top-level theorems) · `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-25T08:32:36Z`, `compile_seconds: 51.71`, `replay_seconds: 8.76`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-25T08:34:32Z`, `compile_seconds: 53.85`, `replay_seconds: 14.58`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `opaque`, or custom `macro`/`elab`/`run_cmd`/`run_tac`/`initialize`; only two benign non-kernel options (`set_option Elab.async false`, `set_option linter.all false`); independent external `Audit.lean` confirmed `#print axioms` on all 9 theorems
- Auxiliary exact-arithmetic & adversarial audit (`verify.py`, exit code `0`, ~46 s) · verified exact `fractions.Fraction` primal-dual certificates across 26 polygons (plus 100/100 independent adversarial pathological polygons including hexagons, rectangles, and octagons), exact $k = 3$ tightness and degenerate stress tests, exact vertex enumeration of the 3D guard pyramid $B$ across YES/NO instances, 6,000+ randomized NO-instance attacks (0 violations), and an explicit sharp fractional-splitting + guard-splitting NO-instance equilibrium on $([2, 4, 6]; 5)$ attaining $\tau - 1/Z = 1/10$

## Limits of the record

Consistent with standard Lean formalizations of algorithmic complexity dichotomies, [Solution.lean](../lean/Solution.lean) formalizes the complete mathematical core—3-message reduction, 4-state tightness, $O(n^3)$ decoupled `(LP1, LP2)` iff characterization, exact `Subset Sum` Karp reduction with $\frac{1}{2m + 1}$ gap for all $k \ge 4$, and the $(n + 1)/2$ active-lottery lower bound—while Turing-machine bit-complexity runtime of rational LP solvers (e.g., Khachiyan's ellipsoid method) and compactness attainment of `sSup` over all equilibria are proved on paper in [one-pager.md](../one-pager.md) rather than formalized as Turing machines or topological limits in Lean. Beyond the binary-encoding specification of `specs/327.md`, strong $\mathrm{NP}$-hardness vs. pseudo-polynomial time / FPTAS under unary encoding at $k = 4$ remains open. Presentation, economic interpretation, and literature attribution remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
