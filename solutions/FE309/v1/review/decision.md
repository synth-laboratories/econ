# FE309 · Review decision

**Full answer to the listed question (disproof). Human technical review pending.**

For **every** $n \ge 2$ bidders and **every** $m \ge 1$ heterogeneous indivisible items (in particular every $n \ge 2, m \ge 3$), the global affine-maximizer statement of `specs/309.md` is **false**: the explicit closed-form **Mechanism $\Delta_n$** on feasible allocations $A$ is deterministic, onto $A$, exact DSIC on $V_{\mathrm{mon}}^n$, and **not** a global affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$ (`FE309.fe309_disproof`). Strikingly, Mechanism $\Delta_n$ simultaneously satisfies every standard auxiliary axiom in the combinatorial-auction literature—ex-post IR, NPT ($p_i \ge 0$), zero-empty-pay, strong interior surjectivity on $\mathrm{int}(V_{\mathrm{mon}})^n$, exact Allocation Non-Bossiness (ANB), exact Monotone Weak-IIA, full Player Decisiveness, and globally continuous menu prices—thereby refuting Lavi, Mu'alem, and Nisan’s (FOCS 2003) conjecture that the *"almost"* qualifier in their combinatorial-auction Roberts theorem is merely a proof artifact. A complete-allocation companion **Mechanism $\Gamma_n$** (`FE309.theorem2_gamma_disproof`) gives the analogous disproof on $A_{\mathrm{full}}$ for all $n \ge 2, m \ge 2$.

## What to check

In [Solution.lean](../lean/Solution.lean), the two unconditional headline theorems `FE309.fe309_disproof` and `FE309.theorem2_gamma_disproof` formalize the specification verbatim with zero custom axioms:
```lean
theorem fe309_disproof {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    ∃ (f : Profile n m → Alloc n m) (p : Profile n m → Fin n → ℝ)
      (menu : Profile n m → Fin n → Finset (Fin m) → ℝ),
      IsDSIC Alloc.bundle f p ∧ IsIR Alloc.bundle f p ∧ IsNPT p ∧
      ZeroEmptyPay Alloc.bundle f p ∧ IsOnto f ∧ StronglyOntoInt f ∧
      IsANB Alloc.bundle f ∧ IsMonotoneWeakIIA Alloc.bundle f ∧
      IsPlayerDecisive Alloc.bundle f ∧ MenuIndep menu ∧
      (∀ v, ProfileVMon v → ∀ i, p v i = menu v i ((f v).bundle i)) ∧
      (∀ v, ProfileVMon v → ∀ i S, v i S - menu v i S ≤ v i ((f v).bundle i) - p v i) ∧
      (∀ i S, MenuContinuousAt menu i S) ∧
      ¬ IsGlobalAffineMaximizer Alloc.bundle f

theorem theorem2_gamma_disproof {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (f : Profile n m → FullAlloc n m) (p : Profile n m → Fin n → ℝ)
      (menu : Profile n m → Fin n → Finset (Fin m) → ℝ),
      IsDSIC fullBundle f p ∧ IsIR fullBundle f p ∧ IsNPT p ∧
      ZeroEmptyPay fullBundle f p ∧ IsOnto f ∧ StronglyOntoInt f ∧
      IsANB fullBundle f ∧ IsMonotoneWeakIIA fullBundle f ∧
      MenuIndep menu ∧
      (∀ v, ProfileVMon v → ∀ i, p v i = menu v i (fullBundle (f v) i)) ∧
      (∀ v, ProfileVMon v → ∀ i S, (S = ∅ ∨ S = Finset.univ) →
        v i S - menu v i S ≤ v i (fullBundle (f v) i) - p v i) ∧
      (∀ i S, S = ∅ ∨ S = Finset.univ → MenuContinuousAt menu i S) ∧
      ¬ IsGlobalAffineMaximizer fullBundle f
```
Inspect the supporting chain verified in [scope.md](scope.md):

- **Exact model & specification fidelity:** `Val`, `Profile`, `VMon` ($v(\emptyset) = 0$ and $S \subseteq T \implies v(S) \le v(T)$, proving nonnegativity in `VMon.nonneg`), `IntVMon` ($S \subset T \implies v(S) < v(T)$), `Alloc n m`, `FullAlloc n m`, `IsDSIC`, `IsOnto`, `StronglyOntoInt`, `IsANB`, `IsMonotoneWeakIIA`, `IsPlayerDecisive`, `MenuIndep`, `MenuContinuousAt`, and `IsGlobalAffineMaximizer` match `specs/309.md` verbatim. Crucially, `IsGlobalAffineMaximizer` uses weak inequality `≤` (arbitrary tie-breaking permitted), arbitrary nonnegative weights not all zero, arbitrary real constants `c : α → ℝ`, and quantifies strictly over `ProfileIntVMon v`.
- **Origin-Shielding Lemmas & 7-part proof of Mechanism $\Delta_n$:** `phiPL`/`phiPLInv`, `gScore`/`gInv`, bitmask/lexicographic tie-breaking (`bundleOrd`, `revFinOrd`, `allocOrd`, `fullAllocOrd`), Lemma 1 (origin shielding for $\Phi$), and all 7 component theorems (`theorem1_part1_dsic_ir_npt` through `theorem1_part7_not_affine`, including the exact 4-point rational Farkas certificate forcing $w_1 = \dots = w_n = 0$) are proved completely from scratch for all $n \ge 2, m \ge 1$.
- **Complete-allocation companion $\Gamma_n$ (Theorem 2):** `fGamma`, `pGamma`, `menuGamma`, Lemma 2 (transferring $a_i$ to another active bidder using monotonicity), and all 6 component theorems (`theorem2_part1_dsic_ir_npt`–`theorem2_part6_not_affine`) are proved for all $n \ge 2, m \ge 2$, with menu continuity accurately scoped to `S = ∅ ∨ S = Finset.univ` (matching the Round-1 adversarial review correction that proper nonempty bundles jump from $+\infty$ to finite VCG prices).

Independent adversarial mathematical & Python/Z3 re-review verdict: **Correctness `verified`** (all 5 Round-1 fixes audited and closed), **Completeness `complete`** (with respect to `specs/309.md` verbatim; explicitly `partial` relative to the open asymptotic *almost*-affine problem Q2), **Novelty `novel`** (specifically for Mechanism $\Delta_n$ and Mechanism $\Gamma_n$; `incremental` for the unformalized bossy switching constructions $\mathrm{B}_n, \mathrm{A}_n$ of Theorem 3). Independent Lean fidelity and scope review verdict: **`ACCEPT`** with zero issues ([scope.md](scope.md)).

## Honest scope boundary: (Q1) vs. (Q2)

- **(Q1 — Global affine maximization / LMN’s *"almost"*-is-an-artifact conjecture): Unconditionally refuted.** Mechanism $\Delta_n$ proves that *"almost"* is structurally unavoidable on $V_{\mathrm{mon}}^n$—even with Monotone Weak-IIA, ANB, Player Decisiveness, IR, NPT, strong interior surjectivity, and globally continuous menus all in force.
- **(Q2 — *Almost* affine maximization without Weak-IIA / ANB): Remains open.** Both $\Delta_n$ and $\Gamma_n$ coincide identically with pairwise-penalized VCG above valuation margin $K > 11$, so both are *almost* affine maximizers. Whether dropping Weak-IIA and ANB still forces *almost* affine maximization on $V_{\mathrm{mon}}^n$ (or global linear welfare maximization under positive scale invariance $f(\lambda v) = f(v)$) lies outside the scope of `specs/309.md` and remains open.

## Prior work

Roberts (1979) proved affine maximization on unrestricted domains with externalities. Lavi, Mu'alem, and Nisan (FOCS 2003, §1 & §4–5) proved an *almost*-affine-maximizer theorem on $V_{\mathrm{mon}}^n$ under Weak-IIA and decisiveness and conjectured that *"almost"* was a proof artifact; Bikhchandani et al. (*Econometrica* 2006) characterized DSIC via weak monotonicity; Dobzinski and Nisan (STOC 2007 / *Combinatorica* 2011) analyzed VCG-based limitations; Mishra and Quadir (2014) constructed single-item nonlinear rules ($m = 1$); and Nath and Sen (*ACM TEAC* 2015) proved affine maximization on unrestricted selfish domains under non-bossiness. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[Solution.lean](../lean/Solution.lean) (`5,283` lines) passed two independent Lean `4.36.0` compilations (`lean -j1 -M 3500`) and `leanchecker` kernel replays (`leanchecker --verbose Entry`), both reporting `replay_passed: true` with byte-identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `0ed14664db16a657822825fd1dab809a9fb897af566726c8af4117cd21b7642b`
- `.olean` SHA-256 · `fc4653fe866727b357297c062973ded49b8ae2683adc2805ed8e0a34abfbec45`
- Reported axioms (`FE309.fe309_disproof`, `theorem1_part1`–`theorem1_part7`, `FE309.theorem2_gamma_disproof`) · strictly `[propext, Classical.choice, Quot.sound]`
- First replay (`replay.json`) · `2026-12-25T08:01:13Z`, `compile_seconds: 30.09`, `replay_seconds: 11.69`, `replay_passed: true`
- Second replay (`replay2.json`) · `2026-12-25T08:02:44Z`, `compile_seconds: 21.17`, `replay_seconds: 10.34`, `replay_passed: true`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or `opaque`; standard `Mathlib.*` imports only; benign non-kernel options `set_option Elab.async false` and `set_option linter.all false`
- Auxiliary exact Python / Z3 `QF_LRA` verification (`verify.py`) · exit code `0` (`13.70s` internal / `13.81s` wall in independent re-review; exact `fractions.Fraction` and `z3` throughout, zero floats), checking end-to-end joint Region I + II Z3 DSIC/IR/NPT/zero-empty-pay for $\Delta_2(2,3)$, universal Z3 Monotone Weak-IIA and ANB on $(2,2), (2,3), (3,1), (3,2)$, exact open-ball surjectivity and Farkas certificates for $\phi_{\mathrm{PL}}$ and $\phi_{\mathrm{quad}}$, $\Gamma_n$ on $A_{\mathrm{full}}$, and auxiliary Theorem 3 mechanisms $\mathrm{B}_n, \mathrm{A}_n$

No automated blind-reader/grader transcript is recorded in the supplied inputs for this package.

## Limits of the record

Kernel replay verifies `FE309.fe309_disproof` (Mechanism $\Delta_n$ with $\phi_{\mathrm{PL}}$) and `FE309.theorem2_gamma_disproof` (Mechanism $\Gamma_n$ with $\phi_{\mathrm{PL}}$) unconditionally against the three standard Lean axioms only. The quadratic variant $\phi_{\mathrm{quad}}$ and the elementary bossy switching constructions of Theorem 3 (Mechanisms $\mathrm{B}_n, \mathrm{A}_n$) are verified in `verify.py` rather than in Lean; neither is needed for `specs/309.md` or for refuting LMN’s *"almost"*-is-an-artifact conjecture. Openness and literature status rely on the FrontierEcon Block 2 intake ledger (`crown-jewels-block2-1225.md`, verified as of 2026-12-25) and cited sources. Presentation, economic interpretation, and literature attribution remain open to human scrutiny. Human technical review pending.

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [marking-key.md](marking-key.md)
