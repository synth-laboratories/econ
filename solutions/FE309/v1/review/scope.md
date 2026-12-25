# Independent Lean 4.36.0 Fidelity & Scope Review — FE-309

- **Target:** [Solution.lean](../lean/Solution.lean) (5,283 lines, Lean 4.36.0)
- **Audited against:** 309.md, research.md, review.md, [replay.json](../lean/replay.json), [replay2.json](../lean/replay2.json)
- **Verdict:** **ACCEPT**

---

## 1. Independent Kernel Replay Verification (`replay2.json`)

Executed:
```bash
python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE309/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE309/replay2.json
```

| Field | `replay.json` | `replay2.json` | Match |
| --- | --- | --- | --- |
| Exit code | `0` | `0` | Pass |
| `lean_version` | `4.36.0` | `4.36.0` | Exact |
| `replay_passed` | `true` | `true` | Exact |
| `source_sha256` | `0ed14664db16a657822825fd1dab809a9fb897af566726c8af4117cd21b7642b` | `0ed14664db16a657822825fd1dab809a9fb897af566726c8af4117cd21b7642b` | Byte-identical |
| `olean_sha256` | `fc4653fe866727b357297c062973ded49b8ae2683adc2805ed8e0a34abfbec45` | `fc4653fe866727b357297c062973ded49b8ae2683adc2805ed8e0a34abfbec45` | Byte-identical |
| `compile_seconds` | `30.09` | `21.17` | Pass |
| `replay_seconds` | `11.69` | `10.34` | Pass |

Both compilation (`lean -j1 -M 3500`) and full kernel environment replay (`leanchecker --verbose Entry`) succeeded cleanly with deterministic, byte-identical `.olean` output.

---

## 2. Independent Axiom & Zero-Cheat Audit

1. **Static token scan of [Solution.lean](../lean/Solution.lean):**
   - `sorry`: 0 occurrences
   - `admit`: 0 occurrences
   - `axiom`: 0 occurrences
   - `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `opaque`: 0 occurrences
   - Imports ([L1-L12](../lean/Solution.lean)): strictly standard `Mathlib.*` modules only; zero custom or vendored axioms.
   - Options ([L14-L15](../lean/Solution.lean)): `set_option Elab.async false` and `set_option linter.all false` only (benign; kernel soundness unaffected).
   - Note on `noncomputable section`: required solely because valuations take values in Mathlib's `ℝ` (classical order/max on reals). All allocation rules (`fDelta`, `fGamma`) are deterministic mathematical functions `Profile n m → Alloc n m` (resp. `FullAlloc n m`) with explicit total deterministic tie-breaking (`revFinOrd`, `bundleOrd`, `allocOrd`, `fullAllocOrd`).

2. **Independent scratch Lean `#print axioms` & `#check` audit:**
   Compiled [Solution.lean](../lean/Solution.lean) into a temporary module `SolMod.olean` and imported it from an independent `Audit.lean` file:
   - `'FE309.fe309_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`
   - `'FE309.theorem2_gamma_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`
   - All 7 component theorems of Theorem 1 also depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorryAx` or non-standard axioms.

---

## 3. Line-by-Line Definition & Theorem Fidelity Audit

### 3.1. Domain & Allocation Definitions ([Solution.lean](../lean/Solution.lean))

| Symbol | Lean Definition | Fidelity to 309.md / research.md |
| --- | --- | --- |
| `Val m`, `Profile n m` | `Finset (Fin m) → ℝ`, `Fin n → Val m` ([L39-L42](../lean/Solution.lean)) | Exact representation of $2^M \to \mathbb{R}$ and $n$-bidder profiles for finite $M = \{0, \dots, m-1\}$. |
| `VMon m` | `v ∅ = 0 ∧ ∀ S T, S ⊆ T → v S ≤ v T` ([L45-L46](../lean/Solution.lean)) | Exact match to $V_{\mathrm{mon}}$: normalization $v(\emptyset)=0$ plus monotonicity $S \subseteq T \Rightarrow v(S) \le v(T)$ automatically implies nonnegativity $0 \le v(S)$ for all $S$ (explicitly proved in `VMon.nonneg`, [L60-L62](../lean/Solution.lean)). |
| `IntVMon m` | `v ∅ = 0 ∧ ∀ S T, S ⊂ T → v S < v T` ([L49-L50](../lean/Solution.lean)) | Exact match to $\mathrm{int}(V_{\mathrm{mon}})$ (`⊂` is strict subset $S \subsetneq T$; `IntVMon.toVMon`, [L64-L68](../lean/Solution.lean), confirms $\mathrm{int}(V_{\mathrm{mon}}) \subseteq V_{\mathrm{mon}}$). |
| `ProfileVMon`, `ProfileIntVMon` | Pointwise `∀ i : Fin n, VMon m (v i)` / `IntVMon m (v i)` ([L53-L58](../lean/Solution.lean)) | Exact match to $V_{\mathrm{mon}}^n$ and $\mathrm{int}(V_{\mathrm{mon}})^n$. All mechanism axioms quantify strictly over `ProfileVMon` (and `VMon` for unilateral deviations), so restricting `(f, p)` to `{v // ProfileVMon v}` is lossless. |
| `Alloc n m` | `bundle : Fin n → Finset (Fin m)` with `disjoint : ∀ i j, i ≠ j → Disjoint (bundle i) (bundle j)` ([L81-L83](../lean/Solution.lean)) | Exact match to feasible allocation space $A$ (pairwise disjoint bundles, unallocated items allowed; `Fintype` instance proved at [L93-L98](../lean/Solution.lean)). |
| `FullAlloc n m` | `toAlloc : Alloc n m` with `cover : ∀ t : Fin m, ∃ i : Fin n, t ∈ toAlloc.bundle i` ([L101-L103](../lean/Solution.lean)) | Exact match to complete allocation space $A_{\mathrm{full}}$ (`cover_iff_biUnion_eq_univ`, [L119-L129](../lean/Solution.lean), proves equivalence to $\bigcup_i a_i = M$). |

### 3.2. Mechanism Axioms & Affine Maximizer Definition ([Solution.lean](../lean/Solution.lean))

| Property | Lean Definition | Fidelity Check |
| --- | --- | --- |
| `IsDSIC` ([L139-L143](../lean/Solution.lean)) | `∀ v, ProfileVMon v → ∀ i v', VMon m v' → v i (bundleOf (f v) i) - p v i ≥ v i (bundleOf (f (Function.update v i v')) i) - p (Function.update v i v') i` | Exact verbatim match to 309.md. |
| `IsIR` ([L146-L148](../lean/Solution.lean)) | `∀ v, ProfileVMon v → ∀ i, 0 ≤ v i (bundleOf (f v) i) - p v i` | Exact ex-post individual rationality on $V_{\mathrm{mon}}^n$. |
| `IsNPT` ([L151-L152](../lean/Solution.lean)) | `∀ v, ProfileVMon v → ∀ i, 0 ≤ p v i` | Exact no positive transfers on $V_{\mathrm{mon}}^n$. |
| `ZeroEmptyPay` ([L155-L157](../lean/Solution.lean)) | `∀ v, ProfileVMon v → ∀ i, bundleOf (f v) i = ∅ → p v i = 0` | Exact zero payment for empty bundle. |
| `IsOnto` ([L164-L165](../lean/Solution.lean)) | `∀ a : α, ∃ v, ProfileVMon v ∧ f v = a` | Exact verbatim match to 309.md. |
| `StronglyOntoInt` ([L168-L171](../lean/Solution.lean)) | `∀ a, ∃ v₀ ε, 0 < ε ∧ ProfileIntVMon v₀ ∧ ∀ v, ProfileVMon v → InOpenBall v₀ ε v → ProfileIntVMon v ∧ f v = a` | Exact subspace-topology open ball in $\mathrm{int}(V_{\mathrm{mon}})^n \subseteq V_{\mathrm{mon}}^n$ on which $f \equiv a$; implies `IsOnto` via `StronglyOntoInt.toIsOnto`. |
| `IsANB` ([L180-L184](../lean/Solution.lean)) | `∀ v, ProfileVMon v → ∀ i v', VMon m v' → bundleOf (f v) i = bundleOf (f (Function.update v i v')) i → f v = f (Function.update v i v')` | Exact Allocation Non-Bossiness on $V_{\mathrm{mon}}^n$. |
| `IsMonotoneWeakIIA` ([L187-L192](../lean/Solution.lean)) | `∀ v v', ProfileVMon v → ProfileVMon v' → ∀ a b, a ≠ b → f v = a → (∀ i, v' i (bundleOf a i) - v' i (bundleOf b i) ≥ v i (bundleOf a i) - v i (bundleOf b i)) → f v' ≠ b` | Exact Monotone Weak-IIA from Theorem 1(4) of research.md. |
| `IsPlayerDecisive` ([L195-L198](../lean/Solution.lean)) | `∀ i v, ProfileVMon v → ∀ S, ∃ v', IntVMon m v' ∧ bundleOf (f (Function.update v i v')) i = S` | Exact full Player Decisiveness with strictly monotone witness $v'_i \in \mathrm{int}(V_{\mathrm{mon}})$ for any $v_{-i} \in V_{\mathrm{mon}}^{n-1}$. |
| `MenuIndep` & `MenuContinuousAt` ([L201-L213](../lean/Solution.lean)) | `menu` depends only on $v_{-i}$, satisfies exact $\varepsilon$-$\delta$ sup-norm continuity on $V_{\mathrm{mon}}^{n-1}$, and in the main theorems is explicitly proved to rationalize `(f, p)` (`p v i = menu v i (f_i(v))` and menu optimality). | Exact match to Theorem 1(6) (all $S$) and Theorem 2 ($S \in \{\emptyset, M\}$) of research.md. |
| `IsGlobalAffineMaximizer` ([L216-L222](../lean/Solution.lean)) | `∃ (w : Fin n → ℝ) (c : α → ℝ), (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ ∀ v, ProfileIntVMon v → ∀ a, (∑ i, w i * v i (bundleOf a i)) + c a ≤ (∑ i, w i * v i (bundleOf (f v) i)) + c (f v)` | **Exact verbatim match to 309.md.** Properly uses weak inequality `≤` (arbitrary tie-breaking permitted), nonnegative weights not all zero, arbitrary real offsets `c : α → ℝ`, and quantifies over `ProfileIntVMon v` only. No weakening or hidden tie-breaking assumption. |

### 3.3. Main Theorems & Non-Vacuity Audit

1. **`FE309.fe309_disproof`** ([L3431-L3459](../lean/Solution.lean)):
   - Quantifies over **all** `{n m : ℕ}` with `2 ≤ n` and `3 ≤ m` (component theorems `theorem1_part1`–`theorem1_part7` in fact hold for all `2 ≤ n, 1 ≤ m`).
   - Exhibits explicit Mechanism $\Delta_n = (\text{fDelta}, \text{pDelta}, \text{menuDelta})$ using $\phi_{\mathrm{PL}}$ ([L625-L636](../lean/Solution.lean)) and proves all 14 conjuncts: `IsDSIC`, `IsIR`, `IsNPT`, `ZeroEmptyPay`, `IsOnto`, `StronglyOntoInt`, `IsANB`, `IsMonotoneWeakIIA`, `IsPlayerDecisive`, `MenuIndep`, exact Taxation-Principle menu rationalization, global `MenuContinuousAt` for every `(i, S)`, and `¬ IsGlobalAffineMaximizer Alloc.bundle f`.
   - Strictly stronger than the existential negative answer requested by 309.md (proves a counterexample for *every* $(n, m)$ with $n \ge 2, m \ge 3$, rather than merely one pair).

2. **`FE309.theorem2_gamma_disproof`** ([L5241-L5269](../lean/Solution.lean)):
   - Quantifies over **all** `{n m : ℕ}` with `2 ≤ n` and `2 ≤ m` (component theorems hold for `2 ≤ n, 1 ≤ m`).
   - Exhibits explicit complete-allocation Mechanism $\Gamma_n = (\text{fGamma}, \text{pGamma}, \text{menuGamma})$ on `FullAlloc n m` and proves `IsDSIC`, `IsIR`, `IsNPT`, `ZeroEmptyPay`, `IsOnto`, `StronglyOntoInt`, `IsANB`, `IsMonotoneWeakIIA`, `MenuIndep`, menu rationalization and global `MenuContinuousAt` accurately scoped to `S = ∅ ∨ S = Finset.univ` (consistent with the Round-1 correction in review.md), and `¬ IsGlobalAffineMaximizer fullBundle f`.

3. **Non-vacuity check:**
   - Hypotheses `2 ≤ n, 3 ≤ m` (and `2 ≤ n, 2 ≤ m`) are inhabited (e.g. `n = 2, m = 3` and `n = 2, m = 2`).
   - `Alloc n m`, `FullAlloc n m`, `ProfileVMon`, and `ProfileIntVMon` are all manifestly nonempty (`emptyAlloc`, `singleFullAlloc`, `addVal (fun _ => 1)`), verified in the independent `Audit.lean` check.
   - The non-affineness proofs (`theorem1_part7_not_affine`, `theorem2_part6_not_affine`) construct explicit strictly monotone additive profiles (`vTest`) and eliminate `c e0 - c ej` via the 4-point rational Farkas certificate (`(11/10, 2), (9/10, 2), (21/10, 4), (59/10, 7)`), genuinely ruling out every `(w, c)` with `w ≥ 0, w ≠ 0`.

### 3.4. Scope Notes (Informational, Non-Blocking)

- **Formalized vs. unformalized parts of `research.md`:** [Solution.lean](../lean/Solution.lean) formalizes Theorem 1 (Mechanism $\Delta_n$ with $\phi_{\mathrm{PL}}$) and Theorem 2 (Mechanism $\Gamma_n$ with $\phi_{\mathrm{PL}}$) in full generality for all $(n, m)$. The quadratic variant $\phi_{\mathrm{quad}}$ and the elementary bossy switching constructions of Theorem 3 (Mechanisms $\mathrm{B}_n, \mathrm{A}_n$) are not formalized; neither is required to resolve 309.md or refute LMN (FOCS 2003)'s *"almost"*-is-an-artifact conjecture.
- **Global vs. *almost* affine maximization:** As transparently documented in research.md and review.md, `fe309_disproof` unconditionally disproves the exact global affine-maximizer statement in 309.md, while leaving the distinct asymptotic *almost*-affine-maximizer problem without Weak-IIA/ANB open.

---

## Final Verdict

**ACCEPT**
