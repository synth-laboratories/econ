# Independent Lean Fidelity & Scope Review — FE-277

**Verdict: `ACCEPT`**

**Targets audited:**
- Specification: 277.md
- Formalization: [Solution.lean](../lean/Solution.lean)
- Prior mathematical review: review.md
- Kernel replay receipt: [replay2.json](../lean/replay2.json)

---

## 1. Independent Kernel Replay & Hygiene

Executed fresh independent replay:

```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE277/Solution.lean \
  --replay \
  --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE277/replay2.json
```

- **Exit code:** `0`
- **Replay verdict:** `PASS` (`compile=17.0s, replay=2.3s, source_sha256=80d30859c933, olean_sha256=84d73b530dde`)
- **Axioms of `FE277.fe277_main`:** `[propext, Classical.choice, Quot.sound]` only (confirmed via `#print axioms FE277.fe277_main` and kernel replay).
- **Zero `sorry` / escape hatches:** Full inspection of all 2,943 lines confirms zero `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, or `implemented_by` declarations. Only standard Mathlib modules are imported ([Solution.lean](../lean/Solution.lean)).

---

## 2. Line-by-Line Statement Fidelity Audit

### 2.1 `BestResponseIncl` ([Solution.lean](../lean/Solution.lean))
```lean
def BestResponseIncl (x y v : ℝ) : Prop :=
  if y < x then v = 1 - x
  else if x < y then v = -x
  else -x ≤ v ∧ v ≤ 1 - x
```
- **Matches 277.md verbatim:** `v = 1 - x` when `x > y`, `v = -x` when `x < y`, and `v ∈ [-x, 1 - x]` when `x = y`.
- **Arbitrary tie-breaking:** No fixed selection rule at `x = y` is imposed.

### 2.2 `Admissible` ([Solution.lean](../lean/Solution.lean))
```lean
def Admissible (s r k : ℝ) (sol : ℝ → ℝ × ℝ) : Prop :=
  (sol 0).1 ∈ Icc (0 : ℝ) 1 ∧
  ∃ x' y' : ℝ → ℝ,
    (∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable x' volume 0 T ∧
      IntervalIntegrable y' volume 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (sol t).1 = (sol 0).1 + ∫ u in (0 : ℝ)..t, x' u ∧
        (sol t).2 = (sol 0).2 + ∫ u in (0 : ℝ)..t, y' u) ∧
    (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      y' t = (r / s) * ((sol t).1 - k) ∧ BestResponseIncl (sol t).1 (sol t).2 (x' t))
```
- **Initial condition:** `(sol 0).1 ∈ [0, 1]` and `(sol 0).2 : ℝ`, i.e., `sol 0 ∈ [0, 1] × ℝ`.
- **Local absolute continuity on bounded intervals of `[0, ∞)`:** Exact equivalence with classical absolute continuity on every bounded subinterval `[a, b] ⊆ [0, ∞)`. By the Vitali–Lebesgue Fundamental Theorem of Calculus (and `[0, ∞) = ⋃_{n ∈ ℕ} [0, n]`), a trajectory on `[0, ∞)` is AC on every bounded interval iff there exist global `x', y' ∈ L¹_loc([0, ∞))` recovering `(sol t)` via `sol(0) + ∫_0^t` on every `[0, T]`, and by the Lebesgue Differentiation Theorem any such `(x', y')` agrees Lebesgue-a.e. on `[0, ∞)` with the classical derivatives of `sol`.
- **A.e. differential laws & scoping:** The outer existential `∃ x' y'` binds the same `x', y'` in both the integral representation and the `∀ᵐ t ∂(volume.restrict (Ici 0))` clause, enforcing `y'(t) = (r / s)(x(t) - k)` and `BestResponseIncl (x(t)) (y(t)) (x'(t))` Lebesgue-a.e. on `[0, ∞)`. No hidden regularity on `{t | x(t) = y(t)}` or selection at ties is introduced.
- **Forward invariance in `[0, 1] × ℝ`:** `Admissible` requires only `(sol 0).1 ∈ [0, 1]`, and [admissible_x_mem_Icc](../lean/Solution.lean) proves `∀ t ≥ 0, (sol t).1 ∈ [0, 1]` from the differential inclusion alone. Thus the set of admissible trajectories is identical to the set additionally restricted to `[0, 1] × ℝ` for all `t ≥ 0`.
- **Domain `t ≥ 0`:** All conditions inspect `sol` exclusively on `[0, ∞)`; values for `t < 0` are irrelevant.

### 2.3 `IsCycle` ([Solution.lean](../lean/Solution.lean))
```lean
def IsCycle (s r k : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ sol : ℝ → ℝ × ℝ,
    Admissible s r k sol ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → sol (t + T) = sol t) ∧
    (∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧ sol t₁ ≠ sol t₂) ∧
    Γ = sol '' Ici (0 : ℝ)
```
- **Matches 277.md verbatim:** Image as a set (ignoring starting point and parametrization) of a nonconstant (`∃ t₁, t₂ ≥ 0, sol t₁ ≠ sol t₂`) strictly positive-period (`T > 0`) periodic admissible solution on `t ≥ 0`.
- **State-space containment:** Any witness satisfies `Γ ⊆ [0, 1] × ℝ` automatically by `admissible_x_mem_Icc` (and `solStar` lies in `[a*, b*] × ℝ ⊂ (0, 1) × ℝ`).
- **No artificial exclusion of `(k, k)`:** `IsCycle` does not forbid `sol 0 = (k, k)`, relying only on nonconstancy, which matches the spec.

### 2.4 `omegaLimit` ([Solution.lean](../lean/Solution.lean))
```lean
def omegaLimit (sol : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun j => sol (t j)) atTop (nhds p)}
```
- **Matches 277.md verbatim:** Set of all limits of subsequences `(x(t_j), y(t_j))` in `ℝ × ℝ` with `t_j → ∞`.
- **Edge-case checks:** Since `Tendsto t atTop atTop` implies `t j ≥ 0` eventually, `omegaLimit sol` is independent of `sol` on `(-∞, 0)` and mathematically identical to restricting to strictly increasing sequences `t_j → ∞`.

### 2.5 `FE277.fe277_main` ([Solution.lean](../lean/Solution.lean))
```lean
theorem fe277_main {s r k : ℝ} (hs : 0 < s) (hr : 0 < r) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃! Γ : Set (ℝ × ℝ),
      IsCycle s r k Γ ∧
      ∀ sol : ℝ → ℝ × ℝ, Admissible s r k sol → sol 0 ≠ (k, k) → omegaLimit sol = Γ
```
- **Parameter coverage:** Full open parameter domain `s > 0`, `r > 0`, `0 < k < 1` with no extra assumptions.
- **Trajectory coverage:** Every locally AC admissible trajectory starting in `[0, 1] × ℝ \ {(k, k)}` under arbitrary tie-breaking.
- **Non-vacuity:** [Gamma_isCycle](../lean/Solution.lean) constructs an explicit nonconstant periodic admissible solution `solStar p`, guaranteeing non-vacuity of both `IsCycle` and the universal quantifier over trajectories outside `(k, k)`.
- **Uniqueness fidelity:** Directly answers 277.md (*"does there exist one cycle equal to the limit set of every such trajectory?"*). Note (non-blocking): while the syntactic `∃! Γ` ranges over sets satisfying both `IsCycle` and the universal `omegaLimit` property, this statement mathematically entails uniqueness among *all* cycles (`∃! Γ, IsCycle s r k Γ`) because every cycle's shifted orbit is an admissible trajectory outside `(k, k)`—and the proof ([Solution.lean](../lean/Solution.lean)) actually proves `∀ Γ', IsCycle s r k Γ' → Γ' = Gamma p` directly without using the second conjunct.

---

## 3. Scope & Proof-Structure Alignment

The Lean formalization faithfully implements the full verified proof audited in review.md: AC integration by parts via Fubini ([ac_ibp](../lean/Solution.lean)), forward invariance and universal `z'` bounds (Section 4), global diagonal escape immune to chattering/Cantor zero sets ([exists_ne_diag](../lean/Solution.lean)), first integrals `HPlus`/`HMinus` and Poincaré map `P = G ∘ F` (Section 5), boundary-safe half-plane hitting and forced transversal crossings under arbitrary tie-breaking (Section 6), strict monotonicity of `Psi` and global monotone convergence of `P^[n]` (Section 7), explicit periodic admissible solution `solStar` and `omegaLimit = Gamma` (Section 8), and time-shift uniqueness of cycles (Section 9).

No vacuous quantifiers, hidden assumptions, measure-theoretic loopholes, or specification mismatches were found.

**Final Verdict: `ACCEPT`**
