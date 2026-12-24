# Lean Fidelity & Scope Review · FE-265 (*Equal tail exponents and the efficiency of social learning*)

## Verdict

**`ACCEPT`**

`FE265.fe265_main` in [Solution.lean](../lean/Solution.lean) faithfully formalizes the exact mathematical model and existential question of specs/265.md with zero `sorry`s, zero hidden or vacuous assumptions, and standard Lean axioms only.

---

## 1. Independent Kernel Replay

Command executed:
```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE265/Solution.lean \
  --replay \
  --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE265/replay2.json
```

Result:
- **Status:** `PASS` (exit code `0`; `compile=10.2s`, `replay=2.5s`)
- **Hashes:** `source_sha256=0faa04770755`, `olean_sha256=bb01d7b5855b`
- **Receipt:** [replay2.json](../lean/replay2.json)
- **Axioms (`#print axioms FE265.fe265_main`):** `[propext, Classical.choice, Quot.sound]` only
- **Sorry / escape-hatch audit:** Full line-by-line inspection of all 2,393 lines of [Solution.lean](../lean/Solution.lean) confirms zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `partial`, or `native_decide`.

---

## 2. Line-by-Line Statement Fidelity Audit vs. specs/265.md

| Symbol (location) | Spec requirement (specs/265.md) | Audit finding |
| --- | --- | --- |
| `IsSymmetricAtomlessLaw` ([L26-L30](../lean/Solution.lean)) | Atomless probability law on `(0, 1)`, symmetric about `1/2`. | **Exact match.** Asserts `IsProbabilityMeasure μ`, `NullSingletonClass μ` (`∀ x, μ {x} = 0`, which is equivalent to atomlessness for finite Borel measures on `ℝ`), `μ (Set.Ioo 0 1)ᶜ = 0` (full mass strictly on `(0, 1)`), and `μ.map (fun q => 1 - q) = μ` (reflection invariance about `1/2`). |
| `HasTailExponent` ([L34-L39](../lean/Solution.lean)) | `μ((0, x])` lies between strictly positive finite multiples of `x^α` for all sufficiently small `x > 0`, with constants allowed to depend on the law (`α > 0`). | **Exact match.** Requires `0 < α` and `∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < δ ∧ ∀ x ∈ Set.Ioc 0 δ, ENNReal.ofReal (c₁ * x ^ α) ≤ μ (Set.Ioc 0 x) ∧ μ (Set.Ioc 0 x) ≤ ENNReal.ofReal (c₂ * x ^ α)`. Because `c₁, c₂ : ℝ` are positive and finite and `x ∈ (0, δ]` is non-empty (`δ > 0`) with `x^α > 0`, `ENNReal.ofReal` neither clamps negatives to `0` nor allows `⊤`. Applied independently to each law, permitting law-dependent constants. |
| `condSignalLaw₁`, `condSignalLaw₀` ([L42-L47](../lean/Solution.lean)) | Conditional laws of `q` given `θ = 1` and `θ = 0` are `2q dF(q)` and `2(1 - q) dF(q)`. | **Exact match.** Defined via `F.withDensity (fun q => ENNReal.ofReal (2 * q))` and `F.withDensity (fun q => ENNReal.ofReal (2 * (1 - q)))`. On the `(0, 1)` support of `F`, both densities are strictly positive (no clamping), and [L136-L164](../lean/Solution.lean) prove both are probability measures for any `IsSymmetricAtomlessLaw F`. |
| `actionLikelihood`, `decideAction` ([L51-L56](../lean/Solution.lean)) | Agent chooses `1` iff `q ≥ 1 - p`; action likelihood under `G` at threshold `x` in state `θ`. | **Exact match.** `decideAction x qVal` returns `true` (`1`) iff `x ≤ qVal` and `false` (`0`) iff `qVal < x`, matching `Set.Ici x` for `a = true` and `Set.Iio x` for `a = false` in `actionLikelihood`. Because `condSignalLaw₁ G` and `condSignalLaw₀ G` are probability measures (`≤ 1 < ⊤`), `.toReal` is faithful. |
| `oddsStep`, `oddsSeq`, `publicBelief`, `actionSeq` ([L60-L76](../lean/Solution.lean)) | Start at `p = 1/2`; choose `1` iff `q ≥ 1 - p`; update public odds by multiplying by `P_G(a \| θ = 1, x) / P_G(a \| θ = 0, x)` using `G` and current threshold `x = 1 - p`. | **Exact match.** `oddsSeq G q 0 = 1` gives initial `publicBelief = 1/2`. Indexing agents by `n : ℕ` (`0, 1, 2, …`) is a harmless 0-based relabeling of `n = 1, 2, …`. Crucially, `oddsStep` uses `qVal` *only* through `decideAction (1 - R/(1+R)) qVal`, so `R_{n+1}` depends strictly on the observed action history `(a_0, …, a_n)` and never leaks private signals directly. Moreover, for every `G` satisfying `IsSymmetricAtomlessLaw G ∧ HasTailExponent G α` (and proven explicitly for `G_unif` in [L1369-L1385](../lean/Solution.lean)), `R_n > 0`, `1 + R_n > 1`, `x_n ∈ (0, 1)`, and `actionLikelihood G a θ x_n ∈ (0, 1)` on every path, so Lean's `x / 0 = 0` junk behavior never triggers. |
| `signalLaw₁`, `signalLaw₀`, `jointLaw` ([L79-L89](../lean/Solution.lean)) | Prior `P(θ = 1) = 1/2`; signals i.i.d. conditional on `θ`; actual outcomes generated using `F`. | **Exact match.** Uses `Measure.infinitePi` of `condSignalLaw₁ F` and `condSignalLaw₀ F` (both verified probability measures) mixed with weights `1/2` and `1/2` on `Bool × (ℕ → ℝ)` with `true ↔ θ = 1`, `false ↔ θ = 0`. |
| `expectedWrongActions`, `IsEfficient` ([L92-L97](../lean/Solution.lean)) | Learning is efficient iff the expected total number of incorrect actions is finite. | **Exact match.** `expectedWrongActions F G = ∫⁻ ω, (∑' n : ℕ, if actionSeq G ω.2 n ≠ ω.1 then 1 else 0) ∂(jointLaw F)` in `ℝ≥0∞`, and `IsEfficient F G := expectedWrongActions F G < ⊤`. Measurability of the integrand is proved in [L500-L505](../lean/Solution.lean). |
| `FE265.fe265_main` ([L2354-L2388](../lean/Solution.lean)) | Existence of a single `α > 0` and two valid misspecified pairs `(F₁, G₁)`, `(F₂, G₂)` with exponent `α`, one efficient and one inefficient. | **Exact match.** Proves `∃ α > 0, ∃ F₁ G₁ F₂ G₂ : Measure ℝ` with all 12 required properties (`IsSymmetricAtomlessLaw`, `Fᵢ ≠ Gᵢ`, `HasTailExponent · α` for all four laws, `IsEfficient F₁ G₁`, and `¬ IsEfficient F₂ G₂`). Witnessed constructively at `α = 1` by `(F_eff, G_unif)` (`expectedWrongActions ≤ 42`) and `(F_in, G_unif)` (`expectedWrongActions = ⊤`), automatically ensuring `(F₁, G₁) ≠ (F₂, G₂)`. |

---

## 3. Scope Alignment with review.md

- [Solution.lean](../lean/Solution.lean) formalizes **Theorem 1** (`α = 1`, `G_unif = Uniform(0,1)`, `F_in` with density `1/2 + 3q(1 - q)`, `F_eff` with density `3(q^5 + (1 - q)^5)`), which completely settles the exact existential question posed in specs/265.md.
- Theorem 2 from the prose manuscript (generalizing the sharp constant-ratio dichotomy to every `α > 0`) is not required by specs/265.md and is appropriately left outside the headline theorem.
- No vacuous quantifiers, hidden assumptions, sign/orientation flips, tie-breaking discrepancies, or specification mismatches were found.

**Final Verdict: `ACCEPT`.**
