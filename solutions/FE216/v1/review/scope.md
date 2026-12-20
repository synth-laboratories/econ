ACCEPT — `Blackwell.resolution` faithfully states the requested characterization for the finite, nonempty-state Blackwell model in the supplied pilot scope. I find no substantive missing hypothesis, reversed implication, or quantifier weakening.

### 1. Statement and domain audit

| Requirement | Lean declaration | Assessment |
|---|---|---|
| Arbitrary compatible support constraints | `Constraints` | Faithful preorder encoding |
| Nonnegative experiments with a common positive row, allowing zero | `Valid` | Correct |
| Normalized candidate experiment | `Normalized`, `resolution` | Explicit hypothesis |
| Strict inclusions, equal supports with distinct columns, incomparable free pairs | `PairwiseTests` | Correct in all orientations |
| State-independent stochastic garbling | `Dominates`, `Stochastic` | Correct direction and normalization |
| Columnwise tensor powers, including exponent zero | `tensor`, `word` | Correct |
| Every admissible comparison, with a comparison-dependent exponent | `PowerUniversal` | Correct quantifier order |
| Row permutation and zero padding | `RowExtension` | Representative invariance established |

The preorder encoding deserves particular scrutiny. Mutual reachability represents an equality label, one-way reachability represents an inclusion label, and absence of both directions represents an unconstrained pair. The specified composition rules produce precisely this structure. Conversely, a preorder has the required composition properties, including preservation of strictness along a chain containing a strict comparison.

`tests_iff_pairwise` explicitly connects this encoding to the requested three cases. The apparently stronger global column-distinctness condition in `Tests` introduces no extra restriction: unequal supports already imply unequal columns.

The Boolean parameter in `resolution` handles both interpretations of the normalization ambiguity. Taking `false` gives the full semiring comparison domain, including arbitrary column masses and zero. Taking `true` restricts comparisons to normalized experiments.

### 2. Nonvacuity

Every finite constraint preorder admits a qualifying candidate. Give column $j$ a common signal of probability $a_j$, with distinct $a_j\in(0,1)$, and distribute its remaining mass uniformly over signals indexed by
$$
\{i:\xi.\mathrm{rel}\ i\ j\}.
$$
Reflexivity makes this set nonempty. Transitivity and reflexivity ensure that support inclusion reproduces the preorder exactly. The common signal distinguishes all columns.

Thus the characterization has genuine instances for every constraint pattern. This construction is an independent mathematical check, outside the supplied Lean development.

### 3. Reconstruction of the proof

**Necessity.** `PowerUniversal.covers` compares each normalized target with the uninformative experiment. Consequently every such target must be obtainable from some finite power.

- `Covers.no_extra_inclusion` constructs a binary experiment from a principal upper set, detecting any unintended support inclusion.
- `Covers.distinct` constructs an everywhere-positive binary experiment distinguishing any two different states.
- `Dominates.support_mono`, `Dominates.same_mono` and their power counterparts establish the necessary preservation properties.

These witnesses remain admissible under arbitrary compatible constraints.

**Sufficiency.** `penalty_total_lt`, `miss_le` and `classifier_for` construct a classifier whose error vanishes exponentially while excluding support-incompatible classifications. Finiteness permits one sample size simultaneously satisfying every state and every positive target entry.

The critical step is exact implementation. `correct_maps` preserves the target-support simplex, including its required zeros. `correct_bound` provides a contraction factor bounded by twice the classification error, hence below $1/2$. `correct_fixed` establishes a fixed point, and `dominates_of_correct_eq` converts it into an exact stochastic garbling.

The limiting argument concerns the correction kernel at a **fixed finite exponent**. It therefore establishes exact finite-power dominance.

Finally, `Covers.powerUniversal` uses preservation of column masses and `lift_kernel` to recover arbitrary-mass comparisons, explicitly handling zero.

### 4. Integrity and formalization boundary

- `RowExtension.power_iff` and the accompanying invariance lemmas justify working with matrix representatives. A quotient semiring instance and its complete algebraic laws are not constructed.
- The translation from the paper’s label conventions to `Constraints` is justified mathematically above, rather than formalized as a separate equivalence theorem.
- `resolution` assumes `[Nonempty D]`, consistent with the ordinary interpretation of a finite experiment having at least one state. A literal zero-state extension is outside its statement.
- I found no visible `sorry`, `admit`, custom axiom, circular definition, or shadowed economic predicate.

**Verification limitation.** I reviewed the supplied source offline. No Lean executable, compiled artifact, or output of `#print axioms resolution` was available for independent inspection. The first import, `Mathlib.Basic.Real.Basic`, also warrants checking against the actual Mathlib installation. My acceptance concerns mathematical and statement fidelity, conditional on the reported compilation.

**Conclusion:** `Blackwell.resolution`, specialized to `normalizedOnly := false`, answers the full supplied semiring question affirmatively. Its `true` specialization additionally covers normalized-only comparisons.