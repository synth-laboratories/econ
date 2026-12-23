# FE278 · Review decision

**Full answer to the listed question. Human technical review pending.**

No. Every joint density in an explicit C¹ neighborhood admits an optimal two-entry menu. The seller offers the bundle at a price chosen for that density and the option to buy nothing. The result allows asymmetric dependence and compares against randomized mechanisms.

## What to check

The question quantifies over all optimal menus. To refute it for the C¹ topology, it suffices to give one center, one positive radius and a common finite bound on the size of at least one optimum at every admissible density in the ball.

In `FE278.resolution` the center is $45/(1+4x+4y)^3$. For each density at distance below $1/2000$, the theorem supplies a bundle price between $9/20$ and $23/50$ and a two-entry optimal menu. The price may depend on the density. The distance adds the three suprema for values and both extended partial derivatives. Nearby densities may be asymmetric or dependent.

The rivals in `Maximizes` include Borel allocation probabilities and nonnegative Borel payments, with incentive compatibility and participation for every report and type. The proof compares revenue integrals on the full square. Menu size counts distinct allocation-payment pairs even at exceptional types and includes the outside option. No restriction on the size of other optima follows. The uniform topology used in the original density theorem remains a different case.

[Question supplied to the formalizer](../traces/inputs/question.md) · [Independent automated statement review](scope.md)

## Prior work

Lahr, Niemeyer and Pycia prove density under uniform convergence and ask about stronger topologies. Chen and Gui give a related criterion under symmetry. The C¹ neighborhood here includes dependent asymmetric perturbations and the price can vary with the density. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

The source of `FE278.resolution` passed an isolated Lean 4.36.0 check followed by kernel replay. The release copy passed another check at 2026-12-23T05:44:19Z. The reported axioms are `propext`, `Classical.choice`, `Quot.sound`. The compiler log contains 47 warning lines. [Log](../lean/compiler.log) · [Machine-readable result](../lean/replay.json)

- Source SHA-256 · `41d26e458cbca85b818410883c5949a5cd903b3762edf86c66e6f9505a6a743e`
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- [Reader assessment](reader.md) · 12/12 with all six answers justified, including the required counterfactual. Both reader and grader were automated.

## Limits of the record

A mathematical argument and an import list were supplied at the start of this edition. The previous draft history is incomplete. The [recording](../traces/README.md) covers the new formalization, its retries and submission reviews. Compiler success concerns the named formal statement. Interpretation, economic significance and the literature comparison remain open to human scrutiny.
