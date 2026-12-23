# FE233 · Review decision

**Full answer to the listed question. Human technical review pending.**

For each fixed asymmetric prior and exponent above two, successive grid improvements sum to the optimum. A grid of spacing 1/n has error at most 2α/n. Take a weak subsequential limit of optimal grid laws. Draw the state and both forecasts from that law and privately tell each forecaster only their own forecast. This experiment attains the optimum. The series provides no closed-form policy.

## What to check

Independent rounding can preserve a mean and destroy calibration. The proof instead splits each old report group in a way that uses the right amount of each state. It preserves the given prior. The grid maximum is a finite expression over supports, with a feasibility check on the candidate weights. The grid consisting of 0 and 1 has value zero, which accounts for the starting index of the series.

The bound in `FE233.resolution` applies to arbitrary measurable signal spaces and all posterior versions satisfying the defining conditional integral identities. The attainment argument takes a weak cluster point of optimal dyadic grid laws. The limiting experiment reveals one coordinate privately to each forecaster. It can have infinitely many reports. The theorem neither selects a unique cluster point nor gives a closed formula for the maximizing reports.

An exact convergent expression with a certified tail is the sense of “determine” used here. Finite support enumeration is expensive and uses exact real operations. The earlier approximation methods and the earlier solution claim for some priors are essential context.

[Question supplied to the formalizer](../traces/inputs/question.md) · [Independent automated statement review](scope.md)

## Prior work

Burdzy and Pitman pose the fixed-prior moment question. Arieli and Babichenko pose the high-power case. Kravchenko's symmetric value claim, with reflection and mixing, implies a proposed solution over a range of asymmetric priors. The numerical step in that claim has not been independently certified here. Fixed-grid programs, approximation and abstract attainment have earlier proofs. This edition gives an exact series, certified error and a weak-limit experiment without claiming a closed form or priority. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

The source of `FE233.resolution` passed an isolated Lean 4.36.0 check followed by kernel replay. The release copy passed another check at 2026-12-23T05:44:50Z. The reported axioms are `propext`, `Classical.choice`, `Quot.sound`. The compiler log contains 35 warning lines. [Log](../lean/compiler.log) · [Machine-readable result](../lean/replay.json)

- Source SHA-256 · `148e43d199cd635cf1c0d723499ea63d79280b897276e5dbcc708cbaf953a006`
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- [Reader assessment](reader.md) · 12/12 with all six answers justified, including the required counterfactual. Both reader and grader were automated.

## Limits of the record

A mathematical argument and an import list were supplied at the start of this edition. The previous draft history is incomplete. The [recording](../traces/README.md) covers the new formalization, its retries and submission reviews. Compiler success concerns the named formal statement. Interpretation, economic significance and the literature comparison remain open to human scrutiny.
