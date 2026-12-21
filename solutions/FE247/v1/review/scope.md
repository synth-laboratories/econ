**After the audit · 21 December 2026 UTC** · Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

---

ACCEPT — `resolution` faithfully refutes the stated pilot guarantee for every positive integer $k$, including when $n=m^k$.

### 1. Quantifiers and theorem direction

`FE247.UniformGuarantee` correctly places the polynomial, saving exponent, logarithmic exponent and uniform horizon cutoff before the public instance parameters. `FE247.Achievable` then allows a fresh randomized policy for each public instance, chosen before the hidden agent.

The decisive result, `FE247.Hard.indexed_lower_bound`, establishes that for every integer $h>0$ and every $n\ge3$, at
$$
m=512h+1,\qquad T=2^h,
$$
there exists a public reward vector such that every final tie order and every admissible randomized policy faces a fixed agent with expected regret at least
$$
\frac{T-1}{12}.
$$

`FE247.both_counts` establishes violations at both $n=3$ and $n=m^k$. Consequently, the negative answer survives either interpretation of polynomial action growth.

### 2. Model and nonvacuity

| Requirement | Declaration | Assessment |
|---|---|---|
| Bounded rewards and contracts | `Box` | Correct |
| Probability laws and bounded costs | `Law`, `Agent` | Correct |
| Three-stage choice rule | `Best`, `Agent.act`, `Best.unique` | Correct |
| Outcome-only adaptive feedback | `History`, `Plan`, `Agent.earn` | Correct |
| Expected regret against the supremum | `Agent.benchmark`, `Agent.regret` | Correct |
| Fixed hidden instance | `Hard.fixed_sign` | Correct |
| Genuine action counts | `Hard.strictly_inducible`, `Hard.action_card` | Correct |

The construction avoids dummy-action padding. Every action can be made uniquely optimal under a feasible contract.

The integrability condition in `Achievable` prevents exploitation of Lean’s convention for undefined Bochner integrals. Ordinary measurable randomized policies satisfy it because finite-horizon earnings are bounded. The private-seed representation permits adaptive randomization with unrestricted computation.

### 3. Reconstruction of the lower bound

The hard family has one failure outcome and $d=256h$ pairs of success outcomes. A hidden sign vector selects one member of each pair.

- Common actions produce uniformly distributed successes with varying success probabilities. The special action produces uniform outcomes on the hidden support.
- `Hard.cap_common` bounds every selected common action’s principal payoff by $1/2$. `Hard.optimal_contract` and `Hard.benchmark_eq` establish the exact benchmark $7/12$, respecting favorable tie-breaking.
- `Hard.threshold` shows that selecting the special action requires a large signed payment contrast. `Hard.hit_bound` establishes that any bounded real contract selects it for at most a $4^{-h}$ fraction of hidden vectors.
- `Hard.law_if_miss` establishes identical reference feedback whenever the special action is missed. `Hard.loss_plus_tally` and `Hard.tally_bound` extend the counting argument to adaptive policies without assuming that actual histories are independent of the hidden vector.
- `Hard.total_loss` yields average regret at least $(T-1)/12$. `Seed.exists_large_integral` and `Hard.fixed_sign` select a single adverse instance **after averaging over policy randomness**, independently of the realized seed and observations.

This last quantifier order is essential and correct.

Finally, `Growth.rateReal_small` proves that every proposed polynomial and fixed logarithmic power is eventually dominated by the lower bound along these scales. `Forces.excludes` and `resolution` complete the contradiction.

### 4. Scope and integrity qualifications

The conventional interpretation of logarithmic factors as fixed powers is covered by `Growth.rateReal`. The result concerns uniform regret across dimensions. It does not establish linear regret indefinitely at fixed dimensions, which the question does not require.

The standard representation of behavioral randomized policies by private random seeds is implicit in the model. A separate equivalence theorem for stochastic kernels is outside the file.

I found no substantive shadowing, circular assumption, vacuous adversary class or weakened benchmark in the supplied declarations. **Independent compilation remains unverified.** The opening `Mathlib.Basic.Real.Basic` import is unusual compared with standard `Mathlib.Data.Real.Basic`, and the supplied text contains the `#print axioms resolution` command without its output. I could not independently inspect the compiled environment or axiom dependencies here.

The acceptance is therefore a mathematical and statement-level verdict on the supplied resolution, subject to that compilation qualification.