**After the audit · 21 December 2026 UTC** · Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

---

ACCEPT — `resolution` faithfully negates the uniform guarantee in the stated pilot scope. The counterexample establishes $U_3=U_*=1$ while $U_2$ approaches zero.

### Statement and model audit

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Every finite nonempty population | `resolution` | Correct quantifiers |
| Admissible prior and heterogeneous thresholds | `Leakage.Problem` | Correct bounds |
| Arbitrary correlated finite signals | `Scheme`, `schemeOfLaws` | Full coverage |
| Independent graph draw and original incoming messages | `Problem.likelihood`, `Problem.messageCell` | Correct observation model |
| Bayesian adoption, including ties | `Problem.adopters`, `Problem.posterior_rule` | Correct |
| Monotone normalized sender utility | `Problem.value`, `mono`, `empty` | Correct |
| Ex ante payoff and alphabet-constrained suprema | `Problem.pay`, `Problem.U`, `Problem.Ustar` | Correct |

The finite-atom encoding introduces no substantive restriction. Every joint message law can use message profiles as atoms. Conversely, duplicate atoms induce ordinary joint message laws because receivers observe only their letters and leaked letters.

The suprema are nonvacuous and bounded. `silent` supplies a feasible scheme, and `Problem.pay_le` supplies the upper bound. Null observation cells receive an arbitrary adoption convention with zero expected contribution.

### Reconstruction of the counterexample

Choose $a\ge1$, $d\ge3a$, and prior $\lambda=1/(a+1)$. All thresholds equal $1/2$.

`Grid.game` constructs $3^d$ auxiliary receivers and $d3^d$ targets. Each target observes every target letter and two auxiliary letters. `Grid.wins` rewards adoption by every target in at least one direction. This is a legitimate monotone, normalized objective.

**Three-message lower bound.** `Grid.three` sends auxiliary vertices their coordinate in a uniformly chosen direction in state zero, and a common uniform ternary letter in state one. For the selected direction, the two observed auxiliary letters agree. Each such observation has low-state probability at most $1/d$ and high-state probability at least $1/3$. Consequently the adoption test holds because $a/d\le1/3$.

`Grid.three_wins`, `Grid.three_pay`, and `Grid.three_optimal` establish success in both states and optimal payoff one.

**Binary upper bound.** Fix a complete target-letter tuple. Let $q$ be its successful state-zero mass and $H$ its total state-one mass.

- `binary_collision_sum` gives an average coordinate agreement probability of at least $1/2$ between independent successful samples.
- `cycle_bound` bounds agreement along the winning direction using its order-three permutation and the posterior constraints.
- `selected_collision_bound` combines these inequalities to obtain $aq\le6H$.

Crucially, the winning direction may depend on the first sample. The proof assumes neither a common winning direction nor independent auxiliary letters. `charge_success` correctly applies posterior inequalities to complete observation cells before restricting successful low-state mass.

Summing over tuples gives `Grid.binary_state_zero`, hence `Grid.binary_upper` establishes
$$
U_2\le\frac7{a+1}.
$$

For every proposed $c>0$, `resolution` chooses $a=1+7/c$ and a finite $d>3a$, yielding
$$
U_2<c=cU_*.
$$
The quantifier order and strict inequality are correct.

### Scope and integrity

The result concerns original message alphabets, with unrestricted posterior responses. It permits varying priors and arbitrary monotone objectives. Fixing the prior away from zero would change the answer, since full revelation with two messages guarantees at least $\lambda U_*$.

The supplied source contains no visible `sorry`, custom axioms, circular assumptions, or consequential shadowing. The economic interpretation of the finite representations remains an external modeling argument.

**Verification limitation:** I could audit the supplied text but could not independently run Lean or inspect the output of `#print axioms resolution`. The unusual first import, `Mathlib.Basic.Real.Basic`, also merits checking against the build environment. My acceptance concerns the statement and mathematical argument presented, with compiled-artifact integrity independently unverified.