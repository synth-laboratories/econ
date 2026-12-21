ACCEPT — `resolution` faithfully covers the stated FE-214 pilot under the standard interpretation of expected polynomial time for an asymptotic distribution sequence.

The result establishes a single deterministic algorithm with pointwise exact correctness, termination on every positive-size game, and expected bit complexity $O(n^2\log(n+1))$ throughout the specified regime.

## 1. Statement and quantifier audit

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Two $n\times n$ binary payoff matrices | `Cell`, `Label`, `Game` | Exact representation |
| Joint independence of all $2n^2$ payoff bits | `bernWeight`, `labelWeight`, `gameWeight`, `probability_rectangle` | Correct product law |
| Exact mixed-strategy equilibrium | `IsDistribution`, `rowPayoff`, `colPayoff`, `IsNash` | Both players and every deviation covered |
| Entire specified interval for $c$ | `pilot_eventual_band`, `resolution` | Correct strict endpoints |
| $p_n\sim c/\sqrt n$ | `resolution` | Equivalent convergence assumption since $c>0$ |
| One algorithm across dimensions and densities | `resolution`, `exactRuntime_exists` | Program quantified before all distribution parameters |
| Correctness whenever an answer is returned | `RunsExactly`, `Printed`, `Exec.unique` | Established pointwise |
| Almost sure termination | `RunsExactly.probability_one` | Stronger pointwise termination established |
| Expected polynomial running time | `actual_branch_bound`, `expected_cost_pilot`, `all_sizes_bit_complexity` | Actual bit-transition complexity |

The quantifier order is particularly important. `resolution` chooses the program, runtime function, positive complexity constant and worst-case exponent before quantifying over bands, probability sequences and limiting constants. There is no distribution-dependent algorithm or advice string.

## 2. Reconstruction of the mathematical argument

### First search

A cell with payoff pair $(1,1)$ immediately supplies a pure equilibrium by `pure_nash`.

`findWin_none_probability` establishes the exact failure probability

$$
\Pr(W)=(1-p^2)^{n^2}.
$$

On a fixed band $\alpha\le p\sqrt n\le\beta$, `findWin_none_exp` gives

$$
\Pr(W)\le e^{-\alpha^2n}.
$$

This absorbs any fixed polynomial cost of the second search.

### Second search

`Certificate` describes an alternating $2\times2$ payoff square with restrictions on common neighbors in the graph of nonzero payoff pairs.

The alternating pattern gives each supported action payoff $1/2$. The common-neighbor restrictions ensure every unsupported action earns at most $1/2$. `Certificate.isNash` proves the resulting uniform mixtures satisfy the original equilibrium predicate.

These restrictions are stronger than necessary for equilibrium. That is legitimate because the search only needs sufficient certificates.

Writing $q=2p-p^2$, the count `Y` has exact expectation established by `expected_Y`:

$$
\mathbb E Y
=
\binom n2^2\,2[p(1-p)]^4
(1-q^2)^{2(n-2)}.
$$

`expected_Y_lower_band` supplies a uniform positive multiple of $n^2$.

### Concentration

This is the essential probabilistic step. A large expected certificate count alone would be insufficient.

The proof establishes:

- `one_cell_bound` controls the change in certificate count using the two endpoint degrees, excluding the changed cell.
- `future_count_gap` transfers this sensitivity estimate to conditional expectations.
- `centered_label_exp` retains the small edge-probability factor in the exponential estimate.
- `exposure_mgf` and `certificate_mgf` combine successive exposures.
- `rowExcess_mgf`, `colExcess_mgf` and `degreeEnergy_bound` control large degrees.
- `no_certificate_exp` and `log_tilt_small` produce the required lower-tail estimate.

The resulting `shortSearch_uniform_tail` establishes, for some $\delta>0$,

$$
\Pr(\text{both searches fail})
\le e^{-\delta n\log n}.
$$

I find no assumption of independence between overlapping certificate events. The argument also avoids conditioning the product law on failure of the first search. Bounding the joint failure event by the unconditional event $Y=0$ is valid.

### Exact fallback

The fallback searches complementary column selections in a shifted payoff system.

`game_good_selection` derives existence of a nontrivial feasible selection through lexicographic pivoting and finite parity. The relevant geometric and combinatorial obligations are discharged by `LexBasis.exchange`, `unique_basis_deletion`, `frame_pivots` and `second_selection_of_pivots`.

`Complementary.positive_masses` excludes the zero-solution degeneracy. `Complementary.isNash` establishes correctness after normalization.

The integer implementation covers singular and unsuccessful candidate systems through `eliminateZ_encodes`, `solveSelectionZ_tables`, `passes_iff` and `passes_ticketNash`. Enumeration completeness follows from `maskChoice_surjective` and `rescueValue_mark`.

Consequently, the fallback has a valid exact answer even on games where neither short search succeeds.

### Expected cost

The three branches have a bound of the form

$$
T(g)\le
A n^2\log(n+1)
+C n^d\mathbf1_W
+e^{Kn}\mathbf1_F,
$$

where $F$ denotes failure of both searches.

Taking expectations gives

$$
\mathbb E T
\le A n^2\log(n+1)
+C n^d e^{-\alpha^2n}
+e^{Kn-\delta n\log n}.
$$

Both additional terms eventually become bounded. `expected_cost_uniform` formalizes precisely this calculation.

## 3. Adversarial checks

**Runtime is genuine.** The earlier `recordedSteps_pilot` theorem alone would leave a bit-complexity concern. The subsequent `BitMachine` development addresses it. `Code` has finite control, `Window` exposes only four stack-top symbols, and `Move` permits bounded local changes. `Exec` charges transitions and loop tests.

**No hidden computational oracle.** Although instructions contain Lean functions, their input and output alphabets are finite. They can be represented by fixed finite transition tables. The program cannot inspect an entire stack in one transition.

**No unresolved implementation hypothesis.** Several intermediate results are conditional, but the final dependency chain discharges them through `screen_exists`, `solvesTrial_proof`, `rescue_exists`, `assembled_of_rescue` and `exactRuntime_exists`.

**No arbitrary runtime selection.** `Classical.choose` in `exactRuntime_exists` selects the length of an actual terminating execution. `Exec.unique` fixes that length and output. It cannot select an artificially small cost.

**No degenerate output encoding.** `Printed` requires either explicit pure-strategy vectors or a self-delimiting rational representation satisfying `TreeSolution`. Denominators must be nonzero and both numerator vectors must have length $n$. `DataTree.bits_injective` establishes unambiguous tree encoding.

**Rational strategies are sufficient.** The output requirement is existence of an exact equilibrium. Rational distributions satisfying the displayed pure-deviation inequalities are also genuine equilibria against arbitrary real mixed deviations by linearity.

**Nonvacuity.** Taking $c=1/2$ and $p_n=1/(2\sqrt n)$ for positive $n$ satisfies the pilot hypotheses. The fallback domain is also nonempty. For example, the all-zero game fails both short searches and has positive probability whenever $0<p<1$.

## 4. Ambiguities and scope

The asymptotic assumption permits arbitrarily long exceptional finite prefixes. `resolution` consequently allows the onset of its expected-cost estimate to depend on the sequence. `all_sizes_bit_complexity` extends the estimate to every positive size with a sequence-dependent constant and an explicit cubic upper bound.

This is the conventional interpretation of expected polynomial time under each admissible asymptotic distribution sequence. A stronger demand for one all-size constant simultaneously covering every arbitrary finite prefix would be a different quantifier requirement.

The computation assumes complete information after the game is drawn. The input consists of the actual payoff bits and dimension. The probability parameter is absent from the computational input.

The separately excluded near-$1/n$ regime is outside the result.

## 5. Integrity and verification boundary

I found no visible `sorry`, `admit`, custom axiom, circular equilibrium premise, or shadowed definition that weakens the final claim.

The supplied text contains `#print axioms resolution`, but its output is absent. I could not independently inspect the compiled environment or rerun Lean here. My acceptance therefore concerns the semantic fidelity and proof structure of the supplied declarations, taking the reported compilation as given. It does not independently certify kernel provenance or the imported environment.

The formalization establishes existence of a bounded finite-control bit program. It does not supply an extracted executable, practical performance guarantees, or useful numerical crossover thresholds. None is required by the original existence question.

**Final judgment: ACCEPT.** The decisive features are the superexponential failure bound, the unconditional exact fallback, and the connection between actual terminating bit executions and the expected-cost theorem. The stated pilot is covered in full.