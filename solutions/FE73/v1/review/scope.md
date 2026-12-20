**Verification update after the automated review**

Harbor compiled the complete file offline. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review is pending. No independent Comparator replay is claimed.

---

ACCEPT

`resolution` faithfully resolves the working question for finite normal-form games, including the material ambiguities concerning monotonicity, anonymity, and bracketing.

**The substantive answer is yes under the anonymous solution-concept convention, and no if the two stated axioms are literally the only behavioral assumptions.** Both conclusions are formalized.

### 1. Statement and quantifier audit

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Entire symmetric domain | `Game.Symmetric`, `symmetricDomain` | Common finite action set and permutation-equivariant payoffs. |
| Entire zero-sum domain | `Game.ZeroSum`, `zeroSumDomain` | Payoffs sum to zero at every pure profile. |
| Nonempty solutions | `Correspondence.inhabited` | Required at every admissible game. |
| Payoff monotonicity | `Correspondence.PayoffMonotone` | Strict expected-payoff improvement implies weakly higher probability. |
| Bracketing | `Correspondence.Brackets` | Every pair of selected profiles generates a selected independent product. |
| Nash restriction | `Mixed.NashAt`, `Mixed.noMixedGain` | Genuine best responses, including deviations to unsupported actions. |
| Common logit restriction | `Correspondence.ExpectedRestriction` | One finite nonnegative precision outside all game, selection, and player quantifiers. |

`DomainConclusions.expected` establishes the required classification separately on both domains. The disjunction is global within each domain. It cannot vary by game or selection.

### 2. Reconstruction of the argument

`Correspondence.localRules` derives closure of observed payoff differences and probability comparisons under addition and multiplication, respectively. `Correspondence.move` and `pooledRules` use anonymity to transport observations across players.

`ComparisonRules.dichotomy` then establishes two cases.

- If no inferior action receives positive probability, every selected profile is Nash.
- Otherwise, `positiveOfWitness` forces full support. Integer repetition and reversal in `logBound` force all log-odds comparisons to have the same nonnegative slope in payoff differences. `normalizeLogit` recovers normalized logit probabilities.

Both restricted domains are closed under the required operations. The proof does not rely on products with games outside them.

### 3. Attempts to break the result

**Anonymity is substantive.** `Correspondence.personal_failure` constructs positive, heterogeneous player precisions satisfying bracketing and even strict payoff monotonicity. The unit-gap game `Game.bits` rules out both Nash and a common precision. This resolves the literal two-axiom interpretation negatively.

**Lottery monotonicity changes the answer.** `lottery_symmetric` and `lottery_zeroSum` establish the common risk-evaluation classification. `LotteryExample.separation` establishes that stochastic dominance monotonicity alone need not imply ordinary Nash or expected-payoff logit, even at an identical-strategy selection in a symmetric zero-sum game.

**Nonvacuity is established.** `Game.exists_nash`, `Game.exists_logit`, `Game.exists_valueBest`, `Game.exists_valueLogit`, and `feasibleFamilies` provide actual full-domain correspondences. The fixed-point argument is developed through `Scarf.simplex_fixed`.

**Repetition alone is insufficient.** `CopyExample.failure` distinguishes repeated copies from unrestricted pairwise bracketing.

### 4. Scope and integrity

The classification concerns inclusion in equilibrium families. It does not require selection of every equilibrium. The reverse implications in `expected_iff` and `lottery_iff` correctly retain the bracketing hypothesis.

Population size is fixed within each classification. `different_sizes` addresses the failure of cross-population identification, and `singlePlayerConclusions` handles the one-player boundary.

The supplied text contains no apparent admitted proof, custom axiom, deceptive shadowing, or circular economic definition. I have reviewed the supplied source rather than independently rerunning Lean. The output of `#print axioms resolution` was not supplied, so kernel dependency verification remains unconfirmed.

No statement-level blocker identified.