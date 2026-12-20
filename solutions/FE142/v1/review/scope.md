**Verification update after the automated review**

Harbor compiled the complete file offline. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review is pending. No Comparator replay or independent certification of the decimal estimate is claimed.

---

ACCEPT — The compiled `resolution` faithfully establishes preservation of the sharp bilateral welfare guarantee under arbitrary downward-closed matching restrictions, under the standard finite, independent, single-parameter market interpretation.

### 1. What is proved

The decisive declaration is `FE142.matching_iff_bilateral`, which establishes for **every real factor** $a$,

$$
\operatorname{MatchingGuarantee}(a)
\iff
\operatorname{BilateralGuarantee}(a).
$$

Moreover, `matchingRatios_inf`, `fullMatchingRatios_inf` and `bilateralRatios_inf` establish equality of the sharp welfare ratios across unrestricted matching markets, downward-closed matching markets and bilateral trade.

The difficult direction is genuinely proved in `GridBilateralGuarantee.all_markets`. The converse follows from the inclusion of bilateral trade.

### 2. Adversarial audit

| Potential defect | Finding |
|---|---|
| Restricted feasibility class | `Family` permits arbitrary nonempty downward-closed families of matchings. No exchange, matroid or graph-completeness hypothesis. |
| Vacuous independence | `StableDraw`, `stableDraw_iff_product` and `MarketLaw.exists_for` establish genuine independent sampling and existence for every collection of admissible priors. |
| Hidden seller regularity | `SellerPrior` requires nonnegative, integrable costs. No MHR, density or finite-support restriction. |
| Incorrect welfare benchmark | `welfare` includes retained seller endowments. `efficient_max_welfare` verifies the first-best objective. |
| Artificial second-best benchmark | `BayesianIR` and `Attainable` encode randomized BIC, interim IR and nonnegative expected net receipts. The benchmark does not restrict competitors to the constructed mechanism class. |
| Degenerate supremum or infimum | `emptyLottery_attainable`, `MarketLaw.attainable_bdd`, `finiteSellerRatios_nonempty` and `bilateralRatios_spec` establish the relevant nonvacuity and boundedness conditions. |
| Hidden tie-breaking assumption | `matching_priority_exists` supplies injective priorities, and `MarketLaw.firstBest_priority_eq` removes dependence on the specified priority. |
| Approximation substituted for existence | `sharpBilateral_attained_market` proves exact achievement of the common factor. `sharpBilateral_counterexample` rules out every strictly larger uniform factor. |

### 3. Reconstruction of the substantive argument

1. **Extract bilateral constraints.** `BuyerMenuIC.payment_bound` and `GridInterim.menu_bound` derive weighted rank-menu inequalities from genuine Bayesian mechanisms. `GridBilateralGuarantee.tests` obtains these inequalities from the bilateral guarantee.
2. **Construct simultaneous cost rules.** `finite_slack_separation`, `FiniteMenuTest.solutions` and `selectedFraction_solution` convert distribution-dependent inequalities into a measurable rule valid at every nonnegative seller report.
3. **Handle arbitrary feasibility restrictions.** `efficient_edge_shape` and `zero_cost_factorization` decompose efficient edge eligibility into threshold tests. `ValueLaw.upper_mhr` preserves MHR under the required conditioning. `ValueLaw.cutoff` proves that clipping the bilateral allocation to eligibility preserves the weighted inequality.
4. **Implement and aggregate.** `RankPolicy.truthful`, `feasibleRank_edge_average` and `RankPolicy.market_bound` establish incentives, critical-payment accounting and the market-wide weighted bound.
5. **Obtain exact achievement.** `RankPolicy.blend_means` and `RankPolicy.attains_of_approximation` use concavity and a limiting argument to eliminate approximation errors in welfare and expected budget simultaneously.

The bilateral hypotheses appearing in intermediate reductions are discharged in the final argument. I find no circular assumption of the matching conclusion.

### 4. Scope and limitations

- **Numerical identification.** The file proves exact preservation of the economically defined sharp constant. `sharpBilateral_bounds` independently establishes only $1/2\leq\alpha<0.999$. The identification $\alpha\approx0.911389$ remains external to this formalization. I interpret the decimal in the question as identifying the existing sharp guarantee. An independent numerical certification would require additional work.
- **MHR convention.** `ValueMHR` means log-concavity of weak survival on its positive domain. This covers conventional continuous MHR and permits terminal atoms. General discrete increasing-hazard distributions are outside this definition.
- **Market domain.** The result concerns finite markets, public fixed feasibility restrictions, nonnegative finite-mean types and partner-independent scalar valuations.
- **Budget and incentives.** `sharpBilateral_attained_market` gives dominant strategies and ex post IR with expected budget feasibility. `sharpBilateral_exact_balance` gives profilewise exact balance with Bayesian incentives and interim IR. Simultaneous dominant strategies, ex post IR and profilewise balance are not established.
- **Integrity.** I see no explicit `sorry`, custom axiom, shadowed benchmark or fabricated proof primitive in the supplied source. Independent kernel verification and the actual output of `#print axioms resolution` were unavailable for this review.

**Conclusion:** The preservation question is resolved affirmatively under the stated economic interpretation. The formal result establishes equality of sharp guarantees, including the full uniform quantifier over downward-closed restrictions. Its numerical attribution depends on the corresponding bilateral result.