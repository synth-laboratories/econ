**Replay update · 21 December 2026 UTC** · The original file passed [offline verification](../traces/replay.txt) after this review. No Comparator claim is made.

ACCEPT — `resolution` faithfully negates the full pilot existence claim. The argument establishes a worst-case lower bound of $2m$ value queries already for two bidders, for every welfare guarantee strictly above one half.

### Statement audit

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Arbitrary normalized monotone real valuations | `MultiUnit.Report`, `Report.nonneg`, `Report.truncated` | Exact. Constant extension beyond supply loses no admissible valuation. |
| Deterministic adaptive value queries | `Question`, `reply`, `Plan`, `Executes` | Faithful. Earlier answers determine earlier questions and hence the entire deterministic history. |
| Integer allocations, possible disposal | `Outcome`, `Mechanism.Feasible` | Exact. The supply constraint is an inequality. |
| Unrestricted real payments and DSIC | `Mechanism.Truthful` | Correct utility inequality for every bidder, true report, deviation and fixed opposing reports. |
| Welfare approximation on every input | `welfare`, `Mechanism.Guarantees` | Comparison against every feasible allocation is equivalent to comparison against the maximum because the feasible set is finite and nonempty. |
| Worst-case query complexity including payments | `Mechanism.runs`, `Executes.finish`, `resolution` | Both payments and allocations must result from the same execution. |
| Uniform approximation and polynomial bound | `resolution`, `query_separation` | Correct quantifier order and asymptotic separation. |

The polynomial envelope $C(n+1+\log(m+1))^d$ dominates every ordinary fixed bivariate polynomial on the stated domain. Allowing a separate mechanism for each $n,m$ even permits nonuniform families, strengthening the impossibility result.

### Reconstruction of the argument

1. **Recover truthful menus.** `Duel.price_min`, `Duel.charge_eq_price` and `Duel.menu` derive a menu for obtaining at least each quantity. Subtracting the zero-report payment preserves incentives. Neither individual rationality nor payment normalization is assumed.

2. **Force linear price differences.** For compatible demands $k,l$, `Duel.gap` measures the additional price of obtaining everything instead of at least $k$ units against a flat opponent. `Duel.no_both_large` and `Duel.no_both_small` exclude simultaneous excessive and insufficient increments of the opposing gap functions. The contradictions use feasibility and welfare respectively.

   `Duel.gap_product` converts these restrictions through finite subdivisions into reciprocal secant slopes. `Duel.affine_tail`, `Duel.gap_linear` and `Duel.common_gap` establish a common positive linear coefficient, with reciprocal coefficient for the other bidder. This derivation does not assume continuity or scalability.

3. **Construct a simultaneous tie profile.** `Duel.recover_menu` recovers complementary prices on a suitable valuation domain. `Duel.tie_profile` constructs strictly increasing reports $u,v$ satisfying
   $$
   P_A(v,j)=u(j),\qquad P_B(u,j)=v(j)
   $$
   at every feasible quantity.

4. **Force individual coordinate sensitivity.** `Duel.sensitive_of_menu` lowers a selected coordinate or raises an unselected coordinate while preserving admissibility. Either change forces a different allocation. Crucially, `Duel.sensitive_pair` establishes sensitivity of all $2m$ positive coordinates **at the same original profile**. Supply one is handled separately by `Duel.one_sensitive`.

5. **Convert sensitivity into queries.** `Executes.replay`, `Executes.unique` and `Mechanism.queried_of_change` establish deterministic indistinguishability. `Mechanism.queries_pair` and `count_pair` then force at least $2m$ queries in one execution. `Mechanism.query_lower_bound` lifts this to every $n\ge2$, and `resolution` specializes to $n=2$ to contradict the uniform polynomial bound.

### Adversarial checks

- **Nonvacuity.** Full-information welfare maximization with deterministic tie-breaking and VCG payments provides a mathematical witness that the mechanism assumptions are jointly satisfiable. This witness is outside the supplied formalization.
- **No oracle leakage.** Although `Mechanism.out` and `Mechanism.trace` are functions of complete profiles, `Mechanism.runs` constrains them through the common answer-dependent plan. `Mechanism.same_outcome` explicitly establishes the necessary restriction.
- **No hidden exhaustion assumption.** `pair_welfare` permits allocations to zero-valued bidders. `Duel.no_both_small` derives its contradiction without requiring all units to be allocated.
- **Correct theorem direction.** Refuting the family at two bidders suffices despite the original inclusion of $n=1$. The theorem makes no impossibility claim at exactly one half.
- **No visible proof shortcut.** I found no explicit `sorry`, `admit`, additional axiom, or misleading shadow definition in the supplied text.

### Verification limitation

I could not independently rerun Lean in this environment. The first import, `Mathlib.Basic.Real.Basic`, is unusual compared with the standard `Mathlib.Data.Real.Basic` path. The supplied `#print axioms resolution` command also lacks its resulting output. Consequently, my acceptance covers the statement and mathematical argument as supplied, conditional on the reported compilation. Independent build and axiom verification remain unconfirmed.

**Economic conclusion:** Under the exact pilot model, the answer is **no**. I find no substantive scope, quantifier, or mechanism-model mismatch.