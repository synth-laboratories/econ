**Verification update after the automated review**

Harbor compiled the full source offline with Lean 4.36.0. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. The [first import](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Real/Basic.lean) exists at the pinned Mathlib revision. Human review remains pending. No Comparator replay or priority claim is implied.

---

ACCEPT — The compiled `resolution`, as stated, covers both mandatory branches of FE-201 with the required quantifier order. I find no substantive economic or mathematical scope gap. My verdict concerns the supplied statement and proof, subject to the build-integrity qualification below.

## 1. Exact guarantees

Write $n=\operatorname{card}(\iota)$, $r=\texttt{minimumRate}\,\mu$, and define
$$
K=\left\lceil\max\{1,\log_2(2/r)\}\right\rceil,\qquad
m=\left\lceil\max\{1,\log_2(2n)\}\right\rceil.
$$

The actual Lean constants give the following bounds.

| Branch | Approximation factor | Mechanism |
|---|---:|---|
| Arbitrary downward-closed family | $(2K+3)(4m+5)$ | Deterministic common prices, full menu |
| Selectable family | $8K/(\delta\eta)$ | Deterministic common prices, deterministic preannounced submenu |

These follow from `ranks`, `levels`, `reductionFactor`, `sellerFactor`, `generalFactor` and `selectableFactor`.

Since $0<r\le1$ and $n\ge1$,
$$
K\le2+\log_2(1/r),\qquad m\le2+\log_2 n.
$$
Consequently both requested asymptotic rates hold, including the constant floor at $r=1$. The explicit factors are formalized. The elementary conversion to big-O is external arithmetic.

The inequality direction is correct. In particular, the selectable conclusion multiplies first-best welfare by the strictly positive $\delta\eta$. This is equivalent to the requested approximation guarantee, including for infinite expectations.

## 2. Statement and model audit

| Issue | Finding |
|---|---|
| Primitive distributions | `Profile`, `ProductLaw`, `ContinuousCDF` and `NonnegativeTypes` express independent real-valued coordinates with continuous marginal CDFs and almost-sure nonnegativity. |
| Trade probability | `tradeRate`, `minimumRate_spec` and `minimum_floor` establish the actual minimum of the primitive trade probabilities. |
| Feasibility | `Menu`, `Downward` and `F.Nonempty` cover every nonempty downward-closed family on a finite nonempty item set. |
| First best | `efficient`, `best_spec`, `firstBest_eq` and `Maximizes.item_le` identify the pointwise feasible surplus maximum. |
| Seller behavior | `accepts` implements the required cutoff. `seller_cutoff_dominates` establishes weak dominance at the seller decision. |
| Buyer information | `response` depends on buyer values, fixed prices and the acceptance set. `CommonPost` requires optimality at every availability history. |
| Budget balance | `buyerPayment`, `sellerReceipt` and `strong_budget_balance` establish exact cancellation for every realized bundle. |
| Tie rules | Both existential mechanism choices precede the universal quantifier over `Y` in `resolution`. |
| Selectability | `InPolytope`, `Selectable`, `submenus`, `mass` and `lottery` encode the incidence polytope, independent Bernoulli sampling and a common distribution over admissible witness families. |

The use of extended nonnegative coefficients in `InPolytope` is harmless. Normalization forces every relevant coefficient into $[0,1]$. The same observation applies to witness weights.

`ProductLaw` is a legitimate mathematical encoding of product independence. On this finite real-coordinate space, a measurable event satisfying `Uses J` is the inverse image of a measurable event on the corresponding coordinate block, as can be seen by fixing the complementary coordinates to zero. Ordinary product measures therefore satisfy the stated condition. The file does not separately prove that equivalence using `Measure.pi`.

I found no hidden regularity, density, bounded-support, finite-moment or computational-access assumption.

## 3. Reconstruction of the general-family proof

### Quantile reduction

`exists_cut`, `oriented_continuity` and `quantile_grid` derive the dyadic cutoffs from ordinary marginal continuity. Gaps in supports are allowed.

`retained` and `share_improves` establish monotonicity of an item's efficient contribution when its own value increases or its cost decreases.

The important independence step is `pivot_factor`. Replacing one coordinate by its cutoff makes the resulting efficient contribution independent of that coordinate. This avoids incorrectly treating efficient allocation membership as independent of the item's types.

`band_mass`, `step_bound` and `missed_bound` charge successive marginal bands to captured efficient gains at common prices. `separator` covers the remaining overlap using the minimum trade probability.

Finally, `quantile_reduction` chooses one deterministic price vector $p$ satisfying
$$
\mathbb E[\mathrm{FB}]
\le (2K+3)\,\mathbb E[\mathrm{captured}(p)].
$$

The captured allocation still uses first-best information. The subsequent recovery argument is therefore essential.

### Recovering the seller contribution

`split_capture` bounds captured welfare by the posted buyer guarantee plus the seller contribution of the matched efficient set.

Let $a$ be its expected seller contribution. `seller_finite` proves $a<\infty$, even when expected buyer values are infinite.

`seller_recovery` considers common discounted prices
$$
q_i(t)=\max\{0,p_i-t\},
\qquad t=2^j a/(2n),\quad 0\le j\le m.
$$

Let $M$ be the largest expected worst-tie gain among these prices.

- Contributions below $a/(2n)$ total at most $a/2$.
- `double_below` and `below_grid` charge each intermediate band at most $2M$.
- At the final threshold $T\ge a$, either $2M\ge a$, or `competitor_markov` bounds the probability of an excluding competitor by one half.

The critical tail argument is sound. `seller_tail` removes efficient membership before independence is invoked. `competitor_uses` and `tailWeight_local` then establish disjoint coordinate dependence. `guarded_le` forces qualifying items into every maximizing bundle, and `tail_estimate` bounds the tail by $2M$.

Thus
$$
a\le a/2+2mM+2M,
$$
which yields $a\le4(m+1)M$.

`full_menu_bound` and `arbitrary_downward_closed` combine the two stages. The final mechanism retains $F$ itself, as required.

## 4. Reconstruction of the selectable proof

The selectable branch has its own substantive price-recovery argument.

Let $z_i$ denote the probability that item $i$ belongs to the efficient allocation. `incidence_feasible` proves that $z$ belongs to the feasible incidence polytope.

`item_price` establishes, for every item, a common price $p_i\ge0$ and retention coefficient $a_i\in[0,1]$ satisfying
$$
a_i\Pr[s_i\le p_i\le b_i]\le z_i
$$
and
$$
\mathbb E[\mathrm{share}_i]
\le 8K a_i
\mathbb E[(b_i-s_i)\mathbf1_{\{s_i\le p_i\le b_i\}}].
$$

These inequalities are proved from the primitives.

- `residue_shift` charges cutoff displacement using efficient inclusion probability.
- `row_covered` and `displacement_covered` recover the corresponding contributions using product independence.
- `interpolate_hit` uses continuity without assuming monotonicity of crossing probability.
- `slab_price` handles excessive crossing probability through retention.
- `low_crossing_endpoint` handles unbounded supports.
- `grid_recovery`, `closed_separator` and `share_two_sides` combine the dyadic estimates.

Zero efficient incidence is separately handled in `item_price`.

The contention argument then uses retention probabilities $\delta a_i$. `active_law` derives the independent active-set distribution, whose coordinate probabilities are bounded by $\delta z_i$. `lottery_antitone` transfers the addability guarantee to this smaller active set.

`erase_self_event`, `credit_expectation` and `credit_average` justify factoring the item's own contribution from its addability test. `Posted.forced_subset` and `credit_total` establish purchase under every maximizing choice, with buyer-price equality excluded almost surely by `cdf_no_atom`.

Finally, `menu_recovery` averages over retention and witness families and selects a single deterministic admissible submenu. `selectable_bound` compares its outcome against first best on the original $F$.

There is no residual mechanism randomization or dependence on realized types in the existentially selected prices and menu.

## 5. Measurability, extended expectations and nonvacuity

**Tie rules.** `guarantee` takes the pointwise infimum over maximizing purchases. `measurable_guarantee` establishes measurability, and `meanGain_le` transfers the bound to any maximizing selector.

The unrestricted `Y` quantifier technically includes nonmeasurable functions. Lean's `lintegral` remains defined for them. For the economic interpretation, distinct bundles tie only on a null event under independent continuous buyer values, by conditioning on a coordinate in their symmetric difference. Consequently every maximizing selector agrees almost everywhere with the measurable `response`. This last general observation is external to the displayed proof. The mechanism itself has an explicitly measurable implementation.

**Infinite expectations.** The proof uses `ℝ≥0∞` throughout. `independent_gate` and `sum_expectations` support the required factorization and summation. The potentially dangerous conversion of seller welfare to a real number is protected by `seller_finite`. I found no invalid cancellation of infinity or implicit integrability restriction.

**Nonvacuity.** Take independent uniform buyer and seller coordinates on $[0,1]$, and let $F$ be the full powerset. Then $r=1/2$, first-best welfare is $n/6$, and common prices $p_i=1/2$ produce expected welfare $n/8$. The deterministic witness $H=F$ establishes selectability with $\delta=\eta=1$. Thus both branches have meaningful positive-welfare instances.

This example is an external analytical check. A concrete product-measure instance is not constructed in the file.

**Empty witnesses.** `empty_family_addable` correctly exposes the vacuity of unrestricted addability. `submenus` excludes that defect by requiring $\varnothing\in H$, which is equivalent to nonemptiness for downward-closed families. The family containing only the empty bundle remains permissible, but cannot independently certify positive addability. Atomic marginals are excluded by `ContinuousCDF`, as requested.

## 6. Integrity and attribution

The displayed proof contains no apparent `sorry`, custom axiom, circular estimate hypothesis or economically misleading definition shadowing. Some preliminary pricing lemmas, including `Pricing.band_comparison`, are unnecessary to the final argument and do not weaken it.

I could not independently replay Lean or inspect the output of `#print axioms resolution`. The pasted first import, `Mathlib.Basic.Real.Basic`, also differs from the usual `Mathlib.Data.Real.Basic` module path. Build reproducibility and the actual transitive axiom report therefore remain unverified. The statement-level verdict takes the stipulated compilation as given.

Cai, Goldner, Ma and Zhao (2021) should receive credit for the Result I decomposition and approximation rates under split pricing. The supplied resolution establishes the corresponding guarantees under a common per-item price, with ex-post strong budget balance.

**Final judgment — ACCEPT.** Both required rates, the full-menu requirement for arbitrary downward-closed families, the nonempty selectable witnesses, and the simultaneous guarantee over maximizing buyer choices are represented faithfully.