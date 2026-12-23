# Statement assessment

FE233 · v1 · 2026-12-23 · GPT-6.2 Sol · Human review pending

A fresh, tool-free reviewer received the question, prior-work comparison, verified Lean file, manuscript, technical note, teaching page, exercise and marking key. The report below is the recorded model output. The [review trace](../traces/scope-05.zip) contains the exact packet and disposition. The [compiler evidence](../lean/replay.json) is separate.

ACCEPT

## Calibration under stress

The strongest potential objection is that a small, prior-preserving change in reports can invalidate the comparison with the grid maximum. At prior $2/5$, start with a constant forecast of $2/5$. A state-blind coin sending masses $4/5$ and $1/5$ to $1/3$ and $2/3$ preserves the prior and moves the forecast by $1/15$ or $4/15$. Both report groups still have event rate $2/5$, so the relabeled reports fail the grid equations. The proposed split instead assigns event masses $4/15$ and $2/15$. Dividing by the report masses gives the claimed posteriors, and the event masses sum to $2/5$. This confirms the exercise and its counterfactual.

I also checked pooling and the endpoint case at the same prior. Give old forecasts $0,1/4,3/4$ masses $1/5,2/5,2/5$, respectively, and round to $0,1/2,1$. Each interior group contributes mass $1/5$ and event mass $1/10$ to the middle report. The endpoint reports carry only their corresponding states. In general, `kernel_times_likelihood` proves that the state share times the rounding probability equals the target state share times the interpolation weight. At a zero denominator, every target mass vanishes by nonnegativity and the interpolation sum. `kernel_calibrated` applies the old calibration tests for state one and obtains the state-zero identity by subtraction. Summing out the other draw gives the correct marginal for each agent, and `rounded_feasible` preserves the state distribution. The product kernel is conditional on the old triple, so dependence given the state remains possible.

## Quantifiers and Bayesian feasibility

For each fixed real $0<p<1$ with $p\ne 1/2$ and each real $\alpha>2$, `resolution` bounds the expected $\alpha$-power of the absolute posterior gap for every probability space, measurable binary state of prior $p$, pair of measurable signals into arbitrary measurable spaces, and pair of posterior versions. `HasPrior` integrates the state-one indicator. `IsPosterior` requires signal measurability and equality of the state and posterior integrals on every event in the signal sigma algebra. A clipped conditional expectation supplies a version. Signal-measurable changes on null sets preserve the identities and the payoff, and individual null signal realizations require no pointwise probability assignment.

`actual_law` pushes forward the state and both posteriors together, preserving prior and payoff. Taking events of the form $\{X_a\in B\}$ for every Borel $B$ yields equality of the two weighted marginal measures in `Calibrated`. Conversely, `coordinate_posterior` uses that equality on every preimage event of the coordinate signal. This supplies actual Bayesian updating in one joint experiment. For weak closure, `calibrated_test` and `calibrated_of_tests` bridge measure equality and continuous tests in both directions. The manuscript’s approximation of closed-set indicators explains why those tests recover the full Borel identities.

## Finite evaluation, series and attainment

The grid matrix imposes mass one, prior $p$ and both agents’ calibration at every node, including unused nodes. The finite maximum is evaluated explicitly. `Retained` checks a positive Gram determinant, nonnegative adjugate numerators and the full residual equation. `retained_score` evaluates the resulting weights against the real powers of the grid gaps, and `fold_operation` implements the maximum using arithmetic and absolute value. The residual check rules out a normal-equations solution that misses the original constraints. In `move_support`, a nonzero kernel direction has a negative entry by the mass row. Choosing its sign for nondecreasing payoff and moving to the first vanishing weight proves that the enumeration suffices.

The manuscript independently evaluates the first nonzero grid level. On $\{0,1/2,1\}$, adding the two middle-report calibration rows equates the statewise counts of middle reports, weighted by atom mass. This bounds the mass of exactly-one-middle outcomes by twice the smaller state mass. The construction attains that bound, giving $L_2=2\min(p,1-p)2^{-\alpha}$. This simplification is an additional manuscript calculation.

Each rounded coordinate moves at most $1/n$. The derivative of $u^\alpha$ on the positive unit interval is bounded by $\alpha$, and the power extends continuously to zero. Thus `polarization_error` and `grid_approximation` give the stated $2\alpha/n$ bound for real exponents. `L_double` yields monotonicity and `L_one` gives the zero base. The first $M$ dyadic differences telescope to $L_{2^M}$, with remainder between zero and $2\alpha\,2^{-M}$, including $M=0$.

`resolution` supplies a sequence of optimal grid laws and an attaining weak cluster point. Weak metrizability gives a subsequence. The manuscript adds a lexicographic tie rule and correctly shows that every weak subsequential limit of the selected laws has the fixed prior, both calibrations and the limiting payoff. Privately revealing one coordinate to each agent realizes the maximum.

## Credit and editorial disposition

The supplied accounts credit Dubins and Pitman for the broader optimization problem, Burdzy and Pitman for the fixed-mean moment question, and Arieli and Babichenko for the high-power question. They preserve credit for earlier grid programs, approximation and attainment, as well as Liu’s countable realization result. The earlier policies and their reflected mixtures support a proposed solution on part of the prior range, conditional on Kravchenko’s stated upper bound. The numerical inequality behind that bound remains a matter for independent review.

The manuscript, technical note, one-pager and marking key agree on the substantive argument. The one-pager could describe 30 percent as the event frequency within the report group and state that the finite calculation uses exact real operations. The contribution is the explicit series, certified remainder and formal weak-limit realization. The checker receipt establishes derivability, while source verification, priority assessment and publication framing remain matters for human judgment.
