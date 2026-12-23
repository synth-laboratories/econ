# Statement assessment

FE229 · v1 · 2026-12-23 · GPT-6.2 Sol · Human review pending

A fresh, tool-free reviewer received the question, prior-work comparison, verified Lean file, manuscript, technical note, teaching page, exercise and marking key. The report below is the recorded model output. The [review trace](../traces/scope-03.zip) contains the exact packet and disposition. The [compiler evidence](../lean/replay.json) is separate.

ACCEPT

## Positive-price ties

The strongest objection is that the limiting law initially requires the purchase label only to maximize utility. At atoms, such a label can award a positive-price sale differently from the efficient rule. I tried to break the recovery step at the worked market’s atom $(1,1/2)$ by assigning prices $(1,1/2)$ there. Both firms tie with the outside option, and each price equals its firm’s deviation threshold. If this profile is used throughout the atom, at least one firm loses a weak win worth at least $1/2$. The sum of the firms’ expected unpaid weak-win revenues is at least $1/12$.

The objection fails because `lifted_envelope` bounds the expected payoff from every measurable weak-threshold deviation by recorded revenue. Applied to the identity deviation, this reverses the expectation inequality already implied pointwise by utility maximization. Each unpaid amount is nonnegative, so `lifted_revenue_eq` forces it to vanish almost surely. In the attempted example, outcomes elsewhere cannot offset the deficit. The crucial approximation lowers each positive proposed price before rounding down. It wins strictly when the original price equals the threshold, including at price $1$. At price zero, revenue is always zero. If a positive-price utility maximizer survives, it is unique among positive-price maximizers and has strictly higher value than any tied free offer or the outside option. Otherwise all maximizing labels yield zero revenue. This verifies `efficient_profit_eq` and explains why the choice of measurable residual tie rule does not affect the criterion.

## Statement and quantifiers

`FE229.resolution` fixes $n\ge2$, a probability law on the valuation cube, a measurable efficient choice rule and a target $(c,s)$ in Region B. `lawDecomposition` requires a countably concentrated measure plus a measure absolutely continuous with respect to cube Lebesgue measure, allowing a zero component. `uniqueFavorite` uses strict comparisons almost surely. `aggregateIC` takes the supremum over the full-cube favorite group, so the cutoff is $p<1$ for every firm. The deviation domain still includes both endpoints. In `RegionB`, `W` includes an outside value of zero, which leaves the highest valuation unchanged. `L` uses the weak threshold with all rival prices zero, and `U` uses weak own-value demand. The benchmark inequalities are weak, and the entire closed hull is excluded.

`Implements` quantifies over arbitrary joint state and private-message laws with state marginal $\mu$ and over measurable price strategies. `BNE` tests every unilateral measurable replacement using only the firm’s message and its independent private draw. Measurable kernels admit the uniform-draw representation. In `bne_test`, a firm computes its candidate equilibrium price from those inputs and switches on an event determined by that price. This gives the weighted inequality without observing rivals’ messages or draws. Conversely, the state-price marginal of the limiting law supplies the recommendation law, with a conditional kernel given the state by disintegration. `direct_BNE` integrates the pure-deviation inequalities over fresh private randomization.

## Finite tests and exactness

`FiniteTest` uses one nonnegative weight per grid state, price vector and label. The only law inputs to a program are exact valuation-cell masses. Rounding down assigns boundary atoms to definite cells and keeps $1$ as a grid node. With mesh $h=2^{-k}$, the gap cutoff is $4h$, the surplus tolerances are $2h$ and $h$, and the deviation tolerance is $(2^d+1+3b)h$. The fixed schedule uses $q=j/m$ with $1\le j\le m\le k$, $1\le b\le k$, and every hat node for $0\le d\le k$. Depth zero has no deviation rows.

`lifted_finite` proves necessity by rounding. In the reverse direction, `finite_lifted` takes a weak limit of separately chosen feasible laws. Every fixed row eventually appears with error tending to zero. `hat_localization` extends the limiting inequalities to Borel recommendation events, yielding the measurable-deviation bound used above. The compact image in `attainable_closed` gives exact implementation at qualified closure targets. One infeasible depth is a finite witness with exact inputs. A finite sequence of passes leaves the positive answer open.

## Worked market and accompanying material

Against a rival charging $1/2$, each firm’s six thresholds are $1,1/2,1/4,0,0,0$. Weak-sale profits in the three positive-price intervals are bounded by $1/8,1/6,1/6$. Charging $1/2$ earns $1/6$, including the participation tie in the state with own value $1/2$ and rival value zero. For $0<q\le1/2$, the AIC right side is $q/6$ and the left side is at least $(3/2-2q)/6$. The right side vanishes above $1/2$, and the condition at zero is immediate.

The average favorite value is $7/12$. Each firm’s security profit is $1/6$ from gaps $1/2,1/2,1/4$, and its monopoly profit is $1/4$ from positive values $1,1/2,1/2,1/4$. Thus $L=1/3$ and $U=1/2$. The surplus pair $(1/6,1/3)$ satisfies the benchmark inequalities and differs from the hull’s only point at $s=L$, namely $(1/4,1/3)$. It lies in B. This arithmetic illustration is separate from the Lean result.

The manuscript and technical note track the proof. The one-pager could clarify that the full family of local tests prevents masking across recommendations in the limit. The marking key correctly gives forty cents per formerly tied sale after a one-tick undercut. The discrete price menu supplies no sequence approaching fifty cents from below.

## Attribution and disposition

The prior-work comparison credits Elliott, Galeotti, Koh and Li for the question, benchmarks, incentive condition and zero-consumer-surplus restriction, and distinguishes their consideration-set theorem. It also credits earlier obedience, finite-program and compactness methods. The supplied receipt supports derivability. The definition mapping, attempted falsification and worked calculation support acceptance for Region B. Literature coverage, originality and publication suitability remain matters for human judgment.
