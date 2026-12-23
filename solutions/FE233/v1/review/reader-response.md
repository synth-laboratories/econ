1. The designer can correlate the two private signals, including conditional on either state. Each forecast \(X_i\) must equal the probability of the event given that forecaster’s own signal. In particular, if \(S\) is the event indicator, then \(\mathbb E[S\mid X_i]=X_i\).

2. The objective is to maximize \(\mathbb E[|X_1-X_2|^\alpha]\) for \(\alpha>2\). The whole experiment must preserve the given common prior \(\Pr(S=1)=p\), where \(0<p<1\) and \(p\ne 1/2\). Calibration then gives \(\mathbb E[X_i]=p\) for each forecaster.

3. The only cases receiving the new report \(1/3\) come from the old \(0.40\) group, so their event frequency is still \(0.40\). The new report understates that frequency by \(1/15\) and fails calibration.

4. The weights with average \(2/5\) are \(4/5\) at \(1/3\) and \(1/5\) at \(2/3\). All masses below are relative to the old group.

   | Report | Total mass | Event mass | Event frequency |
   |---|---:|---:|---:|
   | \(1/3\) | \(4/5\) | \(4/15\) | \((4/15)/(4/5)=1/3\) |
   | \(2/3\) | \(1/5\) | \(2/15\) | \((2/15)/(1/5)=2/3\) |

   The event masses add to \(2/5\), and the nonevent masses add to \(3/5\). The split preserves the group’s contribution to the prior.

5. On \(G_n=\{0,1/n,\ldots,1\}\), maximize the payoff over nonnegative masses on \((S,X_1,X_2)\) with total mass one and event mass \(p\). At each report \(v\) for each forecaster, impose that the event mass equals \(v\) times the report’s total mass. These are linear constraints, and the payoff is linear in the masses. The feasible set is a compact polytope, so a maximum \(L_n\) occurs at a vertex and can be found by enumerating independent supports.

   For an old report \(x\), choose weights \(w_v\) on its adjacent grid points with \(\sum_v v w_v=x\). In the old \(x\) group, allocate event mass \(v w_v\) and nonevent mass \((1-v)w_v\) to \(v\). The totals match the group’s supplies \(x\) and \(1-x\), and pooling preserves calibration because each contribution to \(v\) has event mass \(v\) times its total mass. Apply this to both forecasters with independent draws conditional on the state and the two old reports, each using its own old report and the state. Each report moves by at most \(1/n\), so the absolute gap changes by at most \(2/n\). Since \(t^\alpha\) has derivative at most \(\alpha\) on \([0,1]\), the expected payoff changes by at most \(2\alpha/n\). The rounded law is feasible on the grid, and every feasible grid law is feasible for the unrestricted problem. Thus
   \[
   0\le V-L_n\le \frac{2\alpha}{n}.
   \]

   The dyadic grids are nested, so \(L_{2^k}\) is nondecreasing. On \(\{0,1\}\), calibration forces both reports to equal the state, giving \(L_1=0\). Hence
   \[
   V=\sum_{k=1}^{\infty}\bigl(L_{2^k}-L_{2^{k-1}}\bigr),
   \qquad
   0\le V-L_{2^K}\le 2\alpha\,2^{-K}.
   \]
   Optimal dyadic grid laws have a weakly convergent subsequence on the compact space \(\{0,1\}\times[0,1]^2\). The prior, payoff, and calibration identities \(\mathbb E[(S-X_i)f(X_i)]=0\) for all continuous \(f\) pass to the limit. These identities imply \(\mathbb E[S\mid X_i]=X_i\) because continuous tests determine finite signed measures on \([0,1]\). Draw from the limiting law and privately reveal \(X_i\) to forecaster \(i\). This realizes payoff \(V\).

6. With a coin independent of the event within the group, the event masses at \(1/3\) and \(2/3\) are \((4/5)(2/5)=8/25\) and \((1/5)(2/5)=2/25\). Their sum is \(2/5\), so the prior is preserved. The moves are \(1/15\) and \(4/15\), both within the grid step \(1/3\). But each report has event frequency \(2/5\), and with no other contributions, both fail calibration. The grid maximum bounds the payoffs of feasible grid laws, so that comparison cannot be justified for this experiment. Any other rounding rule used in the same argument must establish calibration as well as prior preservation and the movement bound.