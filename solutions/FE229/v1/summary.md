# Why an undercut recovers a weak tie

Each grid test uses a continuous lower bound on deviation revenue. It pays zero at a tie and rises to the full deviation price as the offer moves far enough ahead of its rivals and the outside option. The fragile inference is that these tests eventually bound the revenue from **every weak tie** at the chosen deviation price, even if the market law puts positive mass on that tie.

Fix a firm and write $Z$ for its recommended price, $R$ for its revenue under the provisional purchase label, and $T$ for its valuation minus the buyer’s best utility from the rival offers and the outside option. The localized strict-price inequalities say that on any Borel set $A$ of recommendations and at any rational price $q\in[0,1]$,
$$
\mathbb E[\mathbf1_{\{Z\in A\}}q\mathbf1_{\{q<T\}}]
\le \mathbb E[\mathbf1_{\{Z\in A\}}R].
$$
Zero is included because a zero-price sale earns zero. Localization to arbitrary recommendation sets lets the seller use a different rational price on each part of a finite partition.

For a measurable deviation $f(Z)$, first lower the proposed price by the grid mesh $h_k=2^{-k}$, stop at zero, then round down to the grid. Call the result $f_k(Z)$. It has finitely many rational values. Apply the inequality on each set where $f_k$ is constant and add. The left side is now the expected strict-sale revenue of $f_k$. Pointwise, if $0<f(Z)\le T$, the lowered price is strictly below $T$ and converges to $f(Z)$. In particular this includes $f(Z)=T=1$. If $f(Z)>T$, the approximating price eventually exceeds $T$. At $f(Z)=0$, the entire sequence earns zero. The payoffs are bounded by one, so dominated convergence gives
$$
\mathbb E[f(Z)\mathbf1_{\{f(Z)\le T\}}]\le \mathbb E[R].
$$

Now set $f(Z)=Z$. A sale under the provisional label requires $Z\le T$, since the label maximizes buyer utility. The expected difference between $Z\mathbf1_{\{Z\le T\}}$ and $R$ is therefore both nonnegative and at most zero. The difference vanishes almost surely. Almost surely, a positive-price offer maximizing buyer utility must receive the sale. Two such offers cannot tie on a set of positive probability. The winning offer’s value equals the buyer’s utility plus its price, so it beats any tied zero-price offer under the efficient rule. This argument includes a tie with the outside option. Zero-price ties can be resolved using the prescribed residual rule because every maximizing choice in the absence of a positive-price maximizer yields zero profit.

This gives a check on a proposed outcome distribution. If two firms tie for maximum buyer utility at prices of at least $\eta>0$ on an event of probability $\alpha>0$, at least one of them loses the sale on that event. The sum across firms of expected weak-tie revenue left unpaid is then at least $\eta\alpha$. Obedience requires that sum to be zero.

In namespace `FE229`, the relevant private declarations are `strict_constant_IC`, `lowerNode`, `strict_to_weak`, `lifted_envelope`, `lifted_revenue_eq` and `efficient_profit_eq`.

[Full argument](manuscript.md)
