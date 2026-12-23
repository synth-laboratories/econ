# Balancing both edges under asymmetric dependence

Write $(a,b)$ for the two values on the unit square. Their joint density $g$ is within $1/2000$ of $45/(1+4a+4b)^3$ in the sum of the uniform norms of the density and both first partials. The bundle sells when $a+b$ reaches the cutoff price $p$. Choose $p$ between $9/20$ and $23/50$ so the interior weight below the cutoff integrates to one. This price condition balances the right and top edges together. The fragile step is obtaining a separate balance on each edge while keeping all upper-tail integrals nonnegative. Those integrals matter because the bundle’s utility advantage over any truthful competing mechanism is nondecreasing along each edge.

Start with the diagonal assignment of sale-region weight $w_g=3g+a\,\partial_1g+b\,\partial_2g$. Assign points with $a\ge b$ to the right edge and the rest to the top. On each edge, subtract the assigned marginal weight from the boundary density. Call the resulting residuals $e_R$ and $e_T$. At the balancing price their integrals sum to zero. Write the two integrals as $d$ and $-d$. The two residuals are each within $1/500$ pointwise of the same reference function $R_p$, obtained from the center density at that price. Therefore

$$
2|d|=\left|\int_0^1(e_R-e_T)\,ds\right|\le\frac2{500}.
$$

Let $L=[1/4,9/20]$ and $J=[11/20,3/4]$. Take $(B,C)=(L,J)$ for $d\ge0$ and $(B,C)=(J,L)$ for $d<0$. Add the signed weight $Q=25d\,\mathbf 1_B(a)\mathbf 1_C(b)$ to the right assignment and subtract it from the top assignment. A positive transfer draws from the top part of the sale region, since on $L\times J$ the second coordinate is larger. A negative transfer draws from the right part, since on $J\times L$ the first is larger. On both rectangles the sum of valuations exceeds the price, and the available weight is at least $5/48-3/2000>1/20$. The transfer density has magnitude at most $25/500=1/20$.

Each band has length $1/5$. Integrating $Q$ horizontally gives $5d\,\mathbf 1_C$, and integrating vertically gives $5d\,\mathbf 1_B$. The corrected residuals are $E_R=e_R-5d\,\mathbf 1_C$ and $E_T=e_T+5d\,\mathbf 1_B$. Their integrals are both zero. On any subinterval of $[0,1]$, the integral of either corrected residual differs from that of $R_p$ by at most $1/250$. The original discrepancy contributes at most $1/500$ and the correction at most $|d|\le1/500$.

The reference is at most $-1/25$ on $[0,1/5]$ and at least $1/18$ on $[4/5,1]$. The correction vanishes on both intervals, so the lower interval has a nonpositive corrected residual and the upper interval has a nonnegative one. Zero total mass converts a nonpositive initial integral into a nonnegative tail. For a middle cutoff $s$, the reference is either nonpositive throughout $[0,s]$ or nonnegative throughout $[s,1]$. The first case gives an initial integral at most $-1/125$ before correction. The second gives a tail of at least $1/90$ before correction. Both margins exceed the possible error $1/250$.

A testable consequence of the prescribed transfer is that each corrected residual integrates to zero and each tail starting in $[1/5,4/5]$ has mass at least $1/250$. These quantities can be computed from the density, its first partials, and the balancing price.

In namespace `FE278`, the private source declarations `surplus_sum` and `surplus_close` yield the bound on imbalance. `transfer_split` proves nonnegativity, `transfer_right` and `transfer_top` give the marginals, and `corrected_tails` proves the tail inequalities used by `bundling_certificate`.

[Full argument](manuscript.md)
