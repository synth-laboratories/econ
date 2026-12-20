# FE-142 · Preservation of sharp second-best welfare under market constraints

*Human review pending*

## Setting and result

Consider a finite market of unit-demand buyers and sellers who each own one object. Buyer values $v_i$ and seller opportunity costs $c_j$ are mutually independent, nonnegative, and integrable. Buyers have monotone hazard rates (MHR), meaning that $\log\Pr(V_i\geq x)$ is concave wherever survival is positive. Seller distributions are otherwise unrestricted.

A public family $\mathcal F$ determines feasible matchings and is downward closed, so deleting trades preserves feasibility. Total welfare includes retained endowments,

$$
\mathcal W(m)=\sum_j c_j+\sum_{(i,j)\in m}(v_i-c_j).
$$

First-best welfare $\mathrm{FB}$ is expected maximum feasible welfare. Second-best welfare $\mathrm{SB}$ is the supremum achievable under Bayesian incentive compatibility, interim individual rationality, and nonnegative expected net receipts.

**Arbitrary downward-closed matching restrictions preserve the sharp bilateral welfare guarantee.** Writing $\alpha^\star$ for the worst-case bilateral ratio,

$$
\boxed{
\inf_{\rm downward\ closed}\frac{\mathrm{SB}}{\mathrm{FB}}
=\inf_{\rm unrestricted}\frac{\mathrm{SB}}{\mathrm{FB}}
=\inf_{\rm bilateral}\frac{\mathrm{SB}}{\mathrm{FB}}
=\alpha^\star.
}
$$

The infima exclude zero denominators. Bilateral markets with finite-support sellers already determine the common constant.

## The crux

Efficient trading can require information rents exceeding available revenue. Matching constraints introduce another difficulty because selecting one trade may displace several profitable alternatives. The proof must incorporate this opportunity cost while preserving the bilateral welfare and revenue bounds.

Fix a proposed bilateral guarantee $a\in[0,1]$. For every $t\in(0,1)$, seek a mechanism satisfying

$$
(1-t)(\mathbb E[\mathcal W]-a\,\mathrm{FB})+tN\geq0,
$$

where $N$ denotes expected net receipts. Weighting the two objectives allows the construction to proceed edge by edge.

## Derivation and transfer

For buyer survival $T$, define the upper quantile $b(r)=\sup\{p:T(p)\geq r\}$ and mean excess $D(p)=\mathbb E[(V-p)_+]$. Allocating to the highest fraction $r$ of buyer values generates consumption welfare and threshold revenue

$$
W(r)=D(b(r))+rb(r),\qquad R(r)=rb(r).
$$

Both curves are concave. MHR additionally implies that buyer surplus per allocated unit, $[W(r)-R(r)]/r$, is nondecreasing in $r$.

Bilateral incentive constraints bound expected buyer payments by $\mathbb E_C[R(y(C))]$, where $y(c)$ is the seller’s interim trade probability. Seller incentives make $y$ nonincreasing and require rent of at least $L_y(c)=\int_c^\infty y(q)\,dq$. Convex separation over finite seller priors and compactness yield one rule satisfying, simultaneously at every cost,

$$
\begin{aligned}
0\leq{}&(1-t)W(y)+tR(y)-cy-tL_y(c)\\
&+(1-t)[(1-a)c-aD(c)].
\end{aligned}
$$

Now fix an edge and all other reports. Comparing efficient matchings produces three eligibility conditions, comprising a buyer threshold, a seller threshold, and a surplus cutoff $v-c\geq k$, with ties resolved by fixed priority. Downward closure ensures $k\geq0$.

Conditioning on efficient eligibility at zero seller cost preserves MHR. In this conditional distribution, let $s(c)$ denote the fraction passing the surplus cutoff. When the seller qualifies, retain the highest fraction

$$
z(c)=\min\{y(c),s(c)\}.
$$

Otherwise retain nothing. Optimality of $s(c)$ at price $c+k$ gives

$$
L_z(c)\leq W(s(c))-(c+k)s(c).
$$

Together with the surplus-per-unit inequality, this bound preserves the weighted guarantee after clipping, replacing $D(c)$ by the edge’s actual efficient gain in conditional expectation.

Critical payments implement the retained trades truthfully. Summing across edges counts each seller’s zero-cost endowment allowance at most once. Separation across weights, concave blending of allocation ranks, and a limiting argument using Fatou’s inequality then deliver both objectives exactly.

## Sharpness and scope

Every admissible market admits a dominant-strategy truthful, ex post individually rational mechanism achieving $\alpha^\star\mathrm{FB}$ or more with nonnegative expected receipts. Adjusting interim transfers alternatively achieves exact budget balance at every profile and seed under Bayesian incentives and interim participation.

Bilateral inclusion establishes sharpness. The theorem concerns worst-case total-welfare ratios across market classes. Individual market ratios may change.

The independently established bounds are $\tfrac12\leq\alpha^\star<0.999$. The cited estimate $\alpha^\star\approx0.911389$ remains conditional on verification of the external bilateral result and equivalence of its economic assumptions.
