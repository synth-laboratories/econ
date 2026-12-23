# FE229 · Surplus from information alone in competitive markets

When aggregate incentive compatibility holds, which surplus pairs in region B of Elliott, Galeotti, Koh and Li can be implemented using only information, with all firms available?

Use the full-access pricing game of §2. There are n ≥ 2 zero-cost single-product firms. A unit mass of consumers has values θ in [0,1]^n with known law μ, possibly with atoms and with a unique favorite almost surely. Write E_i for the types whose favorite is i. Assume the paper’s aggregate incentive compatibility condition. For each firm i and each price p in [0,1] below the supremum of θ_i on E_i, the integral over E_i of max(θ_i − p, 0) against μ is at least p times μ{θ outside E_i with θ_i ≥ p}.

The intermediary observes θ and commits to any joint distribution of θ and private messages in [0,1]^n with marginal μ. Each firm observes only its own message and simultaneously sets a price in [0,1]. Use Bayesian Nash equilibrium allowing mixed pricing. The consumer knows θ and all offers and buys at most one product, maximizing value minus price against an outside option of zero. Follow the paper’s efficient tie rule. All products remain available. CS is expected consumer utility and PS is expected total profit.

Use coordinates (CS, PS). Let W be the expected highest valuation, L the sum over firms of sup_p p μ{θ_i − max_{j≠i} θ_j ≥ p}, and U the sum over firms of sup_p p μ{θ_i ≥ p}, with prices in [0,1]. Region B consists of points with CS ≥ 0, PS ≥ L and CS + PS ≤ W outside the closed convex hull of (0,W), (W − L,L) and (0,U).

Give necessary and sufficient conditions in terms of market primitives and the target pair for exact implementation in this region, including boundaries. A restatement of the equilibrium existence condition alone is insufficient. Distinguish exact attainability from closure.

Source for attribution — Matthew Elliott, Andrea Galeotti, Andrew Koh and Wenhao Li, Market Segmentation Through Information (2021 working paper, 2026 journal article), §4.4 and Figures 2 and 6 (https://academic.oup.com/restud/advance-article/doi/10.1093/restud/rdag067/8709777).

## Scope

Address only the authors' Region B question. In the headline theorem require n ≥ 2, the §2 footnote 11 decomposition into countably supported and Lebesgue-absolutely-continuous parts, the almost-sure unique favorite, aggregate incentive compatibility using the whole cube and a target in B. Include the efficient tie rule, mixed Bayesian Nash deviations, all allowed boundaries, a deterministic schedule, both directions and exact versus closure at qualified targets. Include no all-target or broader market conclusions.
