# FE233 · Two-agent posterior polarization with an asymmetric prior

For each fixed asymmetric binary prior and each real exponent α > 2, what is the greatest expected α-th power of the distance between two Bayesian posteriors?

For every p in (0,1) other than 1/2, fix a common prior P(θ = 1) = p on a binary state. A designer chooses an arbitrary joint distribution of the state and two private signals S₁ and S₂ preserving that prior. The signals may be correlated conditional on the state. Agent i sees only Sᵢ and forms the posterior Xᵢ = P(θ = 1 | Sᵢ).

For each real α > 2 determine the exact supremum of E[|X₁ − X₂|^α] over these information structures as a function of p and α. Establish sharpness and specify maximizing information structures or settle nonattainment. The prior is held fixed throughout each optimization. No identical-marginal or conditional-independence restriction is imposed.

Source for attribution — Itai Arieli and Yakov Babichenko, A Population’s Feasible Posterior Beliefs (2022 preprint, 2024 publication), §4 footnote 4, residual asymmetric-prior case (https://arxiv.org/pdf/2202.01846#page=13).

## Scope

Give a series of explicit finite operations with certified error for each real exponent above two and fixed asymmetric prior. Specify an attaining information structure by weak limits. Formalize feasibility as actual Bayesian updating, including arbitrary signal spaces in the upper bound, and the two-coordinate realization. Keep the prior fixed. Do not claim a closed form, algorithmic exact optimizer, or finite exact signaling scheme.
