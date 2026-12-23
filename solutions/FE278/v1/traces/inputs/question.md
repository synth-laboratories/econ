# FE278 · Can small smooth changes force complex monopoly menus?

In two-good monopoly, can a C¹ perturbation of arbitrarily small norm force every optimal mechanism to exceed any fixed menu size?

One zero-cost monopolist sells two goods to one risk-neutral additive buyer. Types θ and marginal allocation probabilities x both range over S = [0,1]². A direct mechanism consists of Borel maps x:S→S and t:S→[0,∞). For every θ and report r it must satisfy
θ·x(θ) − t(θ) ≥ θ·x(r) − t(r) and θ·x(θ) − t(θ) ≥ 0.

For a joint density g, maximize ∫_S t(θ)g(θ)dθ over all such mechanisms, including randomized allocations. Count the distinct pairs (x(θ),t(θ)) assigned anywhere on S, adjoining ((0,0),0) once if absent. Use this cardinality as the menu size. Weak incentive inequalities apply even at ties.

Let D consist of the nonnegative densities integrating to one on S that are C¹ in the interior with values and first derivatives extending continuously to S. The two coordinates may be dependent. Use the norm ‖h‖ = sup_S |h| + sup_S |∂₁h| + sup_S |∂₂h|.

For every positive integer k, every f in D and every ε>0, is there a g in D with ‖g−f‖<ε for which every exactly revenue-maximizing mechanism has menu size greater than k?

Source for attribution — Patrick Lahr; Axel Niemeyer; Marek Pycia. Complex Menus in Discriminatory Pricing. Remark 3, p. 16 and model in §2, November 2026. (https://arxiv.org/pdf/2611.07128v1#page=16).

## Scope

Prove the negative answer by the explicit C¹ ball and two-entry bundle. Quantify over arbitrary admissible joint densities including asymmetric perturbations and Borel randomized direct mechanisms with everywhere IC and IR. Use true derivatives and integrals over the full square. Include the outside option and handle cutoff types. No uniqueness claim.
