**ACCEPT** — The Lean resolution faithfully refutes the universal assertion in the pilot scope. The stronger counterexample family is also formally proved, with important distinctions concerning its quantifiers.

## 1. Statement and model audit

`SocialLearning.PilotClaim` (582–589) matches question.md, line 11. It universally quantifies over finite graphs, admissible signal accuracies, equilibria satisfying joint color symmetry, and fixed nonempty groups with positive conditioning probability.

| Requirement | Lean declarations and lines | Assessment |
|---|---|---|
| Finite undirected graph | `Network` (225–228), `PilotClaim` (582–589) | Symmetric, loopless adjacency on a finite vertex type. |
| Independent private signals | `bitMass` (248), `signalMass` (387–388), `signal_correct` (395–411) | Correct conditional product distribution. |
| Hidden arrival order | `Rank`, `orders` (235–246), `jointMass` (445–448) | Uniform average over every permutation, independent of signals and state. |
| Information available to agents | `Strategy` (230–233), `reports` (414–415) | Own signal and identity-indexed earlier-neighbor actions only. |
| Bayesian Nash equilibrium | `accuracy` (105–106), `IsEquilibrium` (504–507), `equilibrium_iff_pointwise` (1006–1055) | Unrestricted behavioral deviations under the fair prior. |
| Joint color symmetry | `JointSymmetric` (489–491) | Reverses state, the entire signal vector and the entire action vector jointly. |
| Conditioning event | `unanimous` (38–39), `agreementMass`, `posteriorRed` (108–113) | Exactly the specified group's red unanimity, with outsiders marginalized. |

The continuous-time reduction is explained at lines 218–223. Independent continuous uniform arrivals induce uniformly distributed strict permutations almost surely. That measure-theoretic reduction is outside Lean, but mathematically valid under the stated information restrictions.

Behavioral randomization uses independent private draws (`pathMass`, 422–424). This is appropriate for standard Bayesian Nash equilibrium with one action per agent.

## 2. Nonvacuity and posterior

Write $A=\Pr(U\text{ all red}\mid R)$ and $B=\Pr(U\text{ all red}\mid B)$. The formal posterior is exactly

$$
\frac{A}{A+B},
\qquad
\Pr(U\text{ all red})=\frac{A+B}{2}.
$$

The positivity premise therefore has the correct normalization. The proof establishes positivity before dividing (`posterior_of_pin_estimates`, 3857–3898). Separately, `independent_agreement_positive` (3844–3852) establishes positive likelihood in either state for the constructed independent group when $p<1$.

Equilibrium existence is substantive. `Cubical.box_choice` (9150–9199), `mirror_equilibrium` (9458–9478), and `symmetric_equilibrium_exists` (9483–9492) construct a symmetric equilibrium satisfying unrestricted deviations. `mirror_joint_symmetric` (9294–9297) verifies the required joint-law symmetry.

The counterexample does not rely on an empty equilibrium class or a null event.

## 3. Reconstruction of the counterexample

`Vertex` and `Adj` (9659–9716) specify an explicit finite graph with a hub, shared centers, private guides, leaves, relays, peer cliques and voters. `vertexFintype` (9814–9818) establishes finiteness. `Sizes.group` (9804) and `Sizes.plan` (10111–10151) select all voters before play. `independent_group` (10100–10108) proves they are pairwise nonadjacent.

The decisive argument compares two likelihoods.

- **Wrong unanimity.** A first-arriving hub can receive the wrong signal and induce widespread agreement with its mistake. `wrong_first_voter` (6582–6606) and `wrong_first_group_bound` (6775–6818) bound the exceptions. `firstPinnedMean_lower` (3688–3692) restores the genuine first-arrival and signal probabilities.
- **Correct unanimity.** For either imposed hub color, local configurations disrupt agreement through contrary peer reports or a mistaken private guide. `late_disruption` (8267–8304), `early_disruption` (8309–8356), and `slot_loss_lower` (8522–8550) establish these opportunities. `pinned_blocks_bound` (7415–7457) multiplies block bounds using relative-order averaging.

Crucially, the imposed hub actions are auxiliary comparisons. `ordinary_mean_le_pins` (3632–3648) and `posterior_of_block_budgets` (8647–8667) return to the ordinary equilibrium law. The observer never conditions on the hub being first.

With `parameters` (10472–10481), the estimates yield, for sufficiently large admissible $n$,

$$
A\le 2(1-n^{-15})^{n^{16}},
\qquad
B\ge \frac{1-p}{2|V|}.
$$

`Scale.block_power` (10666–10675), `wrong_small` (10939–10961), and `comparison_test` (10963–10980) make the resulting strict posterior comparison effective. The numerical hypotheses are discharged by `Scale.numerical` and `fits` (10984–11009).

## 4. Stronger family and theorem direction

**Yes, the stronger family is formally proved.** `UniformWitness` (11016–11022), `SharpWitness` (11542–11545), and `sharp_family` (11547–11559) establish that for every fixed $1/2<p<1$ and every $\varepsilon>0$, all sufficiently large members of the specified graph sequence have:

- A fixed nonempty independent voter group, transitive under group-preserving graph automorphisms.
- At least one jointly color-symmetric equilibrium.
- Positive red-unanimity probability and posterior below $\varepsilon$ at **every equilibrium**.
- Ex ante error below $\varepsilon$ for every selected voter at every equilibrium.

The threshold can depend on $p,\varepsilon$. The group grows with the graph. The theorem does not establish a uniform threshold across all accuracies, whole-graph vertex transitivity, or arbitrarily accurate decisions by every graph vertex.

`fixed_accuracy_iff` (11056–11080) proves that the universal assertion holds exactly at $p=1$. `resolution` (11567–11575) specializes the negative direction to $p=2/3$. This is sufficient to refute the original universal question. The stronger `sharp_family` is separately proved and unnecessary for that final contradiction.

## 5. Integrity and verification limits

The source SHA256 matches the supplied digest. I found no admitted proofs, custom axioms, apparent declaration shadowing, or degenerate probability definitions. `compiler.log`, line 4, reports only `propext`, `Classical.choice`, and `Quot.sound` for `resolution`. The unreachable-tactic warning does not invalidate the argument.

Harbor's historical `compiled_only` grade remains zero. The separate offline replay reportedly passed on identical bytes. I inspected the supplied evidence without executing Lean or independently replaying compilation.

**Conclusion:** The formal counterexample answers the full pilot question negatively, including the hidden-order averaging, equilibrium symmetry, ex ante group selection and positive-probability requirements.