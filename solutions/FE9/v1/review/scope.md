ACCEPT

The supplied `resolution` faithfully characterizes network common learning for every graph and precision in the stated scope. I found no substantive model mismatch, missing quantifier, circular definition, or hidden economic hypothesis.

## 1. Statement and quantifier audit

| Requirement | Lean declaration | Assessment |
|---|---|---|
| Countably infinite, connected, undirected, simple, locally finite graph | `NetworkLearning.Network` | Exact |
| Closed shortest-path balls | `Network.ball` | Correct recursive construction |
| Equiprobable binary state and conditionally independent symmetric signals | `jointMass`, `atom`, `mass` | Exact finite-dimensional representation |
| Observation of every labeled signal in the ball | `Network.observe`, `Network.neighbor_observation` | Correct |
| Joint threshold on H and all immediate neighbors' preceding events | `Network.step`, `Network.step_iff_joint` | Correct |
| Synchronous iteration from the whole space | `Network.stage` | Exact |
| Greatest fixed point | `Network.common_fixed`, `Network.postfixed_le_common` | Proved |
| Every fixed threshold and every fixed vertex, with integer radii tending to infinity | `Network.learns` | Exact |
| Every imperfect precision and perfect precision separately | `resolution`, `Network.learns_perfect` | Complete |

The arbitrary origin `o` does not weaken the conclusion. `Network.learns_iff_at` proves that learning at one vertex for every threshold implies learning throughout the connected graph.

## 2. The actual graph characterization

For $1/2<p<1$, the answer is

$$
\boxed{
\forall K\in\mathbb N_{>0},\quad
\exists R,\quad\forall r\ge R,\qquad
\operatorname{graphNumber}(G,o,r,K)\ge 1-p.
}
$$

The invariant `Network.graphNumber` is defined independently of precision, posterior beliefs, learning events, and convergence probabilities.

Its ingredients are finite walk trees, demands consisting of vertex subsets, intersections with graph balls, and counts of subsets covering specified demands. The score of an eligible cardinality layer is

$$
\frac{j-K\sqrt{|A|}}{|A|},
$$

where at least a $1/K$ fraction of the $j$-subsets must satisfy the covering requirement.

`Network.scoreSet` collects feasible upper bounds on tree scores. Its infimum defines the graph number.

**This qualifies as a noncircular combinatorial condition.** Although potentially expensive to evaluate, its definition contains no economic predicate. The source question imposes no computational complexity or simplicity requirement.

The inequality includes equality. Replacing the eventual bound with a liminf inequality would potentially change the result.

## 3. Reconstruction of the argument

**Economic reduction.** `conditional_high` and `Network.step_iff_joint` establish the Bayesian update. Given the observed L-signals $S$, the relevant conditional probability is the posterior of H multiplied by the probability, under H, that a single additional shell assignment satisfies every neighbor's event. This correctly preserves correlations caused by overlapping observations.

**Finite obstruction construction.** `posterior_le_cutoff_iff` converts a posterior bound into an integer signal-count inequality. `Network.WalkTree` encodes these local failures as leaves and propagates them through covering requirements at internal nodes.

The two directions are substantive.

- `Network.tree_excludes_common` and `Network.obstruction_bound` show that an obstruction forces a uniformly positive failure probability at a sufficiently high fixed threshold.
- `Network.failed_stage_tree` and `Network.obstruction_of_low_mass` construct an obstruction from sufficiently large failure probability.

`Network.learns_iff_no_obstructions` combines these implications with the required quantifiers.

**Removal of probability from the criterion.** `layer_mono`, `cardinal_variance`, `layerCover_rich`, and `layerCover_sound` establish uniform comparisons between product probabilities and cardinality-layer counts. The soundness argument uses a controlled change of inclusion probability and a second-moment estimate. Uniformity over finite-set size is essential and is supplied.

Finally, `Network.obstruction_iff_score` and `Network.graphNumber_bound_iff` convert strict layer obstructions into the stated weak lower bound on the infimum.

## 4. Adversarial checks

- **Empty or unbounded infimum:** `Network.scoreSet_nonempty` and `Network.scoreSet_bddBelow` eliminate both concerns for the relevant positive $K$.
- **Empty shells:** `Network.shell_nonempty` proves impossibility using connectivity and infinitude.
- **Spurious observations:** Although `Family` accepts arbitrary finite sets, probability calculations enumerate subsets of the actual observation ball. Neighbor observations are restricted to their respective balls.
- **Infinite-depth shortcut:** `finite_cut` supplies local stabilization. No uniform stabilization depth across the infinite graph is assumed.
- **Perfect signals:** `posterior_perfect` and `Network.perfect_stage` establish success on the all-H observation, which has conditional probability one under H. Totalized division on impossible mixed observations does not affect the conclusion.
- **Precision dependence:** `Network.learns_mono_precision` proves upward monotonicity in precision. The characterization itself keeps precision fixed throughout each comparison.

The criterion is also substantively nondegenerate. For example, on the bi-infinite path, a sufficiently high threshold forces success to survive every assignment of the two new shell signals, eventually contradicting the posterior at an all-L observation. Conversely, on the 8-regular tree at $p=0.9$, neighboring balls overlap in at most one quarter of their vertices. Observations with at most $40\%$ L-signals form a successful postfixed family for sufficiently large radii by concentration and a finite union bound. These are independent mathematical sanity checks, outside the supplied Lean development.

## 5. Integrity and scope limits

I see no `sorry`, custom axiom, shadowed learning predicate, or assumed characterization in the supplied source. The abstract hypotheses `CoverSound` and `CoverRich` are discharged before the final theorem.

The development formalizes finite-dimensional probability laws and their consistency under restriction. It does not construct an infinite-product probability space explicitly. This is adequate because each conditional calculation and each resulting observation event depends on finitely many coordinates.

The source attribution and July 2026 model are assessed against the question's supplied specification. I have not independently inspected the referenced PDF, rerun Lean, or observed the output of `#print axioms resolution`. Accordingly, this is a statement and proof-source audit, not independent certification of the compiled artifact.

**Final verdict — ACCEPT.** The characterization is elaborate but genuinely combinatorial, and `resolution` supplies both necessity and sufficiency with the full requested domain and quantifier structure.
