# FE270 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. A compact game with six equiprobable states and five actions attains sender and receiver payoffs of one-half and one. No equilibrium confined to one designated message per action preserves this pair, even allowing randomized responses.

## Strongest objection

Could randomized messages encode a sixth lottery? Perfect receiver performance restricts responses in each cell to its row and column. All sender types can use any message and have the same objective, so each used message yields the same column probability. With an interior sender payoff both actions have positive probability and the row-column pair identifies the state. Randomization cannot free a label.

The formalization supplies a rich compact message space with the required embedded copies. `Equilibrium` imposes measurable probability kernels and Bayesian consistency. `grid_obstruction` and `no_grid_recommendation` exclude arbitrary randomized five-label strategies. [The final proof](../lean/Solution.lean#L726-L732) exhibits an unrestricted equilibrium then refutes `PayoffPreservation`.

**Boundary.** Distinct tags for the same action would expand the message alphabet. The theorem makes no minimality claim about the example or exact efficiency loss. It leaves the earlier sender-only guarantee intact.

## Attribution

[Lipnowski and Ravid, Econometrica 2020, supplement §C.2, p. 6](https://elliotlipnowski.com/wp-content/uploads/2021/03/ecta200175.pdf#page=36)

Proposition 2(3) preserves the sender’s payoff with single-action recommendations. Proposition 3 can preserve both payoffs by recommending pairs. The authors ask about doing both jobs with single actions.

[Receiver-Oriented Cheap Talk Design](https://arxiv.org/pdf/2401.03671#page=3) considers binary actions and a filter. [Mediated communication](https://doi.org/10.1145/3580507.3597808) adds a mediator. Those changes supply different communication technologies.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `814471c37715b564b1ee7e5362628becbc5a92cd08fd89ebca97ecb5f533e2a2`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,291 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Clarified the equilibrium conditions, the report that coincides with an action label and why almost-sure receiver performance suffices without continuous responses. Added the existence argument for maximizing messages. The proof, original model audit, provenance and all 20 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
