ACCEPT — `resolution : ¬ FE270.PayoffPreservation` faithfully resolves the stated pilot question in the negative. The counterexample is nonvacuous, and the impossibility argument establishes a stronger obstruction than required.

## 1. Statement and quantifier audit

| Requirement | Lean declaration | Assessment |
|---|---|---|
| Compact metrizable, nontrivial spaces | `PayoffPreservation` | Faithful |
| Borel probabilities and weak topology | `WeakLaw`, `weakTests`, `weakLawTopology` | Faithful on the specified compact spaces |
| Designated copies of actions, lotteries and beliefs | `Copies`, `messageCopies` | Explicit topological embeddings |
| Full-support common prior and continuous utilities | `Game`, `grid` | Faithful |
| Three Borel probability kernels | `Profile`, `BorelKernel`, `Equilibrium` | Faithful |
| Bayesian consistency as joint measures | `JointLaw` | Equivalent formulation using measurable nonnegative tests |
| Receiver optimality at every message | `Equilibrium.receiver` | Correct, including off-path messages |
| Sender support optimality at every state | `Equilibrium.sender` | Correct, including prior-null states |
| Union of conditional supports and positive following | `usedMessages`, `Recommended` | Exact |
| Same game and both ex ante payoffs | `PayoffPreservation`, `payoffs` | Correct |

Quantification over every equilibrium profile is equivalent here to quantification over every attainable equilibrium payoff pair. The replacement profile is unrestricted except for equilibrium, recommendation and payoff equality.

The theorem direction is correct. One admissible game and one unattainable-by-recommendation equilibrium payoff pair suffice to negate the universal assertion.

## 2. Independent reconstruction

The counterexample uses six equally likely states arranged in a $2\times3$ grid and five actions consisting of two row guesses and three column guesses.

At state $(i,j)$,

- The receiver earns one from guessing row $i$ or column $j$, and zero otherwise.
- The sender earns zero from every row action and one from every column action.

These are `Cell`, `Act`, `uS`, `uR` and `gridPrior`.

**Attainment.** Reveal the state and have the receiver randomize equally between its correct row and correct column. At every message, including unused messages, assign the posterior concentrated on its decoded state and use the corresponding lottery.

The receiver is optimizing everywhere. Every message gives the sender exactly $1/2$, so every sender type is optimizing. Bayesian consistency follows from the decoder being a left inverse of the reporting map.

This establishes the payoff pair
$$
(U_S,U_R)=(1/2,1).
$$

The relevant declarations are `separating_bayes`, `reveal_equilibrium` and `reveal_payoffs`.

**Impossibility.** Suppose a recommended equilibrium attains the same pair.

1. Receiver utility is bounded above by one. Attaining one in expectation forces perfect receiver performance almost surely at every state, since every state has positive prior probability.
2. Transparent motives and sender optimality imply that every maximizing message gives the common sender payoff $1/2$.
3. Consequently, each state must have an available designated message whose response assigns positive probability to both row and column actions and is perfect at that state.
4. Such a response identifies a unique state. Its row action determines the row, and its column action determines the column.
5. Six states therefore require six distinct designated messages. Only five exist.

This is precisely the argument implemented by `ae_at_ceiling`, `common_sender_value`, `same_cell` and `grid_obstruction`.

Crucially, the proof allows arbitrary sender randomization and arbitrary receiver lotteries. It never assumes that the replacement equilibrium reveals the state. Revelation is forced by the two payoff requirements and sender optimality.

## 3. Adversarial checks

**Nonvacuity.** `gridPrior_probability` and `gridPrior_atom` certify a genuine full-support probability. `messageCopies` constructs the required embeddings into a finite product of discrete spaces and compact cubes. `grid_failure` supplies an actual equilibrium witness.

Even the recommendation class is economically nonempty. A pooling equilibrium recommending one fixed row, with prior beliefs and that row played at every message, satisfies positive following. Its payoff is $(0,1/2)$. This additional sanity check is informal.

**Support versus almost-sure optimality.** `ae_topSupport` justifies the passage from the original pointwise support restrictions to the weaker almost-sure hypotheses used by `grid_obstruction`. `no_grid_recommendation` performs that passage explicitly. There is no substitution of an almost-sure equilibrium definition.

**Integration shortcuts.** Lean's convention that an undefined Bochner integral equals zero creates no loophole. `ae_at_ceiling` derives integrability from the nonzero target. The actual equilibrium utilities are bounded and measurable.

**Message-space richness.** `masses_embedding` establishes the weak-law embeddings through atom probabilities. The construction does not replace the required rich message space with five messages. Only the proposed replacement equilibrium is restricted to five labels.

**Positive following.** `Recommended` includes the strict positive-probability requirement. The impossibility proof uses only its first conjunct, which strengthens the negative result.

**Integrity.** I find no apparent `sorry`, custom axiom, misleading shadowing, circular assumption or substitution of the desired conclusion into a hypothesis. `Classical.axiomOfChoice` is ordinary classical choice. The supplied text includes `#print axioms resolution`, but its output is absent. I could not independently rerun Lean or inspect the compiled environment, so this is a source-level integrity assessment.

## 4. Ambiguity and scope

The important interpretation is that each pure action has **one designated recommendation message**. `Copies.label` captures this interpretation exactly. Allowing multiple distinguishable messages carrying the same action recommendation would change the question and invalidate the five-label counting bound.

The formalization also interprets identified copies as topological embeddings. That is a natural reading, and the concrete counterexample satisfies it explicitly.

The result concerns the supplied working formulation. It does not establish equivalence to every possible interpretation of the cited paper's surrounding model or independently verify the attribution.

**Verdict:** No substantive mathematical or statement-level blocker. `resolution` covers the full universal question through a valid, explicit counterexample.