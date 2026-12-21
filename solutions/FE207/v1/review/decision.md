# FE207 · What the proof establishes

Automated technical review · Human review pending

In a connected undirected unweighted graph, no endpoint can strictly reduce its sum of distances by replacing one incident edge. Ties are allowed.

## Strongest objection

A large diameter and long designated routes are insufficient. A single new shortcut could benefit the swapping vertex. The proof separately controls retention of the old edge and the gain offered by a replacement. The construction also has to establish lower bounds on actual shortest paths.

The sizes form an unbounded sequence. This does not prove the rate at every size, strict stability, resilience to edge deletions or the corresponding result in the purchased-edge network creation game.

## Question and prior work

Noga Alon, Erik Demaine, Mohammad Taghi Hajiaghayi and Tom Leighton, [*Basic Network Creation Games*, p. 3](https://www.tau.ac.il/~nogaa/PDFS/adhl4.pdf#page=3).

**Earlier solution to unboundedness by Morteza Alimi, Davide Bilò, Hans Gawendowicz and Pascal Lenzner.** [Theorem 1.4](https://arxiv.org/pdf/2612.27395#page=4) gives strict swap equilibria of unbounded diameter. Their rate is compatible with a polylogarithmic upper bound. The result here excludes every such bound for ordinary swap stability.

Do not attribute unboundedness itself to the new construction. Also compare the [structural results of Abiad, Alvarez and Messegué](https://arxiv.org/abs/2304.12795).

The literature comparison through 21 December 2026 is limited to accessible sources. Unindexed work, newly posted results, workshop presentations and AI-generated proofs can be missed. No claim of first discovery is made.

## Formal checks

The submitted Lean file passed its original verifier.

A separate proof appended to an audit copy establishes the positive lower bound $\exp(c\sqrt{\log n})$ for a fixed $c>0$ on graphs of arbitrarily large order. The submitted resolution disproves the polylogarithmic conjecture.

The checks used Lean 4.36.0 and the pinned mathlib version. They reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations.

- `FE207.Construction.quantitative_diameter`
- `arbitrarily_large_counterexamples`
- `resolution`

[Original source](../lean/Solution.lean) · SHA-256 `c05ff9a37616db4bf43fe64ca005007f64c151f46c3571c49e0babaa2399deae`

This file retains the original proof. Any additional checks were made on copies, and any appended mathematical corollary is separate. No independent Comparator or clean-machine test is claimed. [Statement review](scope.md) addresses interpretation.

## Learning check

The learner received the [archived summary](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any intervening teaching. A separate assessor received the reference manuscript and both responses. Both used GPT-6.3 Astra in separate contexts. The counts include notation and headings, and exclude questions.

| Attempt | Words | Question | Explain | Apply | Paired result |
|---:|---:|---|---|---|---|
| 1 | 1,274 | [Exercise](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [REVISE](../traces/assessment1.zip) |
| 2 | 1,618 | [Exercise](../traces/challenge-retry1.zip) | [Reconstruction](../traces/teachback2.zip) | [Transfer](../traces/transfer2.zip) | [PASS](../traces/assessment2.zip) |

The manuscript went through three rounds of revisions. A separate referee examined the final revision before the first reader trial. The first reconstruction confused discarding an entire region with removing individual destinations. The follow-up lesson clarified this distinction. The second trial passed both tasks. Its simultaneous-swap conclusion needs an additional assumption and is outside the submitted theorem.

The [exercise](../exercise.md) is the one used on the passing attempt. The new [reading page](../one-pager.md) has no associated learner trial. No human certification has taken place.

## Reading edition

The reading copy distinguishes the quantitative corollary from the submitted statement and credits the earlier unboundedness theorem. It specifies reduced scalar paths, the number of available labels after failed draws, and the stronger bound used in the formal schedule. All 59 call archives and their recorded prompts and outputs are unchanged. See [the original calls](../traces/README.md) for the earlier drafts, critiques and any unsuccessful trials.

[Separate Lean corollary and replay](corollary.md)
