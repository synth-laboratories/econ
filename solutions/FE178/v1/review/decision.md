# FE178 · What the proof establishes

Automated technical review · Human review pending

Voters observe earlier neighbors’ actions and identities, with arrival order hidden. The group is specified before play and may grow with the graph.

## Strongest objection

If each voter is usually right, how can all of them be wrong more often than all of them are right? The number of voters grows. Success of each individual does not ensure that the probability of any dissenter is small. An early error by a shared source supplies a lower bound on mistaken unanimity. The proof does not need this source to account for most mistaken histories.

The event is rare. No conclusion about majority rule, typical information quality or arbitrary ex post selection of a group follows. With perfect private signals the original guarantee holds.

## Question and prior work

Itai Arieli, Fedor Sandomirskiy and Rann Smorodinsky, [*On social networks that support learning*, slide 105](https://fedors.info/papers/2020robustlearning/slides.pdf#page=105).

**Earlier result by Tohya Sugano.** [Section 3](https://arxiv.org/pdf/2612.21919#page=5) gives a reversal after unanimous purchases in an ordered deterministic network. The present result allows hidden random ordering, arbitrarily misleading unanimity and arbitrarily accurate individual choices in the same example.

The useful distinction is the observation structure and the joint asymptotic guarantee. Preserve Sugano’s priority for the earlier mechanism.

The literature comparison through 21 December 2026 is limited to accessible sources. Unindexed work, newly posted results, workshop presentations and AI-generated proofs can be missed. No claim of first discovery is made.

## Formal checks

The original verifier gave zero. The identical source passed a separate offline replay. Both outcomes are preserved.

Both the perfect-signal boundary and the stronger family are explicit declarations in the original proof. Checks of these two declarations were appended to a disposable copy.

The checks used Lean 4.36.0 and the pinned mathlib version. They reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations.

- `SocialLearning.Construction.sharp_family`
- `SocialLearning.fixed_accuracy_iff`
- `resolution`

[Original source](../lean/Solution.lean) · SHA-256 `75d7119981069d282fffac224084d24dea12e8b4a9e5d4bf642ab5852d4fc0ae`

This file retains the original proof. Any additional checks were made on copies, and any appended mathematical corollary is separate. No independent Comparator or clean-machine test is claimed. [Statement review](scope.md) addresses interpretation.

## Learning check

The learner received the [archived summary](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any intervening teaching. A separate assessor received the reference manuscript and both responses. Both used GPT-6.3 Astra in separate contexts. The counts include notation and headings, and exclude questions.

| Attempt | Words | Question | Explain | Apply | Paired result |
|---:|---:|---|---|---|---|
| 1 | 1,331 | [Exercise](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The exercise replaces the electorate by one block. The learner recovered the lost amplification step and derived the opposite posterior limit.

The [exercise](../exercise.md) is the one used on the passing attempt. The new [reading page](../one-pager.md) has no associated learner trial. No human certification has taken place.

## Reading edition

The reading copy makes the guide-error term, hidden-order averaging and race arithmetic explicit. All 31 call archives and their recorded prompts and outputs are unchanged. See [the original calls](../traces/README.md) for the earlier drafts, critiques and any unsuccessful trials.
