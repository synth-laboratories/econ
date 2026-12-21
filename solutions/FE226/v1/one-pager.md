# How much can an odd population of Bayesians disagree?

**The answer depends on both the prior and the number of people.** Imagine an adviser who can give each person a private message about a binary event. The adviser wants people in the same room to disagree as much as possible. Revealing the truth to everyone would make them agree. Giving no information would do the same.

## Why disagreement has a ceiling

Suppose there are $n$ people, the event has probability $p$, and each person reports the true probability given their own message. Let $S$ be the sum of these posteriors and $\theta$ the outcome, zero or one.

Bayes’ rule implies that a person’s squared posterior and the product of their posterior with the outcome have the same expectation. Complete the square and the expected variance of opinions in the room becomes

$$
\frac{p(1-p)}4-\frac{1}{n^2}\,\mathbb E\!\left[\left(S-\frac n2(\theta+p)\right)^2\right].
$$

To reach the ceiling, the total must hit a particular value every time, with a different target in each state.

## Why odd numbers matter

With an even population one can tell half the people the truth and leave the other half uninformed. With three people, the ceiling is attainable when the prior lies between one third and two thirds, as well as at the two degenerate priors. Larger odd groups have additional isolated priors where exact balancing works. Between these points, the targets clash with individual Bayesian updating.

## How to find the best feasible value

For very small priors there is a direct formula. In the remaining gaps, consider finite trees. Adjacent nodes represent opposite states. A message shared across their endpoints must have a posterior consistent with the two probability weights. This turns calibration into a local equation on each edge.

Mixing at most two trees suffices. The difficult direction is ruling out better outcomes under arbitrary private signals. A supporting inequality for the tree calculation extends to every calibrated law, yielding that upper bound. The optimization can be large, but a finite collection of messages always attains the maximum.

Itai Arieli and Yakov Babichenko, [*A Population’s Feasible Posterior Beliefs*, §4 after Proposition 2](https://arxiv.org/pdf/2202.01846#page=14).

The source gives the general ceiling and earlier attainment results. The odd-population calculation distinguishes where that ceiling is attainable from where a different maximum applies. Compare also [Cichomski’s earlier variance bounds](https://arxiv.org/abs/2007.0802).

[Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review and limits](review/decision.md)

FE226 · v1 · Lean checked · Human review pending
