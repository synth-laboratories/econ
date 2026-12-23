# Two regret bounds for a single farsighted receiver

FE244 · v1 · Literature review through 23 December 2026

**The two exponents were already known in a related persuasion model.** The substantive comparison turns on what the receiver can gain by abandoning the recommendations.

## Origin and earlier results

[Martino Bernasconi, Matteo Castiglioni, Alberto Marchesi, Nicola Gatti and Francesco Trovò](https://arxiv.org/pdf/2209.03927#page=9) circulated the question in September 2022. In the [NeurIPS paper, Theorems 5–6 and the discussion on page 10](https://proceedings.neurips.cc/paper_files/paper/2022/file/6604fbf7548524576c9ee2e30b0d5122-Paper-Conference.pdf#page=10), their bandit upper and lower exponents match through two thirds. For larger sender exponents, their learning rule spends too much receiver regret on exploration to match the lower frontier. They ask whether that exploration cost can be reduced to the square root of the number of exploration rounds. Their full-feedback result assumes access to additional information. The [journal article](https://doi.org/10.1016/j.artint.2024.104245) also describes the interval on which tightness is established.

**Francesco Bacchiocchi, Francesco Emanuele Stradi, Matteo Castiglioni, Alberto Marchesi and Nicola Gatti** obtain the rate pair with high probability in [Markov Persuasion Processes, §5.3 and Theorems 4–6](https://papers.neurips.cc/paper_files/paper/2025/file/65798a76cc176c29b6bfefe84b0a03ff-Paper-Conference.pdf#page=9). They explicitly discuss the earlier gap. Their violation criterion measures what a new receiver gains at one stage. Optimistic exploration also has precedent there. [Bernasconi's dissertation, §5 and Theorem 5.6](https://tesidottorato.depositolegale.it/bitstream/20.500.14242/205968/1/thesis.pdf#page=142) treats farsighted incentives with bandit feedback and gives a common two-thirds balance.

The [We-Solve record on Econ-655, attempt 1](https://we-solve.github.io/contributions/markov-persuasion-regret-violation-tradeoffs-resolved-gap/attempt-1/r1/) also studies this tradeoff. Its worked experiment uses two actions and one decision per episode. That case has no later recommendations or continuation choices. The issue for FE244 is the interval strictly between two thirds and one. At one, sender regret is allowed to be linear.

## Why unrolling a Markov process does not suffice

A terminal label in a known tree determines its path. Observability alone would be a weak distinction. Instead consider a root with two choices. Both give zero now. One leads to a forced terminal payoff of zero and the other to a forced payoff of one. If the first is recommended, the current-period payoff difference is zero. A single receiver who can stop taking advice at the root gains one. This example separates the two incentive measures. It does not rule out transferring a method with a further argument.

FE244 fixes one receiver with perfect recall, who may choose when to stop and which feasible continuation to play without further advice. The learner updates only from reached terminals under obedience. The question asks for both bounds on the same high-probability event, uniformly over unknown fixed chance laws, in the interval above two thirds through one. It imposes no computational efficiency requirement. The lower-bound results remain those of the source.

## Search limits

Two independent automated searches checked the original and journal versions, papers citing the authors, theses, workshop records, recent preprints and public machine-generated claims. We found no earlier statement providing the missing rate pair for the specified stopping criterion and observation rule. Access to some journal and seminar material was limited. This dated comparison makes no claim of priority.
