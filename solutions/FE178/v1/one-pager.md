# Is unanimity always as informative as one signal?

**No.** Suppose you want to know whether a product is good. You hear that every member of a panel recommended buying it. You also know that each panelist is usually right. Even so, on hearing the unanimous recommendation, you can be almost certain the product is bad.

## What voters see

The state is red or blue, with equal odds. Each voter has an independent private signal conditional on the state, correct with the same probability $p$. Voters arrive in random order. Each sees the identities and choices of earlier neighbors, but no timestamps or order among them. Everyone wants to name the true state. The observer fixes the group before anyone acts.

## How good decisions add up to bad news

Let $A$ be the probability of unanimous red given red and $B$ the probability of unanimous red given blue. The observer’s posterior is $A/(A+B)$. To push it close to zero, the construction makes correct unanimity rarer than mistaken unanimity.

One highly connected agent normally receives excellent information. Occasionally this agent moves first, sees a bad signal and sets off the same mistake throughout the network. That event alone gives a lower bound on $B$.

In the red state, there are many separate chances for one dissenter. A local group may settle on blue early, or a normally reliable guide may send a mistaken report. The proof bounds the chance of dissent in each block even after accounting for the common source. Combining the bounds makes $A$ exponentially small while the lower bound on $B$ shrinks only polynomially.

## What the example needs

Fix any $1/2<p<1$. On sufficiently large examples every selected voter can have error below one percent and the probability of red given unanimous red can also be below one percent. Both percentages can be made arbitrarily small. A color-symmetric equilibrium exists. The estimates hold across equilibria.

Unanimity itself becomes rare. The group grows with the network, and it matters that the observer asks about **all** its members. With perfect signals the original guarantee holds.

Itai Arieli, Fedor Sandomirskiy and Rann Smorodinsky, [*On social networks that support learning*, slide 105](https://fedors.info/papers/2020robustlearning/slides.pdf#page=105).

**Earlier result by Tohya Sugano.** [Section 3](https://arxiv.org/pdf/2612.21919#page=5) gives a reversal after unanimous purchases in an ordered deterministic network. The present result allows hidden random ordering, arbitrarily misleading unanimity and arbitrarily accurate individual choices in the same example.

[Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review and limits](review/decision.md)

FE178 · v1 · Lean checked · Human review pending
