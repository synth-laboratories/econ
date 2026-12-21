# Must optimal contest prizes reach the target rank?

A contest designer wants the runner-up to perform as well as possible. Should at least the top two finishers receive prizes? Imagine four contestants, each privately watching a risky process with positive drift. A contestant chooses when to stop. The value at stopping determines rank. The designer divides one unit of prize money according to rank and must leave last place unpaid.

### Why the target rank is tempting

A cutoff awards equal prizes down to a chosen rank and nothing below it. With positive drift, Nutz and Zhang proved that some cutoff maximizes the expected performance at the target rank. They also proposed a lower bound on how far the prizes should extend. For the runner-up this would require an optimal cutoff paying two or three people.

**One prize can beat both.** Set volatility to one, drift to one-half and starting wealth to the natural logarithm of 400/301. These values lie inside the model’s admissible range. The equilibrium formula translates the chance of each finishing rank into a performance level at each percentile.

Before that translation, averaging the prize curves over runner-up percentiles favors two prizes. The translation is convex. At the chosen parameters it stretches the high end of the single-prize curve so much that the order reverses, even though the organizer cares about second place.

### How to rule out a tie

The runner-up’s percentile is the second highest of four independent uniform draws. Its density is $12y^2(1-y)$. The equilibrium formula contains a logarithm. A polynomial below that logarithmic transformation bounds the single-prize performance from below. Another polynomial bounds both wider cutoffs from above on the smaller range they use.

Integrating the polynomials against the percentile density gives exact fractions. The single prize clears 79/200. Each rival falls below it. No rounding decision or simulation is needed.

The formal proof refutes the proposed lower bound under the supplied equilibrium law. Combining it with the authors’ separate existence theorem means a single prize achieves the global maximum here. Other optimal prize vectors might exist. Nothing in this example says an organizer should always concentrate the purse.

[Nutz and Zhang, Reward Design in Risk-Taking Contests, Remark 3.13(b)](https://arxiv.org/pdf/2102.03417#page=13) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE266 · Lean checked · Human review pending
