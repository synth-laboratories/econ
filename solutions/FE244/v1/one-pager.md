# Learning from a receiver’s best alternative

A sender advises one receiver. Both know the finite decision tree and terminal payoffs. Neither knows the fixed probabilities governing each round’s fresh chance draws. The sender observes play and recommends actions. The receiver remembers past information and actions and follows advice during learning. Between rounds the sender updates from the reached leaf’s distinct label and the schemes it chose.

**Two costs matter.** Compare the sender with the best persuasive scheme designed by someone who knows the probabilities. Measure the receiver's loss by the most they could gain by choosing when to abandon advice and how to continue unaided. We seek simultaneous bounds on these two sums of expected payoff gaps, on one event with probability at least $1-\delta$ for a chosen failure probability $\delta$.

A recommendation can look harmless now yet steer the receiver toward a bad continuation. A better path can be expensive to discover if ordinary advice rarely visits it.

**Compare plausible laws.** Find the sender’s best persuasive scheme across all laws consistent with the observations. Compare the receiver’s payoff there with the highest stopping payoff against that scheme under any plausible law. Obedience itself is allowed. This gap can be large even if obedience is optimal under both laws. Within tolerance, play the scheme. Otherwise recommend the maximizing policy’s actions.

Perfect recall lets the receiver simulate any further deviation as one stopping policy against the original scheme. While the true law remains plausible, this maximum bounds the payoff from deviating. Following the new advice earns exactly that maximum under the second law. Receiver regret is bounded by the uncertainty in the new scheme’s payoff.

**What limits exploration?** A leaf’s probability equals its unknown chance component times its exposure, the probability of recommending its path. Comparing accumulated exposure with observed counts bounds estimation error. Under the first law, the chosen policy cannot beat obedience. Under the second, it exceeds the first law’s benchmark by more than the tolerance. The laws therefore disagree about the very policy now played. Repeated exposure narrows that disagreement. Across $m$ exploration rounds the total uncertainty grows at most like $\sqrt m$, up to logarithms and tree factors. Each such round uses at least one tolerance unit of disagreement. Hence $m$ scales at most like the inverse tolerance squared.

With tolerance $T^{-\alpha/2}$, sender regret costs at most the exploration count plus order $\sqrt T$ for estimation, giving order $T^\alpha$. Receiver regret adds at most one tolerance per round to estimation costs, giving order $T^{1-\alpha/2}$. The bounds hold together for $2/3<\alpha\leq1$, allowing logarithms and fixed-tree factors. Exact optimization may be costly.

[Proof](manuscript.md) · [Earlier results](review/prior.md) · Human review pending
