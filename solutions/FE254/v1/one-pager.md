# Does convex elicitation of tail risk require three coordinates?

**Yes. Three coordinates suffice, and two cannot work.**

An insurer wants to learn how bad the worst fraction $\alpha$ of outcomes will be. The forecaster knows the distribution. The insurer picks a loss, the forecaster chooses a report to minimize its expectation, and a fixed decoder must recover the right answer from every optimal report. Convexity makes finding a good report easier. It also places a surprising restriction on what that report can say.

For a continuous positive density on the real line with finite first absolute moment, let $q$ satisfy $\Pr(Y\le q)=\alpha$. The target is the negative of the average outcome below that cut. Equivalently,

$$
t=\inf_r \mathbb E[(r-Y)_+/\alpha-r].
$$

A quantile and a tail average look like two numbers. Why pay for a third? The question allows any meanings for the coordinates, so ruling out a loss for the obvious pair would leave a loophole.

### How three work

Let $h(y)=(-y)_+/\alpha$ and $\mu=\mathbb E[h(Y)]$. The choice $r=0$ shows $\mu\ge t$. For a report $(a,s,c)$ use the loss

$$
\frac{(a-sy)_+}{\alpha}-a+
\frac{(s-1)^2+c^2}{2}-(s+c)h(y).
$$

Restricting the hinge to the lower tail bounds the expectation of the first two terms below by $st$, even for negative $s$. Completing squares gives $c=\mu$ and $s=1+\mu-t$. This scale is positive. Taking $a=sq$ achieves equality. Every optimizer therefore gives $1+c-s=t$. The extra coordinate records a baseline risk so the scale can honestly encode its improvement.

### Why two fail

If two distributions share a minimizer, their mixture shares it too. Exact decoding and the unique optimal cut force both distributions to have the same quantile and the same truncated first moment. Varying the mixture weights around a common target then forces two independent directions in the loss subgradients.

Convexity links these directions across different cuts. The direction tracking the tail moment must stay fixed. Four narrow test densities then produce incompatible incentives. Comparisons at neighboring cuts bound that direction below along a family of optimal reports, while a growing linear incentive forces it arbitrarily far down. The contradiction needs the full Euclidean report space. It does not cover restricted report domains.

[Jessie Finocchiaro, Rafael Frongillo and Bo Waggoner, §4.1 after Corollary 4](https://papers.nips.cc/paper_files/paper/2021/file/b91a76b0b2fa7ce160212f53f3d2edba-Paper.pdf#page=9) · [Long version after Corollary 19](https://arxiv.org/pdf/2102.08218#page=12) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE254 · Lean checked · Human review pending
