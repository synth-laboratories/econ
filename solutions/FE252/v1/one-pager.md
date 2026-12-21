# Do monotone hazard rates guarantee a fair signaling policy?

**No. Different fairness targets compete for one welfare budget.**

An intermediary designs what a decision maker learns about a group of candidates. Each candidate has an independent value between one and two. After seeing the signals, the decision maker selects whoever has the greatest posterior expected value. A candidate’s utility is the value they bring when selected and zero otherwise.

For each rank $k$, add up the $k$ smallest expected utilities. A planner who cares only about that sum can design a policy specifically for it. Could a single policy approximate all those different benchmarks within a constant factor, at least when every value distribution has a monotone hazard rate?

### What every policy must respect

Take one distinguished candidate with mean $2-s$. Give each of the other $m$ candidates a different upper endpoint $2-d_i$, with $d_i=2^{-(i+4)}$ for $i=0,\dots,m-1$ and $s=2^{-(m+4)}$. The laws have two stages of increasing density. Their survival functions are log-concave.

The receiver can always choose the distinguished candidate. Choosing challenger $i$ sacrifices at least $d_i$ relative to two. Hence the selection probabilities weighted by these gaps add to at most $s$. Since a winner contributes at most two, this limits the weighted sum of challenger utilities as well.

### How the separate benchmarks use the budget

To help challenger $i$, pool the distinguished candidate’s rare low values with just enough high ones. Let the challenger reveal which interval contains its value. The challenger then wins with probability $s/(8d_i)$, strictly beating the alternatives in that event.

For rank $r+1$, draw a public lottery over challengers $i\ge r$ with probabilities proportional to their gaps. That cancels the denominator in their selection probabilities. At most $r$ candidates fall below the common utility floor, which bounds the benchmark below by $s/(16d_r)$.

Now weight each rank by $d_r$. The geometric tail sums are at most twice their first term. The common budget is therefore counted only a bounded number of times, while each benchmark asks for a comparable contribution. The formal lower bound is $(n-1)/128$ for $n=m+1$ candidates. Differing endpoints and exact receiver optimization matter.

[Siddhartha Banerjee, Kamesh Munagala, Yiheng Shen and Kangning Wang, §6](https://arxiv.org/pdf/2410.11798#page=23) · [Theorem 2.8](https://arxiv.org/pdf/2410.11798#page=9) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE252 · Lean checked · Human review pending
