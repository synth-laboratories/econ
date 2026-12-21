# Is greedy persuasion always optimal on a uniform belief grid?

A sender wants a buyer to adopt a product as early as possible. She starts with the same belief as the buyer, then privately learns more. Her belief moves up or down one step with equal probability on a uniform grid and stays put at either endpoint. She can commit to a rule for when to recommend adoption. The buyer sees the date of the recommendation and adopts if the conditional mean belief reaches a threshold.

### Spend good news immediately?

A natural rule maximizes the chance of adoption today, taking the most favorable histories first. Intuitively, why postpone a sale if delay is costly? The catch is that a good history can also make a future recommendation credible.

Measure beliefs in grid steps and start at two. Set the threshold just above two, at two plus one-quarter of the discount factor. At date two, half the histories reach three and the other half fall to one. Greedy persuasion combines every high history with enough low ones to meet the threshold exactly. Only low histories survive. Even a favorable move leaves them at two on date three. Even the best remaining history falls short that day.

### What saving some good histories buys

A better rule holds back a small share of the high histories along with some low ones. On date three it recommends for every surviving history with positive belief. The retained high histories supply enough favorable evidence to include the low histories that just recovered. The rule meets the threshold exactly at both dates.

Two constraints explain why this is optimal. The initial belief limits total adoption because learning preserves expected belief. In addition, every high history used today reduces the favorable evidence available tomorrow. The proposed rule exhausts both bounds. Even valuing **all** adoption after date three as though it occurred on date four leaves no way to do better.

This construction works for each discount strictly between zero and one, on grids of at least three intervals and horizons reaching date three. The threshold varies with the discount and lies between grid points. Requiring the threshold itself to sit on the grid leaves a different question.

[Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, 2024, §4.3](https://arxiv.org/pdf/2407.13964#page=22) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE264 · Lean checked · Human review pending
