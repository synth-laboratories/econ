**Counterfactual — Linear queries**

Suppose there are two bidders and $m\geq2$ identical indivisible units. Valuations are arbitrary nondecreasing functions $v_i:\{0,\ldots,m\}\to\mathbb R_{\geq0}$ with $v_i(0)=0$, and utilities are quasilinear. The mechanism is deterministic, feasible, dominant-strategy truthful, and guarantees an $\alpha>1/2$ fraction of optimal welfare. Disposal and unrestricted payments are permitted.

Change only the query model. Each adaptive query selects one bidder $i$ and an arbitrary coefficient vector $c\in\mathbb R^m$, receiving the exact answer
$$
\sum_{j=1}^{m}c_jv_i(j).
$$
Each such query counts as one query.

Which precise step of the lesson’s lower-bound proof breaks or survives under this change? What is the strongest worst-case query lower bound that can still be established, and is it tight?