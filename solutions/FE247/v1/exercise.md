### Counterfactual — Partial information about the hidden pattern

Keep the entire construction, payment constraints, tie-breaking rules, and regret benchmark unchanged, with $h\ge1$, $d=256h$, $m=512h+1$, $T=2^h$, and $n\ge3$.

Change one assumption. Before the first round, the principal receives a truthful signal $S=g(\sigma)$, where $g:\{-1,+1\}^d\to\{0,1\}^h$ is an arbitrary publicly known deterministic function. The policy may condition every contract on this signal, its private randomness, and all previously observed outcomes. No further information is disclosed.

For every such $g$, which precise step of the adaptive experimentation argument breaks or survives? What explicit lower bound on expected regret against a single fixed agent can still be established using the lesson’s estimates, and does it still rule out the stated uniform sublinear regret guarantees?