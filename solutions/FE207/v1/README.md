# Do selfish edge swaps guarantee polylogarithmic diameter?

FE207 · v1 · Lean checked · Human review pending

**No. Equilibrium diameters can outgrow every fixed polylogarithm.**

In a connected undirected unweighted graph, no endpoint can strictly reduce its sum of distances by replacing one incident edge. Ties are allowed.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

Noga Alon, Erik Demaine, Mohammad Taghi Hajiaghayi and Tom Leighton, [*Basic Network Creation Games*, p. 3](https://www.tau.ac.il/~nogaa/PDFS/adhl4.pdf#page=3).

**Earlier solution to unboundedness by Morteza Alimi, Davide Bilò, Hans Gawendowicz and Pascal Lenzner.** [Theorem 1.4](https://arxiv.org/pdf/2612.27395#page=4) gives strict swap equilibria of unbounded diameter. Their rate is compatible with a polylogarithmic upper bound. The result here excludes every such bound for ordinary swap stability.

[Review and limits](review/decision.md) · [Statement review](review/scope.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

[Separate Lean corollary](review/corollary.md) · quantitative diameter

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
