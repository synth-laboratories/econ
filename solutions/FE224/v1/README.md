# Are inclusive posted prices optimal when information rents increase?

FE224 · v1 · Lean checked · Human review pending

Two bidders report one of three signal ranges. A symmetric mechanism allocates the good with certainty and earns 451/90, exceeding the report-independent ceiling of 5. It charges fees even when a bidder loses. The example addresses the extension raised by [Bergemann, Brooks and Morris (2020), p. 1403 and §5](https://cramton.umd.edu/market-design-papers/bergemann-brooks-morris-countering-the-winners-curse.pdf#page=5). Their theorem for the maximum signal stands.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

**Model design** · OpenAI (GPT-6.3 Astra and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

Harbor compiled the final Lean proof. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review is pending. No claim of priority.
