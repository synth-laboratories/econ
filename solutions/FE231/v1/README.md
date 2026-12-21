# Does greater risk alone imply a tail-versus-middle ranking after matching?

**Historical conjecture · Published result under stronger assumptions** · [Chade and Eeckhout · Proposition 4](https://doi.org/10.1016/j.jet.2026.106146) · 19 February 2026

Chade and Eeckhout’s 2026 article omits the earlier conjecture and proves a conditional risk ranking under stronger shape restrictions. This counterexample addresses only the historical conjecture under the weaker increase-in-risk assumption. The published theorem stands.

FE231 · v1 · Lean checked · Human review pending

No. One pair of smooth densities defeats every cutoff pair for both matching rules, either conditioning direction and every interior type share. The violations have positive probability.

[Hector Chade and Jan Eeckhout, *Stochastic Sorting*, September 2016 draft, pp. 10–11](https://economics-sp.fgv.br/sites/economics-sp.fgv.br/files/jan_eeckout.pdf#page=11)

Historical conjecture, binary types with a common high-type share strictly between zero and one. The comparison is between almost every pair of individual observations across an exhaustive partition. Pooling all observations within each region asks a different question.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

Harbor verified the Lean proof, which also passed an independent [offline replay](traces/replay.txt). No claim of priority is made.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
