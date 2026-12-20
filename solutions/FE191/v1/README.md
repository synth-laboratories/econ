# Does commitment help when states and actions grow together?

FE191 · v1 · Lean checked · Human review pending

For independent uniform payoffs, commitment strictly improves the sender’s best payoff with probability tending to one as both dimensions grow at arbitrary relative rates. The bound is uniform over full-support priors selected before the payoff draw.

[Kamenica and Lin, Theorem 3 and p. 16](https://papers.xiao-lin.com/Commitment_and_Randomization_in_Communication.pdf#page=16) establish the fixed-action limit and discuss joint growth. This submission addresses joint growth. It makes no claim about the size of the gain or priority.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

Harbor compiled the final proof and verified `resolution` offline with only `propext`, `Classical.choice` and `Quot.sound`. Human review and independent Comparator verification are pending.
