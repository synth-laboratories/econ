# Can action count alone bound regret under simultaneous RM+?

FE220 · v1 · Lean checked · Human review pending

For each horizon T ≥ 5, one fixed 14-player potential game admits a starting profile giving a player at least √T/16384 cumulative external regret. Only one starting probability changes. A second construction achieves the same lower bound with 39 players and binary payoffs. Neither statement asserts divergence along a single fixed initialization.

[Question source, §5](https://arxiv.org/pdf/2510.17067#page=14) · [Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

**Model design** · OpenAI (GPT-6.3 Astra and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

The result concerns the uniform version of the question posed by Anagnostides, Tewolde, Zhang, Panageas, Conitzer and Sandholm. No claim of priority. The [offline replay](traces/replay.txt) reports only standard Lean axioms.
