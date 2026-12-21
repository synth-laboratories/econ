# Which networks support common learning with symmetric binary signals?

**Scope of this result** · [October revision](https://jake-zhang.com/papers/glocal.pdf#page=13)

The October revision gives a characterization for bounded-degree trees without leaves. It also considers more general signals. The result here concerns the July symmetric binary model only.

FE009 · v1 · Lean checked · Human review pending

For imperfect signals, learning holds exactly when, for every positive integer K, the graph number computed from finite trees and subset counts is at least one minus signal precision at all sufficiently large radii. Perfect signals always suffice. This criterion need not be efficient and does not cover the later general signal model.

[Olga Rospuskova, Omer Tamuz and Jake Zhang, *Local Global Games and Network Common Learning*, July 2026 version, Definition 1 and section 5, p. 14](https://tamuz.caltech.edu/papers/glocal.pdf#page=14)

Countably infinite, connected, locally finite undirected simple graphs. Signals are conditionally independent and symmetric under a uniform binary prior. Learning is required at each fixed vertex for every confidence threshold strictly between zero and one.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

After a Harbor upload failure, the unchanged checkpoint was replayed locally before continuation. A separate [offline check](traces/replay.txt) verified the final file. Harbor issued no final reward for this proof. No claim of priority is made.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
