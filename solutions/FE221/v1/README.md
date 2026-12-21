# Must players take turns switching in a stable cycle?

**Previous solution · 15 December 2026 · [sparklesviii23/solved-conjectures · Result 203 · A stable seven-profile cycle with two consecutive row switches](https://github.com/sparklesviii23/solved-conjectures/tree/d97ecc35500686c01905ff4f6ac71636b0ddc27c/results/game-theory/biggar-papadimitriou-2026-section-5-alternation)**

The earlier 4×3 game has a stable seven-profile cycle with two consecutive row switches. It already disproves the conjecture. The earlier proof also covers replicator dynamics.

FE221 · v1 · Lean checked · Human review pending

No. This 3×3 game has a stable six-profile cycle in which each player makes consecutive switches. The Lean proof covers best-response dynamics. No minimality claim is made.

[Oliver Biggar and Christos H. Papadimitriou, *Computing stable limit cycles of learning in games*, Section 5, p. 19 and Definition 1.4](https://arxiv.org/pdf/2602.11315#page=19)

Continuous-time best responses in accumulated payoff space. Require distinct pure profiles, an open set of starting scores with the same repeating sequence and a common normalized limit set.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

After a Harbor upload failure, the unchanged checkpoint was replayed locally before continuation. A separate [offline check](traces/replay.txt) verified the final file. Harbor issued no final reward for this proof. No claim of priority is made.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
