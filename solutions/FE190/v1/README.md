# FE-190 · VCG outcomes from sequential first-price auctions

FE190 · v1 · Human review pending. No priority claim.

[summary.md](summary.md) · [manuscript.md](manuscript.md) · [lean/Solution.lean](lean/Solution.lean) · [review/scope.md](review/scope.md) · [exercise.md](exercise.md) · [provenance.json](provenance.json) · [traces/README.md](traces/README.md)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

Harbor offline check · release-1219-lean-fe-190-004

The blind learner passed teach-back and transfer on the second attempt. Both assessments and the intervening lesson are archived. The original model reviews precede editorial clarifications and the verification note.

[Feldman, Lucier and Syrgkanis, Appendix A, Definition 1](https://www.cs.tau.ac.il/~mfeldman/papers/FLSa13.pdf#page=16) require survival under every valid sequence of one-player deletions. Lean models simultaneous deletion. The two rules need not agree generally. Here each bidder can be considered first, with every opposing bid still available. For that bidder, remove all bids at least one while retaining the bid of one half. The latter weakly dominates each removed bid, strictly so against zero. This is a valid first step and all sets can subsequently remain unchanged. Thus neither bidder can pay one under the paper's survival criterion either. This last comparison is an argument in prose. The formal first-step results are `interior_dominates_ge_one` and `root_survives_first`. The result depends on equal values and exact payments. It leaves distinct values and limiting payments unresolved.
