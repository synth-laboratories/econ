# Can one allocation stay proportional up to one item at every prefix?

**Earlier two-agent result** · [Elkind, Lam, Latifian, Neoh and Teh · Theorem D.2](https://arxiv.org/html/2410.14593v1#A4) · 18 October 2024

Elkind, Lam, Latifian, Neoh and Teh proved a stronger fairness guarantee for two agents. Chen asked whether proportionality up to one item extends to three or more agents when the same item can be a good for one person and a chore for another.

FE223 · v1 · Lean checked · Human review pending

Yes. The proof works backward from the last item, choosing a recipient and matching the earlier fairness bounds so that one assignment works at every prefix.

[Tianqi Chen, *Temporal Fair Division: Simultaneous Guarantees for Goods and Chores*, Section 6, p. 24](https://arxiv.org/pdf/2611.23782#page=24)

A correction adds one valued item assigned elsewhere or removes one disliked item the agent received. Each agent compares against an equal share of their own value for all items so far. This is an existence result. The separate polynomial-time question remains outside the proof.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

Harbor verified the Lean proof, which also passed an independent [offline replay](traces/replay.txt). The original discovery upload failed after a complete response, so Harbor recorded no discovery reward. The retained response was recovered unchanged. No claim of priority is made.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
