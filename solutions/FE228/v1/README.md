# Can a truthful multi-unit auction beat half of optimal welfare?

FE228 · v1 · Lean checked · Human review pending

No, with deterministic dominant-strategy truthfulness and polynomially many value queries in the bidder count and log supply. For two bidders and m units, any guarantee strictly above half requires querying all 2m positive-quantity values on some profile. The formal result concerns the lower bound.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

[Noam Nisan’s EconCS-Bench formulation](https://github.com/aieconcs/econcs-bench/blob/f7ce5437e562a0f14642c33f0bce2eb76d79c585/multi-unit-dsic/PROBLEM.md)

[Dobzinski and Nisan](https://www.cs.cmu.edu/~sandholm/cs15-892F15/MechanismsMulti-UnitAuctionsEC07.pdf) established the half guarantee and a maximal-in-range lower bound. Their [Beyond Roberts’ Theorem](https://arxiv.org/abs/1004.1449) developed related menu arguments and a lower bound for scalable mechanisms. [Lavi, Mu’alem and Nisan](https://www.eecs.harvard.edu/cs286r/courses/spring07/Mualem04.pdf) treated full allocation. This lower bound permits disposal and assumes neither scalability nor a fixed range. The half-guarantee construction follows Dobzinski and Nisan’s grid method. [Dobzinski’s Theorem B.2](https://arxiv.org/pdf/1604.01971) already uses the single-menu perturbation argument. Here both bidders are simultaneously indifferent across quantities, making every positive coordinate essential on one profile. No claim of priority is made.

Harbor checked the Lean proof. An [independent offline replay](traces/replay.txt) confirmed that `resolution` uses only propext, Classical.choice and Quot.sound. Human review pending.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
