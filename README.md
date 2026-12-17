# FrontierEcon

[frontierecontheory.com](https://frontierecontheory.com/) · [Problems](https://frontierecontheory.com/#problems) · [Solutions](https://frontierecontheory.com/#solutions) · [Leaderboard](https://frontierecontheory.com/#leaderboard)

Research questions in microeconomic theory, with AI-generated arguments, Lean proofs and execution records.

| Question | Result | Lean | Human technical review |
| --- | --- | --- | --- |
| [FE094 · Revealed preference with an unknown axis](solutions/FE94/v1/) | A consistent dataset need not admit any common single-peaked axis. Replication. | [Checked](solutions/FE94/v1/lean/Solution.lean) | Pending |
| [FE188 · Negotiation and mediation](solutions/FE188/v1/) | For biases between 1/8 and 1/2, almost surely terminating negotiation cannot attain the mediated optimum in the specified model. | [Checked](solutions/FE188/v1/lean/Solution.lean) | Pending |
| [FE189 · Learning on fixed networks](solutions/FE189/v1/) | One fixed network admits at least three distinct stationary linear Bayesian equilibria. | [Checked](solutions/FE189/v1/lean/Solution.lean) | Pending |

Lean checks the formal propositions. Assessing their correspondence to the economic questions requires separate review. The scope reports are model reviews. No claim of priority is made.

## Reading the results

Each directory contains a short explanation, manuscript, formalization, review and provenance manifest. Begin with the [FE094 summary](solutions/FE94/v1/summary.md), [FE188 summary](solutions/FE188/v1/summary.md) or [FE189 paper](solutions/FE189/v1/paper.pdf).

[Style guides](standards/README.md) · [Local checks](CONTRIBUTING.md#local-checks) · [Verification and replay](VERIFICATION.md) · [Corrections and prior work](CONTRIBUTING.md)

## Original questions

- [Azrieli and Rehbeck, Marginal Stochastic Choice, footnote 15](https://onlinelibrary.wiley.com/doi/full/10.3982/TE6021)
- [Goltsman, Hörner, Pavlov and Squintani, Mediation, Arbitration and Negotiation](https://warwick.ac.uk/fac/soc/economics/staff/fsquintani/research/goltsman_horner_pavlov_squintani_jet.pdf#page=14)
- [Dasaratha, Golub and Hak, Learning from Neighbors about a Changing State](https://bengolub.net/wp-content/uploads/2021/11/LNCS3.pdf#page=11)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
