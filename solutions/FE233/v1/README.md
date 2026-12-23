# Two-agent posterior polarization with an asymmetric prior

FE233 · v1 · Lean checked · Human technical review pending

For each fixed asymmetric prior and exponent above two, successive grid improvements sum to the optimum. A grid of spacing 1/n has error at most 2α/n. Take a weak subsequential limit of optimal grid laws. Draw the state and both forecasts from that law and privately tell each forecaster only their own forecast. This experiment attains the optimum. The series provides no closed-form policy.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Krzysztof Burdzy and Jim Pitman, *Bounds on the probability of radically different opinions*](https://arxiv.org/pdf/1903.07773v1#page=10), Problem 5.3, pp. 10–11, fixed-prior powers. [Arieli and Babichenko, §4, footnote 4](https://arxiv.org/pdf/2202.01846v1#page=13) pose the high-power case.

**Prior work.** Burdzy and Pitman pose the fixed-prior moment question. Arieli and Babichenko pose the high-power case. Kravchenko's symmetric value claim, with reflection and mixing, implies a proposed solution over a range of asymmetric priors. The numerical step in that claim has not been independently certified here. Fixed-grid programs, approximation and abstract attainment have earlier proofs. This edition gives an exact series, certified error and a weak-limit experiment without claiming a closed form or priority. [Comparison source](https://arxiv.org/pdf/2405.04375v1#page=4) · [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Compiler log](lean/compiler.log) · [Kernel replay](lean/replay.json) · [Checksums](SHA256SUMS)
- [Provenance](provenance.json) · [Recorded attempts and replay](traces/README.md) · [Supplied argument](traces/inputs/argument.md)

This edition starts from a supplied mathematical draft. It records a fresh formalization from that draft, without the earlier Lean proof body. The earlier generation history is incomplete. No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon High, draft research), OpenAI (GPT-6.2 Sol, formalization and review, GPT-6.3 Astra, editing)

**Compute** · Google (draft inference), OpenAI (inference), Synth Laboratories (local compute)

## Citation and corrections

*Two-agent posterior polarization with an asymmetric prior*, FrontierEcon FE233, v1 (2026-12-23). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE233/v1/) · [FrontierEcon](https://frontierecontheory.com/#p233).

Initial edition. For a correction, [open an issue](https://github.com/synth-laboratories/econ/issues) with the problem ID, version and relevant lines.
