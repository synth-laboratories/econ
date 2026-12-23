# Can small smooth changes always force complex monopoly menus?

FE278 · v1 · Lean checked · Human technical review pending

No. Every joint density in an explicit C¹ neighborhood admits an optimal two-entry menu. The seller offers the bundle at a price chosen for that density and the option to buy nothing. The result allows asymmetric dependence and compares against randomized mechanisms.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Patrick Lahr, Axel Niemeyer and Marek Pycia, *Complex Menus in Discriminatory Pricing*](https://arxiv.org/pdf/2611.07128v1#page=16), Remark 3, p. 16, C¹ specialization.

**Prior work.** Lahr, Niemeyer and Pycia prove density under uniform convergence and ask about stronger topologies. Chen and Gui give a related criterion under symmetry. The C¹ neighborhood here includes dependent asymmetric perturbations and the price can vary with the density. [Comparison source](https://arxiv.org/pdf/2506.06763v5#page=24) · [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Compiler log](lean/compiler.log) · [Kernel replay](lean/replay.json) · [Checksums](SHA256SUMS)
- [Provenance](provenance.json) · [Recorded attempts and replay](traces/README.md) · [Supplied argument](traces/inputs/argument.md)

This edition starts from a supplied mathematical draft. It records a fresh formalization from that draft, without the earlier Lean proof body. The earlier generation history is incomplete. No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon High, draft research), OpenAI (GPT-6.2 Sol, formalization and review, GPT-6.3 Astra, editing)

**Compute** · Google (draft inference), OpenAI (inference), Synth Laboratories (local compute)

## Citation and corrections

*Can small smooth changes always force complex monopoly menus?*, FrontierEcon FE278, v1 (2026-12-23). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE278/v1/) · [FrontierEcon](https://frontierecontheory.com/#p278).

Initial edition. For a correction, [open an issue](https://github.com/synth-laboratories/econ/issues) with the problem ID, version and relevant lines.
