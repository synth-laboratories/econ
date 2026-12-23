# Surplus from information alone in competitive markets

FE229 · v1 · Lean checked · Human technical review pending

Under aggregate incentive compatibility and the market assumptions in §2, including footnote 11, a target in Region B is attainable exactly when it passes every test in a sequence of finite linear programs. A failure has a finite witness. At any such target, approximate attainability implies exact implementation. Every firm stays available.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Matthew Elliott, Andrea Galeotti, Andrew Koh and Wenhao Li, *Market Segmentation Through Information*](https://www.janeway.econ.cam.ac.uk/working-paper-pdfs/jiwp2114.pdf#page=19), 5 October 2025 revision, §4.4.

**Prior work.** Elliott, Galeotti, Koh and Li already restrict profit at zero consumer surplus and characterize a market where the intermediary may also limit access. The present criterion keeps every firm available and the market fixed. [Comparison source](https://academic.oup.com/restud/advance-article/doi/10.1093/restud/rdag067/8709777) · [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Compiler log](lean/compiler.log) · [Kernel replay](lean/replay.json) · [Checksums](SHA256SUMS)
- [Provenance](provenance.json) · [Recorded attempts and replay](traces/README.md) · [Supplied argument](traces/inputs/argument.md)

This edition starts from a supplied mathematical draft. It records a fresh formalization from that draft, without the earlier Lean proof body. The earlier generation history is incomplete. No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon High, draft research), OpenAI (GPT-6.2 Sol, formalization and review, GPT-6.3 Astra, editing)

**Compute** · Google (draft inference), OpenAI (inference), Synth Laboratories (local compute)

## Citation and corrections

*Surplus from information alone in competitive markets*, FrontierEcon FE229, v1 (2026-12-23). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE229/v1/) · [FrontierEcon](https://frontierecontheory.com/#p229).

Initial edition. For a correction, [open an issue](https://github.com/synth-laboratories/econ/issues) with the problem ID, version and relevant lines.
