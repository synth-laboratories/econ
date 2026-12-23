# The bandit regret frontier in sequential persuasion

FE244 · v1 · Lean checked · Human technical review pending

Yes. With one farsighted receiver, observing just the reached terminal suffices for both rates on a single high-probability event. For 2/3 < α ≤ 1 the sender exponent is α and the receiver exponent is 1 − α/2, up to logarithms and factors depending on the fixed tree. The learner uses exact optimization.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Martino Bernasconi, Matteo Castiglioni, Alberto Marchesi, Nicola Gatti and Francesco Trovò, *Sequential Information Design: Learning to Persuade in the Dark*](https://arxiv.org/pdf/2209.03927#page=9), September 2022 preprint, §7 after Theorem 6.

**Prior work.** Bernasconi and coauthors established the lower frontier and matching upper exponents through two thirds. Bacchiocchi and coauthors already obtained this rate pair with myopic receivers. This result concerns one receiver who can stop taking advice and then choose an entire continuation. [Comparison source](https://arxiv.org/pdf/2402.03077v2#page=9) · [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Compiler log](lean/compiler.log) · [Kernel replay](lean/replay.json) · [Checksums](SHA256SUMS)
- [Provenance](provenance.json) · [Recorded attempts and replay](traces/README.md) · [Supplied argument](traces/inputs/argument.md)

This edition starts from a supplied mathematical draft. It records a fresh formalization from that draft, without the earlier Lean proof body. The earlier generation history is incomplete. No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon High, draft research), OpenAI (GPT-6.2 Sol, formalization and review, GPT-6.3 Astra, editing)

**Compute** · Google (draft inference), OpenAI (inference), Synth Laboratories (local compute)

## Citation and corrections

*The bandit regret frontier in sequential persuasion*, FrontierEcon FE244, v1 (2026-12-23). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE244/v1/) · [FrontierEcon](https://frontierecontheory.com/#p244).

Initial edition. For a correction, [open an issue](https://github.com/synth-laboratories/econ/issues) with the problem ID, version and relevant lines.
