# Polynomial oracle complexity for simulating Bayesian agreement

FE194 · v1 · Lean checked · Human technical review pending

No (unconditional disproof). No black-box simulator can simulate Aaronson's (§4) bounded-length triangular-smoothed Bayesian agreement conversation to within any fixed constant total variation error η < 1/2 in poly(1/ε, 1/δ) oracle queries uniformly in the private bit-length n, nor even in poly(n, 1/ε, 1/δ) queries. Even for the fixed, known uniform prior Unif({0, 1}^n × {0, 1}^n), binary-valued functions f : {0, 1}^n × {0, 1}^n → {0, 1}, and centralized randomized simulators given both private strings (X, Y) simultaneously, every worst-case Q-query simulator achieving TV error at most η < 1/2 (for ε ≤ (10/3)(1 − 2η)) must satisfy Q ≥ ((1 − 2η)/24) · 2^{r_max} for n ≥ r_max + d, where d = ⌈log₂(20/ε)⌉ and r_max ≥ min(16 / ln(6/(1 − 2η)), 1/δ) · ε⁻² − 1; every Las Vegas simulator with expected query count Q̄ (for ε ≤ (5/3)(1 − 2η)) must satisfy Q̄ ≥ ((1 − 2η)²/192) · 2^{r'}. For arbitrary n ≥ d + 1 and 1 ≤ r ≤ min(n − d, r_max), even the first 2r messages require Q ≥ ((1 − 2η)/24) · 2^r queries, giving superpolynomial complexity as soon as n = ω(log(1/ε)) (which is asymptotically sharp by exhaustive 2^{2n} querying).

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Scott Aaronson, *The Complexity of Agreement*](https://arxiv.org/pdf/cs/0406061#page=25), 2004 · §5, third bullet, PDF p. 25. Extended abstract at STOC 2005..

**Prior work.** Aumann (1976) proved that common knowledge of posteriors forces agreement, and Geanakoplos and Polemarchakis (1982) proved finite-step convergence on finite state spaces. Aaronson (2004, arXiv:cs/0406061, §4 and §5 third bullet, PDF p. 25; STOC 2005) established O(1/(δε²))-round Bayesian agreement, gave a black-box simulation of the triangular-smoothed §4 conversation using exp(poly(1/ε, 1/δ)) oracle queries uniformly in n, and left open whether poly(1/ε, 1/δ) oracle queries suffice. Subsequent tractable agreement work (including Collina–Goel–Gupta–Roth and related calibration/swap-regret approaches, alongside information-theoretic and scoring-rule perspectives such as Kong–Schoenebeck and Frongillo–Schoenebeck) achieves computational efficiency by replacing exact Bayesian updating rather than simulating the §4 Bayesian transcript. No claim of discovery priority is made. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Polynomial oracle complexity for simulating Bayesian agreement*, FrontierEcon FE194, v1 (2026-12-25). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE194/v1/) · [FrontierEcon](https://frontierecontheory.com/#p194).
