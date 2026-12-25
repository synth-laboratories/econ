# Efficient on-the-fly sampling of optimal persuasion

FE206 · v1 · Lean checked · Human technical review pending

No. Exact on-the-fly optimal Bayesian persuasion with independent non-identical actions is PP-hard and #P-hard under explicit rational marginals. A deterministic polynomial-time parsimonious reduction from strict 3-CNF counting thresholds maps (φ, K) to a [0, 1]-normalized persuasion instance with n = 2v + 2c + 2 actions, at most 5 types per action, and an explicit profile θ* of constant prior probability p(θ*) ≥ 1/16 such that every exact optimal persuasive policy is uniquely pinned to recommend action 0 with probability 1 if #SAT(φ) ≥ K and 0 if #SAT(φ) < K. Consequently, a worst-case polynomial-time exact sampler (single-stage or two-stage) implies P = PP (hence P = NP = PH) and FP = #P; an expected polynomial-time (Las Vegas) exact sampler implies PP ⊆ ZPP and #P ⊆ FZPP; and either a prior-average TV-close sampler within 1/32 − 1/poly(|I|) of an exact optimal policy (even queried only on random prior draws) or a weakly-polynomial poly(|I|, log(1/ε))-time ε-optimal, ε-persuasive sampler implies PP ⊆ BPP (hence PH ⊆ BPP) and #P ⊆ FBPP.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Shaddin Dughmi and Haifeng Xu, *Algorithmic Bayesian Persuasion*](https://www.haifeng-xu.com/files/abp_siam.pdf#page=4), STOC 2016 / SIAM J. Comput. 2019, §1.3, PDF p. 4 (DOI 10.1137/16M1098334).

**Prior work.** Dughmi and Xu (preprint 2015; STOC 2016; SIAM J. Comput. 2019, DOI 10.1137/16M1098334, §1.3, PDF p. 4) proved #P-hardness of computing the ex ante optimal sender value OPT(I), gave a poly-time exact algorithm for i.i.d. actions, gave a poly(|I|, 1/ε) bicriteria FPTAS for independent non-identical actions, and left open whether an implicit polynomial-time on-the-fly sampler can implement an exact optimal persuasive scheme without computing OPT(I); Dughmi (2017) surveyed the problem and Kamenica–Gentzkow (2011) supplied the Bayesian persuasion framework. No claim of discovery priority is made. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Efficient on-the-fly sampling of optimal persuasion*, FrontierEcon FE206, v1 (2026-12-25). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE206/v1/) · [FrontierEcon](https://frontierecontheory.com/#p206).
