# Prior work on posterior disagreement

FE233 · v1 · Literature review through 23 December 2026

**Earlier work already supplies the calibration programs, approximation arguments and existence of maximizers.** This entry is a constructive formal treatment of the fixed-prior question. It makes no claim of first solution.

## Who posed the question?

[Krzysztof Burdzy and Jim Pitman, Problem 5.3, pp. 10–11](https://arxiv.org/pdf/1903.07773v1#page=10) explicitly ask about powers of the posterior gap, including a fixed common mean. Their preprint appeared on 18 March 2019. They trace the broader optimization problem to [Lester Dubins and Jim Pitman, p. 224](https://link.springer.com/content/pdf/10.1007/BF00538887.pdf#page=6). [Itai Arieli and Yakov Babichenko, §4, footnote 4](https://arxiv.org/pdf/2202.01846v1#page=13) ask which information structure maximizes polarization for powers above two. FE233 takes the two-agent case with the prior fixed away from one half.

## Could the value already be known?

[Arieli, Babichenko and Sandomirskiy, §5](https://arxiv.org/html/2307.07672v2#S5) discuss grid programs and [Appendix B](https://arxiv.org/html/2307.07672v2#A2) gives abstract attainment. [Egor Kravchenko, §3](https://arxiv.org/pdf/2405.04375v1#page=12) already provides finite-support approximation, the calibration constraints for fixed supports and a dual representation. [Burdzy and Pal, Lemma 2.2](https://arxiv.org/pdf/1912.00126#page=5) approximate by coarsening signals. [Stanisław Cichomski, Proposition 2.1](https://arxiv.org/pdf/2007.08022#page=6) gives coordinatewise approximation to within $1/n$ using up to $n$ values per coordinate. The values there can depend on the law being approximated. The possibility of computing ever better bounds by discretization therefore predates this entry.

**Earlier solution claim for part of the parameter range.** [Kravchenko, Theorem 1.3](https://arxiv.org/pdf/2405.04375v1#page=4) states the symmetric-prior value. Mixing any structure with its state reflection at equal weights preserves the absolute gap and makes the prior symmetric, so that stated upper bound would apply to all priors. In the high-power regime, varying the weights in the reflected pair of extremal constructions preserves the gap law throughout the interval between their priors. See [Burdzy and Pitman, equation (5.5)](https://arxiv.org/pdf/1903.07773#page=11) and [Kravchenko, §3.2.1](https://arxiv.org/pdf/2405.04375v1#page=17). This gives a prior proposed solution on that interval conditional on the upper bound. [Appendix H](https://arxiv.org/pdf/2405.04375v1#page=28) uses numerical optimization for a continuum inequality. This review does not independently certify that step.

[Zhouding Liu, Theorem 1.1](https://zenodo.org/records/25460751/files/kravchenko.pdf#page=1) shows how to preserve a prior and finitely many continuous payoff moments on a countable probability space. Applied to an optimizer, this already gives a countable realization with the same value. It leaves the value to be determined. The proof here attains the maximum by a weak limit and makes no support-size claim.

## What the formalization supplies

For every specified asymmetric prior and real exponent above two, the value is an exact converging series from finite grid calculations with a certified remainder. The grid is fixed in advance. The posterior pair at a weak subsequential limit of optimal grid laws supplies signals attaining the value. This description allows nonunique limits. Neither a closed formula in parameter regions nor a finite optimal signal alphabet is claimed.

Two independent automated searches checked the question lineage, coherence and persuasion papers, related dissertations, preprints and public machine-generated claims. Substantial overlap remains even where the exact presentation differs. The reader should treat this as a formal derivation building on the preceding results.
