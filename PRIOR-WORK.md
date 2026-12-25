# Prior work and corrections

Updated 23 December 2026. These notes supplement the original dated submissions. Each Lean file, execution record and original submission time remains unchanged. The links support attribution. Independent technical review is pending.

## FE241 · Optimal truthful unit-interval covering for four agents

Voudouris (2026) proves 5/4 is optimal among rank lotteries and establishes a 9/8 general lower bound, leaving the (9/8, 5/4) gap open for arbitrary universally strategyproof randomized rules. [Sources and comparison](solutions/FE241/v1/review/prior.md) · [Review decision](solutions/FE241/v1/review/decision.md)

## FE255 · Fair persuasion with correlated signals

Bai, Munagala, Shen, and Zhu (FORC 2026, §5) prove an O(K)-approximation under independent signals and leave the correlated-signals simultaneous guarantee open. [Sources and comparison](solutions/FE255/v1/review/prior.md) · [Review decision](solutions/FE255/v1/review/decision.md)

## FE261 · Existence in heterogeneous evolutionary games at small discounts

Yoshioka, Tsujimura, and Tanaka (2025/2026, §5) prove stationary existence at sufficiently large discounts and leave existence at small discounts open. [Sources and comparison](solutions/FE261/v1/review/prior.md) · [Review decision](solutions/FE261/v1/review/decision.md)

## FE274 · Optimal local tolls and load balancing on identical machines

Paccagnan, Chandan, Ferguson, and Marden (2019 / ACM TEAC 2021, §7) characterize optimal local taxes via smoothness programs and conjecture P_d = Q_d for every polynomial degree d ≥ 2. [Sources and comparison](solutions/FE274/v1/review/prior.md) · [Review decision](solutions/FE274/v1/review/decision.md)

## FE275 · Which memory rules sustain cooperation under implementation errors?

Glynatsi, Akin, Nowak, and Hilbe (PNAS 2024, SI pp. 15–17) derive the affine reactive-n partner family and ask whether every reactive-n partner under implementation errors must have that form. [Sources and comparison](solutions/FE275/v1/review/prior.md) · [Review decision](solutions/FE275/v1/review/decision.md)

## FE257 · Finite-player error rate for correlated equilibria

Muller et al. (2022, arXiv:2208.10138, §5.1) proved O(N^(-1/2)) for finitely supported devices (Theorem 24) and O(N^(-1/4)) for general Borel devices (Theorem 25), leaving whether N^(-1/4) is sharp open. [Sources and comparison](solutions/FE257/v1/review/prior.md) · [Review decision](solutions/FE257/v1/review/decision.md)

## FE265 · Equal tail exponents and social learning efficiency

Arieli, Babichenko, Müller, Pourbabaee, and Tamuz (Theoretical Economics, 2025, §3, note 5) characterized efficiency for unequal tail exponents and left equal tail exponents open; Rosenberg and Vieille (2019) resolved the well-specified case F = G. [Sources and comparison](solutions/FE265/v1/review/prior.md) · [Review decision](solutions/FE265/v1/review/decision.md)

## FE277 · Unique coordination cycle under best-response dynamics

Loginov (IJGT 2022, arXiv:2106.08224, Prop. 1, pp. 14–16) proved each non-steady trajectory approaches a cycle and conjectured in the Conclusion (pp. 27–28) that all trajectories share one unique limit cycle. [Sources and comparison](solutions/FE277/v1/review/prior.md) · [Review decision](solutions/FE277/v1/review/decision.md)

## FE202 · Symmetric capacity of Blackwell’s binary multiplying channel

Shannon (1961) introduced Blackwell’s binary multiplying channel with outer bound log₂((1+√5)/2) ≈ 0.69424 bits; Schalkwijk (1982, 1983) reached ≈ 0.63056 bits; Zhang, Berger, and Schalkwijk (1986) and Hekstra and Willems (1989, §VI) proved the dependence-balance outer bound R_ZBS* ≈ 0.64628315 bits and left tightness open. [Sources and comparison](solutions/FE202/v1/review/prior.md) · [Review decision](solutions/FE202/v1/review/decision.md)

## FE284 · Approximating Pandora's Box with optional inspection

Fu, Li, and Liu (STOC 2023 / arXiv:2207.09545v2) proved weak NP-hardness and a PTAS for Pandora's Box with nonobligatory inspection and left the existence of an FPTAS open in §5 (p. 14); Beyhaghi and Cai (STOC 2023) independently gave a PTAS. [Sources and comparison](solutions/FE284/v1/review/prior.md) · [Review decision](solutions/FE284/v1/review/decision.md)

## FE194 · Polynomial oracle complexity for simulating Bayesian agreement

Aumann (1976) proved that common knowledge of posteriors forces agreement, and Geanakoplos and Polemarchakis (1982) proved finite-step convergence on finite state spaces. Aaronson (2004, arXiv:cs/0406061, §4 and §5 third bullet, PDF p. 25; STOC 2005) established O(1/(δε²))-round Bayesian agreement, gave a black-box simulation of the triangular-smoothed §4 conversation using exp(poly(1/ε, 1/δ)) oracle queries uniformly in n, and left open whether poly(1/ε, 1/δ) oracle queries suffice. Subsequent tractable agreement work (including Collina–Goel–Gupta–Roth and related calibration/swap-regret approaches, alongside information-theoretic and scoring-rule perspectives such as Kong–Schoenebeck and Frongillo–Schoenebeck) achieves computational efficiency by replacing exact Bayesian updating rather than simulating the §4 Bayesian transcript. No claim of discovery priority is made. [Sources and comparison](solutions/FE194/v1/review/prior.md) · [Review decision](solutions/FE194/v1/review/decision.md)

## FE206 · Efficient on-the-fly sampling of optimal persuasion

Dughmi and Xu (preprint 2015; STOC 2016; SIAM J. Comput. 2019, DOI 10.1137/16M1098334, §1.3, PDF p. 4) proved #P-hardness of computing the ex ante optimal sender value OPT(I), gave a poly-time exact algorithm for i.i.d. actions, gave a poly(|I|, 1/ε) bicriteria FPTAS for independent non-identical actions, and left open whether an implicit polynomial-time on-the-fly sampler can implement an exact optimal persuasive scheme without computing OPT(I); Dughmi (2017) surveyed the problem and Kamenica–Gentzkow (2011) supplied the Bayesian persuasion framework. No claim of discovery priority is made. [Sources and comparison](solutions/FE206/v1/review/prior.md) · [Review decision](solutions/FE206/v1/review/decision.md)

## FE210 · Balanced fair and efficient allocation

In the unconstrained additive setting, Barman, Krishnamurthy, and Vaish (EC 2018) proved that EF1 + fPO can be computed in pseudopolynomial time via linear Fisher market price-rise dynamics. Under balanced cardinality constraints, the underlying fractional equilibrium is the Hylland–Zeckhauser (1979) pseudomarket, whose complexity was studied by Vazirani and Yannakakis (ITCS 2021) and whose inverse-polynomial ε-approximate equilibrium computation was proved PPAD-complete (even for 4-valued utilities) by Chen, Chen, Peng, and Yannakakis (SODA 2022, arXiv:2107.05746), with subsequent approximation work by Tröbst and Vazirani (2024). Cookson, Shah, and Verma (2026, arXiv:2608.06325, §6 Open Question 6) proved unconditional existence of integral balanced EF1 + balanced fPO via KKM and price-interlacing and left pseudopolynomial computability open. No claim of discovery priority is made. [Sources and comparison](solutions/FE210/v1/review/prior.md) · [Review decision](solutions/FE210/v1/review/decision.md)

## FE253 · Anecdotes versus statistics in high-dimensional electorates

Bardhi and Bobkova (10 July 2026 draft, Anecdotes or Statistics?) established the one-dimensional comparison (Proposition 4.1, PDF p. 16) and varying-correlation-length comparative statics (Proposition 4.2), while proposing the high-dimensional fixed-quota dominance prediction on PDF pp. 30–31 without a proof; no matching resolution was located as of 2026-12-20. The proof draws on Schoenberg's (1938) and Bernstein's (1928) characterization of radial positive-definite kernels valid in all Euclidean dimensions. No claim of discovery priority is made. [Sources and comparison](solutions/FE253/v1/review/prior.md) · [Review decision](solutions/FE253/v1/review/decision.md)

## FE309 · Roberts' theorem on the full monotone combinatorial domain

Roberts (1979) proved affine maximization on unrestricted domains with externalities. Lavi, Mu'alem, and Nisan (FOCS 2003, §1 & §4–5) proved that onto deterministic DSIC combinatorial auctions on V_mon^n satisfying Weak-IIA and decisiveness are almost affine maximizers (coinciding with an affine maximizer above a finite valuation threshold) and conjectured that 'almost' was merely a proof artifact; Bikhchandani et al. (Econometrica 2006) characterized DSIC via weak monotonicity; Dobzinski and Nisan (STOC 2007 / Combinatorica 2011) studied limitations of VCG-based mechanisms; and Nath and Sen (ACM TEAC 2015) proved affine maximization on unrestricted selfish domains under non-bossiness. This disproof separates two questions: (Q1) removing 'almost' (global affine maximization on int(V_mon)^n) is unconditionally refuted by Mechanism Δ_n even when Monotone Weak-IIA, ANB, Player Decisiveness, IR, NPT, strong interior surjectivity, and continuous menus all hold; (Q2) whether dropping Weak-IIA and ANB still forces almost affine maximization (or global linear maximization under scale invariance) remains open. No claim of discovery priority is made. [Sources and comparison](solutions/FE309/v1/review/prior.md) · [Review decision](solutions/FE309/v1/review/decision.md)

## FE326 · Zero value of commitment in general non-normal evidence games

Glazer and Rubinstein (Econometrica 2004; JET 2006) established zero value of commitment in binary persuasion games with state-independent senders; Bull and Watson (JET 2007) formalized hard-evidence normality; Sher (Games and Economic Behavior 71(2), 2011, 409–419) identified receiver concavity in state-independent u_S as the driving mechanism; Hart, Kremer, and Perry (AER 2017) and Ben-Porath, Dekel, and Lipman (Econometrica 87(2), 2019, 529–566) proved commitment equivalence under normal evidence structures and simple single-dimensional or monotone preferences; and Rappoport (2024) studied verifiable-disclosure mechanisms under evidence structures. No matching complete necessary-and-sufficient characterization for general non-normal or multidimensional single-sender evidence games was located as of 2026-12-25. No claim of discovery priority is made. [Sources and comparison](solutions/FE326/v1/review/prior.md) · [Review decision](solutions/FE326/v1/review/decision.md)

## FE327 · Computational complexity of sender-optimal cheap talk

Building on Crawford and Sobel (1982) and Lipnowski and Ravid (2020), Babichenko, Talgam-Cohen, Xu, and Zabarnyi (ACM EC 2024, doi:10.1145/3670865.3673604, arXiv:2311.09011) proved that computing sender-optimal cheap talk is NP-hard for general (|Ω|, |A|), solvable in linear time for |A| = 2, and solvable in polynomial time for constant |Ω| or state-independent sender preferences, explicitly posing constant |A| ≥ 3 as an open problem. Related geometric analyses of unmediated and informed communication appear in Salamanca (2021) and Koessler and Skreta (2023). No matching resolution for fixed k ≥ 3 was located as of 2026-12-25. No claim of discovery priority is made. [Sources and comparison](solutions/FE327/v1/review/prior.md) · [Review decision](solutions/FE327/v1/review/decision.md)

## FE285 · Approximating costly two-sided matching

Bowers and Waggoner (Nov 2024, arXiv:2406.08711v2, §6.1 Open Problem 1, p. 20) proved a constant-factor approximation for Pandora's Matching Problem and asked whether it admits a PTAS or is APX-hard. [Sources and comparison](solutions/FE285/v1/review/prior.md) · [Review decision](solutions/FE285/v1/review/decision.md)

## FE281 · Incremental learning optimization is not idempotent

Bloedel and Zhong (Nov 2025, arXiv:2511.05466v1, §6.2, Table 5 & fn. 67) proved idempotence for unrestricted sequential learning Φ (Theorem 1) and conditional incremental cases, leaving general idempotence of I open. [Sources and comparison](solutions/FE281/v1/review/prior.md) · [Review decision](solutions/FE281/v1/review/decision.md)

## FE279 · Can prior invariance coexist with other sequential information costs?

Bloedel and Zhong (Nov 2025, §5.3 & Theorem 5(iii)) show M satisfies prior invariance and dynamic consistency and leave open whether other full-domain costs exist. [Sources and comparison](solutions/FE279/v1/review/prior.md) · [Review decision](solutions/FE279/v1/review/decision.md)

## FE229 · Region B with unrestricted market access

Elliott, Galeotti, Koh and Li already restrict profit at zero consumer surplus and characterize a market where the intermediary may also limit access. The present criterion keeps every firm available and the market fixed. [Sources and comparison](solutions/FE229/v1/review/prior.md) · [Review decision](solutions/FE229/v1/review/decision.md)

## FE233 · Sharp polarization under an asymmetric prior

Burdzy and Pitman pose the fixed-prior moment question. Arieli and Babichenko pose the high-power case. Kravchenko's symmetric value claim, with reflection and mixing, implies a proposed solution over a range of asymmetric priors. The numerical step in that claim has not been independently certified here. Fixed-grid programs, approximation and abstract attainment have earlier proofs. This edition gives an exact series, certified error and a weak-limit experiment without claiming a closed form or priority. [Sources and comparison](solutions/FE233/v1/review/prior.md) · [Review decision](solutions/FE233/v1/review/decision.md)

## FE244 · Terminal feedback with a farsighted receiver

Bernasconi and coauthors established the lower frontier and matching upper exponents through two thirds. Bacchiocchi and coauthors already obtained this rate pair with myopic receivers. This result concerns one receiver who can stop taking advice and then choose an entire continuation. [Sources and comparison](solutions/FE244/v1/review/prior.md) · [Review decision](solutions/FE244/v1/review/decision.md)

## FE278 · A smooth neighborhood of optimal bundling

Lahr, Niemeyer and Pycia prove density under uniform convergence and ask about stronger topologies. Chen and Gui give a related criterion under symmetry. The C¹ neighborhood here includes dependent asymmetric perturbations and the price can vary with the density. [Sources and comparison](solutions/FE278/v1/review/prior.md) · [Review decision](solutions/FE278/v1/review/decision.md)

## FE212 · Previous solution by Ji Ho Bae

**Ji Ho Bae previously answered the uniform-attraction question and supplied Lean code.** See [Theorem 1](https://zenodo.org/records/23353427/files/Proof.pdf#page=2), [Remark 10](https://zenodo.org/records/23353427/files/Proof.pdf#page=8) and the [14 October 2026 deposit](https://zenodo.org/records/23353427). The [FrontierEcon submission](solutions/FE212/v1/) gives an alternative five-player construction.

[Biggar and Papadimitriou](https://arxiv.org/pdf/2502.07975v4#page=12) ask whether a sink whose content fails to attract nearby play must contain a local source. Uniform attraction requires the same time bound to work across a neighborhood. Pointwise attraction allows different times for different starting states. The distinction matters when comparing counterexamples.

- [Abbadi, Laraki and Mertikopoulos](https://arxiv.org/pdf/2608.13810v1#page=11) had already shown instability without a pure local source. Their [Remark G.2](https://arxiv.org/pdf/2608.13810v1#page=42) identifies a mixed local source.
- [Adriano Pecere](https://zenodo.org/records/24754037) and [Siddharth Agrawal](https://zenodo.org/records/25144765) also report failure of pointwise attraction.
- [Ruixue Yuan and Zhenyu Sun, Theorem 1.1(iii)](https://zenodo.org/records/25424814/files/replicator_IV.pdf#page=3) give a four-by-four game exhibiting failure of uniform attraction despite pointwise convergence away from the excluded corner.

## FE171 · Stronger concurrent result by Lin, Shi and Xie

For an additive buyer with independent item values, the [FrontierEcon proof](solutions/FE171/v1/) gives a polynomial menu-size bound at fixed relative loss. **Tingyi Lin, Yichen Shi and Hongrui Xie report a stronger linear bound** in [Theorem 1 of *Computing Near-Optimal Auctions with Linear-Size Menus*](https://arxiv.org/pdf/2612.30903v1#page=9).

The [arXiv record](https://arxiv.org/abs/2612.30903) dates their submission to 18 December 2026. The FrontierEcon proof was committed on 19 December. The paper appeared in the arXiv listing on 21 December. These dates leave priority unsettled.
