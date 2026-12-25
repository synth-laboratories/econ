# FrontierEcon

[frontierecontheory.com](https://frontierecontheory.com/) · [Problems](https://frontierecontheory.com/#problems) · [Solutions](https://frontierecontheory.com/#solutions) · [Leaderboard](https://frontierecontheory.com/#leaderboard)

Research questions in microeconomic theory, with AI-generated arguments, Lean proofs and execution records.

| Question | Result | Lean | Human technical review |
| --- | --- | --- | --- |
| [FE194 · Polynomial oracle complexity for simulating Bayesian agreement](solutions/FE194/v1/) | No. Exponential oracle lower bound rules out polynomial simulation. [Aaronson gave an exponential simulator and asked whether polynomial queries suffice](solutions/FE194/v1/review/prior.md). | [Replayed](solutions/FE194/v1/lean/Solution.lean) | Pending |
| [FE285 · Approximating costly two-sided matching](solutions/FE285/v1/) | No. APX-hard; no PTAS unless NP = RP. [Bowers and Waggoner proved a constant-factor approximation and asked for PTAS vs APX-hardness](solutions/FE285/v1/review/prior.md). | [Replayed](solutions/FE285/v1/lean/Solution.lean) | Pending |
| [FE284 · Approximating Pandora's Box with optional inspection](solutions/FE284/v1/) | No. Strongly NP-hard; no FPTAS unless NP = RP. [Fu, Li, and Liu proved weak NP-hardness and a PTAS](solutions/FE284/v1/review/prior.md). | [Replayed](solutions/FE284/v1/lean/Solution.lean) | Pending |
| [FE202 · Symmetric capacity of Blackwell’s binary multiplying channel](solutions/FE202/v1/) | Strictly smaller: symmetric capacity is at most 0.63914 bits. [Zhang–Berger–Schalkwijk (1986) and Hekstra–Willems (1989) gave the 0.646283-bit outer bound](solutions/FE202/v1/review/prior.md). | [Replayed](solutions/FE202/v1/lean/Solution.lean) | Pending |
| [FE281 · Incremental learning optimization is not idempotent](solutions/FE281/v1/) | No: optimizing incremental learning twice can strictly raise cost. [Bloedel and Zhong proved idempotence for unrestricted Φ and conditional cases](solutions/FE281/v1/review/prior.md). | [Replayed](solutions/FE281/v1/lean/Solution.lean) | Pending |
| [FE277 · Unique coordination cycle under best-response dynamics](solutions/FE277/v1/) | Yes. Every non-steady trajectory approaches one unique periodic cycle. [Loginov proved convergence to some cycle and conjectured uniqueness](solutions/FE277/v1/review/prior.md). | [Replayed](solutions/FE277/v1/lean/Solution.lean) | Pending |
| [FE265 · Equal tail exponents and social learning efficiency](solutions/FE265/v1/) | Yes. Equal tail exponents admit both efficient and inefficient learning. [Arieli, Babichenko, Müller, Pourbabaee and Tamuz solved unequal tail exponents](solutions/FE265/v1/review/prior.md). | [Replayed](solutions/FE265/v1/lean/Solution.lean) | Pending |
| [FE257 · Finite-player error rate for correlated equilibria](solutions/FE257/v1/) | No. Finite-player error is uniformly O(N^(-1/2)) across all devices. [Muller et al. proved O(N^(-1/2)) for finite support and O(N^(-1/4)) generally](solutions/FE257/v1/review/prior.md). | [Replayed](solutions/FE257/v1/lean/Solution.lean) | Pending |
| [FE279 · Can prior invariance coexist with other sequential information costs?](solutions/FE279/v1/) | Yes. Face-scaled costs C_λ work for every |Θ| ≥ 3. [Bloedel and Zhong characterized M on restricted classes and left the full domain open](solutions/FE279/v1/review/prior.md). | [Replayed](solutions/FE279/v1/lean/Solution.lean) | Pending |
| [FE275 · Which memory rules sustain cooperation under implementation errors?](solutions/FE275/v1/) | No. Nonlinear coboundary partners exist for every n ≥ 3. [Glynatsi, Akin, Nowak and Hilbe asked whether all reactive-n partners are affine](solutions/FE275/v1/review/prior.md). | [Replayed](solutions/FE275/v1/lean/Solution.lean) | Pending |
| [FE274 · Optimal local tolls and load balancing on identical machines](solutions/FE274/v1/) | Yes. P_d equals Q_d for every degree d ≥ 2. [Paccagnan, Chandan, Ferguson and Marden conjectured equality for all d ≥ 2](solutions/FE274/v1/review/prior.md). | [Replayed](solutions/FE274/v1/lean/Solution.lean) | Pending |
| [FE261 · Existence in heterogeneous evolutionary games at small discounts](solutions/FE261/v1/) | No. Smooth primitives fail below δ ≈ 0.341 via condensation. [Yoshioka, Tsujimura and Tanaka proved existence at large discounts](solutions/FE261/v1/review/prior.md). | [Replayed](solutions/FE261/v1/lean/Solution.lean) | Pending |
| [FE255 · Fair persuasion with correlated signals](solutions/FE255/v1/) | No. A star bottleneck forces the ratio below 46/(7M). [Bai, Munagala, Shen and Zhu proved the independent-signal guarantee](solutions/FE255/v1/review/prior.md). | [Replayed](solutions/FE255/v1/lean/Solution.lean) | Pending |
| [FE241 · Optimal truthful unit-interval covering for four agents](solutions/FE241/v1/) | The exact infimum is 5/4, attained by two order statistics. [Voudouris previously established 5/4 for rank lotteries and 9/8 generally](solutions/FE241/v1/review/prior.md). | [Replayed](solutions/FE241/v1/lean/Solution.lean) | Pending |
| [FE229 · Region B with unrestricted market access](solutions/FE229/v1/) | Exact implementation holds precisely when every finite test passes. [Elliott, Galeotti, Koh and Li treat restricted access](solutions/FE229/v1/review/prior.md). | [Replayed](solutions/FE229/v1/lean/Solution.lean) | Pending |
| [FE233 · Sharp polarization under an asymmetric prior](solutions/FE233/v1/) | Calibrated grids give an exact series and an attaining experiment. [Earlier partial solution claim by Kravchenko with Burdzy and Pitman’s mixing argument](solutions/FE233/v1/review/prior.md). | [Replayed](solutions/FE233/v1/lean/Solution.lean) | Pending |
| [FE244 · Terminal feedback with a farsighted receiver](solutions/FE244/v1/) | Yes. Recommending the receiver’s best alternative limits both losses. [Bacchiocchi and coauthors previously proved these rates for myopic receivers](solutions/FE244/v1/review/prior.md). | [Replayed](solutions/FE244/v1/lean/Solution.lean) | Pending |
| [FE278 · A smooth neighborhood of optimal bundling](solutions/FE278/v1/) | No. Bundling stays optimal throughout a smooth neighborhood. [Chen and Gui give a related symmetric criterion](solutions/FE278/v1/review/prior.md). | [Replayed](solutions/FE278/v1/lean/Solution.lean) | Pending |
| [FE207 · Diameter under selfish edge swaps](solutions/FE207/v1/) | No. Ordinary swap equilibrium can exceed every polylogarithmic diameter bound. [Alimi, Bilò, Gawendowicz and Lenzner previously proved unboundedness](https://arxiv.org/pdf/2612.27395#page=4). [Growth estimate](solutions/FE207/v1/review/corollary.md). | [Checked](solutions/FE207/v1/lean/Solution.lean) | Pending |
| [FE178 · Unanimity with hidden arrival order](solutions/FE178/v1/) | No. Unanimity can be arbitrarily misleading under hidden random order. [Tohya Sugano previously showed a reversal under deterministic order](https://arxiv.org/pdf/2612.21919#page=5). | [Replayed](solutions/FE178/v1/lean/Solution.lean) | Pending |
| [FE214 · Exact Nash in random win–lose games](solutions/FE214/v1/) | Yes. An exact algorithm has expected polynomial running time at square-root density. [Separate quadratic bound for the specified program](solutions/FE214/v1/review/corollary.md). | [Checked](solutions/FE214/v1/lean/Solution.lean) | Pending |
| [FE226 · Disagreement in odd populations](solutions/FE226/v1/) | Mixing at most two finite trees attains maximum disagreement. | [Replayed](solutions/FE226/v1/lean/Solution.lean) | Pending |
| [FE260 · Entropy selection in finite populations](solutions/FE260/v1/) | Under the mean-square bound, only one particle in one dimension guarantees selection. [Earlier selection failures for nonconvex flux by Graber and Mészáros](https://arxiv.org/pdf/2208.10360#page=22). | [Replayed](solutions/FE260/v1/lean/Solution.lean) | Pending |
| [FE254 · Convex elicitation of tail risk](solutions/FE254/v1/) | Yes. Three coordinates suffice, and two cannot work. | [Checked](solutions/FE254/v1/lean/Solution.lean) | Pending |
| [FE251 · Optimal aggregation of substitute forecasts](solutions/FE251/v1/) | No. One fixed multiplier attains the best uniform guarantee. | [Checked](solutions/FE251/v1/lean/Solution.lean) | Pending |
| [FE252 · Fair selection with exact best responses](solutions/FE252/v1/) | No. Different fairness targets compete for one welfare budget. | [Checked](solutions/FE252/v1/lean/Solution.lean) | Pending |
| [FE262 · Stationary equilibrium at small discounts](solutions/FE262/v1/) | No. Two stationary distributions persist at arbitrarily small discounts. | [Checked](solutions/FE262/v1/lean/Solution.lean) | Pending |
| [FE271 · Extragradient in ratio games](solutions/FE271/v1/) | No. One game defeats every positive common step size. | [Checked](solutions/FE271/v1/lean/Solution.lean) | Pending |
| [FE270 · Action recommendations in cheap talk](solutions/FE270/v1/) | No. Six responses cannot fit five action labels. | [Checked](solutions/FE270/v1/lean/Solution.lean) | Pending |
| [FE264 · Greedy dynamic persuasion](solutions/FE264/v1/) | No. Delaying some recommendations speeds up adoption. | [Checked](solutions/FE264/v1/lean/Solution.lean) | Pending |
| [FE266 · Prize cutoffs in risk-taking contests](solutions/FE266/v1/) | No. One prize beats both broader cutoffs for runner-up performance. | [Checked](solutions/FE266/v1/lean/Solution.lean) | Pending |
| [FE152 · Observation networks and learning rates](solutions/FE152/v1/) | No. Changing lists can beat two for every position. | [Checked](solutions/FE152/v1/lean/Solution.lean) | Pending |
| [FE094 · Revealed preference with an unknown axis](solutions/FE94/v1/) | A consistent dataset need not admit any common single-peaked axis. Replication. | [Checked](solutions/FE94/v1/lean/Solution.lean) | Pending |
| [FE188 · Negotiation and mediation](solutions/FE188/v1/) | For biases between 1/8 and 1/2, almost surely terminating negotiation cannot attain the mediated optimum in the specified model. | [Checked](solutions/FE188/v1/lean/Solution.lean) | Pending |
| [FE189 · Learning on fixed networks](solutions/FE189/v1/) | One fixed network admits at least three distinct stationary linear Bayesian equilibria. | [Checked](solutions/FE189/v1/lean/Solution.lean) | Pending |
| [FE196 · Competitive persuasion](solutions/FE196/v1/) · [Binary-state proof and ties](solutions/FE196/v2/) | With a unique collusive optimum, Blackwell-connectedness is unnecessary for the pure-equilibrium guarantee under expected posterior payoffs. | [Checked](solutions/FE196/v1/lean/Solution.lean) | Pending |
| [FE200 · Evacuation time](solutions/FE200/v1/) | Faster entry can delay completion at equilibrium. Alternative counterexample to a previously refuted conjecture. | [Checked](solutions/FE200/v1/lean/Solution.lean) | Pending |
| [FE171 · Polynomial menus](solutions/FE171/v1/) | [Stronger concurrent result by Lin, Shi and Xie](https://arxiv.org/pdf/2612.30903v1#page=9) · Their bound is linear at fixed accuracy. This proof gives a polynomial bound. | [Checked](solutions/FE171/v1/lean/Solution.lean) | Pending |
| [FE190 · Sequential auctions](solutions/FE190/v1/) | With equal values and real bids, weak dominance precludes exact VCG payments even for one good. | [Checked](solutions/FE190/v1/lean/Solution.lean) | Pending |
| [FE193 · Whole-bundle trading cycles](solutions/FE193/v1/) | Every strategy-proof rule that weakly improves on whole-bundle TTC at all strict separable profiles coincides with it. | [Checked](solutions/FE193/v1/lean/Solution.lean) | Pending |
| [FE203 · Pricing regret](solutions/FE203/v1/) | In Model 1, increasing inventory from 16 to 17 can lower minimax regret from 5 to 4. | [Checked](solutions/FE203/v1/lean/Solution.lean) | Pending |
| [FE216 · Blackwell experiments](solutions/FE216/v1/) | Pairwise support and distinctness tests characterize power universality for all compatible finite support constraints. | [Checked](solutions/FE216/v1/lean/Solution.lean) | Pending |
| [FE212 · Replicator dynamics](solutions/FE212/v1/) | **[Previous solution by Ji Ho Bae](https://zenodo.org/records/23353427)** · An alternative five-player example also rules out pure and mixed local sources. | [Checked](solutions/FE212/v1/lean/Solution.lean) | Pending |
| [FE201 · Gains from trade](solutions/FE201/v1/) | Common buyer and seller prices preserve both Result I approximation rates. | [Checked](solutions/FE201/v1/lean/Solution.lean) | Pending |
| [FE107 · Persuasion with diminishing returns](solutions/FE107/v1/) | Independent ordered sources admit a quartic guarantee with unrestricted local messages. | [Checked](solutions/FE107/v1/lean/Solution.lean) | Pending |
| [FE073 · Restricted games](solutions/FE73/v1/) | With anonymity and a fixed population, Nash or common-precision logit restrictions survive on each domain. | [Checked](solutions/FE73/v1/lean/Solution.lean) | Pending |
| [FE142 · Welfare under matching constraints](solutions/FE142/v1/) | Downward-closed matching restrictions preserve the sharp bilateral welfare guarantee for buyers with monotone hazard rates. | [Checked](solutions/FE142/v1/lean/Solution.lean) | Pending |
| [FE220 · Regret matching+](solutions/FE220/v1/) | A fixed potential game attains square-root regret when the initial profile may depend on the horizon. | [Checked](solutions/FE220/v1/lean/Solution.lean) | Pending |
| [FE224 · Inclusive posted prices](solutions/FE224/v1/) | With two bidders, three signal ranges yield revenue 451/90 against an inclusive price of 5. | [Checked](solutions/FE224/v1/lean/Solution.lean) | Pending |
| [FE191 · The value of commitment](solutions/FE191/v1/) | Commitment strictly improves the sender’s payoff with probability approaching one as states and actions grow at arbitrary relative rates. | [Checked](solutions/FE191/v1/lean/Solution.lean) | Pending |
| [FE209 · Definability of the Shapley operator](solutions/FE209/v1/) | A semialgebraic two-state game has a mixed Shapley operator undefinable in every o-minimal expansion. | [Checked](solutions/FE209/v1/lean/Solution.lean) | Pending |
| [FE221 · Alternation in stable cycles](solutions/FE221/v1/) | **[Previous solution · sparklesviii23](https://github.com/sparklesviii23/solved-conjectures/tree/d97ecc35500686c01905ff4f6ac71636b0ddc27c/results/game-theory/biggar-papadimitriou-2026-section-5-alternation)** · Verified a smaller 3×3 counterexample with six profiles. | [Checked](solutions/FE221/v1/lean/Solution.lean) | Pending |
| [FE009 · Network common learning with binary signals](solutions/FE9/v1/) | Characterized learning using finite trees and counts of signal patterns. | [Checked](solutions/FE9/v1/lean/Solution.lean) | Pending |
| [FE222 · Approximate equilibria in weighted congestion games](solutions/FE222/v1/) | **[Previous solution · SOMEBODYJUN/co-work-anl](https://github.com/SOMEBODYJUN/co-work-anl/blob/057468b3fbfe99cd6ed32cfa099734a9ab3a4055/archives/weighted-congestion/papers/linear-article-assets/linear_threshold_article.tex)** · Formalized linear growth using a separate congestion game construction. | [Checked](solutions/FE222/v1/lean/Solution.lean) | Pending |
| [FE223 · Temporal proportionality for mixed goods and chores](solutions/FE223/v1/) | Matched ranks backward to preserve fairness at every prefix. | [Checked](solutions/FE223/v1/lean/Solution.lean) | Pending |
| [FE001 · Automatic continuity of information costs](solutions/FE1/v1/) | [Bounded case · Bordoli and Iijima](https://arxiv.org/html/2509.00229v1#A3.SS3.SSS3) · Controlled unbounded likelihood ratios by bounding discarded information costs. | [Checked](solutions/FE1/v1/lean/Solution.lean) | Pending |
| [FE232 · Information costs without continuity or Blackwell monotonicity](solutions/FE232/v1/) | [Extends FE001](solutions/FE1/v1/) · Derived log-likelihood costs from equivalence, additivity and dilution alone. | [Checked](solutions/FE232/v1/lean/Solution.lean) | Pending |
| [FE248 · Additive risk statistics for arbitrary payoff distributions](solutions/FE248/v1/) | Used convolution smoothing to force every statistic to vanish. | [Checked](solutions/FE248/v1/lean/Solution.lean) | Pending |
| [FE249 · Two messages per receiver under signal leakage](solutions/FE249/v1/) | Separated two messages from three using correlated signals on triangles. | [Checked](solutions/FE249/v1/lean/Solution.lean) | Pending |
| [FE250 · Base-rate neglect and minimax regret](solutions/FE250/v1/) | Matched Kong, Wang and Wang’s lower bound for every prior weight. [Evidence Press previously solved the Bayesian endpoint.](https://evidencepress.org/releases/hidden-base-rate-forecast-combination/) | [Checked](solutions/FE250/v1/lean/Solution.lean) | Pending |
| [FE256 · Zhu’s two-arc law](solutions/FE256/v1/) | Decomposed the law at fixed prior. [Zhu proved extremality with fixed uniform marginals.](https://escholarship.org/uc/item/8001f519) | [Checked](solutions/FE256/v1/lean/Solution.lean) | Pending |
| [FE234 · Disclosure constraints](solutions/FE234/v1/) | Derived the sharp payoff ratio using binary trees. | [Checked](solutions/FE234/v1/lean/Solution.lean) | Pending |
| [FE247 · Contracts capped in every round](solutions/FE247/v1/) | Forced linear regret with three hidden actions. | [Checked](solutions/FE247/v1/lean/Solution.lean) | Pending |
| [FE228 · Truthful multi-unit auctions](solutions/FE228/v1/) | Forced queries for every positive quantity from both bidders. | [Checked](solutions/FE228/v1/lean/Solution.lean) | Pending |
| [FE231 · Conditional risk after matching (historical conjecture)](solutions/FE231/v1/) | Constructed densities whose likelihood ratio defeats every cutoff pair. | [Checked](solutions/FE231/v1/lean/Solution.lean) | Pending |

[Earlier solutions and concurrent work](PRIOR-WORK.md) · [Verification and replay](VERIFICATION.md)

Lean checks the formal propositions. Assessing their correspondence to the economic questions requires separate review. The scope reports are model reviews. No claim of priority is made.

## Reading the results

Each directory contains a short explanation, manuscript, formalization, review and provenance manifest. Begin with the [FE094 summary](solutions/FE94/v1/summary.md), [FE188 summary](solutions/FE188/v1/summary.md) or [FE189 paper](solutions/FE189/v1/paper.pdf).

[Style guides](standards/README.md) · [Local checks](CONTRIBUTING.md#local-checks) · [Verification and replay](VERIFICATION.md) · [Corrections and prior work](CONTRIBUTING.md)

## Original questions

- FE194 · [Scott Aaronson, *The Complexity of Agreement*](https://arxiv.org/pdf/cs/0406061#page=25), 2004 · §5, third bullet, PDF p. 25. Extended abstract at STOC 2005..
- FE285 · [Robin Bowers and Bo Waggoner, *Matching with Nested and Bundled Pandora Boxes*](https://arxiv.org/pdf/2406.08711v2#page=20), arXiv:2406.08711v2, §6.1 Open Problem 1, p. 20.
- FE284 · [Hu Fu, Jiawei Li and Daogao Liu, *Pandora Box Problem with Nonobligatory Inspection: Hardness and Approximation Scheme*](https://arxiv.org/pdf/2207.09545v2#page=14), STOC 2023 / arXiv:2207.09545v2, §5, p. 14.
- FE202 · [Andries P. Hekstra and Frans M. J. Willems, *Dependence balance bounds for single-output two-way channels*](https://doi.org/10.1109/18.42175), IEEE Trans. Inf. Theory 35(1), 1989, §VI, pp. 44–53.
- FE281 · [Alexander W. Bloedel and Weijie Zhong, *The Cost of Optimally Acquired Information*](https://arxiv.org/pdf/2511.05466v1#page=42), §6.2, Table 5 and footnote 67, p. 42.
- FE277 · [George Loginov, *Cyclical behavior of evolutionary dynamics in coordination games with changing payoffs*](https://arxiv.org/pdf/2106.08224#page=28), Conclusion conjecture, pp. 27–28.
- FE265 · [Itai Arieli, Yakov Babichenko, Stephan Müller, Farzad Pourbabaee and Omer Tamuz, *The Hazards and Benefits of Condescension in Social Learning*](https://www.econstor.eu/bitstream/10419/320280/1/192052424X.pdf#page=8), §3, p. 33 (after Theorem 1) and note 5.
- FE257 · [Paul Muller, Romuald Elie, Mark Rowland, Mathieu Laurière, Julien Perolat, Sarah Perrin, Matthieu Geist, Georgios Piliouras, Olivier Pietquin and Karl Tuyls, *Learning Correlated Equilibria in Mean-Field Games*](https://arxiv.org/pdf/2208.10138#page=32), §5.1, Theorems 24–25, pp. 31–32.
- FE279 · [Alexander W. Bloedel and Weijie Zhong, *The Cost of Optimally Acquired Information*](https://arxiv.org/pdf/2511.05466v1#page=37), §5.3, p. 37, footnote 56.
- FE275 · [Nikoleta E. Glynatsi, Ethan Akin, Martin A. Nowak and Christian Hilbe, *Conditional cooperation with longer memory*](https://pure.mpg.de/rest/items/item_3628530_4/component/file_3628531/content#page=17), SI pp. 15–17, Remark 1(ii), Eq. (52).
- FE274 · [Dario Paccagnan, Rahul Chandan, Bryce L. Ferguson and Jason R. Marden, *Optimal Taxes in Atomic Congestion Games*](https://arxiv.org/pdf/1911.09806#page=22), §7, first conjecture.
- FE261 · [Hidekazu Yoshioka, Motoh Tsujimura and Yuta Tanaka, *Mean Field Games with Heterogeneous Agents and Stationary Equilibria*](https://arxiv.org/pdf/2506.02644#page=29), §5, p. 29, equation (24).
- FE255 · [Yanhan Bai, Kamesh Munagala, Yiheng Shen and Kangning Zhu, *Fair Persuasion*](https://arxiv.org/pdf/2511.08538#page=20), §5 / Theorem 4.9, p. 20.
- FE241 · [Alexandros A. Voudouris, *Optimal Rank Lotteries for Truthful Unit-Interval Covering*](https://arxiv.org/pdf/2608.24193v2#page=12), §6, pp. 9 and 12.
- FE229 · [Matthew Elliott, Andrea Galeotti, Andrew Koh and Wenhao Li, *Market Segmentation Through Information*](https://www.janeway.econ.cam.ac.uk/working-paper-pdfs/jiwp2114.pdf#page=19), 5 October 2025 revision, §4.4.
- FE233 · [Krzysztof Burdzy and Jim Pitman, *Bounds on the probability of radically different opinions*](https://arxiv.org/pdf/1903.07773v1#page=10), Problem 5.3, pp. 10–11, fixed-prior powers. [Itai Arieli and Yakov Babichenko, §4, footnote 4](https://arxiv.org/pdf/2202.01846v1#page=13) pose the high-power version.
- FE244 · [Martino Bernasconi, Matteo Castiglioni, Alberto Marchesi, Nicola Gatti and Francesco Trovò, *Sequential Information Design: Learning to Persuade in the Dark*](https://arxiv.org/pdf/2209.03927#page=9), September 2022 preprint, §7 after Theorem 6.
- FE278 · [Patrick Lahr, Axel Niemeyer and Marek Pycia, *Complex Menus in Discriminatory Pricing*](https://arxiv.org/pdf/2611.07128v1#page=16), Remark 3, p. 16, C¹ specialization.
- [Hector Chade and Jan Eeckhout, *Stochastic Sorting*, September 2016 draft, pp. 10–11](https://economics-sp.fgv.br/sites/economics-sp.fgv.br/files/jan_eeckout.pdf#page=11)
- [Luciano Pomatto, Philipp Strack and Omer Tamuz, *The Cost of Information*, Appendix A, p. 25](https://arxiv.org/pdf/1812.04211v1#page=25)
- [Tianqi Chen, *Temporal Fair Division: Simultaneous Guarantees for Goods and Chores*, Section 6, p. 24](https://arxiv.org/pdf/2611.23782#page=24)
- [George Christodoulou, Martin Gairing, Yiannis Giannakopoulos, Diogo Poças and Clara Waldmann, *Existence and Complexity of Approximate Equilibria in Weighted Congestion Games*, Section 7, p. 20, first follow-up question](https://arxiv.org/pdf/2002.07466#page=21)
- [Olga Rospuskova, Omer Tamuz and Jake Zhang, *Local Global Games and Network Common Learning*, July 2026 version, Definition 1 and section 5, p. 14](https://tamuz.caltech.edu/papers/glocal.pdf#page=14)
- [Oliver Biggar and Christos H. Papadimitriou, *Computing stable limit cycles of learning in games*, Section 5, p. 19 and Definition 1.4](https://arxiv.org/pdf/2602.11315#page=19)
- [Bolte, Gaubert and Vigeral, Definable zero-sum stochastic games, question Q](https://arxiv.org/pdf/1301.1967v1#page=3)
- [Kamenica (2019), p. 266, notes 63 and 65](https://www.kevindorst.com/uploads/8/8/1/7/88177244/kamenica_-_bayesian_persuasion_and_information_design_-_2019.pdf#page=18)
- [Azrieli and Rehbeck, Marginal Stochastic Choice, footnote 15](https://onlinelibrary.wiley.com/doi/full/10.3982/TE6021)
- [Goltsman, Hörner, Pavlov and Squintani, Mediation, Arbitration and Negotiation](https://warwick.ac.uk/fac/soc/economics/staff/fsquintani/research/goltsman_horner_pavlov_squintani_jet.pdf#page=14)
- [Dasaratha, Golub and Hak, Learning from Neighbors about a Changing State](https://bengolub.net/wp-content/uploads/2021/11/LNCS3.pdf#page=11)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra and GPT-6.2 Sol), Google DeepMind (Gemini 4 Neon High for the supplied drafts)

**Compute** · OpenAI and Google (inference), Synth Laboratories (local compute)

Each version’s submission file identifies the model designers and compute providers for that version. Named researchers are credited for their questions and prior results.
