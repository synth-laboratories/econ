# FE-001 original paper metric extension review

**ACCEPT.** The extension formalizes the literal absolute-moment distance in the paper and derives uniform continuity at N = 1 from the same full-domain cost axioms. The recorded Lean output reports only the standard foundational axioms. I found no mismatch of moment, TV, state, or continuity quantifiers.

## Reviewed evidence

| File | SHA-256 |
| --- | --- |
| `kernel/Paper.lean` | `75a67f51f519e971ca871d2f94d0f1fadc468c2c1310e33930c7ba4a570337d8` |
| `paper.log` | `01f433ea07f783d16c7b4cd3cb2effb14b085cf15183fc8eacca0f7e415f2a4e` |
| `kernel/Solution.lean` and reviewed `Solution.lean` | `decf31d2d862d1bd02e31bd5e3b83c8d02ddaa2cf14e5cc87aaa651513f8d39f` |
| `kernel/Solution.olean` | `40591a288cc49ef02535085b77e205f62182354c838ecd8c13d0c4330a227ac2` |

Primary source is [Pomatto, Strack, and Tamuz, The Cost of Information](https://www.its.caltech.edu/~lpomatto/cost_of_information.pdf), §2.1 p. 8, especially footnote 11 and Axiom 4; Appendix H p. 64 states the broad conjecture after the bounded binary-state result. The distinction from the FE-001 instruction's signed raw moments is documented in `metric.md`.

## Literal metric and domain

- `absMoment` (68–69) integrates the absolute value of the product of the real log likelihood ratios in row i under conditional law i. This matches the absolute value inside the paper's integral. Every such absolute integral exists because imported `integrable_row` (`Solution.lean` 222–235) ensures absolute integrability of the row monomial. All powers are natural and may be zero.
- `paperDistance` (116–119) uses the maximum over sampling states of TV distance between the full log-vector laws, plus the independent maximum of absolute differences of the corresponding absolute mixed moments. The multi-index `ι → Fin (N + 1)` gives every exponent from 0 through N independently. The included diagonal has no effect: ℓ_ii = 0 almost surely, so positive diagonal exponents produce zero in both experiments, and diagonal exponent zero gives the factor 1. The imported `totalVariation` is the paper's supremum over measurable events, with ordinary probability differences. The joint vector retains the numerator and denominator coordinates and is distributed under each state as required.
- The experiment domain and `CostAxioms` are the exact imported objects reviewed in `metric.md`, with no extra model restriction or regularity assumption. `Solution.lean` and its kernel copy have identical SHA-256. The domain is arbitrary measurable signal spaces and mutually absolutely continuous probability laws with every absolute mixed moment finite. The full-matrix moment requirement is equivalent to the paper's own-row requirement by the RN chain rule and finite polynomial expansion. The state set is finite and nonempty as required for the prior and maxima. Blackwell monotonicity is the strengthened condition relevant to the Appendix H conjecture.

## Proof of the new continuity implication

- `event_bound` (14–23) proves that the event difference is bounded by the imported TV supremum. The nonempty defining set is bounded above by 1 because the two laws are probabilities.
- `layer` (25–41) applies Mathlib's layer-cake identity for the expectation of a measurable [0,1]-valued random variable. Restricting the threshold integral to (0,1] is valid because above 1 the superlevel sets are empty. `tv_test` (43–64) integrates the event differences over this unit-length interval. It verifies threshold measurability and integrability and obtains |∫f dμ−∫f dν| ≤ TV(μ,ν) for measurable 0 ≤ f ≤ 1.
- For ℓ = log(dμ_i/dμ_k), `negWeight` (71–77) is e^ℓ max(−ℓ,0). It is nonnegative and bounded by 1 using e^(−ℓ) ≥ 1−ℓ. This bound is sufficient even though its sharper maximum is 1/e. `testLL` composes it with the full-vector (i,k) coordinate, a measurable map (79–84).
- `kl_split` (86–111) verifies the exact identity KL_ik = E_i|ℓ| − 2 E_k[e^ℓ max(−ℓ,0)]. The negative part under state i is transformed to an expectation under state k using the imported true RN density `withDensity_likelihood i k`, then evaluated against the pushforward `logLaw X k`. Integrability of the signed log ratio and its negative part is proved explicitly. The identity follows pointwise for both signs of ℓ. This argument handles unbounded ℓ, and the negative part is controlled by a bounded test of the denominator law.
- `kl_diff_paper` (139–160) bounds the first term's difference by `paperDistance` using the single-coordinate index `oneAt k` and N ≥ 1. It bounds each difference of the transformed negative parts using `tv_test` and the maximum over all sampling states, including k. Adding these estimates with the coefficient 2 gives |KL_ik(X)−KL_ik(Y)| ≤ 3 paperDistance_N(X,Y). The conservative factor 3 is finite and independent of either experiment and N.
- `klCost_paper_bound` (166–179) sums these estimates with the nonnegative fixed off-diagonal KL coefficients. The resulting estimate is |C(X)−C(Y)| ≤ 3(Σβ_ik) paperDistance_N(X,Y) under the proven common representation. `paperUniform_of_kl` (181–194) chooses δ = ε/(3Σβ+1), which handles zero coefficient mass as well. The quantifier order in `PaperUniformFor` (162–164) places δ before both unrestricted experiments. The estimate also handles distinct experiments at distance zero.
- The final public theorem `FE001.paper_resolution` (197–200) has only `C : Experiment ι → ℝ` and `hC : CostAxioms C`, on the declared finite nonempty state set, and concludes `PaperUniformFor 1 C`. It obtains a single common KL representation from `hC.kl_representation` and applies the proved absolute-moment estimate. No uniform continuity property for the signed-moment distance is an assumption. Thus it proves Axiom 4 for the exact source-paper metric under the requested axioms on the full domain.

## Imports and kernel receipt

- `Paper.lean` imports `Solution` and `Mathlib.MeasureTheory.Integral.Layercake` at lines 1–2. The imported representation is the result reviewed in `metric.md`; the additional Mathlib import supplies the ordinary layer-cake expectation identity. The source contains no new axioms, admitted declarations, unsafe definitions, `native_decide`, custom tactic evaluation, or external execution. Its only diagnostic command is the axiom audit at line 202.
- `paper.log` contains `'FE001.paper_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]`. The imported source's `kernel.log` similarly lists exactly those three axioms for `resolution`. The only other entry in `paper.log` is the container platform warning about amd64 on the arm64 host. No proof error or sorry axiom appears in the recorded output.
- This review inspected the supplied compiled-run receipt and pinned source hashes. It did not perform a new Lean invocation or publish any work.
