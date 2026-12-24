# Formalization map for FE274

This note maps the audited Lean 4.36.0 declarations in `Solution.lean` (SHA-256 `6e024986ec541929c49cc4c7a09b004ae907720e5967a9d0c7f20b611b13ad45`) to the specification in `specs/274.md`.

| Spec element (`specs/274.md`) | Lean declaration(s) | Notes |
| --- | --- | --- |
| Degree-$\le d$ nonnegative latency polynomials (allowing zero) | `LatencyPoly`, `LatencyPoly.eval`, `LatencyPoly.zero`, `FE274.LatencyPoly.eval_pnat_injective` | Coefficient vector `coeff : Fin (d + 1) → ℝ` with `coeff_nonneg`; injectivity on `ℕ+` identifies formal polynomials with latency functions on $\mathbb{Z}_{\ge 1}$. |
| Finite unit-weight congestion games with $\mathrm{OPT}(G) > 0$ | `GameData`, `Profile`, `instNonemptyStrategy`, `CongestionGame`, `optCost_pos` | Players `Fin numPlayers` (`0 < numPlayers`), resources `Fin numResources`, nonempty strategy families of nonempty subsets; keeps games in `Type 0`. |
| Load, social cost (tolls excluded), minimum social cost | `load`, `socialCost`, `optCost`, `optCost_le`, `le_optCost`, `exists_optProfile` | Unit-weight `Finset.card` loads; `0 * ℓ.eval 0 = 0`; exact minimum via `Finset.univ.inf'` over the finite nonempty profile type. |
| Instance-independent real local toll rule | `LocalRule` | `LatencyPoly d → ℕ+ → ℝ`; unrestricted real tolls (negative, non-monotone, non-linear allowed). |
| Player effective cost and pure Nash equilibrium | `effCost`, `playerCost`, `IsPNE` | Evaluates `Function.update s i S'` at exact resulting loads (unchanged on `S' ∩ s_i`, incremented by `1` on `S' \ s_i`). |
| Equilibrium ratio and $P_d$ | `poaRatio`, `rulePoA`, `P` | Defined in `ENNReal` to avoid `Real.sSup` returning junk value `0` on rules with unbounded ratio. |
| Restricted identical-machine subclass and $Q_d$ | `IsRestrictedIdentical`, `untolledRule`, `Q` | Predicate requiring singleton strategies and one shared latency `ℓ` across all machines (`0 < numResources` implied by `0 < numPlayers`). |
| Universal lower bound and nontriviality | `lemma1_L_star_bounds`, `one_le_L_le`, `lemma2_universal_lower_bound` | Proves `1 ≤ L_le d ≤ 2^((d+1)^2)` and constructs exact-step-1 instances whose profile `s` is a PNE for every `T : LocalRule d`. |
| Optimal local toll rule $T^*$ and upper bounds | `T_star`, `T_star_nonneg`, `T_star_add`, `T_star_smul`, `T_star_effective_monotone`, `Q_le_L_le` | Witness is nonnegative, cone-linear, and monotone-effective; `Q_le_L_le` handles both positive constant and non-constant shared latencies. |
| Main theorems ($P_d = Q_d$ for $d \ge 2$, exact value for $d \ge 1$) | `FE274.fe274_main`, `FE274.fe274_exact` | Standard axioms only: `[propext, Classical.choice, Quot.sound]`. `fe274_exact` proves `P d = ENNReal.ofReal (L_le d)`, `Q d = ENNReal.ofReal (L_le d)`, and `rulePoA d (T_star d) = P d`. |

Separately from the Lean kernel proof, exact rational arithmetic (`verify.py`, outside the Lean proof) certifies disjoint brackets for $L_1^*, \dots, L_4^*$: $[2.0120669484,\, 2.0120669590]$, $[5.1009742287,\, 5.1009742400]$, $[15.5508523047,\, 15.5508523190]$, and $[55.4517543345,\, 55.4517544010]$, strictly exceeding the Bell numbers $B_{d+1} = 2, 5, 15, 52$.

[Full argument](manuscript.md)
