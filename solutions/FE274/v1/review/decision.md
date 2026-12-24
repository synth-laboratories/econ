# FE274 · Review decision

**Full answer to the listed question. Human technical review pending.**

Yes. For every integer $d \ge 2$ (and in fact every $d \ge 1$), $P_d = Q_d = L^*_{\le d}$, where $L^*_{\le d} = \max_{1 \le j \le d} L_j^*$ is the maximum supremum of exact-step-1 load-balancing ratios over pure monomials $\ell_j(x) = x^j$. The infimum $P_d$ is attained by an explicit local toll rule $T^*$ that is linear in the latency polynomial, assigns nonnegative tolls, and induces nondecreasing effective costs.

## What to check

In `FE274.fe274_main`, the theorem asserts `P d = Q d` for every natural number `d` with `2 ≤ d`. The companion theorem `FE274.fe274_exact` strengthens this for every `d ≥ 1` by proving `P d = ENNReal.ofReal (L_le d)`, `Q d = ENNReal.ofReal (L_le d)`, and `rulePoA d (T_star d) = P d`, with finite nontrivial bounds `1 ≤ L_le d ≤ 2^((d+1)^2)` (`lemma1_L_star_bounds`, `one_le_L_le`).

The formalization quantifies over finite instances in `Type 0` via `Fin numPlayers` (`0 < numPlayers`) and `Fin numResources` with `optCost_pos : 0 < optCost toGameData`, allowing zero-latency resources whenever minimum social cost remains strictly positive. `FE274.LatencyPoly.eval_pnat_injective` proves that formal nonnegative degree-$\le d$ coefficient vectors are in canonical bijection with polynomial latency functions on $\mathbb{N}_+$. `LocalRule d := LatencyPoly d → ℕ+ → ℝ` permits arbitrary real-valued (including negative, non-monotone, and non-linear) local rules, quantified outside the game instance. Properties of the witness (`T_star_nonneg`, `T_star_add`, `T_star_smul`, `T_star_effective_monotone`) are proved for `T_star`, not assumed in `LocalRule`.

Both `P d` and `Q d` are defined in `ENNReal`, avoiding the `Real.sSup` junk value `0` on rules with unbounded worst-case ratio (such as `T ℓ k = -ℓ(k)`). `IsRestrictedIdentical` captures the restricted identical-machine subclass as a predicate on `CongestionGame d` requiring singleton strategies and one shared latency polynomial across all machines (forcing `0 < numResources` via `0 < numPlayers`). Unilateral deviations in `IsPNE` evaluate costs at the exact resulting loads `load G (Function.update s i S') e`, and `lemma2_universal_lower_bound` constructively witnesses nonemptiness of the PNE index set for every local rule `T`.

Question supplied to the formalizer · [Independent automated statement review](scope.md)

## Prior work

Paccagnan, Chandan, Ferguson, and Marden (2019 preprint, arXiv:1911.09806 §7; *ACM TEAC* 2021) formulate optimal local taxes, prove the affine case $P_1 = Q_1 \approx 2.012067$, and conjecture $P_d = Q_d$ for $d \ge 2$. Caragiannis et al. (2006/2011; 2006/2010) and Bilò and Vinci (2016/2019) supply the affine exact-step-1 load-balancing and taxation foundations. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

`Solution.lean` passed two independent Lean 4.36.0 compilations and kernel replays (`replay.json` and `replay2.json`), with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`. All three audited declarations—`FE274.fe274_main`, `FE274.fe274_exact`, and `FE274.LatencyPoly.eval_pnat_injective`—depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

- Source SHA-256 · `6e024986ec541929c49cc4c7a09b004ae907720e5967a9d0c7f20b611b13ad45`
- Compiled `.olean` SHA-256 · `f8df65afa4950e6340d8012dd84e86353b92339981ecf288018f3251a21e0639`
- Replay 1 (`replay.json`) · `2026-12-24T05:13:40Z` · compile `7.18s`, replay `3.13s`, `replay_passed: true`
- Replay 2 (`replay2.json`) · `2026-12-24T05:15:10Z` · compile `5.43s`, replay `3.02s`, `replay_passed: true`
- Automated reviews · Math audit `verified` (`coverage: full`); independent Lean fidelity and scope review `ACCEPT`

## Limits of the record

Kernel replay certifies the named Lean declarations against the formalized definitions in `Solution.lean`. Interpretation against the prose statement, economic significance, and the literature comparison remain open to human scrutiny. **Human technical review pending.**
