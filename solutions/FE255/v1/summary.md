# Technical map: `Solution.lean` to `specs/255.md`

Every mathematical object and quantifier in specs/255.md maps to declarations in `jobs/lean-wave1/FE255/Solution.lean` (Lean 4.36.0, SHA-256 `398181bee04a9c91439335e162f919a7f019840e622618e39341a4966e209724`).

| Spec requirement (`specs/255.md`) | Lean declaration(s) | Notes |
| --- | --- | --- |
| Ground set $E = \{1,\dots,n\}$, finite nonnegative nondecreasing submodular $f$ with $f(\emptyset)=0$ | `SubmodularFn` | Real-valued `f : Finset (Fin n) → ℝ` with `f ∅ = 0`, nonnegativity, monotonicity, and submodularity; `0 < n` enforced in `Instance`. |
| Feasible allocation $x \ge 0$, $\sum_{i \in S} x_i \le f(S)$, maximization | `Polymatroid`, `IsPolymatroidMax` | Exact match to the polymatroid $P(f)$ and linear maximization over $P(f)$. |
| Independent laws on $[1,V]$, $1 < V < \infty$ | `Instance`, `priorLaw` | Borel probability marginals supported a.s. on `[1, V]`, combined as `Measure.pi I.marginal`. |
| $K = \max\{1, \lceil \log V / \log(1+\varepsilon) \rceil\}$ and left-endpoint rounding | `approxK`, `approxMu` | `min (approxK V ε - 1) ⌊Real.log μ / Real.log (1 + ε)⌋₊` handles all left-closed intervals and puts `V` (including `V = (1+ε)^K`) in the final interval. |
| Joint signal kernel, public randomization, tie-breaking, posterior mean $\mu_i$, utility $U_i = \mathbb{E}[v_i x_i]$ | `JointPolicy`, `postMean`, `utility`, `KernelApproxPolicy`, `KernelApproxPolicy.toApproxPolicy`, `compProd_compProd_map_fst_fst` | `JointPolicy` encodes the signal via a sub-$\sigma$-algebra `mS ≤ mΩ` on an arbitrary probability space; `KernelApproxPolicy` explicitly encodes a Markov signal kernel `κ` and tie-breaking kernel `τ`. Integrability lemmas `integrable_v` and `integrable_vx` rule out junk `0` branches. |
| Exact and approximate receivers, $L_k(U)$, benchmark $B_k$ | `ExactPolicy`, `ApproxPolicy`, `L_k`, `B_k`, `exactPolicy_L_k_bddAbove` | `ExactPolicy` enforces `hx_no_peek` (`E[v_i \| mS ⊔ σ(x)] =ᵐ E[v_i \| mS]`). `ApproxPolicy` omits it, strengthening the disproof. `L_k` takes the minimum sum over `k`-element subsets; `B_k` takes `sSup`, bounded above by `k * V * F.f univ`. |
| Counterexample $\mathcal{I}(M,\varepsilon)$, $K = 2$, exact benchmark lower bound | `starInstance`, `starWitnessPolicy`, `star_B_lower_bound` | Uses $n = 2M+1$, $V = 1+\frac{3}{2}\varepsilon$, $K = 2$, `approxMu = if 1+ε ≤ μ then 1+ε else 1`, and a deterministic 1-bit witness signal. |
| Ratio upper bound and full disproof | `star_ratio_bound`, `FE255.fe255_disproof`, `FE255.fe255_disproof_kernels` | Proves `min_k L_k / B_k < 46 / (7M)` for all $M \ge 2$ and $\varepsilon \in (0,1]$, refuting every $C \ge 1$ via $M = \lceil 14C \rceil$ under both policy models. |

Both main theorems depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`, verified by two independent Lean 4.36.0 kernel replays (`replay.json` and `replay2.json`).

[Proof](manuscript.md) · [Review decision](review/decision.md)
