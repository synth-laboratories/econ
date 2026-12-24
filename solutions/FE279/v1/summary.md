# Lean formalization summary — FE279

`Solution.lean` (Lean `4.36.0`, theorem `FE279.fe279_proof`, axioms `[propext, Classical.choice, Quot.sound]`) proves the affirmative full-domain answer to `specs/279.md` by exhibiting the face-scaled cost `C_star` on `Fin 3`: equal to $2M(\pi)$ on the 3-state interior, $M(\pi)$ on 2-state faces, and $0$ on point masses `T Θ`.

## Mapping Lean declarations to `specs/279.md`

| Concept in `specs/279.md` | Lean declaration(s) in `Solution.lean` | Role |
| --- | --- | --- |
| Finite state set $\|\Theta\| \ge 2$ | `∃ (Θ : Type) (_ : Fintype Θ), 2 ≤ Fintype.card Θ` | Witnessed by `Fin 3` in `FE279.fe279_proof`. |
| Probability simplex $P$ (all faces, relative Euclidean topology) | `Simplex Θ`, `P Θ`, `instCompactSpaceP` | Subtype `{ p : Θ → ℝ \| (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1 }` with subspace topology and Borel σ-algebra. |
| Borel probability laws $R$ on $P$ with weak topology and its Borel σ-algebra | `R Θ` (`ProbLaw (P Θ)`), `instTopologicalSpaceR`, `instBorelSpaceR`, `denseRange_evalPoly`, `isEmbedding_evalCountable`, `instSecondCountableTopologyR`, `instT2SpaceR`, `approxClosed` | Weak topology from `C(P Θ, ℝ)`; proves equality with the Giry σ-algebra (no diamond). |
| Point masses $T \subseteq R$ and mean belief $b(\pi)$ | `diracLaw`, `T Θ`, `bary`, `continuous_bary`, `measurable_bary`, `suppP`, `suppP_nonempty` | `T Θ = Set.range diracLaw`; `(bary π).1 θ = ∫ q : P Θ, q.1 θ ∂π.1`. |
| Closed topological support $\mathrm{supp}(\Lambda)$ | `measSupport`, `isClosed_measSupport`, `measSupport_subset_of_isClosed`, `measSupport_mem_ae` | `{ x \| ∀ U ∈ 𝓝 x, 0 < μ U }`, closed and full-measure on second-countable spaces. |
| Two-round choices $\alpha$, $\beta$, mean-preserving spreads, and $\Psi$ | `mapLaw`, `alpha`, `beta`, `integral_beta_of_nonneg_bounded`, `MPS`, `Adm`, `Psi`, `integrable_of_vanish_on_T`, `diracLaw_mem_Adm` | `Adm` requires only `(measSupport Λ.1 \ T Θ).Finite` and `MPS π (beta Λ)`; `integrable_of_vanish_on_T` handles non-Borel functions vanishing on `T Θ`. |
| Polish-signal experiments and Bayesian posterior law $H(\sigma, p)$ | `Experiment.{u}`, `marginalMeasure`, `IsBayesianPosterior`, `canonPosterior`, `bayesianPosterior_ae_eq`, `H`, `H_eq_map_of_isBayesianPosterior`, `PriorInvariant.{u}` | Normalized Radon–Nikodym densities against $\nu_F = \sum_{\theta \in F} \sigma_\theta$ yield existence and $\mu_p$-a.e. uniqueness without general Polish disintegration. |
| Benchmark $M(\pi)$ | `hFun`, `integrable_hFun`, `M` | `M π := ∫ q : P Θ, hFun (bary π) q.1 ∂π.1`. |
| Face-scaled cost family and `Fin 3` witness | `C_face`, `Psi_C_face`, `C_face_priorInvariant`, `C_star`, `pi3`, `pi2` | General sufficiency for nonnegative face weights; `C_star` separates `pi3` ($M=1, C^*=2$) from `pi2` ($M=1, C^*=1$). |
| Headline existential theorem | `FE279.fe279_proof` | Bundles nonnegativity, vanishing on `T Θ`, strict positivity somewhere, `∀ π, Psi C π = C π`, `PriorInvariant.{u} C`, and `¬ ∃ lam > 0, ∀ π, C π = lam * M π`. |

## Proof structure and scope boundary

1. **Sequential fixed point (`Psi_C_face`):** `diracLaw_mem_Adm` gives the upper bound `Ψ(C_face)(π) ≤ C_face(π)`. For the lower bound, `bary (beta Λ) = bary π` confines $\Lambda$-a.e. $\rho$ to subfaces $G \subseteq F = \mathrm{supp}(b(\pi))$; same-face terms use the multiplicative inequality plus $(1-a)(1-u(q)) \ge 0$, while proper-subface terms saturate $h_p(r) = 1$, dominating $\int h_p\,d\rho$ for every $\lambda_G \ge 0$. Integrating and applying `MPS` to continuous convex `hFun` closes the bound.
2. **Prior invariance (`C_face_priorInvariant`):** Changing variables via `canonPosterior` cancels the marginal density $Z_p(s) > 0$ and leaves $M(H(\sigma, p)) = 1 - \int_S \min_{\theta \in F} g_\theta(s)\,d\nu_F(s)$, depending only on $\sigma$ and $F$.
3. **Unformalized companion result:** The general necessity classification (Theorem 2 of the manuscript: every admissible cost equals $C_\lambda$, unconditional single-$\lambda$ uniqueness when $|\Theta| = 2$, and the weak lower semicontinuity characterization) is not requested by `specs/279.md` and is not formalized in `Solution.lean`; it is audited offline in `review.md`.

[Full argument](manuscript.md)
