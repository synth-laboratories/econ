# FE279 · Review decision

**Full answer to the listed question. Human technical review pending.**

Yes. On $\Theta = \{1, 2, 3\}$ (`Fin 3`), the face-scaled cost $C^*(\pi) = 2M(\pi)$ on the 3-state interior and $C^*(\pi) = M(\pi)$ on 2-state faces (vanishing on $T$) is finite everywhere, zero on $T$, positive somewhere, satisfies $\Psi(C^*) = C^*$ pointwise on all faces of $P$, and satisfies identical-support prior invariance for every Polish-signal experiment, yet admits no single $\lambda > 0$ with $C^*(\pi) = \lambda M(\pi)$ for all $\pi \in R$.

## What to check

`FE279.fe279_proof` faithfully formalizes the exact full-domain existential question of `specs/279.md` with no hidden restrictions or vacuous quantifiers:

- **State set and simplex:** Witnessed by `Fin 3` (`2 ≤ Fintype.card Θ`). `Simplex Θ` uses `0 ≤ p θ` and `∑ θ, p θ = 1`, so `P Θ` carries the relative Euclidean topology and includes all boundary faces and vertices.
- **Weak topology and Borel structure:** `R Θ := ProbLaw (P Θ)` carries the weak topology `instTopologicalSpaceR` induced by integration against `C(P Θ, ℝ)` (matching `C_b` because `instCompactSpaceP` holds). `instBorelSpaceR` proves equality between the inherited Giry σ-algebra and the Borel σ-algebra of the weak topology (via `denseRange_evalPoly`, `isEmbedding_evalCountable`, `instSecondCountableTopologyR`, `instT2SpaceR`, and `approxClosed`), avoiding any Giry/Borel diamond.
- **Support, operator, and MPS:** `measSupport` defines closed topological support (proved closed and full-measure on second-countable spaces). `alpha` pushes forward along the proved-measurable `bary`, `beta` forms the mixture `Λ.1.bind (fun ρ => ρ.1)`, `MPS` compares expectations of continuous convex functions on `Simplex Θ`, and `Adm` requires only `(measSupport Λ.1 \ T Θ).Finite`. `integrable_of_vanish_on_T` handles Bochner integration of arbitrary functions vanishing on `T Θ` (even non-Borel), and `diracLaw_mem_Adm` ensures `Adm π` is nonempty so `sInf` in `Psi` is the genuine infimum in `[0, ∞)`.
- **Polish-signal prior invariance:** `Experiment.{u}` quantifies over every Polish signal space with its Borel σ-algebra and a Borel probability measure per state. `canonPosterior` builds the Bayesian posterior from normalized Radon–Nikodym densities with respect to $\nu_F = \sum_{\theta \in F} \sigma_\theta$, and `bayesianPosterior_ae_eq` proves $\mu_p$-a.e. uniqueness, making `H` version-independent. Universe polymorphism in `u` covers `Type 0` (which already contains every Polish space up to homeomorphism) and all higher universes with the same `(Fin 3, C_star)` witness.
- **Non-proportionality:** At `pi3` and `pi2` on `Fin 3`, $M = 1$ while `C_star` evaluates to $2$ and $1$, ruling out any single $\lambda > 0$. The Lean file also proves the general sufficiency lemmas `Psi_C_face` and `C_face_priorInvariant` for arbitrary finite `Θ` and nonnegative face weights.

Minor style note from the scope review (non-blocking): helper `mapLaw` omits a `Measurable f` hypothesis in its signature, though both call sites (`alpha` and `H`) pass provably measurable maps.

## Prior work

Alexander W. Bloedel and Weijie Zhong (*"The Cost of Optimally Acquired Information"*, November 2025, `arXiv:2511.05466v1`, §5.3, p. 37, footnote 56, Axiom 5, Definitions 4 & 11, Theorem 5(iii)) establish $M$ as a nontrivial prior-invariant sequential-learning-proof cost and leave open whether any non-$\lambda M$ cost exists, with the domain left implicit. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

`FE279.fe279_proof` passed two independent Lean 4.36.0 compilations and kernel replays with identical hashes and standard axioms only:

- **Lean version:** `4.36.0`
- **Source SHA-256 (`replay.json` & `replay2.json`):** `28e39f38760cc31a2a06ef35a4206a5d8872fb137805509ede68f98c946ad662`
- **Olean SHA-256:** `ae49913f29059837b06fda59950da2869c8b0c57f5b1bbd026461339f985e612`
- **Reported axioms:** `[propext, Classical.choice, Quot.sound]`
- **Integrity scan:** zero `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or relaxed kernel options.
- **Replay 1 (`replay.json`):** `verified_at: 2026-12-24T05:29:19Z`, `compile_seconds: 9.89`, `replay_seconds: 4.12`, `replay_passed: true`.
- **Replay 2 (`replay2.json`):** `verified_at: 2026-12-24T05:31:00Z`, `compile_seconds: 8.62`, `replay_seconds: 11.22`, `replay_passed: true`.

Separately, the exact-arithmetic Python suite `verify.py` (8 suites using `fractions.Fraction`, exit code `0`, zero warnings, zero floating-point operations) checks the constructions of both Theorem 1 and the unformalized necessity classification (Theorem 2). The comprehension exercise and marking key are prepared for reader evaluation; no completed reader score is recorded yet.

## Limits of the record

`Solution.lean` formalizes Theorem 1 (the affirmative answer on `Fin 3` and general `C_face` sufficiency), which completely resolves `specs/279.md`. It does not formalize Theorem 2 of the companion manuscript (the assumption-free necessity classification $C = C_\lambda$, unconditional single-$\lambda$ uniqueness for $|\Theta| = 2$, and the weak lower semicontinuity characterization); that result rests on the independent offline audit (`review.md`), which marked correctness `verified`, coverage `full`, and noted five minor non-blocking expository nits. The priority assessment relies on the offline record (`data/impact109.csv`, rescan dated 2026-12-21) and Bloedel & Zhong (`arXiv:2511.05466v1`). Compiler success certifies the named formal statement; interpretation, economic significance, and literature comparison remain open to human scrutiny. **Human technical review pending.**
