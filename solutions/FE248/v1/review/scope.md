**After the audit · 21 December 2026 UTC** · Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

---

ACCEPT

**The resolution faithfully answers the full pilot question in the negative.** Every everywhere-finite, nonnegative additive statistic on all real payoff laws is identically zero.

## 1. Statement and domain audit

| Original requirement | Lean declaration or encoding | Assessment |
|---|---|---|
| All Borel probability measures on ℝ | `Payoff.Law` | Exact |
| Independent convolution | `Payoff.independentSum` | Exact product-measure pushforward under addition |
| Everywhere finite values | `A : Payoff.Law → ℝ` | Exact |
| Nonnegative everywhere | `∀ μ, 0 ≤ A μ` | Exact |
| Additivity for every pair | `∀ μ ν, A (Payoff.independentSum μ ν) = A μ + A ν` | Exact |
| Strict positivity somewhere | `∃ ρ, 0 < A ρ` | Exact |
| Nonexistence conclusion | `resolution` | Correct negation of the entire existential proposition |

There are no moment, support, continuity, measurability, or stochastic monotonicity restrictions on the candidate statistic or its domain.

The domain is nonempty, as witnessed by `Payoff.tentLaw` and ordinary Dirac probability measures. The zero statistic satisfies both universal requirements. `Payoff.nonnegative_additive_iff_zero` proves the stronger characterization explicitly.

## 2. Reconstruction of the argument

**Step 1 — Exact smoothing identity.**

`Payoff.tentMeasure_kernel` constructs finite positive measures $U,V$, of masses two and one respectively, satisfying
$$
U*V=V*V+V.
$$

Their densities are proportional to $(1-\cos(sx))/x^2$ at frequencies two and one. The proof establishes the identity through a bounded-frequency cosine representation and Fubini. In particular, `same_band_convolution` supplies the passage from frequency information to measure equality.

**Step 2 — Arbitrarily small corrections.**

`Payoff.shiftErrors_withDensity` and `Payoff.smallCorrections_of_shiftErrors` establish that for every probability law $\nu$ and every positive tolerance there exist a probability law $\xi$ and positive measures $P,N$ of arbitrarily small combined mass satisfying
$$
P*\xi+\xi=N*\xi+\nu*\xi.
$$

The limiting argument dominates the overlap of shifted densities by the original integrable density. It requires no moment of $\nu$. Rescaling restores the original payoff law exactly.

**Step 3 — A simultaneous bound.**

`Payoff.commonBound_of_smallCorrections` chooses summable correction budgets for an arbitrary sequence $(\nu_n)$. Writing
$$
B=\sum_n(P_n+N_n),\qquad
T=\sum_{k\ge1}B^{*k},
$$
the construction ensures $B(\mathbb R)<1/2$, hence $T(\mathbb R)<1$.

The critical positivity argument in `positive_transfer`, followed by `Payoff.visits_transfer` and `Payoff.factor_of_transfer`, yields
$$
\exists\rho\;\forall n\;\exists\eta_n,\xi_n,\qquad
\rho*\xi_n=\nu_n*\eta_n*\xi_n.
$$

The quantifier order is essential and correct. The same $\rho$ works for every index.

**Step 4 — Eliminate every positive value.**

`Payoff.le_of_noisy_factorization` gives
$$
A(\rho)=A(\nu_n)+A(\eta_n)\ge A(\nu_n).
$$

Cancellation occurs in the finite real codomain. No cancellation property of convolution is assumed.

Taking $\nu_n=\mu^{*(n+1)}$, `Payoff.copies_value` and `Payoff.vanishes_of_commonBound` imply
$$
(n+1)A(\mu)\le A(\rho)
$$
for every natural number $n$. Finiteness forces $A(\mu)=0$.

## 3. Adversarial integrity checks

- **Hidden hypotheses:** `SmallCorrections` and `CommonBound` are intermediate propositions proved unconditionally by `Payoff.smallCorrections` and `Payoff.commonBound`.
- **Model mismatch:** Auxiliary finite measures need not be probabilities, but `geometricLaw` normalizes them before the statistic is applied.
- **Degenerate encoding:** No empty-domain trick, restricted family of laws, or weakened additivity condition appears.
- **Analytical shortcuts:** `waveConstant_pos`, `waveWeight_integrable`, and `bandProfile_measure` address normalization, integrability, and the removable singularity. The actual kernel proof establishes measure equality.
- **Shadowing:** The supplied source shows no replacement of standard real numbers, probability measures, equality, or order by alternative definitions.
- **Proof integrity:** No visible `sorry`, `admit`, or custom axiom occurs. The heartbeat settings affect elaboration resources only.

## 4. Scope and qualification

The working formulation resolves the possible ambiguity in “nonzero” by explicitly requiring positivity somewhere. Under nonnegativity this is equivalent to being nonidentically zero. The result concerns independent sums and finite nonnegative values. It does not settle variants allowing infinite values, signed statistics, or restricted distribution domains.

The mathematical resolution is formalized, including the analytical construction. Bibliographic attribution and historical priority are outside the theorem.

**Verification limitation:** I reviewed the supplied source and reconstructed its argument independently. I could not rerun Lean or inspect the actual output of `#print axioms resolution` in this environment. My acceptance concerns statement fidelity and the supplied proof, conditional on the reported successful compilation.

**Final verdict — ACCEPT.** No substantive mathematical or specification blocker identified.