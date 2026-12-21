**After the audit · 21 December 2026 UTC** · Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for Zhu.resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

---

ACCEPT

**`Zhu.resolution` faithfully answers the full pilot question.** The specified law is coherent and is **not extreme** in the unrestricted convex set of coherent laws. The proof constructs two genuinely distinct coherent components with a strictly interior mixing weight.

### 1. Statement and definition audit

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Specified sampling law | `uniform`, `hitMass`, `missMass`, `target`, `target_apply` | Exact |
| Conditional probabilities | `IsPosterior`, `Realizes` | Correct integral characterization |
| Arbitrary witnessing models and priors | `Coherent` | Unrestricted |
| Unit-square support | `Coherent.unit_square` | Proved |
| All component laws and interior weights | `Extreme`, `mixture` | Correct quantifiers |
| Target membership | `target_coherent` | Proved independently |
| Nontrivial decomposition | `separated_components` | Explicitly witnessed |
| Final conclusion | `resolution` | Correct direction |

`IsPosterior` requires information measurability, almost-sure unit bounds and calibration on **every** information event. Together with the probability measure and measurable event supplied by `Realizes`, this is the standard defining property of a conditional probability.

The restriction to witnesses in `Type` creates no substantive economic restriction. Any witnessing model can be transferred to the canonical space carrying the joint distribution of $(X,Y,\mathbf1_A)$, using each report's generated information field. This reduction is an external mathematical justification, although the negative conclusion already follows from the explicit small-space witnesses.

### 2. Independent reconstruction

Write
$$
U(x)=\sqrt{1-x^2},\qquad R(x)=1-x,\qquad L=RUR.
$$

**Coherence.** Take the upper-branch indicator as the underlying event. Its success and failure measures on the first coordinate are respectively $x\,dx$ and $(1-x)\,dx$.

For $0\le s\le1$,
$$
\int_{\{U(x)\le s\}}x\,dx
=\int_{U(s)}^1x\,dx
=\frac{s^2}{2}.
$$
Thus $U$ preserves the success measure. Reflection gives the corresponding failure-measure invariance for $L$. Both coordinates consequently satisfy posterior calibration.

This is established by `upper_invariant`, `lower_invariant`, `posterior_of_maps`, `first_posterior` and `second_posterior`.

**Nonextremality.** Define
$$
B=(3/5,4/5),\quad T=RU,\quad
E=\bigcup_{n\ge0}T^{-n}(B),\quad S=E\cup R(E).
$$

The crucial identities are $U(B)=B$, $T(Ux)=Rx$, and
$$
x\in E\iff x\in B\ \lor\ Tx\in E.
$$
They imply that $S$ is invariant under both arcs, as proved by `upper_common` and `lower_common`. Hence
$$
\mathbf1_S(X)=\mathbf1_S(Y)\quad\text{almost surely}.
$$

The event is genuinely nontrivial. `commonSet_contains` includes $(3/5,4/5)$, while `commonSet_gap` excludes $(1/2,3/5)$. Thus $0<\lambda(S)<1$.

Conditioning separately on this common event and its complement preserves both posterior identities. `IsPosterior.condition`, `conditioned_congr` and `component_coherent` establish this rigorously, including the almost-sure equality issue.

Finally, `target_split` gives the mixture identity, and `separated_components` exhibits a measurable event receiving probabilities one and zero under the respective components. This rules out any degenerate decomposition.

### 3. Adversarial checks

- **No vacuity.** `resolution` proves coherence separately from failure of extremality.
- **No marginal restriction.** The uniform marginal belongs to the target construction alone. The components have different first marginals, as permitted.
- **No hidden prior restriction.** `split_priors` additionally proves that both constructed components retain prior $1/2$.
- **No domain shortcut.** Real-plane measures faithfully represent the supported unit-square laws. Extensions of the arc functions outside the interval are immaterial.
- **No quantifier reversal.** One strictly interior decomposition into distinct coherent laws suffices to refute the universal extremality condition.
- **No visible integrity shortcut.** The supplied source contains no apparent `sorry`, custom axiom, circular assumption or misleading redefinition of extremality.

### 4. Scope and verification limits

The potentially consequential ambiguity is whether component marginals must remain uniform. The pilot explicitly allows them to vary. The proof resolves that formulation completely. It does not settle a separate fixed-marginal extremality question.

The source includes `#print axioms resolution`, but its output and an executable Lean environment were unavailable for independent verification. I therefore accept the supplied statement and mathematical argument without independently certifying the compiled artifact's axiom dependencies or its correspondence to the dissertation beyond the supplied formulation.

**Verdict: ACCEPT.** No substantive mathematical or statement-level blocker identified.