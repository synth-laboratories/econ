**After the audit · 21 December 2026 UTC** · Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

---

ACCEPT

`resolution` faithfully answers the full pilot question. For every integer $m\ge2$ and real $M>1$, the supremum is **strictly below $M^m$**. The theorem also identifies the exact supremum and establishes attainment.

### 1. Statement and model audit

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Arbitrary finite state space and prior | `simplex`, `Posterior`, `Problem`, `ratios` | Faithful. Existence of a prior excludes empty state spaces. |
| Nonnegative upper semicontinuous payoff | `Problem.nonneg`, `Problem.usc` | Correct relative topology on the simplex. |
| Every posterior pair and mixing weight | `Problem.pair` | Correct inequality direction, including endpoints. |
| Exactly $m$ continuous convex constraints | `Problem.f`, `Problem.c`, `Problem.continuous_cost`, `Problem.convex_cost` | Faithful, with arbitrary real thresholds. |
| Unrestricted posterior distributions | `Problem.mean`, `Problem.antePayoffs`, `Problem.postPayoffs` | Borel probability measures, without finite-support restrictions. |
| Ex post feasibility throughout support | `Problem.supportFeasible` | Correct topological support definition. |
| Feasibility and positive denominator | `ratios` | Explicitly imposed. |
| Supremum across instances | `sharp_maximum`, `sup_ratios_lt`, `resolution` | Correct quantifier order and uniform strict improvement. |

The ambient extensions of payoff and cost functions impose no additional economic restriction. All relevant regularity and mixing requirements apply on the simplex.

### 2. Reconstruction of the upper bound

Write $a=M^{-1}$ and $n=m+1$. The optimal binary pooling score satisfies

$$
S_1=1,\qquad
S_k=a\max_{1\le i<k}(S_i+S_{k-i}).
$$

`sharpScore_spec` proves this recursion for the explicitly defined `sharpScore`. It is not an additional assumption on persuasion instances.

The argument has three substantive steps.

- **Reduction to finite representations.** `Problem.compact_cap`, `compact_finite_hull`, and `Problem.mean_mem` represent arbitrary posterior-law expectations through a compact truncated hypograph. `Problem.cap_to_post` restores actual payoffs without decreasing the represented objective.
- **Reduction to small pools.** `moment_direction` and `sparse_moments` decompose weights while preserving mass and all $m$ cost moments. Crucially, individual components may have different posterior means. `finite_upgrade` preserves the original prior upon recombination. This avoids an erroneous state-dimension-dependent support bound.
- **Pooling and optimal values.** `score_pool` assigns larger weighted payoff contributions to the more favorable subtree and guarantees retention $S_n/n$. `Problem.transfer` constructs an ex post feasible law, and `Problem.ratio_le` passes to suprema without assuming optimizer existence.

Consequently,

$$
\frac AB\le \frac{n}{S_n}.
$$

The separate argument through `combRate_spec`, `comb_inverse_lt`, and `sup_ratios_lt` establishes a uniform strict gap from $M^m$. This rules out sequences approaching the proposed bound.

### 3. Matching instance and nonvacuity

`extremalProblem` uses $n=m+1$ states, a uniform prior, and the linear constraints

$$
x_0-x_i\le0,\qquad i=1,\ldots,m.
$$

Ex ante these constraints bind automatically by Bayes plausibility. Ex post they require the distinguished coordinate to be minimal.

The payoff is the support function `envelope` of the set `offers`, whose vectors satisfy

$$
w_i\ge-1,\qquad \sum_{i\in T}w_i\le S_{|T|}
\quad\text{for every }T.
$$

The negative auxiliary coefficients present no violation of sender-payoff nonnegativity. `ScoreSpec.envelope_pos` proves strict positivity. `ScoreSpec.max_offer` and `ScoreSpec.envelope_pair` establish the required global mixing inequality. `ScoreSpec.envelope_continuous` establishes stronger regularity than required.

`extremal_ante` proves $A=1$. `ScoreSpec.envelope_min_bound` and `extremal_post` prove $B=S_n/n>0$, including attainment.

Thus `sharp_maximum` supplies a genuine admissible witness, eliminating any concern about the empty-set convention in `sup_ratios_lt`.

### 4. Exact answer

With $h=\lfloor\log_2 n\rfloor$, `sharpScore_formula` and `resolution` give

$$
\boxed{\sup\frac AB=\frac{n}{S_n}<M^m}
$$

where

$$
S_n=
\begin{cases}
(2^{h+1}-n)a^h+2(n-2^h)a^{h+1},
&1<M\le2,\\[3pt]
\displaystyle\sum_{j=1}^{n-2}a^j+2a^{n-1},
&M>2.
\end{cases}
$$

As a consistency check, `two_constraints` gives $3M^2/(M+2)$.

### 5. Scope and integrity qualifications

The pilot resolves an ambiguity in the source wording by specifying the ratio of optimal values over posterior laws. The Lean development addresses that interpretation. It does not separately formalize signal kernels, receiver incentives, or comparison with a particular disclosure-conversion algorithm. None is required by the stated pilot.

I found no visible `sorry`, introduced axioms, circular hypotheses, shadowed economic definitions, or degenerate witnesses.

**Build qualification.** I could inspect the supplied source but could not independently rerun Lean or inspect the output of `#print axioms resolution`. The import `Mathlib.Basic.Real.Basic` also appears unusual compared with the standard `Mathlib.Data.Real.Basic` path. My acceptance concerns mathematical and statement fidelity, conditional on the reported compilation and trusted dependencies.

**Verdict:** The formalized conclusion covers every requested pilot quantifier and settles sharpness in the negative, with an attained exact replacement bound.