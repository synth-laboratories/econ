**Automated statement review**

The referee reviewed the source before receiving the compiler report. Harbor subsequently verified the final proof offline with only the three standard axioms. Human review remains pending.

ACCEPT

The supplied `resolution` faithfully answers FE-191 under the stated pilot scope. The answer is **yes**, uniformly over full-support priors, without a relative growth restriction.

## 1. Statement and quantifier audit

Write $n=|I|$, $m=|A|$, and let $V_P,V_{CT}$ denote the two optimal sender payoffs.

The second conjunct of `resolution` establishes

$$
\forall\varepsilon>0\;\exists N\;\forall n,m\ge N\;
\forall p\in\Delta^\circ(I),\qquad
\Pr(V_P>V_{CT})>1-\varepsilon.
$$

The third conjunct explicitly establishes the corresponding sequential limit for arbitrary growing finite state and action spaces and arbitrary sequences of full-support priors.

| Requirement | Lean declarations | Assessment |
|---|---|---|
| Independent uniform payoff coordinates | `draw`, `gameCube`, `volume_pi_rows`, `volume_table_prod`, `draw_probability` | Correct |
| Full-support, potentially varying priors | `FullPrior`, `joint_limit` | Correct |
| Optimal commitment payoff | `Feasible`, `CommittedPayoff`, `commitment_maximum` | Correct |
| Best cheap-talk equilibrium payoff | `CheapTalk`, `MessageEquilibrium`, `equilibrium_maximum` | Correct |
| Mixing and receiver ties | `Lottery`, `Best`, `MixedRule`, `Beliefs` | Allowed |
| Strict payoff improvement | `strictImprovement`, `strictImprovement_eq` | Correct direction |
| Unrestricted joint divergence | `uniform_gain_close`, `joint_limit`, `resolution` | Correct |

The threshold precedes the prior quantifier. No minimum prior probability, balance condition, or dimension ratio is imposed.

## 2. Economic model and nonvacuity

The principal modeling risks are adequately addressed.

- **Commitment.** `Signal.implementation` recovers conditional signal probabilities from joint masses. `Signal.feasible`, `Feasible.direct`, and `Experiment.le_value` justify the direct recommendation program.
- **Cheap talk.** `CheapTalk.incentive` permits deviation to every message. Receiver lotteries can mix across posterior best responses. `CheapTalk.with_beliefs_preserving` resolves otherwise potentially problematic zero-probability messages.
- **Message spaces.** `CheapTalk.compress` and `MessageEquilibrium.compress` establish the sufficiency of the finite support-indexed alphabet, including for measurable, potentially atomless communication.
- **Attainment.** `FullPrior.babble`, `compact_feasible`, `compact_talk`, `commitment_maximum`, and `equilibrium_maximum` establish genuine, attained maxima. The supremum definitions cannot obtain their conclusions through empty feasible sets.
- **Event integrity.** `weak_dominance` and `gainEvent_eq_compl` justify bounding equality as the complement of strict improvement. `measurable_strictImprovement` establishes measurability.

The auxiliary zero sender table in `FullPrior.commitment_attained` is legitimate. It facilitates off-path completion while preserving the original sender payoff.

## 3. Reconstruction of the argument

The central quantitative result is `equality_finite_bound`. For every nonempty test set of $r\le n$ states,

$$
\boxed{\Pr(V_P=V_{CT})\le \frac{r^2}{m}+\frac{e^2}{r}.}
$$

The argument supporting this bound survives scrutiny.

**Genericity.** `ae_sender_injective`, `ae_subsetRegular`, and `ae_uniqueOpt` establish the required generic properties. In particular, `optimumGap_subsingleton` and the rational-gap argument establish almost-sure uniqueness of the optimal joint state-action distribution. Uniqueness is proved rather than assumed.

**Necessary equilibrium structure.** If the values coincide, a maximizing cheap-talk equilibrium induces an optimal persuasion distribution. `Signal.pure_of_optimal` uses uniqueness to force pure responses at occupied messages. `CheapTalk.pooling` then establishes a deterministic assignment $g$ in which each sender type receives its favorite action from the used menu $C$.

`Optimal.no_better_revelation` supplies an additional restriction. Strict receiver obedience allows a sufficiently small mass of any state to be redirected to its receiver-favorite action. Optimality rules out a sender benefit from that deviation. These restrictions are assembled in `equal_values_require_candidate`.

**Probability bound.** For a fixed menu of size $k$, let $D$ denote distinct receiver favorites across the test states.

- `collision_real` bounds $\Pr(D^c)$ by $r^2/m$.
- `distinctTest_misses` guarantees at least $(r-k)_+$ receiver favorites outside the menu.
- `candidate_slice_bound` and `row_win_product_le` bound the sender-array volume for each assignment by
  $$
  k^{-n}\left(\frac{k}{k+1}\right)^{(r-k)_+}.
  $$
- `group_volume_bound` bounds the receiver group-obedience probability by $m^{-k}$, using separate action permutations within disjoint groups.
- Summation over the $k^n$ possible assignments cancels the sender factor, yielding `tested_candidate_scaled`.

Crucially, the proof does **not** assume independence between receiver group obedience and receiver statewise favorites. The sender-volume estimate is obtained conditional on the receiver table, before integration. This avoids a serious potential dependence error.

Finally, `survival_linear` and `menu_sum_le` control the union over menus by $e^2/r$. The collision exception is charged only once.

Choose $r$ sufficiently large for the second term, then a common dimension threshold sufficiently large for the first. `uniform_equality_small` implements exactly this argument.

## 4. Ambiguities and boundaries

Two interpretations deserve explicit distinction.

- **Prior timing.** The prior is fixed before payoff realization. `worstEquality` takes a supremum of probabilities over priors. A prior selected after observing both payoff arrays would define a different problem, outside the stated pilot scope.
- **Communication capacity.** The formalization allows unrestricted public communication. An exogenously binding message-capacity constraint would change the model. None is specified in the question.

The result concerns strict positivity of the gain. It establishes no positive asymptotic lower bound on its magnitude, which the question expressly excludes.

## 5. Lean integrity

I found no substantive definition shadowing, circular premise, reversed comparison, degenerate probability law, or hidden genericity hypothesis in the supplied source. The proof uses standard mathematical constructions and contains no visible `sorry`, `admit`, or custom axiom.

**Verification limitation.** The available environment provides no Lean execution tool, and the actual output of `#print axioms resolution` was not supplied. I therefore cannot independently certify compilation or the transitive axiom report. This is a source-level economic and formal-statement acceptance.

**Final judgment:** ACCEPT for the complete stated mathematical question. The finite probability bound establishes the required unrestricted joint limit, and the economic maximum declarations connect that bound to the requested payoff comparison.