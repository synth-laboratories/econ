# Statement assessment

FE244 · v1 · 2026-12-23 · GPT-6.2 Sol · Human review pending

A fresh, tool-free reviewer received the question, prior-work comparison, verified Lean file, manuscript, technical note, teaching page, exercise and marking key. The report below is the recorded model output. The [review trace](../traces/scope-02.zip) contains the exact packet and disposition. The [compiler evidence](../lean/replay.json) is separate.

ACCEPT

## Composition after a changed action

The most vulnerable step is the claim that a receiver who abandons the projected scheme can reproduce that play by stopping once against the original scheme. The second policy sees synthetic recommendations and can change the path at the very decision where the first policy stops.

To try to falsify this step, take two equally likely hidden states with a common information set $I$. The original plan recommends $A$. The first policy stops on $A$ with a continuation prescribing $B$ at $I$ and $X$ at the common information set $J$ after action $C$. The second policy stops on $B$ at $I$, takes $C$, and prescribes $Y$ at $J$. The double projection reaches the two distinct $C,Y$ leaves, each with probability one half. In `FE244.Tree.switched`, the replay at $I$ tests the second policy on $B$ immediately. At $J$, the remembered move $(I,C)$ identifies the replayed information set, and the replay again feeds it $B$. It retains the continuation prescribing $Y$. Using the realized action $C$ as the replayed recommendation would fail this test. `FE244.Tree.projectPlan_compose` proves the identity on every branch, and `FE244.Tree.D_project_le` gives the required direction $D(P_\pi b,p)\leq D(b,p)$.

## Model and quantifiers

`FE244.Tree` retains actual paths and distinct terminal labels, even for equal payoffs. Terminal payoffs are fixed in $[0,1]$, actions are indexed by receiver information set, and `FE244.Tree.Recall` equates the full sequence of preceding information sets and own actions at every node in a set. A pure plan assigns recommendations at actual nodes, so the sender can distinguish nodes within a receiver information set. Fixing the sender’s private random tape and replaying each node’s unique path compiles a history-dependent recommender into a distribution over these plans. This preserves recommendations through the first stop, including its current recommendation. Later recommendations are irrelevant to the stopped policy. The manuscript supplies this representation argument.

Before stopping, earlier recommendations equal earlier actions and are recoverable by perfect recall. `FE244.Tree.Policy` can therefore condition on the information set and current recommendation. `FE244.Tree.projectPlan` takes the selected continuation’s action immediately and retains the continuation thereafter. The deviation payoff uses chance weights on the resulting counterfactual path. Fixing the receiver’s private random tape gives a mixture of deterministic rules, so randomization cannot increase `FE244.Tree.D`. Obedience is included. `FE244.Tree.persuasive_iff_single` equates the persuasion constraints for designated-history and full stopping rules. The numerical maxima can differ, and the bound for full stopping also controls the restricted gap.

`FE244.Tree.benchmark_spec` attains the exact persuasive sender optimum at the true law. Feasibility follows by maximizing receiver payoff over pure plans, a set closed under projection. In `FE244.resolution`, for each recalled tree, $2/3<\alpha\leq1$, positive integer $T$, and $0<\delta<1$, the learner is chosen before the law. For each law there is one event of mass at least $1-\delta$ on which both sums satisfy their bounds. The learner takes the horizon and confidence level as inputs. Each scheme depends only on preceding terminal labels. The trace weights multiply normalized conditional terminal probabilities, with a fresh chance realization and a private plan draw each round.

## Confidence and rates

The conditional probability of a leaf is its chance-path product times its predictable exposure. `FE244.TerminalConfidence.tilt_step` controls the exponential of the signed count residual minus the squared tilt times accumulated exposure. With $m$ leaves, the two signs, $T+1$ tilt magnitudes and $T+1$ prefix lengths cost at most $2m(T+1)^2e^{-L}$, where

$$
L=\log\!\left(\frac{2(m+1)(T+1)^2}{\delta}\right).
$$

`FE244.TerminalConfidence.envelope` uses the ceiling of accumulated exposure $a$ to give the raw radius $2(L+1)\sqrt{1+a}$. `FE244.Tree.confidence` falls back to the full law space if the raw set is empty. On the good event the true law belongs to every raw set, and `FE244.Tree.raw_gap` gives the coordinate width $5(L+1)/\sqrt{1+a}$. This includes zero exposure, zero chance weights, and point masses.

`FE244.Tree.round_bounds` charges at most the played width $w$ to the sender on an optimistic round and at most $\varepsilon+w$ to the receiver. On exploration, the sender gap is at most one, composition bounds the receiver gap by $w$, and the exploration test forces $\varepsilon<2w$ on the scheme actually played. `FE244.Tree.width_selected` bounds total width on $s$ selected rounds by $K\sqrt{s}$, with $K=15(L+1)m$. Thus the exploration count is at most $4K^2/\varepsilon^2$. Taking $\varepsilon=T^{-\alpha/2}$ gives the stated powers with common prefactor $1000(m+1)^2(1+L)^2$. At $\alpha=1$, the receiver power is $1/2$. Both bounds use the same confidence event.

## Editorial findings and disposition

The manuscript follows the formal confidence and projection arguments. The one-pager should say “laws in the confidence set” and specify that the width-only receiver bound applies on exploration rounds. The catalog’s “best alternative” should identify the maximizing plausible-law policy and its threshold. The exercise and key correctly distinguish a merged-label count from a leaf count. Two chance leaves sharing one label can produce exactly the same feedback under opposite point masses, yet have different leaf probabilities. This defeats the leafwise inference and establishes no impossibility result.

The supplied accounts credit Bernasconi and coauthors with the original question, lower frontier and matching range through two thirds, and Bacchiocchi and coauthors with the exponent pair under stagewise incentives. Those comparisons support no priority certification here. The checker receipt addresses derivability. The explicit representation arguments and the changed-action test support the model correspondence and acceptance. Verification of the literature comparison and the publication decision remain human judgments.
