# FE-191 · The value of commitment in the joint large-game limit

December 2026

**Question attribution.** Emir Kamenica and Xiao Lin (2026), [*Commitment and Randomization in Communication*, p. 16](https://papers.xiao-lin.com/Commitment_and_Randomization_in_Communication.pdf#page=16). This note reconstructs the mathematical argument in the supplied Lean development, under the specified scope of the working question.

## 1. The question and the result

Consider a sender who privately observes a payoff-relevant state and communicates with a receiver who subsequently chooses an action. How likely is it that the sender benefits from the ability to commit in advance to an information policy?

The question becomes particularly interesting when both the state space and the action space are large. A larger action space offers more opportunities to influence the receiver. A larger state space creates more opportunities to pool information, but also more incentive constraints that an informed sender must satisfy without commitment. The relative importance of these forces might appear to depend on the respective growth rates of the two dimensions.

Under the independent uniform payoff specification considered here, the answer admits an unrestricted joint limit.

Let $I$ be a finite, nonempty set of states and $A$ a finite, nonempty set of receiver actions. Write

$$
n=|I|,\qquad m=|A|.
$$

Fix a full-support prior $p\in\Delta^\circ(I)$. Let $V_P$ denote the sender's optimal expected payoff under Bayesian persuasion and $V_{CT}$ the highest expected sender payoff attainable in a cheap-talk equilibrium.

**Theorem.** Suppose all entries of both players' payoff arrays are drawn independently from the uniform distribution on $[0,1]$. Then

$$
\boxed{
\lim_{\substack{n\to\infty\\m\to\infty}}
\inf_{p\in\Delta^\circ(I)}
\Pr(V_P>V_{CT})=1.
}
$$

More precisely, for every $\varepsilon>0$, there exists an integer $N$ such that whenever $n,m\ge N$, every full-support prior satisfies

$$
\Pr(V_P>V_{CT})>1-\varepsilon.
$$

The threshold is independent of the prior. There is no lower bound on individual state probabilities and no restriction on the relative growth of $n$ and $m$.

The central quantitative result is the following finite-game inequality. For every integer $r$ satisfying $1\le r\le n$,

$$
\boxed{
\Pr(V_P=V_{CT})
\le \frac{r^2}{m}+\frac{e^2}{r}.
}
\tag{1}
$$

The freedom to choose the number $r$ of states examined in the proof is what makes the unrestricted joint limit possible.

*Lean declarations.* `equality_finite_bound`, `uniform_equality_small`, `uniform_gain_close`, `joint_limit`, `resolution`.

## 2. Economic primitives and the two communication regimes

The sender and receiver have von Neumann–Morgenstern utility arrays

$$
S,R:I\times A\longrightarrow[0,1].
$$

Both arrays and the prior are common knowledge. Nature draws a state $i$ according to $p$, and the sender privately observes it. The receiver ultimately chooses an action $a$. Communication is public and costless.

The probability measure over games is product Lebesgue measure on

$$
[0,1]^{I\times A}\times[0,1]^{I\times A}.
$$

Thus the two players' preferences are independent, as are all payoff coordinates within each player's array. This measure has total mass one.

*Lean declarations.* `Table`, `FullPrior`, `Game`, `gameCube`, `draw`, `volume_pi_rows`, `volume_table_prod`, `draw_probability`.

### 2.1. Commitment

Under commitment, the sender chooses a conditional distribution of public signals before learning the state. After receiving a signal, the receiver maximizes posterior expected utility. The sender's optimization permits selection among receiver best responses.

A convenient representation uses joint probabilities of states and recommended actions. Let

$$
x_{ai}=\Pr(a,i).
$$

For any vector $q$ of nonnegative state masses, define the unnormalized receiver score

$$
R(a;q)=\sum_{i\in I}q_iR_{ia}.
$$

When $q$ has positive total mass, maximizing this score is equivalent to maximizing expected utility at the normalized posterior.

The persuasion problem is the linear program

$$
\begin{aligned}
V_P=\max_x\quad&
\sum_{a\in A}\sum_{i\in I}x_{ai}S_{ia}\\
\text{subject to}\quad&
x_{ai}\ge0,\\
&\sum_{a\in A}x_{ai}=p_i
&&\forall i,\\
&\sum_{i\in I}x_{ai}(R_{ia}-R_{ib})\ge0
&&\forall a,b.
\end{aligned}
\tag{2}
$$

The marginal constraints express Bayes plausibility. The final inequalities express receiver obedience.

To establish the economic equivalence, consider an arbitrary finite signaling scheme. Write $z_{ji}$ for the joint probability of message $j$ and state $i$, and $y_j(a)$ for the receiver's probability of choosing $a$ following $j$. Its induced distribution is

$$
x_{ai}=\sum_j y_j(a)z_{ji}.
$$

Every action assigned positive probability at a message must be a receiver best response there. Multiplying the corresponding obedience inequalities by $y_j(a)$ and summing over messages establishes the obedience constraints in (2). The induced distribution preserves sender utility.

Conversely, every feasible $x$ can be implemented by recommending action $a$ in state $i$ with probability $x_{ai}/p_i$. Full support makes these conditional probabilities well defined. Obedience ensures that following a recommendation is optimal whenever it occurs.

The same reduction covers measurable signal spaces. If $\mu$ is the marginal signal law, $q_i(w)$ the posterior probability of state $i$, and $y_a(w)$ the receiver's response probability, define

$$
x_{ai}=\int y_a(w)q_i(w)\,d\mu(w).
$$

Bayes' rule yields the prescribed marginal, and integrating posterior obedience yields feasibility. The objective again equals the original expected sender payoff.

*Lean declarations.* `score`, `Best`, `best_posterior_iff`, `Feasible`, `Signal.implementation`, `Signal.feasible`, `payoff_induced`, `Feasible.direct`, `Experiment.feasible`, `Experiment.le_value`.

### 2.2. Cheap talk

Without commitment, the sender chooses a message after observing the state. The receiver forms beliefs and optimizes following the message.

In the finite representation, define the sender's utility from a response lottery $y$ in state $i$ by

$$
U_i(y)=\sum_a y(a)S_{ia}.
$$

A cheap-talk equilibrium satisfies receiver rationality and the sender incentive constraints

$$
z_{ji}>0
\quad\Longrightarrow\quad
U_i(y_j)\ge U_i(y_k)
\qquad\forall k.
\tag{3}
$$

Every sender type can deviate to every message. Both players may mix, and the comparison maximizes over equilibrium selection, including receiver tie-breaking.

The additional constraints immediately imply weak dominance,

$$
V_{CT}\le V_P,
\tag{4}
$$

because a committed sender can reproduce the outcome of any cheap-talk equilibrium.

Several existence issues matter for the subsequent argument. In particular, equality of two suprema would be insufficient if no cheap-talk equilibrium attained its supremum.

The development establishes attainment through a finite compression argument. Associate with each occupied message the pair consisting of its posterior support and the support of the receiver's response lottery. There are at most $2^{n+m}$ such pairs.

Messages sharing a pair can be pooled. Choose one representative response lottery for each occupied class. Every action in its support was optimal throughout that class, so linearity preserves receiver optimality at the pooled posterior. Every active sender type was indifferent among the original messages in the class by (3). Using the representative response therefore preserves its payoff and introduces no profitable deviation.

This argument extends to potentially atomless communication. Let $u_i$ denote type $i$'s interim equilibrium payoff. The deviation constraints imply

$$
q_i(w)\bigl[u_i-U_i(y(w))\bigr]\ge0.
$$

Bayes' rule and the definition of $u_i$ imply that this expression integrates to zero. Consequently, almost everywhere,

$$
q_i(w)>0\quad\Longrightarrow\quad U_i(y(w))=u_i.
$$

Selecting representatives from this full-measure set gives the same compression.

Unused finite messages can receive a copy of an occupied message's response and posterior. This supplies sequentially rational off-path behavior without changing the outcome or introducing new deviations.

The resulting finite optimization problems have closed, bounded feasible sets. For example, an incentive constraint of the form $z_{ji}>0\Rightarrow U_i(y_j)\ge U_i(y_k)$ defines a closed set because it is equivalent, on the nonnegative domain, to the union of $z_{ji}=0$ and the weak utility inequality. Babbling provides a feasible equilibrium, and a constant recommendation of a prior-best receiver action provides a feasible persuasion scheme.

Continuity of expected payoffs and compactness now establish both maxima. The auxiliary zero sender payoff table used in completing a commitment scheme merely allows reuse of the off-path construction. The original sender payoff is preserved.

The development also establishes measurability of both value functions by projecting closed feasibility and payoff relations with witnesses in fixed compact sets. Hence the strict-improvement and equality events are measurable. By (4), they are complements.

*Lean declarations.* `CheapTalk`, `Beliefs`, `CheapTalk.with_beliefs_preserving`, `CheapTalk.compress`, `MessageEquilibrium.active`, `MessageEquilibrium.compress`, `FullPrior.babble`, `compact_feasible`, `compact_talk`, `commitment_maximum`, `equilibrium_maximum`, `weak_dominance`, `strictImprovement_eq`, `measurable_strictImprovement`.

## 3. The main idea

The proof studies the exceptional event on which commitment has zero value.

Suppose a cheap-talk equilibrium achieves the persuasion optimum. Generically, this requires a remarkably restrictive allocation of actions across states.

First, the equilibrium must induce a deterministic action in every state. Second, every sender type must obtain its favorite action among the actions used anywhere in the equilibrium. Third, each group of states assigned the same action must make that action strictly optimal for the receiver. Finally, in each individual state, the sender must weakly prefer its assigned action to the receiver's favorite action under complete information.

The last restriction is especially useful. An action absent from the equilibrium may nevertheless become available under commitment through a small disclosure of information.

The probability argument counts assignments satisfying all these requirements. Small menus face many additional comparisons against omitted receiver favorites. Large menus require many separate receiver obedience conditions. Together these restrictions make equality increasingly unlikely.

## 4. Genericity and the structure of equality

### 4.1. Three almost-sure properties

Fix the prior before drawing utilities. The following properties hold outside a null set.

1. Each sender row has distinct entries.
2. For every nonempty $E\subseteq I$, the receiver scores
   $$
   \sum_{i\in E}p_iR_{ia},\qquad a\in A,
   $$
   are pairwise distinct.
3. The optimal joint distribution in (2) is unique.

The first two properties follow from finite unions of hyperplane-null events. For the second property, varying a single payoff $R_{ia}$ with $i\in E$ changes the relevant score difference with nonzero coefficient $p_i$.

The third property deserves a proof. Fix the receiver table and vary one sender coordinate $S_{ia}$ by an additive amount $t$. The feasible set in (2) remains unchanged. Write the perturbed objective as

$$
L_t(x)=L_0(x)+t x_{ai}.
$$

If $u$ is optimal at $s$ and $v$ is optimal at $t>s$, optimality gives

$$
L_s(u)\ge L_s(v),\qquad L_t(v)\ge L_t(u).
$$

Adding yields

$$
(t-s)(v_{ai}-u_{ai})\ge0.
$$

Thus every optimizer at the higher parameter has a weakly larger coordinate than every optimizer at the lower parameter.

Fix rationals $\ell<h$. Consider parameters at which there exist two optimizers, one with coordinate at most $\ell$ and another with coordinate at least $h$. The monotonicity just proved implies that at most one parameter on the coordinate line can have this property.

The associated event is measurable by compact projection. Fubini's theorem therefore makes it null in the full payoff space. Taking the countable union over rational gaps and the finite union over coordinates proves uniqueness, since any two distinct optimal arrays differ in some coordinate and admit a rational gap between their values.

This establishes uniqueness of the induced state-action distribution. Different signal descriptions can still implement that distribution.

*Lean declarations.* `ae_sender_injective`, `SubsetRegular`, `ae_subsetRegular`, `optimal_coordinate_monotone`, `optimumGap_subsingleton`, `measurable_optimumGap`, `null_vary_sender`, `ae_uniqueOpt`.

### 4.2. Purity and the equilibrium menu

Work on the generic event and suppose $V_P=V_{CT}$. Select an attaining cheap-talk equilibrium. Its induced distribution is persuasion-optimal.

Consider an occupied message with a mixed receiver response. Among the actions in its support, choose one maximizing the sender's conditional expected payoff. Replacing the lottery at that message by this pure action preserves receiver rationality and weakly increases sender utility.

This replacement is feasible under commitment. Persuasion optimality makes the replacement optimal as well. Uniqueness then requires the entire induced distribution to remain unchanged. Since the message has positive mass, changing a genuinely mixed response to a pure action would change that distribution. Hence every occupied response is pure.

Let $C\subseteq A$ denote the nonempty set of actions used on path. A sender in any state can imitate a message producing any action in $C$. The incentive constraints and strict sender rankings imply that each state induces its unique favorite action in $C$.

There is therefore a surjective assignment $g:I\to C$ satisfying

$$
g(i)=\arg\max_{a\in C}S_{ia},
\qquad
x_{ai}=p_i\mathbf 1\{g(i)=a\}.
\tag{5}
$$

For each $a\in C$, let $E_a=\{i:g(i)=a\}$. Receiver obedience and genericity on prior restrictions imply

$$
\sum_{i\in E_a}p_iR_{ia}>
\sum_{i\in E_a}p_iR_{ib}
\qquad\forall b\ne a.
\tag{6}
$$

The strictness follows because each $E_a$ is a nonempty subset of states.

*Lean declarations.* `Signal.better_pure`, `Signal.pure_of_optimal`, `Signal.pure_message`, `CheapTalk.pooling`, `Favored`, `SubsetRegular.strict_pool`, `GroupBest`.

### 4.3. The small-disclosure restriction

Let $B_i$ be a receiver-favorite action in state $i$,

$$
B_i\in\arg\max_{b\in A}R_{ib}.
$$

We claim that equality requires

$$
S_{i,g(i)}\ge S_{i,B_i}
\qquad\forall i.
\tag{7}
$$

Fix a state $i$ assigned to $a=g(i)$. Remove a small mass $d>0$ of this state from recommendation $a$ and add it to recommendation $B_i$.

Choose $d\le p_i$. The original recommendation $a$ satisfies finitely many strict obedience inequalities by (6). Continuity ensures that a sufficiently small positive removal preserves all of them.

At the destination recommendation, the added mass contributes

$$
d(R_{i,B_i}-R_{ib})\ge0
$$

to its obedience inequality against every alternative $b$. This remains valid if the destination recommendation was previously unused. All other recommendations are unchanged, and the state marginal is preserved.

The change in sender payoff is exactly

$$
d\bigl(S_{i,B_i}-S_{i,g(i)}\bigr).
$$

Persuasion optimality rules out a positive change, proving (7).

This is where commitment has economic force. The sender can arrange a small probability of information disclosure ex ante even when the corresponding message would attract deviations from other types under cheap talk.

Call a menu $C$ a **candidate** if some assignment satisfies (5), (6), and (7). These are necessary conditions for equality. Their sufficiency is unnecessary for the proof.

*Lean declarations.* `StrictBest.removal`, `transferMass`, `Feasible.transfer`, `payoff_transfer`, `Optimal.no_better_revelation`, `NoDisclosureGain`, `Candidate`, `equal_values_require_candidate`, `ae_equal_requires_candidate`.

## 5. Bounding the probability of a candidate

### 5.1. Testing a subset of states

Fix a nonempty set $J\subseteq I$ of $r$ states. Let $D$ be the event that the receiver favorites in these states are all distinct.

Each receiver favorite is uniformly distributed on $A$, and different receiver rows are independent. For two distinct states, the probability of a common favorite is $1/m$. A union bound over ordered pairs gives

$$
\Pr(D^c)\le\frac{r^2}{m}.
\tag{8}
$$

Let $F_C$ be the event that $C$ is a candidate. The necessary-condition argument implies

$$
\Pr(V_P=V_{CT})
\le
\Pr(D^c)+
\sum_{\varnothing\ne C\subseteq A}\Pr(D\cap F_C).
\tag{9}
$$

The collision probability is charged once, before summing over menus.

*Lean declarations.* `distinctTest`, `jointWin_le`, `collision_real`, `equality_le_tested_union`.

### 5.2. Sender restrictions conditional on receiver utilities

Fix a menu $C$ of size $k\ge1$ and an assignment $g:I\to C$. Hold the entire receiver table fixed.

Conditions (5) and (7) jointly require $g(i)$ to maximize sender utility over

$$
C\cup\{B_i\}.
$$

By symmetry of independent continuous sender payoffs, the probability of this restriction in row $i$ is

$$
\begin{cases}
1/k,&B_i\in C,\\[2mm]
1/(k+1),&B_i\notin C.
\end{cases}
$$

On $D$, at most $k$ of the $r$ tested receiver favorites belong to $C$. Consequently at least $(r-k)_+=\max\{r-k,0\}$ states have an omitted favorite.

Independence across sender rows bounds the conditional probability of all sender restrictions for this assignment by

$$
k^{-n}
\left(\frac{k}{k+1}\right)^{(r-k)_+}.
\tag{10}
$$

The factor $k^{-n}$ reflects the requirement that each prescribed action win its sender row within the menu. Each omitted receiver favorite imposes a further comparison.

*Lean declarations.* `winBox`, `volume_winBox`, `candidate_slice_bound`, `distinctTest_misses`, `row_win_product_le`, `tested_slice_le`.

### 5.3. Receiver group obedience

For the fixed assignment, let $G_g$ denote the event that every group is nonempty and satisfies (6). Then

$$
\Pr_R(G_g)\le m^{-k}.
\tag{11}
$$

To see this, independently permute the receiver action labels within each of the disjoint state groups $E_a$. Such transformations preserve the receiver payoff distribution, regardless of the prior weights within a group.

There are $m^k$ possible prescriptions of a winning action for each of the $k$ groups. Symmetry gives all corresponding strict-winner events equal probability. They are mutually disjoint because a group cannot have two distinct strict winners. Their total probability is at most one. If a group is empty, $G_g$ is impossible.

The probability bound follows.

An important dependence issue arises here. The receiver favorites $B_i$ and the group obedience event $G_g$ are determined by the same receiver table. They generally need not be independent.

The preceding calculation avoids that difficulty by establishing (10) conditional on the entire receiver table. For every receiver realization, the relevant sender probability is bounded above by

$$
\mathbf 1_{G_g}\,
k^{-n}
\left(\frac{k}{k+1}\right)^{(r-k)_+},
$$

with zero left-hand side whenever $D$ fails. Integrating this pointwise inequality and applying (11) is valid without any independence assertion about the receiver events.

Finally, there are $k^n$ possible assignments into $C$, including nonsurjective assignments that contribute nothing. A union bound cancels the factor $k^{-n}$, giving

$$
\boxed{
\Pr(D\cap F_C)
\le m^{-k}
\left(\frac{k}{k+1}\right)^{(r-k)_+}.
}
\tag{12}
$$

*Lean declarations.* `groupRelabel`, `preserve_groupRelabel`, `group_volume_bound`, `draw_by_receiver`, `lintegral_finite_indicators`, `tested_candidate_scaled`.

## 6. Summing over menus and taking the joint limit

Set $q=k/(k+1)$. For every integer $d\ge0$,

$$
(k+d)q^d\le k.
\tag{13}
$$

The claim holds with equality for $d=0$. If it holds at $d$, then

$$
\begin{aligned}
(k+d+1)q^{d+1}
&=\bigl((k+d)q^d+q^d\bigr)q\\
&\le(k+1)q=k.
\end{aligned}
$$

Since $r\le k+(r-k)_+$, equation (13) implies

$$
r q^{(r-k)_+}\le k\le2^k.
$$

Multiplying (12) by $r$ therefore yields

$$
r\Pr(D\cap F_C)\le\left(\frac2m\right)^k.
$$

Summing over all nonempty menus and enlarging the sum to include the empty set gives

$$
\begin{aligned}
r\sum_{\varnothing\ne C\subseteq A}\Pr(D\cap F_C)
&\le\sum_{C\subseteq A}\left(\frac2m\right)^{|C|}\\
&=\left(1+\frac2m\right)^m\\
&\le e^2.
\end{aligned}
$$

Combining this inequality with (8) and (9) establishes the finite bound

$$
\Pr(V_P=V_{CT})
\le\frac{r^2}{m}+\frac{e^2}{r}.
$$

To finish, fix $\varepsilon>0$. Choose an integer $r$ large enough that $e^2/r<\varepsilon/2$. Then choose an integer $M$ satisfying

$$
M>\frac{2r^2}{\varepsilon}.
$$

Whenever $n,m\ge N=\max\{r,M\}$, one can select $r$ test states and apply the bound to obtain

$$
\Pr(V_P=V_{CT})<\varepsilon.
$$

Weak dominance and complementarity establish the desired strict-improvement probability.

Every bound is independent of the prior. Consequently, along arbitrary sequences of growing finite state and action spaces and arbitrary sequences of full-support priors $p_t$,

$$
\sup_{p\in\Delta^\circ(I_t)}
\Pr(V_P=V_{CT})\longrightarrow0
$$

and

$$
\Pr_{p_t}(V_P>V_{CT})\longrightarrow1.
$$

No independence across successive games is required.

*Lean declarations.* `survival_linear`, `card_le_two_pow`, `tested_candidate_real`, `menu_sum_le`, `equality_finite_bound`, `gain_error`, `worstEquality_close`, `joint_limit`, `resolution`.

## 7. An illustrative two-state game

Consider states $H,L$ with probabilities $1/3,2/3$. The receiver chooses between approval and rejection. Utilities are given below, with the sender's payoff listed first.

| State | Approve | Reject |
|---|---:|---:|
| $H$ | $(1,1)$ | $(0,0)$ |
| $L$ | $(1,0)$ | $(0,1)$ |

The receiver approves whenever the posterior probability of $H$ is at least $1/2$, allowing favorable tie-breaking. Both sender types strictly prefer approval.

In cheap talk, every occupied message must induce the same probability of approval. Otherwise both types would prefer whichever message induced the higher probability. If this common probability were positive, every occupied posterior would assign probability at least $1/2$ to $H$, contradicting Bayes plausibility because the prior is $1/3$. Hence

$$
V_{CT}=0.
$$

Under commitment, recommend approval with probability one in $H$ and probability $1/2$ in $L$. The approval recommendation has posterior probability $1/2$ of $H$ and occurs with probability $2/3$. The rejection recommendation reveals $L$.

This policy is optimal. Every approval requires at least as much probability mass from $H$ as from $L$, and the total available mass of $H$ is $1/3$. Therefore

$$
V_P=\frac23.
$$

The example illustrates the small-disclosure argument. Starting from pooling on rejection, the sender can profitably disclose a small amount of state $H$. It also illustrates why receiver ties matter. The optimal committed policy deliberately creates a posterior at which the receiver is indifferent.

This is an analytical example. The large-game result follows from the probability proof above and uses no simulation.

## 8. Scope and limitations

**Timing of the prior.** The prior is fixed before the payoff draw. Uniformity concerns the supremum of equality probabilities over priors. Allowing an observer to choose a prior after seeing the realized payoff arrays would place an existential prior quantifier inside the probability event. The proof does not establish that stronger statement.

**Communication capacity.** Public communication is unrestricted. The finite support-based compression is an endogenous representation result. An exogenous capacity constraint could change the attainable sets and would require separate analysis.

**Payoff distribution.** The proof uses continuity, coordinate independence, and permutation symmetry under the specified product-uniform law. Correlated preferences or asymmetric action distributions may invalidate the probability calculations.

**Magnitude of the gain.** The theorem concerns strict positivity. It supplies no positive asymptotic lower bound on $V_P-V_{CT}$. In particular, highly concentrated full-support priors can make the economic importance of improvements in unlikely states very small.

**Attribution and verification**

[Kamenica and Lin, Theorem 3 and p. 16](https://papers.xiao-lin.com/Commitment_and_Randomization_in_Communication.pdf#page=16) pose the joint-limit question. Their work develops the revelation and group-obedience arguments. The present result concerns the probability of a strict gain, with no lower bound on its size. No claim of priority.

Harbor compiled the final proof and verified `resolution` offline with only `propext`, `Classical.choice` and `Quot.sound`. Human review and independent Comparator verification are pending.
