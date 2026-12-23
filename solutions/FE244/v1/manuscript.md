# Simultaneous sender and receiver regret under terminal feedback

FE244 · v1 · Human technical review pending

## Abstract

For every fixed $2/3<\alpha\leq 1$, a learner observing only reached terminal labels can guarantee sender regret of order $T^\alpha$ and receiver regret of order $T^{1-\alpha/2}$, up to logarithmic and fixed-tree factors, on one event of probability at least $1-\delta$. The sender benchmark is the exact optimum among schemes persuasive under the true law. The receiver can choose when to stop taking advice and how to continue without it. The learner computes an optimistic persuasive scheme and, when a plausible stopping policy yields enough improvement, recommends the actions that policy would take. Perfect recall allows any further deviation from those recommendations to be represented by one stopping policy against the original scheme. The terminal probabilities of the scheme actually played then control both regret sums.

## Prior work

Martino Bernasconi, Matteo Castiglioni, Alberto Marchesi, Nicola Gatti and Francesco Trovò formulate sequential information design in §§2–5 of *Sequential Information Design*. Their bandit upper and lower bounds match through sender exponent $2/3$. The discussion after Theorem 6 asks whether the receiver cost of exploration can be reduced to the square root of the number of exploration rounds. [Theorems 5–6 and the conference discussion, PDF p. 10](https://proceedings.neurips.cc/paper_files/paper/2022/file/6604fbf7548524576c9ee2e30b0d5122-Paper-Conference.pdf#page=10) · [§7 after Theorem 6, arXiv PDF p. 9](https://arxiv.org/pdf/2209.03927#page=9)

Francesco Bacchiocchi, Francesco Emanuele Stradi, Matteo Castiglioni, Alberto Marchesi and Nicola Gatti obtain the exponent pair with high probability in *Markov Persuasion Processes*, where the violation measures the gain of a new receiver at one stage. In the present tree, a single receiver can gain from abandoning advice even when both available actions give zero at the current stage. For example, the actions can lead to forced later payoffs of zero and one. Recommending the first then permits a unit gain from stopping. Bernasconi’s dissertation treats farsighted incentives under bandit feedback at the two-thirds balance. The worked example in the We-Solve record has one decision per episode, so it contains no later stopping decision. [Markov Persuasion Processes, §5.3 and Theorems 4–6](https://papers.neurips.cc/paper_files/paper/2025/file/65798a76cc176c29b6bfefe84b0a03ff-Paper-Conference.pdf#page=9) · [Bernasconi’s dissertation, §5 and Theorem 5.6](https://tesidottorato.depositolegale.it/bitstream/20.500.14242/205968/1/thesis.pdf#page=142) · [Econ-655, attempt 1](https://we-solve.github.io/contributions/markov-persuasion-regret-violation-tradeoffs-resolved-gap/attempt-1/r1/)

## Tree, schemes and stopping policies

Fix a finite rooted tree with chance nodes, receiver decision nodes and a nonempty set $Z$ of distinct terminal labels. The known payoffs are $f(z),u(z)\in[0,1]$ for the sender and receiver. Each chance node has finitely many possible children. The law space $\mathcal P$ is the product of the probability simplices over those children, with the empty product a singleton. For $q\in\mathcal P$, write $\omega_q(z)$ for the product of chance probabilities on the path to $z$. This product is one on a path with no chance edges.

Receiver nodes are partitioned into information sets $I$ with common nonempty finite action sets $A(I)$. Perfect recall means that the sequence of preceding receiver information sets and actions is the same at every node in $I$. Denote that sequence by $H(I)$. It records the receiver’s own private history. An information set cannot occur twice on a path, because its two visits would have preceding sequences of different lengths. The sender sees the actual node and thus can distinguish nodes within a receiver information set.

A pure recommendation plan $s$ assigns an available action to every receiver node. A scheme $b$ is a probability distribution over the finite set of such plans. The sender draws the plan privately and recommends its action at each visited node. This form also represents a direct recommender with private randomization and memory. Fix its random tape, sampling the tape independently of chance and using the observed history to generate any history-dependent random choices. For each receiver node, replay its unique path using that tape. If previous recommendations agree with the path’s actions, use the recommendation generated at that node. If there is an earlier disagreement, fill in the node arbitrarily. Along any play that obeys until its first stop, the compiled plan agrees with the original recommender through the recommendation at the stop. Thereafter the receiver’s continuation ignores advice. Thus the distribution of compiled plans preserves obedience payoffs and every stopping payoff under each law, including laws for which some paths have probability zero.

Define the exposure $x_b(z)$ as the probability, over the plan draw alone, that the plan agrees with every receiver edge of the path to $z$. Then $0\leq x_b(z)\leq 1$ and the obedience probability of $z$ under law $q$ is $\omega_q(z)x_b(z)$. For a pure plan these probabilities sum to one by induction on the tree. A chance vertex averages over its children and a receiver vertex selects one child. Averaging over plans gives normalization for every scheme. For a terminal payoff $g$, set
$$
V_g(b,q)=\sum_{z\in Z}\omega_q(z)x_b(z)g(z).
$$
Write $F=V_f$ and $U=V_u$.

Before a stop, past recommendations equal past actions, so at information set $I$ the receiver’s observable recommendation history is determined by $(I,r)$, where $r$ is the current recommendation. A deterministic policy $\pi$ assigns to each pair either continued obedience or a stop with a deterministic continuation $c$. At a stop, the receiver uses $c(I)$ immediately and uses $c(J)$ at every later information set $J$. A continuation can be written as an action assignment to all information sets, completing it arbitrarily away from its relevant histories. A stop before seeing the current recommendation can be implemented by choosing the same continuation for every current recommendation. Ignoring advice from the outset is the corresponding rule at every initial information set. A randomized policy gives a mixture of deterministic policies after fixing the receiver’s private random tape. Perfect recall and memory of the stop give the information needed for each deterministic continuation. Taking a maximum over deterministic policies therefore covers randomized comparisons.

### Projection and composition

For a pure plan $s$, form a new pure plan $P_\pi s$ by running $\pi$ on the original recommendations along each branch. While $\pi$ continues, recommend the original action. At its first stop, recommend the continuation action immediately and store that continuation throughout the subtree. This defines the transformed plan recursively on every child. Write $P_\pi b$ for the distribution of $P_\pi s$ when $s$ is drawn from $b$. Under obedience to $P_\pi b$, the action at every visited node matches the action of the receiver using $\pi$ against $b$, with the same chance probabilities. Consequently the expected payoff of that deviation is
$$
V_\pi^{\mathrm{dev}}(b,q)=U(P_\pi b,q).
$$
In particular, this computes the counterfactual payoff using the chance edges along the deviating continuation. Let $D(b,q)=\max_\pi V_\pi^{\mathrm{dev}}(b,q)$. The maximum is attained over a finite set, and obedience gives $U(b,q)\leq D(b,q)$.

For any two policies $\pi,\tau$, there is a policy $\kappa$ such that
$$
P_\tau(P_\pi s)=P_\kappa s
$$
for every pure plan $s$. Construct $\kappa$ at a pair $(I,r)$ as follows. If $\pi$ continues there, use the response of $\tau$ to $(I,r)$. If $\pi$ stops there with continuation $c$, stop with a combined continuation $\widehat c$. To define $\widehat c(J)$, drop the first $|H(I)|$ entries of $H(J)$. Replay the remaining information sets in order, feeding $\tau$ the synthetic recommendation $c(K)$ at each replayed set $K$. Then feed it $c(J)$ at the current set $J$. Keep the first continuation selected by $\tau$, if any. The output at $J$ is its action under that continuation if one has been selected, and $c(J)$ otherwise. At $J=I$ the replay has an empty past, so this rule tests $\tau$ on $c(I)$ at once.

To verify the identity, trace the transformations along any branch. Before either rule stops, the first projection issues the original recommendations and the second rule evaluates those recommendations. If $\tau$ stops while $\pi$ continues, both the double projection and $\kappa$ use the continuation of $\tau$ from that node onward. If $\pi$ stops while the second rule is still active, the first projection issues $c$ from the stop onward. At each later $J$, the suffix of $H(J)$ used above lists exactly the receiver information sets since that stop, starting with $I$. Hence the replay reconstructs the second rule’s state before $J$. Once that rule has stopped, its saved continuation controls the output even if it changed the action at the point of its stop. These checks apply at every node, including on branches the transformed plan would never visit under obedience. Averaging the plan identity gives, for every law $q$,
$$
V_\tau^{\mathrm{dev}}(P_\pi b,q)
  =V_\kappa^{\mathrm{dev}}(b,q),
\qquad
D(P_\pi b,q)\leq D(b,q).
$$

The maximum over stopping rules also covers a comparison restricted to one designated recommendation history. The two comparisons give the same definition of persuasion. To see this, for each pair $g=(I,r)$ let $\pi_g$ use the response of $\pi$ at $g$ alone and obey elsewhere. Call $g$ eligible if $\pi$ continues at every pair in $H(I)$. Along an obedient play, the pairs at which an eligible stop is triggered are mutually exclusive. A second such pair would have the first in its preceding sequence. Couple obedience and the deviations with a common plan and common chance draws at the tree nodes. The full policy first stops exactly on one of those eligible trigger events, and its play there agrees with $\pi_g$ through the continuation. The gain of $\pi_g$ is zero outside its trigger event. Thus the gain of $\pi$ is the sum, over eligible pairs, of $V_{\pi_g}^{\mathrm{dev}}(b,q)-U(b,q)$. If each single-history gain is nonpositive, every stopping policy has nonpositive gain. The converse follows by choosing a policy with just one possible stop. We use the full stopping maximum in the bounds below.

### Existence of the exact benchmark

A scheme is persuasive at $q$ when every deviation payoff is at most $U(b,q)$. For any fixed $q$, choose a pure plan maximizing the receiver’s obedience payoff among all pure plans. Each projected pure plan is in the same finite set, so no stopping policy improves upon that payoff. Hence the persuasive set is nonempty for every law.

The plan simplex and the law space are compact. The chance products and all obedience and deviation payoffs are continuous in $(b,q)$. Persuasiveness is a finite collection of closed payoff inequalities. It follows that for any nonempty compact $Q\subseteq\mathcal P$, the sender payoff attains its maximum over persuasive pairs with $q\in Q$. The same compactness and finiteness give a maximizing law and policy for the deviation payoff of any fixed scheme over $Q$. Taking $Q=\{p\}$ shows that
$$
F^*(p)=\max_{b:\ D(b,p)=U(b,p)} F(b,p)
$$
is attained. The plan representation and the single-history equivalence ensure this is the exact comparator in the question.

## The simultaneous guarantee

**Theorem.** Fix the tree and known payoffs, $2/3<\alpha\leq 1$, an integer $T\geq 1$, and $0<\delta<1$. Let $m=|Z|$ and set
$$
L=\log\!\left(\frac{2(m+1)(T+1)^2}{\delta}\right),
\qquad
C=1000(m+1)^2.
$$
There exists a learner depending on these inputs, chosen before the true law $p$, whose scheme $b_j$ in round $j$ depends only on preceding terminal labels. For every $p\in\mathcal P$, with fresh chance draws from $p$ and obedience during learning, both inequalities hold on one event of probability at least $1-\delta$ under that law.
$$
\begin{aligned}
R_S&=\sum_{j=1}^T [F^*(p)-F(b_j,p)]
      \leq C(1+L)^2 T^\alpha,\\
R_R&=\sum_{j=1}^T [D(b_j,p)-U(b_j,p)]
      \leq C(1+L)^2 T^{1-\alpha/2}.
\end{aligned}
$$

### The learner and its terminal law

Set $\varepsilon=T^{-\alpha/2}$. For a prefix $h$ of observed labels, let $n_h(z)$ be the number of occurrences of $z$, and let $a_h(z)$ be the sum of the exposures of $z$ in the schemes previously played along that prefix. Both are zero at the empty prefix. Define the raw set
$$
Q_h^0=\left\{q\in\mathcal P:
  |n_h(z)-\omega_q(z)a_h(z)|
  \leq 2(L+1)\sqrt{1+a_h(z)}
  \ \text{for every } z\in Z\right\}.
$$
Use $Q_h=Q_h^0$ when this set is nonempty and use $Q_h=\mathcal P$ otherwise. The raw set is closed in $\mathcal P$, so the set used for optimization is always nonempty and compact.

At $h$, choose a sender-maximizing persuasive pair $(b^o,q^o)$ over $Q_h$. Holding $b^o$ fixed, choose a pair $(\pi^w,q^w)$ maximizing $V_\pi^{\mathrm{dev}}(b^o,q)$ over policies and $q\in Q_h$. Write $M=V_{\pi^w}^{\mathrm{dev}}(b^o,q^w)$. If $M>U(b^o,q^o)+\varepsilon$, play $b=P_{\pi^w}b^o$ and call the round an exploration round. Otherwise play $b=b^o$. The compactness arguments give both choices at every history. Fix the choices in advance as functions of the history. The resulting exposure updates add $x_b(z)$ to $a_h(z)$ for every label and add one to the hit count of the observed label. The updates use the distribution $b$ the learner chose and the reached terminal label.

Let $h_{j-1}$ be the prefix before round $j$, and draw the plan for $b_j$ independently of the fresh chance realization. The conditional terminal law on that round is
$$
\Pr_p(Z_j=z\mid h_{j-1})=\omega_p(z)x_{b_j}(z).
$$
The probability of a full trace is the product of these conditional probabilities along its prefixes. This permits adaptive schemes and leaves off-path chance outcomes unobserved.

### One confidence event

Fix a label $z$ and write $\theta=\omega_p(z)$. For $|d|\leq 1$, define the score at prefix $h$ by
$$
S_h(d)=d\bigl(n_h(z)-\theta a_h(z)\bigr)-d^2a_h(z).
$$
At the next round, write $x$ for the exposure of $z$ and $Y$ for its hit indicator. Conditional on $h$, $Y$ has mean $\theta x$. For $|d|\leq 1$, the exponential series gives $e^d\leq 1+d+d^2$, since $\sum_{k\geq2}1/k!\leq1$. Using $0\leq\theta\leq1$ gives
$$
\begin{aligned}
\mathbb E[e^{dY}\mid h]
 &=1+\theta x(e^d-1)\\
 &\leq 1+(d\theta+d^2)x\\
 &\leq \exp\bigl((d\theta+d^2)x\bigr).
\end{aligned}
$$
The score increment is $dY-(d\theta+d^2)x$. Hence the conditional expected exponential of the new score is at most the old exponential. Its initial value is one, so at each fixed prefix length the probability that the score exceeds $L$ is at most $e^{-L}$ by Markov’s inequality.

Use both tilts $d=\pm 1/\sqrt{1+k}$ for every integer $0\leq k\leq T$. A union bound over these tilts, all labels and all $T+1$ prefix lengths gives an event on which every score is at most $L$. Its failure probability is at most
$$
2m(T+1)^2e^{-L}=\delta\,\frac{m}{m+1}\leq\delta.
$$
At any prefix on this event, choose $k=\lceil a_h(z)\rceil$. This is at most $T$ because each round adds at most one. The quadratic penalty for either sign is $a_h(z)/(1+k)\leq 1$. The two score bounds therefore yield
$$
\begin{aligned}
|n_h(z)-\theta a_h(z)|
 &\leq (L+1)\sqrt{1+k}\\
 &\leq 2(L+1)\sqrt{1+a_h(z)}.
\end{aligned}
$$
The final inequality uses $k\leq a_h(z)+1$. Thus the true law is in the raw set at every prefix on this event. All remaining estimates are pathwise on that same event.

### Payoff width and the two choices of scheme

At a good prefix, both $p$ and every $q\in Q_h$ satisfy the raw inequalities. For a label $z$ put $a=a_h(z)$ and $\Delta=|\omega_q(z)-\omega_p(z)|$. Subtracting the two residuals and applying the triangle inequality gives $\Delta a\leq 4(L+1)\sqrt{1+a}$. Also $\Delta\leq1$. Adding these two bounds and using $(L+1)\sqrt{1+a}\geq 1$ yields
$$
\Delta\leq \frac{5(L+1)}{\sqrt{1+a}}.
$$
For the scheme $b$ actually played at $h$ define
$$
w_h=5(L+1)\sum_{z\in Z}
           \frac{x_b(z)}{\sqrt{1+a_h(z)}}.
$$
Multiplication by $x_b(z)g(z)$ and summation show that $|V_g(b,q)-V_g(b,p)|\leq w_h$ for $g=f,u$. Comparing two plausible laws through $p$ gives a bound of $2w_h$ on their payoff difference for this same scheme.

When the learner plays $b=b^o$, the true-law benchmark pair is feasible in the optimistic maximization. Hence $F^*(p)\leq F(b^o,q^o)$ and the sender gap is at most $w_h$. Worst-case optimality gives $D(b^o,p)\leq M$. The test for playing $b^o$ gives $M\leq U(b^o,q^o)+\varepsilon$, so the receiver gap is at most $\varepsilon+w_h$.

On an exploration round, $b=P_{\pi^w}b^o$ and $U(b,q^w)=M$. The composition inequality gives
$$
D(b,p)\leq D(b^o,p)\leq M.
$$
The receiver gap is therefore at most $U(b,q^w)-U(b,p)\leq w_h$. The sender gap is at most one by the payoff range. Moreover, persuasion at $q^o$ gives $U(b,q^o)\leq U(b^o,q^o)$, while the exploration test gives $U(b,q^w)>U(b^o,q^o)+\varepsilon$. Thus
$$
\varepsilon<U(b,q^w)-U(b,q^o)\leq 2w_h.
$$
This last bound puts the disagreement that triggered exploration on the scheme generating the data that round.

### Accumulation on all rounds and on exploration rounds

Fix a realized trace, any subset of its rounds and a single label. At a selected round, let $a$ denote the total preceding exposure of that label, $b$ its preceding exposure on selected rounds, and $x$ its current exposure. Then $0\leq b\leq a$ and $0\leq x\leq1$. Rationalizing the square-root difference gives
$$
\frac{x}{\sqrt{1+a}}
 \leq 3\bigl(\sqrt{1+b+x}-\sqrt{1+b}\bigr).
$$
Indeed, the difference on the right before multiplication by three is $x/(\sqrt{1+b+x}+\sqrt{1+b})$. The first denominator term is at most $2\sqrt{1+a}$ and the second is at most $\sqrt{1+a}$. These differences telescope over the selected rounds because the selected exposure stays constant between them. If there are $s$ selected rounds with total exposure $B$, then $B\leq s$ and $\sqrt{1+B}-1\leq\sqrt B$. Summing over labels shows that the sum of widths on the selected rounds is at most $K\sqrt{s}$, where
$$
K=15(L+1)m.
$$
The bound is deterministic for each trace, so it applies to the subset selected by the learner’s exploration test.

Let $E$ be the number of exploration rounds. Summing the round bounds and applying the width estimate to all rounds and to exploration rounds gives
$$
R_S\leq E+K\sqrt T,\qquad
R_R\leq\varepsilon T+K\sqrt T,\qquad
\varepsilon E\leq 2K\sqrt E.
$$
If $E>0$, division by $\sqrt E$ gives $E\leq4K^2/\varepsilon^2$. The same bound holds at $E=0$. Now $\varepsilon^{-2}=T^\alpha$ and $\varepsilon T=T^{1-\alpha/2}$. Since $T\geq1$, $\alpha>2/3$ and $\alpha\leq1$, the $\sqrt T$ term is bounded by each requested power. For $X=(m+1)(L+1)\geq1$, we have $K\leq15X$, $4K^2+K\leq915X^2$ and $1+K\leq16X^2$. Both coefficients are at most $1000X^2$. This proves the inequalities on the single confidence event for each fixed $p$, with the same learner and constants for every law.

## Interpretation, boundary and limitations

A plausible receiver deviation identifies a continuation whose value is uncertain. Recommending that continuation generates information about its payoff, while the composition argument limits the gains available from departing from the new recommendations. The sender bears up to one unit of regret on each such exploration round. The receiver’s total cost is controlled by the width of the schemes actually played and by the tolerance used on other rounds. The timing and number of exploration rounds are determined by the observed labels and the optimization test.

The bounds include $\alpha=1$, where the permitted sender bound is linear in its power of $T$ and the receiver bound has square-root power. The added one in the exposure term keeps the width denominator at least one. The estimate requires no lower bound on any chance probability. Zero chance probabilities, point masses and zero exposures are therefore covered. With no receiver decisions the unique scheme gives zero regret to both parties. With a singleton chance-law space, the learner always selects an exact persuasive optimum and the strict exploration test never fires. The regrets are sums of expected payoff gaps under the true law. Data collection prescribes obedience, and the construction permits exact optimization over finite but potentially large plan and policy sets.

## Lean correspondence and correction history

`FE244.Tree.Recall`, `FE244.Tree.Plan` and `FE244.Tree.terminalProb` encode the information structure, pure recommendations and terminal law. `FE244.Tree.projectPlan_compose` gives the plan identity, `FE244.Tree.D_project_le` gives the resulting bound on deviations, and `FE244.Tree.persuasive_iff_single` connects the two persuasion tests. `FE244.Tree.benchmark_spec` identifies the exact comparator.

`FE244.Tree.raw` and `FE244.Tree.confidence` define the confidence sets. `FE244.TerminalConfidence.tilt_step`, `FE244.TerminalConfidence.local_mass` and `FE244.TerminalConfidence.envelope` give the one-step exponential bound, its probability estimate and the residual bound. `FE244.Tree.raw_gap`, `FE244.Tree.round_bounds` and `FE244.Tree.width_selected` supply the payoff and accumulation estimates. `FE244.resolution` states the simultaneous guarantee with the learner chosen before the law.

Initial version. [Prior work](review/prior.md)
