# Unanimity can be arbitrarily misleading in Bayesian social learning

*Research note · FE-178*

**Attribution.** The motivating question is attributed to Itai Arieli, Fedor Sandomirskiy and Rann Smorodinsky, *On social networks that support learning*, [talk, p. 105](https://fedors.info/papers/2020robustlearning/slides.pdf#page=105). The analysis below concerns the working formulation in `question.md`, lines 3–11, and reconstructs the proof supplied in `Solution.lean`. All declaration references and line numbers refer to that source unless otherwise indicated.

## 1. The question and its resolution

Suppose several rational agents independently receive informative private signals, observe some of their predecessors' decisions, and eventually agree. Must their unanimous decision provide at least as much evidence for the chosen state as one private signal?

The precise comparison concerns the posterior probability of red conditional on a predetermined group unanimously choosing red. The question asks whether this posterior must be at least the private signal accuracy $p$. It does not ask for a general Blackwell comparison between information experiments.

The answer is **no**. Indeed, the formal result establishes a considerably stronger failure. For every fixed imperfect signal accuracy $p\in(1/2,1)$, there is a sequence of finite networks and predetermined groups of voters such that, uniformly over Bayesian Nash equilibria,

$$
\Pr(\theta=R\mid \text{every voter chooses }R)\longrightarrow 0,
$$

while

$$
\max_{i\in U}\Pr(a_i\ne\theta)\longrightarrow 0.
$$

Every network in the sequence admits an equilibrium satisfying the required joint color symmetry. The selected voters are pairwise nonadjacent and occupy equivalent positions under graph automorphisms preserving their group.

Thus an observer can become almost certain that a unanimous recommendation is wrong, even while every individual making that recommendation becomes almost perfectly accurate ex ante.

The economic mechanism is dependence in the extreme tails of the action distribution. A rare common source of misinformation can coordinate mistakes across the entire group. Under ordinary favorable circumstances, many separate opportunities for local disagreement make complete agreement exceptionally unlikely. This comparison only requires a lower bound on the frequency of mistaken unanimity. It leaves open how much of that event is explained by the early hub.

The formal universal assertion is `SocialLearning.PilotClaim` (582–589). Its negation is `resolution` (11567–11575). The stronger asymptotic result is `Construction.sharp_family` (11547–11559).

## 2. Economic primitives and the Bayesian experiment

Let $G=(V,E)$ be a finite, commonly known, undirected graph without self-loops. Nature selects a state $\theta\in\{R,B\}$ with equal probabilities. Conditional on the state, agents receive independent binary signals satisfying

$$
\Pr(x_i=\theta\mid\theta)=p,\qquad
\Pr(x_i\ne\theta\mid\theta)=1-p,
$$

where $p\in(1/2,1]$.

Write $q=1-p$.

Agents arrive at independent uniform times on $[0,1]$, independently of the state and signals. Each acts once. Agent $i$ observes her own signal and the identities and actions of earlier neighbors. She receives no timestamps, arrival rank, or relative ordering of the observed decisions. Her payoff is one if her action matches the state and zero otherwise.

The information restriction matters. Although agents cannot observe time directly, they can infer something about their arrival position from which neighbors have already acted.

### The finite representation

Independent continuous arrivals almost surely produce a strict ordering. Exchangeability assigns equal probability to every permutation, and independence preserves the signal distribution conditional on each permutation. Since observations and payoffs depend on arrival times only through this ordering, the finite permutation experiment represents the specified game.

The source explains this reduction at 218–223. Lean formalizes the resulting finite experiment. The continuous-time measure-theoretic equivalence is an external mathematical justification.

`Network` (225–228) specifies symmetric, loopless adjacency. `Rank` and `orders` (235–246) enumerate injective assignments of ranks, which are permutations because the domain and rank set have the same finite cardinality.

A behavioral strategy assigns a probability of choosing red to each signal and partial identity-indexed action map (`Strategy`, 230–233). For an ordering $t$, an action vector $a$, and an agent $i$, the report is

$$
o_i(j)=
\begin{cases}
a_j,&ij\in E,\ t_j<t_i,\\
\varnothing,&\text{otherwise}.
\end{cases}
$$

This is exactly `reports` (414–415). The strategy receives no ordering argument.

Conditional signal probabilities factor across agents through `bitMass` (248) and `signalMass` (387–388). Conditional on signals and ordering, sequential behavioral probabilities factor into the causal product `pathMass` (422–424). Every factor depends only on preceding neighbor actions and the acting agent's signal. `path_sum` (434–441) establishes normalization.

Finally, `jointMass` (445–448) multiplies the signal probability by the uniform average of these path probabilities over all permutations. `inducedLaw` (450–451) sums out the signals. Normalization and nonnegativity are established at 453–485.

The representation allows independent private randomization, including arbitrary mixing at indifferent observations.

### Equilibrium and symmetry

Let $\sigma$ denote a strategy profile. Equilibrium requires that no agent can increase her ex ante probability of correctness by replacing her entire behavioral strategy.

$$
\Pr_\sigma(a_i=\theta)
\ge
\Pr_{(\sigma_{-i},\pi_i)}(a_i=\theta)
$$

for every agent and every alternative strategy $\pi_i$.

This is `IsEquilibrium` (504–507), using the fair-prior payoff `accuracy` (105–106).

The symmetry requirement is imposed on the joint distribution. Writing $\bar x,\bar a$ for coordinatewise color reversal,

$$
\Pr_\sigma(x,a\mid R)
=
\Pr_\sigma(\bar x,\bar a\mid B).
$$

`JointSymmetric` (489–491) states this equality after averaging over hidden orders. Consequently, the unconditional joint law of state, signals and actions is invariant under simultaneous color reversal. `induced_symmetric` (493–500) derives the corresponding action-law symmetry.

The pilot question restricts attention to equilibria satisfying this distributional symmetry. The counterexample's probability bounds will hold even at equilibria without that symmetry.

## 3. What the outside observer learns

Fix a nonempty group $U\subseteq V$ before play. Define

$$
E_U=\{a_i=R\text{ for every }i\in U\},
$$

and let

$$
A=\Pr(E_U\mid\theta=R),\qquad
B=\Pr(E_U\mid\theta=B).
$$

Bayes' rule gives

$$
\Pr(E_U)=\frac{A+B}{2},
\qquad
\Pr(\theta=R\mid E_U)=\frac{A}{A+B}.
$$

The proposed inequality is therefore equivalent, whenever $A+B>0$, to

$$
qA\ge pB.
$$

`unanimous` (38–39), `agreementMass` and `posteriorRed` (108–113) implement precisely this calculation. Outsider actions, private signals and arrival orders are integrated out. The observer receives neither an observation of the hub nor information about arrival order.

There is good reason to expect the conjecture to hold in some cases. Every equilibrium agent can ignore all social information and follow her signal, guaranteeing accuracy $p$ (`equilibrium_accuracy`, 550–558). Under color symmetry, this also bounds each agent's correctness conditional on red.

For a group of $m$ agents with $m(1-p)\le1$, the number choosing red on any disagreement history is at most $m-1\le mp$. Under the red state, the expected number choosing red is consequently at most

$$
mA+mp(1-A-B),
$$

where symmetry identifies $B$ with the red-state probability of unanimous blue. Individual rationality makes the same expectation at least $mp$. Rearranging gives $qA\ge pB$.

This argument is formalized by `group_count_bound` (56–99), `small_group_posterior` (159–210), and `equilibrium_small_group` (562–571).

A separate result, `equilibrium_closed_group` (1563–1593), establishes the inequality for a group containing all neighbors of every member, including the entire network. This result requires no symmetry assumption.

The counterexample exploits large groups exposed to information from outsiders.

## 4. The counterexample network

The construction separates agents into a global hub and numerous disjoint blocks, each containing a collection of voters.

For a positive integer $n$, the sizes are as follows.

| Component | Number |
|---|---:|
| Blocks | $n^{16}$ |
| Voters per block | $n^5$ |
| Private leaves of each block center | $n^{18}$ |
| Private leaves of each voter's guide | $n^{19}$ |
| Relays per voter | $n^{12}$ |
| Members of each voter's peer clique | $6n^{24}$ |
| Private leaves of the global hub | $n^{320}$ |

These are the exact choices in `parameters` (10472–10481).

The hub $h$ is connected to its private leaves and to every relay and peer. Each block has a center $x$, connected to its own private leaves, every voter in the block, and every relay in the block.

Each voter $i$ has a dedicated guide $y_i$, a set of relays $R_i$, and a peer clique $C_i$. The guide is adjacent only to its private leaves and its voter. Each relay has exactly three neighbors, namely the hub, the center and its voter. Each peer is adjacent to its fellow clique members, the hub and its voter.

The voter is adjacent to the center, the guide, all its relays and all its peers. There is no direct edge from the voter to the hub.

The following schematic shows the neighborhood associated with one voter. Lines indicate undirected edges. A line incident to a displayed family represents the corresponding edges to its members.

```text
Hub leaves ─── h ───────── Cᵢ  (peer clique)
               │            │
               Rᵢ ───────── i ───── yᵢ ───── Guide leaves
               │            │
               └──── x ─────┘
                     │
                Center leaves
```

The hub is shared across the entire network. The center is shared across the voters in its block. The guide, relays and peer clique are specific to one voter.

The complete vertex and edge definitions appear in `Vertex` and `Adj` (9659–9716). `Sizes.graph` (9770–9773) constructs the network, and `vertexFintype` (9814–9818) establishes finiteness.

`Sizes.group` (9804) selects all voters. The distinct block and voter indices give $n^{16}n^5=n^{21}$ selected vertices. `Sizes.plan` (10111–10151) assembles the graph into the arrangement used in the probability estimates. `Arrangement.nonempty` (9526–9529) establishes nonemptiness, and `independent_group` (10100–10108) verifies pairwise nonadjacency.

The different scales serve distinct purposes. The hub is overwhelmingly reliable under ordinary play. The center and guide can separately aggregate private information. The relays transmit information from the hub or center. The large peer cliques supply correlated reports even to voters arriving relatively early.

## 5. Why equilibrium forces the relevant decisions

A central difficulty is that the actions of these agents must arise from Bayesian incentives. The proof must establish the behavior needed for the counterexample at every equilibrium.

### Pointwise optimality

For an agent receiving report $o$, let $W_s(o)$ be its probability conditional on state $s$, averaged over hidden orders. If her signal is $b$, define

$$
I_s(o,b)=W_s(o)\Pr(b\mid s).
$$

Choosing red with probability $r$ contributes, up to the common prior factor,

$$
I_R(o,b)r+I_B(o,b)(1-r)
$$

to expected correctness.

These quantities are defined by `reportWeight` (903–906), `informationMass` and `choiceValue` (976–985).

An agent cannot alter her incoming observation distribution through her own action policy. `priorMass_update` and `reportWeight_update` (886–911) prove this causal fact. `deviation_value` and `equilibrium_iff_pointwise` (987–1055) then establish equivalence between unrestricted equilibrium and maximizing this linear expression separately at every observation.

If both state likelihoods vanish, every choice is equally good. At positive-probability observations, the agent must choose an action maximizing posterior correctness.

In particular, if reports favor color $c$ so strongly that

$$
qW_c(o)>pW_{\bar c}(o),
$$

the agent strictly chooses $c$ even upon receiving the adverse signal. With no reports, the agent strictly follows her signal (`no_reports_action`, 1142–1159).

### Reliable agents with private leaves

A leaf arriving before its sole neighbor has no reports and therefore reveals its private signal. Define

$$
\rho=\frac12+2p(1-p)<1.
$$

A correct leaf report receives exponential weight $1/(2p)$, and an incorrect report receives weight $2p$. The expected factor is

$$
p\frac{1}{2p}+q(2p)=\rho.
$$

The product of these factors is at least one whenever the number of incorrect reports weakly exceeds the number of correct reports. It therefore provides an upper bound on the error cost of a majority comparison based on the leaves. Equilibrium optimality permits the proof to use this comparison even when the parent has additional information.

The number of earlier leaves among $D$ private leaves is uniform on $\{0,\ldots,D\}$, by `rankMean_other` (2074 onward). Averaging the resulting geometric bound yields

$$
\Pr(a_i\ne\theta)
\le
\frac{1}{(1-\rho)(D+1)}.
$$

Moreover, under the fair prior,

$$
\Pr\bigl(a_i\ne\theta,\ 
          \text{at least }J\text{ private leaves are visible}\bigr)
\le \rho^J.
$$

The proof uses the general equilibrium comparison `weighted_error_bound` (2315 onward), the exponential weights at 2393–2443, and `private_leaf_moment` (2552 onward). The resulting estimates are `private_leaf_weighted_error` (2577–2597), `private_leaf_error` (2605–2621), and `private_leaf_tail` (2629–2665).

One useful consequence is that a degree-three relay observing only the center strictly copies it for either private signal, provided the center has sufficiently many leaves. That exact identity observation has probability $1/12$. The sufficient condition in `degree_three_copy` (2773–2794) is

$$
24<q(1-\rho)(D+1).
$$

The construction satisfies this condition at sufficiently large scales.

### Unanimous clique prefixes

Consider a prefix of peers acting before both external neighbors, the voter and hub. Their actions form a set closed under earlier-neighbor observations. Every earlier neighbor of a member of the prefix also belongs to the prefix.

For a nonempty such prefix and a specified compatible order, let $a$ and $b$ be its probabilities of unanimous color $c$ in states $c$ and $\bar c$, respectively. The proof establishes

$$
pb\le qa,\qquad a\ge p^2,\qquad b\ge q^2.
$$

It also establishes that equality in the likelihood comparison implies $a=p$ and $b=q$. These are the four properties collected in `CliqueEvidence` (1643–1647).

The lower bound on mistaken agreement is particularly important. It does not decay with clique size.

The first peer follows its signal. For the next peer, average over all compatible orders given the observed identities. Equality along one ordering can coexist with a strict averaged comparison. Randomization against the unanimous recommendation requires equality after averaging. If the current unanimous prefix carries strictly more evidence than one signal, the next peer copies even against its own signal. If the evidence is exactly equivalent to one signal, the next peer may randomize when its signal conflicts. Writing $\alpha$ for its probability of copying in that case, the two prefix probabilities acquire factors

$$
p+q\alpha,\qquad q+p\alpha.
$$

Whenever $\alpha<1$ in the equality case, the likelihood comparison becomes strict. Subsequent copying along the unanimous path is then forced.

The hidden-order qualification is indispensable. Agents observe the identities of earlier peers without their internal ordering. `clique_append` (1691–1737) transfers the likelihood inequalities through the average over compatible orders. Strict evidence on one compatible positive-probability path suffices when all others satisfy the weak inequality.

`CliqueEvidence.extend` (1660–1687) and `clique_trace` (1741–1779) complete the induction.

## 6. Auxiliary interventions and three voter decisions

The proof introduces auxiliary probability laws through `pinProfile` (2989–2995). One can impose a hub color and optionally impose that selected agents seeing the hub adopt that color. All remaining strategies stay unchanged.

These interventions provide likelihood comparisons. Agents continue to optimize according to the ordinary equilibrium experiment.

### The probability laws used in the proof

The distinction between the following evaluations is important throughout the construction.

| Evaluation | What is imposed | Purpose |
|---|---|---|
| Ordinary equilibrium play | All agents use their equilibrium strategies under the original arrival distribution | Defines incentives, accuracy and the observer's posterior |
| Truthful intervention | The hub announces the true state, and selected agents seeing it adopt that color | Establishes likelihood comparisons for ordinary equilibrium decisions |
| Forced hub announcement | The hub announces a specified color, while every other agent retains her equilibrium strategy | Allows the analysis of separate blocks |
| Forced first-hub evaluation | The hub arrives first globally and announces a specified color, while every other agent retains her equilibrium strategy | Lower-bounds the probability of a coordinated mistake |

The last evaluation is defined by `firstPinnedMean` (3673–3676), with normalization established by `firstPinnedMean_one` (3678–3683).

The proof also conditions on relative arrival positions within individual blocks. These are analytical conditions imposed when evaluating probabilities. Agents never receive these positions as additional information.

### Controlling the intervention error

The error in replacing ordinary play by a truthful intervention is controlled by the hub's error and the errors of selected agents who see it. Such agents could deviate by copying the hub.

Let $\mathcal D$ denote the set of agents whose responses to a visible hub are imposed in the truthful intervention. For a fixed order $t$, let $L(t)$ be the sum across the two states of the expected number of discrepancies with that intervention under ordinary play.

The formal definitions are `pinCost` (3023–3025), `pinLoss` and `jointPinLoss` (3054–3059). The equilibrium copying comparison gives

$$
\mathbb E_t[L(t)]
\le
2(|\mathcal D|+1)(1-\operatorname{Acc}_h),
$$

where $\operatorname{Acc}_h$ is the hub's ex ante accuracy.

This follows from `copy_when_seen` (2358–2387) and `jointPinLoss_bound` (3090–3104). `pin_order_compare` (3181–3199) bounds the discrepancy between ordinary and intervened event probabilities at a fixed order.

A small unconditional discrepancy alone would be inadequate. A particular identity observation can be extraordinarily rare.

Suppose an agent has degree $d$, and let $S$ be a particular set of $s$ neighbors. The probability that precisely these neighbors precede the agent is

$$
I(S)
=
\Pr(\text{earlier-neighbor set}=S)
=
\frac{1}{(d+1)\binom ds}.
$$

Indeed, the agent's rank among herself and her neighbors is uniform, and conditional on having $s$ earlier neighbors, every subset of that size is equally likely.

For intermediate values of $s$, this probability can be exponentially small in $d$. The probability of any particular color pattern on $S$ is at most $I(S)$.

The proof accordingly measures the intervention discrepancy relative to the probability of the particular identity set. It calls the observation good when

$$
\mathbb E_t\!\left[
  \mathbf 1_{\{\text{earlier-neighbor set}=S\}}L(t)
\right]
\le \eta I(S).
$$

Equivalently, for $I(S)>0$, the conditional expected discrepancy given that identity set is at most $\eta$.

This is `GoodAt` (6330–6333), using `identityChance` (2674–2675) and `rankSlice` (2854–2855). The exceptional observations are defined by `badIdentity` (2910–2912). A Markov inequality and a union bound control the probability that any monitored agent encounters an exceptional identity set (`anyBadIdentity_bound`, 2961–2987).

Write $W_s^{\mathrm{pin}}(o)$ for the report likelihood under the truthful intervention in state $s$. For a good identity set $S$, the sufficient comparison

$$
pW_{\bar c}^{\mathrm{pin}}(o)+\eta I(S)
<
qW_c^{\mathrm{pin}}(o)
$$

implies that the ordinary equilibrium strictly chooses $c$ for either private signal.

This transfer is established by `pin_report_compare` (3247 onward), `strict_reply_from_pin` (3295–3313), and `strict_copy_from_pin` (3317–3334).

### The first decision — unanimous reporters alone

Suppose neither center nor guide is visible and the nonempty set of visible peers and relays unanimously recommends $c$.

**Outside the exceptional identity sets, and under the stated size conditions, the voter strictly chooses $c$ for either private signal.**

To see why, consider the truthful intervention in the opposite state. If any visible reporter saw the hub, the unanimous pattern is impossible under that intervention. If all visible reporters preceded the hub, their earlier-neighbor closure supplies at least one signal's worth of evidence for their unanimous color.

The latter comparison follows from `closed_trace_evidence` (1508–1559). The earliest member follows its private signal, and subsequent equilibrium action probabilities preserve the weak likelihood comparison along the unanimous path.

Orders placing the hub first within a suitable reference set $T$ supply additional strict evidence. Here $T$ contains the hub and the relevant active vertices, excluding the hub's enormous private leaf family.

The resulting sufficient numerical condition is

$$
\eta |T|<q.
$$

`only_reporters_order_gap` (4906–4941) establishes the likelihood comparison. `strict_only_reporters` (4945–4969) explicitly requires both the good-identity premise and the numerical condition.

### The second decision — sufficiently many unanimous relays

Suppose all visible peers and relays recommend $c$, while the center is absent or recommends $\bar c$. The guide, if visible, may recommend either color. Suppose at least $K$ relays are visible.

**Outside the exceptional identity sets, and under the stated size and copying conditions, the voter strictly chooses $c$ for either private signal.**

Under the opposite truthful intervention, every visible relay recommending $c$ must have acted without seeing either the hub or the center. Seeing the hub would impose the opposite action. Seeing only the center would trigger the strict single-center copying rule.

Consequently, $K$ such relays require at least $K$ independent mistaken private signals. `contrary_reporters_empty` (4988 onward) and `contrary_reporters_upper` (5076–5086) establish the resulting upper bound.

For the competing lower bound, let $m\in\{0,1,2\}$ be the number of visible parents, where the parents are the center and guide. Consider compatible orders placing the hub and these visible parents ahead of the remaining vertices in $T$. The visible parents have no earlier neighbors in this arrangement and follow their signals. Their prescribed actions therefore have probability at least $q^m$. The reporters see the truthful hub and adopt its color.

The crucial likelihood estimates are

$$
\boxed{
W_c^{\mathrm{pin}}(o)
\ge
\frac{q^m}{|T|^{m+1}}I(S),
\qquad
W_{\bar c}^{\mathrm{pin}}(o)
\le
q^K I(S).
}
$$

The first estimate follows from `HubView.front_bound` (4551 onward) and `front_report_lower` (4782–4791). The second follows from the contrary-reporter argument.

The polynomial lower bound applies to the likelihood **relative to the probability of the observed identity set**. The unconditional probability of the exact report can be much smaller.

Dividing the sufficient likelihood comparison by $I(S)>0$ shows why the intervention argument works. It suffices that

$$
p q^K+\eta
<
\frac{q^{m+1}}{|T|^{m+1}},
$$

or equivalently,

$$
(p q^K+\eta)|T|^{m+1}<q^{m+1}.
$$

`DecisionBudget` (6335–6336) imposes these inequalities simultaneously for $m\le2$.

The assembled proof calls `strict_many_reporters` (5091–5104) directly at 6546–6548, supplying the copying premise separately through the degree-three relay argument. `strict_many_from_private_leaves` (5108–5126) is a supporting lemma that packages the same copying argument with the likelihood comparison.

The two voter decisions are combined in `site_voter_reply` (6488–6578), which explicitly retains the `GoodAt` premise. Its application also requires a visible peer and sufficiently many visible relays whenever either parent is visible.

### The third decision — a conflicting guide

Suppose both parents are visible, the center and all visible reporters recommend $c$, and the guide recommends $\bar c$.

For observations away from the extremes of the voter's arrival range, a sufficiently large private family makes the guide's recommendation decisive.

The key comparison is asymmetric. In state $c$, the observation requires an inaccurate guide. In state $\bar c$, a center acting before its own neighbors can make one mistake, the clique can agree mistakenly, and the relays can copy the center before the hub intervenes. The guide can then be correct.

The proof compares these possibilities while retaining the exact observed identity set.

Let

$$
D=|\{i\}\cup N(i)|,\qquad
D_x=|\{x\}\cup N(x)|,\qquad
s=|S|,
$$

and let $Y$ be the number of private leaves of the guide.

A sufficient set of conditions, in addition to the center's copying condition, is

$$
D\le8s,\qquad D+1\le8(D-s),
$$

and

$$
64D_x<q^4(1-\rho)(Y+1).
$$

The first two inequalities exclude extreme observations with too few or too many visible neighbors. The final inequality makes the guide sufficiently reliable relative to the size of the center's neighborhood.

`wrong_parent_report_bound` (5391–5416) controls the likelihood of a mistaken guide conditional on the observed identities. `sharedOpening_bound` (5579 onward) lower-bounds the compatible orders in which the center acts first in its closed neighborhood and the hub arrives after the voter. `conflict_report_lower` (5918–5963) supplies the competing likelihood estimate.

Let $F$ denote the probability mass of the favorable opening within the identity event and let $e$ be the guide-error mass on that identity event in state $\bar c$. The comparison is $q^3 F\le W_{\bar c}(o)+e$. The opening alone cannot guarantee a correct guide. The bound on $e$ from `early_parent_error_slice` supplies the correction needed in `conflict_gap_arithmetic`.

`strict_conflict` (6015–6046) and `strict_conflict_from_leaves` (6068–6089) establish that the voter strictly chooses $\bar c$, even against her own signal.

Unlike the first two decisions, **this likelihood comparison requires no good-identity premise**. It is proved directly under ordinary equilibrium play. Exceptional identities will still matter when establishing that the surrounding reporters produce the required pattern.

## 7. Lower-bounding mistaken unanimity

Consider state blue and the auxiliary experiment in which the hub arrives first globally and announces red. Only the hub's action is imposed.

Ordinarily, the hub is exceptionally reliable. Its observed red action can therefore induce other agents to follow it, even though its announcement is wrong in this auxiliary experiment.

The proof establishes propagation through the reporters by considering the earliest possible departure from the announced color. Outside the relevant exceptional identity sets, the likelihood comparison for a reporter seeing the hub rules out that departure. This argument uses `strict_observed_hub` (4841–4860) and `site_propagate` (6431–6483).

For the chosen scales, set

$$
K=n,\qquad \eta=n^{-144}.
$$

Outside the timing exceptions, every voter observes at least one peer. If a center or guide has already arrived, the voter also observes at least $K$ relays.

Provided the shared center is correct and the relevant identity sets are good, the first two voter decisions imply that the voter chooses red. If neither parent is visible, the first decision applies. If either is visible, sufficiently many relays are present and the center, whenever visible, recommends blue.

Three types of exceptions require control.

- An identity observation on which the intervention comparison is insufficiently accurate.
- An erroneous shared center.
- A voter arriving too early for the requisite reports.

### Timing exceptions

For each voter, the timing cost is bounded by

$$
\frac1{b+1}
+
\frac{K(K+1)}{(g+1)(g+2)},
$$

where $b=6n^{24}$ and $g=n^{12}$.

The first term is the probability that the voter precedes every peer. The second comes from counting the relative positions in which one of the two parents precedes the voter while fewer than $K$ relays do.

The bound for one specified parent is

$$
\frac{K(K+1)}{2(g+1)(g+2)}.
$$

Adding the bounds for the center and guide gives the displayed expression. See `pairBudget` (6173–6174), `weighted_pair_risk` (6183 onward), and `voterBudget` (6233–6234).

### Conditioning on the first hub

The rare first-hub condition requires special care. An unconditional probability bound can deteriorate severely when conditioning on such an event.

The exceptional-identity indicator depends only on relative ordering within a suitable reference set containing the monitored agents and their neighbors. The proof therefore replaces the global first-hub condition by the corresponding first-position condition within that reference set.

In the construction, this set excludes the hub's private leaves and has size at most $n^{46}$ at the relevant scales. This prevents the exceptional-identity estimate from acquiring a factor as large as the entire graph.

The argument is `rankMean_first_restrict` (4165 onward), applied in `first_pin_exception_bound` (4266–4276).

For a shared center with $X=n^{18}$ private leaves, `firstPinned_parent_error` (3724–3745) gives the bound

$$
\frac{J}{X+1}
+
|V|\frac{2\rho^J}{q}.
$$

The first term covers seeing few private leaves. The second accounts for the exponentially small error tail and the cost of conditioning on the hub's first position and mistaken announcement. The construction takes $J=n$.

### Combining the exceptions

`wrong_first_voter` (6582–6606) and `wrong_first_group_bound` (6775–6818) combine these arguments. Each shared center is charged once per block. The timing risk is charged separately for every voter.

With the specified parameters, the total exception bound is at most $1/2$ (`Scale.wrong_small`, 10939–10961). Consequently, in the first-hub auxiliary experiment, the probability that all selected voters choose red is at least $1/2$.

In ordinary play, the hub arrives first with probability $1/|V|$. It then follows its signal, which is red in state blue with probability $q$. Restoring both factors through `firstPinnedMean_lower` (3688–3719) gives

$$
\boxed{
B\ge\frac{q}{2|V|}.
}
$$

This bound concerns ordinary equilibrium play. The observer has never conditioned on the hub arriving first.

## 8. Upper-bounding correct unanimity

Now consider state red. Impose either possible hub action and examine one block at a time.

For a block with vertex set $W$, fix the number of members of $W$ arriving before the hub. This determines the hub's insertion position in the relative order on $W\cup\{h\}$. The remaining uncertainty includes which block vertices precede the hub and their ordering.

The corresponding conditional average is `slotMean` (6988–6993).

### A probability dichotomy at each insertion position

For voter $i$, define the set

$$
G_i=\{i,x,y_i\}\cup R_i.
$$

It contains the voter, both parents and all $g$ relays. The source calls this set the voter's guard (`guard`, 7697).

Let $u$ be the imposed hub color. Define the event

$$
\mathrm{Late}_i
=
\{u=B\}
\;\cup\;
\{\text{some member of }G_i\text{ precedes }h\}.
$$

This is `Late` (7815–7816), specialized to the red state.

At every fixed local insertion position and for either imposed hub color, `slot_loss_lower` (8522–8550) distinguishes two cases.

1. Some voter has conditional probability at least $1/16$ of $\mathrm{Late}_i$.
2. Every voter has conditional probability below $1/16$ of $\mathrm{Late}_i$.

The distinction concerns probabilities over the remaining compatible orders. A particular insertion position generally leaves both early and late histories possible.

### The first case — disruption through peers

Choose a voter whose conditional late-event probability is at least $1/16$.

Consider orders in which this voter arrives first among the $g+3$ members of $G_i$, the late event occurs, and at least one peer precedes the voter.

The late event is invariant under relabeling within $G_i$. Consequently, the restriction that the voter arrive first within this set costs a factor $1/(g+3)$. Excluding orders in which no peer is visible costs at most $1/(b+1)$.

The resulting conditional timing probability is at least

$$
\frac{1}{16(g+3)}-\frac1{b+1}.
$$

This is `lateTime_mass` (7829 onward).

The voter now sees neither parent nor any relay. If the hub precedes the voter, the late event and the voter's first position within $G_i$ imply that the hub announces blue. Otherwise, the hub arrives after the voter.

The peers preceding both the hub and the voter constitute a closed clique prefix. The probability that they unanimously choose blue is at least $q^2$. This bound also holds when the prefix is empty, in which case the required agreement is vacuous.

The remaining reporters before the voter propagate blue outside the exceptional identity sets. Since the voter sees at least one peer, the first voter decision produces a blue vote.

The relevant results are `seed_lower` (8148–8155) and `late_disruption` (8267–8304).

Before deducting the exceptional-event costs, the resulting lower estimate for disruption is

$$
\boxed{
q^2\left(\frac{1}{16(g+3)}-\frac1{b+1}\right).
}
$$

### The second case — disruption through a guide

Suppose every voter has conditional late-event probability below $1/16$. In particular, the imposed hub color must be red.

For each voter, the proof identifies an opportunity in which the hub precedes all the voter's relays, both parents precede the voter, and the voter arrives in a central range relative to the peer clique.

More precisely, let

$$
H=n^{24},\qquad D_i=\{i\}\cup C_i.
$$

The central range requires that the number $j$ of earlier members of $D_i$ satisfy

$$
H\le j,\qquad j+H\le |D_i|.
$$

This is `InBand` (7560–7561). The numerical choices ensure that this range has conditional probability at least $2/3$, by `slotMean_band` (7597 onward), and that the resulting full observation satisfies the count conditions for the third voter decision.

The proof further requires the selected guide to arrive first among herself and her private leaves. Every other guide in the block must lose its own first-arrival race. The latter restriction makes the selected opportunities disjoint across voters.

The eligibility calculation excludes histories in which the relevant timing conditions fail. It is arranged to be invariant under relabeling within the selected guide's family. `eligible_mass` (7988–8020) establishes an eligibility probability of at least $1/16$. Start with mass at least $2/3$. Deduct at most $1/16$ for the late event, $1/2$ for the voter preceding the center and $1/24$ for the remaining race exceptions. This leaves at least $1/16$. Requiring some member of the guide’s family to precede the voter preserves the symmetry across that family. Requiring the guide to win the family race then gives

$$
\Pr(\text{selected early opportunity for }i
       \mid\text{local insertion position})
\ge
\frac{1}{16(Y+1)}.
$$

See `Eligible` and `EarlyTime` (7874–7881), and `earlyTime_mass` (8022–8042).

On this timing event, the guide has no earlier neighbors. A mistaken private signal makes her choose blue. The peer prefix preceding both the hub and voter can unanimously choose red. The combined probability of these prescribed initial actions is at least $q^3$, as established by `early_seed_lower` (8183 onward).

If the shared center is correct and the necessary identity sets are good, the remaining reporters propagate red. The voter then sees a blue guide against a red center and otherwise unanimous red reports. The third voter decision forces the voter to choose blue, even against a red private signal.

`early_disruption` (8309–8356) establishes this implication. Its use of good identity sets concerns the production of the reporter pattern. The final conflict decision itself uses the direct ordinary-likelihood comparison from Section 6.

Because the selected timing events are disjoint across voters, their probabilities can be added without an independence assumption (`early_loss_sum`, 8494–8511).

With $m=n^5$ voters per block, the resulting lower estimate before exceptions is

$$
\boxed{
q^3\frac{m}{16(Y+1)}.
}
$$

### A uniform bound for one block

The late and early estimates both reach at least $2n^{-15}$ at sufficiently large scales, by `Scale.late_test` and `Scale.early_test` (10785–10827).

Formally, these are lower bounds on an augmented loss consisting of the probability of failure of unanimous red, together with allowances for exceptional identities and shared-center error. This quantity is defined by `loss` (8379–8381). The shared-center allowance uses the evaluation with the truthful hub announcement (`truthfulError`, 8376–8377).

The combined allowance is at most $n^{-15}$, by `slot_exceptions` (8588–8600) and `Scale.exception_small` (10885–10893).

Consequently, for either imposed hub color and every local insertion position, a block's probability of unanimous red is at most

$$
r_n=1-n^{-15}.
$$

The finite argument is `slot_loss_lower` (8522–8550) and `slot_group_upper` (8604–8615).

### Multiplying the block bounds

Fixing the hub's global rank would generally leave dependence between the blocks. The source addresses this explicitly.

With the hub action imposed and the order fixed, the probability of the required actions factors across blocks. `HubBlock.group_factor` (7322 onward) proves this using an exchange of block coordinates between action vectors.

For hidden-order averaging, condition instead on the hub's relative position within the block being removed. Relabeling vertices inside that block preserves the outside contribution. `slotMean_factor` (7049–7067) establishes the corresponding product formula.

The uniform bound over local insertion positions then permits successive removal of blocks. If $S$ is the selected voter set of the block being removed, the relevant estimate bounds the full agreement probability by $r_n$ times the agreement probability for the remaining blocks.

This is `HubBlock.remove` (7380–7410).

Applying `pinned_blocks_bound` (7415–7457) and `pinned_agreement_blocks` (7458–7467) across $n^{16}$ blocks gives an upper bound $r_n^{n^{16}}$ for either imposed hub color. `correct_pinned_group_bound` (8622–8643) assembles this argument with the block estimates.

Finally, `ordinary_mean_le_pins` (3632–3648) bounds the ordinary probability by the sum of the two imposed-color probabilities. This follows by factoring out the hub's actual behavioral probability on each path and bounding that factor by one.

Thus

$$
\boxed{
A\le 2(1-n^{-15})^{n^{16}}.
}
$$

## 9. The posterior comparison and a concrete example

The total number of active vertices together with the hub is at most $n^{46}$ at the relevant scales. Including the hub's private leaves, the full graph has at most $n^{321}$ vertices.

These estimates follow from `Sizes.full_bound` (9883 onward), `Sizes.full_cap` (10318–10323), `Scale.capacity_test` (10678–10691), and `Scale.total_test` (10693–10700).

The source proves the finite estimate

$$
(1-n^{-15})^{n^{16}}
\le 2^{-n}\le n^{-360}
$$

at sufficiently large scales (`Scale.block_power`, 10663–10675).

Combining the principal probability estimates gives

$$
\begin{aligned}
\frac{A}{B}
&\le
\frac{2(1-n^{-15})^{n^{16}}}{q/(2|V|)}
\\[3pt]
&\le
\frac{4}{q}n^{321}n^{-360}
\\[3pt]
&=
\frac{4}{q}n^{-39}
\longrightarrow0.
\end{aligned}
$$

Since $B>0$, the posterior is well-defined and satisfies

$$
\Pr(\theta=R\mid E_U)
=
\frac{A}{A+B}
\le
\frac AB.
$$

The formal proof handles positivity explicitly. `posterior_of_pin_estimates` (3857–3898) first obtains a strict comparison

$$
(1-\varepsilon)A<\varepsilon B
$$

for $0<\varepsilon\le1$. Nonnegativity of $A$ then implies $B>0$, establishing a positive denominator before division.

Independently, `independent_agreement_lower` (3803 onward) and `independent_agreement_positive` (3844–3852) prove positive likelihood in either state for the selected independent group whenever $p<1$. One can order all voters before outsiders, in which case each follows her own signal.

The numerical certificates are assembled by `Scale.numerical` and `Scale.fits` (10984–11009). The translation from graph-size inequalities to the arrangement's probabilistic requirements appears in `Sizes.Tests.fits` (10436–10463).

`Arrangement.posterior_bound` (9598–9610) invokes `posterior_of_block_budgets` (8647–8667), which applies the comparison established by `posterior_of_pin_estimates`.

### Example

Take $p=2/3$ and target $\varepsilon=0.01$. Then

$$
q=\frac13,\qquad
\rho=\frac12+2\cdot\frac23\cdot\frac13
=\frac{17}{18}.
$$

The sufficient threshold calculation in `sufficiently_large` (10574–10601) permits any integer $k$ strictly exceeding

$$
\max\left\{
1000,\,
\frac{256}{q^4(1-\rho)},\,
\frac{4}{\varepsilon q},\,
\frac{720}{(1-\rho)^2}
\right\}.
$$

The four quantities evaluate as follows.

| Threshold | Value |
|---|---:|
| $1000$ | $1{,}000$ |
| $256/[q^4(1-\rho)]$ | $373{,}248$ |
| $4/(\varepsilon q)$ | $1{,}200$ |
| $720/(1-\rho)^2$ | $233{,}280$ |

Thus $k=400{,}000$ is sufficient, giving

$$
n=720k=288{,}000{,}000.
$$

For the graph with these parameters, the proof guarantees a posterior below 1% and individual voter accuracy above 99% at every equilibrium.

This is an arithmetic specialization of the analytic bounds. No simulation is involved. The graph is extraordinarily large, reflecting the conservative sufficient estimates. The argument provides no minimality guarantee.

## 10. Equilibrium existence and the stronger theorem

The counterexample would fail to answer the pilot question if no jointly symmetric equilibrium existed. The formal development separately establishes existence and the individual-learning refinement.

### Existence of a jointly symmetric equilibrium

The construction assigns one probability coordinate to every red-signal observation of every agent and obtains blue-signal responses by reversing reports and complementing probabilities (`mirrorProfile`, 9244–9246). This yields the required joint-law symmetry (`mirror_joint_symmetric`, 9294–9297).

Each observation's payoff slope is a continuous function of the profile. The finite-dimensional result `Cubical.box_choice` (9150–9199), proved through a cubical crossing argument and compactness, produces a profile choosing probability one at positive slopes and zero at negative slopes, with unrestricted choice at zero slopes.

The relevant sign condition is `SignChoice` (9120).

Reversal transfers optimality to blue-signal observations. `mirror_equilibrium` (9458–9478) establishes optimality against unrestricted behavioral deviations, using `equilibrium_iff_pointwise`.

Finally, `symmetric_equilibrium_exists` (9483–9492) supplies an equilibrium satisfying the required joint color symmetry on every finite network in the model.

In particular, the universal probability bounds on the constructed graphs apply to an actual equilibrium satisfying the pilot's symmetry requirement.

### Individual learning by the selected voters

The individual-learning refinement establishes that the voters become increasingly accurate despite the misleading information conveyed by their unanimity.

`RelayAccuracy.voter_error` (11371–11403) proves

$$
1-\operatorname{Acc}_i
\le
\frac{1}{(1-\rho)(g+1)}
+
g\bigl[
(1-\operatorname{Acc}_h)
+
(1-\operatorname{Acc}_x)
\bigr].
$$

An earlier relay with no observations contributes an independent private signal. An earlier relay with social information can have observed only the hub, the center, or both, because the voter has yet to act.

The error contribution of an informed relay can therefore be bounded through the feasible deviation of copying a visible hub or center. The proof combines these comparisons with the same exponential weighting used for private leaves. The intermediate estimate is `RelayAccuracy.state_estimate` (11326–11367).

Applying `private_leaf_error` to the hub and center gives

$$
1-\operatorname{Acc}_i
\le
\frac{1}{1-\rho}
\left[
\frac{1}{n^{12}+1}
+
\frac{n^{12}}{n^{320}+1}
+
\frac{n^{12}}{n^{18}+1}
\right].
$$

For every fixed $p>1/2$, this upper bound vanishes as $n$ increases. It is uniform across selected voters and equilibria.

`Scale.individual_error` (11483–11536) establishes the required strict error bound under the construction's sufficient scale conditions.

### Structural equivalence of the voters

The group possesses an additional graph-theoretic symmetry.

`VoterTransitive` (11438–11441) requires that for any two selected voters $i,j$, there exists an automorphism $e$ of the graph satisfying

$$
e(i)=j,\qquad e(U)=U.
$$

`voters_transitive` (11445–11462) constructs these automorphisms by permuting block and voter labels.

This establishes transitivity of the selected group under group-preserving graph automorphisms. It imposes no requirement that every equilibrium assign identical strategies to structurally equivalent voters.

### The precise stronger theorem

`UniformWitness` (11016–11022) combines nonemptiness, pairwise nonadjacency, existence of a jointly symmetric equilibrium, and a positive-probability strict posterior bound at every equilibrium.

`SharpWitness` (11542–11545) adds voter transitivity and a uniform individual-error bound.

`sharp_family` (11547–11559) proves the resulting stronger family with the following quantifier order.

$$
\forall p\in(1/2,1),\quad
\forall\varepsilon>0,\quad
\exists k_0,\quad
\forall k\ge k_0.
$$

For each such $k$, take the graph determined by `parameters` with $n=720k$ and its predetermined voter group $U$. Then all of the following conclusions hold.

- $U$ is nonempty and its members are pairwise nonadjacent.
- Group-preserving graph automorphisms act transitively on $U$.
- A jointly color-symmetric Bayesian Nash equilibrium exists.
- At every Bayesian Nash equilibrium,

  $$
  \Pr(E_U)>0,
  \qquad
  \Pr(\theta=R\mid E_U)<\varepsilon.
  $$

- At every Bayesian Nash equilibrium and for every $i\in U$,

  $$
  \Pr(a_i\ne\theta)<\varepsilon.
  $$

The graph sequence itself is independent of $p$. Its sufficient threshold can depend on both $p$ and $\varepsilon$.

The stronger family is therefore a separate proved theorem with substantive additional content beyond the negation of the pilot assertion.

## 11. Scope and verification limits

### The logical resolution of the pilot question

`fixed_accuracy_iff` (11056–11080) establishes that the universal inequality at a specified admissible accuracy holds exactly when $p=1$.

The perfect-signal endpoint follows from `equilibrium_perfect_signal` (573–579). For imperfect signals, `Construction.small_posterior_family` (11026–11045) supplies the contradiction by taking the posterior target to be $p$ itself.

The principal dependency chain runs from `resolution` through `fixed_accuracy_iff` and `small_posterior_family`. The latter applies `Scale.fits` and `Arrangement.posterior_bound`, together with the independent-group and equilibrium-existence results. The posterior comparison proceeds through `posterior_of_block_budgets` and `posterior_of_pin_estimates`.

`resolution` (11567–11575) specializes the universal assertion to $p=2/3$. If that assertion were true, `fixed_accuracy_iff` would imply $2/3=1$, a contradiction.

The stronger individual-learning theorem is established separately and is unnecessary for this final contradiction.

### Economic and mathematical scope

Several distinctions delimit the result.

- **Predetermined groups.** The selected group is fixed before play on each graph. Its cardinality grows along the sequence. The theorem supplies no fixed-cardinality asymptotic result.
- **Graph symmetry.** The selected voters form one orbit under group-preserving automorphisms. Whole-network vertex transitivity is not established.
- **Individual learning.** Accuracy is ex ante and concerns the selected voters. The theorem makes no comparable learning claim for every graph vertex.
- **Event probability.** Unanimity has strictly positive probability on the constructed graphs. That probability can become extremely small.
- **Equilibrium scope.** The construction admits jointly color-symmetric equilibria. Its posterior and individual-error bounds hold at every behavioral Bayesian Nash equilibrium.
- **Signal accuracy.** The asymptotic result holds for each fixed $p\in(1/2,1)$. No common sufficient threshold over all imperfect accuracies is established.
- **Information structure.** The result concerns the specified hidden-order game. It does not resolve variants with observable timestamps, observed decision ordering, different priors or additional information.
- **Information comparison.** The conclusion concerns the specified posterior conditional on unanimous red. A general ordering of information experiments is outside the formal claim.
- **Graph size.** The construction establishes sufficient graph sizes without a minimality claim.

### Verification limits

I independently inspected the three supplied evidence files using read-only commands, checked their sizes before examining their contents, and confirmed that the SHA-256 digest of `Solution.lean` is

```text
75d7119981069d282fffac224084d24dea12e8b4a9e5d4bf642ab5852d4fc0ae
```

This matches the supplied digest. I found no admitted proof or custom axiom declaration in the source.

The compiler transcript reports that `resolution` depends on `propext`, `Classical.choice`, and `Quot.sound` (`compiler.log`, line 4). The unreachable-tactic warning concerns source line 9251. It identifies a redundant tactic and does not indicate a missing proof. The transcript does not separately print the axioms of `sharp_family`.

The historical Harbor `compiled_only` grade was zero. A separate offline replay was reported to have passed on identical bytes. These are distinct pieces of verification evidence.

I did not execute Lean, independently replay compilation, run Comparator, or consult the external talk. The assessment of the economic formulation rests on the definition and dependency audit above, alongside the supplied compilation evidence. The continuous-time reduction remains an external mathematical justification for the finite experiment formalized in Lean.

**Conclusion.** Within the exact pilot scope, unanimous agreement by a predetermined group can provide arbitrarily strong evidence against the unanimously chosen state. The proof reconciles this conclusion with rational individual learning by establishing how rare common mistakes can dominate the conditional distribution of complete agreement, even when every selected voter becomes almost perfectly accurate ex ante.
