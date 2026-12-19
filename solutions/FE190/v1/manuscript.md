# FE-190 · VCG outcomes from sequential first-price auctions

### A counterexample under simultaneous iterated weak dominance

## 1. The question and the result

Consider a market in which bidders have unit demand and each bidder assigns the same positive value to every good she finds acceptable. Can the seller always choose an order of sale such that sequential first-price auctions admit a subgame-perfect equilibrium surviving iterated elimination of weakly dominated strategies and implementing the Vickrey–Clarke–Groves (VCG) outcome?

The question is motivated by Conjecture 1 in Michal Feldman, Brendan Lucier and Vasilis Syrgkanis (2013), [source paper, p. 13](https://www.cs.tau.ac.il/~mfeldman/papers/FLSa13.pdf#page=13). The result developed here concerns the supplied working formulation, including its treatment of equal valuations and exact payments.

**Theorem.** Suppose that bids are arbitrary nonnegative real numbers, equal bidder valuations are permitted, ties are resolved by fixed lotteries among the highest bidders, and weakly dominated pure contingent plans are eliminated simultaneously in each round. There exists a single-valued unit-demand market for which no order of sale admits a subgame-perfect equilibrium surviving iterated elimination and replicating an efficient VCG allocation with its exact externality payments.

**Scope of the result.** This theorem refutes the supplied working formulation. Whether it also refutes the original published conjecture depends on the source's treatment of valuation ties, bidding conventions and degeneracies. The supplied Lean development establishes no equivalence between its definitions and the published conjecture.

The conclusion holds even if the seller can choose the tie-breaking rule. It also holds if the equilibrium requirement is dropped entirely and arbitrary joint randomization over surviving plans is permitted.

The counterexample consists of two bidders who both value the only available good at one. Competition makes the VCG payment equal to the winner's entire valuation. Yet bidding one's entire valuation is weakly dominated in the first-price auction. Every surviving winner must therefore pay strictly less than the required amount.

This elementary tension between externality pricing and weak dominance supplies the entire economic obstruction.

The principal declaration in the supplied Lean source is `FE190.resolution`. The argument below reconstructs its mathematical content. Appendix A explains the formal treatment of iterated deletion, and Appendix B provides a correspondence between the exposition and the Lean declarations, together with the status of formal verification.

### Connection to the source

[Feldman, Lucier and Syrgkanis, Appendix A, Definition 1](https://www.cs.tau.ac.il/~mfeldman/papers/FLSa13.pdf#page=16) require survival under every valid sequence of one-player deletions. Lean models simultaneous deletion. The two rules need not agree generally. Here each bidder can be considered first, with every opposing bid still available. For that bidder, remove all bids at least one while retaining the bid of one half. The latter weakly dominates each removed bid, strictly so against zero. This is a valid first step and all sets can subsequently remain unchanged. Thus neither bidder can pay one under the paper's survival criterion either. This last comparison is an argument in prose. The formal first-step results are `interior_dominates_ge_one` and `root_survives_first`. The result depends on equal values and exact payments. It leaves distinct values and limiting payments unresolved.

## 2. Economic primitives

### 2.1 Preferences and allocations

Let $I$ be a finite nonempty set of bidders and $G$ a finite nonempty set of indivisible goods. Each bidder $i$ has a positive value $v_i>0$ and an acceptable set $A_i\subseteq G$.

Her valuation for a bundle $S\subseteq G$ is

$$
V_i(S)=
\begin{cases}
v_i,&S\cap A_i\neq\varnothing,\\
0,&S\cap A_i=\varnothing.
\end{cases}
$$

These preferences have two important features. Unit demand means that acquiring additional acceptable goods creates no additional value. Single-valuedness means that the bidder is indifferent among bundles containing at least one acceptable good, before accounting for payments.

An allocation $a$ assigns each good to at most one bidder and may leave goods unassigned. Write $a_i$ for bidder $i$'s bundle. Social welfare is

$$
W(a)=\sum_{i\in I}V_i(a_i).
$$

Preferences are quasilinear. If bidder $i$ makes total payments $p_i$, her utility is

$$
u_i(a,p)=V_i(a_i)-p_i.
$$

All valuations and acceptable sets are common knowledge.

### 2.2 The VCG target

An efficient allocation $a^*$ satisfies

$$
W(a^*)=\max_a W(a).
$$

For each bidder $i$, define the maximum welfare attainable in her absence by

$$
W_{-i}^*
=
\max_{a:\,a_i=\varnothing}W(a).
$$

Under Clarke pivot pricing, the payment required from a winner is

$$
p_i^{\mathrm{VCG}}
=
W_{-i}^*
-
\left[W(a^*)-V_i(a_i^*)\right].
$$

The first term measures the welfare available to the other bidders if $i$ were excluded. The second measures their welfare under the chosen allocation. Their difference is the externality imposed by $i$.

The supplied predicate `IsVCG` permits any welfare-maximizing allocation and requires the externality equation for every recipient of a good. It expresses the exclusion optimum through an allocation witnessing its attainment.

This formulation accommodates multiple efficient assignments. It also leaves loser payments unconstrained. That relaxation is harmless for the counterexample because the auction charges only the winner, and the contradiction concerns the winner's payment alone.

### 2.3 The sequential first-price mechanism

An order of sale is a list containing every good exactly once. At each stage, bidders simultaneously submit nonnegative bids for the current good. A highest bidder receives it and pays her own bid. The complete bid vector and winner become publicly observable before the next stage.

All bidders use a common bid domain $B\subseteq[0,\infty)$ containing zero. The principal theorem takes

$$
B=[0,\infty).
$$

A tie-breaking rule assigns a probability distribution supported on the highest bidders. For each good, that distribution depends only on the set of highest bidders. Deterministic priorities are included as degenerate lotteries.

A pure strategy is a complete contingent plan specifying a bid after every public history. Consequently, it includes prescriptions following histories that the proposed equilibrium never reaches.

The mechanism accumulates allocations and payments across successive sales. Expected utility under a pure-plan profile integrates the tie-breaking lotteries at each stage and evaluates final bundle value less total payments.

## 3. The refinement and the implementation requirement

Let $S_i$ denote bidder $i$'s current set of available pure plans. Write $U_i(s_i,s_{-i})$ for expected utility under a pure-plan profile, where the expectation incorporates the mechanism's tie lotteries.

A plan $a_i$ weakly dominates another plan $b_i$ relative to $S$ if

$$
U_i(a_i,s_{-i})\geq U_i(b_i,s_{-i})
\qquad
\text{for every }s_{-i}\in S_{-i},
$$

with strict inequality for at least one such opposing profile.

The strict-improvement requirement matters. Two plans that produce identical payoffs everywhere cannot eliminate each other under this definition.

Beginning with all pure plans available, one simultaneous deletion round removes every plan weakly dominated by another currently available pure plan. All comparisons in that round use the same pre-deletion menus.

Formally, writing $D$ for the deletion operator,

$$
D_i(S)
=
\left\{
b_i\in S_i:
\begin{array}{l}
\text{there is no }a_i\in S_i\text{ that weakly}\\
\text{dominates }b_i\text{ relative to }S
\end{array}
\right\}.
$$

The supplied formulation allows iteration beyond finite rounds, including intersections at limit stages. Write $S_i^\infty$ for the set of plans belonging to every deletion stage.

The impossibility proof requires only the following necessary condition for survival:

$$
S_i^\infty\subseteq D_i(S^0),
$$

where $S^0$ is the initial unrestricted menu.

Thus a plan eliminated immediately cannot qualify under the iterated refinement. Appendix A describes the more general construction.

The implementation requirement combines three conditions.

1. Each bidder's realized pure plan survives almost surely.
2. Almost every realized profile replicates VCG on every positive-probability branch of the auction's tie lotteries.
3. The mixed profile satisfies the specified subgame-perfection condition.

The formal mixed profile uses independent private randomization over complete plans. The impossibility argument will also cover dependent randomization.

Exact replication is a requirement on realized allocations and payments. Equality of expected welfare or expected payments alone would not suffice.

The universal assertion, `UniversalVCGImplementation`, quantifies over every admissible market and asks for the existence of an order, an auction rule and a qualifying mixed profile.

A single market for which every such choice fails therefore refutes the assertion.

## 4. The witness market

Take two bidders, indexed by $1$ and $2$, and one good $g$. Set

$$
A_1=A_2=\{g\},
\qquad
v_1=v_2=1.
$$

This is the market called `twins` in the supplied Lean source, represented using `Bool` for the two bidders and `Unit` for the unique good.

There are three feasible allocations.

| Allocation | Bidder 1's value | Bidder 2's value | Welfare |
|---|---:|---:|---:|
| Leave $g$ unassigned | 0 | 0 | 0 |
| Award $g$ to bidder 1 | 1 | 0 | 1 |
| Award $g$ to bidder 2 | 0 | 1 | 1 |

Both assignments of the good are efficient.

### Lemma 1. Every VCG winner pays exactly one

Let $w$ be either bidder and let $\ell$ be the other bidder. Suppose $w$ receives the good.

The resulting welfare equals one. Bidder $w$'s contribution is also one. Consequently, the welfare received by everyone other than $w$ is

$$
W(a^*)-V_w(a_w^*)=1-1=0.
$$

If $w$ were excluded, the good could be assigned to $\ell$, producing welfare one. No allocation can generate higher welfare because there is only one good. Hence

$$
W_{-w}^*=1.
$$

The externality equation gives

$$
\boxed{p_w^{\mathrm{VCG}}=1-0=1.}
$$

This calculation applies whichever bidder receives the good. $\square$

Conversely, either assignment of the good together with a payment of one by its recipient satisfies the supplied VCG predicate. Thus, for either candidate winner $w$,

$$
\operatorname{IsVCG}(a^w,p)
\quad\Longleftrightarrow\quad
p_w=1,
$$

where $a^w$ assigns the good to $w$.

The winner therefore earns zero utility under VCG. The losing bidder also earns zero under the usual zero-loser-payment convention.

The economic significance of equal valuations is already visible. When the winner is excluded, the other bidder can take the good without reducing efficient welfare. The winning bidder consequently has zero marginal contribution to aggregate welfare and must surrender her entire gross valuation through the pivot payment.

## 5. Reduction to the one-stage bidding game

Every valid order must sell $g$ exactly once. There is no ordering decision capable of changing the strategic environment.

Let $q_i\in[0,1]$ be bidder $i$'s probability of winning a tie, with $q_1+q_2=1$. Against an opposing bid $y$, bidder $i$'s probability of winning with bid $x$ is

$$
\pi_i(x,y)=
\begin{cases}
1,&x>y,\\
q_i,&x=y,\\
0,&x<y.
\end{cases}
$$

Her expected utility is therefore

$$
\boxed{U_i(x,y)=\pi_i(x,y)(1-x).}
$$

This reduction covers every auction rule allowed by the general sequential model. With two bidders, a strict highest bid must win with probability one. When bids coincide, the highest-bidder set consists of both bidders, so the fixed-lottery condition determines a common tie distribution across all tied bid levels.

Conversely, every pair $(q_1,q_2)$ of nonnegative probabilities summing to one can be represented by an admissible auction rule. This includes either deterministic priority.

Finally, a complete contingent plan $P_i$ affects this game only through its opening bid $P_i(\varnothing)$. For a profile $P$ of complete plans,

$$
U_i^{\mathrm{strategic}}(P)
=
U_i\bigl(P_i(\varnothing),P_{-i}(\varnothing)\bigr).
$$

The allocation awards the good to the realized winner $w$, and the payment vector is

$$
p_i=
\begin{cases}
P_i(\varnothing),&i=w,\\
0,&i\neq w.
\end{cases}
$$

All later prescriptions in the complete plans are payoff-irrelevant because the auction ends after this sale.

## 6. The dominance argument

In this market, an **interior bid** means an admissible bid strictly between zero and the common valuation of one. This terminology applies equally to continuous and discrete bid domains.

### Lemma 2. Every interior bid weakly dominates every bid at least one

Suppose the common bid domain contains zero and some $a$ satisfying

$$
0<a<1.
$$

Fix either bidder $i$, any permitted tie rule and any admissible bid $b\geq1$.

For every opposing bid $y$,

$$
U_i(b,y)=\pi_i(b,y)(1-b)\leq0,
$$

because winning probabilities are nonnegative and $1-b\leq0$.

Similarly,

$$
U_i(a,y)=\pi_i(a,y)(1-a)\geq0.
$$

Consequently,

$$
U_i(a,y)\geq U_i(b,y)
\quad\text{for every admissible }y.
$$

To establish strict improvement somewhere, take $y=0$. Because $a>0$, the bidder wins outright and earns

$$
U_i(a,0)=1-a>0.
$$

The original bid earns

$$
U_i(b,0)=1-b\leq0.
$$

Thus $a$ strictly improves upon $b$ against the opposing bid zero. Together with the pointwise weak inequality, this establishes weak dominance. $\square$

For the real bid domain, choose $a=1/2$. The comparison with bidding one is particularly transparent.

| Opposing bid $y$ | Utility from bidding $1$ | Utility from bidding $1/2$ |
|---|---:|---:|
| $0\leq y<1/2$ | $0$ | $1/2$ |
| $y=1/2$ | $0$ | $q_i/2$ |
| $y>1/2$ | $0$ | $0$ |

No tie convention changes the conclusion. The strict improvement against zero involves a uniquely highest bid.

Under simultaneous deletion, zero is available to the opponent when the initial comparisons are made. Whether zero itself survives that round has no bearing on its use as a witness of strict improvement.

For real bids, zero is also dispensable as a witness. Against an opposing bid of $1/4$, bidding $1/2$ earns $1/2$, while every bid of at least one earns a nonpositive payoff. Section 9 shows that both $1/4$ and $1/2$ remain available throughout the simultaneous deletion process.

The immediate conclusion is that every bid at least one is removed in the initial simultaneous round.

## 7. From bid dominance to contingent-plan dominance

A logical bridge remains necessary. The refinement operates on complete strategies in the sequential game, whereas Lemma 2 compares individual opening bids.

### Lemma 3. A surviving complete plan must have an opening bid that survives the first round of the reduced bidding game

Suppose $P_i$ has opening bid $b$, and suppose $a$ weakly dominates $b$ in the unrestricted reduced game.

Construct a replacement plan $Q_i$ that bids $a$ after every history.

For any opposing complete plan, the payoffs from $P_i$ and $Q_i$ depend exclusively on their opening bids and the opponent's opening bid. The weak inequality in the assumed dominance relation therefore carries over to every opposing complete plan.

More explicitly, if the opponent's opening bid is $y$, then

$$
\begin{aligned}
U_i^{\mathrm{strategic}}(Q_i,P_{-i})
&=U_i(a,y)\\
&\geq U_i(b,y)\\
&=U_i^{\mathrm{strategic}}(P_i,P_{-i}).
\end{aligned}
$$

Moreover, any opposing opening bid witnessing strict improvement can be extended to a complete plan by prescribing that bid constantly. The strict-improvement condition carries over as well.

Hence $Q_i$ weakly dominates $P_i$ in the initial strategic-form game. Such a plan $P_i$ cannot survive the first deletion round and consequently cannot survive the entire iteration. $\square$

Applying Lemma 2 now gives the central restriction

$$
\boxed{
P_i\text{ survives}
\quad\Longrightarrow\quad
P_i(\varnothing)<1.
}
$$

Since a first-price winner pays her opening bid in this market, every surviving winner pays strictly less than one.

This conclusion applies separately to either bidder. It requires only that the common bid domain contain zero and an interior bid.

## 8. Impossibility of exact implementation

Both propositions assume the bid domain contains a bid strictly between zero and one.

### Proposition 1. No surviving pure-plan profile replicates VCG

Fix any sale order, any permitted auction rule and any profile of surviving complete plans.

The mechanism must award the good to some bidder. More precisely, because the winning probabilities are nonnegative and sum to one, at least one bidder $w$ has strictly positive winning probability.

On the branch where $w$ wins, first-price payment gives

$$
p_w=P_w(\varnothing)<1.
$$

By Lemma 1, VCG replication requires

$$
p_w=1.
$$

These requirements are incompatible. Therefore the profile cannot replicate VCG. $\square$

In fact, the contradiction holds for either candidate winner. Every possible realized assignment is efficient, and every possible realized winner pays strictly less than the required externality.

### Proposition 2. Randomization cannot restore implementation

Let $(\Omega,\mathcal F,\mu)$ be any probability space, and let $P(\omega)$ be a jointly randomized profile of complete plans. Dependence between the bidders' plans is permitted.

Suppose each bidder's realized plan survives almost surely. Since there are only two bidders, both plans survive simultaneously almost surely.

If exact replication also held almost surely, then the intersection of these three probability-one conditions would hold almost surely. In particular, there would exist a realization $\omega$ for which both plans survive and the realized profile replicates VCG.

Proposition 1 rules out every such realization. $\square$

The payment conclusion can be stated more strongly. Under any joint randomization satisfying almost-sure survival, for almost every realization $\omega$ and simultaneously for both candidate winners $w$,

$$
P_w(\omega)(\varnothing)<1.
$$

Consequently, whichever bidder wins, her realized first-price payment falls strictly below the VCG payment.

Independent mixed strategies are a special case of joint randomization. It follows immediately that no mixed profile can satisfy all the implementation requirements.

The universal assertion would have to provide a qualifying order, auction rule and mixed profile for the witness market. Propositions 1 and 2 exclude every such choice. Taking $a=1/2$ establishes the result for arbitrary nonnegative real bids.

This proves the theorem. $\square$

## 9. Nonvacuity of the surviving strategy sets

One might wonder whether impossibility arises because iterated weak deletion exhausts the strategy space. The real-bid example admits a stronger conclusion.

### Proposition 3. Every complete plan whose opening bid belongs to $(0,1)$ survives every deletion stage

Proceed by induction over the construction of the deletion stages.

The claim holds initially because every complete plan is available.

Suppose all plans with strictly interior opening bids remain available at a given stage. Consider a plan opening with $x\in(0,1)$.

Any proposed dominating plan has some opening bid $z$. There are three cases.

**Case 1. $z<x$.** Choose an opposing bid $y$ satisfying

$$
z<y<x.
$$

Such a bid exists because the real bid domain is dense. Since $z\geq0$ and $x<1$, the opposing bid is strictly interior.

The original bid wins and earns $1-x>0$, while the replacement loses and earns zero. Thus

$$
U_i(x,y)>U_i(z,y).
$$

The replacement cannot weakly dominate the original plan.

**Case 2. $z=x$.** Both plans have identical payoffs against every opponent because only their opening bids affect play. Strict improvement is impossible.

**Case 3. $z>x$.** Choose an opposing bid $y$ satisfying

$$
0<y<x.
$$

Both bids win, but the original earns strictly more:

$$
U_i(x,y)=1-x>1-z=U_i(z,y).
$$

Again, the replacement cannot weakly dominate the original plan.

The opposing bids used in Cases 1 and 3 are themselves strictly interior. Constant plans prescribing those bids therefore remain available by the induction hypothesis.

Every plan with a strictly interior opening bid consequently survives the next deletion round. The property also persists under intersections of stages.

This completes the induction. $\square$

In particular, both bidders can submit one-half using surviving plans. The resulting allocation is efficient, and the winner pays one-half. This gives a concrete surviving profile exhibiting the payment shortfall, without asserting that the profile is an equilibrium.

The argument also clarifies the role of simultaneity. Against an opposing bid of $1/4$, bidding $1/2$ strictly improves upon every bid of at least one. Both interior bids survive every simultaneous stage, so the real-bid obstruction does not depend on the continued availability of zero.

The same induction preserves interior bids under deletion procedures that remove only currently weakly dominated pure plans, even if they remove only some such plans at a time and take intersections at limit stages. Under those procedures, any terminal menu containing no weakly dominated plan must also exclude bids of at least one. This is a supplementary mathematical observation. The supplied Lean development specifies simultaneous deletion.

## 10. Why the equilibrium refinement matters

The unrestricted one-stage game admits a simple Nash equilibrium implementing VCG. Both bidders bid one.

At this profile each bidder earns zero regardless of the tie outcome. Against an opposing bid of one, bidding less than one loses and earns zero. Bidding one also earns zero, while bidding more than one wins at a strictly negative utility. No unilateral deviation is profitable.

Because this game has only one decision stage, the profile is also subgame-perfect in the ordinary sense.

Nevertheless, bidding one is weakly dominated. Against the equilibrium opponent's bid, shading to one-half offers no improvement. Against sufficiently low opposing bids, the same deviation produces strictly positive surplus.

The distinction is fundamental. Nash optimality evaluates deviations against the prescribed opposing strategy. Weak dominance evaluates alternatives against the entire relevant opposing menu. An action can be a best response at equilibrium while being weakly dominated in the unrestricted game.

The counterexample isolates precisely this distinction. Exact VCG implementation is feasible before imposing the refinement. Simultaneous weak deletion removes the bids needed to achieve it.

The Nash equilibrium observation is a direct supplementary calculation. The supplied impossibility proof does not depend on a separate declaration establishing this equilibrium.

## 11. Scope, ambiguities and limitations

### 11.1 Equal valuations

The decisive feature of the witness is the equality

$$
v_1=v_2=1.
$$

The supplied working formulation permits this market. A formulation imposing distinct bidder valuations, an appropriate genericity assumption or a unique efficient winner would exclude the witness.

The present proof leaves those formulations unresolved.

The distinction is economically important. Equality of valuations makes the VCG payment coincide exactly with the winner's gross value. The dominance argument then eliminates the bid required for that payment.

### 11.2 Bidding granularity

The general obstruction requires zero and one admissible bid strictly between zero and one.

It therefore applies to every grid

$$
B_n=\left\{\frac{k}{n}:k\in\mathbb N\right\},
\qquad n>1,
$$

by choosing $a=1/n$.

The supplied declaration `grid_obstruction` states the resulting failure of universal implementation for these bid domains.

A coarser grid can change the conclusion for the particular witness market.

**Boundary example.** Suppose bids are nonnegative integers and bidder 1 wins all ties. Consider the profile

$$
(b_1,b_2)=(0,1).
$$

Bidder 2 wins and pays one, so the outcome replicates VCG.

To analyze survival, first consider bidder 1. Bidding zero earns one against an opposing bid of zero and earns zero against every positive opposing bid. Bidding one always earns zero. Consequently, zero weakly dominates one for bidder 1.

For bidder 2, bidding zero always loses and earns zero. Bidding one also earns zero against every opposing bid, whether it wins or loses. These two bids cannot weakly dominate each other because their payoffs are identical everywhere.

For both bidders, every bid of at least two is weakly dominated by bidding zero. Such a high bid earns a nonpositive payoff against every opponent and a strictly negative payoff against an opposing bid of zero.

After the first simultaneous deletion round, the remaining bid menus are therefore

$$
S_1=\{0\},
\qquad
S_2=\{0,1\}.
$$

No further deletion occurs. In the complete-plan representation, these menus describe the opening bids of all remaining plans.

The profile $(0,1)$ is also a Nash equilibrium. Against bidder 2's bid of one, bidder 1 cannot earn positive utility. Against bidder 1's bid of zero, bidder 2 cannot win at a positive surplus because bidder 1 has tie priority and the smallest positive integer bid is one.

Thus the profile survives iterated weak deletion, is subgame-perfect in the ordinary one-stage sense and implements VCG.

This supplementary example shows that the absence of an interior bid can genuinely change the conclusion for the witness market. It establishes no universal implementation result for integer bids. The integer-grid example is a direct mathematical calculation outside the supplied Lean declarations.

### 11.3 Exact payments

Every realized assignment in the witness market is efficient. The failure concerns the externality payment.

Moreover, surviving real bids can approach one arbitrarily closely. For any $0<\varepsilon<1$, both bidders can use surviving plans opening with

$$
1-\varepsilon.
$$

The winner then pays $1-\varepsilon$, producing a payment shortfall of exactly $\varepsilon$.

Consequently, the strict shortfall has no uniform positive lower bound over surviving real-bid profiles.

These profiles need not be equilibria. Approximate implementation under equilibrium restrictions remains a separate question.

### 11.4 Tie conventions

The theorem permits every fixed lottery over the highest bidders, including deterministic priorities.

For real bids, no choice among these lotteries can restore exact implementation. The dominance comparison establishing strict improvement uses an opposing bid strictly below the proposed interior bid, so it involves no tie.

The integer-grid boundary example illustrates that tie conventions can matter when the bid domain lacks an interior bid.

### 11.5 Deletion conventions

The formal result uses simultaneous elimination of weakly dominated pure complete plans, with strict improvement required against at least one currently available opposing profile.

The proof of impossibility uses only the first simultaneous deletion round. The preservation of interior bids in Section 9 explains why the real-bid obstruction also persists under a broader class of deletion procedures.

Other refinements, including definitions that permit different classes of dominating strategies or change the payoff comparisons, require separate analysis.

### 11.6 Subgame perfection and conditioning

The equilibrium loss must be almost everywhere measurable. A deviation enters the incentive comparison only when its induced loss is almost everywhere measurable under the product measure.

The supplied definition of `SubgamePerfect` evaluates continuation incentives at every feasible public history of the original game. These histories include those generated by bids outside the proposed equilibrium and outside the surviving strategy menus.

For a public state $s$, let $p_i(s)$ denote bidder $i$'s accumulated payments, and let $U_i(P;s)$ denote her expected final utility from continuing with profile $P$. The formalization uses the nonnegative continuation loss

$$
L_i(P;s)=v_i-p_i(s)-U_i(P;s).
$$

Nonnegativity follows because the bidder's final bundle value cannot exceed $v_i$, and subsequent payments are nonnegative.

The definition compares expected losses with those obtained by unilateral deviations that may use independent private randomization over original complete plans. It uses extended nonnegative integrals to accommodate potentially unbounded losses and imposes the relevant almost-everywhere measurability conditions.

At every feasible public history, the formal definition evaluates these continuation incentives using the original probability measure $\mu$ governing the draws of complete plans. It does not update that distribution in light of observed play.

In a multistage game, previous bids may reveal information about an opponent's privately drawn contingent plan. Consequently, the formal continuation comparison need not coincide with the usual conditional continuation comparison.

This distinction has no effect on the present counterexample. The witness has only one decision stage, and the impossibility proof uses no equilibrium condition. Survival and exact replication are already inconsistent.

### 11.7 Attribution and interpretation

The motivating question is attributed to Feldman, Lucier and Syrgkanis (2013). The theorem established here concerns the supplied FE-190 working formulation.

Its applicability to the original published conjecture would require checking the source's precise surrounding conventions, especially those governing equal valuations, bidding granularity and weak dominance.

No priority or novelty claim is made.

## 12. Conclusion

The unrestricted working conjecture is false under the specified conventions.

In a one-good market with two equally interested bidders, the VCG externality equals the winner's entire valuation. Exact first-price implementation consequently requires a winning bid of one. Every such bid, and every higher bid, is weakly dominated by bidding one-half.

Simultaneous deletion removes these bids immediately. Every surviving winner must pay strictly less than the VCG price, independently of the fixed tie-breaking lottery, the randomization of strategies and the equilibrium condition.

The contradiction consists of two incompatible implications:

$$
\begin{aligned}
\text{Exact VCG replication}
&\Longrightarrow p_w=1,\\[4pt]
\text{Survival under weak deletion}
&\Longrightarrow p_w<1.
\end{aligned}
$$

The surviving strategy sets are nonempty and contain every plan with a strictly interior real opening bid. The obstruction arises from the exact payment requirement.

A single admissible market suffices to defeat the universal assertion. The proof is deductive and requires no simulation.

---

## Appendix A. The formal construction of iterated deletion

The continuous bid space makes it useful to specify survival beyond any prescribed finite number of deletion rounds.

Let $S^0$ denote the unrestricted menus, and let $D$ denote simultaneous weak-dominance deletion. Order menus by coordinatewise inclusion, writing

$$
S\leq T
\quad\Longleftrightarrow\quad
S_i\subseteq T_i
\quad\text{for every }i.
$$

The supplied inductive predicate `Stage` generates a family $\mathcal S$ of menus through three operations.

1. **Initial stage.** The unrestricted menus $S^0$ belong to $\mathcal S$.
2. **Successor stage.** If $S\in\mathcal S$, then $D(S)\in\mathcal S$.
3. **Intersection stage.** If every member of a family $\mathcal C$ belongs to $\mathcal S$, then its coordinatewise intersection belongs to $\mathcal S$.

The intersection operation gives

$$
\left(\bigcap_{T\in\mathcal C}T\right)_i
=
\bigcap_{T\in\mathcal C}T_i.
$$

This construction accommodates limit stages without requiring an explicit ordinal index.

Every deletion round is contracting:

$$
D(S)\leq S.
$$

Weak-dominance deletion need not be monotone across arbitrary menus. Removing an opposing strategy can eliminate a witness of strict improvement or make a previously invalid payoff comparison hold everywhere.

The supplied development therefore establishes comparability of the generated stages separately. Its declaration `stage_comparable` states that for any two generated stages $S,T$,

$$
T\leq S
\quad\text{or}\quad
S\leq T.
$$

Thus the generated menus form a chain under coordinatewise inclusion.

The surviving menus are defined by

$$
S^\infty_i
=
\bigcap_{S\in\mathcal S}S_i.
$$

Because intersections of generated stages are themselves stages, $S^\infty$ is a stage. Its successor $D(S^\infty)$ is consequently also a stage.

By the definition of survival,

$$
S^\infty\leq D(S^\infty).
$$

The contracting property supplies the reverse inclusion,

$$
D(S^\infty)\leq S^\infty.
$$

Hence

$$
\boxed{D(S^\infty)=S^\infty.}
$$

The surviving menus form a fixed point of simultaneous deletion.

For the main impossibility argument, the essential observation is simply that the first deletion round is among the generated stages. Therefore

$$
S^\infty\leq D(S^0).
$$

No analysis of the eventual stage at which deletion stabilizes is needed for the contradiction.

---

## Appendix B. Correspondence with the supplied Lean development

### B.1 Principal declarations

All declaration names below are relative to the namespace `FE190`.

| Mathematical content | Lean declarations |
|---|---|
| Market primitives and allocations | `Market`, `Allocation`, `bundleValue`, `welfare` |
| Exclusion and VCG payments | `excludes`, `IsVCG` |
| Witness market and assignment | `twins`, `award` |
| Witness valuations and welfare | `twins_bundle`, `twins_welfare_le`, `award_welfare` |
| Necessity and sufficiency of the winner's payment | `winner_pays_one`, `twins_vcg_iff` |
| Common bid domain and real bids | `BidDomain`, `BidDomain.Bid`, `realBids` |
| Reduced one-good bidding game | `TieRule`, `winProb`, `firstPrice`, `expected` |
| Weak dominance and simultaneous deletion | `WeaklyDominates`, `deleteRound` |
| Dominance of bids at least one | `interior_dominates_ge_one`, `interior_dominates_one` |
| First-round payment obstruction | `no_first_round_profile`, `real_first_round_obstruction` |
| Generated deletion stages | `Stage`, `round_le`, `stage_position`, `stage_comparable` |
| Survival and its fixed-point property | `surviving`, `surviving_is_stage`, `surviving_fixed`, `survives_round_one` |
| Orders and general auction rules | `SaleOrder`, `Highest`, `AuctionRule` |
| Histories, plans and public states | `History`, `Plan`, `PublicState`, `initial`, `PublicState.advance` |
| Opening bids | `rootBids`, `root_update` |
| Expected sequential utility | `playValue`, `strategic` |
| Exact replication on positive-probability branches | `ReplicatesFrom`, `Replicates` |
| Existence of a positive-probability winner | `AuctionRule.some_winner` |
| Unique sale order in the witness market | `singleton_order` |
| Extraction of the two-bidder tie lottery | `AuctionRule.two`, `AuctionRule.chance_two` |
| Representation of arbitrary fixed tie lotteries | `highest_two`, `tieShare`, `TieRule.asAuction`, `TieRule.recover` |
| One-stage allocations, prices and utility | `initial_award`, `initial_prices`, `strategic_single` |
| Transfer of opening-bid dominance to complete plans | `root_survives_first` |
| One-stage replication and pure-plan impossibility | `exact_single`, `no_exact_plan` |
| Almost-sure survival and exact replication | `SurvivingPlay`, `ExactPlay` |
| Impossibility under joint randomization | `no_exact_lottery` |
| Public subgames and continuation utility bounds | `PublicSubgame`, `bundle_le_value`, `playValue_upper` |
| Continuation losses and subgame perfection | `loss`, `loss_toReal`, `SubgamePerfect` |
| Independent mixed strategies | `MixedProfile`, `MixedProfile.draw` |
| Implementation and universal assertion | `Implements`, `UniversalVCGImplementation` |
| Failure of implementation in the witness market | `no_twins_implementation` |
| General obstruction from an interior bid | `not_universal_of_interior` |
| Discrete bid grids | `tickBids`, `grid_obstruction` |
| Strict payment shortfall | `surviving_price_lt_one`, `ae_payment_shortfall` |
| Survival of interior real bids | `interior_in_stage` (private), `interior_plan_survives` |
| Nonempty surviving strategy profiles | `surviving_profiles_nonempty` |
| Principal negative result | `resolution` |

### B.2 Structure of the principal proof

The main proof proceeds through the following sequence of implications.

1. `winner_pays_one` derives the necessary externality payment in the witness market.
2. `interior_dominates_one` establishes that every admissible interior bid weakly dominates bidding exactly one.
3. `no_first_round_profile` combines these facts to exclude VCG replication by a surviving first-round bid profile.
4. `strategic_single` and `root_survives_first` transfer the reduced-game obstruction to complete contingent plans.
5. `exact_single` connects the recursive replication requirement to the actual allocation and payment on a positive-probability winning branch.
6. `no_exact_plan` excludes exact replication by any surviving pure-plan profile.
7. `no_exact_lottery` extends the contradiction to arbitrary joint randomization.
8. `no_twins_implementation` excludes every qualifying independent mixed profile.
9. `not_universal_of_interior` applies the purported universal assertion to the witness market.
10. `resolution` supplies the admissible interior bid $1/2$ in the nonnegative real bid domain.

The strict payment inequality and nonvacuity results strengthen the interpretation of the counterexample. The principal contradiction itself requires only the elimination of bidding exactly one.

The unrestricted Nash equilibrium in Section 10, the integer-grid boundary example in Section 11.2 and the observation concerning other deletion procedures in Section 9 are supplementary mathematical arguments. They are distinguished from the results stated in the supplied Lean source.

### B.3 Formal verification

Harbor compiled the archived Lean source offline with Lean 4.36.0. The axiom report for `FE190.resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Independent Comparator replay and human technical review remain pending. No priority claim is made.
