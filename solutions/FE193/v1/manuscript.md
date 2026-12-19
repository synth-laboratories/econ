# Whole-bundle top trading cycles and second-best efficiency

*FE193 · Human review pending*

## 1. The question and result

Consider an exchange economy in which every agent initially owns one object of each of several types and must ultimately consume one object of each type. A particularly simple trading institution treats each agent’s initial endowment as an indivisible package and applies top trading cycles (TTC) to those packages.

This institution deliberately restricts the possibilities for exchange. Agents might benefit from trading some components of their endowments while retaining others. The economic question is whether a more flexible allocation rule can exploit those opportunities while preserving dominant-strategy truthfulness and guaranteeing that nobody ever loses relative to whole-bundle TTC.

The question is motivated by Bettina Klaus (2008), [source document, p. 6](https://files01.core.ac.uk/download/pdf/6818804.pdf#page=6), and is considered here under the finite-market formulation of FE-193.

**Theorem.** On the full domain of strict separable preferences in a finite multiple-type housing market, whole-bundle TTC is feasible, strategy-proof, and undominated among deterministic feasible strategy-proof direct allocation rules. More strongly, every such rule that weakly Pareto improves upon whole-bundle TTC at every preference profile coincides with it everywhere.

The competing rule may freely separate the objects belonging to an initial endowment. It need not satisfy an independently imposed individual-rationality condition, and it may use the agents’ entire rankings of consumption bundles.

The central difficulty is therefore to establish that an improving strategy-proof rule must itself allocate whole endowments. Once this has been established, ordinary efficiency reasoning for TTC completes the argument.

The formal statement is `resolution`. Its stronger equality conclusion is established by `BundleTTC.equals_ttc`.

## 2. Economic environment

### Objects, bundles, and allocations

Let $A$ be a finite nonempty set of agents and $T$ a finite nonempty set of object types. For each $t\in T$, identify an object of type $t$ by its initial owner.

The consumption set of every agent is consequently

$$
X=A^T.
$$

A bundle $x\in X$ specifies, for each type $t$, the initial owner $x(t)$ of the object consumed.

Write $e_a$ for agent $a$'s initial endowment, defined by

$$
e_a(t)=a \qquad\text{for every }t\in T.
$$

A bundle is **whole** if it equals $e_a$ for some $a\in A$. Otherwise it is **mixed**.

An allocation $x=(x_i)_{i\in A}$ is feasible if, for every $t\in T$, the map

$$
i\longmapsto x_i(t)
$$

is a bijection from $A$ to itself. Thus every object is assigned exactly once.

Different types may be allocated through different permutations. In particular, feasibility permits mixed bundles.

*Lean declarations:* `Bundle`, `whole`, `IsWhole`, `Allocation`, `Feasible`, `FeasibleRule`.

### Preferences

Each agent has a complete, transitive, antisymmetric weak preference relation $\succeq_i$ on $X$. Its strict part is denoted by $\succ_i$. Antisymmetry excludes indifference between distinct bundles.

Preferences are separable in the following sense. For any type $t$, any objects $a,b$ of that type, and any two backgrounds $z_{-t},w_{-t}$,

$$
(a,z_{-t})\succeq_i(b,z_{-t})
\quad\Longleftrightarrow\quad
(a,w_{-t})\succeq_i(b,w_{-t}).
$$

The relative desirability of two objects of one type is independent of the fixed objects consumed in the other types.

This restriction leaves substantial freedom over comparisons involving simultaneous changes in several coordinates. In particular, the domain accommodates different priorities across types. No additive utility representation is assumed.

Let $\mathcal R$ denote the set of all such rankings. The profile domain is the full product

$$
\mathcal P=\mathcal R^A.
$$

The domain is nonempty. For instance, order the types, choose a strict ordering of objects within each type, and compare bundles lexicographically. The resulting ranking is strict and separable.

This elementary nonemptiness observation supplements the supplied formalization. Its report constructions begin with an existing ranking, which the proof obtains from the profile being considered.

*Lean declarations:* `Ranking`, `Ranking.strict`, `Ranking.refl`, `Profile`, `changeReport`.

### Rules and welfare comparisons

A deterministic direct rule $F$ assigns an allocation to every reported profile $p\in\mathcal P$. Write $F_i(p)$ for agent $i$'s assignment.

The rule is strategy-proof if, for every profile $p$, agent $i$, and alternative admissible report $r_i$,

$$
F_i(p)\succeq_{p_i}F_i(r_i,p_{-i}).
$$

Truthful reporting is therefore weakly dominant regardless of the reports submitted by other agents.

A rule $F$ weakly improves upon $G$ if

$$
F_i(p)\succeq_{p_i}G_i(p)
\qquad
\text{for every }p\in\mathcal P,\ i\in A.
\tag{1}
$$

It dominates $G$ if, additionally, at least one of these comparisons is strict.

The quantification over all profiles in (1) is indispensable. The proof repeatedly changes one agent’s report and applies the welfare guarantee at the resulting profile.

*Lean declarations:* `Rule`, `StrategyProof`, `WeaklyImproves`, `Dominates`.

## 3. Whole-bundle TTC

Suppose the remaining agents and endowment owners form the set $S\subseteq A$. Each remaining agent $i$ points to the owner of her favorite endowment among

$$
\{e_a:a\in S\}.
$$

Denote that owner by $b_i(S)$. Finiteness gives existence, and strict preferences give uniqueness. Here nonemptiness of $T$ ensures that different owners have distinct whole endowments.

Every vertex of this finite directed graph has exactly one outgoing arrow. Consequently, whenever $S$ is nonempty, the graph contains a directed cycle. Self-cycles are allowed.

Execute all current cycles simultaneously. Each participating agent receives the endowment to which she points. Remove those agents and their initial endowments, recompute favorites among the survivors, and repeat until the market is exhausted.

Denote the resulting rule by $C$.

### Formal representation of cycles

The formalization uses a useful characterization of a collection of cycles. A subset $B\subseteq S$ is a *block* if every owner in $B$ has an incoming favorite arrow from some agent in $B$.

To see why this suffices, select an internal predecessor for each owner in $B$. Two distinct owners cannot have the same selected predecessor because each agent has a unique favorite. The predecessor map is therefore injective and, by finiteness, bijective. Its inverse gives the permutation of $B$ induced by favorite arrows.

Hence a block consists precisely of a union of current cycles.

The simultaneous round is the union of all such blocks. The formal proof establishes its nonemptiness by successively discarding vertices with no incoming arrow while preserving closure under the original favorite arrows.

Every executed block allocates its endowments through a permutation, and every round removes at least one agent. The resulting assignment of owners is a permutation of $A$. Assigning each agent the corresponding whole endowment therefore gives a feasible allocation.

*Lean declarations:* `Favorite`, `favorite_exists`, `Favorite.unique`, `Block`, `Block.permutation`, `block_of_closed`, `roundSet`, `roundSet_block`, `roundSet_nonempty`, `Trades`, `trades_exist`, `full_execution`, `owners`, `ttc`, `feasible_ttc`.

### A first-round property

The central incentive argument needs the following consequence.

**First-cycle property.** Suppose $S\subseteq A$ is such that the agents in $S$ have their favorite whole endowments in $S$, and these favorites cover every endowment in $S$. Then every agent in $S$ receives her favorite whole endowment under $C$.

Indeed, these favorite arrows form a permutation of $S$. Its members belong to first-round cycles, regardless of the preferences outside $S$.

The favorites here are taken over all initial endowments in the market. They need not be the agents’ favorite consumption bundles overall.

*Lean declarations:* `BestWhole`, `FirstCycles`, `Block.in_round`, `Trades.initial`, `firstCycles_ttc`.

## 4. Why TTC is strategy-proof

The proof permits a more general execution in which any nonempty collection of currently available cycles may be executed at a step. This flexibility provides a convenient comparison between truthful and manipulated executions. The rule $C$ itself continues to execute all available cycles simultaneously.

The key observation is a deletion lemma.

**Deletion lemma.** Given an execution on $S$ and any collection $E$ of current cycles, there exists an execution on $S\setminus E$ assigning every surviving agent exactly the same endowment as in the original execution.

To establish this, suppose the original execution begins by removing a block $B$. Because blocks are unions of cycles, the surviving parts $B\setminus E$ and $E\setminus B$ retain their internal arrows. Furthermore, removing other endowments cannot displace an agent’s favorite if that favorite remains available.

Execute $B\setminus E$ when it is nonempty. Apply induction to the original continuation, deleting $E\setminus B$ from it. The two routes leave precisely the same remaining population:

$$
(S\setminus B)\setminus(E\setminus B)
=
(S\setminus E)\setminus(B\setminus E).
$$

This proves the lemma while allowing the new execution to select only some available cycles at a step.

Now compare a truthful execution at $p$ with an execution at $q$, where only agent $i$'s report differs.

Take the first truthful block $B$. If $i\notin B$, all arrows forming that block are unchanged under $q$. The deletion lemma therefore permits us to remove $B$ from the alternative execution without changing $i$'s eventual assignment.

Continue until reaching the truthful round in which $i$ trades. At that point the owner assigned to $i$ by the alternative execution must still belong to the remaining population. Truthful TTC gives $i$ her favorite endowment among that population. Hence

$$
C_i(p)\succeq_{p_i}C_i(q).
$$

This proves strategy-proofness.

The same argument, applied in both directions at an identical profile, shows that all permissible executions agree on every agent’s assigned endowment. Strictness converts the two weak comparisons into equality.

*Lean declarations:* `Favorite.restrict`, `Block.remainder`, `Block.afterDeletion`, `Trades.deleteBlock`, `Trades.maps`, `Trades.deviation`, `Trades.sameOwner`, `strategyProof_ttc`.

## 5. Two preference constructions

Fix a feasible strategy-proof rule $F$ satisfying (1) relative to $C$. We now develop the report changes used to restrict its possible assignments.

For a ranking $r$, a type $t$, and a property $P$ of objects of that type, construct a new ranking by giving first priority to satisfaction of $P$ and using $r$ to break ties.

This operation preserves strictness, completeness, and transitivity. It also preserves separability. When comparing changes in another type, the promoted test ties within each comparison. When comparing changes in type $t$, the test depends only on the two objects under comparison, with the original separable ranking resolving ties.

Applying finitely many such promotions gives a useful implication. If a bundle $x$ passes all promoted tests and $y$ weakly beats $x$ in the resulting ranking, then $y$ passes every test and weakly beats $x$ in the original ranking.

In particular, any specified bundle $x$ can be made globally best by promoting the tests

$$
P_t(a)\iff a=x(t)
$$

for every type. Only $x$ passes them all.

### Lemma 1. A mixed favorite and a prescribed favorite endowment

For every mixed bundle $x$ and every owner $d$, there exists an admissible ranking under which $x$ is globally best and $e_d$ is best among whole endowments.

**Proof.** First construct a ranking making $x$ globally best. Then promote, for every type, the test

$$
P_t(a)\iff a=x(t)\ \text{or}\ a=d.
$$

Both $x$ and $e_d$ pass every test. The original ranking ensures that $x$ remains globally best.

Suppose another endowment $e_b$, with $b\ne d$, weakly beats $e_d$. It must pass every test. Since $b\ne d$, this requires

$$
b=x(t)\qquad\text{for every }t.
$$

It follows that $x=e_b$, contradicting the assumption that $x$ is mixed. Thus $e_d$ is the favorite whole endowment. $\square$

### Lemma 2. Absolute priority for a particular object

For every owner $d$ and type $t$, there exists an admissible ranking making $e_d$ globally best and satisfying

$$
x(t)=d,\quad y\succeq x
\quad\Longrightarrow\quad
y(t)=d.
\tag{2}
$$

**Proof.** Make $e_d$ globally best and then promote the single test that the type-$t$ object belongs to $d$. The endowment $e_d$ passes this test and remains globally best. The promoted test gives (2). $\square$

The two lemmas establish the required richness of the preference domain through explicit constructions. Neither is imposed as an additional economic assumption.

*Lean declarations:* `Ranking.promote`, `promoteSatisfied`, `top_of_reverse`, `topReport`, `MixedReports`, `mixedReports`, `PriorityReports`, `priorityReports`.

## 6. The central argument: eliminating mixed assignments

For fixed reports $p_{-i}$, define agent $i$'s attainable menu under $F$ by

$$
M_i(p_{-i})
=
\{F_i(r_i,p_{-i}):r_i\in\mathcal R\}.
$$

Strategy-proofness implies that truthful reporting selects the best element of this menu according to the agent’s true ranking.

In particular, if a bundle is attainable and a new report makes it globally best, that report must obtain it. Otherwise the agent could profitably revert to the report that originally attained it.

We shall prove that every such menu contains only whole endowments.

### Chains of globally favorite endowments

Fix an agent $i$, a set $S\subseteq A$ containing $i$, and an endpoint $d\in S$.

Say that these data form a **chain** at profile $p$ if the agents in $S\setminus\{i\}$ have globally favorite bundles that are whole endowments belonging to $S\setminus\{d\}$, and their favorites cover that entire set.

Equivalently, their global favorites induce a bijection

$$
S\setminus\{i\}
\longrightarrow
S\setminus\{d\}.
$$

The configuration can include disjoint closed cycles. It places no restriction on $i$'s report.

For example, with favorite arrows

$$
d\longrightarrow a\longrightarrow b\longrightarrow i,
$$

the arrow from $i$ to $d$ would close the chain.

Two elementary observations are crucial.

1. **Closure.** If $i$ ranks $e_d$ highest among whole endowments, the first-cycle property applies to $S$. TTC gives $i$ the endowment $e_d$ and every other member of $S$ her globally favorite bundle.

2. **Extension.** If an outsider $k\notin S$ reports a ranking whose global favorite is $e_d$, the enlarged set $S\cup\{k\}$ forms a chain with the same distinguished agent $i$ and new endpoint $k$.

Changing $i$'s report preserves the original chain. Changing only an outsider’s report does so as well.

*Lean declarations:* `Chain`, `Chain.transfer`, `Chain.close`, `Chain.extend`, `Top.bestWhole`.

### The induction statement

We prove the following assertion by induction on the number of outsiders, $|A\setminus S|$.

> Whenever a chain exists with distinguished agent $i$, the assignment $F_i(p)$ is whole, whatever $i$'s report may be.

The universal qualification concerning $i$'s report is essential. Extending a chain changes its endpoint, and $i$'s existing report need not close the extended chain.

Assume the assertion holds for every chain with fewer outsiders. We establish it for the current chain in two steps.

### Step 1. Closing the chain forces the endpoint endowment

Suppose $i$ ranks $e_d$ highest among whole endowments. We claim that

$$
F_i(p)=e_d.
\tag{3}
$$

Fix an arbitrary type $t$. By feasibility, some agent $k$ receives the type-$t$ object initially owned by $d$:

$$
F_k(p)(t)=d.
$$

We show that $k=i$.

**Case 1. The recipient is another insider.** Suppose $k\in S\setminus\{i\}$. The chain specifies a globally favorite bundle $e_b$ for $k$, where $b\ne d$.

Closure gives $C_k(p)=e_b$. Weak improvement therefore implies

$$
F_k(p)\succeq_{p_k}e_b.
$$

Since $e_b$ is globally best, strictness forces $F_k(p)=e_b$. Its type-$t$ object belongs to $b$, contradicting the assumed receipt of $d$'s object.

**Case 2. The recipient is an outsider.** Suppose $k\notin S$. Use Lemma 2 to change only $k$'s report, obtaining a profile $q$ at which $k$ globally favors $e_d$ and gives absolute priority to the type-$t$ object belonging to $d$.

Apply strategy-proofness with $q_k$ as the true preference and the old report $p_k$ as the possible deviation:

$$
F_k(q)\succeq_{q_k}F_k(p).
$$

Because the old assignment contains the priority object, property (2) implies

$$
F_k(q)(t)=d.
\tag{4}
$$

Meanwhile, the new report extends the chain to $S\cup\{k\}$, with endpoint $k$. The induction hypothesis gives

$$
F_i(q)\text{ is whole}.
\tag{5}
$$

The original chain on $S$ also remains valid at $q$. Agent $i$'s report is unchanged, so it still closes that original chain at $d$. Thus

$$
C_i(q)=e_d.
$$

Weak improvement gives $F_i(q)\succeq_{q_i}e_d$. By (5), the assignment being compared with $e_d$ is whole. Since $e_d$ is $i$'s favorite whole endowment, strictness yields

$$
F_i(q)=e_d.
\tag{6}
$$

Equations (4) and (6) allocate the same type-$t$ object to two distinct agents, contradicting feasibility.

Consequently, the recipient of $d$'s type-$t$ object must be $i$. The type was arbitrary, proving (3).

When there are no outsiders, the second case cannot arise. This supplies the substantive base of the induction.

*Lean declarations:* `chainStep`, `Top.forced`, `BestWhole.forced`.

### Step 2. Excluding every mixed assignment

Return to an arbitrary report by $i$, without requiring closure. Suppose for contradiction that

$$
x=F_i(p)
$$

is mixed.

By Lemma 1, agent $i$ can submit an admissible report making $x$ globally best and $e_d$ best among whole endowments. Let $q$ be the resulting profile.

The chain survives this report change. It now closes at $d$, so Step 1 establishes

$$
F_i(q)=e_d.
\tag{7}
$$

On the other hand, strategy-proofness evaluated at $q$ gives

$$
F_i(q)\succeq_{q_i}F_i(p)=x.
$$

The new ranking makes $x$ globally best. Strictness therefore requires

$$
F_i(q)=x.
\tag{8}
$$

Equations (7) and (8) contradict the assumption that $x$ is mixed.

This completes the induction. Formally, `chainMenu` performs induction on a strict upper bound for the number of outsiders. Every extension increases the size of $S$ by exactly one.

### The singleton specialization

For any profile $p$ and any agent $i$, choose

$$
S=\{i\},\qquad d=i.
$$

The chain conditions are vacuous because there are no other insiders. The induction result therefore applies at every profile and to every agent:

$$
\boxed{\forall p,\ \forall i,\quad F_i(p)\text{ is whole}.}
$$

This is the decisive restriction. It follows jointly from feasibility, strategy-proofness, and the all-profile welfare guarantee. It was never imposed on the competitor’s allocation space.

*Lean declarations:* `chainMenu`, `onlyWhole`, `menu_whole`.

## 7. Efficiency among whole-endowment allocations

It remains to show that a feasible allocation of whole endowments weakly improving upon TTC must equal its outcome.

Fix a profile $p$. Let $f(i)$ denote the owner of $i$'s TTC assignment, and suppose a feasible whole-endowment allocation assigns $e_{g(i)}$ to each agent, with

$$
e_{g(i)}\succeq_{p_i}e_{f(i)}
\qquad\text{for every }i.
\tag{9}
$$

Feasibility implies that $g$ is injective, as can be seen by examining any one type.

Consider the first TTC round. Every participating agent receives her favorite endowment in the entire market. Equation (9) and strictness imply

$$
g(i)=f(i)
$$

for every participant.

The participants collectively exhaust precisely the endowments of their round. Injectivity of $g$ prevents any remaining agent from receiving one of those endowments under the alternative allocation.

Consequently, the alternative assignment maps surviving agents into the surviving endowment set. Each participant in the next TTC round receives her favorite among that set, forcing agreement again.

Induction over the execution establishes $g=f$ everywhere.

Applying this result to $F(p)$, which the preceding section proved to be whole, yields

$$
F(p)=C(p)
\qquad\text{for every }p.
$$

Thus $F=C$ as direct allocation rules. A strict improvement somewhere is impossible. Together with feasibility and strategy-proofness of TTC, this proves the theorem.

*Lean declarations:* `Trades.efficient`, `whole_efficiency`, `equals_ttc`, `resolution`.

## 8. Example: gains from splitting and the incentive obstruction

Consider two agents and two types. Write bundles as ordered pairs of initial owners. The endowments are

$$
e_1=(1,1),\qquad e_2=(2,2).
$$

Suppose preferences are

| Rank | Agent 1 | Agent 2 |
|---|---|---|
| 1 | $(1,2)$ | $(2,1)$ |
| 2 | $(1,1)$ | $(2,2)$ |
| 3 | $(2,2)$ | $(1,1)$ |
| 4 | $(2,1)$ | $(1,2)$ |

Both rankings are separable. Each agent gives priority to retaining her own first-type object and prefers the other agent’s second-type object.

Each ranks her own endowment highest among whole bundles. TTC therefore executes two self-cycles. Yet exchanging only the second-type objects gives both agents their globally favorite bundles.

This is a strict Pareto improvement at the displayed profile.

Suppose a feasible strategy-proof rule satisfying the all-profile welfare guarantee implements that improvement. Change agent 2’s ranking to

$$
(1,1)\succ(2,1)\succ(1,2)\succ(2,2).
$$

This ranking gives absolute priority to receiving owner 1’s second-type object. Strategy-proofness forces agent 2 to retain that object because she could recover it by reporting her original ranking.

Now change agent 1’s ranking to

$$
(1,2)\succ(2,2)\succ(1,1)\succ(2,1).
$$

At this final profile, TTC executes the two-agent cycle. Agent 2 receives her globally favorite bundle $(1,1)$, which weak improvement forces the competing rule to preserve. Feasibility leaves agent 1 with $(2,2)$.

But at the preceding profile, agent 1 must have received $(1,2)$. Indeed, agent 2 retained owner 1’s second-type object, and $(1,2)$ is the only remaining possibility for agent 1 that weakly beats her TTC assignment $(1,1)$.

Agent 1 can therefore obtain her globally favorite bundle at the final profile by reverting to her previous report. This violates strategy-proofness.

The example illustrates both report constructions and the chain extension in the smallest market where splitting is substantive. It is an analytical illustration of the general proof.

## 9. Scope, attribution, and limitations

The conclusion is a **second-best undominatedness result**. Some individual TTC outcomes admit feasible Pareto improvements through splitting. The obstruction concerns implementing improvements through a single strategy-proof rule that protects every agent at every profile.

Several qualifications delimit the result.

- **Finiteness.** The formal theorem covers arbitrary finite nonempty sets of agents and types. The working question leaves finiteness implicit. Infinite markets require further specification because favorite remaining endowments or terminating TTC executions may fail to exist.
- **Preference domain.** The argument uses the full product of strict separable bundle rankings. A restricted domain might exclude the reports used in the incentive argument. Allowing indifferences would also affect the steps that convert welfare comparisons into exact assignments.
- **Mechanisms.** The comparison concerns deterministic feasible direct rules and individual dominant-strategy truthfulness. Randomization, alternative incentive concepts, and coalition deviations require separate analysis.
- **Welfare.** The theorem establishes neither unrestricted Pareto efficiency nor uniqueness among all strategy-proof rules. It establishes uniqueness among those feasible strategy-proof rules that weakly improve upon this particular benchmark everywhere.

The question is attributed to Bettina Klaus (2008) through the source identified in FE-193. The exposition reconstructs the mathematical argument in the supplied Lean development, including its report constructions, chain induction, execution comparison, and equality theorem. No claim of historical priority is made.

## Relation to prior work and a proposed improvement on bundle TTC

Klaus’s second-best incentive compatibility theorem concerns the coordinate-wise core, which runs TTC independently for every object type. Her concluding conjecture asks whether the same rulewise welfare guarantee holds when agents trade complete endowments. Anno and Kurino extend the result for independent rules. Feng characterizes bundle TTC using pairwise efficiency, which concerns bilateral exchanges of intact assignments at a profile, together with individual rationality and group strategy-proofness or, on the separable domain, strategy-proofness and non-bossiness. The theorem here compares feasible rules over every profile and uses individual strategy-proofness. [Klaus (2008), Theorem 1](https://files01.core.ac.uk/download/pdf/6818804.pdf#page=4), [Klaus (2008), p. 924](https://files01.core.ac.uk/download/pdf/6818804.pdf#page=6), [Anno and Kurino (2016), Theorem 1 and Corollary 3](https://tsukuba.repo.nii.ac.jp/record/37400/files/1343.pdf#page=14), [Feng (2025), Theorem 3](https://doi.org/10.1016/j.jmateco.2025.103136), [Feng, arXiv v3, Theorem 4](https://arxiv.org/pdf/2308.14989v3#page=21).

Example 9 in Feng’s arXiv v3 proposes switching from bundle TTC to a mixed allocation at selected profiles where the switch is a Pareto improvement. A precursor appears in the 2023 Kobe discussion paper. In the proposed construction, with three agents and two types, write \((a,b)\) for the bundle whose two objects come from owners \(a\) and \(b\), and \(e_a=(a,a)\). When agent 1 ranks owner 2’s object first in each type, the candidate allocation is \(y=(e_2,(1,3),(3,1))\). The rule gives \(y\) only on eligible profiles where \(y\) Pareto improves on bundle TTC and gives the TTC allocation otherwise. [Feng, arXiv v3, Example 9, pp. 61–62](https://arxiv.org/pdf/2308.14989v3#page=61), [Feng, Kobe RIEB DP2023-14, Example 10, pp. 63–65](https://www.rieb.kobe-u.ac.jp/academic/ra/dp/English/DP2023-14.pdf#page=64).

Consider the lexicographic rankings below. Each agent compares the priority type first and uses the other type to break ties. The domain allows each agent to choose an importance order. [Feng, arXiv v3, Appendix A.1, p. 31](https://arxiv.org/pdf/2308.14989v3#page=31).

| Agent and report | Type 1 | Type 2 | Priority type |
| --- | --- | --- | --- |
| 1 | \(2>1>3\) | \(2>1>3\) | 1 |
| 2, truthful | \(1>3>2\) | \(3>1>2\) | 2 |
| 2, deviation | \(1>3>2\) | \(3>1>2\) | 1 |
| 3 | \(1>3>2\) | \(1>3>2\) | 1 |

At the truthful profile, the cycle is \(1\to2\to3\to1\) and TTC gives \((e_2,e_3,e_1)\). Agent 3 strictly prefers \(e_1\) to \((3,1)\), so the rule uses TTC. If agent 2 reports type 1 as her priority, agents 1 and 2 form a cycle and agent 3 keeps \(e_3\). Against this TTC outcome, \((e_2,e_1,e_3)\), the reports of agents 2 and 3 both strictly favor their assignments under \(y\), and agent 1’s bundle is unchanged. If the rule switches at the deviating profile, agent 2 receives \((1,3)\). Her true ranking strictly prefers that bundle to \(e_3\) because both have the same type-2 object and she prefers object 1 to object 3 in type 1.

Restricting the set of eligible profiles cannot make this switching construction a strategy-proof strict improvement. Suppose it ever selects its alternative. Name the owner of agent 1’s assigned endowment 2, and name the remaining agent 3. Hold agent 1’s report fixed. Replace agent 2’s report with the deviation row. Her globally best bundle \((1,3)\) remains attainable by reverting to her previous report, so strategy-proofness forces the rule to choose \(y\) again. Now replace agent 3’s report with her row in the table. The first-round cycle between agents 1 and 2 makes the TTC fallback for agent 3 equal to \(e_3\), which her new ranking places below the attainable bundle \((3,1)\). Strategy-proofness again forces the switch. At this resulting profile, the deviation in the preceding paragraph is profitable when agent 2’s true order is her truthful row. The argument uses only the fact that agent 1 ranks \(e_2\) first among whole endowments, so her fixed report need not equal the first row of the table.

## Verification

Harbor compiled the archived source offline with Lean 4.36.0. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. The comparison with Feng’s working paper is a separate argument in prose. We have not checked the corresponding appendix in the journal version. Independent Comparator replay and human technical review remain pending.
