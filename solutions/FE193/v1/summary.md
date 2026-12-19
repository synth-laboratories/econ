# Whole-bundle top trading cycles and second-best efficiency

### Setting and problem

Consider a finite exchange economy with nonempty sets of agents $A$ and object types $T$. Each agent initially owns one object of every type and ultimately consumes one of each. Identifying objects by their initial owners, the consumption set is $X=A^T$, and agent $a$’s endowment is $e_a(t)=a$ for every $t$. An allocation $x$ is feasible if $i\mapsto x_i(t)$ is a permutation of $A$ for each type.

Preferences range over the full domain of strict separable rankings. Comparisons between two objects of one type are independent of the objects held in other types. No additive representation is required.

Whole-bundle top trading cycles (TTC) treats each endowment as indivisible. Every remaining agent points to the owner of her favorite remaining endowment. All directed cycles trade simultaneously and leave the market. The procedure repeats until everyone trades.

Splitting endowments can generate additional gains. Two agents might both prefer retaining their first objects and exchanging their second objects, yet each prefer her own complete endowment to the other’s. TTC then leaves both agents with their initial holdings.

### Exact result

**Whole-bundle TTC is feasible, strategy-proof, and undominated among deterministic feasible strategy-proof direct allocation rules.**

More strongly, let $C$ denote TTC and $F$ any such competing rule. Then

$$
\left[\forall p,i,\quad F_i(p)\succeq_{p_i}C_i(p)\right]
\quad\Longrightarrow\quad F=C.
$$

The competitor may split endowments and use complete bundle rankings. Individual rationality requires no separate assumption.

### Proof strategy

TTC is feasible because each cycle permutes its members’ endowments. For strategy-proofness, observe that any available cycle can execute first without changing eventual assignments. Its members retain their favorites while other cycles trade. Comparing truthful and manipulated executions, remove successive truthful cycles excluding the deviator from both executions. When the deviator trades truthfully, her manipulated assignment remains available, so truthful reporting gives her a weakly preferred endowment.

The crux is proving that $F$ must allocate exclusively whole endowments. Strategy-proofness implies

$$
F_i(p)\succeq_{p_i}F_i(r_i,p_{-i}).
$$

Consequently, any attainable bundle must be assigned whenever a new report ranks it globally first.

Two admissible report constructions drive the argument. Giving lexicographic priority to single-type tests preserves separability. Any mixed bundle $x$ can therefore be ranked globally first while making $e_d$ the favorite whole endowment. First make $x$ best, then prioritize the tests

$$
y(t)\in\{x(t),d\},\qquad t\in T.
$$

Only $e_d$ among whole endowments passes every test, since $x$ is mixed. Similarly, one can make $e_d$ globally best while giving absolute priority to receiving its type-$t$ object.

### The decisive induction

Consider $i,d\in S\subseteq A$, where the globally favorite bundles of agents in $S\setminus\{i\}$ correspond bijectively to endowments owned by $S\setminus\{d\}$. Induct on the number of outsiders to prove that $F_i$ is whole regardless of $i$’s report.

Suppose $i$ favors $e_d$ among whole endowments. This closes the cycles within $S$. Weak improvement forces every other insider to receive her global favorite.

If an outsider $k$ receives any component of $e_d$, change her report to prioritize that component and rank $e_d$ globally first. Strategy-proofness forces her to retain the component. The enlarged chain now has endpoint $k$, so induction makes $F_i$ whole. The original cycles still close, forcing $F_i=e_d$ by weak improvement. This contradicts feasibility. With no outsiders, feasibility directly gives the same conclusion.

Finally, any mixed assignment $x$ could be made globally best while closing the chain at $d$. Strategy-proofness would force $x$, whereas closure forces $e_d$. Taking $S=\{i\}$ excludes mixed assignments everywhere.

Among whole allocations, strict preferences force agreement with TTC round by round. Hence $F=C$.

The result establishes **second-best efficiency**. Profile-specific gains from splitting remain possible, but no deterministic strategy-proof rule can realize any such gain while protecting everyone at every profile.