# Selfish edge swaps and superpolylogarithmic network diameter

*FE-207 · A proof exposition*

## 1. Question and result

Consider a network in which agents value proximity to other agents. An agent can redirect an existing relationship toward any prospective neighbor. Does the absence of individually profitable changes guarantee that the network has small diameter?

Noga Alon, Erik D. Demaine, Mohammad T. Hajiaghayi and Tom Leighton pose the diameter problem in [*Basic Network Creation Games*, p. 3](https://www.tau.ac.il/~nogaa/PDFS/adhl4.pdf#page=3). The formulation considered here asks whether all sum basic equilibrium graphs have diameter bounded by a fixed power of the logarithm of their order.

**The answer is no.** The construction in the supplied Lean formalization establishes the following stronger quantitative result.

**Theorem.** There exists a universal constant $\gamma>0$ such that, for every $N\in\mathbb N$, there is a connected sum basic equilibrium graph $G$ of order $n\ge\max\{2,N\}$ satisfying

$$
\boxed{\operatorname{diam}(G)\ge
\exp\!\left(\gamma\sqrt{\log n}\right).}
$$

Consequently, the proposed universal polylogarithmic diameter bound is false.

The quantitative theorem follows by combining intermediate construction, incentive and growth results in `Solution.lean`. The terminal theorem `resolution` states the negation of the proposed universal bound. A separate theorem, `arbitrarily_large_counterexamples`, establishes the corresponding statement allowing an arbitrary lower threshold on graph order. A separate Lean corollary checks the positive quantitative bound displayed here.

The construction exploits two features of distance preferences. For every agent, almost all destinations lie in a common band of two consecutive distances. This limits the aggregate benefit of acquiring a new neighbor. Meanwhile, every existing relationship protects access to sufficiently many destinations that become more distant if that relationship is abandoned.

The difficulty is to maintain both properties simultaneously as the diameter grows, including for agents situated at junctions between different parts of the network.

The proof proceeds in three steps.

1. A counting certificate translates distance estimates into incentive compatibility.
2. A recursive graph construction produces the required estimates, using finite sampling to select its constituent permutations.
3. A comparison between graph order and construction height establishes the diameter lower bound.

Throughout, logarithms are natural. Declaration names and line numbers refer to `Solution.lean` unless otherwise indicated. Probabilistic language describes proportions of finite sets of assignments.

## 2. Economic environment

Let $G=(V,E)$ be a finite, simple, connected, undirected, unweighted graph with $n\ge2$ vertices. Write $d_G(x,t)$ for shortest-path distance, assigning $+\infty$ to unreachable pairs.

Agent $u$'s cost is

$$
c_u(G)=\sum_{t\in V}d_G(u,t).
$$

Every destination has equal weight. Including $u$ contributes zero.

A legal deviation selects $v,w\in V$ satisfying

$$
uv\in E,\qquad w\ne u,\qquad uw\notin E,
$$

and produces

$$
G'=G-uv+uw.
$$

Either endpoint may redirect an existing edge. The initiating agent preserves its degree. The new neighbor has no veto, and the former neighbor receives no compensation. Costs are evaluated after the entire replacement.

A **sum basic equilibrium** satisfies

$$
c_u(G)\le c_u(G')
$$

for every legal triple $(u,v,w)$. Indifference is permitted. A deviation that disconnects the graph gives the deviator infinite cost.

The proposed all-orders diameter bound has the quantifier structure

$$
\exists A,C\in\mathbb R_{>0}\quad
\forall G\text{ in equilibrium with }n\ge2,\qquad
\operatorname{diam}(G)\le A(\log n)^C.
$$

Both constants must be independent of the graph. The original big-O formulation also permits a lower threshold on $n$. Section 10 explains why the construction refutes both formulations.

The formalization represents distance by an extended natural number. Its auxiliary natural-valued function `hops` assigns zero to unreachable pairs, but the cost function uses `distance`, which assigns infinity. Connectedness is expressly included in equilibrium. Consequently, the auxiliary convention for `hops` cannot make disconnection economically attractive.

The edge relation used to evaluate a swap removes both orientations of the old edge and adds both orientations of the new edge. The definition contains no ownership or edge-purchase mechanism.

The formal diameter assertion is pairwise. It bounds `hops` for every pair of vertices of every eligible graph. On finite connected graphs, this is equivalent to bounding the diameter.

*Source.* `question.md`, lines 3–11. `SimpleGraph`, `Walk`, `hops`, `distance`, `cost`, `Connected`, `edge`, `cut`, `swapped`, `Legal`, `Equilibrium` and `PolylogDiameter`, lines 30–95.

## 3. An incentive certificate

Fix a legal deviation and write $G^-=G-uv$.

### 3.1. Bounding the benefit of a new edge

Consider any post-swap walk from $u$ to $t$. If it avoids the new edge, it is a walk in $G^-$. Otherwise, consider its last traversal of $uw$.

If that traversal ends at $u$, the remaining suffix is a walk in $G^-$ starting at $u$. If it ends at $w$, the suffix is a walk in $G^-$ starting at $w$, and hence also a walk in $G$.

Consequently,

$$
d_{G'}(u,t)\ge
\min\{d_{G^-}(u,t),1+d_G(w,t)\}.
\tag{1}
$$

This argument accommodates repeated vertices and repeated traversals.

Fix an integer $D\ge3$, and define

$$
E_x=\{t:d_G(x,t)\notin\{D-1,D\}\}.
$$

Whenever $t\notin E_u\cup E_w$,

$$
1+d_G(w,t)\ge D\ge d_G(u,t).
$$

Deletion cannot shorten an old route. Equation (1) therefore gives

$$
d_{G'}(u,t)\ge d_G(u,t).
$$

Every strict saving must come from an exceptional destination of $u$ or $w$.

### 3.2. Measuring the opportunity cost of deletion

Define the witness set

$$
W_{uvw}=\left\{t:
\begin{array}{l}
d_G(u,t)=D,\\
d_G(w,t)\ge D,\\
\text{there is no length-}D\text{ walk from }u
\text{ to }t\text{ in }G^-
\end{array}\right\}.
$$

For every witness, both alternatives in (1) cost at least $D+1$.

Indeed, deletion cannot reduce the original distance $D$, and the witness condition rules out attaining $D$ after deletion. The alternative using the new neighbor costs at least $1+D$.

The swap therefore increases distance to every witness by at least one.

A convenient sufficient condition for the deletion requirement is that every length-$D$ walk from $u$ **to the specified destination $t$** begins with $uv$.

For example, in the cycle on eight consecutively numbered vertices, take $u=0,v=1,w=6,t=3$. Both original relevant distances equal three. Every shortest route from $0$ to $3$ begins with $01$. Replacing $01$ by $06$ raises that distance to four, while saving one step in reaching $6$.

### 3.3. Aggregation

Suppose the original diameter is at most $B$. For a connected post-swap graph, the preceding comparisons imply

$$
c_u(G')-c_u(G)
\ge |W_{uvw}|-B(|E_u|+|E_w|).
\tag{2}
$$

Indeed, the pointwise inequality is

$$
\begin{aligned}
d_G(u,t)+\mathbf 1_{\{t\in W_{uvw}\}}
\le {}&d_{G'}(u,t)\\
&+B\mathbf 1_{\{t\in E_u\}}
+B\mathbf 1_{\{t\in E_w\}}.
\end{aligned}
$$

Each witness contributes at least one unit of loss. Every destination outside both exceptional sets contributes a nonnegative change. Any remaining destination can save at most $B$.

Summing proves (2). Overlapping exceptional sets merely enlarge the allowance for savings. The inequality also remains valid when a witness belongs to an exceptional set.

A disconnected outcome satisfies the desired cost comparison immediately because at least one destination is unreachable from $u$.

Thus uniform estimates

$$
\operatorname{diam}(G)\le B,\quad
|E_x|\le E_0,\quad |W_{uvw}|\ge L,\quad
2BE_0\le L
\tag{3}
$$

certify equilibrium, provided the original graph is connected and the witness estimate holds for every legal deviation.

*Source.* `split_swapped_walk`, `swapped_walk_bound`, `OffBand`, `Witness`, `blocks_of_first_edge`, `witness_loss`, `no_saving_in_band` and `pointwise_comparison`, lines 107–200. `no_gain_of_counts`, `Certificate` and `equilibrium_of_certificate`, lines 248–282.

## 4. The quantitative objective

Let $q$ be a large prime, put $p=\lfloor q/2\rfloor$, and let $k=pq$. The construction introduces an error allowance $Q\ge1$, with

$$
q\ge16384Q^4,\qquad q^2\le3k.
\tag{4}
$$

Its objective is to obtain a connected graph of order $n$ and an integer distance parameter $D\ge3$ satisfying

$$
\begin{aligned}
\operatorname{diam}(G)&\le3Q,\\
|E_x|&\le\frac{40Q^2n}{k}
&&\text{for every }x,\\
|W_{uvw}|&\ge\frac{qn}{32Qk}
&&\text{for every legal }(u,v,w).
\end{aligned}
\tag{5}
$$

The maximum aggregate savings allowance in (2) is then

$$
2(3Q)\frac{40Q^2n}{k}
=\frac{240Q^3n}{k}.
$$

The witness bound covers this whenever

$$
q\ge32\cdot240Q^4=7680Q^4,
$$

which follows from (4).

The formal certificate uses integer counts. One may take

$$
E_0=\left\lfloor\frac{40Q^2n}{k}\right\rfloor,
\qquad
L=\max\{1,2(3Q)E_0\}.
$$

For a nonempty graph, the scaled witness inequality

$$
qn\le32Qk|W_{uvw}|
$$

proves both that every legal deviation has at least one witness and that it has at least $2(3Q)E_0$ witnesses.

### 4.1. Realization of the distance parameter

The distance $D$ must also be realized. A lower bound on the number of witnesses conditional on a legal deviation could otherwise be vacuous.

Condition (4) implies $40Q^2<k$. Hence, for every source $u$ in a nonempty graph satisfying (5),

$$
|E_u|<n.
$$

There is some $w$ in the distance band, so

$$
d_G(u,w)\ge D-1\ge2.
$$

In particular, $w\ne u$ and $uw\notin E$. Connectedness supplies a neighbor $v$ of $u$, for instance the first vertex after $u$ on a shortest route to $w$. Thus $(u,v,w)$ is a legal deviation.

Its positive witness count produces a destination $t$ with

$$
d_G(u,t)=D.
$$

This establishes the required nonvacuity and gives

$$
D\le\operatorname{diam}(G).
$$

The construction below supplies nonempty graphs of arbitrarily large order. Consequently, the positivity hypothesis used in this argument is available.

*Source.* `ScaledCounts`, `ScaledCounts.legal`, `ScaledCounts.certificate` and `ScaledCounts.equilibrium_and_distance`, lines 308–400. `Room`, `Room.sparse`, `Room.target_budget`, `Room.band_budget` and `Room.surviving_budget`, lines 8116–8230. `Regions.uniform_counts`, lines 8302–8316.

## 5. A finite-field building block

Take $F=\mathbb F_q$ and a subset $S\subset F$ of size $p$.

A layer consists of the $q^2$ field points and one additional vertex for each $a\in S$. Distinct field points $x,y$ are adjacent when

$$
x_2+y_2=x_1y_1.
\tag{6}
$$

The additional vertex indexed by $a$ connects to every point with first coordinate $a$. Points in selected fibers are called **ports**. There are $k=pq$ per layer.

Three elementary incidence properties drive the construction.

1. Before removing loops, $x$ has exactly one incident point in fiber $a$, namely
   $$
   (a,x_1a-x_2).
   $$

2. Two points with distinct first coordinates have a unique common incident point. Its first coordinate is
   $$
   z_1=\frac{x_2-y_2}{x_1-y_1}.
   $$

3. Distinct points in the same fiber have no common incident field point. In a selected fiber, the additional vertex supplies their common neighbor.

For the second property, subtracting the two incidence equations determines $z_1$, and either equation then determines $z_2$.

In particular, a port and a distinct nonadjacent field point have a unique two-step route within their layer. For an additional vertex and a port outside its fiber, the unique intermediate point follows from the first property.

### 5.1. Two layers

Take two layers indexed by $b\in\{0,1\}$. Across layers, connect points in the same unselected fiber, and connect every additional vertex to every additional vertex in the opposite layer.

Ports have no cross-layer neighbors.

Every nonport can reach any specified port in either layer within two steps. For example, a field point in an unselected fiber can cross to the unique point in that fiber incident to the desired opposite-layer port. An additional vertex can cross to the additional vertex belonging to the desired port's fiber.

A port can reach all same-layer ports within two steps. Opposite-layer ports are at distance exactly three. A three-step route uses the two additional fiber vertices, while a route of length at most two is impossible because neither port has a cross-layer neighbor.

The diameter is at most five. Choose a port in the first vertex's layer. The first vertex can reach it within two steps, and the second vertex can reach it within three.

### 5.2. Scalar projection and forced edges

Choose a bijection from a common label set $I$, of size $k$, to the ports of each layer. The two bijections can differ.

Form a scalar graph by identifying the two ports of each label. Every actual walk projects to a scalar walk of the same length. Consequently, scalar distances provide lower bounds on actual distances.

The projection forgets which of the two ports was used. That information must be retained separately whenever a proof concerns an actual first edge.

For an oriented edge $xy$, consider the set $\operatorname{near}(y)$ of labels of ports adjacent to $y$. There are between $p-1$ and $q$ such labels. Distinct vertices in the same layer share at most one adjacent port.

Suppose a candidate label $j\in\operatorname{near}(y)$ has scalar distance two from $x$. The port at $j$ in the layer of $y$ is accessible from $x$ in two steps through $y$.

The incidence properties and the cross-layer adjacency rules make this intermediate vertex unique. Every length-two walk from $x$ to that particular output therefore begins with $xy$.

More generally, at scalar distance two, each accessible output has exactly one intermediate vertex. A nonport source can reach either output within two steps. A port source can reach only the output in its own layer within that budget.

These properties furnish the initial supply of destinations capable of protecting individual edges.

*Source.* `Incident`, `incident_in_fiber`, `common_exists`, `common_unique` and `port_two_step`, lines 497–625. `crossAdj`, `layer_via_port`, `cross_via_port`, `via_node`, `to_node_two_iff`, `opposite_ports`, `to_node_three` and `walk_five`, lines 829–1008. `unique_at_scalar_two`, `near_bounds`, `near_inter` and `forced_first`, lines 1243–1332.

## 6. Recursive assembly

### 6.1. The structure of a piece

A **piece** consists of an actual graph on a vertex set $V$, a scalar graph on a vertex set $W$, a projection

$$
\pi:V\longrightarrow W,
$$

and boundary maps

$$
P:I\times\{0,1\}\longrightarrow V,
\qquad
\lambda:I\longrightarrow W.
$$

The following structural conditions are maintained throughout the construction.

- Both boundary maps are injective.
- The projection is surjective.
- Each scalar boundary label has exactly its two designated actual ports as preimages,
  $$
  \pi^{-1}(\lambda(i))
  =\{P(i,0),P(i,1)\}.
  $$
- Scalar adjacency is exactly the image of actual adjacency. For $a,b\in W$,
  $$
  a\sim_{\mathrm{sc}} b
  \quad\Longleftrightarrow\quad
  \exists x,y\in V,\quad
  \pi(x)=a,\ \pi(y)=b,\ x\sim y.
  $$

The last condition implies that every actual walk projects to a scalar walk of the same length. It also implies that the two actual ports of one label cannot be adjacent, since such an edge would project to a scalar loop.

The exact boundary fibers have a further role. When pieces are joined, every possible scalar starting child of a projected actual vertex must correspond to an actual starting representation of that vertex. This is essential when checking competing routes from junctions.

A piece's parameter $R$ is a boundary transmission length. It differs from the usual graph-theoretic radius.

Its geometric conditions consist of a diameter cap, scalar separation of distinct boundary labels by at least $R-1$, and a transmission rule $T$ satisfying

$$
d(P(i,b),P(j,T(b)))\le R
\qquad(i\ne j).
$$

Initially $R=2$, the diameter cap is five, and $T$ is the identity.

*Source.* `Piece`, `proj_adj`, `proj_walk`, `no_edge_within_label`, `Geometry` and `scalar_connected`, lines 4032–4092. `Projection.ReflectsPorts`, `lift_start` and `ready_of_starts`, lines 2515–2561.

### 6.2. Gluing and transmission

Take $k$ children indexed by $I$. Permute their boundary labels. Child $i$ reserves position $i$ for the parent's boundary. For $i\ne j$, identify

$$
P_i(j,b)\equiv P_j(i,1-b).
\tag{7}
$$

Here $\equiv$ denotes identification of vertices. The scalar construction makes the corresponding identification without bits.

Each child embeds injectively in the quotient. Every edge originates in a child, and every vertex has at most two child representatives.

If each child contains $m$ vertices, the parent contains between $km/2$ and $km$.

The quotient construction preserves the structural conditions of a piece.

The following diagram distinguishes the different roles played by ports.

```text
Original two-layer child i
│
├── Port at position i
│   └── Reserved outer port of the parent
│
└── Port at position j ≠ i, bit b
    └── Identified with child j's port (i,1−b)
        └── Internal junction of the parent


Recursive scalar assembly

    child i, label j  ≡  child j, label i


Final regional assembly

    region i, copy a, outer port (j,b)
                       ≡
    region j, copy b, outer port (i,a)

    These two representations form one external junction.
```

A vertex can therefore be a boundary port of a child and an interior vertex of its parent. The distinction is especially important in the initial degree and clean-transition counts.

A direct boundary transmission through children $i,j$ produces output

$$
T(1-T(b))=1-b
$$

for either possible child rule, identity or complementation. Thus every assembled piece uses bit complementation.

Impose an orientation condition on the permutations. For every distinct $i,j$, at least one of the two scalar segments from a reserved position to their common junction must have length at least $R$.

A direct scalar route between the two reserved outer labels then costs at least

$$
R+(R-1)=2R-1.
$$

An indirect shortest route between those outer labels has at least three transitions between distinct labels, costing at least

$$
3(R-1)\ge2R-1
$$

for $R\ge2$.

Hence the new transmission parameter is $2R$, with scalar separation at least $2R-1$. The diameter cap at most doubles because any two children share a junction.

*Source.* `Assembly.paired`, `inc_injective` and `two_children`, lines 1525–1615. `node_card_lower`, line 3117. `Oriented` and `combined_separation`, lines 1894–1899 and 2012–2037. `Piece.combine_geometry`, lines 4300–4311.

### 6.3. Cleanliness and flexibility

A transition between boundary labels $i,j$ is **clean** if its scalar distance is at least $R$ and every actual route of length at most $R$ between their ports obeys the bit rule $T$.

In particular, geometry and cleanliness together imply that the prescribed transmission has length exactly $R$.

A transition is **flexible** if every input-output bit combination is accessible within $R$.

Cleanliness and flexibility are incompatible. For a fixed input bit, a clean transition permits just the prescribed output within the transmission budget, while a flexible transition permits both.

For $R\ge4$, two clean constituent transitions yield a clean parent transition. Flexibility of either constituent transition suffices for flexibility of the parent.

To see the first assertion, observe that an indirect reduced shortest scalar route between reserved outer labels costs at least

$$
3(R-1)>2R
$$

when $R\ge4$. In the clean case the direct pair already costs the full budget. A positive excursion returning to the same junction would exceed it. Within the budget, only the direct pair remains. Their scalar lower bounds and bit rules determine both its length and its output.

For flexibility, the other constituent transition can follow its prescribed transmission. The flexible constituent permits the choice of intermediate or final bit needed to obtain either output.

The radius-two assembly requires separate detour tests before cleanliness can be inferred.

*Source.* `BitRule` and `Flexible`, lines 2243–2248. `Piece.Clean`, `Flex`, `clean_reverse`, `flex_reverse`, `clean_not_flex` and `clean_distance`, lines 4103–4148. `combine_flex`, `clean_of_clear` and `combine_clean`, lines 4313–4366.

### 6.4. Shortest routes to reserved outer labels

To protect an oriented edge, one must exclude competing routes.

The relevant classification concerns a shortest **scalar** walk from a specified starting representation in child $i$ to the **reserved outer label of child $j$**. The starting child is specified by requiring a positive first segment in that child.

The restriction on the destination is important. It ensures that the final segment connects distinct boundary labels whenever the walk enters child $j$ from another child.

Decompose the shortest walk into child segments. A positive excursion returning to the same scalar junction could be removed. Thus the intervening transitions of a shortest walk connect distinct labels.

Suppose $i\ne j$. The classification has three relevant possibilities.

1. A direct route passes through the junction of $i$ and $j$.
2. An indirect route passes through one intermediate child $l$, with segment lengths $r,s,t$ satisfying
   $$
   r\ge1,\qquad s,t\ge R-1.
   $$
3. A longer sequence of child changes costs at least
   $$
   1+3(R-1).
   $$

For $R\ge2$, an indirect route of length strictly below $2R$ must therefore have segment lengths

$$
1,\ R-1,\ R-1.
$$

For $R\ge4$, an indirect route of length at most $2R$ begins within two steps of its first junction, and at least one subsequent transition is shorter than $R$. If the initial segment has length two, both subsequent transitions are shorter than $R$.

These assertions concern reserved outer destinations. An arbitrary interior destination in child $j$ need not satisfy the final $R-1$ lower bound.

### 6.5. Transferring the classification to actual walks

For a scalar starting representation, the condition `Clear` requires distinct starting and destination children, full lower bounds of $R$ on both direct segments, and exclusion of competing indirect routes within $2R$.

The condition `Ready` requires `Clear` at every scalar starting representation of the projected actual source.

The exact boundary fibers established in §6.1 allow these scalar starts to be checked through the actual starting representations.

Under `Ready`, every scalar walk to the chosen outer label costs at least $2R$. Consider an actual walk of length at most $2R$ with a specified first edge. Its projection is therefore scalar-optimal. The marked route decomposition can now be applied while preserving the actual first edge.

The result is a direct actual route consisting of two length-$R$ segments, with the appropriate actual bit at their junction.

At a shared source, the two representations start with opposite bits. The bit rules on the admissible direct transitions distinguish their possible outputs. Choosing the output associated with the desired starting child eliminates the competing start. An inherited first-edge condition then forces the desired edge within that child.

At an interior source belonging to a single child, the bijective transmission rule in the destination child allows the desired intermediate bit to be recovered from the chosen final bit.

This order of reasoning prevents scalar projection from introducing a spurious first edge. In particular, the argument never assumes that an arbitrary scalar walk lifts to an actual walk with an arbitrarily chosen first edge.

*Source.* `Leads`, line 1730. `Optimal`, lines 1901–1903. `route_cases`, `short_route` and `short_or_tied`, lines 1988–2084. `NoDetour`, `Clear`, `no_detour_large`, `outer_clear` and `no_detour_two`, lines 2366–2459. `Ready` and `ready_of_starts`, lines 2552–2561. `Projection.marked_direct`, lines 2674–2698. `first_of_unique`, `first_at_single`, `first_at_join` and `first_at_outer`, lines 2736–2825. `Piece.combine_entry`, lines 4909–4966.

## 7. The complete induction invariant

Fix a sufficiently large integer $K$, and define

$$
R_h=4\cdot2^h,\qquad a_h=K^hX.
$$

The first doubling of the finite-field building block produces stage zero. At a given stage abbreviate $R_h=R$ and $a_h=a$.

### 7.1. Scalar and actual exceptions

For an actual source $x$ and boundary label $j$, distinguish the following conditions.

- **Scalar shortness**
  $$
  d_{\mathrm{sc}}(\pi(x),\lambda(j))<R.
  $$

- **Very short scalar access**
  $$
  d_{\mathrm{sc}}(\pi(x),\lambda(j))<R-1.
  $$

- **Actual shortness**
  $$
  \exists b\in\{0,1\},\qquad d(x,P(j,b))<R.
  $$

Actual shortness implies scalar shortness. The converse is unnecessary and cannot generally be inferred from projection.

An **interior source** is an actual vertex that is not a boundary port of the current piece. An access failure occurs when an interior source cannot reach both outputs of a specified label within $R$.

A row allowance counts exceptional labels for a fixed actual source. A column allowance $b$ means at most $bm/k$ exceptional actual sources for a fixed label, where $m$ is the piece's order.

Both kinds of allowance are needed. The row estimates control the number of problematic destinations visible from a fixed source. The column estimates control the number of problematic sources or targets associated with a specified boundary label.

### 7.2. Geometry, counts and edge lists

The stage invariant maintains the structure of a piece, scalar separation at least $R-1$, transmission by bit complementation, and the following estimates.

| Quantity | Required bound |
|---|---:|
| Actual diameter | $\le a$ |
| Scalar-short row and column allowances | $aq$ |
| Very-short row and column allowances | $a^3$ |
| Access-failure row and column allowances | $a^3$ |
| List length for each oriented edge | $\lfloor q/a\rfloor$ through $q$ |
| Actual-shortness overlap allowance | $a^3$ |
| Actual order | $\le q^{2h+6}$ |

For each oriented edge $xy$, there is a list $L_{xy}$ of boundary labels. Every listed label $j$ has scalar distance exactly $R$ from $x$.

To state the entry conditions precisely, define

$$
\operatorname{FirstStep}_R(x,y;t)
$$

to mean that every length-$R$ walk from $x$ to the specified destination $t$ begins with $xy$.

Equivalently,

$$
\begin{aligned}
\forall z,\quad
&xz\in E\ \land\
\text{there is a length-}(R-1)\text{ walk from }z\text{ to }t\\
&\hspace{35mm}\Longrightarrow z=y.
\end{aligned}
$$

The entry conditions depend on the source.

- If $x$ is interior, both outputs at $j$ are accessible within $R$, and
  $$
  \exists b\in\{0,1\},\qquad
  \operatorname{FirstStep}_R(x,y;P(j,b)).
  $$

- If $x=P(i,b)$, the transition $i\to j$ is clean, and
  $$
  \operatorname{FirstStep}_R(x,y;P(j,T(b))).
  $$

The destination in each first-edge assertion is essential. Walks from $x$ to other destinations may begin along different incident edges.

The formal definition `Entry` expressly excludes scalar shortness. Accessibility of the relevant actual output supplies the opposite inequality, so the scalar distance is exactly $R$. This also ensures that the first-edge requirement has an actual length-$R$ walk to which it applies.

The overlap condition is

$$
\left|\left\{j\in L_{xy}:
\exists b,\ d(z,P(j,b))<R\right\}\right|
\le a^3
\qquad(z\ne y).
\tag{8}
$$

The exclusion $z\ne y$ concerns actual vertices. A different actual vertex with the same scalar image as $y$ remains subject to (8). This distinction becomes essential when the prospective new neighbor is tested against the old edge's list.

For the final assembly, a stronger entry condition, `BothEntry`, requires scalar distance at least $R$ and

$$
\forall b\in\{0,1\},\qquad
d(x,P(j,b))\le R
\quad\text{and}\quad
\operatorname{FirstStep}_R(x,y;P(j,b)).
$$

Thus either output can be selected while preserving the desired first edge.

*Source.* `FirstStep`, lines 2235–2236. `Piece.Short`, `ActualShort`, `Miss` and `actual_short_implies_short`, lines 4094–4115. `AccessMiss`, lines 3808–3810. `Piece.Bounds`, lines 4187–4196. `Interior`, `Entry`, `BothEntry`, `entry_distance`, `Overlap`, `GoodList` and `Listed`, lines 4686–4788.

### 7.3. The supply of transitions

A second invariant supplies the transitions needed for subsequent placements. Write $s=\mathrm{seed}$, $\rho=\mathrm{rows}$, and let $o$ be a designated label.

| Supply | Stage zero | Later stages |
|---|---:|---:|
| Clean labels in every row | $\ge k/\rho$ | $\ge k/\rho$ |
| Clean labels in row $o$ | $\ge k/(4s)$ | $\ge k/(64s)$ |
| Flexible labels in row $o$ | $\ge k/s$ | $\ge3k/4$ |

These are inequalities on integer counts, expressed in Lean by clearing denominators.

The two types of supply have different functions. Clean transitions control competing routes and preserve first-edge requirements. Flexible transitions ensure access to specified outputs and later allow many destinations to be reached from external junctions.

The formal induction maintains both the quantitative stage invariant and the supply invariant. The intermediate placement tests must establish sufficient clean pairs and flexible pairs for the next stage, in addition to the numerical and edge-list estimates.

*Source.* `Supply`, `Supplied`, `Stage` and `IntermediateTests`, lines 8484–8535. `Construction.HasStage` and `CanAdvance`, lines 8994–9007. `Piece.build_supply` and `build_stage`, lines 8562–8616.

### 7.4. Propagating the counting estimates

Write $b,v$ for child scalar-short and very-short allowances, $r,\delta$ for access-failure row and column allowances, and $H$ for the inherited overlap allowance.

For fixed $i$, an incoming short transition occurs at destination $j$ if position $i$ in child $j$ is at scalar distance below $R$ from that child's reserved position $j$.

Let $t$ bound the number of these destinations for every $i$. Let $z$ bound the required intersections between short rows, incoming transitions and unpruned edge lists. Suppose also that

$$
b^2\le ek.
$$

A short parent route to a reserved outer label arises from one of four causes.

1. The destination is the starting child's reserved label.
2. The initial direct segment is short.
3. The final direct segment is short.
4. An indirect shortcut is available.

A very short route requires the starting-child case, a very short initial segment, or two short direct segments. The indirect alternative in §6.4 cannot be very short.

Counting rows and columns separately gives the parent allowances

$$
\begin{aligned}
b'&=\max\{2(1+2b+t),\,2(1+2b+ev)\},\\
v'&=\max\{2(1+v+z),\,2(1+v+e)\}.
\end{aligned}
\tag{9}
$$

For the row estimate, separation at $R\ge4$ permits at most one scalar boundary label within one step of a specified source. Two different such labels would be connected by a scalar walk of length at most two, contradicting separation by at least three.

Thus indirect shortcuts contribute at most one short transition row per starting representation. There are at most two starting representations.

For a fixed destination column, an indirect shortcut selects at most $b$ intermediate labels, then at most $b$ starting children, then at most $vm/k$ nearby sources per child. Its contribution is at most

$$
b^2vm/k\le evm.
$$

For the very-short column, the two-short-segment alternative contributes at most

$$
b\cdot\frac{bm}{k}\le em.
$$

Passing to the parent column normalization costs a factor of two because the parent order is at least $km/2$.

The access-failure allowances become

$$
r'=r+2,\qquad \delta'=2(1+\delta).
\tag{10}
$$

An interior source in a child inherits its access exceptions, with an additional possible exception for that child's own reserved position.

A junction source has two starting representations with opposite bits. Toward a third child, these representations allow the two possible final outputs through ordinary transmission. Hence a junction source can fail to reach both outputs only toward one of its two containing children.

For a fixed destination column, such a junction failure can be represented in the destination child itself.

Finally, the inherited overlap allowance becomes at most

$$
H'=H+v'+2+6z.
\tag{11}
$$

The accounting for actual shortness requires particular care.

First charge the labels admitting short actual access within the edge's own child. The inherited overlap bound charges these at most once, for a total of $H$.

For the remaining labels, charge any very short parent scalar access to $v'$. If an actual route is shorter than $2R$ and the parent scalar distance is at least $2R-1$, its projection is scalar-optimal. The marked classification then preserves its actual starting edge.

Each of the at most two starting representations contributes at most

- one coincident destination index,
- $z$ short initial segments in a different child,
- $z$ short final segments,
- $z$ actual indirect shortcuts.

This gives $H+v'+2(1+3z)$, as asserted.

*Source.* `InShort`, `actualBypass`, `Bypass`, `Cause` and `DeepCause`, lines 3164–3218. `actual_causes`, lines 3280–3320. `one_near` and `bypass_large`, lines 3341–3364. `short_row_count`, `very_short_row_count`, `actual_overlap`, `bypass_column_count`, `short_column_count` and `very_short_column_count`, lines 3388–3549. `miss_port`, `miss_internal` and `miss_causes`, lines 3833–3869. `combine_bounds_large`, lines 4419–4442. `combine_overlap`, lines 5153–5212.

### 7.5. Retaining forced-edge lists

Consider an edge $xy$ in child $g$, with inherited list $L$.

For a candidate destination $j$, the condition `Pass` requires the following for every starting representation of $x$ in a child $i$.

- The child $i$ differs from $j$.
- The final transition in child $j$, from position $i$ to its reserved position, is clean.
- If $i\ne g$, the initial transition in child $i$, from position $g$ to position $j$, is clean.

The initial transition in child $g$ is already controlled by the inherited entry.

The intersection condition `SparseOn` requires the unpruned list to meet every short row in a different child in at most $z$ positions, and every incoming short-transition set in at most $z$ positions.

Suppose $J_0$ positions in $L$ pass the transition tests and

$$
\lfloor q/a\rfloor\le cJ_0
\tag{12}
$$

for a fixed reciprocal retention rate $c$.

Possible tying detours must still be removed. At most two starting representations need examination. Each has at most $v$ intermediate labels within two scalar steps, since $R\ge4$. For each such label, a short middle transition or a short final transition removes at most $z$ entries apiece.

The total loss is therefore at most

$$
2v(z+z)=4vz.
$$

A possible return through the edge's own child $g$ is handled by the inherited entry and the passing conditions. It requires no additional intersection estimate against the original list in that same child.

After these exclusions, `ready_of_pass` establishes `Ready`. The marked direct-route argument of §6.5 and the inherited entry give the desired first-edge property for the retained entries.

Set

$$
b=aq,\qquad v=z=e=H=a^3,\qquad t=caq.
$$

The inequality $b^2\le ek$ follows from $q^2\le3k$ and $a\ge3$.

The required retention margin is

$$
J_0\ge \left\lfloor\frac q{Ka}\right\rfloor+4a^6.
\tag{13}
$$

Indeed, (12) gives $J_0\ge q/(2ac)$ for the permitted scales. Taking $K\ge16c$ and using $ca\le Q$, $a^3\le Q$ and $q\ge16384Q^4$ gives

$$
\frac q{Ka}\le\frac q{4ac},
\qquad
4a^6\le\frac q{4ac}.
$$

The retained list therefore meets the next-stage requirement. Restricting the list preserves its overlap estimates.

The same scale inequalities absorb (9)–(11) into the next-stage allowances. For example,

$$
v'\le 2(1+2a^3),
$$

and hence

$$
H'\le a^3+2(1+2a^3)+2+6a^3
=11a^3+4
\le(Ka)^3.
$$

The scalar-short estimates and the access-failure estimates are similarly absorbed. The diameter cap becomes at most $2a\le Ka$.

The new actual order is at most

$$
kq^{2h+6}\le q^{2(h+1)+6}.
$$

Together with the supply estimates proved below, this completes the deterministic induction step.

*Source.* `Pass`, `Obstruction`, `AtRisk`, `ready_of_pass`, `SparseOn`, `obstruction_count`, `risk_count`, `combine_overlap`, `combine_good_list` and `combine_listed`, lines 5031–5259. `Window`, lines 8351–8353. `Window.retention`, lines 8430–8467. `uniform_build`, `build_supply` and `build_stage`, lines 8541–8616.

## 8. Existence of simultaneous placements

The remaining problem is to choose permutations satisfying the required tests simultaneously. The proof uses finite counting, with probability as shorthand for proportions of admissible assignments.

The placement of one label affects the positions available to other labels. Several later tests also depend on sets determined by earlier observations. The sampling arguments explicitly control these dependencies.

### 8.1. Sampling under restrictions

A placement plan specifies free positions, an outgoing subset of those positions, short labels and prescribed pools.

A free position accepts any regular label. It accepts a short label only if outgoing. A prescribed position accepts only labels in its designated regular pool.

Let $D_0$ be a set of already exposed positions and $f$ a desired amount of exchange slack. Let $\mathcal H$ denote the set of short labels.

For a prescribed position $i$, its competing positions are the prescribed positions whose pools intersect its own. Write $\operatorname{crowd}(i)$ for this set.

The sufficient capacity inequalities are

$$
\begin{aligned}
f+|D_0|+|\mathcal H|
&\le|\mathrm{outgoing}|,\\
f+|D_0|+|\operatorname{crowd}(i)|
&\le|\mathrm{pool}(i)|
\qquad(i\text{ prescribed}).
\end{aligned}
$$

The first inequality ensures that enough unexposed outgoing positions carry regular labels. The second ensures that enough labels from a prescribed pool remain available outside exposed and competing positions.

These conditions support both the construction of admissible permutations and the exchanges used in the counting arguments.

Suppose at least $f$ valid exchange partners remain and the conditioning event is preserved by the admissible exchanges. Reversible counting gives

$$
\Pr(\sigma(i)\in T)\le |T|/f
\tag{14}
$$

at an unexposed position $i$.

Each assignment contributing to the event has at least $f$ admissible exchanges, while an inverse exchange must identify one of at most $|T|$ labels.

For a free position and a specified eligible label that remains available throughout the conditioning event, three reversible exchanges give probability at least

$$
\frac{f^2}{k^3}.
$$

The first obtains a regular label at the queried position. The second arranges that the label there can be accepted at the desired label's current position. The third completes the exchange.

The first two stages have at least $f$ choices each, and each of the three inverse exchanges has at most $k$ choices.

If at least $m_0$ eligible labels in a set remain available in every conditioned assignment, summing the corresponding counts gives the lower bound

$$
\frac{m_0f^2}{k^3}.
\tag{15}
$$

The available labels may differ across assignments. The double-counting proof accommodates this variation.

*Source.* `Plan.Allows`, lines 9559–9575. `crowd`, `Capacity`, `arrange_short`, `arrange`, `upper_match`, `lower_match` and `lower_set`, lines 9641–9999.

### 8.2. Tail estimates and successive avoidance

For indicators $H_i$ with total $Z$, expansion of

$$
\prod_i(1+\mathbf1_{H_i})=2^Z
$$

gives

$$
\Pr(Z\ge m_0)\le
\exp\left(\sum_i p_i-m_0\log2\right)
\tag{16}
$$

if each conditional hit probability is at most $p_i$ given any subset of other hits.

Indeed, expanding the product reduces its expectation to sums of probabilities of intersections. The conditional hypotheses bound each such intersection by the product of the corresponding $p_i$. Therefore

$$
\mathbb E[2^Z]\le \prod_i(1+p_i)
\le\exp\left(\sum_i p_i\right),
$$

and the upper tail follows.

For the lower tail, require conditional hit probabilities at least $p_i$ given any subset of other failures. Apply the expansion to failure indicators, using $2-p_i\le2e^{-p_i/2}$. This gives

$$
\Pr(Z\le m_0)\le
\exp\left(-\tfrac12\sum_i p_i+m_0\log2\right).
\tag{17}
$$

Successive avoidance requires a further conditioning level. A candidate survives when all its blockers are absent. If each of at most $L_0$ blockers has conditional probability at most $\varepsilon\le1/2$, even after conditioning on specified other candidate failures and already avoided blockers for this candidate, its survival probability is at least

$$
(1-\varepsilon)^{L_0}\ge e^{-2L_0\varepsilon}.
$$

In particular, if $4L_0\varepsilon\le c_0$, this probability is at least $2^{-c_0}$. Equation (17) then controls the number of survivors.

The conditioning safeguards are essential. An unconditional estimate on an individual blocker would give insufficient information about survival after other observations.

In the formalization, the estimates are cardinality inequalities with denominators cleared. Empty conditioning events cause no division by zero.

*Source.* `Steps`, `moment_bound`, `upper_tail` and `lower_tail`, lines 10085–10246. `avoid_many`, `exposure` and `survival_tail`, lines 12620–12720.

### 8.3. The first doubling

Use a cyclic orientation with at least $\lfloor k/3\rfloor$ outgoing positions per child. One such orientation sends each position to the next $\lfloor k/3\rfloor$ positions in a cyclic ordering. Since $2\lfloor k/3\rfloor<k$, no pair is directed both ways.

In each of its two layers, child $i$ pins port label $i$ at the reserved position and sends adjacent port labels only to outgoing positions.

This prevents reciprocal scalar shortcuts. The two layer permutations in each child can be sampled separately. The exchange slack is

$$
f=\lfloor k/16\rfloor,\qquad q^2\le96f.
$$

Write

$$
d_0=\left\lfloor X/4096\right\rfloor.
$$

The proof controls two families of events. The first consists of intersection and shortcut estimates, collected in `AllPairs`. The second concerns retention of sufficiently many forced-edge candidates.

#### Intersection estimates

For each relevant pair of local representatives, `PairTests` imposes three bounds.

1. Neighboring port lists from different children or different layers intersect in at most $1+3d_0$ positions.
2. A neighboring port list meets a specified incoming short-transition set in at most $2+3d_0$ positions.
3. When the actual comparison vertex differs from the actual second endpoint of the edge in the assembled graph, at most $4096d_0$ positions in the list admit the specified actual indirect shortcut.

The same-layer contribution for distinct vertices is controlled by the incidence bound of one.

For the third test, suppose the list comes from $y$ in child $g$, and the comparison vertex is $w$ in child $i$. A short actual bypass must start with an actual edge from $w$ to a port.

For a prospective destination $j$, let its entrance set consist of those intermediate children $l$ satisfying

$$
l\in\operatorname{near}_i(w),\qquad
l\ne j,
$$

for which the scalar transition in child $l$ from position $i$ to position $j$ is short.

An upper-tail estimate bounds the size of each relevant entrance set by $1+3d_0$, outside a small exceptional event.

A destination is eligible for the final resampling test only after imposing

$$
j\in\operatorname{near}_g(y),\qquad
j\ne g,\qquad j\ne i,\qquad
j\notin\operatorname{near}_i(w),
$$

together with that entrance-set bound.

The excluded indices $g,i$ cost at most two positions. The intersection with $\operatorname{near}_i(w)$ is separately bounded.

For an eligible destination, resampling its layer permutation preserves the starting rows and the entrance sets. In particular, the destination row cannot itself be one of the possible first-exit rows.

The last short transition can therefore be tested by a valid conditional exchange argument. Its probability is bounded by summing the contributions from the possible entrances and the two layers.

Combining the exceptional positions and the eligible bypasses gives the third bound. In the numerical comparison used in Lean, the relevant total is bounded by

$$
2+(1+3d_0)+3\cdot192(1+3d_0)
\le4096d_0.
$$

The list estimates recover the necessary scalar row estimates by double counting.

For example, put $z_0=2+3d_0$. Every incoming short set $T$ meets each neighboring port list in at most $z_0$ positions. Each label in $T$ occurs in at least $p-1$ neighboring port lists in one layer. Hence

$$
|T|(p-1)\le kz_0,
\qquad
|T|\le2qz_0.
$$

A scalar short row consists of a possible coincidence together with neighboring port lists of at most two actual representatives. Its intersection with the relevant incoming set is therefore bounded by $1+2z_0$.

For scalar bypasses, the middle and last transitions form an already controlled row intersection for each possible first junction. There are at most $2q+1$ possible scalar first exits, giving an upper bound of

$$
(2q+1)(1+2z_0).
$$

The choice of $d_0$ absorbs these bounds into the initial placement tests.

#### Preparing candidates without conditioning on global success

Fix an oriented edge $xy$ in child $g$. Let $g'$ denote a possible second starting child, allowing $g'=g$ when the source has only one starting representation.

Partition the admissible arrays according to their starting rows $(\sigma_g,\sigma_{g'})$, including both layer permutations in each of those rows.

Consider one such fiber. If it contains no assignment satisfying both `AllPairs` and the specified starting-child condition, it contributes nothing to the joint event of interest.

Otherwise, choose a representative satisfying the required pair and starting-child conditions. At this representative the incidence and intersection estimates identify a common candidate set $T$ and a common set $L_0$ of possible one-step exit rows, with

$$
q/4\le |T|\le q,\qquad |L_0|\le6q.
$$

The candidate set starts from $\operatorname{near}_g(y)$. It excludes both possible starting indices and all scalar one-step exit rows from the starting representations.

The intersection estimates bound the loss in forming this set by

$$
2+4(1+3d_0).
$$

Since the original neighboring port list has size at least $p-1$, the selected scales leave at least $q/4$ candidates.

The candidate and exit sets are disjoint. Every candidate has full initial scalar distance from every starting representation.

These conclusions depend only on the fixed starting rows once the sets have been constructed. They hold throughout the admissible fiber.

The subsequent survival estimates are taken over **the entire admissible fiber with those starting rows fixed**. The global event `AllPairs` is not imposed as a resampling condition. Its failure probability is charged separately.

This distinction ensures that intermediate and destination rows remain available for the required exchanges.

#### Early and late detours

The four-step budget requires special care. An indirect route can use one-step intermediate transitions, including two consecutive such transitions.

First exclude a one-step middle connection from every possible early exit to the candidate. Each early blocker has conditional probability at most $4q/f$. The starting index can have at most two values, and either layer may supply the connection.

There are at most $6q$ early exit rows. The resulting avoidance cost is bounded independently of $q$, since

$$
4(6q)(4q)=96q^2\le9216f.
$$

During these exchanges, the starting positions, the reserved position and the positions of previously failed candidates are protected. This preserves the nested conditioning needed for (17).

Next enumerate possible final entrances. For each intermediate child $k'$, its predecessor set consists of the starting children and those early exits permitting a one-step transition into $k'$ from a starting position.

Summing the predecessor-set sizes gives at most

$$
2k+(6q)(2)(2q)\le26q^2.
$$

Starting rows, candidate rows and early exit rows are charged outright when defining the forbidden final entrances.

For all remaining rows, a weighted upper-tail estimate bounds the number that can supply a relevant one-step continuation toward the candidate. If the predecessor set of row $k'$ has size $r_{k'}$, its two layers contribute a combined probability bound of $2r_{k'}q/f$.

The sum of these bounds is at most

$$
\frac{2q}{f}\,26q^2
\le4992q.
$$

The upper-tail test uses the allowance $5000q$ and excludes an outcome with at least $15000q$ such rows.

Adding back the charged rows gives at most $15010q$ forbidden final entrances per candidate, except on an event of sufficiently small probability.

The early survivors and their forbidden entrance sets are determined without using the candidate destination rows. One can therefore partition again according to these observations and resample a surviving candidate's destination row.

Each final one-step blocker has conditional probability at most $2q/f$. Within that row, fixing the reserved position and the previously examined entrances preserves the nested avoidance conditions.

The second avoidance cost is bounded by

$$
\frac{4(15010q)(2q)}{f}
\le8\cdot15010\cdot96.
$$

These two tests suffice for the scalar detour condition at radius two.

To see why, consider a possible indirect route within four steps. An initial one-step exit followed by a one-step connection to the candidate is excluded by the early test. If a longer first segment or middle transition is used, the budget can force a one-step final segment. The late test excludes that final segment from every remaining possible entrance. A route with an additional intermediate child must use four one-step segments, which is also covered by the predecessor and late-entrance tests.

Both avoidance stages retain a fixed positive fraction. Choosing $s$ sufficiently large gives at least

$$
\lfloor q/s\rfloor
$$

entries per oriented edge.

More explicitly, let

$$
e_0=9216,\qquad c_0=8\cdot15010\cdot96.
$$

Writing $m_0=\lfloor q/s\rfloor$, the two successive lower-tail estimates are supported by

$$
4\left(2\cdot2^{e_0}
\left(2\cdot2^{c_0}(m_0+d_0)+d_0\right)\right)\le q.
$$

This follows from $d_0\le m_0$ and

$$
s\ge40\cdot2^{e_0}2^{c_0}.
$$

For each edge, the failure event bounded through this argument is the intersection of `AllPairs` with insufficient retention. Taking the union over possible second starts and then over edges gives a bound for this joint event.

If $F_0=65537^2$, the two aggregate failure estimates used in the proof are

$$
\Pr(\neg\mathrm{AllPairs})<\frac1{8F_0}
$$

and

$$
\Pr(\mathrm{AllPairs}\land
\neg\mathrm{Retained})<\frac1{8F_0}.
$$

The sum is less than $1/(4F_0)$. This leaves room for the flexibility requirement.

#### Initial clean and flexible supplies

Each outer port retains at least $p-1$ distinct neighbors inherited from its original base layer.

These neighbors were ports in the original child. After assembly they are internal junctions. The injective embedding of the child preserves their distinctness and adjacency to the reserved outer port.

Indeed, the assembled piece has scalar separation at least three between its distinct outer labels. Its outer boundary ports cannot themselves be adjacent to one another.

Fix an outer port and consider its outgoing oriented edges. Their forced-edge lists are disjoint. If a label belonged to two of these lists, its prescribed accessible output would have to force two different first edges on every length-four walk to that output. Such a walk exists by transmission and cleanliness, giving a contradiction.

Hence each row has at least

$$
(p-1)\lfloor q/s\rfloor\ge k/(4s)
$$

clean destinations for the selected scales. Here $p-1\ge p/2$ and $\lfloor q/s\rfloor\ge q/(2s)$.

Flexibility comes from a separate trial. Fix a designated row $o$ and a destination $j\ne o$.

For each input bit, seek a route using one step in the starting child, one step in an intermediate child and at most two steps in the destination child. Two junction bit reversals give the output complementary to that supplied by ordinary direct transmission.

For each input bit there are at least $\lfloor q/4\rfloor$ possible intermediate children. Each has continuation probability at least $1/(8192q)$ under the relevant resampling conditions.

Finite counting gives a success proportion of at least $1/65537$ for one bit. The argument counts assignments still awaiting a successful continuation and compares them with assignments possessing a successful entrance.

The two bit trials use disjoint intermediate-layer coordinates. The second trial preserves the first successful entrance. Joint success therefore has probability at least $1/F_0$.

Averaging over destinations supplies an admissible assignment satisfying the high-probability estimates with at least $k/(4F_0)$ successful flexibility trials in row $o$.

Taking $s\ge4F_0$ supplies the required $k/s$ flexible destinations.

#### Establishing stage zero

The base piece has scalar-short allowances $4(q+2)$, very-short allowances $2$, and zero access-failure allowances.

The first doubling has separate counting estimates because its children have transmission length two. The incoming, intersection and bypass tests above give the following bounds after assembly.

| Quantity | Initial assembled bound |
|---|---:|
| Transmission length | $4$ |
| Diameter | $10$ |
| Scalar-short allowances | $Xq$ |
| Very-short allowances | $4X$ |
| Access-failure allowances | $2$ |
| List length | $\lfloor q/s\rfloor$ through $q$ |
| Actual overlap allowance | $4X+2(1+(1+X)+(X+X))$ |

For example, the special scalar column estimate uses

$$
[4(q+2)]^2\le432k
$$

at the permitted field sizes.

The first list bound follows from the neighboring port intersections, the special actual bypass estimate, and the very-short parent allowance.

Since $X\ge K\ge65536$ and $s\le X$, these estimates imply the stage-zero requirements of §7.2. The order is at most $q^6$, and the clean and flexible supplies establish §7.3.

*Source.* `directed_slots`, lines 10340–10387. `LayerPlacement` and `layer_capacity`, lines 10425–10447. `link_mass`, `gate_count`, `through_mass`, `trial_mass` and `choose_flexible`, lines 10977–11218. `incoming_of_list_hits`, `row_hits_of_list_hits`, `bypass_of_row_hits` and `first_tests_of_core`, lines 11285–11418. `Entrances`, `entrances_fixed`, `Testable`, `entrance_tail` and `bypass_final_tail`, lines 12065–12212. `bypass_from_tests`, `PairTests`, `AllPairs` and `pair_tail`, lines 12213–12305. `all_pairs_budget` and `first_of_rare_retention`, lines 12364–12383 and 12492–12528. `early_survival`, `late_survival`, `initial_of_survival` and `retention_budget`, lines 12891–13103. `pred_sum`, `final_size`, `fresh_fixed_tail` and `final_size_tail`, lines 13185–13405. `Prepared` and `Prepared.tail`, lines 13441–13594. `options_size`, `prepare`, `edge_retention`, `retention_arithmetic` and `first_tests_exists`, lines 13788–13986.

For the deterministic initial counts, see `piece_bounds` and `first_piece_bounds`, lines 4529–4628. `entry_port_unique` and `clean_row_of_lists`, lines 4821–4865. `first_flexible`, `first_entry`, `first_good_list`, `first_port_degree` and `first_clean_count`, lines 5270–5467. `FirstTests`, `first_lists_of_tests`, `seed_clean_arithmetic`, `first_size` and `first_stage`, lines 8631–8812.

### 8.4. Subsequent doublings

The later assemblies must preserve the two supply quotas while leaving enough positions available for edge-list sampling.

Pin the designated child label $o$ at each reserved position,

$$
\sigma_i(i)=o.
$$

Write $C(i)$ for the child labels clean from $i$, and $F_o$ for the flexible labels from $o$.

The placement schedule uses a symmetric relation $\mathcal R$ whose row sizes lie between $t$ and $2t$, where

$$
t=
\begin{cases}
\lfloor k/(32s)\rfloor,&h=0,\\[2mm]
\lfloor k/(512s)\rfloor,&h\ge1.
\end{cases}
\tag{18}
$$

The symmetric relation may include the diagonal. Its row sizes are counts of potential positions before the diagonal and special positions are treated.

A separate asymmetric relation $U_{\mathrm{mid}}$ directs outgoing positions into a set $D_{\mathrm{mid}}$ of size $\lfloor k/8\rfloor$. Each row has at least $\lfloor k/32\rfloor$ such positions before exclusions.

Short labels other than the pinned label can be placed only at free outgoing positions. Prescribed pools are filtered to exclude these short labels.

#### Ordinary rows

For distinct $i,j$, both different from $o$, with $\mathcal R(i,j)$, prescribe

$$
\sigma_i(j)\in C(o),
\qquad
\sigma_j(i)\in C(o).
$$

Both constituent transitions are clean, so their parent transition is clean.

An ordinary row may lose its diagonal position and the designated column $o$. Thus the guaranteed number of clean partners is

$$
t-2.
$$

The numerical conditions ensure

$$
\rho(t-2)\ge k.
$$

This establishes the ordinary-row quota.

#### The designated row at the first advance

At the advance from stage zero, every off-diagonal position in $\mathcal R(o,\cdot)$ receives a clean prescription in the designated row. Its reverse position in column $o$ also receives a clean prescription.

This supplies at least $t-1$ clean partners, and the scale conditions give

$$
64s(t-1)\ge k.
$$

For each $j\ne o$ outside $D_{\mathrm{mid}}$ and outside $\mathcal R(o,\cdot)$, prescribe

$$
\sigma_j(o)\in F_o.
$$

Flexibility of this constituent transition supplies flexibility of the parent transition between $o$ and $j$.

The number of positions left after excluding $o$, $D_{\mathrm{mid}}$ and the designated symmetric row is at least

$$
k-1-\lfloor k/8\rfloor-2t\ge 3k/4.
$$

This establishes the stronger designated flexibility quota for stage one.

#### The designated row at later advances

The later symmetric schedule alone cannot supply the designated clean quota. Indeed,

$$
2t\le\frac{k}{256s}<\frac{k}{64s}.
$$

The proof instead transfers the existing clean and flexible pools through the permutation of row $o$.

Define

$$
C^*=\{j:\sigma_o(j)\in C(o)\}.
$$

Since the permutation is bijective,

$$
|C^*|=|C(o)|.
$$

Also $o\notin C^*$, because $\sigma_o(o)=o$ and a positive-length clean transition from a label to itself is impossible.

Prescribe cleanliness in the reverse position $\sigma_j(o)$ for every $j\ne o$, subject to at most one exception described below.

Every $j\in C^*$ with a clean reverse prescription supplies two clean constituent transitions. Thus the designated clean supply is transferred in full unless the exceptional position belongs to $C^*$.

For flexibility, define

$$
F^*=\{j\ne o:\sigma_o(j)\in F_o\}.
$$

Every $j\in F^*$ supplies a flexible parent transition through row $o$. Since the diagonal is excluded,

$$
|F^*|=|F_o\setminus\{o\}|\ge |F_o|-1.
$$

If $4|F^*|\ge3k$, the flexibility quota already holds and every reverse prescription can remain clean.

Otherwise, designate a partner $j_*\ne o$. Prescribe

$$
\sigma_{j_*}(o)\in F_o
$$

and require the label assigned at $\sigma_o(j_*)$ to lie outside $F_o$. This creates one additional flexible partner distinct from every member of $F^*$.

To protect cleanliness, the forward assignment must also satisfy

$$
\sigma_o(j_*)\in C(o)
\quad\Longrightarrow\quad
64s\bigl(|C(o)|-1\bigr)\ge k.
\tag{19}
$$

Thus the exceptional reverse prescription can remove a clean partner only if the old clean pool has enough slack to absorb that loss.

There are enough labels satisfying these restrictions. A flexibility deficit implies

$$
4|F_o|<3k+4.
$$

If the clean pool has no spare member, then

$$
64s\bigl(|C(o)|-1\bigr)<k.
$$

The complement of the flexible pool is therefore large, and in the binding clean case only a small further fraction must be excluded. The formal counting argument supplies at least $8t$ possible labels before filtering out short labels.

The designated row consequently retains both quotas,

$$
|C_{\mathrm{parent}}(o)|\ge \frac{k}{64s},
\qquad
|F_{\mathrm{parent}}(o)|\ge\frac{3k}{4}.
$$

The one-position repair prevents an accumulating loss of flexibility over successive heights.

#### Capacity of the intermediate schedule

The numerical conditions give $t\ge4$ and $4096t\le k$. Let the exchange slack be $f=\lfloor k/b_0\rfloor$, with $b_0$ chosen so that $f\le t$.

Every prescribed pool has at least $8t$ labels before filtering. The number of prescribed positions in one row is at most $2t+2$, and at most $f$ labels are removed by the short-label restriction.

Consequently, the remaining pool has size at least $8t-f$, while

$$
2f+2+(2t+2)\le 8t-f.
$$

This supplies the pool capacity required by §8.1, including the allowance for previously exposed positions.

For ordinary retention, fix two possible starting rows $g,g'$. Exclude the designated index, the repair index, both starting indices and the symmetric neighborhoods of both starts. At most $4+4t$ positions are lost.

The remaining outgoing positions number at least

$$
\lfloor k/32\rfloor-4-4t\ge6f.
$$

The forward positions are free in both starting rows. A destination row among these positions either leaves the necessary reverse positions free or prescribes cleanliness there. The restriction to $D_{\mathrm{mid}}$ is useful here because it excludes the first-advance flexibility prescriptions that would interfere with ordinary retention.

These estimates provide the exchange capacity and the eligible positions needed in the next subsection.

*Source.* `symmetric_mask`, lines 15377–15381. `Layout`, `layout_exists`, `price`, `Abundant` and `available`, lines 15444–15559. `deficit`, `spare`, `bonus` and `bonus_many`, lines 15561–15609. `Layout.sendFlex`, `lock`, `offer` and `rules`, lines 15646–15661. `sites`, `site_count`, `site_free`, `incoming_clean` and `pool_capacity`, lines 15691–15754. `Realized.others`, `column`, `first_clean`, `first_flex`, `keep_clean`, `keep_flex` and `next`, lines 15795–15945.

### 8.5. Simultaneous edge-list tests at later stages

Fix a sufficiently large constant $b_0$, and take exchange slack

$$
f=\lfloor k/b_0\rfloor.
$$

The schedule leaves enough free outgoing positions and enough unused labels in each prescribed pool to support the exchange arguments.

#### Choosing the inherited lists before sampling

There is a dependence issue concerning the identity of an oriented edge after placement.

A boundary permutation transports the graph of a child. Consequently, a particular edge $xy$ of a placed child may correspond to different original edges under different sampled permutations.

The proof deals with this issue before sampling. Let

$$
\mathcal A=\{(x,y)\in V^2:x\sim y\}
$$

be the oriented edges of the original piece. For every $e\in\mathcal A$, choose one good list $L_e$ using the stage invariant.

This produces a fixed family of lists with

$$
|\mathcal A|\le m^2,\qquad
\lfloor q/a\rfloor\le |L_e|\le q.
$$

All probabilistic tests are imposed simultaneously on this fixed family.

If $\tau_g$ is the vertex permutation induced by the placement of child $g$, a placed oriented edge $xy$ corresponds to

$$
e=(\tau_g(x),\tau_g(y))\in\mathcal A.
$$

Its placed list is

$$
\{j:\sigma_g(j)\in L_e\}.
$$

Only after selecting a successful placement does the proof substitute this sampled edge identity. The simultaneous bounds already cover every possible original edge.

Thus the union bound does not rely on selecting a favorable list after observing the sampled placement.

#### The three retention tests

For a fixed inherited list and possible starting rows $g,g'$, the following three successive tests suffice.

1. Place sufficiently many list labels at eligible outgoing positions in the edge's starting row $g$.
2. If there is an alternative starting row $g'\ne g$, retain positions with a clean initial transition from its entrance label.
3. In each surviving destination row $j$, require clean final transitions from both possible starts.

The first test can use a fixed subset of $f$ eligible outgoing positions. Every list label is eligible there, including a short label. Before the first hit, a missed position consumes no label in $L_e$. Only the pinned position might already use one, so at least $|L_e|-1$ list labels remain available. See `available_after_misses` and `query_lower` (10281–10329).

The second exposure preserves the first selection because it modifies a different row. When there is only one starting row, this requirement is vacuous.

For the third test, the surviving set is determined by the starting rows. Its members differ from both starting indices. Resampling a selected destination row therefore preserves the entire surviving set.

The two final cleanliness tests within that destination row are handled by fixing the first match before testing the second, or by recognizing that the two positions coincide.

There is a further dependence issue when an alternative starting row exists. Its entrance label is itself determined by a sampled permutation. The proof establishes the retention estimate for every possible entrance label before substituting the sampled value.

The resulting simultaneous tests quantify over every original edge, every pair of possible starting rows and every entrance label.

#### The retention threshold

Put

$$
\eta=(2b_0)^3,\qquad
d_1=a^2,\qquad
m_1=\left\lfloor\frac{\lfloor q/a\rfloor}{c}\right\rfloor.
$$

Here $\eta$ is a reciprocal probability bound. Indeed, $k\le2b_0f$, so

$$
\frac{f^3}{k^3}\ge\frac1{\eta}.
$$

A clean match at an eligible position has probability at least $1/\eta$ under the required conditioning. Two clean matches in a destination row have joint probability at least $1/\eta^2$.

To keep track of the successive lower-tail requirements, define

$$
N(x)=2\eta(x+d_1),
\qquad
N_2(x)=2\eta^2(x+d_1).
$$

A sufficient list length for the three successive tests is

$$
N\bigl(N(N_2(m_1))\bigr)+1.
$$

The additional unit accommodates the pinned position in the first sampling test.

Expanding gives

$$
\begin{aligned}
N\bigl(N(N_2(m_1))\bigr)+1
={}&8\eta^4(m_1+d_1)\\
&+4\eta^2d_1+2\eta d_1+1\\
\le{}&14\eta^4(m_1+d_1)+1.
\end{aligned}
$$

Thus the explicit sufficient inequality is

$$
\boxed{
14((2b_0)^3)^4
\left(
\left\lfloor\frac{\lfloor q/a\rfloor}{c}\right\rfloor+a^2
\right)+1
\le\lfloor q/a\rfloor.
}
$$

The scale choices in §10 guarantee this inequality. In particular, they give $a^2\le m_1$ and $c\ge28\eta^4+1$, whence

$$
14\eta^4(m_1+a^2)+1
\le(28\eta^4+1)m_1
\le cm_1
\le\lfloor q/a\rfloor.
$$

Each of the three lower-tail tests has failure proportion at most $2^{-a^2}$. Their combined failure proportion is therefore at most

$$
3\cdot2^{-a^2}.
$$

On success, more than $m_1$ positions survive. In particular, their count $J_0$ satisfies the required retention inequality

$$
\lfloor q/a\rfloor\le cJ_0.
$$

#### Upper-tail tests

Upper-tail estimates simultaneously control incoming short transitions, intersections with short rows in other children, and intersections with short final segments.

For the incoming tests, rows whose values have already been used to determine the tested set are charged separately. In particular, when a set of queried positions depends on row $g$, the test first fixes that row and removes the exceptional indices $g$ and the queried column index.

The numerical parameters used for the incoming and intersection estimates are

$$
P_0=2b_0aq,\qquad Z_0=6b_0a^2.
$$

The relevant inequalities include

$$
\begin{aligned}
k(aq)&\le P_0f,\\
(aq)^2&\le Z_0f,\\
2+3P_0&\le caq,\\
2+3Z_0&\le a^3.
\end{aligned}
$$

Together with (14) and (16), these give the required incoming and intersection allowances.

The number of tests is bounded using the stage order estimate and the bound $|\mathcal A|\le m^2$. The scale choices in §10 make the total exceptional proportion smaller than one.

There is consequently a single placement satisfying all intermediate geometric, list, retention and supply requirements. Applying the deterministic induction step in §7 produces the next stage.

*Source.* `rows_adaptive_lower`, lines 14171–14192. `Eligible`, `Joint`, `Site`, `Route`, `need`, `needPair` and `listFloor`, lines 14313–14332. `clean_mass`, `joint_mass`, `outgoing_few`, `clean_few`, `cross_few` and `incoming_few`, lines 14356–14560. `Batch.retention_tail`, lines 14608–14673. `Controls`, `Room`, `charge_bound` and `controls_tail`, lines 14709–14886. `ofPools`, `listFloor_bound` and `room_of_uniform`, lines 14948–15024. `placed_tests`, `placed_sparse` and `placed_pass`, lines 15257–15316. `Numeric` and `numeric`, lines 16105–16205. `Aligned.Arc`, `Lists`, `arc_bound`, `lists_exist`, `stage_room` and `edge_tests`, lines 16369–16422. `choose_intermediate` and `advance_of_rates`, lines 16465–16534.

### 8.6. Summary of the sampling dependencies

The following table records the principal conditioning steps. Each row describes the information held fixed during the corresponding local counting argument.

| Test | Information held fixed | Coordinates available for resampling |
|---|---|---|
| Initial neighboring-list intersections | The comparison list and any required pinned positions | A different child or layer permutation |
| Initial entrance count | The source row and its neighboring port list | Eligible intermediate-layer permutations |
| Initial actual bypass | The starting rows and the eligible entrance sets | The candidate's destination-layer permutation |
| Initial edge preparation | The one or two complete starting rows | All other admissible rows |
| Early detour avoidance | Starting rows, protected indices and prior failure observations | An eligible early-exit layer |
| Final-entrance count | The predecessor sets determined by early rows | Rows outside the starts, early exits and candidates |
| Late detour avoidance | The early survivors and all forbidden entrance sets | Surviving candidates' destination rows |
| Later-stage list placement | The family of original oriented-edge lists | The edge's starting row |
| Alternative-start cleanliness | The first selection and a fixed possible entrance label | The other starting row |
| Final constituent cleanliness | The surviving positions determined by the starting rows | Each selected destination row |
| Cross-copy intersections | The distinct comparison copy and the family of original lists | The relevant row of the edge copy |

The formal argument separately proves that each resampling operation preserves its required conditioning event. In particular, the use of a good representative to prepare an initial fiber does not impose global success as a subsequent conditioning event.

## 9. Closing the construction

After stage $\ell\ge1$, perform one final doubling, obtaining transmission length

$$
M=2R_\ell.
$$

There are $k+1$ regions. Each contains two pieces on a common carrier of order $m$, with separately chosen arrays of child placements. The construction transports the child graphs under boundary permutations so that different placements can be represented on this common carrier.

Every region labels its $k$ other regions bijectively. For convenience, write the name of a region in place of its corresponding boundary label.

The external identification is

$$
P_{i,\alpha}(j,\beta)
\equiv P_{j,\beta}(i,\alpha).
\tag{20}
$$

It exchanges the copy index and the port bit.

A vertex internal to a final copy has one regional representation. A vertex at an external junction has two.

Writing $J=k+1$, the resulting graph has order satisfying

$$
Jm\le n\le 2Jm.
\tag{21}
$$

The upper bound counts all representatives. The lower bound follows because every vertex has at most two representatives.

If the diameter cap in each copy is $A_0$, the graph has diameter at most $3A_0$. Two different regions communicate directly through a junction, and different copies of the same region can communicate through another region.

The scale conditions give $A_0\le Q$, so the graph is connected and

$$
\operatorname{diam}(G)\le3Q.
$$

This connectivity argument uses the individual diameter caps. Flexibility will provide a sharper upper bound for the destinations used in the distance-concentration argument.

*Source.* `Regions.paired`, lines 5515–5519. `Regions.node_card_le`, line 5571. `Regions.cap`, lines 5686–5706. `Regions.node_card_lower`, lines 6525–6537. `Piece.turn`, `turn_port` and `turn_interior`, lines 7399–7416. `RegionIndex`, lines 7773–7820.

### 9.1. The triple schedule

Suppose the source is an external junction between $i$ and $l$, and consider a target in a specified copy of a third region $j$.

A sufficient condition for reaching this target within $2M$ is that at least one of the two starting copies offers a flexible transition toward $j$, and that the target has the necessary access from the corresponding entrance.

Indeed, flexibility permits the source to choose the output bit specifying the desired target copy. The target can then be reached within a further $M$ steps.

The construction guarantees this flexibility condition simultaneously through a schedule on unordered triples of regions.

#### The outgoing relation for the closing step

The closing step constructs a fresh asymmetric outgoing relation $U_{\mathrm{fin}}$ on the $k$ positions, with

$$
|U_{\mathrm{fin}}(g)|\ge\lfloor k/3\rfloor
$$

for every row $g$.

One can again use the cyclic construction from §8.3.

The intermediate relation in §8.4 guarantees only $\lfloor k/32\rfloor$ outgoing positions. That smaller guarantee would leave too little capacity for the final flexible prescriptions. The closing step uses the stronger degree bound in both its sampling and capacity arguments.

#### Prescriptions on unordered triples

For each triple, choose one exempt region. In each of the two nonexempt regions, prescribe flexibility in every direction outside $U_{\mathrm{fin}}$ between the relevant labels.

Asymmetry ensures that at least one of the two directions is available for this purpose. Flexibility of one constituent transition makes the corresponding parent transition flexible.

A small fraction of triples are marked. Their exempt regions receive clean prescriptions in both directions between the relevant labels. An unmarked exempt region leaves both directions available for ordinary sampling.

The sampling space assigns to each unordered triple a choice among its three regions and an auxiliary mark coordinate. The number of possible mark coordinates is

$$
p_0=\lfloor b_0/128\rfloor,
$$

and one coordinate designates a marked triple.

Fix

$$
f=\lfloor k/b_0\rfloor.
$$

The required balance conditions ensure all of the following.

- Every row encounters at most $1536f$ marked triples.
- For every pair of possible starting children, at least $f$ positions satisfy the configuration required for ordinary retention.
- For every starting child, at least $f$ positions satisfy the configuration required for external retention.

For ordinary retention, the candidate direction from the edge's starting child must be outgoing. The two relevant triples must leave the edge region exempt and unmarked, so the necessary positions in that region remain free.

For external retention, the candidate direction must again be outgoing. Its triple must be marked with the competing starting region exempt.

#### Existence of a balanced schedule

A ticket is uniform over the three possible exemptions and the $p_0$ mark coordinates.

A particular region is exempt and unmarked with probability

$$
\frac{p_0-1}{3p_0}\ge\frac16.
$$

A particular region is exempt and marked with probability

$$
\frac1{3p_0}.
$$

The probability of a mark, irrespective of the exemption, is $1/p_0$.

For fixed starting indices, tests for different candidate destinations use disjoint sets of triple coordinates. A single ordinary test may read the same coordinate twice when its two starting indices coincide. In that event, the two requirements agree.

The finite counting estimates therefore give an ordinary success probability of at least $1/36$ per eligible candidate and an external success probability of at least $1/(3p_0)$.

The numerical schedule conditions include

$$
\begin{aligned}
k&\le512fp_0,\\
2\cdot36(f+a^2)+2&\le\lfloor k/3\rfloor,\\
2\cdot3p_0(f+a^2)+2&\le\lfloor k/3\rfloor.
\end{aligned}
$$

These inequalities are available because $a^2\le f$, $b_0$ is sufficiently large, and $p_0=\lfloor b_0/128\rfloor$.

The expected marked count in a row is at most $512f$. The upper-tail estimate controls the threshold $1536f$. The two lower-tail estimates guarantee the required ordinary and external position counts.

A union bound over the rows and starting-index pairs establishes the existence of a balanced schedule.

#### Capacity of the final schedule

The balanced schedule must also leave enough labels and positions for the constrained permutations.

Let $\mathcal H$ be the short-label set from the pinned label $o$, excluding $o$ itself. The local short-row estimate and the numerical scale conditions give

$$
|\mathcal H|\le aq\le f.
$$

Let $\mathcal L_g$ be the prescribed positions of a fixed row $g$.

A nonexempt flexible prescription occurs only outside the outgoing relation. Thus an outgoing position can be prescribed only through a marked exemption.

At most $1536f$ outgoing positions are lost. Consequently,

$$
|\mathrm{free\ outgoing}|
\ge\lfloor k/3\rfloor-1536f,
$$

and

$$
\boxed{
|\mathcal L_g|
\le k-\lfloor k/3\rfloor+1536f.
}
$$

The numerical choice $b_0\ge262144s$ implies

$$
262144sf\le k.
$$

In particular, $k\ge262144f$ and $f\ge1$. The free outgoing positions therefore satisfy

$$
\lfloor k/3\rfloor-1536f
\ge2f+2+|\mathcal H|,
$$

which is sufficient for the outgoing capacity condition.

For the prescribed pools, the required inequality after filtering is

$$
2f+2+|\operatorname{crowd}(j)|
\le|\mathrm{pool}(j)|.
$$

Consider the two types of prescription separately.

**Clean prescriptions.** The designated clean pool has size at least

$$
|C(o)|\ge\frac{k}{64s}\ge4096f.
$$

Clean and flexible pools are disjoint. Consequently, only competing clean prescriptions need to be charged, and their number is at most $1536f$.

Filtering out short labels removes at most $f$ labels. The available clean pool therefore has size at least $4095f$, while

$$
2f+2+1536f\le4095f.
$$

**Flexible prescriptions.** The designated flexible pool has size at least $3k/4$. After filtering out short labels, its size is at least

$$
\frac{3k}{4}-f.
$$

For a flexible prescription, the number of competitors is bounded by the total number of prescribed positions. Hence it suffices to verify

$$
2f+2+k-\lfloor k/3\rfloor+1536f
\le\frac{3k}{4}-f.
$$

Equivalently, it suffices that

$$
\lfloor k/3\rfloor-\frac{k}{4}
\ge1539f+2.
$$

The left side is at least $k/12-1$. Since $k\ge262144f$ and $f\ge1$, this inequality holds with ample room.

The two pool inequalities and the outgoing inequality establish the required simultaneous sampling capacity. The larger outgoing degree of the closing step is essential to the displayed flexible-pool comparison.

The balanced schedule is selected before the final arrays of permutations.

*Source.* `Regions.external_upper`, lines 5731–5742. `FlexCover`, lines 6640–6645. `directed_slots`, lines 10340–10387. `free_pair`, `SeparateKeys` and `probes_lower`, lines 16618–16658. `Ticket`, `Draw`, `marked`, `openAt` and `cleanAt`, lines 16756–16762. `separate`, `triple_space`, `Inside`, `Outside`, `Balanced`, `light_tail`, `inside_tail`, `outside_tail` and `draw_exists`, lines 16847–17068. `lock`, `offer`, `Balanced.free_count`, `Balanced.lock_count`, `Balanced.white_crowd` and `Balanced.pools`, lines 17085–17219. `Balanced.schedule` and `closing_exists`, lines 17290–17369.

### 9.2. Two distinct retention requirements

Every oriented edge in a final copy originates in one of its children. Start with its inherited unpruned list $L$.

The final construction requires separate retention tests according to whether the source is a reserved boundary port of that child.

Write $R=R_\ell$, $a=a_\ell$, and

$$
\mathrm{lo}=\left\lfloor\frac q{Ka}\right\rfloor.
$$

#### Interior source in the final copy

Suppose the source is not a reserved boundary port. It may still be a junction between two children of the final copy.

Retain positions satisfying `Piece.Pass`, including clean final transitions, and prune possible tying detours as in §7.5.

Before pruning, the required number of passing entries is

$$
\mathrm{lo}+2v(z+z).
$$

With $v=z=a^3$, the additional allowance is $4a^6$.

The resulting entry provides both outputs within $M$, with at least one output forcing the desired first edge.

#### External junction source

Suppose instead that the source is a reserved boundary port. It will become an external junction in the regional assembly.

For a candidate destination, `ExternalTest` requires two properties.

1. The final constituent transition in the edge copy is flexible and has full scalar distance $R$.
2. The competing starting copy has two clean constituent transitions.

The inherited entry in the edge's starting child supplies a clean initial transition and forces the desired edge. The flexible second transition permits either final output. Its full scalar distance prevents a shortcut.

Since the route begins at a reserved outer label and $R\ge4$, each reduced indirect scalar route costs at least $3(R-1)>2R$. Full constituent distances therefore exclude competing indirect detours within the transmission budget.

No additional detour pruning is needed in this case. The required number of external entries is simply $\mathrm{lo}$.

The edge copy supplies `BothEntry`. The competing copy supplies a clean transition.

#### Simultaneous selection

For every child edge, the two requirements are expressed conditionally on the source type. A single unpruned list supplies the overlap estimates and the starting point for either retention argument.

The distinction can be summarized as follows.

| Source in the child | Required test | Minimum count before pruning | Result |
|---|---|---:|---|
| Unreserved source | `Pass` | $\mathrm{lo}+4a^6$ | An ordinary parent `Entry` |
| Reserved port | `ExternalTest` | $\mathrm{lo}$ | Parent `BothEntry` and a clean competing transition |

The selected subsets may differ. A single constituent transition is never required to be simultaneously clean and flexible.

The triple schedule provides eligible positions for each test.

For ordinary retention, the required positions leave the relevant child directions free.

For external retention, write $g$ for the edge's starting child and $j$ for the candidate position. The schedule makes $g\to j$ outgoing and leaves it free for the inherited list. The competing region is the marked exemption, receiving clean prescriptions in both directions.

The edge region is nonexempt. Asymmetry gives $\neg U_{\mathrm{fin}}(j,g)$, so the reverse position $j\to g$ receives a flexible prescription. Filtering the prescribed pool removes short scalar transitions.

This produces exactly the full-length flexible final constituent and the clean competing pair required by `ExternalTest`.

The external retention estimate uses an additional outgoing-position test. Its eligible set is fixed by the balanced schedule. The same initial list-size inequality from §8.5 supplies sufficient entries.

The numerical margin in `ClosingTests` is strong enough to imply both conditional requirements in `FinalTests`. The deterministic construction `grid_lists` then handles the two cases separately.

*Source.* `Piece.DoubleClean`, `OneFlexible`, `FullFlexible` and `both_of_full_flexible`, lines 7723–7763. `ExternalTest` and `external_destination`, lines 7882–7918. `FinalTests`, `internal_destination` and `grid_lists`, lines 7954–8024. `ClosingTests` and `closing_final_tests`, lines 8825–8854. `Batch.extra_tail`, lines 14823–14840. `Balanced.schedule`, lines 17290–17357. `Selected.external` and `Selected.closing_tests`, lines 17684–17739.

### 9.3. Dependence across final copies

The global witness argument requires intersections between an unpruned list in one copy and a scalar-short row in another copy.

The copies may use different permutations. Their labels are therefore compared using common destination-region names, with the diagonal omitted.

As in §8.5, choose a list for every original oriented edge before sampling the final arrays. These lists are common inputs to the local retention tests and the cross-copy intersection tests.

For distinct copies $c_1,c_2$, fix the complete placement of copy $c_2$. Its relevant scalar-short row now determines a fixed set of positions in copy $c_1$. Resampling the appropriate row of $c_1$ preserves that set.

The cross-copy estimate can consequently be obtained by the same conditional upper-tail argument as a local intersection estimate.

There is a technical issue concerning the size of the tested set. Before proving that the final placements satisfy their short-row bounds, one cannot assume that an arbitrary sampled copy already has a sufficiently small short row.

The proof handles this by testing the truncated predicate

$$
T'(\tau,j)=
\bigl(|T(\tau)|\le Kaq\bigr)\land T(\tau,j),
$$

where $T(\tau)$ is the relevant set determined by the other copy's placement $\tau$.

This predicate always has cardinality at most $Kaq$. If the original set is too large, the truncated set is empty.

The numerical conditions include

$$
Kaq\le f,\qquad
(Kaq)q\le Z_0f,
$$

where $Z_0=6b_0a^2$. Since every original list has size at most $q$, these inequalities supply the required cross-copy upper-tail estimate.

The local controls and the truncated cross-copy controls are selected simultaneously. They quantify over every original edge, every pair of distinct copies, every relevant local source representation and every child row.

The local estimates subsequently establish that every actual scalar-short row in each selected final copy has size at most $Kaq$. The truncation is therefore inactive for the selected placement.

Only at this stage is the original edge corresponding to a particular transported edge identified. Its fixed list has already passed all the necessary tests.

After retention and pruning, the resulting graph has, for each oriented edge, a final list of at least

$$
\left\lfloor\frac q{Ka}\right\rfloor
\ge\frac q{2Q}
$$

destination regions, with actual overlap allowance $Q$ in its own copy and scalar intersection allowance $Q$ in every other copy.

The common inherited list is important because restricting it to the retained subset preserves all the intersection bounds.

*Source.* `Batch.between_tail`, `family_charge` and `choose_copies`, lines 15125–15218. `Aligned.lists_exist` and `edge_tests`, lines 16369–16422. `select_all`, lines 17411–17477. `rowMask_count` and `rowMask_transfer`, lines 17570–17595. `Selected.other_intersections` and `Selected.closing_tests`, lines 17699–17739. `close_of_rates`, lines 17752–17778. `closing_controls`, lines 8860–8882.

### 9.4. Global distance concentration

Take the reference distance

$$
D=2M.
$$

For the final copies, use scalar-short allowance $b=Qq$, very-short allowance $v=Q$, and access-failure allowances $r=\delta=Q$.

Write $\nu=2Q$ for the boundary-neighborhood allowance. The number of actual vertices in any one copy lying within two scalar steps of **some** boundary label is at most

$$
\frac{\nu m}{k}.
\tag{22}
$$

This is a bound on the union of the boundary neighborhoods.

A scalar route of length at most two to a reserved outer label must stay within the child containing that reserved position, because distinct child boundary labels are separated by at least $R_\ell-1\ge3$.

Thus every such target has a representative in the corresponding child and belongs to its very-short column for the reserved label. Summing these child column bounds and using the quotient order estimate proves (22).

Exclude these boundary neighborhoods. Every remaining target is interior and requires at least three actual steps from any boundary port. Call such a target **remote**.

Fix a starting representation in region $i$, and a remote target in copy $\beta$ of region $j$. Impose the following tests.

- $i\ne j$.
- The initial scalar distance toward $j$ is at least $M-1$.
- The final scalar approach from $i$ is at least $M-1$.
- For every intermediate region $l$ accessible initially in fewer than $M-1$ scalar steps, the final scalar approach from $l$ is at least $M-1$.
- The initial and final direct scalar distances are not both below $M$.
- The required source and target access tests succeed.

Apply these tests to every starting representation.

#### Lower bound on distance

A direct route costs at least $2M-1$. Each segment costs at least $M-1$, and at least one costs at least $M$.

The indirect case requires care because a walk can cross between copies of the same regional pair several times.

A positive segment connecting different boundary labels in one copy costs at least $M-1$, by scalar separation. A positive segment returning to the same boundary label costs at least two, because the two ports of the label are nonadjacent and there are no loops.

Consider a suffix of length at most $M+1$ starting at a junction and ending at the remote target. It cannot change regional pairs and then reach the target, since

$$
(M-1)+3>M+1.
$$

It can make repeated returns within the same pair. Each positive return costs at least two.

Induction on walk length gives two useful conclusions.

**Approach from a pair containing the target region.** A short suffix starting at a junction involving the target region either finishes directly in the appropriate target copy or pays at least two extra edges before its final approach from the same regional pair.

Thus, if $s_0$ is the length of that final approach and $n_0$ is the suffix length, the repeated-return alternative satisfies

$$
n_0\ge s_0+2.
$$

**Crossing from a pair excluding the target region.** Consider a walk of length $n_0\le2M$ from a junction between regions $i,l$, both different from the target region $j$. Specify the copy containing its first edge.

Either the walk crosses through that specified copy toward $j$, with a boundary transition of length at least $M-1$ followed by its final approach, or it satisfies the repeated-crossing alternative

$$
\boxed{n_0\ge M+1+s_0.}
$$

In the latter case the final approach of length $s_0$ comes from one of the regions $i,l$.

The extra two units arise because a positive return within a regional pair costs at least two before a transition of at least $M-1$. The formal induction also covers a repeated return after the first change of regional pair.

These statements retain the actual target bit and, where required, the actual first edge.

Now consider a walk of length at most $2M$, beginning with a positive segment of length $r_0$ in its specified starting copy.

If it first enters the target region, the initial lower bound gives $r_0\ge M-1$. The remaining suffix has length at most $M+1$. The direct estimate or the extra return cost therefore applies.

Otherwise it first enters some $l\ne j$.

A direct continuation through $l$ must pay at least $M-1$ to change boundary labels. Remoteness then implies

$$
r_0+(M-1)+3\le2M
\quad\Longrightarrow\quad r_0<M-1.
$$

The intermediate-region test therefore applies and makes the final approach cost at least $M-1$.

The total is at least

$$
1+(M-1)+(M-1)=2M-1.
$$

If the repeated-crossing alternative occurs, remoteness gives

$$
r_0+(M+1)+3\le2M,
$$

again implying $r_0<M-1$.

The final approach comes from either the original region $i$ or the intermediate region $l$. Its lower bound is covered by the corresponding direct or intermediate test. Accordingly,

$$
r_0+(M+1)+s_0
\ge1+(M+1)+(M-1)>2M.
$$

Such a repeated crossing cannot improve the distance or tie a direct route within the budget.

This proves

$$
d_G(u,t)\ge2M-1.
$$

#### Upper bound on distance

For an interior source, successful access tests allow the source to reach the port specifying target copy $\beta$ within $M$. The target is accessible from the corresponding entrance within another $M$.

For an external junction source, the triple schedule guarantees a flexible transition in at least one of the two starting copies. The target access tests apply to both possible entrances. Hence the appropriate starting copy supplies the same upper bound.

Thus every target passing the tests satisfies

$$
2M-1\le d_G(u,t)\le2M.
\tag{23}
$$

#### Counting exceptional targets

Fix one starting representation and one target-copy bit.

The starting-region coincidence, very short initial access and source access failures eliminate at most

$$
(1+v+r)m
$$

target representatives.

Final approach and target access failures eliminate at most

$$
J(v+v^2+\delta)m/k.
$$

Here the $v^2$ term counts at most $v$ nearby intermediate regions, each costing a very-short target column.

Simultaneously short direct segments cost at most

$$
b\cdot bm/k\le em,\qquad e=3Q^2,
$$

using $q^2\le3k$.

There are two target-copy bits and at most two starting representations. The boundary neighborhoods are charged once per target copy.

The resulting bound is

$$
\begin{aligned}
|E_u|\le 2\Bigg[
&\frac{J\nu m}{k}\\
&+2\left((1+v+r)m+
\frac{J(v+v^2+\delta)m}{k}
+em\right)\Bigg].
\end{aligned}
$$

Since $Jm\le n$ and $k\le J$, normalization by $n/k$ gives the coefficient

$$
\begin{aligned}
2\big[\nu+2(1+v+r+v+v^2+\delta+e)\big]
&=4+20Q+16Q^2\\
&\le40Q^2.
\end{aligned}
$$

Consequently,

$$
\boxed{|E_u|\le\frac{40Q^2n}{k}}
$$

for every source $u$, as required in (5).

*Source.* `near_outer_in_child`, `near_boundary_lift` and `scaled_near_boundary`, lines 3969–4021. `Remote`, lines 5836–5839. `step_cost`, `approach`, `approach_target`, `marked_crossing` and `crossing_cases`, lines 5891–6014. `RouteBounds` and `marked_route`, lines 6023–6093. `no_shorter` and `lower_band`, lines 6134–6160 and 6306–6323. `FinalFail`, `final_fail_count`, `FlexCover`, `BandFailure`, `band_tests`, `band_failure_count` and `off_band_count`, lines 6607–6799. `bandCost`, `scale_band_total` and `Room.band_budget`, lines 7113–7166 and 8198–8205.

### 9.5. Global witnesses

Fix a legal replacement $uv\mapsto uw$. Choose a copy containing the oriented edge $uv$. Its final list contains at least

$$
\frac{q}{2Q}
$$

destination regions.

The goal is to select many targets $t$ satisfying

$$
d_G(u,t)=2M,\qquad
d_G(w,t)\ge2M,
$$

such that every length-$2M$ walk from $u$ to $t$ begins with $uv$.

#### Strengthening the lower-distance tests

The route argument in §9.4 has two versions. For distance concentration, the final approach threshold is $M-1$. For witnesses, raise the final approach threshold to $M$, including the approaches associated with very short initial access to intermediate regions.

The initial scalar threshold remains $M-1$. For the direct route, an additional condition rules out actual initial access shorter than $M$.

Under these stronger conditions, a direct route has length at least $2M$. An indirect route through a third region has length at least

$$
1+(M-1)+M=2M.
$$

A repeated crossing again incurs its positive extra cost. In particular, the repeated-crossing alternative of §9.4 has cost at least

$$
1+(M+1)+M>2M.
$$

An indirect route tying at $2M$ must therefore begin with an actual edge to a junction and then make a transition of length $M-1$ in the intermediate copy. The latter implies scalar shortness of that transition.

This is the explicit `Tie` condition. For a starting representation $x$ in copy $(i,\alpha)$, it requires some $l\ne i,j$ and bit $b$ such that

$$
x\sim P_{i,\alpha}(l,b)
$$

and the scalar transition in copy $(l,b)$ from the label of $i$ to the label of $j$ has length below $M$.

It is a necessary obstruction to the desired first-edge conclusion for an indirect route within the budget.

For the proposed replacement vertex $w$, equality at $2M$ is harmless. The lower-distance argument alone suffices. For $u$, tying indirect routes must be excluded so that every shortest walk has the intended first edge.

#### Eliminating unsuitable destination regions

Separation permits at most one boundary label adjacent to the source in the edge copy. There are at most two corresponding bits.

The cross-copy intersection bound therefore eliminates at most $2Q$ listed destinations through the tie condition.

For each representation of $w$, exclude its own region, very short scalar access to the destination region, and actual access shorter than $M$.

The first two exclusions cost at most $1+Q$ positions per representation.

For the third exclusion, if the representation lies in the edge copy, use the inherited actual overlap estimate (8). Legality implies $w\ne v$, because $uv$ is an edge and $uw$ is not. Thus the exclusion of the old second endpoint in the overlap condition is satisfied.

This argument also covers a prospective new neighbor having the same scalar image as the old second endpoint.

If the representation lies in any other copy, actual shortness implies scalar shortness, and the cross-copy intersection estimate applies.

Thus actual short access costs at most another $Q$ positions per representation. With at most two representations of $w$, the combined loss is bounded by

$$
2Q+2(1+Q+Q)=6Q+2.
$$

Condition (4) gives

$$
4Q(6Q+2)=24Q^2+8Q\le q.
$$

It therefore leaves at least

$$
\frac{q}{2Q}-(6Q+2)\ge\frac q{4Q}
\tag{24}
$$

destination regions.

#### Selecting the correct target copy

For an interior source in the edge copy, choose the target-copy bit specified by the forced output of its entry.

For an external junction, write the source as

$$
P_{i,\alpha}(l,b)=P_{l,b}(i,\alpha),
$$

with the protected edge in copy $(i,\alpha)$.

The edge copy supplies both outputs, each forcing the protected edge. The alternative starting copy $(l,b)$ has a clean transition toward the destination region $j$.

Its input bit is $\alpha$. Since its bit rule is complementation, its only possible output within $M$ is $1-\alpha$.

Choose target copy $\beta=\alpha$. Then

$$
\beta\ne1-\alpha,
$$

so the competing start cannot supply a direct route within the required initial budget.

**Example.** Suppose the source is represented by

$$
P_{i,0}(l,1)=P_{l,1}(i,0).
$$

In copy $(i,0)$, both destination outputs are available through the protected edge. In the alternative copy $(l,1)$, the input bit is zero, so cleanliness permits only output one within $M$.

Choose copy zero of destination region $j$. The edge copy can reach it through the protected edge. The competing copy cannot reach that output within $M$.

The final-approach lower bound of $M$ ensures that a longer initial route cannot tie the desired total length $2M$.

At an external junction, the tie obstruction itself is impossible. A port cannot be adjacent to another port of its own scalar label, and scalar separation excludes adjacency to a different boundary label.

The selected target-copy bit depends only on the edge entry and destination region. It is fixed before counting the individual targets in that copy.

#### Counting targets within each surviving region

In the chosen target copy exclude the following vertices.

- Vertices within two scalar steps of some boundary label.
- Vertices failing the access test from the edge region.
- Vertices with a short final approach from a starting region of $u$ or $w$, or from any region very close to one of those starting representations.

There are at most four starting representations altogether. For each, the final exclusions cost at most one short column plus $Q$ further short columns.

The total number excluded is bounded by

$$
\left[2Q+Q+4(Qq+Q^2q)\right]\frac m k
\le\frac m2.
\tag{25}
$$

For the last inequality, (4) implies

$$
16384Q^2q\le q^2\le3k.
$$

Since $Q,q\ge1$,

$$
2\bigl[2Q+Q+4(Qq+Q^2q)\bigr]
\le22Q^2q
\le k.
$$

Every remaining target is remote and has the required access from the edge region. It therefore admits a direct route from $u$ of length at most $2M$.

The strengthened lower-distance estimates give

$$
d_G(u,t)=2M,\qquad d_G(w,t)\ge2M.
$$

For $u$, the tie exclusion eliminates indirect shortest routes. Any direct shortest route must have two length-$M$ segments. The chosen output and the first-edge properties ensure that its first edge is $uv$.

Deleting $uv$ consequently destroys every length-$2M$ route from $u$ to $t$. Each remaining target is a witness.

#### Aggregation across regions

The surviving targets are interior vertices of their respective destination copies. In particular, targets counted in distinct destination regions represent distinct vertices of the assembled graph.

Combining (24) and (25) gives

$$
|W_{uvw}|
\ge\frac q{4Q}\frac m2
=\frac{qm}{8Q}.
$$

Since

$$
n\le2(k+1)m\le4km,
$$

we obtain

$$
\boxed{|W_{uvw}|\ge\frac{qn}{32Qk}.}
$$

This completes (5), and the incentive certificate proves equilibrium.

*Source.* `Tie`, `RouteBounds` and `marked_route`, lines 6023–6093. `no_tie_port` and `no_shorter`, lines 6095–6160. `ForcingRoute`, `required_of_starts`, `internal_required`, `external_required` and `witness_of_replacement`, lines 6190–6301. `Destination`, `EdgeList`, `ReplacementBad`, `TargetBad`, `destination_forces` and `destination_witnesses`, lines 6803–6915. `adjacent_region_count`, `tie_count`, `replacement_intersection`, `target_bad_count` and `witness_count`, lines 6916–7100. `Room.target_budget` and `Room.surviving_budget`, lines 8188–8230.

## 10. Growth and resolution

### 10.1. Fixing the sampling rates

All sampling rates can be chosen independently of height.

First choose $s$ sufficiently large to absorb the two initial avoidance costs and the flexibility trial. A specific choice supplied by the formal rate construction is

$$
\begin{aligned}
F_0&=65537^2,\\
e_0&=9216,\\
c_0&=8\cdot15010\cdot96,\\
s&=128+4F_0+40\cdot2^{e_0}2^{c_0}.
\end{aligned}
$$

Take

$$
\rho=2048s.
$$

Choose $b_0$ sufficiently large for the pool capacities and final schedule. The formal construction permits

$$
b_0=8\rho+262144s.
$$

Choose the retention rate $c$ and the scale multiplier $K$ by

$$
\begin{aligned}
c&=28\bigl((2b_0)^3\bigr)^4+1+(6b_0+2),\\
K&=65536+s+16c.
\end{aligned}
$$

The first term in $c$ pays for the three successive retention tests in §8.5. The final term covers the incoming-transition allowance. The choice of $K$ provides the additional factor needed for the deterministic counting recurrences and detour pruning.

The resulting constants are extremely large. Their significance is that they are fixed before the height, field order or graph order is selected.

### 10.2. Choosing heights and prime fields

For arbitrarily large admissible heights $\ell\ge1$, set

$$
X=K^{\ell+2},\qquad Q=X^6,\qquad
X^{120}\le q\le X^{240}.
\tag{26}
$$

Such prime-field orders exist without a prime-gap estimate.

Define

$$
B_h=(K^{h+2})^{120}.
$$

Given a desired lower height $L$, choose a prime $q\ge B_L$. Since $B_h$ increases without bound, there is a largest $\ell\ge L$ with $B_\ell\le q$.

Then

$$
B_\ell\le q<B_{\ell+1}\le B_\ell^2,
$$

which is exactly the required window.

Choose a subset of $\mathbb F_q$ of cardinality $\lfloor q/2\rfloor$.

These scales satisfy (4). In particular,

$$
q\ge X^{120}\ge16384X^{24}=16384Q^4,
$$

and

$$
q^2\le3\lfloor q/2\rfloor q=3k
$$

for the field sizes under consideration.

For every $h\le\ell$, they also give

$$
3\le a_h,\qquad (Ka_h)^3\le Q.
$$

Indeed,

$$
Ka_h=K^{h+1}X\le X^2.
$$

The local numerical conditions used in the later sampling arguments follow from

$$
K\le a_h,\qquad a_h^4\le q,
$$

together with $q^2\le3k$ and the fixed rate inequalities.

In particular, $a_h^4\le q$ and $c\le a_h$ imply

$$
a_h^2
\le\left\lfloor
\frac{\lfloor q/a_h\rfloor}{c}
\right\rfloor,
$$

as required by the retention calculation.

The initial simultaneous sampling budget is controlled by

$$
q^{18}<2^{\lfloor X/4096\rfloor}.
$$

The later budgets are controlled by

$$
\left(q^{4\ell+16}\right)^9<2^{a_h^2}.
\tag{27}
$$

To interpret the latter inequality, define

$$
\mathcal M=q^{4\ell+16}.
$$

The stage order bound ensures that the numbers of original vertices, oriented edges, boundary labels, final copies and relevant local representatives all lie within this common envelope.

The local union bound is controlled by $\mathcal M^7$. The final simultaneous selection, including the cross-copy intersection tests, is controlled by $\mathcal M^9$. The triple schedule has a separate existence argument within the same numerical envelope.

The logarithm of the left side of (27) grows at most quadratically in $\ell$, while $a_h^2\ge X^2$ grows exponentially. The formal numerical estimates use the fixed lower bound on $K$ to cover the permitted initial heights as well.

Thus a first-stage placement exists, all intermediate placements can be chosen in succession, and the final regional placement can be chosen at the same fixed rates.

*Source.* `radius`, lines 8336–8347. `scale`, `all_windows` and `room_of_interval`, lines 8942–8990. `prime_window`, lines 9267–9297. `unbounded_of_prime_placements`, lines 9374–9392. `first_tail_room`, lines 12402–12461. `SeedRoom` and `retention_arithmetic`, lines 13922–13940. `Numeric`, `numeric`, `scale_interval`, `envelope_tail` and `envelope_sizes`, lines 16105–16307. `rates_from_costs`, `fixed_rates` and `compatible_rates`, lines 16538–16569 and 17495–17497.

### 10.3. Diameter as a function of order

The assembled graph satisfies

$$
\ell\le k\le n\le q^{6(\ell+2)},
\tag{28}
$$

and its reference distance is

$$
D=2M=4R_\ell=16\cdot2^\ell.
\tag{29}
$$

The lower order bound establishes unboundedness. The certificate establishes equilibrium and realization of $D$.

For the upper order bound, a stage-$\ell$ piece contains at most $q^{2\ell+6}$ vertices. Each final copy uses $k\le q^2$ such children. There are $2(k+1)$ copies before the regional identifications.

Consequently,

$$
n\le2(k+1)kq^{2\ell+6}
\le q^{6(\ell+2)}
$$

at the selected scales. The formal proof uses the stated coarse exponent.

Combining (26) and (28) gives

$$
\begin{aligned}
\log n
&\le6(\ell+2)\log q\\
&\le1440(\ell+2)^2\log K.
\end{aligned}
\tag{30}
$$

Define the universal positive constant

$$
\gamma=\frac{\log2}{1440\log K+1}.
$$

Since

$$
\sqrt{1440\log K}\le1440\log K+1,
$$

equation (30) implies

$$
\gamma\sqrt{\log n}\le(\ell+2)\log2.
$$

Consequently,

$$
\boxed{
\exp(\gamma\sqrt{\log n})
\le2^{\ell+2}
\le D
\le\operatorname{diam}(G).
}
$$

Given any $N\in\mathbb N$, choose the admissible height at least $\max\{2,N\}$. By (28), the resulting graph has order at least $\max\{2,N\}$.

The constant $\gamma$ is unchanged as $N$ varies.

This proves the quantitative theorem in §1 by combining the intermediate formal results. More precisely, `product_of_field_tests` supplies the graph and scaled counts, `ScaledCounts.equilibrium_and_distance` supplies equilibrium and the realized distance, and `Rates.diameter_growth` supplies the exponential comparison.

*Source.* `closing_counts` and `closing_order`, lines 8888–8932. `HasProduct`, `close` and `product_of_field_tests`, lines 9040–9117. `Rates.logCoefficient`, `exponent`, `exponent_pos`, `order_power`, `sqrt_log_bound` and `diameter_growth`, lines 9129–9215. `refute_of_finite_tests`, lines 9231–9245.

### 10.4. The polylogarithmic claim

For every fixed $A,C>0$,

$$
\frac{\log A+C\log\log n}{\sqrt{\log n}}
\longrightarrow0.
$$

Therefore

$$
A(\log n)^C<
\exp(\gamma\sqrt{\log n})
$$

for all sufficiently large $n$.

The formalization proves this eventual comparison directly in `growth_gap`.

Since the construction supplies arbitrarily large graph orders, its diameters eventually exceed every proposed fixed polylogarithmic bound.

The precise conclusion is

$$
\boxed{
\begin{gathered}
\forall A,C\in\mathbb R_{>0},\
\forall N\in\mathbb N,\quad
\exists\,G\text{ a connected sum basic equilibrium},\\
|V(G)|\ge\max\{2,N\},\qquad
\operatorname{diam}(G)>A(\log|V(G)|)^C.
\end{gathered}}
$$

The formal theorem `resolution` states the negation of the universal all-orders bound.

The separate theorem `arbitrarily_large_counterexamples` addresses the threshold permitted in asymptotic big-O notation. Its argument can also be seen directly.

Suppose a proposed bound held above a threshold $N$. For smaller orders $n\ge2$, connectedness gives the crude uniform estimate

$$
\operatorname{diam}(G)\le n.
$$

Increasing the prefactor to

$$
A'=\max\left\{A,\frac{N}{(\log2)^C}\right\}
$$

would cover those smaller orders as well, because

$$
A'(\log n)^C\ge A'(\log2)^C\ge N>n.
$$

This would produce a universal all-orders bound, contradicting `resolution`.

The result supplies counterexamples of arbitrarily large order. It makes no claim that a counterexample exists at every sufficiently large order.

*Source.* `growth_gap`, lines 406–468. `refute_of_scaled_family`, lines 471–487. `hops_le_card_via_suffix`, lines 17784–17806. `resolution`, lines 17815–17820. `arbitrarily_large_counterexamples`, lines 17825–17851.

### 10.5. Formal dependency chain

The quantitative conclusion follows from the intermediate construction and growth declarations. The following dependencies identify how the existence obligations are discharged.

| Declaration | Role |
|---|---|
| `compatible_rates` (17495) | Fixes rates satisfying the initial, intermediate and final numerical requirements. |
| `rates_from_costs` (16538) | Constructs the rates independently of height and field size. |
| `first_tests_exists` (13944) | Supplies the initial permutation array and designated label. |
| `Aligned.lists_exist` (16378) | Fixes the inherited family of lists before sampling the later placements. |
| `advance_of_rates` (16511) | Supplies every required intermediate placement under the stage and supply invariants. |
| `closing_exists` (17358) | Constructs the final outgoing relation and balanced triple schedule with sufficient capacity. |
| `select_all` (17411) | Selects final arrays satisfying the local and truncated cross-copy tests simultaneously. |
| `close_of_rates` (17752) | Removes the truncation using the selected local controls and establishes the complete final placement. |
| `placement_goals_of_later` (13995) | Combines initial, intermediate and final placement existence. |
| `prime_window` (9267), `unbounded_of_prime_placements` (9374) | Produce arbitrarily large admissible field and height instances. |
| `first_stage` (8750), `iterate` (9016), `close` (9045) | Initialize the invariant, propagate it and construct the regional graph. |
| `product_of_field_tests` (9079) | Packages the order bounds, scaled counts and lower bound on order in terms of height. |
| `closing_counts` (8888), `Regions.uniform_counts` (8302) | Establish the uniform numerical certificate with constants $3,40,32$. |
| `ScaledCounts.equilibrium_and_distance` (394) | Establishes equilibrium and a realized pair at distance $D$. |
| `Rates.exponent_pos` (9141), `Rates.diameter_growth` (9193) | Supply a fixed positive exponent and bound the exponential expression by $D$. |
| `refute_of_finite_tests` (9231), `refute_of_scaled_family` (471) | Combine the unbounded construction with the growth comparison. |
| `refute_of_later_placements` (14005), `refute_of_closing` (16573) | Connect the placement existence results to the final negation of the proposed bound. |
| `resolution` (17815) | Proves $\neg\mathrm{PolylogDiameter}$. |
| `arbitrarily_large_counterexamples` (17825) | Establishes the explicit threshold formulation. |

In particular, the intermediate assertions about placements are subsequently proved at the required scales. The terminal argument fixes the rates before invoking the construction at arbitrarily large admissible heights.

The stronger quantitative theorem can be recovered before the final contradiction with `PolylogDiameter`. The relevant intermediate construction produces, for one fixed $\gamma>0$ and every required lower order, a graph satisfying the scaled counts together with

$$
e^{\gamma\sqrt{\log n}}\le D.
$$

The nonvacuity argument converts $D$ into a realized graph distance. This is the additional step needed to state the quantitative conclusion directly as a diameter theorem.

## 11. Interpretation and evidentiary scope

The construction demonstrates that unilateral stability under degree-preserving relationship replacement is compatible with substantial metric separation.

The economic mechanism combines concentrated distance benefits and widely distributed opportunity costs of deletion. A prospective neighbor can generate savings only for a small exceptional set of destinations. Every abandoned edge, meanwhile, protects access to sufficiently many destinations for which even the best post-swap route becomes longer.

The resulting comparison holds separately for every initiating agent and every legal replacement. The permutations defining the network are fixed simultaneously for all these comparisons.

The result concerns worst-case equilibrium diameter. It establishes neither the prevalence of these networks nor convergence to them under decentralized adjustment. It provides no matching upper bound or welfare comparison.

The equilibrium definition permits indifference. The proof requires no assumption of strict equilibrium, edge ownership, bilateral consent or purchase costs.

Any restriction that merely removes admissible deviations preserves the constructed equilibria under the same preferences. Changes to preferences, ownership-dependent costs, simultaneous multiple replacements or weighted distances require separate analysis.

The working formulation asks about a universal asymptotic bound. The distinction between an all-orders inequality and an eventual inequality is resolved by the arbitrarily large counterexamples.

The attribution to the original paper is taken from the supplied question and has not been independently verified.

### Verification scope

The supplied `Solution.lean` contains 17,853 lines and 711,418 bytes. Its independently computed SHA-256 digest matches the specified value exactly.

```text
c05ff9a37616db4bf43fe64ca005007f64c151f46c3571c49e0babaa2399deae
```

The historical Harbor grade is **`compiled_only`**. The supplied `compiler.log`, line 86, reports that `resolution` depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.

The separate offline examination for this exposition was limited to read-only inspection of `question.md`, `Solution.lean` and `compiler.log`, together with independent arithmetic checks.

That examination traced the economic definitions and dependency chain behind `resolution`, including the stronger quantitative lower bound, nonvacuity, recursive invariants, sampling dependencies, final schedule capacity, the two conditional retention requirements and the lower-distance argument with repeated regional crossings.

No independent compilation, execution of the supplied source, Comparator replay or external attribution check was performed. The recorded compiler result alone cannot establish the accuracy of the informal translation.

The construction is a finite mathematical existence proof. No simulation serves as evidence for the theorem.
