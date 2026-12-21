# Selfish edge swaps and superpolylogarithmic network diameter

### Setting and result

Consider a finite, connected, undirected, unweighted graph $G=(V,E)$ with $n\ge2$ vertices. Each agent $u$ minimizes its total distance to all other agents,

$$
c_u(G)=\sum_{t\in V}d_G(u,t).
$$

An agent may replace an incident edge $uv$ with an edge $uw$ to any distinct nonneighbor. A **sum basic equilibrium** is a graph in which no such unilateral replacement strictly reduces the initiating agent’s cost. Disconnection incurs infinite cost.

The question posed by Alon, Demaine, Hajiaghayi and Leighton (2013) asks whether every such equilibrium has polylogarithmic diameter.

**Theorem.** There exists a universal constant $\gamma>0$ such that, for every $N\in\mathbb N$, there is a connected sum basic equilibrium graph of order $n\ge\max\{2,N\}$ satisfying

$$
\boxed{\operatorname{diam}(G)\ge
\exp\!\left(\gamma\sqrt{\log n}\right).}
$$

Thus unilateral stability is compatible with diameter exceeding every fixed power of $\log n$. The acknowledged earlier unboundedness result allows such a power bound. The quantitative theorem here is checked in a supplementary Lean proof.

### The crux of equilibrium

The construction concentrates almost all destinations at two consecutive distances, $D-1$ and $D$, from every agent. This limits potential savings from acquiring a new neighbor. Simultaneously, every existing edge protects sufficiently many shortest routes to make abandoning it costly.

Fix a replacement $G'=G-uv+uw$. Decomposing a post-swap walk at its last traversal of the new edge gives

$$
d_{G'}(u,t)\ge
\min\{d_{G-uv}(u,t),1+d_G(w,t)\}.
$$

Define the exceptional destinations of $x$ by

$$
E_x=\{t:d_G(x,t)\notin\{D-1,D\}\}.
$$

Outside $E_u\cup E_w$, the new route costs at least $D$, so no saving is possible.

Let $W_{uvw}$ consist of destinations $t$ satisfying $d_G(u,t)=D$, $d_G(w,t)\ge D$, and for which deleting $uv$ destroys every length-$D$ route from $u$. Each such destination becomes at least one step farther away. If the original diameter is at most $B$, summing over destinations yields

$$
c_u(G')-c_u(G)\ge
|W_{uvw}|-B(|E_u|+|E_w|).
$$

The problem therefore reduces to obtaining uniform counting estimates.

### Constructing the network

Take a large prime $q$ and set $k=q\lfloor q/2\rfloor$. The building block uses two layers of finite-field points, with distinct points adjacent within a layer when

$$
x_2+y_2=x_1y_1.
$$

Before loops are removed, points with distinct first coordinates have a unique common incident point. This incidence property supplies destinations whose shortest routes force a particular first edge.

Each recursive step joins $k$ smaller graphs by permuting and identifying designated boundary vertices. Boundary vertices carry binary labels that distinguish competing routes through shared junctions. The construction doubles the characteristic transmission distance at each step while retaining many destinations that protect each oriented edge.

Finite sampling arguments establish simultaneous choices of permutations that limit shortcuts, preserve these protected routes and maintain accessibility from junctions.

For a scale parameter $Q$ satisfying $q\ge16384Q^4$, the completed graph obeys

$$
B=3Q,\qquad
|E_x|\le\frac{40Q^2n}{k},\qquad
|W_{uvw}|\ge\frac{qn}{32Qk}.
$$

The maximum aggregate saving is consequently $240Q^3n/k$. The witness loss dominates whenever $q\ge7680Q^4$, establishing equilibrium. The positive witness count also ensures that distance $D$ is realized.

### Deriving the diameter bound

For a fixed constant $K>1$ and arbitrarily large construction heights $\ell$, the parameters satisfy

$$
D=16\cdot2^\ell,\qquad
\ell\le n\le q^{6(\ell+2)},\qquad
q\le K^{240(\ell+2)}.
$$

Hence

$$
\log n\le1440(\ell+2)^2\log K.
$$

Taking $\gamma=\log 2/(1440\log K+1)>0$ gives

$$
e^{\gamma\sqrt{\log n}}
\le2^{\ell+2}\le D\le\operatorname{diam}(G).
$$

Since $\log\log n=o(\sqrt{\log n})$, this lower bound eventually exceeds $A(\log n)^C$ for every fixed $A,C>0$.

The result establishes arbitrarily large worst-case counterexamples. It leaves open their prevalence, convergence under decentralized adjustment and the optimal general upper bound on equilibrium diameter.
