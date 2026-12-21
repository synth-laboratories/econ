## Changed assumption exercise — Simultaneous edge swaps

Suppose an agent may now replace up to $Q$ incident edges simultaneously, where $Q\ge2$ is an integer. A legal move has the form

$$
G'=G-\{uv_1,\ldots,uv_r\}
+\{uw_1,\ldots,uw_r\},
\qquad 1\le r\le Q,
$$

where the $v_i$ are distinct neighbors of $u$ and the $w_j$ are distinct nonneighbors of $u$ in $G$.

Agents still minimize their original sum of distances, and disconnection still incurs infinite cost.

Retain the definitions of $E_x$ and $W_{uvw}$ from the lesson. Define

$$
P_{uv}=\{t:d_G(u,t)=D,\;
d_{G-uv}(u,t)>D\}.
$$

Assume that for every oriented edge $uv$ and every legal prospective neighbor $w$,

$$
\operatorname{diam}(G)\le3Q,\qquad
|E_x|\le\frac{40Q^2n}{k},
$$

$$
|W_{uvw}|\ge\frac{qn}{32Qk},
\qquad
|W_{uvw}|\ge
\left(1-\frac{1}{2Q}\right)|P_{uv}|,
$$

where $k=q\lfloor q/2\rfloor$ and $q\ge16384Q^4$.

For arbitrarily large heights $\ell$, assume also

$$
D=16\cdot2^\ell,\qquad
\ell\le n\le q^{6(\ell+2)},\qquad
q\le K^{240(\ell+2)}
$$

for a fixed $K>1$.

**Question.** Do these assumptions suffice to establish equilibrium against every permitted simultaneous replacement? Derive an explicit lower bound on $c_u(G')-c_u(G)$ as a function of $r$ and the construction parameters. Determine whether the superpolylogarithmic diameter conclusion continues to hold under this stronger equilibrium concept. Finally, assess which parts of your argument remain justified if the assumption

$$
|W_{uvw}|\ge
\left(1-\frac{1}{2Q}\right)|P_{uv}|
$$

is removed.
