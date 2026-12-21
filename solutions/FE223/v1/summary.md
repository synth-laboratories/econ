# Temporal Proportionality for Mixed Goods and Chores

**Earlier two-agent result** · [Elkind, Lam, Latifian, Neoh and Teh · Theorem D.2](https://arxiv.org/html/2410.14593v1#A4) · 18 October 2024

Elkind, Lam, Latifian, Neoh and Teh proved a stronger fairness guarantee for two agents. Chen asked whether proportionality up to one item extends to three or more agents when the same item can be a good for one person and a chore for another.

*FE-223 · Research one-pager*

## Setting and result

Consider $n\geq 3$ agents and a finite sequence of indivisible items $g_1,\ldots,g_m$. Each agent has additive utilities $v_i(g)\in\mathbb R$. An item may be a good for one agent and a chore for another. The arrival order and valuations are known in advance, but each item must be assigned irrevocably upon arrival.

Let $P_t$ denote the first $t$ items and $A_i(t)$ the bundle received by agent $i$ through date $t$. Define the best available one-item correction by
$$
M_i(t)=\max\left\{
0,\max_{g\in P_t\setminus A_i(t)}v_i(g),
\max_{g\in A_i(t)}[-v_i(g)]
\right\},
$$
with empty maxima omitted.

**Theorem.** For every such economy, there exists a single allocation satisfying
$$
\boxed{v_i(A_i(t))+M_i(t)\geq \frac{v_i(P_t)}{n}}
$$
for every agent and every prefix $0\leq t\leq m$.

Each agent can therefore attain her proportional benchmark by hypothetically adding one outside good, removing one owned chore, or making no correction. These comparisons require no actual transfers.

## The crux

Define the proportional deficit
$$
D_i(t)=\frac{v_i(P_t)}n-v_i(A_i(t)).
$$
The objective is $D_i(t)\leq M_i(t)$ simultaneously across all dates.

A fair prefix can admit no fair extension. With three agents and four identical goods worth three each, assigning the first three goods to one agent satisfies every fairness constraint so far. After the fourth arrival, at least one empty-handed agent has deficit four and correction three.

The proof overcomes this obstruction by maintaining a family of alternative prefix allocations.

## Strategy and derivation

For each agent, construct a nondecreasing row of auxiliary bounds indexed by ranks $R=\{0,\ldots,n-1\}$, satisfying
$$
\sum_{r\in R}h_i(r)=0.
$$

The strengthened induction hypothesis requires that for **every** rank bijection $e:N\to R$, some allocation fair through the current date satisfies
$$
D_i\leq h_i(e(i)),\qquad
D_i-M_i\leq h_i(r)\quad\forall r.
$$
Summing the second inequality gives $n(D_i-M_i)\leq0$, establishing fairness. Initially all rows are zero.

Suppose an item with valuations $u_i$ goes to recipient $q$. The deficit increment and correction candidate are
$$
d_i=\frac{u_i}{n}-\mathbf1_{\{q=i\}}u_i,
\qquad
c_i=\begin{cases}-u_i&q=i,\\u_i&q\ne i.\end{cases}
$$
Thus $D_i'=D_i+d_i$ and $M_i'=\max(M_i,c_i)$.

Update the auxiliary rows using centered increments
$$
x_i(r)=\frac{w_i}{n}-\mathbf1_{\{r=p\}}w_i,
\qquad z_i(r)=h_i(r)+x_i(r).
$$

Two cases accommodate arbitrary signs.

- **Some valuation is positive.** Set $p=n-1$ and $w_i=\max(u_i,0)$. Give the item to the highest-ranked agent if she values it positively, otherwise to any positive-valuing agent.
- **All valuations are nonpositive.** Set $p=0$ and $w_i=u_i$. Give the item to the lowest-ranked agent.

In both cases, writing $s=e(i)$, direct substitution yields $d_i\leq x_i(s)$. At every position $r$, either
$$
d_i\leq x_i(r)
\quad\text{or}\quad
s\leq r,\quad d_i-c_i\leq x_i(r).
$$
The first alternative preserves the corrected bound using $M_i'\geq M_i$. The second uses $M_i'\geq c_i$ and $h_i(s)\leq h_i(r)$. Consequently,
$$
D_i'\leq z_i(s),\qquad D_i'-M_i'\leq z_i(r).
$$

## Backward matching and scope

Sort each updated row into $H_i$, preserving its zero sum. For any prescribed new rank bijection $E$, an agent assigned rank $k$ has at least $k+1$ old positions satisfying
$$
z_i(r)\leq H_i(k).
$$
Processing agents in increasing rank order leaves an acceptable unused position for each, producing a compatible old bijection $e$.

The induction hypothesis supplies the corresponding earlier allocation. Appending the chosen recipient preserves every earlier fairness constraint and establishes the new bounds. At $t=m$, any terminal bijection therefore delivers the desired allocation.

The result establishes **offline existence for unrestricted signed additive utilities**. It provides no online guarantee. Lean 4.36.0 verified the existence theorem. Human review remains pending.
