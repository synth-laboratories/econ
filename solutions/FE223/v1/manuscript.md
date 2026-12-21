# Temporal proportionality for mixed goods and chores

**Earlier two-agent result** · [Elkind, Lam, Latifian, Neoh and Teh · Theorem D.2](https://arxiv.org/html/2410.14593v1#A4) · 18 October 2024

Elkind, Lam, Latifian, Neoh and Teh proved a stronger fairness guarantee for two agents. Chen asked whether proportionality up to one item extends to three or more agents when the same item can be a good for one person and a chore for another.

**Problem attribution.** Tianqi Chen, [*Temporal Fair Division*, Section 6](https://arxiv.org/pdf/2611.23782#page=24), according to the supplied source reference. The precise formulation studied here is the supplied FE-223 question. Its correspondence with the cited section has not been independently verified.

**Verification status.** Lean 4.36.0 checked the exported theorem in an independent offline replay. Human review remains pending.

## 1. Economic environment and result

Consider a finite economy with $n\geq 3$ agents and an ordered sequence of $m\geq 0$ indivisible items, denoted by $g_1,\ldots,g_m$. Each agent $i$ has an additive utility function
$$
v_i(S)=\sum_{g\in S}v_i(g),
\qquad v_i(g)\in\mathbb R.
$$

Utilities are unrestricted. An item may be a good for one agent, a chore for another, and worthless to a third. Neither the magnitudes nor the signs of individual valuations are normalized. In particular, an agent's utility for the entire collection may be negative.

Let $N=\{1,\ldots,n\}$ be the agent set. An allocation is a recipient map
$$
a:\{1,\ldots,m\}\longrightarrow N.
$$

Item $g_j$ is assigned irrevocably to agent $a(j)$ upon arrival. All valuations and the order of arrival are known in advance. There is no disposal, postponement, monetary compensation, or subsequent exchange.

Write
$$
P_t=\{g_1,\ldots,g_t\},
\qquad
A_i(t)=\{g_j\in P_t:a(j)=i\}.
$$

At date $t$, agent $i$'s proportional benchmark is $v_i(P_t)/n$. This is the utility that the agent would obtain from an equal fractional share of every item that has arrived. Indivisibility can prevent the allocation from delivering that benchmark exactly.

The permissible relaxation is a single hypothetical correction. An agent may add one positively valued outside item to her bundle, remove one negatively valued owned item, or leave her bundle unchanged. Define the value of the best such correction by
$$
M_i(t)=\max\left(
\{0\}
\cup\{v_i(g):g\in P_t\setminus A_i(t)\}
\cup\{-v_i(g):g\in A_i(t)\}
\right).
$$

Including zero ensures that an agent can decline any correction that would reduce her utility.

The correction is a device for evaluating fairness. It causes no actual transfer and leaves the proportional benchmark unchanged.

**Theorem (temporal proportionality up to one signed correction).** For every $n\geq 3$, every finite ordered sequence of items, and every profile of signed real additive utilities, there exists a single recipient map $a$ such that
$$
\boxed{
v_i(A_i(t))+M_i(t)\geq \frac{v_i(P_t)}{n}
}
$$
for every agent $i$ and every date $0\leq t\leq m$.

The word *single* is essential. Establishing the existence of a suitable allocation separately for each prefix would leave open whether those allocations could be made mutually consistent. The theorem requires a complete allocation whose restrictions satisfy every prefix condition simultaneously.

This is the mathematical statement of the supplied declaration `resolution`. The declarations `Temporal.arrived` and `Temporal.mem_arrived` implement prefixes using zero-based item indices, so that the first $t$ items have indices strictly below $t$. Under this convention, the item denoted here by $g_{t+1}$ has Lean index $t$.

## 2. Deficits and the economic meaning of a correction

Define agent $i$'s proportional deficit at date $t$ by
$$
D_i(t)=\frac{v_i(P_t)}{n}-v_i(A_i(t)).
$$

A positive deficit measures the agent's shortfall relative to proportionality. A negative deficit means that the agent already exceeds her benchmark.

The desired inequality becomes
$$
D_i(t)\leq M_i(t).
\tag{1}
$$

Consider one arriving item with valuation vector $u=(u_1,\ldots,u_n)$. If its recipient is $q$, its contribution to agent $i$'s deficit is
$$
d_i=\frac{u_i}{n}-\mathbf 1_{\{q=i\}}u_i.
\tag{2}
$$

Its contribution to the set of correction opportunities is the candidate
$$
c_i=
\begin{cases}
-u_i,&q=i,\\
u_i,&q\ne i.
\end{cases}
\tag{3}
$$

Thus, writing primes for quantities after the arrival,
$$
D_i'=D_i+d_i,
\qquad
M_i'=\max\{M_i,c_i\}.
\tag{4}
$$

The second identity uses irrevocability. Every previously available correction remains available because the ownership of every previous item is unchanged. In particular,
$$
M_i'\geq M_i,\qquad M_i'\geq c_i.
\tag{5}
$$

These two inequalities are precisely what the proof will need.

The signed formulation has a useful economic interpretation. Receiving a chore raises the agent's deficit while creating an opportunity to remove that chore hypothetically. Missing a good raises the deficit while creating an opportunity to add that good hypothetically. Conversely, receiving a good or avoiding a chore lowers the deficit.

The proof must coordinate these effects across agents using one actual recipient.

In the supplied Lean text, equations (2) and (3) correspond to `Temporal.loss` and `Temporal.gain`. The definition `Temporal.deficit` sums the individual losses, and `Temporal.deficit_eq` establishes the whole-prefix identity defining $D_i(t)$.

The finite set `Temporal.offers` contains zero and every individual correction candidate. The definition `Temporal.correction` takes its maximum. In particular, `Temporal.correction_mem` establishes that the maximum is attained by an available candidate or zero. Thus the correction uses at most one item.

## 3. The central idea: a stronger inductive invariant

A direct induction on (1) might attempt to extend any allocation that is fair through the current date. Such an extension need not exist.

Consider three agents $A,B,C$ and four goods, each worth $3$ to every agent. Assign the first three goods to $C$.

Every prefix through date three is fair up to one correction. Indeed, at each date $t\in\{1,2,3\}$, agents $A$ and $B$ have received nothing, so each has deficit $t$ and correction $3$. Agent $C$ exceeds her proportional benchmark.

At date three,
$$
D_A(3)=D_B(3)=3,
\qquad
M_A(3)=M_B(3)=3.
$$

Whatever the recipient of the fourth good, at least one of $A$ and $B$ will still have received nothing. That agent's deficit becomes $4$, while her correction remains $3$.

Consequently, this fair allocation of the first three items admits no fair extension to the fourth item.

The difficulty is that the current fairness inequalities alone provide insufficient information about how much additional deficit each agent can tolerate. The proof addresses this difficulty by maintaining a family of stronger bounds and enough alternative prefix allocations to realize them.

### 3.1. Balanced rows and rank assignments

Let
$$
R=\{0,1,\ldots,n-1\}
$$
be a set of ranks. For every agent $i$, construct a row
$$
h_i:R\longrightarrow\mathbb R
$$
satisfying
$$
h_i(0)\leq h_i(1)\leq\cdots\leq h_i(n-1),
\qquad
\sum_{r\in R}h_i(r)=0.
\tag{6}
$$

Call a collection of such rows *balanced*. In addition, assign the agents distinct ranks through a bijection
$$
e:N\longrightarrow R.
$$

The strengthened bounds are
$$
D_i\leq h_i(e(i))
\tag{7}
$$
and
$$
D_i-M_i\leq h_i(r)
\qquad\text{for every }r\in R.
\tag{8}
$$

The first inequality controls the uncorrected deficit at one distinguished position. The second controls the corrected deficit at every position, including the minimum of the row.

A higher rank permits a weakly larger upper bound on an agent's uncorrected deficit. The corrected deficit must satisfy even the most restrictive entry in the row. The proof constructs enough alternative prefix allocations to accommodate every possible assignment of these permissions.

The rows have no independent economic interpretation as allocations or transfers. They are auxiliary numerical bounds that allow the proof to combine individual deficit calculations with a common assignment decision.

### 3.2. Why the strengthened bounds imply fairness

The economic conclusion follows immediately from (8) and centering. Summing over ranks gives
$$
n(D_i-M_i)
\leq\sum_{r\in R}h_i(r)
=0.
$$

Since $n>0$, this implies $D_i\leq M_i$.

Thus any allocation satisfying the strengthened bounds with balanced rows is fair up to one correction.

The corresponding declarations in the supplied Lean text are `Temporal.Balanced`, `Temporal.Bound`, and `Temporal.Bound.le_correction`.

### 3.3. The order of quantification

The crucial strengthening concerns which rank assignments the construction must accommodate.

For each date $t$, the proof establishes the following assertion.

> There exist balanced rows $h$ such that, for every prescribed terminal rank bijection $E:N\to R$, there exists a recipient map $a$ satisfying (7)–(8) at date $t$ with ranks $E$, together with the fairness inequality (1) at every date through $t$.

Symbolically, the construction has the form
$$
\exists h\quad\forall E\quad\exists a.
\tag{9}
$$

The rows are fixed before the terminal ranks are prescribed. Different prescriptions may require different allocations.

This flexibility permits the proof to work backward from the ranks needed after a new arrival. When the next item is considered, the proof can select a suitable earlier allocation from the family guaranteed by the induction hypothesis.

The supplied declaration `Temporal.prefix_plan` expresses this assertion using a total function $a:\mathrm{Fin}\,m\to\mathrm{Fin}\,n$, even at intermediate dates. Values of the function on future items are arbitrary placeholders. Only the assignments within the established prefix are relevant to the assertion at date $t$.

## 4. Propagating the bounds through one arrival

First consider one agent in isolation. Suppress the agent index and suppose the old row $h$ is nondecreasing. Let $s$ be the agent's old rank, and suppose
$$
D\leq h(s),\qquad D-M\leq h(r)\quad\forall r\in R.
$$

Let $x(r)$ be an auxiliary increment for position $r$. The updated row, before sorting, is
$$
z(r)=h(r)+x(r).
$$

The proof introduces a sufficient condition relating $x$ to the actual deficit increment $d$ and the new correction candidate $c$. This condition is called `Temporal.Fits` in the supplied Lean text.

It requires
$$
d\leq x(s)
\tag{10}
$$
and, for every $r$, either
$$
d\leq x(r)
\tag{11}
$$
or
$$
s\leq r
\quad\text{and}\quad
d-c\leq x(r).
\tag{12}
$$

Suppose also that the new correction satisfies
$$
M'\geq M,\qquad M'\geq c.
$$

Then these conditions imply both updated bounds,
$$
D+d\leq z(s)
\tag{13}
$$
and
$$
D+d-M'\leq z(r)\qquad\forall r\in R.
\tag{14}
$$

Indeed, (13) follows by adding (10) to the old uncorrected deficit bound.

For (14), fix a position $r$.

If (11) holds, retain the old correction. Then
$$
\begin{aligned}
D+d-M'
&\leq (D-M)+d\\
&\leq h(r)+x(r).
\end{aligned}
$$

If (12) holds, use the new item's correction candidate. Since $s\leq r$, monotonicity gives $h(s)\leq h(r)$. Consequently,
$$
\begin{aligned}
D+d-M'
&\leq D+d-c\\
&\leq h(s)+x(r)\\
&\leq h(r)+x(r).
\end{aligned}
$$

This proves the propagation claim in `Temporal.Fits.advance`.

The distinction between the two cases is indispensable. The proof may appeal to the previous correction or to the new candidate when establishing a particular inequality. Both arguments are valid because the actual new maximum dominates each candidate separately. At no point does the proof obtain an allowance of $M+c$.

A useful sufficient condition, recorded as `Temporal.Fits.of_le`, is that
$$
d\leq x(r)\qquad\forall r\in R.
$$
In that event, (10) holds and the first alternative applies at every position.

## 5. Constructing increments for arbitrary signed valuations

The substantive economic step is to construct auxiliary increments that work for an entire valuation vector $u$.

Choose a distinguished auxiliary position $p\in R$ and auxiliary values $w_i$. Define
$$
x_i(r)=\frac{w_i}{n}-\mathbf 1_{\{r=p\}}w_i.
\tag{15}
$$

Every such row of increments is centered,
$$
\sum_{r\in R}x_i(r)
=n\frac{w_i}{n}-w_i=0.
\tag{16}
$$

This is the identity in `Temporal.sum_loss`.

We will choose $p$ and $w$ using the valuations alone, before knowing the old rank bijection $e$. Subsequently, for every $e$, we must find one actual recipient $q$ such that conditions (10)–(12) hold for every agent simultaneously.

The distinction between $p$ and $q$ is important. The former is a position in the auxiliary rows. The latter is an agent who receives the actual item. The recipient need not occupy the distinguished auxiliary position.

The construction corresponds to `Temporal.signed_column`.

### Case I. At least one agent values the item positively

Set
$$
p=n-1,\qquad w_i=\max\{u_i,0\}.
$$

If the agent occupying the highest rank values the item positively, assign it to that agent. Otherwise, assign it to any agent with strictly positive value. Such an agent exists by hypothesis.

Equivalently, choose a recipient $q$ satisfying
$$
u_q>0
$$
and
$$
u_{e^{-1}(n-1)}>0
\quad\Longrightarrow\quad
q=e^{-1}(n-1).
$$

There are three types of agents to check.

**The recipient.** Here $u_i>0$, and
$$
d_i=\frac{u_i}{n}-u_i.
$$

This equals the auxiliary increment at the highest position and is weakly below the increment $u_i/n$ at every other position. Thus
$$
d_i\leq x_i(r)\qquad\forall r\in R.
$$

The sufficient condition of `Temporal.Fits.of_le` applies.

**A positive-valuing nonrecipient.** Here
$$
d_i=\frac{u_i}{n},\qquad c_i=u_i.
$$

This agent cannot occupy the highest rank, because a positive-valuing occupant of that rank would have received the item. Hence
$$
d_i=x_i(e(i)).
$$

At every position other than the highest,
$$
d_i=x_i(r).
$$

At the highest position,
$$
d_i-c_i=\frac{u_i}{n}-u_i=x_i(n-1).
$$

Since $e(i)\leq n-1$, condition (12) applies there. Thus all the required conditions hold.

**An agent with $u_i\leq 0$.** This agent does not receive the item. Her actual deficit increment satisfies
$$
d_i=\frac{u_i}{n}\leq 0.
$$

Her auxiliary value is $w_i=0$, so every auxiliary increment is zero. Therefore
$$
d_i\leq x_i(r)\qquad\forall r\in R.
$$

This last observation explains why mixed signs are manageable. A nonrecipient who regards the item as a chore benefits relative to her proportional benchmark when the item arrives. The proof can conservatively replace her auxiliary increment by zero while retaining her true signed valuation in the economic calculation.

### Case II. Every agent values the item weakly negatively

Set
$$
p=0,\qquad w_i=u_i.
$$

Assign the item to the agent occupying the lowest rank,
$$
q=e^{-1}(0).
$$

For every agent,
$$
x_i(0)=\frac{u_i}{n}-u_i
\geq \frac{u_i}{n},
$$
and every other increment equals $u_i/n$.

Consequently,
$$
\frac{u_i}{n}\leq x_i(r)
\qquad\forall r\in R.
$$

This elementary inequality is `Temporal.loss_lower`.

**A nonrecipient.** The actual deficit increment is
$$
d_i=\frac{u_i}{n},
$$
which is weakly below every auxiliary increment. The sufficient condition of `Temporal.Fits.of_le` applies.

**The recipient.** Here $e(i)=0$, and
$$
d_i=\frac{u_i}{n}-u_i=x_i(0).
$$

Moreover, $c_i=-u_i$, so
$$
d_i-c_i
=\frac{u_i}{n}
\leq x_i(r)
$$
at every position. Because $0\leq r$, condition (12) holds everywhere.

This completes both cases, including zero valuations.

We have established the dependency order
$$
\exists(p,w)\quad\forall e\quad\exists q\quad\forall i,
\qquad
\operatorname{Fits}(x_i,e(i),d_i,c_i).
\tag{17}
$$

In particular, the recipient is common to all agents. The positive-part operation in Case I affects only the auxiliary construction. The actual deficits, corrections, and benchmarks always use the original utilities.

## 6. Sorting and the backward choice of ranks

Given old balanced rows $h_i$, form
$$
z_i(r)=h_i(r)+x_i(r).
$$

Equation (16) preserves the zero sum of each row,
$$
\sum_{r\in R}z_i(r)
=\sum_{r\in R}h_i(r)+\sum_{r\in R}x_i(r)
=0.
$$

The entries may, however, have ceased to be ordered.

### 6.1. Sorting the updated rows

For every agent, choose a permutation $\sigma_i:R\to R$ sorting that agent's row, and define
$$
H_i(k)=z_i(\sigma_i(k)).
\tag{18}
$$

Such a permutation exists for every finite row. The argument in `Temporal.sorting_perm` repeatedly places a minimum remaining entry in the first remaining position, using permutations that fix positions outside the subset being sorted.

Since sorting preserves sums, $H$ is balanced.

There is now a coordination problem. Each row has its own sorting permutation, so tracking the positions of individual agents through their respective sorts need not produce distinct new ranks.

The solution is to prescribe the new rank bijection $E$ first and choose distinct old positions $e(i)$ satisfying
$$
z_i(e(i))\leq H_i(E(i))
\qquad\forall i.
\tag{19}
$$

### 6.2. The backward matching argument

Why is such a choice possible?

An agent prescribed rank $k$ has at least $k+1$ acceptable old positions. Specifically,
$$
\sigma_i(0),\ldots,\sigma_i(k)
$$
are distinct positions with entries weakly below $H_i(k)$.

Process agents in increasing order of their prescribed ranks. When the agent with rank $k$ is reached, exactly $k$ positions have already been used. Among her at least $k+1$ acceptable positions, at least one remains available.

Choosing such a position for each agent yields a bijection $e:N\to R$ satisfying (19). Ties cause no difficulty because all comparisons are weak.

This is the combinatorial principle in `Temporal.backward_ranks`. The supplied proof implements it by finite strong induction and permutation swaps. On a nonempty subset of agents, it removes the agent with the largest prescribed rank, applies the induction hypothesis to the remaining agents, and then finds an acceptable position that can be assigned to the removed agent without disturbing the established inequalities.

### 6.3. The complete one-step statement

Apply (17) to the selected old bijection $e$, obtaining a common recipient $q$.

For each agent, suppose the old numerical quantities satisfy
$$
D\leq h_i(e(i)),
\qquad
D-M\leq h_i(r)\quad\forall r\in R,
$$
and that the new correction satisfies
$$
M\leq M',
\qquad
c_i\leq M'.
$$

The propagation argument yields
$$
D+d_i\leq z_i(e(i))\leq H_i(E(i)).
$$

It also yields
$$
D+d_i-M'\leq z_i(r)
\qquad\forall r\in R.
$$

Since sorting merely permutes entries, the latter inequality holds at every position of $H_i$ as well.

Thus both strengthened bounds hold with the prescribed new ranks.

To express the exact logical structure of `Temporal.balanced_step`, write
$$
\operatorname{Bound}(h,s,D,M)
$$
for the conjunction
$$
D\leq h(s)
\quad\text{and}\quad
\forall r\in R,\ D-M\leq h(r).
$$

For fixed old balanced rows $h$ and a valuation vector $u$, the one-step result is
$$
\begin{aligned}
\exists H\quad &\operatorname{Balanced}(H)
\ \land\\
&\forall E\ \exists e,q\
\forall i\in N\ \forall D,M,M'\in\mathbb R,\\
&\quad\Big[
\operatorname{Bound}(h_i,e(i),D,M)
\ \land\ M\leq M'
\ \land\ c_i\leq M'
\Big]\\
&\qquad\Longrightarrow
\operatorname{Bound}\bigl(H_i,E(i),D+d_i,M'\bigr),
\end{aligned}
\tag{20}
$$
where $E$ and $e$ range over rank bijections, $q$ ranges over agents, and $d_i,c_i$ are determined by $u$ and $q$ through (2)–(3).

The order of quantification is essential. The new rows are determined before their terminal ranks are requested. After the terminal ranks are prescribed, the old ranks and recipient are selected **before the numerical deficits and corrections are supplied**.

The resulting implication holds uniformly for every admissible choice of $D,M,M'$.

This uniformity is what permits the induction hypothesis to be invoked after $e$ and $q$ have been selected. The earlier allocation will determine the actual old deficits and corrections, and its extension will determine the new corrections. The one-step result is already valid for those quantities.

## 7. From one step to an allocation for every prefix

We can now prove the strengthened assertion (9) by induction on the prefix length.

To distinguish different recipient maps when necessary, write $D_i^a(t)$ and $M_i^a(t)$ for the deficit and correction under allocation $a$.

### 7.1. Base case

At $t=0$, take every row to be identically zero,
$$
h_i(r)=0\qquad\forall i,r.
$$

These rows are balanced. Every agent's deficit and correction are zero, so every rank prescription satisfies both strengthened bounds. The empty prefix is fair.

In the supplied Lean proof, the total recipient map at this stage assigns every future item to an arbitrary fixed agent. These values are placeholders. No item has yet arrived, and none of these values affects the base-case inequalities.

The relevant declarations include `Temporal.arrived_zero` and `Temporal.correction_empty`.

### 7.2. Inductive step

Suppose the assertion holds through date $t<m$. Let $h$ be the balanced rows supplied by the induction hypothesis.

Apply `Temporal.balanced_step` to $h$ and the valuation vector
$$
u_i=v_i(g_{t+1}).
$$

This produces balanced rows $H$.

Fix any prescribed terminal rank bijection $E$ for date $t+1$. By (20), there exist an old rank bijection $e$ and a recipient $q$ supporting the update.

Invoke the induction hypothesis with precisely this old bijection $e$. It supplies a recipient map $a$ satisfying
$$
\operatorname{Bound}
\bigl(h_i,e(i),D_i^a(t),M_i^a(t)\bigr)
\qquad\forall i
$$
and
$$
D_i^a(s)\leq M_i^a(s)
\qquad\forall i,\ \forall s\leq t.
$$

Define a new total recipient map $b$ by
$$
b(j)=
\begin{cases}
q,&j=t+1,\\
a(j),&j\ne t+1.
\end{cases}
$$

This changes only the placeholder recipient of the newly arriving item. All assignments within the established prefix are preserved.

For every agent, additivity gives
$$
D_i^b(t+1)=D_i^a(t)+d_i.
$$

Every old correction remains available, and the newly arrived item supplies its own candidate. Hence
$$
M_i^a(t)\leq M_i^b(t+1),
\qquad
c_i\leq M_i^b(t+1).
$$

We may therefore apply (20) with
$$
D=D_i^a(t),\qquad
M=M_i^a(t),\qquad
M'=M_i^b(t+1).
$$

The result is
$$
\operatorname{Bound}
\bigl(H_i,E(i),D_i^b(t+1),M_i^b(t+1)\bigr)
\qquad\forall i.
$$

The centering argument from Section 3 establishes fairness at the new date,
$$
D_i^b(t+1)\leq M_i^b(t+1)
\qquad\forall i.
$$

For every earlier prefix $s\leq t$, the recipient of every included item is unchanged. Consequently,
$$
D_i^b(s)=D_i^a(s),
\qquad
M_i^b(s)=M_i^a(s).
$$

In fact, the supplied proof needs only the weaker correction inequality
$$
M_i^a(s)\leq M_i^b(s).
$$

Combining these observations with the induction hypothesis gives
$$
D_i^b(s)
=D_i^a(s)
\leq M_i^a(s)
\leq M_i^b(s).
$$

The earlier fairness inequalities therefore continue to hold.

The underlying facts correspond to `Temporal.deficit_agree`, `Temporal.correction_mono`, and `Temporal.gain_le_correction`. The set identity needed to introduce the new item is `Temporal.arrived_succ`.

Since the terminal bijection $E$ was arbitrary, the strengthened assertion holds at date $t+1$. This completes the induction underlying `Temporal.prefix_plan`.

### 7.3. Recovering the desired allocation

Finally, set $t=m$ and prescribe any fixed rank bijection. Under our indexing conventions, one convenient choice is
$$
E(i)=i-1.
$$

The supplied Lean proof uses `Equiv.refl (Fin n)` because both agents and ranks are represented there by the same zero-based type `Fin n`.

The resulting witness is one complete recipient map satisfying
$$
D_i(t)\leq M_i(t)
\qquad\forall i,\ \forall t\leq m.
$$

Substituting the deficit identity from `Temporal.deficit_eq` gives
$$
\frac{v_i(P_t)}{n}-v_i(A_i(t))
\leq M_i(t).
$$

Rearranging,
$$
v_i(A_i(t))+M_i(t)
\geq\frac{v_i(P_t)}{n}
\qquad\forall i,\ \forall t\leq m.
$$

This is the concluding argument of `resolution`. $\square$

## 8. A worked mixed-sign example

Consider three agents and two arrivals with utilities

| Agent | $g_1$ | $g_2$ |
|---|---:|---:|
| $A$ | $-6$ | $12$ |
| $B$ | $-6$ | $3$ |
| $C$ | $-6$ | $-6$ |

The first item is a common chore. The second is a good for $A$ and $B$, and a chore for $C$.

The example illustrates both the construction of the auxiliary rows and the backward selection of compatible ranks.

### 8.1. Constructing the rows

Initially every auxiliary row is
$$
h_i^{(0)}=(0,0,0).
$$

The first item is weakly negatively valued by every agent, so the construction uses the lowest auxiliary position,
$$
p=0,\qquad w_i=-6.
$$

For each agent, the unsorted row after the first update is
$$
z_i^{(1)}
=\left(-2-(-6),-2,-2\right)
=(4,-2,-2).
$$

After sorting, every row is
$$
h_i^{(1)}=(-2,-2,4).
$$

For the second item, use the highest auxiliary position and the positive parts of the valuations,
$$
p=2,\qquad
(w_A,w_B,w_C)=(12,3,0).
$$

The auxiliary increments are
$$
\begin{aligned}
x_A&=(4,4,-8),\\
x_B&=(1,1,-2),\\
x_C&=(0,0,0).
\end{aligned}
$$

Adding them to the first-date rows and sorting gives

| Agent | Unsorted row $z_i^{(2)}$ | Sorted row $H_i$ |
|---|---|---|
| $A$ | $(2,2,-4)$ | $(-4,2,2)$ |
| $B$ | $(-1,-1,2)$ | $(-1,-1,2)$ |
| $C$ | $(-2,-2,4)$ | $(-2,-2,4)$ |

Every sorted row is nondecreasing and sums to zero.

### 8.2. Choosing compatible ranks backward

Prescribe terminal ranks at date two,
$$
E(A)=1,\qquad E(B)=0,\qquad E(C)=2.
$$

One compatible rank assignment at date one is
$$
e_1(A)=1,\qquad e_1(B)=0,\qquad e_1(C)=2.
$$

Indeed, the backward matching inequalities for the second update are

| Agent | $z_i^{(2)}(e_1(i))$ | $H_i(E(i))$ |
|---|---:|---:|
| $A$ | $2$ | $2$ |
| $B$ | $-1$ | $-1$ |
| $C$ | $4$ | $4$ |

All three inequalities hold with equality.

Now work backward through the first update. A compatible initial permutation is
$$
e_0(A)=1,\qquad e_0(B)=2,\qquad e_0(C)=0.
$$

The corresponding inequalities are

| Agent | $z_i^{(1)}(e_0(i))$ | $h_i^{(1)}(e_1(i))$ |
|---|---:|---:|
| $A$ | $-2$ | $-2$ |
| $B$ | $-2$ | $-2$ |
| $C$ | $4$ | $4$ |

Again, all three hold with equality.

The ranks used to assign an arriving item are the ranks immediately before its update. Thus $C$ occupies the lowest rank when the first item is assigned. Sorting the first unsorted row moves its largest entry to rank $2$, allowing $C$ to occupy rank $2$ after receiving the chore.

### 8.3. Assigning the items

At the first date, the common chore goes to $C$, who occupies rank $0$ under $e_0$.

At the second date, the highest-ranked agent under $e_1$ is $C$. Since $C$ dislikes the arriving item, the construction permits either positive-valuing agent to receive it. Choose $B$.

The resulting allocation is
$$
a(1)=C,\qquad a(2)=B.
$$

Its deficits and corrections are

| Agent | $D_i(1)$ | $M_i(1)$ | $D_i(2)$ | $M_i(2)$ |
|---|---:|---:|---:|---:|
| $A$ | $-2$ | $0$ | $2$ | $12$ |
| $B$ | $-2$ | $0$ | $-4$ | $0$ |
| $C$ | $4$ | $6$ | $2$ | $6$ |

For example, at date two, agent $A$ has received nothing and has proportional benchmark
$$
\frac{-6+12}{3}=2.
$$
Her deficit is $2$, and she can hypothetically add the outside good worth $12$.

Agent $B$ has received utility $3$ against a benchmark of
$$
\frac{-6+3}{3}=-1.
$$
Her deficit is therefore $-4$, and she needs no correction.

Agent $C$ has received utility $-6$ against a benchmark of
$$
\frac{-6-6}{3}=-4.
$$
Her deficit is $2$, and she can hypothetically remove the owned chore worth $-6$.

Every deficit is bounded by the corresponding correction.

### 8.4. Verifying the stronger invariant

The example also satisfies the stronger inequalities used in the induction.

At date one, the uncorrected deficits are
$$
\bigl(D_A(1),D_B(1),D_C(1)\bigr)=(-2,-2,4),
$$
which coincide with the entries assigned by $e_1$.

The corrected deficits are
$$
\bigl(D_A(1)-M_A(1),D_B(1)-M_B(1),D_C(1)-M_C(1)\bigr)
=(-2,-2,-2).
$$

Each equals the minimum of the corresponding first-date row.

At date two, the relevant comparisons are

| Agent | $D_i(2)$ | $H_i(E(i))$ | $D_i(2)-M_i(2)$ | $\min_r H_i(r)$ |
|---|---:|---:|---:|---:|
| $A$ | $2$ | $2$ | $-10$ | $-4$ |
| $B$ | $-4$ | $-1$ | $-4$ | $-1$ |
| $C$ | $2$ | $4$ | $-4$ | $-2$ |

The first pair of numerical columns verifies (7). The second pair verifies (8), since a quantity bounded above by the minimum of a row is bounded above by every entry of that row.

The table also illustrates that the auxiliary bounds can have slack. In particular, $C$'s second-date deficit is $2$, although her assigned upper bound is $4$. The proof used zero auxiliary increments for $C$ on the second arrival, while her actual deficit decreased by $2$ because she avoided a chore.

### 8.5. A violating allocation

The fairness condition has substantive force even in this small economy.

Suppose both items were assigned to $C$. At date two, that agent would have utility
$$
v_C(A_C(2))=-12,
$$
a best correction of
$$
M_C(2)=6,
$$
and a proportional benchmark of
$$
\frac{v_C(P_2)}{3}=-4.
$$

Corrected utility would be
$$
-12+6=-6<-4,
$$
violating proportionality up to one correction.

## 9. Scope, attribution, and verification status

### 9.1. Scope of the result

The argument establishes offline existence for unrestricted signed additive utility profiles. It includes empty sequences, zero valuations, common chores, common goods, and items whose signs differ across agents.

The intermediate construction in `Temporal.prefix_plan` requires only $n>0$. The final declaration `resolution` restricts attention to the requested domain $n\geq 3$.

The backward choice of ranks is compatible with irrevocable assignment because the entire sequence is known in advance. Future valuations can influence which allocation of an earlier prefix is selected in the existence proof. Once the complete recipient map has been selected, its implementation requires no reassignment.

The argument provides no guarantee under an online information restriction. It also establishes no running-time bound, envy-freeness up to one item, maximin-share guarantee, Pareto efficiency, incentive compatibility, or fairness requirement involving repeated days. Each would require a separate analysis.

The correction is evaluated separately for each agent and prefix. Different agents may hypothetically invoke the same outside item, and an agent may rely on different corrections at different dates. The model imposes no joint feasibility requirement on these hypothetical comparisons.

### 9.2. Attribution

The problem attribution to Tianqi Chen's *Temporal Fair Division*, Section 6, follows the supplied source reference. The precise signed formulation analyzed here is the supplied FE-223 statement.

The independent source review confirmed that the theorem matches the existence question in [Section 6](https://arxiv.org/pdf/2611.23782#page=24). The paper also asks about polynomial running time, which this theorem does not establish.
The mathematical construction is reconstructed from the supplied Lean proof text. Its authorship, priority, and relationship to other solutions are not established by this exposition.

### 9.3. Formal verification status

The mathematical argument above follows the definitions, intermediate statements, and proof structure of the supplied Lean file. Its correctness has been examined by mathematical inspection, including the signed case distinction, the backward matching argument, the order of quantification in the one-step lemma, and the numerical examples.

A fresh offline run of Lean 4.36.0 checked the exported file, including the import `Mathlib.Basic.Real.Basic`. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. The verification receipt is preserved in the private evidence archive.

---

**Conclusion.** The unrestricted signed problem admits an affirmative mathematical answer. Centered individual bounds control each agent's deficit, a common-recipient construction accommodates arbitrary signed valuation vectors, and a backward matching argument preserves the flexibility needed to satisfy every prefix condition with a single irrevocable allocation.
