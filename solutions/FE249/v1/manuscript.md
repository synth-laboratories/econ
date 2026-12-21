# FE-249 · Two messages per receiver under signal leakage

*Lean checked · Human review pending*

## 1. The question and its resolution

Bayesian persuasion studies how an informed sender can influence the decisions of receivers through a credible commitment to an information structure. When communication is private, a receiver ordinarily evaluates the evidence contained in its own message. Signal leakage changes this calculation. A receiver can acquire additional evidence from messages originally intended for other receivers, so the informational content of a message depends on its relationship to the rest of the communication scheme.

This raises a basic question about the complexity of persuasion. If every receiver makes a binary decision, can the sender restrict each receiver's message alphabet to two letters while retaining a constant fraction of the optimal expected payoff?

The question is motivated by Nika Haghtalab, Mingda Qiao and Kunhe Yang, [*Leakage-Robust Bayesian Persuasion*](https://arxiv.org/pdf/2411.16624#page=21) (2024, EC 2025), §5, “Direct vs indirect schemes,” PDF p. 21. The precise formulation considered here is the FE-249 pilot problem supplied with the proof.

**Theorem 1 (No uniform binary approximation guarantee).** In the pilot model, there is no absolute constant $c>0$ such that every instance satisfies
$$
U_2\ge cU_*.
$$
Indeed, for every real $a\ge1$ and integer $d\ge3a$, there is a finite instance satisfying
$$
\boxed{
U_3=U_*=1,
\qquad
U_2\le\frac{7}{a+1}.
}
$$

The asymptotic separation therefore occurs between two and three original letters per receiver. It already arises with a deterministic leakage graph, identical receiver thresholds and a sender payoff taking only the values zero and one.

The proof constructs a network in which persuasion requires a large collection of receivers to adopt simultaneously. Three letters allow the sender to arrange the necessary evidence in every realization. With two letters, a counting argument forces frequent repetition of observable evidence across successful realizations. Bayesian adoption then requires more probability mass in the favorable state than the sender has available.

The final declaration in the supplied Lean source is `resolution`. The quantitative results underlying it are `Leakage.Grid.three_optimal` and `Leakage.Grid.binary_upper`.

Two additional mathematical conclusions will be established separately from the supplied formal argument. First, a refinement of the counting argument improves the binary upper bound to
$$
U_2\le\frac5{a+1}.
$$
Second, every instance with $n$ receivers satisfies
$$
U_2\ge \max\left\{\lambda,\frac1n\right\}U_*.
$$
Consequently, a vanishing approximation ratio requires both a vanishing probability of the favorable state and a growing population.

The main exposition reconstructs the supplied proof. Sections 5.6 and 8 distinguish additional deductions from results explicitly stated in the Lean source. Appendix A records the correspondence between the mathematics and the declarations.

## 2. Economic primitives and the information structure

Let $N$ be a finite, nonempty population of receivers, with $n=|N|$. The state is $\theta\in\{0,1\}$, with common prior
$$
\Pr(\theta=1)=\lambda\in(0,1).
$$
We call state zero the low state and state one the high state.

The sender publicly commits to a finite alphabet $A_i$ for each receiver and a joint distribution of message profiles in each state. Messages may be arbitrarily correlated across receivers.

A directed leakage graph is drawn independently of the state and message profile from a commonly known distribution. Receiver $i$ observes its own message, the identities of its incoming neighbors, and the original messages sent to those neighbors. There is no forwarding of information acquired through leakage.

The formal model excludes self-loops. This convention entails no loss of information because every receiver already observes its own message.

Receiver $i$ adopts precisely when
$$
\Pr(\theta=0\mid\text{its observations})\le p_i,
\qquad
0\le p_i\le1-\lambda.
$$
Thus receivers adopt at indifference. The threshold restriction ensures that an uninformative observation cannot induce strict preference for adoption.

For an observation cell $C$, let $L_0(C)$ and $L_1(C)$ denote its conditional probabilities in the two states. Whenever the observation has positive ex ante probability, Bayes' rule gives
$$
\Pr(\theta=0\mid C)
=
\frac{(1-\lambda)L_0(C)}
{(1-\lambda)L_0(C)+\lambda L_1(C)}.
$$
Consequently, the adoption condition is equivalent to
$$
(1-\lambda)L_0(C)
\le
p_i\bigl((1-\lambda)L_0(C)+\lambda L_1(C)\bigr).
\tag{1}
$$

The cross-multiplied condition also assigns adoption to null observations. This convention has no effect on expected utility.

If $S\subseteq N$ is the set of adopters, the sender receives $V(S)$, where $V$ is nondecreasing under set inclusion and $V(\varnothing)=0$. For a scheme $\sigma$, write
$$
u(\sigma)
=
(1-\lambda)\mathbb E_0[V(S)]
+\lambda\mathbb E_1[V(S)],
$$
where each conditional expectation includes the randomness of both communication and leakage.

Define
$$
U_b=\sup_{\sigma:\,|A_i|\le b\ \forall i}u(\sigma),
\qquad
U_*=\sup_{\sigma}u(\sigma),
$$
with the latter supremum ranging over all finite alphabets.

These quantities are well defined for $b\ge1$. Sending a constant message is feasible, and monotonicity implies that every scheme earns between zero and $V(N)$.

### 2.1. The finite representation

The supplied formalization represents a scheme using a finite space $\Omega$ of latent atoms, two probability laws $w_0,w_1$ on that space, and message maps
$$
m_i:\Omega\longrightarrow A_i.
$$

This representation covers every finite joint communication scheme. Given two laws on message profiles, take
$$
\Omega=\prod_{i\in N}A_i
$$
and let each message map be the corresponding coordinate projection. The Lean definition `schemeOfLaws` implements this construction.

Conversely, any scheme in the latent-atom representation induces a pair of joint laws on message profiles. For each state, add the probabilities of all atoms producing the same profile. This aggregation preserves the joint law of the state, the original message profile and the leakage graph. Thus it preserves posterior responses, the joint distribution of adopters and expected sender utility.

The converse is a direct mathematical consequence of the representation.

### 2.2. Observation probabilities under leakage

Let $g$ denote a graph realization and $B_i(g)$ the set of incoming neighbors of receiver $i$. At an atom $x$, define the set of atoms producing the same observed letters by
$$
C_i(g,x)=
\left\{
y\in\Omega:
m_i(y)=m_i(x),\
m_j(y)=m_j(x)\ \forall j\in B_i(g)
\right\}.
$$

Because the graph is independent of the state and messages, the likelihood of the complete observation in state $\theta$ is
$$
\Pr\bigl(B_i(G)=B_i(g)\bigr)
\sum_{y\in C_i(g,x)}w_\theta(y).
$$

The graph probability accounts for the identities of the observed neighbors. The sum accounts for the observed letters.

This formulation allows different graph realizations to produce the same incoming neighborhood. A receiver need only observe its own neighborhood. In particular, it need not observe the entire graph.

## 3. The counterexample economy

Choose $a\ge1$ and a positive integer $d\ge3a$. Set
$$
\lambda=\frac1{a+1},
\qquad
p_i=\frac12
\quad\text{for every receiver}.
$$
The thresholds are admissible because $\lambda\le1/2$.

The parameter $a$ is the prior odds of the low state relative to the high state. Since $1-\lambda=a\lambda$, equation (1) becomes
$$
\boxed{aL_0(C)\le L_1(C).}
\tag{2}
$$

An adopting receiver must therefore observe evidence sufficiently likely in the high state to overcome the unfavorable prior odds.

### 3.1. A ternary grid

Let $D=\{1,\ldots,d\}$ and define
$$
\mathcal V=\{0,1,2\}^{d}.
$$
There is one auxiliary receiver for every vertex $v\in\mathcal V$.

For each direction $j\in D$, define a permutation $T_j$ of the vertices by
$$
(T_jv)_k=
\begin{cases}
v_k,&k=j,\\
v_k+1\pmod 3,&k\ne j.
\end{cases}
$$

Two properties drive the proof. First,
$$
T_j^3v=v.
\tag{3}
$$
Second,
$$
(T_jv)_k=v_k
\quad\Longleftrightarrow\quad k=j.
\tag{4}
$$

Because $d\ge3$, each permutation has no fixed points. Every direction consequently partitions the grid into triangles
$$
v,\quad T_jv,\quad T_j^2v.
$$

Targets are receivers whose adoption determines the sender’s payoff. The triangles create a conflict between binary communication and persuasion. Two independent draws from the same distribution of binary message profiles must match at at least half the auxiliary vertices on average. On a triangle, however, at most one vertex can match without producing an edge whose two endpoints both match. Every such edge in a winning direction corresponds to an adopting target. Repeated observations at these edges place demands on the available high-state probability mass.

There is one target receiver for every pair
$$
(j,v)\in D\times\mathcal V.
$$

The total population is therefore
$$
n=|\mathcal V|+|D||\mathcal V|
=(d+1)3^d.
$$

### 3.2. Leakage and sender preferences

The graph is deterministic. Auxiliary receivers have no incoming neighbors. Target $(j,v)$ receives leaked messages from every other target and from the two auxiliary vertices $v$ and $T_jv$.

Together with its own message, each target consequently observes the complete tuple of target messages and a pair of auxiliary messages.

The sender earns one if every target in some direction adopts. Formally,
$$
V(S)=
\mathbf 1\left\{
\exists j\in D\ \forall v\in\mathcal V,\ (j,v)\in S
\right\}.
\tag{5}
$$

This objective is monotone and vanishes at the empty set. It exhibits strong complementarity among the targets belonging to a common direction. Auxiliary decisions have no direct payoff consequences.

The sender can succeed through any direction, and the successful direction may vary with the realized messages.

### 3.3. Why the successful direction must be allowed to vary

Consider a hypothetical version of the objective in which the sender must persuade every target in one predetermined direction.

Fix any target in that direction and let $A$ be its adoption event. Summing equation (2) over its adopting observation cells gives
$$
a\Pr_0(A)\le\Pr_1(A)\le1.
$$

If $W$ is the event of sender success under this hypothetical objective, then $W\subseteq A$. Consequently,
$$
a\Pr_0(W)\le1
$$
and
$$
u(\sigma)
=
\frac{a}{a+1}\Pr_0(W)
+\frac1{a+1}\Pr_1(W)
\le\frac2{a+1}.
$$

This bound holds regardless of alphabet size.

Allowing the successful direction to vary changes the economic problem. The sender can distribute low-state success across many directions while keeping the low-state adoption probability of each particular target small. The ternary scheme exploits precisely this flexibility.

## 4. Three letters attain the entire surplus

Consider the following scheme. Every target always receives the letter zero. Each auxiliary receiver has alphabet $\{0,1,2\}$.

- **In state zero**, draw a direction $K$ uniformly from $D$. Send auxiliary receiver $v$ the letter $v_K$.
- **In state one**, draw a letter $C$ uniformly from $\{0,1,2\}$. Send every auxiliary receiver the common letter $C$.

The formal construction assigns the same three-letter alphabet to every receiver, although targets use only one letter.

Because all target messages are constant, a target's informative observation consists entirely of its two auxiliary letters.

Fix target $(j,v)$. We say that it observes **endpoint agreement** when the two auxiliary letters in its observation are equal.

Suppose it observes the particular agreeing pair $(c,c)$.

In state zero, agreement requires
$$
v_K=(T_jv)_K.
$$
By property (4), this is possible only when $K=j$. Hence
$$
L_0(c,c)=
\begin{cases}
1/d,&v_j=c,\\
0,&v_j\ne c.
\end{cases}
$$

In state one, the same pair occurs precisely when the common draw equals $c$, so
$$
L_1(c,c)=\frac13.
$$

The supplied Lean argument establishes the bounds
$$
L_0(c,c)\le\frac1d,
\qquad
L_1(c,c)\ge\frac13,
$$
which suffice for persuasion. The exact probabilities above follow immediately from the construction.

Since $d\ge3a$,
$$
aL_0(c,c)
\le\frac ad
\le\frac13
\le L_1(c,c).
$$
Every target observing endpoint agreement adopts.

Now consider any low-state realization $K=k$. Every target in direction $k$ observes endpoint agreement because
$$
v_k=(T_kv)_k
$$
for every vertex $v$. The entire direction adopts, so the sender wins.

In every high-state realization, every target observes endpoint agreement. The sender wins there as well.

The scheme consequently earns one with probability one. Since no payoff exceeds one,
$$
1\le U_3\le U_*\le1.
$$
Hence
$$
\boxed{U_3=U_*=1.}
\tag{6}
$$

The economic mechanism is that the same high-state evidence supports persuasion across many different low-state realizations. An individual target sees its particular agreeing pair infrequently in the low state, even though every low-state realization produces enough agreeing pairs to secure the sender's prize.

This is the conclusion of `Leakage.Grid.three_optimal`.

## 5. Why every binary scheme performs poorly

Fix an arbitrary scheme with at most two letters per receiver. The scheme may employ any correlation structure, any receiver-specific alphabets, and any finite number of latent atoms.

For an atom $x\in\Omega$, write
$$
M(x)=\text{the complete tuple of target messages},
\qquad
z_v(x)=\text{the message of auxiliary vertex }v.
$$
Let $W$ be the event that the sender wins.

The argument will use **cross-realization matching**. An auxiliary vertex $v$ matches across two realizations $x$ and $y$ when
$$
z_v(x)=z_v(y).
$$

This differs from endpoint agreement in §4. Endpoint agreement compares two distinct receivers within one realization. Cross-realization matching compares the same receiver across two realizations. The latter comparison remains meaningful when different receivers have different alphabets.

The observation cell of target $(j,v)$ at $x$ is exactly
$$
C_{j,v}(x)=
\left\{
y\in\Omega:
\begin{array}{l}
M(y)=M(x),\\
z_v(y)=z_v(x),\\
z_{T_jv}(y)=z_{T_jv}(x)
\end{array}
\right\}.
\tag{7}
$$
In particular, the target's own message supplies the entry omitted from its incoming target messages.

For a set $E\subseteq\Omega$, write
$$
w_\theta(E)=\sum_{x\in E}w_\theta(x).
$$

Whenever $x\in W$, there exists a direction $j=j(x)$ such that, for every $v$,
$$
a\,w_0(C_{j,v}(x))
\le w_1(C_{j,v}(x)).
\tag{8}
$$

These inequalities follow from the posterior test because every target in the selected direction adopts.

An important feature of the proof is that the binary alphabet restriction will be used only for auxiliary receivers. The same upper bound remains valid if targets have unrestricted finite alphabets. This strengthening follows by inspecting the hypotheses used in the counting argument and its application to the economic instance.

### 5.1. Separate the complete target-message tuples

Fix a possible target tuple $t$. Define the unnormalized weight
$$
w(x)=w_0(x)\mathbf 1\{x\in W,\ M(x)=t\},
$$
and set
$$
q=\sum_xw(x),
\qquad
H=\sum_{x:M(x)=t}w_1(x).
$$

Thus $q$ is the successful low-state probability mass associated with $t$, while $H$ is the entire high-state probability mass associated with that tuple.

We will prove
$$
aq\le6H.
\tag{9}
$$

For any atom $x$ with $w(x)>0$, choose a winning direction $j(x)$ and write $T=T_{j(x)}$. Equation (8) implies, for every vertex $v$,
$$
a\sum_yw(y)
\mathbf 1\{z_v(y)=z_v(x),\
z_{Tv}(y)=z_{Tv}(x)\}
\le H.
\tag{10}
$$

The justification deserves particular care. The weighted event on the left is contained in the complete observation cell in (7). Its low-state mass can only decrease when we restrict attention to successful atoms. The high-state mass of that complete cell is at most $H$, since every atom in the cell has target tuple $t$.

More explicitly, if
$$
E_v(x)=
\{y:z_v(y)=z_v(x),\ z_{Tv}(y)=z_{Tv}(x)\},
$$
then
$$
\begin{aligned}
a\sum_{y\in E_v(x)}w(y)
&\le a\,w_0(C_{j(x),v}(x))\\
&\le w_1(C_{j(x),v}(x))\\
&\le H.
\end{aligned}
$$

The posterior rule is therefore applied to the complete observation cell before the low-state mass is restricted to successful realizations. Receivers need never infer that the sender has won.

### 5.2. Binary alphabets force frequent matching

Let $r=|\mathcal V|=3^d$. For each vertex $v$, define
$$
F_v(x)=
\sum_yw(y)\mathbf 1\{z_v(y)=z_v(x)\},
\qquad
F(x)=\sum_vF_v(x).
$$

At a fixed vertex, let $b_0,b_1$ be the masses assigned to its two possible letters, allowing an unused letter to have zero mass. Then
$$
b_0+b_1=q
$$
and
$$
\sum_xw(x)F_v(x)
=b_0^2+b_1^2
\ge\frac{q^2}{2}.
$$
The inequality follows from $(b_0-b_1)^2\ge0$.

Summing over auxiliary vertices yields
$$
\boxed{
\sum_xw(x)F(x)\ge\frac{rq^2}{2}.
}
\tag{11}
$$

For $q>0$, one can interpret this calculation by drawing two independent atoms from the probability law $w/q$. At each vertex, their auxiliary messages match with probability at least one half.

Independence is needed only between these two analytical draws. Within either draw, the auxiliary messages may be arbitrarily correlated.

### 5.3. The winning direction limits matching

Fix an atom $x$ with positive weight and its selected permutation $T$. Consider the triangle
$$
v,\quad Tv,\quad T^2v.
$$

For a second atom $y$, let $P,Q,R$ be the indicators that its auxiliary letters match those of $x$ at the three respective vertices.

The elementary inequality
$$
P+Q+R\le1+PQ+QR+RP
\tag{12}
$$
holds for all three binary indicators.

Indeed, if exactly two vertices match, one edge has two matching endpoints. If all three vertices match, all three edges have two matching endpoints. The remaining cases are immediate.

Multiply (12) by $w(y)$, sum over $y$, and multiply by $a$. Each of the three edge terms is bounded by $H$ using (10). The closing edge is covered because $T^3v=v$. We obtain
$$
a\bigl(F_v(x)+F_{Tv}(x)+F_{T^2v}(x)\bigr)
\le aq+3H.
$$

Summing over all $v$, and using that $T$ is a permutation, gives
$$
\boxed{3aF(x)\le r(aq+3H).}
\tag{13}
$$

This holds separately for every positive-weight atom $x$. Although the winning direction can change with $x$, the right-hand side is independent of that choice.

In particular, the argument requires no independence between the first atom and its selected winning direction.

### 5.4. Combine the bounds

Multiply (13) by $w(x)$ and sum over $x$. Zero-weight atoms contribute nothing, giving
$$
3a\sum_xw(x)F(x)
\le rq(aq+3H).
$$
Combining this with (11),
$$
\frac32arq^2\le rq(aq+3H).
$$

If $q=0$, equation (9) follows immediately. Otherwise, divide by $rq>0$ and rearrange:
$$
\frac32aq\le aq+3H
\quad\Longrightarrow\quad
\boxed{aq\le6H.}
$$

The origin of the constant six becomes especially transparent after normalization. For $q>0$, let $X,Y$ be independent draws from $w/q$. Then
$$
\mathbb E\left[\frac{F(X)}{rq}\right]
=
\frac1r\sum_v
\Pr\bigl(z_v(X)=z_v(Y)\bigr).
$$

This is the expected fraction of auxiliary vertices that match across two successful low-state realizations sharing the same target tuple.

Equations (11) and (13) imply
$$
\frac12
\le
\mathbb E\left[\frac{F(X)}{rq}\right]
\le
\frac13+\frac{H}{aq}.
$$

Consequently,
$$
\frac{H}{aq}\ge\frac12-\frac13=\frac16.
$$

Binary alphabets force a matching fraction of at least one half. A triangle can accommodate a matching fraction of only one third without an edge having two matching endpoints. The difference accounts for the high-state mass required by the posterior inequalities.

The unnormalized argument is the substance of `Leakage.selected_collision_bound`.

### 5.5. Recover the ex ante payoff

Sum (9) over all complete target tuples. The successful low-state masses partition the event $W$, and the high-state masses sum to one. Hence
$$
a\Pr_0(W)\le6.
\tag{14}
$$

The number of possible target tuples introduces no multiplicative loss. Each tuple contributes its own high-state mass, and these masses exhaust a single probability distribution.

Since the sender's payoff is the indicator of winning and the high-state success probability is at most one,
$$
\begin{aligned}
u(\sigma)
&=\frac{a}{a+1}\Pr_0(W)
+\frac1{a+1}\Pr_1(W)\\
&\le\frac6{a+1}+\frac1{a+1}\\
&=\frac7{a+1}.
\end{aligned}
$$

The argument holds for every binary scheme. Taking the supremum preserves the bound:
$$
\boxed{U_2\le\frac7{a+1}.}
\tag{15}
$$

This is the conclusion of `Leakage.Grid.binary_upper`. Together with (6), it establishes the quantitative assertion of Theorem 1.

### 5.6. A sharper bound from the same counting argument

The following refinement is an additional mathematical deduction. It is absent from the supplied Lean source.

**Proposition 2 (Improved binary upper bound).** For the same grid economy,
$$
\boxed{U_2\le\frac5{a+1}.}
\tag{16}
$$

**Proof.** Return to a fixed target tuple $t$ and the quantities $q,H$ defined in §5.1.

If $q=0$, the desired inequality $aq\le4H$ is immediate. If $H=0$, equation (9) implies $q=0$. We may therefore assume $q,H>0$.

Draw $X,Y$ independently from the successful low-state distribution $w/q$. Independently of both, draw $Z$ from the high-state distribution restricted to the target tuple $t$ and normalized by $H$.

Define
$$
A=\frac1r\sum_v
\Pr\bigl(z_v(X)=z_v(Y)\bigr)
$$
and
$$
B=\frac1r\sum_v
\Pr\bigl(z_v(X)=z_v(Z)\bigr).
$$

The quantity $A$ measures matching between two successful low-state draws. The quantity $B$ measures matching between a successful low-state draw and a high-state draw with the same target tuple.

Fix $x$ with $w(x)>0$, and let $T=T_{j(x)}$ be its selected winning permutation. Write
$$
I_v(x,y)=\mathbf 1\{z_v(y)=z_v(x)\}.
$$

The proof of (10) gives the more precise inequality
$$
aq\,\mathbb E_Y[I_v(x,Y)I_{Tv}(x,Y)]
\le
H\,\mathbb E_Z[I_v(x,Z)I_{Tv}(x,Z)].
\tag{17}
$$

The right-hand side retains the actual high-state mass of the observation cell. Since the product of two indicators is no larger than either indicator,
$$
aq\,\mathbb E_Y[I_v(x,Y)I_{Tv}(x,Y)]
\le
H\,\mathbb E_Z[I_v(x,Z)].
\tag{18}
$$

Next, sum the triangle inequality (12) over all vertices. Each vertex and each directed edge occurs three times. After division by three,
$$
\sum_v I_v(x,y)
\le
\frac r3+
\sum_v I_v(x,y)I_{Tv}(x,y).
$$

Take expectations over $Y$, multiply by $aq$, and use (18). This gives
$$
aq\left(
\sum_v\mathbb E_Y[I_v(x,Y)]-\frac r3
\right)
\le
H\sum_v\mathbb E_Z[I_v(x,Z)].
$$

Averaging over $X$ and dividing by $r$ yields
$$
aq\left(A-\frac13\right)\le HB.
\tag{19}
$$

It remains to compare $A$ and $B$ using the binary marginal distributions.

Fix a vertex and let $p$ be the probability of one of its letters under the distribution of $X$. Its low-state matching probability is
$$
p^2+(1-p)^2.
$$
Its cross-state matching probability is at most
$$
\max\{p,1-p\},
$$
regardless of the high-state distribution of that letter.

For every $p\in[0,1]$,
$$
\max\{p,1-p\}
\le
4\left(p^2+(1-p)^2-\frac13\right).
\tag{20}
$$

To verify this inequality, put $s=|p-\tfrac12|$. The right-hand side minus the left-hand side equals
$$
8s^2-s+\frac16
=
8\left(s-\frac1{16}\right)^2+\frac{13}{96}
\ge0.
$$

Averaging (20) over vertices gives
$$
B\le4\left(A-\frac13\right).
$$

Since $A\ge1/2$, we have $A-1/3>0$. Substituting into (19) and cancelling this positive factor yields
$$
aq\le4H.
$$

Finally, summing over target tuples gives
$$
a\Pr_0(W)\le4.
$$
The ex ante payoff therefore satisfies
$$
u(\sigma)
\le
\frac4{a+1}+\frac1{a+1}
=\frac5{a+1}.
$$

Taking the supremum proves the proposition. $\square$

This refinement establishes that the constant seven in the supplied upper bound is not sharp. It leaves the optimal constant undetermined.

## 6. A numerical illustration

Take $a=13$ and $d=39$. Then the prior probability of the high state is $1/14$, and every receiver has threshold $1/2$.

Consider the auxiliary vertex $v=(0,\ldots,0)$ and direction $j=1$. Its paired vertex is
$$
T_1v=(0,1,\ldots,1).
$$

Under the ternary scheme, target $(1,v)$ observes $(0,0)$ with low-state probability $1/39$ and high-state probability $1/3$. Its posterior probability of the low state is
$$
\frac{(13/14)(1/39)}
{(13/14)(1/39)+(1/14)(1/3)}
=\frac12.
$$
The target adopts at the threshold.

The same mechanism persuades the entire selected direction in every low-state realization.

The quantitative results in the supplied Lean source give
$$
U_3=U_*=1,
\qquad
U_2\le\frac12.
$$

The additional refinement in Proposition 2 improves the latter estimate to
$$
U_2\le\frac5{14}\approx0.3571.
$$

These conclusions follow analytically from the construction. No simulation or numerical optimization is required.

## 7. Negating the uniform guarantee

Suppose that some $c>0$ guaranteed
$$
U_2\ge cU_*
$$
for every admissible instance.

Choose
$$
a=1+\frac7c
$$
and a finite integer $d>3a$. The constructed instance satisfies
$$
U_*=1
$$
and
$$
U_2\le\frac7{a+1}
=\frac{7c}{7+2c}<c.
$$
It follows that
$$
U_2<cU_*,
$$
contradicting the proposed guarantee.

This is the quantifier argument in the supplied declaration `resolution`. It uses only the original constant seven.

Each proposed positive approximation constant is defeated by a finite economy. Equivalently, along any sequence of the constructed economies with $a\to\infty$ and $d\ge3a$,
$$
\frac{U_2}{U_*}\longrightarrow0.
$$

The stronger bound in Proposition 2 is unnecessary for this conclusion.

## 8. Positive guarantees and the scope of the result

The negative result concerns a uniform guarantee across the entire class of admissible instances. Two general lower bounds identify restrictions under which a positive guarantee does exist.

Both arguments in §§8.1–8.2 are additional mathematical deductions from the economic model. Neither is stated in the supplied Lean source.

### 8.1. A guarantee depending on the prior

Every instance admits a binary full-revelation scheme. Send the same state-revealing letter to every receiver.

In the high state, all receivers adopt because their posterior probability of state zero is zero. Leakage provides no further information.

Monotonicity and normalization give
$$
U_2\ge\lambda V(N).
$$
Since $U_*\le V(N)$, it follows that
$$
\boxed{U_2\ge\lambda U_*.}
\tag{21}
$$

Thus any class of instances satisfying
$$
\lambda\ge\underline\lambda>0
$$
admits a uniform approximation guarantee of at least $\underline\lambda$.

The counterexamples exploit the freedom to let the high-state probability approach zero.

### 8.2. A guarantee depending on population size

**Proposition 3 (Bounded-population guarantee).** Every admissible instance with $n\ge1$ receivers satisfies
$$
\boxed{U_2\ge\frac1nU_*.}
\tag{22}
$$

**Proof.** Index receivers in increasing order of their thresholds,
$$
p_1\le p_2\le\cdots\le p_n,
$$
breaking ties arbitrarily. Define
$$
R_i=\{i,i+1,\ldots,n\}.
$$

Fix any communication scheme $\sigma$, with arbitrary finite alphabets. Let $A_i$ be the event that receiver $i$ adopts.

On every positive-probability observation at which receiver $i$ adopts, the posterior probability of state one is at least $1-p_i$. Summing over those observations gives
$$
(1-p_i)\Pr(A_i)
\le\Pr(\theta=1,A_i)
\le\lambda.
$$
Therefore
$$
\Pr(A_i)\le\frac{\lambda}{1-p_i}.
\tag{23}
$$

Let $E_i$ be the event that $i$ is the lowest-index adopter. On $E_i$, the adopter set is contained in $R_i$. By monotonicity,
$$
V(S)\le V(R_i).
$$

The events $E_i$ partition the event that at least one receiver adopts. Since $V(\varnothing)=0$, we obtain
$$
\begin{aligned}
u(\sigma)
&\le\sum_{i=1}^n V(R_i)\Pr(E_i)\\
&\le\sum_{i=1}^n V(R_i)\Pr(A_i)\\
&\le\sum_{i=1}^n\frac{\lambda V(R_i)}{1-p_i}.
\end{aligned}
\tag{24}
$$

We now construct a binary scheme for each $i$ that earns at least the corresponding summand.

Use a common favorable letter and a common unfavorable letter. Send the favorable letter to every receiver with probability one in state one and with probability
$$
\alpha_i=
\frac{\lambda p_i}{(1-\lambda)(1-p_i)}
$$
in state zero. Otherwise, send the unfavorable letter to everyone.

The threshold restriction $p_i\le1-\lambda$ implies
$$
0\le\alpha_i\le1,
$$
so this is a feasible binary scheme.

The favorable letter occurs with ex ante probability
$$
\lambda+(1-\lambda)\alpha_i
=\frac{\lambda}{1-p_i}.
$$

Its posterior probability of state zero is
$$
\frac{(1-\lambda)\alpha_i}
{\lambda+(1-\lambda)\alpha_i}
=p_i.
$$

Every receiver in $R_i$ has threshold at least $p_i$, so all of them adopt upon observing the favorable letter. Because every receiver receives the same letter and the graph is independent, leakage supplies no additional evidence about the state.

The scheme therefore earns at least
$$
\frac{\lambda V(R_i)}{1-p_i}.
$$

It follows that
$$
U_2\ge\frac{\lambda V(R_i)}{1-p_i}
\qquad\text{for every }i.
$$

Applying these inequalities to (24) gives
$$
u(\sigma)\le nU_2.
$$

Since $\sigma$ was arbitrary, taking the supremum over all finite communication schemes yields
$$
U_*\le nU_2.
$$
This proves the proposition. $\square$

### 8.3. Necessary conditions for a vanishing approximation ratio

Combining (21) and (22), every admissible instance satisfies
$$
\boxed{
U_2\ge
\max\left\{\lambda,\frac1n\right\}U_*.
}
\tag{25}
$$

In particular, along any sequence of instances with $U_*>0$ and
$$
\frac{U_2}{U_*}\longrightarrow0,
$$
we necessarily have
$$
\lambda\longrightarrow0
\qquad\text{and}\qquad
n\longrightarrow\infty.
$$

Both features occur in the grid construction:
$$
\lambda=\frac1{a+1},
\qquad
n=(d+1)3^d,
\qquad
d\ge3a.
$$

Thus the decline in the favorable-state probability and the growth of the population are economically consequential features of the counterexample.

### 8.4. Original messages and posterior responses

The alphabet restriction concerns the messages originally sent to each receiver. A receiver can have many distinct observations after leakage and can respond optimally to each one.

The proof allows arbitrary binary communication schemes, including schemes whose letters have no interpretation as action recommendations. A formulation imposing direct recommendation obedience would require separate attention to its feasible set and its benchmark.

The distinction matters when interpreting the relationship between the pilot problem and the motivating question about direct and indirect persuasion.

### 8.5. Sender preferences and network structure

The construction uses substantial complementarity in sender preferences and extensive leakage among targets. Its population grows exponentially in the grid dimension.

The proof leaves open stronger guarantees for restricted classes of sender objectives, sparse leakage networks and other narrower environments. It also leaves open the best possible dependence of the binary approximation guarantee on population size.

The result does not establish that three messages suffice for optimal persuasion in every instance. It establishes that three messages attain the unrestricted optimum in a family where the best binary approximation ratio approaches zero.

### 8.6. Attribution and interpretation

The cited paper motivates the question about direct and indirect communication under leakage. The theorem and reconstruction presented here follow the supplied FE-249 pilot formulation and Lean source. No claim of priority is made.

The conclusions here apply to the model specified in §2.

Within that scope, the economic conclusion is that **binary individual decisions do not imply that binary original messages preserve a positive uniform fraction of persuasion value under leakage**. A third letter can support a pattern of correlated evidence that achieves the full sender payoff even as the best binary payoff vanishes.

## Appendix A. Correspondence with the supplied Lean source

### A.1. Principal declarations

The following table records the relationship between the exposition and the supplied source. Except for `resolution`, declaration names are given relative to the namespace `Leakage`.

| Mathematical content | Lean declarations |
|---|---|
| Finite probability laws and expected values | `Law`, `Law.avg`, `Law.avg_le` |
| Event masses and letter probabilities | `mass`, `fiber`, `sum_fiber_mul`, `sum_fiber` |
| Restriction and comparison of event masses | `cut`, `cut_nonneg`, `mass_nonneg`, `mass_mono`, `mass_cut` |
| Finite communication schemes and alphabet restrictions | `Scheme`, `Scheme.fits`, `silent`, `schemeOfLaws` |
| Economic primitives and graph distribution | `Problem` |
| Observed messages and incoming-neighbor identities | `Problem.messageCell`, `Problem.likelihood` |
| Adoption and posterior equivalence | `Problem.adopters`, `Problem.posterior_rule` |
| Expected utility and supremum definitions | `Problem.statePay`, `Problem.pay`, `Problem.U`, `Problem.Ustar` |
| Payoff and supremum bounds | `Problem.statePay_le`, `Problem.pay_le`, `Problem.le_U`, `Problem.le_Ustar`, `Problem.Ustar_le`, `Problem.U_le_star`, `Problem.U_two_le` |
| Ternary grid and coordinate rotations | `Grid.Vertex`, `Grid.rotate`, `Grid.rotate_ne`, `Grid.rotate_three`, `Grid.shift`, `Grid.shift_three` |
| Direction permutations and their properties | `Grid.turn`, `Grid.turn_three`, `Grid.turn_agree` |
| Population and leakage graph | `Grid.Target`, `Grid.Receiver`, `Grid.neighbors`, `Grid.no_self` |
| Sender objective | `Grid.wins`, `Grid.prize`, `Grid.prize_mono`, `Grid.prize_empty` |
| Prior, thresholds and likelihood test | `Grid.rate_pos`, `Grid.rate_half`, `Grid.rate_identity`, `Grid.game`, `Grid.half_test` |
| Complete target observations | `pairCell`, `Grid.targetTuple`, `Grid.targetView`, `Grid.message_cell`, `Grid.target_likelihood`, `Grid.target_rule` |
| Uniform finite draws | `Law.uniformImage`, `Law.uniformImage_mass` |
| Three-letter construction | `Grid.shade`, `Grid.letter`, `Grid.three`, `Grid.three_fits`, `Grid.three_view` |
| Likelihood bounds for endpoint agreement | `Grid.low_mass`, `Grid.high_mass` |
| Ternary adoption, success and optimality | `Grid.shade_adopts`, `Grid.three_wins`, `Grid.three_pay`, `Grid.three_optimal` |
| Binary matching lower bound | `binary_collision`, `binary_collision_sum` |
| Triangle and permutation estimates | `triple_matches`, `cycle_bound` |
| Realization-dependent winning permutation | `selected_collision_bound` |
| Aggregation over complete target tuples | `charge_success` |
| Success probabilities and binary upper bound | `Grid.state_mass`, `Grid.binary_state_zero`, `Grid.binary_upper` |
| Negation of a uniform positive guarantee | `resolution` |

### A.2. Results explicitly stated in the source and additional deductions

The central quantitative assertions stated in the supplied Lean source are
$$
U_3=U_*=1
$$
under the condition $d\ge3a$, and
$$
U_2\le\frac7{a+1}.
$$

The binary upper bound itself does not require $d\ge3a$. That condition is used to establish the performance of the ternary scheme.

Several statements in the exposition go beyond the exact conclusions of individual declarations.

- **Finite representation.** The definition `schemeOfLaws` explicitly realizes joint message laws as finite-atom schemes. The converse follows by aggregating atoms with identical profiles.
- **Exact ternary likelihoods.** The declarations `Grid.low_mass` and `Grid.high_mass` establish the upper and lower bounds needed for adoption. The exact probabilities in §4 follow directly from the uniform draws.
- **Unrestricted target alphabets.** The declaration `Grid.binary_state_zero` assumes that the whole scheme fits two letters per receiver. Its proof uses this assumption only for auxiliary receivers when invoking `charge_success`. The corresponding mathematical bound therefore extends to unrestricted finite target alphabets.
- **Predetermined winning direction.** The payoff bound in §3.3 is a separate application of the posterior inequality.
- **Improved constant.** Proposition 2 retains additional information about high-state observation cells and derives $U_2\le5/(a+1)$.
- **General positive guarantees.** The full-revelation guarantee and Proposition 3 establish the lower bound in (25).

These additions are supported by the mathematical arguments given in the manuscript. They are not presented as separately verified Lean theorems.

### Prior work and verification

[Nika Haghtalab, Mingda Qiao and Kunhe Yang](https://arxiv.org/pdf/2411.16624v2#page=21) asked whether two messages per receiver can approximate the best expected payoff under leakage. Their Appendix E.2 gives computational evidence of a strict gap on three receivers and uses equality relations between messages. This family rules out every positive constant approximation. Receivers respond to their observations, with no requirement that messages be obeyed as recommendations. The result concerns expected utility for a general nondecreasing set payoff.

[Haghtalab, Qiao and Yang, Appendices B and E](https://arxiv.org/pdf/2411.16624v2#page=28) develop related public-versus-private bounds and examples based on matching messages. Related ways to encode information appear in [Liporace, Chapter 2](https://iris.unibocconi.it/retrieve/66c6abb6-9091-46be-93a0-61950e68abd5/Liporace_Revised_Thesis.pdf#page=99) and [Babichenko, Talgam-Cohen, Xu and Zabarnyi](https://arxiv.org/pdf/2111.09789#page=8). [Kerman and Tenev](https://www.cerge-ei.cz/pdf/wp/Wp772.pdf#page=6) study one-hop spillovers in undirected networks. The separation here uses growing directed networks, a prior tending to zero and complementary adoption decisions.

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.
