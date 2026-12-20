# FE-212 · Local sources and replicator attractors

*FE212 · Human review pending*

**Question.** If the content of a sink equilibrium fails to be a replicator attractor, must that content contain a local source?

**Answer.** No. A finite normal-form game with five binary-action players provides a counterexample. Its unique sink equilibrium has invariant content containing no local source, even when mixed sources are allowed. Nevertheless, every neighborhood of that content contains an interior initial condition whose replicator trajectory eventually remains a fixed positive distance away.

The counterexample separates two economic phenomena. A local source requires a particular configuration of simultaneous payoff comparisons. Replicator trajectories can instead accumulate growth through a sequence of changing payoff environments. The construction exploits this distinction using an endogenous oscillator and two populations whose incentives alternate over time.

This note reconstructs the supplied proof of `resolution` in mathematical language. Declaration names refer to the supplied Lean development, principally the namespace `FE212`.

---

## 1. Economic primitives and scope

Consider a finite normal-form game with player set $I$, finite action sets $A_i$, pure-profile space $A=\prod_i A_i$, and payoff functions $u_i:A\to\mathbb R$.

The mixed-strategy space is

$$
\mathcal X=\prod_{i\in I}\Delta(A_i).
$$

Players randomize independently. Equivalently, each player represents a population, and its mixed strategy records the population shares using its available actions. Write $u_i(a,p_{-i})$ for the expected payoff to action $a$ against the other populations' current mixes.

### The response graph

The vertices are pure profiles. There is a directed edge from $v$ to $w$ when precisely one player $i$ changes action and

$$
u_i(w)\geq u_i(v).
$$

Thus indifferent switches are permitted. A **sink equilibrium** is a strongly connected component with no outgoing edge.

For a set $S$ of pure profiles, its **content** is

$$
\operatorname{cont}(S)
=
\left\{
p\in\mathcal X:
\prod_i\operatorname{supp}(p_i)\subseteq S
\right\}.
$$

This is the union of the product faces whose pure vertices belong to $S$. The product-support condition matters because independent mixing can assign positive probability to pure profiles outside a proposed component.

### Local sources

Choose nonempty restricted action sets $B_i\subseteq A_i$, generating the product face

$$
Y=\prod_i\Delta(B_i).
$$

A point $p\in\operatorname{cont}(S)\cap Y$ is a **local source** relative to $Y$ if $Y$ extends outside the content and, for every player,

$$
\operatorname{supp}(p_i)
=
\underset{a\in B_i}{\arg\min}\;
u_i(a,p_{-i}).
$$

The equality requires every supported action to minimize payoff within the face and every minimizing action to receive positive probability. In particular, a player mixing between two available actions must be indifferent between them.

Economically, the source condition identifies a state where the incumbent support consists precisely of the least rewarding available actions. Actions available in the extending face but absent from the support consequently earn strictly higher payoffs.

### Replicator attraction

The continuous-time multipopulation replicator equation is

$$
\dot p_{ia}
=
p_{ia}
\left[
u_i(a,p_{-i})
-
\sum_{b\in A_i}p_{ib}u_i(b,p_{-i})
\right].
$$

An invariant set $C$ is an attractor under the pilot definition if some neighborhood $U\supseteq C$ satisfies

$$
\forall\varepsilon>0\;\exists T\geq0\;
\forall p^0\in U\cap\mathcal X\;
\forall t\geq T,
\qquad
d(\phi_t(p^0),C)<\varepsilon,
$$

where $\phi_t$ denotes the replicator flow.

The waiting time is uniform across initial conditions in the neighborhood. A weaker interpretation permits the waiting time to depend on the initial condition. The counterexample defeats both interpretations.

*Declaration trace:* `Edge`, `IsSink`, `content`, `face`, `LocalSource`, `drift`, `Solution`, `Invariant`, `UniformlyAttracts`, `Attractor`, `PointwiseAttracts`.

---

## 2. The five-player game

There are five players, indexed by $x,y,s,q,r$, each with actions $0$ and $1$. Use the same letters for their probabilities of playing action $1$. The state space is therefore the cube

$$
p=(x,y,s,q,r)\in[0,1]^5.
$$

Action $0$ always pays zero. The expected payoff gains from choosing action $1$ are

$$
\begin{aligned}
g_x(p)&=sr-\frac{17}{64}-y,\\
g_y(p)&=(1-s)(1-r)-\frac{17}{64}-x,\\
g_s(p)&=2q-1,\\
g_q(p)&=1-2s,\\
g_r(p)&=2q-1.
\end{aligned}
\tag{1}
$$

These formulas specify a genuine finite normal-form game. At a pure profile $v\in\{0,1\}^5$, set

$$
u_i(v)=v_i g_i(v).
$$

Each gain is independent of the focal player's own action and multi-affine in the other players' shares. Independent expectation therefore reproduces (1). For example, $sr$ is the probability that both $s$ and $r$ choose action $1$.

The economic structure has three features.

- Player $x$ benefits from joint adoption by $s$ and $r$.
- Player $y$ benefits from joint nonadoption by those same players.
- Adoption by either $x$ or $y$ directly reduces the other's incentive to adopt.

Meanwhile, $s$ prefers to match $q$, whereas $q$ prefers to oppose $s$. Player $r$ faces the same incentives as $s$. These last three players generate an autonomous environment for the first two.

For example, when $x=y=0$ and $s=r=3/4$,

$$
g_x=\frac{19}{64},
\qquad
g_y=-\frac{13}{64}.
$$

At $s=r=1/4$, these gains reverse. The changing environment can successively favor each population, although no environment makes both gains nonnegative at $x=y=0$.

The binary replicator equations reduce to

$$
\boxed{\dot p_i=p_i(1-p_i)g_i(p).}
\tag{2}
$$

Indeed, player $i$'s average payoff is $p_i g_i(p)$. The derivative of its action-zero share is the negative of (2), including at the boundary.

*Declaration trace:* `Player`, `Vertex`, `Shares`, `Game`, `gain`, `game`, `expected`, `expected_game`, `drift_game`.

---

## 3. The unique sink and its exact content

Define the pure-profile set

$$
S=\{v\in\{0,1\}^5:v_x=0\text{ or }v_y=0\}.
$$

It contains $24$ of the game's $32$ pure profiles.

### Closure

Any unilateral move from $S$ to its complement would have to switch either $x$ or $y$ to action $1$ while the other already plays $1$.

If $y=1$, then

$$
g_x=sr-\frac{17}{64}-1
\leq-\frac{17}{64}<0.
$$

The analogous inequality holds for $g_y$ when $x=1$. Such a switch strictly reduces the mover's payoff. Hence no response edge leaves $S$.

### Strong connectivity

Fix $x,y,r$. The pair $(s,q)$ admits the directed improvement cycle

$$
(0,0)\longrightarrow(0,1)
\longrightarrow(1,1)
\longrightarrow(1,0)
\longrightarrow(0,0).
$$

The cycle follows immediately from $g_s=2q-1$ and $g_q=1-2s$.

Because $r$ also prefers to match $q$, one can move around this cycle until $q$ has the desired value, switch $r$ if necessary, and continue around the cycle. Consequently, every configuration of $(s,q,r)$ communicates with $(0,0,0)$ while $x,y$ remain fixed.

It remains to connect the three admissible pairs

$$
(x,y)\in\{(0,0),(1,0),(0,1)\}.
$$

From $(0,0)$, setting $s=r=1$ makes adoption by $x$ profitable. Setting $s=r=0$ makes its return to action $0$ profitable. Conversely, $y$ can profitably adopt when $s=r=0$ and return when $s=r=1$.

These paths connect every vertex of $S$ to the common vertex $(0,0,0,0,0)$ in both directions. Together with closure, this establishes that $S$ is a sink strongly connected component. Closure also guarantees maximality among strongly connected sets.

Every excluded vertex has $x=y=1$, so switching $x$ to zero strictly improves its payoff and enters $S$. Any other sink would therefore intersect $S$, forcing equality by strong connectivity and closure. The sink is unique.

### Content and distance

Under independent mixing, the probability that both first players choose action $1$ is $xy$. Thus the exact content is

$$
\boxed{
C=\operatorname{cont}(S)
=\{p\in[0,1]^5:x=0\text{ or }y=0\}.
}
\tag{3}
$$

In the sup norm,

$$
d_\infty(p,C)=\min\{x,y\}.
\tag{4}
$$

Setting the smaller coordinate to zero achieves this distance. Every point of $C$ must differ from $p$ by at least one of the two corresponding coordinate differences.

*Declaration trace:* `sink`, `sink_closed`, `turn_q`, `turn_s`, `turn_r`, `cycle_paths`, `control_paths`, `base_paths`, `hub_paths`, `sink_is_sink`, `walk_mem`, `sink_unique`, `mem_content_iff`, `close_content_iff`.

---

## 4. Why the content contains no local source

Suppose, toward a contradiction, that $p\in C$ is a local source relative to an extending product face $Y$.

Because $Y$ contains some point outside $C$, it must permit action $1$ for both $x$ and $y$. Otherwise one of those coordinates would vanish everywhere on $Y$.

Whenever $x<1$, action $0$ belongs to player $x$'s support. Its payoff must therefore be no greater than the payoff of the available action $1$. Hence

$$
x<1
\quad\Longrightarrow\quad
sr\geq\frac{17}{64}+y.
\tag{5}
$$

Likewise,

$$
y<1
\quad\Longrightarrow\quad
(1-s)(1-r)\geq\frac{17}{64}+x.
\tag{6}
$$

An indispensable boundary argument establishes that both inequalities apply. If $x=1$, membership in $C$ forces $y=0$. Equation (6) would then require

$$
(1-s)(1-r)\geq 1+\frac{17}{64},
$$

which is impossible. Similarly, $y=1$ is impossible.

We therefore obtain simultaneously

$$
sr\geq\frac{17}{64},
\qquad
(1-s)(1-r)\geq\frac{17}{64}.
\tag{7}
$$

For any $s,r\in[0,1]$,

$$
\min\{sr,(1-s)(1-r)\}\leq\frac14.
\tag{8}
$$

To prove this, if $r\leq1-s$, then $sr\leq s(1-s)\leq1/4$. Otherwise $1-r\leq s$, giving the same upper bound for $(1-s)(1-r)$.

Since $17/64>1/4$, equations (7) and (8) contradict each other.

This argument covers every extending product face and every possible support pattern. It uses only a necessary implication of the full restricted-argmin equality. Consequently, it excludes pure and mixed local sources alike.

*Declaration trace:* `extending_face`, `incompatible_gains`, `obstruction`, `no_local_source`.

---

## 5. Existence, uniqueness and invariance

The dynamics must generate actual complete trajectories for the escape construction to establish a counterexample.

For interior coordinates introduce log odds

$$
a_i=\log\frac{p_i}{1-p_i},
\qquad
p_i=\sigma(a_i)=\frac{e^{a_i}}{1+e^{a_i}}.
$$

Since $\sigma'(a)=\sigma(a)(1-\sigma(a))$, equation (2) becomes

$$
\dot a_i=g_i(\sigma(a)).
\tag{9}
$$

All gains have absolute value at most $2$ on the cube. The gain vector is Lipschitz with constant $4$ in the sup norm, and the sigmoid is $1$-Lipschitz. The resulting unconstrained vector field is globally bounded and Lipschitz.

The supplied proof establishes global existence directly through Euler estimates and compactness. For a controlled field $F$, it constructs values satisfying, coordinatewise,

$$
|a_i(t)-a_i(s)|\leq2|t-s|,
$$

and

$$
|a_i(t)-a_i(s)-(t-s)F_i(a(s))|
\leq8|t-s|^2.
\tag{10}
$$

Euler steps achieve these estimates for neighboring requested times. Start at zero and step outward in both time directions. For successive lengths $h,k$ the speed and Lipschitz bounds give total error at most $8h^2+8k^2+8hk\leq8(h+k)^2$. Joining adjacent estimates thus handles any finite collection of times. Compactness below uses the Tychonoff theorem.

With $a(0)=b$, the candidate values lie in the compact product of intervals

$$
\prod_{t\in\mathbb R}\prod_i
[b_i-2|t|,b_i+2|t|].
$$

Each requested pairwise estimate is closed. The finite intersection property therefore produces a single function satisfying every estimate simultaneously. Dividing the second estimate in (10) by $|t-s|$ and taking $t\to s$ gives the desired derivative.

Boundary initial conditions are handled by holding initially pure coordinates constant and applying the sigmoid chart to the remaining coordinates. For uniqueness, the share-space velocity is $8$-Lipschitz. The proof obtains the dependence estimate

$$
\|P(t)-Q(t)\|_\infty
\leq e^{8|t|}\|P(0)-Q(0)\|_\infty.
\tag{11}
$$

Take the maximum over the five coordinates in the strict estimate of `solution_dependence` and let the initial upper bound decrease to the initial distance to obtain (11). Thus every cube initial condition admits a unique complete trajectory.

Finally, (2) implies

$$
-2p_i\leq\dot p_i\leq2p_i.
$$

The corresponding exponential integrating factors show that a coordinate equal to zero at any time remains zero in both time directions. By (3), $C$ is invariant.

*Declaration trace:* `ControlledField`, `Chord`, `euler_chords`, `finite_chords`, `global_chords`, `deriv_of_chords`, `controlled_global_solution`, `complete_log_path`, `supportChart`, `replicator_exists`, `solution_dependence`, `replicator_unique`, `replicator_wellposed`, `zero_persists`, `content_invariant`.

---

## 6. The oscillator and the growth mechanism

The central argument exploits the autonomous $(s,q,r)$ subsystem.

Choose initial conditions with $a_r=a_s$. Their derivatives coincide, so $r=s$ for all time. Write

$$
z=s-\frac12,
\qquad
w=q-\frac12.
$$

The subsystem becomes

$$
\dot z=2\left(\frac14-z^2\right)w,
\qquad
\dot w=-2\left(\frac14-w^2\right)z.
\tag{12}
$$

Direct differentiation shows that

$$
H(z,w)=
\left(\frac14-z^2\right)
\left(\frac14-w^2\right)
$$

is conserved. Initialize $s=r=3/4$ and $q=1/2$. Then $H=3/64$.

Each factor in $H$ is nonnegative and at most $1/4$. Conservation therefore implies

$$
z^2,w^2\leq\frac1{16}.
$$

Expanding the conserved-energy equation gives

$$
z^2+w^2=\frac1{16}+4z^2w^2
\geq\frac1{16}.
$$

In particular, throughout the trajectory,

$$
|zw|\leq\frac1{16},
\qquad
\frac14\leq q\leq\frac34,
\qquad
|a_q|\leq\log3.
\tag{13}
$$

The environmental fluctuations remain bounded away from their stationary center.

### Corrected log odds

On the synchronized subsystem, the first two log-odds equations are

$$
\begin{aligned}
\dot a_x&=z^2+z-\frac1{64}-y,\\
\dot a_y&=z^2-z-\frac1{64}-x.
\end{aligned}
$$

Their linear terms have opposite signs. Accordingly, define

$$
X=a_x+\frac{a_q}{2}+zw,
\qquad
Y=a_y-\frac{a_q}{2}+zw.
\tag{14}
$$

The corrections are uniformly bounded by (13). Moreover,

$$
\dot a_q=-2z,
\qquad
\frac{d}{dt}(zw)=\frac{w^2-z^2}{2}.
$$

Substitution yields the decisive identities

$$
\boxed{
\begin{aligned}
\dot X&=\frac{z^2+w^2}{2}-\frac1{64}-y,\\
\dot Y&=\frac{z^2+w^2}{2}-\frac1{64}-x.
\end{aligned}}
\tag{15}
$$

Consequently,

$$
\dot X\geq\frac1{64}-y,
\qquad
\dot Y\geq\frac1{64}-x.
\tag{16}
$$

Both corrected log odds grow whenever the first two shares are sufficiently small.

This is the economic mechanism behind the counterexample. To see the alternation, differentiate a continuous polar angle of $(z,w)$. Its derivative is $-2((1/4-w^2)z^2+(1/4-z^2)w^2)/(z^2+w^2)\leq-3/8$. Thus the oscillator visits all four quadrants repeatedly. This interpretation is auxiliary to the formal bounds. A bounded correction removes the alternating component and exposes a common positive growth contribution. The static impossibility of simultaneous favorable incentives is entirely compatible with sustained cumulative growth.

No period calculation or limiting time-average argument is required. Equations (15) establish the relevant growth estimates at every instant.

*Declaration trace:* `LogPath`, `mix_solves`, `oscillator_derivs`, `energy`, `energy_deriv`, `bounds_of_energy`, `oscillator_bounds`, `correctedX`, `correctedY`, `corrected_derivs`.

---

## 7. Failure of uniform attraction

Set $L=-\log160$ and choose the initial log odds

$$
a(0)=(L,L,\log3,0,\log3).
$$

At time zero,

$$
X(0)=Y(0)=L,
\qquad
x(0)=y(0)=\frac1{161}.
$$

Consider the region $X,Y\leq L+1/16$. Equations (13)–(14) imply, for either first-player log odds,

$$
e^{a_i}
\leq
\frac1{160}e^{1/8}\sqrt3
\leq\frac1{70}.
$$

Here $e^{1/8}\leq8/7$ and $\sqrt3\leq2$. Since $\sigma(a)\leq e^a$, both shares are at most $1/70$. Equation (16) now gives

$$
\dot X,\dot Y
\geq\frac1{64}-\frac1{70}
>\frac1{1024}.
$$

The region is preserved backward along the chosen trajectory. Indeed, if either corrected coordinate had reached the upper boundary at an earlier time, take the last such time before zero. Both coordinates satisfy the derivative lower bound between that time and zero, contradicting their strictly smaller terminal values.

Integrating backward therefore gives

$$
X(t),Y(t)\leq L+\frac{t}{1024}
\qquad(t\leq0).
\tag{17}
$$

The corrections are bounded, so $x(t),y(t)\to0$ as $t\to-\infty$.

Let $U$ be any open neighborhood of $C$. Compactness of the cube implies that $U$ contains a strip $x<\delta$ within the cube for some $\delta>0$. Otherwise its compact complement would attain a minimum $x$-coordinate of zero and thus intersect $C$.

Given any proposed waiting time $T$, choose $s\leq-T$ sufficiently negative that $P(s)\in U$. The shifted solution

$$
Q(t)=P(t+s)
$$

starts in $U$, yet at time $-s\geq T$,

$$
d_\infty(Q(-s),C)=\frac1{161}.
$$

Taking $\varepsilon=1/161$ contradicts uniform attraction. Since $C$ is invariant, this establishes the requested negative answer.

*Declaration trace:* `seed`, `small_shares`, `backward_box`, `backward_growth`, `early_small`, `neighborhood_strip`, `Solution.shift`, `late_escape`, `excludes_uniform`, `uniform_failure`, `exact_content_not_attractor`, `uniform_counterexample`.

---

## 8. A stronger result through a balanced trajectory

The preceding construction permits the initial condition to depend on the proposed waiting time. A stronger argument produces, in each neighborhood, one initial condition whose trajectory eventually stays away forever.

Define the corrected mean and imbalance

$$
W=\frac{X+Y}{2}
=\frac{a_x+a_y}{2}+zw,
$$

$$
R=X-Y=a_x-a_y+a_q.
$$

From (15),

$$
\dot W=
\frac{z^2+w^2}{2}-\frac1{64}
-\frac{x+y}{2},
\qquad
\dot R=x-y.
\tag{18}
$$

Write $K=\log3$. If $R>K$, then $a_x>a_y$ because $|a_q|\leq K$. Hence $x>y$ and $\dot R>0$. Once above $K$, the imbalance cannot return. Symmetrically, once below $-K$, it remains below.

### Selecting a trajectory

Vary the initial log odds continuously through

$$
a(0;\ell)=(L+\ell,L-\ell,\log3,0,\log3),
\qquad \ell\in[-K,K].
$$

Every trial has $W(0)=L$ and $R(0)=2\ell$.

Let $E_+$ consist of parameters for which $R(t)>K$ at some nonnegative time. Define $E_-$ analogously using $R(t)<-K$.

Both sets are relatively open. Each is a union over fixed times of strict threshold events, open by continuous dependence at that time. They are disjoint by the persistence property. Each is nonempty because the corresponding endpoint parameter already exceeds its threshold at time zero.

Connectedness of $[-K,K]$ prevents these two disjoint open sets from covering the interval. Some parameter therefore satisfies

$$
|R(t)|\leq K
$$

for every nonnegative time. The same bound holds at negative times because any earlier strict violation would persist until time zero.

The shooting argument selects a complete trajectory on which the two log odds stay within $2\log 3$ of each other, since $|a_x-a_y|=|R-a_q|$.

### Controlling the corrected mean

Put $m=(a_x+a_y)/2=W-zw$. The bounds on $R$ and $a_q$ imply

$$
|a_x-m|,\ |a_y-m|\leq K.
\tag{19}
$$

Whenever $W\leq L+1/16$, we have $m\leq L+1/8$, hence

$$
e^m\leq\frac1{140}.
$$

At least one log odds is at most $m$, and the other is at most $m+K$. It follows that

$$
x+y\leq\frac1{140}+\frac3{140}
=\frac1{35}.
$$

Therefore (18) gives

$$
\dot W\geq\frac1{64}-\frac1{70}
>\frac1{1024}
$$

throughout this region. The backward barrier argument and the impossibility of a forward downward crossing of $L$ imply

$$
\begin{aligned}
W(t)&\leq L+t/1024 &&(t\leq0),\\
W(t)&\geq L &&(t\geq0).
\end{aligned}
\tag{20}
$$

Equations (19)–(20) imply that both shares converge to zero backward in time. Forward in time, each log odds satisfies

$$
a_i\geq L-\frac1{16}-K,
\qquad i\in\{x,y\}.
$$

Consequently,

$$
e^{a_i}
\geq\frac{e^{-1/16}}{480}
\geq\frac{15/16}{480}
=\frac1{512}.
$$

Converting odds to shares yields

$$
\boxed{\min\{x(t),y(t)\}\geq\frac1{513}
\qquad(t\geq0).}
\tag{21}
$$

We have constructed a complete interior orbit approaching $C$ backward and remaining uniformly separated from it forward.

For every neighborhood $U\supseteq C$, shift this orbit to begin at a sufficiently early point in $U$. The resulting trajectory eventually remains at distance at least $1/513$ from $C$. Even a waiting time tailored to that particular initial condition cannot establish convergence.

*Declaration trace:* `meanCorrected`, `imbalance`, `mean_imbalance_derivs`, `q_window`, `imbalance_persists`, `trial_continuity`, `open_threshold_hit`, `shooting_path`, `balanced_offsets`, `balanced_small`, `balanced_far`, `balanced_barriers`, `balanced_early`, `two_sided_orbit`, `persistent_escape`, `pointwise_failure`.

---

## 9. Conclusion, attribution and limitations

The construction establishes all the substantive claims assembled in `resolution`.

| Property of the constructed game | Principal declaration |
|---|---|
| Unique sink equilibrium | `sink_is_sink`, `sink_unique` |
| Complete, unique replicator flow | `replicator_wellposed` |
| Exact invariant content | `mem_content_iff`, `content_invariant` |
| Absence of pure and mixed local sources | `no_local_source` |
| Failure of uniform attraction | `uniform_failure` |
| Failure of pointwise attraction | `pointwise_failure` |
| Persistent interior escape from every neighborhood | `persistent_escape` |

The conjecture is universal over finite games and their sink equilibria. A single five-player binary-action example therefore suffices to refute it.

The principal economic lesson is that **the absence of a local source does not preclude dynamic escape**. The local-source test examines simultaneous payoff minimization at one mixed profile. The replicator accumulates relative-payoff advantages over an evolving sequence of profiles. Endogenous fluctuations can permit both threatened populations to grow cumulatively despite the impossibility of the simultaneous comparisons required by a local source.

The result concerns the exact content of a response-graph sink under continuous-time multipopulation replicator dynamics and the stated product-face definition of local sources. It makes no claim about minimal player counts, genericity, robustness to payoff perturbations, alternative learning dynamics, or whether some larger invariant set attracts nearby trajectories.

## Relation to earlier results

[Biggar and Papadimitriou, §4, Algorithmic problems, item 1](https://arxiv.org/pdf/2502.07975v2#page=14) ask about the converse of their local-source obstruction. We use [Definition 2.1 and the question on p. 12](https://arxiv.org/pdf/2502.07975v4#page=12). The question concerns attraction of the exact content. The abstract discusses the broader correspondence between attractors and sinks, which is a distinct property.

[Abbadi, Laraki and Mertikopoulos, Proposition 2 and Remark 4](https://arxiv.org/pdf/2608.13810v1#page=11) give an unstable example without a pure local source. Their [Remark G.2](https://arxiv.org/pdf/2608.13810v1#page=42) identifies a mixed local source in that example. Here the five-player game excludes both pure and mixed sources on every extending product face. Its escaping trajectory rules out even pointwise attraction from a neighborhood. The two-player question remains outside this result.

## Verification

Harbor compiled the archived source offline with Lean 4.36.0. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. The development defines `FE212.HasDerivAt` directly through a difference quotient and proves existence and uniqueness of the trajectories used here. Human review and independent Comparator replay remain pending. No priority claim is made.
