# FE-221 · Alternation in stable two-player learning cycles

**Previous solution · 15 December 2026 · [sparklesviii23/solved-conjectures · Result 203 · A stable seven-profile cycle with two consecutive row switches](https://github.com/sparklesviii23/solved-conjectures/tree/d97ecc35500686c01905ff4f6ac71636b0ddc27c/results/game-theory/biggar-papadimitriou-2026-section-5-alternation)**

The earlier 4×3 game has a stable seven-profile cycle with two consecutive row switches. It already disproves the conjecture. The earlier proof also covers replicator dynamics.

## 1. Question and result

Consider two players learning through continuous-time best responses to accumulated payoffs. Each player maintains a score for every available action and chooses an action with maximal score. As play evolves, changes in the ranking of scores induce switches between pure action profiles.

A natural conjecture is that a stable recurring sequence of distinct profiles must alternate between switches by the two players. The intuition is that one player's change of action modifies the incentives of the other player, potentially inducing that player to switch next.

**The conjecture is false.** There exists a $3\times3$ game with a stable six-profile cycle

$$
\boxed{AZ\longrightarrow AX\longrightarrow BX
\longrightarrow CX\longrightarrow CY
\longrightarrow AY\longrightarrow AZ.}
$$

The row player switches twice consecutively while the column player continues playing $X$. The column player also switches twice consecutively when the cycle is read across its boundary.

The central economic observation is that accumulated scores can generate several successive changes of leader under a single, unchanged opponent action. Different actions begin with different score advantages and accumulate additional payoffs at different rates. An intermediate action can therefore become optimal temporarily before being overtaken by another action.

The substantive difficulty is establishing that this behavior persists and is stable. The proof constructs an open set of initial conditions, derives an exact return map for the score differences, and establishes convergence at every fractional position within each phase of the cycle. Together, the limiting directions form a closed, nonconstant curve that is the common normalized omega-limit set of all solutions in the open set.

## 2. Economic environment and solution concept

Let $R$ and $S$ be finite, nonempty action sets for the row and column players. Write their payoff functions as

$$
U,V:R\times S\longrightarrow\mathbb R.
$$

The state of the learning process is a pair of accumulated score vectors

$$
W(t)=\bigl(W^1(t),W^2(t)\bigr)
\in\mathbb R^R\times\mathbb R^S.
$$

The maximizing actions of player $i$ at time $t$ form the set

$$
B_i(t)=\arg\max_a W^i_a(t).
$$

### Integral best-response dynamics

A solution from an initial score vector $w$ is a trajectory $W$ satisfying $W(0)=w$, continuous on every bounded nonnegative time interval, and admitting locally integrable score velocities $D^1,D^2$ with the following properties.

For almost every $t\geq0$, there exist probability distributions $\alpha(t)$ and $\beta(t)$ supported on $B_1(t)$ and $B_2(t)$, respectively, such that

$$
\begin{aligned}
D^1_i(t)&=\sum_{j\in S}\beta_j(t)U(i,j),\\
D^2_j(t)&=\sum_{i\in R}\alpha_i(t)V(i,j).
\end{aligned}
$$

For every $b\geq0$, the scores satisfy

$$
\begin{aligned}
W^1_i(b)&=w^1_i+\int_0^b D^1_i(t)\,dt,\\
W^2_j(b)&=w^2_j+\int_0^b D^2_j(t)\,dt.
\end{aligned}
$$

Equivalently, the scores are locally absolutely continuous on nonnegative time intervals and satisfy the corresponding differential inclusion almost everywhere.

Each player accumulates the hypothetical payoff of every available action against the opponent's current play. In particular, a single opponent distribution determines the velocities of all of a player's scores.

When the maximizing profile is uniquely $(i,j)$, the prescribed velocity is the constant vector

$$
F(i,j)=
\left((U(a,j))_{a\in R},(V(i,b))_{b\in S}\right).
$$

Consequently, if $(i,j)$ is uniquely maximizing throughout the open interval $(t,t+\tau)$, integration gives

$$
W(t+\tau)=W(t)+\tau F(i,j).
$$

Thus trajectories with unique maximizing profiles between locally finite switching times are piecewise affine. Isolation of changes in the maximizing sets alone would be insufficient, because persistent ties can permit time-varying maximizing mixtures.

### Cycles and alternation

Let $\gamma:\mathbb N\to R\times S$ be a periodic sequence of pure profiles with period $K\geq2$.

It is a cycle in the formulation considered here if its first $K$ profiles are pairwise distinct and consecutive profiles differ in exactly one player's action, including the transition from $\gamma(K-1)$ to $\gamma(K)=\gamma(0)$.

Write $i_n$ for the player who changes action between $\gamma(n)$ and $\gamma(n+1)$.

The cycle alternates if

$$
i_n\neq i_{n+1}
\qquad\text{for every }n\pmod K.
$$

In particular, the definition compares the final switch of one period with the first switch of the next.

A trajectory follows $\gamma$ if there exist switching times

$$
0=T_0<T_1<T_2<\cdots,\qquad T_n\to\infty,
$$

such that $\gamma(n)$ uniquely maximizes both players' scores throughout each open interval $(T_n,T_{n+1})$.

The definition leaves the maximizing selections at individual switching times unrestricted.

### Persistence and stability

For a game $g=(U,V)$, a sequence $\gamma$, and a set $\mathcal U$ of initial scores, persistence on $\mathcal U$ requires

$$
\begin{aligned}
\forall w\in\mathcal U,\quad&
\bigl(\exists W,\ \operatorname{Solution}(g,w,W)\bigr)\\
&{}\land
\bigl(\forall W,\ \operatorname{Solution}(g,w,W)
\Rightarrow\operatorname{Follows}(\gamma,W)\bigr).
\end{aligned}
$$

The sequence is **persistent** if this condition holds on some nonempty open set

$$
\mathcal U\subseteq\mathbb R^R\times\mathbb R^S
$$

in the full score space.

To define stability, write

$$
D_N(w)=
\begin{cases}
w/\|w\|,&w\neq0,\\
0,&w=0.
\end{cases}
$$

This agrees with Lean's definition $\|w\|^{-1}w$, under its convention that $0^{-1}=0$. The standard product and function norms used in the supplied formalization give the maximum norm

$$
\|w\|=
\max\left\{
\max_{i\in R}|w^1_i|,
\max_{j\in S}|w^2_j|
\right\}.
$$

Define the normalized omega-limit set by

$$
\omega_N(W)=
\left\{
z\ \middle|\
\begin{array}{l}
\text{there exist }t_m\to\infty\text{ such that}\\[2pt]
D_N(W(t_m))\to z
\end{array}
\right\}.
$$

The sequence is **stable** if there exists a nonempty open set $\mathcal U$ on which it is persistent and a single set $\Omega$ such that

$$
\forall w\in\mathcal U,\quad
\forall W,\quad
\operatorname{Solution}(g,w,W)
\Rightarrow
\omega_N(W)=\Omega.
$$

Both persistence and stability quantify over every solution from each initial score in the witnessing open set. Existence is required separately, preventing these universal conditions from holding vacuously.

The formal definition of stability does not independently require that trajectories avoid zero or that the common limit set contain more than one point. The construction below establishes both properties. It also establishes uniqueness of the forward score trajectory for every initial condition in the exhibited open set.

## 3. The game and the failure of alternation

Consider the following bimatrix game. The first entry of each pair is the row player's payoff.

| | $X$ | $Y$ | $Z$ |
|---|---:|---:|---:|
| $A$ | $(-2,2)$ | $(1,0)$ | $(9/2,1)$ |
| $B$ | $(-1,-1)$ | $(1/3,0)$ | $(11/3,-7/6)$ |
| $C$ | $(0,-1)$ | $(0,0)$ | $(0,-1/3)$ |

The proposed cycle has the following switches.

| Transition | Switching player |
|---|---|
| $AZ\to AX$ | Column |
| $AX\to BX$ | Row |
| $BX\to CX$ | Row |
| $CX\to CY$ | Column |
| $CY\to AY$ | Row |
| $AY\to AZ$ | Column |

All six profiles are distinct. Exactly one player changes action at each transition.

The two consecutive row switches demonstrate an internal failure of alternation. Moreover, the last switch $AY\to AZ$ and the first switch $AZ\to AX$ are both column switches. Hence alternation also fails under the explicitly cyclic comparison.

The mechanism behind the internal failure is visible in the first column of the payoff matrix. Against $X$, the row player's score velocities are

$$
(-2,-1,0).
$$

Suppose $A$ initially has the largest score, $B$ the second largest, and $C$ the smallest. The initial advantages can be such that $B$ overtakes $A$ before $C$ overtakes $B$. The column player need not change action during either crossing.

It remains to show that these crossings form part of a stable recurring process.

## 4. Reducing the dynamics to score differences

The payoff of $C$ is zero against every column action. Likewise, the payoff of $Y$ is zero against every row action. Therefore

$$
W^1_C(t)=c,\qquad W^2_Y(t)=y
$$

remain constant, where $c$ and $y$ are arbitrary initial baseline scores.

Introduce the four differences

$$
a=W^1_A-c,\qquad b=W^1_B-c,\qquad
x=W^2_X-y,\qquad z=W^2_Z-y.
$$

The full score vector is recovered through the map

$$
P_{c,y}(a,b,x,z)
=
\bigl((c+a,c+b,c),(y+x,y,y+z)\bigr).
$$

The maximizing actions are determined by comparing $(a,b,0)$ and $(x,0,z)$.

### Choosing a return section

We study the section at which the column player switches from $Z$ to $X$. On this section,

$$
x=z>0,
$$

with $A$ strictly leading for the row player.

The recurring sequence begins with $AZ$, whereas a complete circuit of the return map begins with $AX$. The intended schedule is therefore

$$
\underbrace{AZ}_{\text{initial interval}}
\longrightarrow
\underbrace{AX\to BX\to CX\to CY\to AY\to AZ}
_{\text{first complete circuit}}
\longrightarrow AX\to\cdots.
$$

The initial $AZ$ interval can begin partway through that phase. Its duration need not equal the duration of the $AZ$ phase at the end of a complete circuit.

### Deriving the section coordinates

Begin with observable section differences $(a,b,x,x)$. Assume provisionally that the first three phases are $AX,BX,CX$. Their candidate durations can be derived directly from the score crossings.

During $AX$, action $A$'s advantage over $B$ decreases at unit speed. The candidate time until they tie is

$$
p=a-b.
$$

At this crossing, the common score difference of $A$ and $B$ relative to $C$ is

$$
b-p=2b-a.
$$

During $BX$, action $B$'s advantage over $C$ decreases at unit speed. Hence the candidate duration of $BX$ is

$$
q=2b-a.
$$

Meanwhile, the column player's $X$-score difference increases at rate $2$ during $AX$ and decreases at rate $1$ during $BX$. It therefore equals

$$
x+2p-q
$$

when the row player reaches $C$.

During $CX$, this difference continues decreasing at unit speed. The candidate duration until $X$ ties with $Y$ is consequently

$$
r=x+2p-q.
$$

These crossing times suggest introducing

$$
v=x,\qquad
h=\frac a2,\qquad
k=2(r-p)=2(x+2a-3b).
$$

As the complete calculation will show, $h$ and $k$ are also the durations of the final two phases, $AY$ and $AZ$.

The following three coordinates put the return map into a convenient averaging form.

$$
\begin{aligned}
d
&=\left(v,\frac{k}{2},\frac{h-v}{2}\right)\\
&=\left(x,\ x+2a-3b,\ \frac a4-\frac x2\right).
\end{aligned}
$$

Write this coordinate transformation as

$$
D(a,b,x)=
\left(x,\ x+2a-3b,\ \frac a4-\frac x2\right).
$$

Conversely, given $d=(d_1,d_2,d_3)\in\mathbb R^3$, define

$$
v=d_1,\qquad k=2d_2,\qquad h=d_1+2d_3.
$$

The candidate durations can now be written as

$$
\begin{aligned}
p&=\frac{2h-v+k/2}{3},&
q&=\frac{2h+2v-k}{3},\\
r&=p+\frac{k}{2},&
s&=2h+k.
\end{aligned}
$$

The initial section point has differences

$$
(a,b,x,z)=(2h,p+q,v,v).
$$

Direct substitution verifies the inverse relationships

$$
2h(D(a,b,x))=a,
$$

$$
p(D(a,b,x))+q(D(a,b,x))=b,
$$

and

$$
v(D(a,b,x))=x.
$$

The useful admissibility condition is

$$
\boxed{0<v<k<h.}
\tag{1}
$$

Under (1), all six quantities $p,q,r,s,h,k$ are strictly positive. We next verify that they are precisely the durations of the six successive phases beginning with $AX$.

## 5. Exact construction of one circuit

The payoff matrix gives the following velocities for the four score differences.

| Profile | $\dot a$ | $\dot b$ | $\dot x$ | $\dot z$ | Duration |
|---|---:|---:|---:|---:|---:|
| $AX$ | $-2$ | $-1$ | $2$ | $1$ | $p$ |
| $BX$ | $-2$ | $-1$ | $-1$ | $-7/6$ | $q$ |
| $CX$ | $-2$ | $-1$ | $-1$ | $-1/3$ | $r$ |
| $CY$ | $1$ | $1/3$ | $-1$ | $-1/3$ | $s$ |
| $AY$ | $1$ | $1/3$ | $2$ | $1$ | $h$ |
| $AZ$ | $9/2$ | $11/3$ | $2$ | $1$ | $k$ |

Let $N_j(d)$ denote the $j$-th vertex in difference coordinates. Its corresponding full score vector is

$$
\widehat N_j(c,y,d)=P_{c,y}(N_j(d)).
$$

Integrating the constant velocities in the table produces seven successive vertices.

| Vertex | $a$ | $b$ | $x$ | $z$ |
|---|---:|---:|---:|---:|
| $N_0$ | $2h$ | $p+q$ | $v$ | $v$ |
| $N_1$ | $q$ | $q$ | $v+2p$ | $v+p$ |
| $N_2$ | $-q$ | $0$ | $r$ | $v+p-7q/6$ |
| $N_3$ | $-s$ | $-r$ | $0$ | $(k-h)/3$ |
| $N_4$ | $0$ | $(v-k)/3$ | $-s$ | $-h$ |
| $N_5$ | $h$ | $(v-k+h)/3$ | $-k$ | $0$ |
| $N_6$ | $h+9k/2$ | $(v+h+10k)/3$ | $k$ | $k$ |

For example, during $AX$, the difference between the scores of $A$ and $B$ initially equals

$$
2h-(p+q)=p,
$$

using $2h=2p+q$. That difference decreases at unit speed. Thus $A$ and $B$ tie precisely after $p$ units of time, when both have score difference $q>0$ relative to $C$.

During the subsequent $BX$ phase, $B$'s advantage over $C$ decreases from $q$ to zero. Meanwhile, $A$'s disadvantage relative to $B$ increases.

During $CX$, the $X$-score difference decreases from $r$ to zero. The row player's $A$-score difference simultaneously decreases from $-q$ to

$$
-q-2r=-s.
$$

Once the column player moves to $Y$, the $A$-score difference increases at unit speed. The duration required for $A$ to catch $C$ is therefore $s$.

At the resulting vertex $N_4$, the $Z$-score difference is $-h$. It increases at unit speed during $AY$, giving a duration of $h$ until $Z$ catches $Y$. Finally, at $N_5$, the advantage of $Z$ over $X$ equals $k$. During $AZ$, that advantage decreases at unit speed, returning the trajectory to the section after $k$ units of time.

The endpoint calculations use the identities

$$
\begin{aligned}
2h&=2p+q,\\
v+2p-q&=r,\\
q+2r&=s,\\
v+p-\frac{7q}{6}-\frac r3&=\frac{k-h}{3},\\
-r+\frac s3&=\frac{v-k}{3},\\
\frac{k-h}{3}-\frac s3&=-h.
\end{aligned}
$$

Each follows directly from the definitions.

### Verification of the maximizing profiles

Endpoint calculations alone would leave open the possibility of an earlier, unintended switch. Affine score differences exclude this possibility.

Under (1), the maximizing sets at the vertices are exactly as follows.

| Vertex | Row maximizers | Column maximizers |
|---|---|---|
| $N_0$ | $A$ | $X,Z$ |
| $N_1$ | $A,B$ | $X$ |
| $N_2$ | $B,C$ | $X$ |
| $N_3$ | $C$ | $X,Y$ |
| $N_4$ | $A,C$ | $Y$ |
| $N_5$ | $A$ | $Y,Z$ |
| $N_6$ | $A$ | $X,Z$ |

These assertions follow from the vertex table. For instance, at $N_2$, the advantage of $X$ over $Z$ is

$$
r-\left(v+p-\frac{7q}{6}\right)
=p+\frac q6>0.
$$

At $N_3$, the strict inequality $k<h$ gives

$$
z=\frac{k-h}{3}<0,
$$

so $Z$ is excluded from the tie between $X$ and $Y$.

At $N_4$, the strict inequality $v<k$ gives

$$
b=\frac{v-k}{3}<0,
$$

so $B$ is excluded from the tie between $A$ and $C$.

At $N_5$, the advantage of $A$ over $B$ is

$$
h-\frac{v-k+h}{3}
=\frac{2h+k-v}{3}>0.
$$

During the final $AZ$ phase, $A$'s advantage over both other row actions increases, giving the asserted strict row maximum at $N_6$.

For each segment, both prescribed actions maximize at both endpoints. Against every competing action, the prescribed action's score advantage is nonnegative at both endpoints and strictly positive at least at one endpoint. Because every such advantage is affine in elapsed time, it is strictly positive throughout the open segment.

Thus every phase has precisely the asserted unique maximizing profile for its entire positive duration. Furthermore, at the beginning of each segment, at least one player has a strict maximizing action. This last property will be essential for uniqueness through ties.

## 6. The return map and the open entrance set

At $N_6$, the trajectory returns to the section $x=z>0$. Applying the coordinate map $D$ gives

$$
\begin{aligned}
d'
&=D\left(h+\frac{9k}{2},
\frac{v+h+10k}{3},k\right)\\
&=\left(k,\ h-v,\ \frac h4+\frac{5k}{8}\right)\\
&=2M(d),
\end{aligned}
$$

where

$$
\boxed{
M(d_1,d_2,d_3)=
\left(d_2,d_3,\frac{d_1+5d_2+2d_3}{8}\right).
}
\tag{2}
$$

In full score coordinates, the same calculation establishes

$$
\widehat N_6(c,y,d)=\widehat N_0(c,y,2M(d)).
$$

The doubling factor governs growth in the scale of score differences. The linear averaging operator $M$ governs their relative configuration. Both baseline scores remain unchanged.

### An invariant set of section coordinates

Consider the open box

$$
\mathcal B=
\left(\frac56,\frac76\right)^3.
$$

Every $d\in\mathcal B$ satisfies (1). Indeed,

$$
0<v<\frac76<\frac53<k
$$

and

$$
k<\frac73<\frac52<h.
$$

Furthermore, $M$ preserves $\mathcal B$. Its first two coordinates are existing coordinates, and its third is a convex combination with positive weights summing to one.

After $n$ complete circuits, counting the first circuit as circuit $0$, the section coordinates are therefore

$$
\boxed{d_n=2^nM^nd_0.}
\tag{3}
$$

Admissibility is preserved by positive scaling. Since $M^nd_0\in\mathcal B$ whenever $d_0\in\mathcal B$, every successive circuit satisfies the same strict maximizing conditions.

### A full-dimensional entrance set

The section itself lies in a hyperplane and cannot establish persistence in the full score space. To obtain the required open set, begin strictly inside an $AZ$ phase.

Given initial differences $(a,b,x,z)$, impose

$$
a>b,\qquad a>0,\qquad 0<x<z.
$$

Let

$$
\delta=z-x>0.
$$

During $AZ$, the score of $X$ increases one unit per unit time faster than that of $Z$. Consequently, the two scores first coincide after time $\delta$.

Throughout this initial interval, $Z$ remains strictly ahead of $Y$. The action $A$ remains strictly optimal because its advantage over $B$ increases at rate $5/6$, while its advantage over $C$ increases at rate $9/2$.

The resulting section coordinates are

$$
d_0=
D\left(
a+\frac92\delta,\,
b+\frac{11}{3}\delta,\,
z+\delta
\right).
$$

Define the entrance set

$$
\boxed{
\mathcal U=
\left\{
w\in\mathbb R^6\ \middle|\
a>b,\ a>0,\ 0<x<z,\ d_0\in\mathcal B
\right\},
}
$$

where the differences and $d_0$ are calculated from $w$.

All these conditions are strict inequalities involving continuous functions of the six original scores. Hence $\mathcal U$ is open in $\mathbb R^6$. Neither baseline $c$ nor baseline $y$ is fixed.

For nonemptiness, take

$$
W^1(0)=\left(\frac{39}{8},\frac{37}{12},0\right),
\qquad
W^2(0)=\left(\frac12,0,\frac34\right).
$$

Here $\delta=1/4$, and the first section point has differences

$$
(a,b,x,z)=(6,4,1,1).
$$

Its section coordinates are

$$
d_0=(1,1,1)\in\mathcal B.
$$

For this particular initial condition, the six complete phase durations are

$$
(p,q,r,s,h,k)=(2,2,3,8,3,2).
$$

One complete circuit takes 20 units of time. Since

$$
M(1,1,1)=(1,1,1),
$$

the next circuit takes 40 units of time, followed by 80, and so forth. The initial partial $AZ$ interval of length $1/4$ precedes these complete circuits.

### Divergence of switching times

More generally, every phase duration exceeds one throughout $\mathcal B$. For the first two durations, substitution gives

$$
p=\frac{d_1+d_2+4d_3}{3}>\frac53
$$

and

$$
q=\frac{4d_1-2d_2+4d_3}{3}>\frac{13}{9}.
$$

The remaining bounds follow from

$$
r=p+\frac{k}{2},\qquad
s=2h+k,\qquad
h>\frac52,\qquad
k>\frac53.
$$

Each duration is homogeneous of degree one in $d$. Equation (3) therefore implies that every phase of circuit $n$ lasts more than $2^n$.

Starting with the initial duration $\delta$, form the switching times by cumulatively adding the successive phase durations. All durations are strictly positive, and the preceding lower bound implies

$$
T_n\longrightarrow\infty.
$$

In particular, every bounded time interval contains only finitely many switches.

We have now constructed an infinite schedule of compatible affine segments for every initial condition in the nonempty open set $\mathcal U$.

## 7. Existence and uniqueness through ties

A remaining issue concerns the differential inclusion at switching times. Constructing one affine trajectory does not by itself exclude another solution that remains on a tie or leaves along a different branch.

### Existence

Join the prescribed affine segments, beginning with the initial $AZ$ interval and continuing through the successive complete circuits.

Adjacent formulas agree at their common endpoint. Within a circuit, this follows from the vertex calculations. Between successive circuits, it follows from

$$
\widehat N_6(c,y,d_n)=\widehat N_0(c,y,d_{n+1}).
$$

The resulting path is continuous. On each open phase interval, the maximizing profile is unique, so the velocity is exactly the prescribed payoff vector.

Every bounded time horizon contains only finitely many switches. Consequently, the velocity is integrable on that horizon, and joining the integral identities for its successive affine segments gives the required integral payoff equations.

Maximizing choices at individual switching times have no effect on these integrals. We therefore obtain a solution from every $w\in\mathcal U$.

### Local uniqueness at a crossing

Consider any solution agreeing with the constructed path at the beginning of a segment.

At each initial vertex, at least one player has a strict maximizing action. Suppose this is the row player, whose prescribed action is $i$. Continuity and finiteness of the action set ensure that $i$ remains uniquely maximizing for some positive interval to the right.

Throughout that interval, the column player's entire score velocity is forced by the row player's action. In particular, for every column action $b$,

$$
D^2_b(t)=V(i,b)
$$

almost everywhere on the interval.

Integration therefore makes the column player's scores coincide with the proposed affine formula. The verified interior inequalities imply that the prescribed column action $j$ immediately becomes strictly maximizing.

This, in turn, forces

$$
D^1_a(t)=U(a,j)
$$

for every row action $a$, almost everywhere on the same interval. Integration establishes agreement of the row scores as well.

The symmetric argument applies when the column player initially has a strict leader.

The same continuation argument works at any interior point of a segment where the two paths agree, because both prescribed actions are then strict maximizers.

### Agreement over complete segments

Fix a segment $[T_n,T_{n+1}]$ and suppose the two paths agree at $T_n$. Let $t\in[T_n,T_{n+1}]$ be arbitrary.

The set of agreement times

$$
E=
\left\{
s\in[T_n,t]\mid W(s)=W_{\mathrm{aff}}(s)
\right\}
$$

is nonempty and closed, where $W_{\mathrm{aff}}$ denotes the prescribed affine segment. Compactness gives a largest element $s^\ast\in E$.

If $s^\ast<t$, the local continuation argument produces a later agreement time no greater than $t$, contradicting maximality.

Hence $s^\ast=t$. Since the target time was arbitrary, the two paths agree throughout the complete segment.

Induction over segments now establishes agreement for every nonnegative time.

Thus every initial condition in $\mathcal U$ admits a unique forward score trajectory, and every solution follows the prescribed cycle. The uniqueness statement concerns nonnegative times because the supplied solution definition imposes no conditions on negative times.

Pure maximizing play occurs almost everywhere. Allowing arbitrary mixtures supported on tied maximizing actions creates no additional forward score trajectories in the basin.

This proves persistence with the universal quantification over solutions required in Section 2.

## 8. Convergence of the rescaled return map

Define the weighted mean

$$
\mu(d)=\frac{d_1+6d_2+8d_3}{15}.
$$

Substituting (2) verifies

$$
\mu(Md)=\mu(d).
$$

We claim that

$$
\boxed{M^nd\longrightarrow\mu(d)(1,1,1).}
\tag{4}
$$

To establish this directly, write

$$
\mathbf1=(1,1,1)^{\mathsf T},
\qquad
\pi=\frac1{15}(1,6,8).
$$

Regarding $d$ as a column vector, we have $\mu(d)=\pi d$.

The matrix of $M$ is row-stochastic,

$$
M=
\begin{pmatrix}
0&1&0\\
0&0&1\\
1/8&5/8&1/4
\end{pmatrix},
$$

and its third power is

$$
M^3=
\begin{pmatrix}
1/8&5/8&1/4\\
1/32&9/32&22/32\\
11/128&59/128&58/128
\end{pmatrix}.
$$

Each entry of $M^3$ is at least one quarter of the corresponding entry of $\pi$. Therefore

$$
M^3=\frac14\mathbf1\pi+\frac34 Q
$$

for some row-stochastic matrix $Q$. Indeed,

$$
Q=\frac43\left(M^3-\frac14\mathbf1\pi\right)
$$

has nonnegative entries and each of its rows sums to one.

Let

$$
e=d-\mu(d)\mathbf1.
$$

Since $\pi e=0$,

$$
M^3e=\frac34Qe.
$$

Every row-stochastic matrix is nonexpansive in the maximum norm, because each output coordinate is a convex combination of the input coordinates. Hence

$$
\|M^3e\|_\infty
=\frac34\|Qe\|_\infty
\leq\frac34\|e\|_\infty.
$$

The weighted mean is invariant, and individual applications of $M$ cannot increase the maximum absolute deviation. Iterating the estimate yields

$$
\|M^nd-\mu(d)\mathbf1\|_\infty
\leq
\left(\frac34\right)^{\lfloor n/3\rfloor}
\|d-\mu(d)\mathbf1\|_\infty.
$$

This proves (4).

For every entrance coordinate $d_0\in\mathcal B$,

$$
\mu(d_0)>0.
$$

Combining (3) and (4), we obtain

$$
2^{-n}d_n\longrightarrow\mu(d_0)\mathbf1.
$$

Initial conditions therefore retain a positive asymptotic scale factor, while their rescaled section configurations converge to the same positive ray.

Economically, the initial score advantages influence the eventual scale of the circuits. Their relative configuration becomes independent of those initial advantages after normalization.

## 9. Stability throughout continuous time

Section convergence is insufficient by itself. The normalized omega-limit set includes limits attained between switches, and the durations of those intermediate phases grow without bound.

### An exact representation of every phase

Index the phases of a complete circuit by $j\in\{0,\ldots,5\}$, writing

$$
(P_0,P_1,P_2,P_3,P_4,P_5)
=(AX,BX,CX,CY,AY,AZ)
$$

and

$$
(\ell_0,\ell_1,\ell_2,\ell_3,\ell_4,\ell_5)
=(p,q,r,s,h,k).
$$

For $u\in[0,1]$, define

$$
L_j(c,y,d,u)
=
\widehat N_j(c,y,d)+u\ell_j(d)F(P_j).
$$

This is the full six-dimensional score vector obtained by starting at the restored vertex $\widehat N_j(c,y,d)$ and traversing fraction $u$ of phase $j$.

For each fixed $j$, this function is continuous in all its arguments and satisfies

$$
L_j(\lambda c,\lambda y,\lambda d,u)
=\lambda L_j(c,y,d,u)
$$

for every positive $\lambda$.

Let $t_{n,j}(u)$ denote the time at fraction $u$ of phase $j$ in circuit $n$. In terms of the switching times,

$$
t_{n,j}(u)
=
T_{6n+j+1}+u\ell_j(d_n).
$$

The offset by one accounts for the initial partial $AZ$ interval.

For every solution from $w\in\mathcal U$, the construction and uniqueness argument give

$$
W(t_{n,j}(u))=L_j(c,y,d_n,u).
$$

Using (3) and homogeneity, we obtain the exact rescaling identity

$$
\boxed{
2^{-n}W(t_{n,j}(u))
=
L_j\left(2^{-n}c,2^{-n}y,M^nd_0,u\right).
}
\tag{5}
$$

This equality retains both arbitrary baseline scores. Their contributions vanish under rescaling.

### Convergence along arbitrary late phases

Take any sequence of circuit indices $n_m\to\infty$ and fractions $u_m\in[0,1]$ satisfying $u_m\to u$. Fix a phase index $j$.

By (4), continuity, and homogeneity,

$$
\begin{aligned}
2^{-n_m}W(t_{n_m,j}(u_m))
&\longrightarrow
L_j(0,0,\mu(d_0)\mathbf1,u)\\
&=\mu(d_0)L_j(0,0,\mathbf1,u).
\end{aligned}
\tag{6}
$$

Every limiting phase vector $L_j(0,0,\mathbf1,u)$ is nonzero. In the interior of a phase both players have strict leaders, and at an endpoint at least one player has a strict leader. A zero score vector would give every action of each player the same score.

The same reasoning excludes the zero vector from the actual trajectory at every nonnegative time, including the initial entrance interval.

The normalization map $D_N$ is continuous away from zero and invariant under positive rescaling. Since $\mu(d_0)>0$, equation (6) implies

$$
\boxed{
D_N(W(t_{n_m,j}(u_m)))
\longrightarrow
D_N(L_j(0,0,\mathbf1,u)).
}
\tag{7}
$$

In particular, at every fixed fractional position within a given phase, the normalized scores converge to a direction independent of the initial condition.

### Identification of the common omega-limit set

Define

$$
\boxed{
\Omega=
\bigcup_{j=0}^{5}
\left\{
D_N(L_j(0,0,\mathbf1,u))
\mid 0\leq u\leq1
\right\}.
}
$$

We establish both inclusions.

**Every point of $\Omega$ is attained as a limit.**

Fix $j\in\{0,\ldots,5\}$ and $u\in[0,1]$. The times $t_{n,j}(u)$ diverge as $n\to\infty$, because

$$
t_{n,j}(u)\geq T_{6n+j+1}
$$

and the switching times diverge.

Taking the constant sequence of fractions $u_m=u$ in (7) gives

$$
D_N(W(t_{n,j}(u)))
\longrightarrow
D_N(L_j(0,0,\mathbf1,u)).
$$

Therefore

$$
\Omega\subseteq\omega_N(W).
$$

**Every normalized accumulation point belongs to $\Omega$.**

Suppose $t_m\to\infty$ and

$$
D_N(W(t_m))\to z.
$$

After discarding finitely many terms, each observation time belongs to a complete circuit and can be written

$$
t_m=t_{n_m,j_m}(u_m)
$$

with

$$
n_m\to\infty,\qquad
j_m\in\{0,\ldots,5\},\qquad
u_m\in[0,1].
$$

To see that the circuit indices must diverge, fix any circuit index $N$. All sufficiently late observation times exceed the beginning of circuit $N$. They can therefore be represented in circuits whose indices are at least $N$.

The phase parameter space

$$
\{0,\ldots,5\}\times[0,1]
$$

is compact. Passing to a subsequence, the phase index is constant, say $j$, and the fractions converge to some $u\in[0,1]$.

Equation (7) then gives

$$
D_N(W(t_m))
\longrightarrow
D_N(L_j(0,0,\mathbf1,u))
$$

along that subsequence. Uniqueness of limits yields

$$
z=D_N(L_j(0,0,\mathbf1,u))\in\Omega.
$$

Thus

$$
\omega_N(W)\subseteq\Omega.
$$

Combining the two inclusions,

$$
\boxed{\omega_N(W)=\Omega}
$$

for every solution from every $w\in\mathcal U$.

### The limiting curve is closed and nonconstant

Each phase contributes a continuous arc of normalized score vectors. Successive arcs meet because their underlying affine segments share endpoints.

For the unit section coordinate $\mathbf1=(1,1,1)$, we have

$$
M\mathbf1=\mathbf1.
$$

The return identity therefore gives

$$
\widehat N_6(0,0,\mathbf1)
=
\widehat N_0(0,0,2\mathbf1)
=
2\widehat N_0(0,0,\mathbf1).
$$

Positive normalization identifies these two endpoints. The six arcs consequently form a closed curve. Their union is compact, being a finite union of continuous images of $[0,1]$.

The curve is nonconstant. At the initial vertex of the unit circuit, the $A$-score equals $6$, while at vertex $N_2$ it equals $-2$. Positive normalization preserves these opposite signs, so the corresponding directions are distinct.

The normalized scores therefore have a common nontrivial omega-limit set. In particular, they do not converge to a single point as physical time tends to infinity.

### Other normalization conventions

The preceding argument used only two properties of the normalization map when passing from (6) to (7). The map is continuous away from zero and unchanged by multiplication by positive scalars.

More generally, let $f:\mathbb R^6\to\mathbb R^6$ satisfy

$$
f(\lambda w)=f(w)
\qquad\text{for every }\lambda>0
$$

and be continuous at every nonzero $w$.

The same argument establishes that the omega-limit set of $f(W(t))$ is

$$
\bigcup_{j=0}^{5}
\left\{
f(L_j(0,0,\mathbf1,u))
\mid 0\leq u\leq1
\right\}
$$

for every solution from the basin.

In particular, this applies to Euclidean normalization. Different norms select different representatives of the same limiting positive rays, preserving the common-limit-set conclusion.

## 10. Conclusion, scope, and attribution

The constructed game admits a nonempty open set

$$
\mathcal U\subseteq\mathbb R^6
$$

from which every initial condition admits a solution and every solution follows the recurring six-profile sequence

$$
AZ\longrightarrow AX\longrightarrow BX
\longrightarrow CX\longrightarrow CY
\longrightarrow AY\longrightarrow AZ.
$$

Every such solution has the same nontrivial normalized omega-limit set $\Omega$. The cycle is therefore stable under the specified definition.

Its switching players are

$$
(\text{column},\text{row},\text{row},
\text{column},\text{row},\text{column}),
$$

which violates alternation both internally and at the cyclic boundary.

The example also establishes uniqueness of the forward score trajectory throughout its entrance basin and nonvanishing of the scores at every nonnegative time.

Formally, `FE221.stable_word` combines the persistence and common-limit-set arguments. The final declaration `resolution` specializes the proposed universal alternation statement to `FE221.Row`, `FE221.Col`, `FE221.matrix`, and `FE221.word`, obtaining a contradiction from `FE221.word_not_alternating`.

**Hence a stable cycle of distinct pure profiles in a finite two-player game need not alternate between switching players.** $\square$

### Scope and limitations

The result concerns the distinct-profile formulation supplied in FE-221 and the accumulated-payoff dynamics specified in Section 2. It establishes robustness with respect to initial scores within a nonempty open basin.

It makes no claim about minimal game size, genericity under payoff perturbations, global attraction, or convergence in physical time to a periodic score trajectory.

The interpretation of ties is potentially ambiguous in the informal question. The supplied formalization permits mixed maximizing selections in an integral differential inclusion. The construction establishes strict maximizing profiles between locally finite switching times and pure maximizing behavior almost everywhere.

Consequently, it also supplies a counterexample under the conventional pure-selection interpretation of instantaneous ties. Pure maximizing choices can be made at each switching time without changing the integrated scores, and every solution satisfying the pure-selection restriction is already covered by the uniqueness argument.

The persistence and stability quantifiers follow the supplied formal definitions. In particular, both require the prescribed behavior for every solution from every initial condition in the witnessing open set.

### Attribution and verification status

The motivating question and stability formulation are attributed in the supplied materials to Biggar and Papadimitriou, *Computing Stable Limit Cycles of Learning in Games*, Definition 1.4 and Section 5, [arXiv:2602.11315](https://arxiv.org/pdf/2602.11315#page=19).

The present exposition reconstructs the counterexample and its mathematical proof from the supplied FE-221 Lean text and review. The declaration correspondence below identifies the relevant parts of that source.

The reconstruction was conducted offline. The cited paper has not been independently checked, and the supplied Lean text has not been compiled or independently certified here. In particular, the output of `#print axioms resolution` has not been inspected, and no Comparator replay has been performed.

The mathematical argument presented above is therefore separate from certification of the formal artifact.

---

## Appendix A. Correspondence with the supplied Lean declarations

Except for the final theorem `resolution`, the declarations below belong to namespace `FE221`.

| Manuscript section | Relevant Lean declarations |
|---|---|
| **2. Game and score primitives** | `Game`, `Scores`, `Leads`, `Winners`, `velocity`, `advance`, `advance_eq` |
| **2. Integral best-response dynamics** | `BestMix`, `PayoffVector`, `IntegralStep`, `PayoffRule`, `Solution` |
| **2. Cycles and alternation** | `OneSwitch`, `Cycle`, `Alternates`, `Follows` |
| **2. Persistence and stability** | `PersistentOn`, `Persistent`, `Stable`, `Stable.persistent` |
| **2. Normalization** | `omegaTrace`, `direction`, `normalizedOmega` |
| **3. Counterexample** | `Row`, `Col`, `matrix`, `phase`, `word`, `word_cycle`, `two_row_switches`, `word_not_alternating` |
| **4. Section coordinates** | `pack`, `Dir`, `v`, `k`, `h`, `p`, `q`, `r`, `s`, `coords`, `recover_section` |
| **4. Admissibility** | `Admissible`, `durations_pos`, `admissible_dilate` |
| **5. Vertices and phase durations** | `switch_identities`, `node`, `span`, `span_positive`, `phase_endpoint` |
| **5. Strict maximizing conditions** | `Leg`, `phase_initial`, `phase_interior`, `phase_leg` |
| **6. Return map** | `dilate`, `mix`, `return_coords`, `node_return`, `orbit`, `orbit_zero`, `orbit_succ` |
| **6. Invariant section set** | `InBox`, `unit_inBox`, `box_admissible`, `mix_inBox`, `avg_inBox`, `orbit_admissible` |
| **6. Open entrance set** | `delay`, `entry`, `Basin`, `basin_open`, `basin_nonempty`, `entry_inBox`, `entrance_endpoint`, `entrance_leg` |
| **6. Infinite schedule** | `Schedule`, `Tracks`, `vertex`, `duration`, `switchTime`, `vertex_next`, `chain_leg`, `basin_schedule` |
| **6. Divergence of switching times** | `span_box_lower`, `span_dilate`, `duration_lower`, `switchTime_gap`, `switchTime_strict`, `switchTime_lower`, `switchTime_tendsto` |
| **7. Existence** | `Schedule.cover`, `Schedule.exists_tracks`, `Schedule.payoff_rule`, `Tracks.continuous_prefix`, `Tracks.solution` |
| **7. Forced score velocities** | `PayoffVector.forced`, `PayoffRule.forced`, `leads_open`, `leads_right`, `Solution.fixed_rows`, `Solution.fixed_cols` |
| **7. Forward uniqueness** | `Solution.extend_leg`, `Solution.on_leg`, `Solution.tracks`, `basin_exact` |
| **7. Following and pure play** | `Tracks.winners`, `Tracks.follows`, `solution_pure_ae` |
| **8. Weighted-mean invariance** | `bary`, `bary_mix`, `avg`, `bary_avg` |
| **8. Contraction and convergence** | `Near`, `box_estimate`, `near_mix`, `near_mix_three`, `avg_bound`, `avg_tendsto` |
| **9. Phase representation** | `stamp`, `slice`, `duration_circuit`, `vertex_circuit`, `word_circuit`, `stamp_bounds`, `tracks_at_stamp`, `stamp_tendsto`, `stamp_cover` |
| **9. Exact rescaling** | `node_dilate`, `slice_dilate`, `undilate_orbit`, `scaled_at_stamp` |
| **9. Nonvanishing** | `zero_has_no_leader`, `Tracks.nonzero`, `solution_nonzero`, `unit_node_ne`, `unit_slice_ne` |
| **9. Continuous-time convergence** | `continuous_slice`, `scaled_stamp_limit`, `ray_stamp_limit` |
| **9. Common omega-limit set** | `RayMap`, `direction_ray`, `curve`, `ray_omega`, `tracks_omega`, `curve_distinct` |
| **10. Final result** | `stable_word`, `word_not_alternating`, `resolution` |

### A.1. Expository derivations and formal statements

Several arguments in the exposition give additional mathematical detail beyond the literal statements of individual Lean declarations.

- The crossing-time derivation in Section 4 motivates the coordinates used by `coords` and the identities verified by `recover_section` and `switch_identities`.
- The endpoint comparison argument in Section 5 provides a geometric derivation of the strict interior maximizing conditions established directly by `phase_interior`.
- The lower bound $2^n$ for each phase duration in circuit $n$ follows from `span_box_lower`, `span_dilate`, and the definition of `orbit`. The declaration `duration_lower` records the weaker uniform bound exceeding one, which suffices for divergence.
- The stochastic-matrix decomposition in Section 8 provides an explicit proof of the contraction underlying `near_mix_three`. The displayed maximum-norm estimate applies to arbitrary section vectors. The supplied `avg_bound` specializes to vectors in `InBox` and uses an initial deviation bound of one.
- Forward uniqueness follows from `basin_exact` together with the fact that the scheduled intervals cover every nonnegative time. The solution definition leaves negative times unrestricted.
- The closed-curve description in Section 9 follows from continuity, matching endpoints, and positive-scale invariance. The declaration `curve_distinct` establishes that the normalized curve contains at least two distinct points.
- The general normalization argument is represented by `RayMap` and `ray_omega`. The declaration `tracks_omega` specializes that argument to the standard Lean normalization.

These correspondences distinguish the mathematical explanations supplied here from the precise statements of the formal declarations.
