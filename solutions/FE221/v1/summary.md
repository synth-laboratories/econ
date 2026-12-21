# FE-221 · Alternation in stable two-player learning cycles

**Previous solution · 15 December 2026 · [sparklesviii23/solved-conjectures · Result 203 · A stable seven-profile cycle with two consecutive row switches](https://github.com/sparklesviii23/solved-conjectures/tree/d97ecc35500686c01905ff4f6ac71636b0ddc27c/results/game-theory/biggar-papadimitriou-2026-section-5-alternation)**

The earlier 4×3 game has a stable seven-profile cycle with two consecutive row switches. It already disproves the conjecture. The earlier proof also covers replicator dynamics.

## Setting and result

In continuous-time best-response learning, each player accumulates the hypothetical payoff of every available action against the opponent’s current play and chooses an action with maximal accumulated score. When the unique maximizing profile is $(i,j)$, the score velocities are

$$
\dot W^1_a=U(a,j),\qquad \dot W^2_b=V(i,b).
$$

At ties, players may mix over maximizing actions. Scores satisfy the corresponding integral equations.

A natural conjecture holds that stable cycles of distinct pure profiles must alternate between switching players. **The conjecture is false.** Consider the following game, with row payoffs listed first.

| | $X$ | $Y$ | $Z$ |
|---|---:|---:|---:|
| $A$ | $(-2,2)$ | $(1,0)$ | $(9/2,1)$ |
| $B$ | $(-1,-1)$ | $(1/3,0)$ | $(11/3,-7/6)$ |
| $C$ | $(0,-1)$ | $(0,0)$ | $(0,-1/3)$ |

It admits the stable cycle

$$
\boxed{AZ\to AX\to BX\to CX\to CY\to AY\to AZ.}
$$

The row player switches twice consecutively against $X$. The column player likewise switches twice consecutively across the cycle boundary.

## The economic mechanism

Against $X$, the row player’s score velocities are $(-2,-1,0)$. Although $A$ initially leads, its advantage erodes faster than $B$’s. Consequently, $B$ can overtake $A$ before being overtaken by $C$, all while the opponent continues playing $X$.

The mathematical challenge is proving that these crossings recur indefinitely from an open set of initial scores and generate a common normalized limit set.

## Deriving the return map

Since $C$ and $Y$ always earn zero, their scores remain constant. Subtract these baselines to obtain differences $(a,b,0)$ and $(x,0,z)$. Study the return section $x=z>0$, where the column player switches from $Z$ to $X$.

The first three phase durations follow directly from score crossings. During $AX$, the advantage of $A$ over $B$ decreases at unit speed. At their tie, $B$’s remaining advantage over $C$ determines the next duration. Thus

$$
p=a-b,\qquad q=2b-a,\qquad r=x+2p-q.
$$

Introduce section coordinates

$$
d=(x,\ x+2a-3b,\ a/4-x/2),
$$
and write $v=d_1,\ k=2d_2,\ h=d_1+2d_3$.

Integrating the payoff velocities gives successive durations for $AX,BX,CX,CY,AY,AZ$ of

$$
(p,q,r,2h+k,h,k).
$$

Under $0<v<k<h$, all durations are positive. Endpoint comparisons and affinity of score differences establish strict optimality throughout each phase. The circuit ends at

$$
(a',b',x',z')
=\left(h+\frac{9k}{2},\frac{v+h+10k}{3},k,k\right).
$$

Substitution yields the exact return map

$$
\boxed{d'=2M(d),\qquad
M(d)=\left(d_2,d_3,\frac{d_1+5d_2+2d_3}{8}\right).}
$$

## Persistence and stability

The open box $\mathcal B=(5/6,7/6)^3$ satisfies the required inequalities and is invariant under $M$, whose coordinates are convex combinations. Hence $d_n=2^nM^nd_0$ preserves admissibility, with phase durations growing without bound.

Starting strictly inside $AZ$ and requiring entry into $\mathcal B$ gives a nonempty open basin in the full six-dimensional score space. At every crossing, one player retains a strict leader, forcing the other player’s score velocities and uniquely determining continuation through the tie.

The averaging operator preserves

$$
\mu(d)=\frac{d_1+6d_2+8d_3}{15}.
$$

Since $M^3$ is strictly positive and row-stochastic, repeated averaging gives

$$
2^{-n}d_n=M^nd_0\longrightarrow\mu(d_0)(1,1,1).
$$

Every phase depends linearly on its starting coordinates at each fixed fractional position. After rescaling, the constant baselines vanish, and normalization removes the remaining positive factor $\mu(d_0)$. Compactness of the six phases and their fractional positions captures every continuous-time accumulation point.

The resulting normalized arcs join into a common nonconstant closed curve because the unit circuit ends at twice its starting vector. Every solution in the basin therefore has the same normalized omega-limit set.

**Stable learning cycles need not alternate.** The result establishes robustness to initial scores within an open basin, without asserting global attraction, robustness to payoff perturbations, or periodicity of the unnormalized scores.
