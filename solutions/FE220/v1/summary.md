# A fixed potential game with arbitrarily large cumulative external regret

In finite exact potential games, unilateral payoff changes coincide with changes in a common potential. Consider simultaneous regret matching+ (RM+), where players independently mix, observe their full expected utility vectors, and update from zero initial regrets. FE-220 investigates whether there is a uniform polynomial bound in the total number of actions $M$. [Anagnostides et al., Section 5](https://arxiv.org/pdf/2510.17067v2#page=14)

**Theorem.** There exists a fixed 14-player identical-interest game with two actions per player and dyadic payoffs in $[0,1]$, such that for every integer $T\geq5$, some initialization satisfies

$$
\frac{\sqrt t}{16384}
\leq \operatorname{Reg}_Z(t)
\leq \|r_Z^t\|_2,
\qquad 5\leq t\leq T.
$$

The distinguished player $Z$ also has a unilateral improvement of at least $7/65536$ at every such round. Since $M=28$, this excludes every finite uniform bound depending exclusively on $M$.

### Construction and dynamics

For a binary-action player mixing with probability $p$, let $D$ be the expected payoff difference between actions 1 and 0. Instantaneous regrets are

$$
\delta=(-pD,(1-p)D).
$$

RM+ updates clipped regrets $r'=[r+\delta]_+$, while signed cumulative regrets satisfy $c'=c+\delta$. The next probability is $r'_1/(r'_0+r'_1)$ whenever the denominator is positive, retaining $p$ otherwise. External regret equals $\max(c_0,c_1)$.

Partition the players into nine $Y$ players, three $W$ players, and players $S,Z$. Let $k,\ell$ count the respective groups choosing action 1. Every player receives the common payoff

$$
\Phi=\frac12+\frac{21}{65536}
\left[zg_k-\mathbf1_{\ell=3}
+s(\ell-3)+\mathbf1_{\ell=2}\frac{h_k}{3}\right],
$$

where the coefficient vectors are

$$
\begin{aligned}
224g={}&(0,-40320,92484,-143856,178785,\\
&-178785,143856,-92484,40320,0),\\
1792h={}&(0,1792,-9520,-8829,11332,\\
&21818,1080,-22652,3584,0).
\end{aligned}
$$

Under symmetric group probabilities $y,w,s,z$, define $G,H$ as the degree-nine Bernstein polynomials with coefficients $g,h$, and write $dG=G'/9,\ dH=H'/9$. The expected potential, after removing its constant and common positive scale, is

$$
zG(y)-w^3+3s(w-1)+w^2(1-w)H(y).
$$

Differentiation gives the unscaled unilateral payoff differences

$$
\begin{aligned}
D_Y&=z\,dG+w^2(1-w)dH,\\
D_W&=-w^2+s+(2w/3-w^2)H,\\
D_S&=3(w-1),\qquad D_Z=G(y).
\end{aligned}
$$

### The crux

Initialize $(y,w,s,z)=(0,1,e,0)$, with $e>0$ arbitrarily small. After four updates, $s=0$, $w/e\to1$, and the unscaled $Y$ regrets divided by $e^2$ converge to $(2,1)$. Player $Z$'s regrets remain zero.

The coefficients ensure that $G(1/3)=1$, $G(2/3)=-1$, and $dG$ has triple zeros at both probabilities. Consequently, when $y=x+O(e)$, feedback from $Z$ contributes only $O(e^3)$ to $Y$'s incentives.

Writing $w=e(A+O(e))$ and $r_Y=e^2(u+O(e),v+O(e))$, the limiting updates become

$$
\begin{aligned}
A'&=A[1+2H(x)/3],\\
u'&=u-xA^2dH(x),\\
v'&=v+(1-x)A^2dH(x).
\end{aligned}
$$

Using $H(1/3)=0,\ H(2/3)=3/8$ and the corresponding derivatives $dH=9/4,-45/16$, the construction generates the cycle

$$
(1/3,2A^2,A^2)
\longrightarrow(2/3,5A^2/4,5A^2/2)
\longrightarrow(1/3,2(A')^2,(A')^2),
$$

where $A'=5A/4$ after each pair. Strict positivity of the rescaled regrets permits induction through arbitrarily long finite prefixes.

### Regret growth and scope

Player $Z$ consequently faces limiting differences $+1,-1,+1,-1,\ldots$. After round six, both signed and clipped regret coordinates equal one. Starting a subsequent pair with equal coordinates $q$, the positive difference raises the action-1 probability to $1/2+1/(4q)$. The negative difference restores equal coordinates at

$$
q'=q+\frac1{4q},
\qquad
(q')^2\geq q^2+\frac12.
$$

Thus $q_j\geq\sqrt{1+j/2}$, establishing growth of **signed cumulative regret**. Continuity transfers the strict limiting inequalities to sufficiently small positive $e$. Intersecting the finitely many admissible initialization neighborhoods and restoring the payoff scale proves the theorem.

The game remains fixed while initialization may depend on the horizon. The result is compatible with initialization-dependent fixed-instance guarantees. Human review is pending.
