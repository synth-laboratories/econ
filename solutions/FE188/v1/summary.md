# Why almost surely terminating negotiation cannot replace mediation

### The economic problem

An informed sender observes a state $T\sim U[0,1]$. An uninformed receiver chooses an action $A\in\mathbb R$. Their respective losses are

$$
\ell_S=(A-T-b)^2,\qquad \ell_R=(A-T)^2.
$$

Both benefit from information transmission, but the sender systematically prefers a higher action. An impartial mediator can reconcile their incentives through private randomization. The question is whether sufficiently elaborate bilateral negotiation can reproduce this benefit.

**For every fixed bias $b\in(1/8,1/2)$, negotiation cannot even approximate optimal mediation.** The minimum mediated expected losses are

$$
L_R^*=\frac{b(1-b)}3,\qquad L_S^*=L_R^*+b^2.
$$

There exists $\varepsilon(b)>0$ such that every eligible conversation satisfies

$$
\boxed{L_R>L_R^*+\varepsilon(b),\qquad
L_S>L_S^*+\varepsilon(b).}
$$

The same bound applies across protocols, private randomization schemes and stopping distributions, even when expected conversation length is infinite.

### Constructing the optimal mediator

Define

$$
c=\frac{1-2b}{3},\qquad H=\frac{1+c}{2},
\qquad p=\frac{3}{4(1-c)}.
$$

Reports below $c$ generate recommendation $b$ with certainty. Higher reports generate $H$ with probability $p$ and $b$ otherwise.

Since $H-b=2c$, the sender’s loss difference between the high and low actions is

$$
(H-t-b)^2-t^2=4c(c-t).
$$

Its sign establishes truthful reporting against every real alternative. The high recommendation occurs with probability $3/4$ and has posterior mean $H$. The prior mean then implies that the low recommendation has posterior mean $b$. Both recommendations are therefore obedient.

The mediator conceals whether a low recommendation originated from a low report or from randomization following a high report.

### Deriving the welfare benchmark

Receiver optimality implies $E[A]=1/2$ and $E[TA]=E[A^2]$. Consequently,

$$
L_R=\frac13-E[A^2],\qquad L_S=L_R+b^2.
$$

Let $m(t)$ and $q(t)$ denote the conditional first and second action moments. Sender incentives generate a convex envelope over eligible lotteries,

$$
U(t)=\sup_{(m,q)}\{2(t+b)m-q\}.
$$

Almost everywhere, the prescribed lottery maximizes this expression and $U'(t)=2m(t)$. Integration by parts and receiver calibration yield

$$
\begin{aligned}
U(0)&=\int_0^1[U(t)-(1-t)U'(t)]\,dt\\
&=3E[A^2]+b-1.
\end{aligned}
$$

Since $q\ge m^2$, completing the square gives $U(0)\le b^2$. Hence

$$
L_R-L_R^*=\frac{b^2-U(0)}3\ge0.
$$

The binary mediator attains equality, establishing global optimality.

### The additional constraint on negotiation

The proof turns on two sender deviations. Imitating another type’s continuation forces expected terminal actions to increase weakly with the state. Privately discarding and redrawing a tentative message imposes a further restriction. Complementary redraw policies average back to the original lottery. Since the convex envelope has a unique supporting slope almost everywhere, neither redraw can change the expected action.

Together with independent private information and simultaneous public messages, these restrictions produce a **public separator** for every cutoff $x$. Some publicly observable $Z\in[0,1]$ satisfies

$$
E[Z\mid T=t]=z,\qquad
T<x\Rightarrow A\le Z,\qquad T\ge x\Rightarrow Z\le A
$$

almost surely. The separator freezes upon termination, so bounded convergence preserves its properties without requiring finite expected duration.

### Why the welfare gap is strictly positive

Near-optimality forces $U(0)$ close to $b^2$. A separator just below $b$ then forces low-state actions to concentrate near $b$. A second separator at $x=(1+4b)/6$ requires

$$
x(z-b)\ge(1/2-b)(x-c)>0.
$$

These requirements force a positive lower bound on

$$
I=\int_0^x(b-t)(z-m(t))\,dt.
$$

Yet receiver optimality gives $I=E[(b-A)(Z-A)_+]$, which approximate pooling forces toward zero. Quantifying this contradiction yields the explicit, conservative bound

$$
\varepsilon(b)=\frac1{243}
\left[\min\left\{\frac b2,
\frac{(b-x/2)(1/2-b)(x-c)}4\right\}\right]^6.
$$

The result applies to the specified measurable conversation model, with independent private information, simultaneous public communication, almost-sure public termination and conditional incentive comparisons at almost every reached history. Extending it to other cheap-talk formulations requires establishing the corresponding representation and deviation conditions. The bound establishes strict separation without characterizing the best attainable negotiation payoff.