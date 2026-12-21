# FE-271 · Last-iterate convergence of extragradient in ratio games

### Setting and result

Consider a two-player zero-sum game in which actions determine both current payoffs and the probability of stopping. The minimizing and maximizing players choose mixed strategies $x\in\Delta(A)$ and $y\in\Delta(B)$. Given a payoff matrix $R$ and stopping probabilities $S_{ij}\in[\zeta,1]$, stationary independent play yields expected cumulative payoff
$$
V=x^\top Ry+(1-x^\top Sy)V
\quad\Longrightarrow\quad
V(x,y)=\frac{x^\top Ry}{x^\top Sy}.
$$

Write $Z=\Delta(A)\times\Delta(B)$ and $F=(\nabla_xV,-\nabla_yV)$. Simultaneous Euclidean extragradient uses a common constant step $\eta>0$:
$$
u_t=\Pi_Z(z_t-\eta F(z_t)),\qquad
z_{t+1}=\Pi_Z(z_t-\eta F(u_t)).
$$

Can every game admit a step guaranteeing convergence of the actual iterates from every initialization?

**Theorem.** For every $0<\zeta<1$, there exists a rational $4\times4$ ratio game with $|R_{ij}|<1$, admissible stopping probabilities, and a unique saddle $z^*$, such that
$$
\forall\eta>0\quad\exists z_0\in Z,\ d_\eta>0
\quad\forall t\ge0,\qquad
\|z_t-z^*\|_2^2\ge d_\eta.
$$

The game is fixed before the step is chosen. The adverse initialization may depend on that step.

### Construction and economic mechanism

Extragradient ordinarily damps rotational motion in bilinear games. Endogenous stopping introduces nonlinear interactions capable of balancing this damping, even for arbitrarily small steps.

Take three mutually orthogonal, zero-sum vectors
$$
f=(3,1,-1,-3),\quad \ell=(-1,3,-3,1),\quad h=(3,-3,-3,3).
$$
For sufficiently small positive rational $a,e$, define
$$
R=\frac{ff^\top/10+(e/20)(\ell\ell^\top+5hh^\top/3)}{1+6a},
\qquad
S_{ij}=\frac{1+a(\ell_i+h_i)}{1+6a}.
$$
Choosing $12a\le1-\zeta$ ensures admissibility. Writing $M=(1+6a)R$, the payoff simplifies to
$$
V(x,y)=\frac{x^\top My}{1+a(\ell+h)^\top x}.
$$

The uniform strategy $o=(1/4,\ldots,1/4)$ guarantees zero for either player. Every saddle therefore has value zero. Deviations to $x$ by the maximizer and $(\mathbf1-y)/3$ by the minimizer imply $x^\top Mx,y^\top My\le0$. Both quadratic forms are positively weighted sums of squared contrasts, forcing $x=y=o$.

### Proof strategy and central difficulty

For $\eta\ge4$, the dominant $f$-direction creates gradient gaps exceeding $1/2$. Simplex projection consequently produces the pure-strategy cycle
$$
(v_0,v_0)\longleftrightarrow(v_3,v_3),
$$
whose squared distance from equilibrium is $3/2$.

For smaller steps, restrict attention to the two weak directions through
$$
x=o+c(p\ell/20+mh/36),\qquad
y=o+c(q\ell/20+nh/36).
$$
Set $\tau=\eta e$ and $r=ac=\sqrt{10\tau}$. The normalized dynamics have leading rotations $U=p+iq$ and $W=m+in$ with frequencies $1:3$.

The quadratic correction leaves a change in rotation speed. Its first-order effect on the rotation-invariant quantities below is zero. The cubic terms $\overline U^2W$ and $U^3$ survive because their frequencies match the output frequencies. Their contribution to drift scales as $\tau r^2$, matching extragradient damping of order $\tau^2$.

Define
$$
I=|U|^2,\quad L=|W|^2,\quad K+iJ=-i\overline U^3W,
\qquad X=11I+L-12,\quad Y=L-I.
$$
Exact polynomial expansion gives corrected increments $\Delta f=\tau^2g_f(r,w)$, with continuous scaled drifts whose zero-scale limits are
$$
d_X=20K-11I-9L,\quad
d_Y=8K+I-9L,\quad
d_J=-6J+\tfrac52YK.
$$

Near $I=L=K=1,\ J=0$, the identity $K^2+J^2=I^3L$ yields outward drift on both $X$-faces of a small box and inward drift on its $Y,J$-faces. Compactness preserves these signs for sufficiently small positive $r$.

A continuous path of initial conditions crosses the box. Parameters escaping through opposite faces form disjoint, nonempty open sets. Connectedness supplies an initialization that never escapes, maintaining $I\ge1/4$ indefinitely.

### Separation and scope

Choosing $e$ sufficiently small makes this argument valid simultaneously for every $0<\eta<4$, with projections inactive along the trapped trajectory. Orthogonality gives
$$
\|z_t-z^*\|_2^2=c^2(I/20+L/36)\ge c^2/80.
$$
Hence the exact separation guarantee is
$$
\boxed{d_\eta=
\begin{cases}
\eta e/(8a^2),&0<\eta<4,\\
3/2,&\eta\ge4.
\end{cases}}
$$

The result rules out global last-iterate convergence under a common constant step. Small-step initialization is existential. Adaptive, unequal, or initialization-dependent steps, averaged iterates, and the endpoint $\zeta=1$ remain outside the conclusion.
