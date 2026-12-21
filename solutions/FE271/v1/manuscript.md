# FE-271 · Last-iterate convergence of extragradient in ratio games

*Checked in Lean 4.36.0 · Human review pending*

## 1. The economic question and its resolution

Consider a two-player zero-sum interaction in which the players’ actions determine both current payoffs and the probability that the interaction ends. The minimizing player chooses a mixed action $x\in\Delta(A)$, and the maximizing player chooses $y\in\Delta(B)$, where $A$ and $B$ are nonempty finite action sets. The primitives are a real payoff matrix $R$ and a stopping matrix $S$ satisfying
$$
0<\zeta\le S_{ij}\le1.
$$

Under stationary independent play, the expected current payoff is $x^\top Ry$, and the probability of stopping in each period is $x^\top Sy$. The expected cumulative payoff solves
$$
V=x^\top Ry+(1-x^\top Sy)V.
$$
Consequently,
$$
V(x,y)=\frac{x^\top Ry}{x^\top Sy}.
$$

The lower bound on stopping probabilities guarantees that this expression is well defined throughout the strategy space
$$
Z=\Delta(A)\times\Delta(B),
$$
since $x^\top Sy\ge\zeta>0$ for every feasible profile.

A saddle point $z^*=(x^*,y^*)$ satisfies
$$
V(x^*,y)\le V(x^*,y^*)\le V(x,y^*)
\qquad\text{for every }(x,y)\in Z.
$$
Neither player can improve unilaterally at such a profile.

The learning procedure under consideration is simultaneous Euclidean extragradient. With
$$
F(x,y)=(\nabla_xV(x,y),-\nabla_yV(x,y)),
$$
its predictor and update are
$$
u_t=\Pi_Z(z_t-\eta F(z_t)),\qquad
z_{t+1}=\Pi_Z(z_t-\eta F(u_t)).
$$
Both projections use the original profile $z_t$ as their base.

The question asks whether every admissible game admits a positive constant step, selected before initialization and shared by both players, that brings the actual sequence of profiles to a saddle point from every feasible start.

**Theorem.** For every $0<\zeta<1$, there exists a $4\times4$ ratio game with rational primitives, $|R_{ij}|<1$, and stopping probabilities in $[\zeta,1]$, possessing a unique saddle point $z^*$, such that
$$
\forall\eta>0\quad
\exists z_0\in Z\quad
\exists d>0\quad
\forall t\in\mathbb N,\qquad
\|z_t-z^*\|_2^2\ge d.
$$

Thus the proposed universal convergence guarantee is false.

The order of quantification is essential. The game is fixed before the step is selected. The adverse initialization and the positive separation bound may depend on that step.

The corresponding declarations are `RatioEG.CommonStep`, `RatioEG.UniversalGuarantee`, `RatioEG.Four.separated_counterexamples`, and `resolution`.

## 2. Why the construction works

In a bilinear zero-sum game, the interaction of descent and ascent creates rotational motion. For sufficiently small steps, extragradient ordinarily introduces damping into that motion. In a ratio game, a change in strategy also changes the expected duration of the interaction. The quotient rule introduces additional nonlinear terms into the learning dynamics.

The construction exploits this effect through three orthogonal directions in each player's simplex.

* A relatively strong payoff direction produces a cycle between pure strategies whenever the step is large.
* Two weak payoff directions produce rotations whose frequencies have ratio $1:3$.
* A stopping probability that depends on the minimizing player's mixture couples these rotations.

The frequency ratio permits a nonlinear interaction that survives the cancellation of lower-order oscillations. At an appropriate spatial scale, this interaction balances the damping introduced by extragradient.

The difficult part is establishing persistence for arbitrarily small positive steps. The proof identifies three quantities that describe the amplitudes and relative phase of the two rotations. Near a particular balance of these quantities, two have inward-pointing drift at their respective boundaries and the third has outward-pointing drift.

A connectedness argument then supplies an initial condition whose trajectory remains in this region indefinitely. The resulting trajectory stays a positive distance from the unique equilibrium.

## 3. The game and its unique equilibrium

Index each player's actions by $0,1,2,3$. Introduce the vectors
$$
\begin{aligned}
f&=(3,1,-1,-3),\\
\ell&=(-1,3,-3,1),\\
h&=(3,-3,-3,3),\\
o&=(1/4,1/4,1/4,1/4).
\end{aligned}
$$
The first three vectors are mutually orthogonal, have coordinate sum zero, and have squared lengths $20,20,36$, respectively. They span the tangent space of the probability simplex.

For positive parameters $a,e$, define
$$
R=\frac{1}{1+6a}
\left[
\frac{ff^\top}{10}
+\frac e{20}\left(\ell\ell^\top+\frac53hh^\top\right)
\right],
$$
and
$$
S_{ij}=\frac{1+a(\ell_i+h_i)}{1+6a}.
$$

The parameter $e$ controls the strength of the two weak payoff directions. The parameter $a$ controls the sensitivity of stopping to the minimizing player's strategy.

Because $\ell_i+h_i\in[-6,6]$,
$$
\frac{1-6a}{1+6a}\le S_{ij}\le1.
$$
The condition
$$
12a\le1-\zeta
$$
therefore suffices for admissibility. Indeed,
$$
\frac{1-6a}{1+6a}
=1-\frac{12a}{1+6a}
\ge1-12a\ge\zeta.
$$

Throughout the construction, impose
$$
0<a,e\le10^{-3}.
$$
These bounds also imply $|R_{ij}|<1$, since the leading numerator term has absolute value at most $9/10$, and the remaining term has absolute value at most $24e/20$.

Write
$$
\begin{aligned}
B(x,y)&=\frac{(f^\top x)(f^\top y)}{10}\\
&\quad+\frac e{20}
\left[(\ell^\top x)(\ell^\top y)
+\frac53(h^\top x)(h^\top y)\right],\\
D(x)&=1+a(\ell+h)^\top x.
\end{aligned}
$$
On feasible profiles,
$$
x^\top Ry=\frac{B(x,y)}{1+6a},
\qquad
x^\top Sy=\frac{D(x)}{1+6a}.
$$
The common normalization cancels, leaving
$$
V(x,y)=\frac{B(x,y)}{D(x)}.
$$

Since every contrast vanishes at $o$,
$$
V(o,y)=V(x,o)=0.
$$
Hence $(o,o)$ is a saddle point.

For uniqueness, let $(x,y)$ be any saddle. Deviations to $o$ by the two players give
$$
0=V(x,o)\le V(x,y)\le V(o,y)=0.
$$
Every saddle therefore has value zero.

The maximizing player can choose $x$, so
$$
V(x,x)\le0.
$$
Positivity of $D(x)$ implies $B(x,x)\le0$. Yet
$$
B(x,x)=
\frac{(f^\top x)^2}{10}
+\frac e{20}
\left[(\ell^\top x)^2+\frac53(h^\top x)^2\right]
$$
is a positively weighted sum of three squares. All three contrasts must vanish. Since $x$ has coordinate sum one, this gives $x=o$.

For the other player, define the feasible deviation
$$
\widehat y_i=\frac{1-y_i}{3}.
$$
Its coordinates are nonnegative and sum to one. Every contrast of $\widehat y$ equals minus one third of the corresponding contrast of $y$. Therefore
$$
0\le V(\widehat y,y)
=\frac{-B(y,y)}{3D(\widehat y)}.
$$
The same argument gives $y=o$.

This establishes a unique, completely mixed equilibrium.

**Declaration trace.** `fast`, `low`, `high`, `center`, `R`, `S`, `stopping`, `reward_bound`, `value_eq`, `center_saddle`, `opposite_form`, `form_nonpos_center`, and `saddle_unique`.

## 4. Gradient and projection identities

Let $M$ denote the symmetric matrix inside the square brackets defining $R$. Thus
$$
B(x,y)=x^\top My.
$$

The ambient quotient-rule derivatives of the original payoff are
$$
\nabla_xV=\frac{Ry-VSy}{x^\top Sy},
\qquad
-\nabla_yV=\frac{VS^\top x-R^\top x}{x^\top Sy}.
$$

These formulas follow by ordinary differentiation of the quotient on the open set where its denominator is nonzero. The Lean definition `signedGrad` specifies these expressions directly.

Euclidean projection onto a simplex has the variational characterization
$$
b=\Pi_\Delta(v)
\iff
b\in\Delta,\quad
\langle v-b,s-b\rangle\le0
\quad\forall s\in\Delta.
$$

To see this, expand the squared distance along the segment from $b$ to a feasible point $s$:
$$
\begin{aligned}
\|v-((1-t)b+ts)\|_2^2
&=\|v-b\|_2^2\\
&\quad+t\left[t\|s-b\|_2^2
-2\langle v-b,s-b\rangle\right].
\end{aligned}
$$
If $b$ minimizes the squared distance, the inner product cannot be positive, since a sufficiently small positive $t$ would then improve the objective. Conversely, the variational inequality implies minimality by setting $t=1$.

Projection exists because a nonempty finite-dimensional simplex is compact and the squared-distance objective is continuous. Uniqueness follows either from strict convexity or by applying the variational inequalities for two proposed projections to each other.

Since every feasible difference has coordinate sum zero, adding a constant to every coordinate of $v$ leaves its projection unchanged.

For the constructed game, the signed gradients can therefore be replaced inside the projections by
$$
g_x(x,y)=\frac{My-aV(x,y)(\ell+h)}{D(x)},
\qquad
g_y(x,y)=-\frac{Mx}{D(x)}.
$$
More precisely, writing $\mathbf 1$ for the all-ones vector,
$$
\nabla_xV=g_x-\frac{V}{D(x)}\mathbf1,
\qquad
-\nabla_yV=g_y+V\mathbf1.
$$
The omitted terms are constant within their respective coordinate blocks.

This reduction preserves the specified Euclidean algorithm, including at boundary profiles. The Euclidean projection onto the product of simplices separates into the two individual simplex projections.

Mathematically, existence and uniqueness of projection give a unique extragradient trajectory from every feasible initial profile. The supplied Lean development proves the variational characterization and uniqueness of projections, queries, steps, and orbits whenever they exist. Its negative result constructs the required adverse orbits directly, so it does not require a general orbit-existence theorem.

**Declaration trace.** `signedGrad`, `Projects`, `segment_sq`, `projects_iff_min`, `projects_shift`, `projects_unique`, `grad_x`, `grad_y`, `reduced_query`, `Query`, `Step`, `Orbit`, and `orbit_unique`.

## 5. Large steps produce a two-cycle

Let $v_i$ denote pure action $i$. Suppose $\eta\ge4$.

A useful projection observation is that if
$$
g_j-g_i\ge\frac12
\qquad(j\ne i),
$$
then, for every simplex base $b$,
$$
\Pi_\Delta(b-\eta g)=v_i.
$$
Indeed, coordinate $i$ exceeds every other coordinate of the unprojected vector by at least
$$
b_i-b_j+\eta(g_j-g_i)
\ge-1+\frac\eta2\ge1.
$$
The variational characterization then gives the asserted projection.

At a profile $(v_i,v_j)$ with $i,j\in\{0,3\}$, the dominant terms in the two reduced gradient numerators are
$$
\frac{f_kf_j}{10},
\qquad
-\frac{f_kf_i}{10}.
$$
Their minimizing coordinates are respectively the endpoint opposite $j$ and endpoint $i$. In both cases, the gap to every competing coordinate is at least $3/5$.

To bound the perturbations, first observe that
$$
\left|(Mv_j)_k-\frac{f_kf_j}{10}\right|
\le\frac1{500}.
$$
The parameter bounds also give
$$
0.99\le D(v_i)\le1.01,
\qquad
|V(v_i,v_j)|\le1.
$$
Consequently the additional stopping-dependent term satisfies
$$
|aV(v_i,v_j)(\ell_k+h_k)|
\le\frac6{1000}.
$$

The perturbation of each reduced gradient numerator coordinate is therefore at most $1/100$. After division by the denominator, the resulting gradient gaps are at least
$$
\frac{3/5-2/100}{1.01}>\frac12.
$$

Writing $\bar0=3$ and $\bar3=0$, a query evaluated at $(v_i,v_j)$ consequently returns
$$
(v_{\bar j},v_i),
$$
independently of its feasible base.

Starting from $(v_i,v_i)$, the predictor is $(v_{\bar i},v_i)$. The second query, still using $(v_i,v_i)$ as its base, returns $(v_{\bar i},v_{\bar i})$.

Thus the actual extragradient iterates follow the two-cycle
$$
(v_0,v_0)\longmapsto(v_3,v_3)
\longmapsto(v_0,v_0).
$$
At both profiles the squared Euclidean distance from equilibrium is
$$
2\left[\left(\frac34\right)^2+
3\left(\frac14\right)^2\right]=\frac32.
$$

This disposes of every $\eta\ge4$, including the threshold itself.

**Declaration trace.** `vertex_of_gap`, `vertex_den_bounds`, `vertex_lin_error`, `vertex_ratio_bound`, `vertex_x_error`, `vertex_y_error`, `divided_gap`, `corner_query`, `corner_step`, `corner_dist`, and `large_separated`.

## 6. An exact reduction for small steps

Now consider $0<\eta<4$. The construction will use only the two weak payoff directions.

Introduce a normalized state
$$
w=(p,q,m,n)\in\mathbb R^4
$$
and a positive spatial scale $c$. Embed it into the strategy space through
$$
\begin{aligned}
x&=o+c\left(\frac{p\ell}{20}+\frac{mh}{36}\right),\\
y&=o+c\left(\frac{q\ell}{20}+\frac{nh}{36}\right).
\end{aligned}
$$
Denote this profile by $\Phi_c(w)$.

Orthogonality makes both fast contrasts zero and gives the remaining contrasts as
$$
\ell^\top x=cp,\quad \ell^\top y=cq,\quad
h^\top x=cm,\quad h^\top y=cn.
$$
Moreover,
$$
\|\Phi_c(w)-(o,o)\|_2^2
=c^2\left(\frac{p^2+q^2}{20}
+\frac{m^2+n^2}{36}\right).
\tag{1}
$$

### Choosing the spatial scale

There are two small quantities in the reduced dynamics. The effective step in the weak directions is
$$
\tau=\eta e,
$$
and the amplitude of the stopping perturbation is
$$
r=ac.
$$

The leading motion is rotational. The change of coordinates in Section 7 leaves a perturbation of order $\tau r$ in the rotation speed. Moving in that direction has zero first derivative for each rotation-invariant observable. The first resonant contribution to the drift of those observables has order $\tau r^2$. The extragradient correction contributes at order $\tau^2$.

Balancing these effects suggests choosing
$$
r^2\asymp\tau.
$$
The particular normalization
$$
r^2=10\tau
$$
places the desired limiting balance at unit squared amplitude in each oscillator.

Accordingly, impose
$$
r=ac,\qquad \tau=\frac{r^2}{10}=\eta e.
$$
For a fixed game, this makes the spatial scale $c$ proportional to $\sqrt{\eta}$.

### The normalized recursion

Define
$$
\begin{aligned}
H(w)&=p+m,\\
N(w)&=pq+\frac53mn,\\
\Omega w&=(-q,p,-3n,3m),\\
P(w)&=(N(w),0,\tfrac95N(w),0).
\end{aligned}
$$
On the embedded profiles,
$$
D(x)=1+rH(w),\qquad
B(x,y)=\frac{ec^2}{20}N(w).
$$

The linear payoff operator acts on the weak directions according to
$$
M\left(o+c\left(\frac{u\ell}{20}+\frac{vh}{36}\right)\right)
=ec\left(\frac{u\ell}{20}+\frac{vh}{12}\right).
$$
The relative factor of three in the second direction produces the $1:3$ frequency ratio.

Substitution into the reduced gradients gives the normalized field
$$
\frac{\Omega w}{1+rH(w)}
+\frac{rP(w)}{(1+rH(w))^2}
$$
where the denominator is positive.

For the continuity argument, extend the field from $1+rH(w)\geq1/2$ to the entire normalized space. Clipping the denominator gives
$$
\iota_r(w)=\frac{1}{\max\{1/2,\,1+rH(w)\}}
$$
and
$$
G_r(w)=\iota_r(w)\Omega w
+r\iota_r(w)^2P(w).
$$

The auxiliary two-query recursion is
$$
\widehat w=w+\tau G_r(w),
\qquad
T_r(w)=w+\tau G_r(\widehat w).
\tag{2}
$$

The clipping ensures that the auxiliary recursion is defined continuously even outside the region in which it represents the game.

### Feasibility and exact correspondence

Equip the normalized state space with the maximum norm
$$
\|w\|_\infty=\max\{|p|,|q|,|m|,|n|\}.
$$
This is the product norm used for `Osc` in the Lean development.

Suppose
$$
0<r\le1/20,\qquad
0<c\le1/10,\qquad
\|w\|_\infty\le3.
$$

On the radius-four box,
$$
1+rH(w)\ge1-8r\ge\frac12.
$$
Hence clipping is inactive there. The elementary bounds
$$
|N(w)|\le48,\qquad
\|\Omega w\|_\infty\le12,\qquad
\|P(w)\|_\infty\le100
$$
give
$$
\|G_r(w)\|_\infty\le224.
$$
Also,
$$
\tau=\frac{r^2}{10}\le\frac1{1000}.
$$

A query with a base of maximum norm at most three and an evaluation point of maximum norm at most four consequently has output of maximum norm at most
$$
3+\frac{224}{1000}<4.
$$
Applying this estimate first to the predictor and then to the update shows that both outputs in (2) have maximum norm at most four.

Every radius-four state embeds into the simplex under the stated bound on $c$. Indeed, the coordinates sum to one because the contrasts have zero sum, and each coordinate is bounded below by
$$
\frac14-\frac1{10}
\left(\frac{4\cdot3}{20}+\frac{4\cdot3}{36}\right)>0.
$$

The reduced unprojected query outputs are therefore already feasible. They project to themselves, and the constant-shift identities from Section 4 recover the original signed-gradient queries.

Thus, under the stated bounds and parameter identities, equation (2) represents the actual projected extragradient update exactly:
$$
\Phi_c(w)\longmapsto\Phi_c(T_r(w)).
$$

It remains to establish that, for every sufficiently small positive $r$, some normalized trajectory satisfies
$$
\|w_t\|_\infty\le3,\qquad
p_t^2+q_t^2\ge1/4
\quad\forall t\in\mathbb N.
\tag{3}
$$
By (1), such a trajectory stays at squared distance at least $c^2/80$ from equilibrium.

**Declaration trace.** `slowMix`, `slowState`, `oscInv`, `oscField`, `oscQuery`, `oscNext`, `oscDen_lower`, `oscQuery_bound`, `slow_feasible`, `slow_step`, `slow_dist`, `OscTrapped`, and `slow_separated`.

## 7. The resonant normal form

The central algebraic task is to isolate the motion that remains after accounting for the leading rotations.

Use complex coordinates
$$
U=p+iq,\qquad W=m+in,
$$
and write
$$
I=|U|^2,\qquad L=|W|^2.
$$
The linear field $\Omega$ acts as
$$
\dot U=iU,\qquad \dot W=3iW.
$$
Its flow is
$$
(U,W)\longmapsto(e^{it}U,e^{3it}W).
$$

### The polynomial correction

Introduce a polynomial map
$$
C_r(w)=w+rQ(w)+r^2T(w),
$$
where $Q$ is homogeneous quadratic and $T$ is homogeneous cubic.

The proof evolves the original state $w$ and evaluates selected observables on $C_r(w)$. It requires no inverse for $C_r$, either locally or globally.

The quadratic correction is chosen to satisfy
$$
DQ(w)\Omega w=\Omega Q(w)-P(w).
\tag{4}
$$
This is a linear equation for the coefficients of $Q$ in the finite-dimensional space of quadratic polynomial vector fields.

To understand why the next order is different, consider a complex monomial
$$
U^\alpha\overline U^\beta W^\gamma\overline W^\delta.
$$
Under the linear rotation, its frequency is
$$
\alpha-\beta+3(\gamma-\delta).
$$
A correction can eliminate a term when this frequency differs from the frequency of its output coordinate. To find the coefficient, write (4) one monomial at a time. The linear operator on the left after rearrangement multiplies each unknown by $i$ times the difference between the input and output frequencies. Divide the corresponding coefficient of $-P$ by that factor. At degree three, apply the same procedure to (5) using the now known $Q$. A zero frequency difference forces the corresponding residual into $\mathcal R$.

At quadratic order, the possible frequencies are even, while the two output frequencies are one and three. At cubic order, some frequencies coincide with the output frequencies. In particular,
$$
\overline U^2W
\quad\text{has frequency}\quad -2+3=1,
$$
and
$$
U^3
\quad\text{has frequency}\quad 1+1+1=3.
$$
These are resonant interactions between the two oscillators.

The cubic correction is chosen so that
$$
DQ(w)P(w)-H(w)P(w)
+DT(w)\Omega w-\Omega T(w)=\mathcal R(w).
\tag{5}
$$
The surviving cubic field, expressed in complex coordinates, is
$$
\begin{aligned}
\mathcal R_1&=\frac{iIU}{12}
-\frac{i\overline U^2W}{20},\\
\mathcal R_2&=\frac{9iU^3}{20}
+\frac{iLW}{4}.
\end{aligned}
$$

The supplied quadratic certificate is
$$
Q=\begin{pmatrix}
(p^2-q^2)/3+(m^2-n^2)/7\\
pq/3+mn/21\\
-9(p^2-q^2)/25+(m^2-n^2)/3\\
-27pq/25+mn/3
\end{pmatrix}.
$$
The cubic certificate appears in Appendix A.

Equations (4) and (5) follow by polynomial expansion, using
$$
Dg(w)\Omega w
=-qg_p+pg_q-3ng_m+3mg_n
$$
for each scalar component $g$.

The term $-HP$ in (5) records the effect of the endogenous stopping denominator on the cubic dynamics. Its origin becomes explicit in the discrete-time calculation below.

### The exact discrete-time identity

There exist globally continuous functions $s_r(w)$ and $E_r(w)$, jointly continuous in scale and state, such that whenever
$$
0<r\le1/20,\qquad \|w\|_\infty\le3,
$$
the following exact identity holds:
$$
C_r(T_r(w))=
C_r(w)+\tau\left[
s_r(w)\Omega C_r(w)+\tau E_r(w)
\right].
\tag{6}
$$
At zero scale,
$$
s_0(w)=1,\qquad
E_0(w)=\Omega^2w+10\mathcal R(w).
\tag{7}
$$

The distinction between global continuity and the working region of (6) is important. The scalar function is defined globally using the clipped inverse,
$$
s_r(w)=\iota_r(\widehat w),
\qquad
\widehat w=w+\tau G_r(w).
$$
Within the working region, the predictor bound from Section 6 guarantees
$$
s_r(w)=\frac1{1+rH(\widehat w)}.
$$
The ordinary inverse identity used below is justified on this region.

### Constructing the continuous remainder

Put
$$
v=G_r(w),\qquad
\widehat w=w+\tau v,\qquad
s=s_r(w),\qquad
u=G_r(\widehat w).
$$
Then
$$
T_r(w)=w+\tau u
$$
and
$$
u=s\Omega\widehat w+rs^2P(\widehat w).
$$

Because $P$ is homogeneous quadratic, define
$$
P_\Delta(w,v,\tau)=DP(w)v+\tau P(v).
$$
The exact expansion is
$$
P(w+\tau v)=P(w)+\tau P_\Delta(w,v,\tau).
$$

On the working region,
$$
s(1+rH(\widehat w))=1.
$$
Multiplying this identity by $rs$ and using $r^2=10\tau$ gives
$$
rs^2=rs-10\tau s^2H(\widehat w).
$$

It follows that
$$
u=s\Omega w+rsP(w)+\tau A_r,
$$
where
$$
A_r=
s\Omega v
+rs^2P_\Delta(w,v,\tau)
-10s^2H(\widehat w)P(w).
$$
This expression is jointly continuous in $r,w$ when $v,\widehat w,s$ are defined using the clipped field. At zero scale,
$$
v=\Omega w,\qquad \widehat w=w,\qquad s=1,
$$
so
$$
A_0=\Omega^2w-10H(w)P(w).
$$

A second useful decomposition is
$$
u=s\Omega w+rB_r,
$$
where
$$
B_r=s\left[\frac r{10}\Omega v+sP(\widehat w)\right].
$$
Again, $B_r$ is continuous and
$$
B_0=P(w).
$$

For the cubic correction, define
$$
T_\Delta(w,u,\tau)
=DT(w)u+\tau DT(u)w+\tau^2T(u).
$$
Homogeneity gives the exact identities
$$
\begin{aligned}
Q(w+\tau u)
&=Q(w)+\tau DQ(w)u+\tau^2Q(u),\\
T(w+\tau u)
&=T(w)+\tau T_\Delta(w,u,\tau).
\end{aligned}
$$

Consequently,
$$
\begin{aligned}
C_r(w+\tau u)
=C_r(w)+\tau\big[
&u+rDQ(w)u+r\tau Q(u)\\
&+r^2T_\Delta(w,u,\tau)\big].
\end{aligned}
$$

Using the decomposition $u=s\Omega w+rB_r$ in the quadratic derivative and applying (4) yields
$$
DQ(w)u
=s\big[\Omega Q(w)-P(w)\big]
+rDQ(w)B_r.
$$
The term $-rsP(w)$ produced here cancels the corresponding term in the first decomposition of $u$.

Collecting terms and using $r^2=10\tau$ gives (6), with the explicit remainder
$$
\begin{aligned}
E_r(w)={}&A_r+10DQ(w)B_r+rQ(u)\\
&+10\big[T_\Delta(w,u,\tau)-s\Omega T(w)\big].
\end{aligned}
$$

Every quantity on the right is globally continuous in scale and state. In particular, this formula defines $E_r$ at $r=0$ without dividing by a vanishing power of $r$.

Evaluating at zero gives
$$
\begin{aligned}
E_0(w)
={}&\Omega^2w-10H(w)P(w)
+10DQ(w)P(w)\\
&+10\big[DT(w)\Omega w-\Omega T(w)\big].
\end{aligned}
$$
Equation (5) reduces this expression to
$$
E_0(w)=\Omega^2w+10\mathcal R(w),
$$
as claimed.

The polynomial identities therefore yield an exact discrete-time representation with a continuous scaled remainder. This is the property needed to transfer the limiting drift inequalities to small positive scales.

**Declaration trace.** `quadPart`, `threeForm`, `cubicPart`, `quad_spin`, `cubic_balance`, `pulseChange`, `cubeChange`, `correction`, `kickTerm`, `chartRemainder`, `correction_identity`, `normal_update`, `chartRemainder_zero`, `chartSpeed_inverse`, `NormalForm`, and `concrete_normal`.

## 8. Three coordinates that reveal the drift

Define the resonant phase variables by
$$
K+iJ=-i\overline U^3W.
$$
They are invariant under the common rotation generated by $\Omega$, because the frequency-three rotation of $W$ cancels the rotation of $\overline U^3$.

Taking squared absolute values gives
$$
K^2+J^2=I^3L.
\tag{8}
$$

Consider the three real polynomial observables
$$
X=11I+L-12,\qquad Y=L-I,\qquad J.
$$
The first measures a weighted deviation of the two squared amplitudes from their target values. The second measures their difference. The third describes the relative phase near the desired resonant configuration.

Why eleven? Linearizing the amplitude drifts below in $(I-1,L-1)$ gives rows $(1/2,1/2)$ and $(27/2,-9/2)$. The eigenvalues $-2\pm\sqrt{13}$ have opposite signs. The integer combinations $X,Y$ simplify the signs on the boundary of a square. The transformed rows are $(5/3,-2/3)$ and $(2/3,-17/3)$. The diagonal entries dominate in magnitude, so the drift points out through both $X$ faces and in through both $Y$ faces once we control the error. Section 9 gives the quantitative bounds.

### Exact scaled changes

For each $f\in\{X,Y,J\}$, there exists a globally continuous function $g_f(r,w)$ such that, whenever
$$
0<r\le1/20,\qquad \|w\|_\infty\le3,
$$
equation (6) implies
$$
f(C_r(T_r(w)))-f(C_r(w))
=\tau^2g_f(r,w).
\tag{9}
$$

To establish this, write
$$
z=C_r(w),\qquad
v_r=s_r(w)\Omega z+\tau E_r(w).
$$
Since $f$ is polynomial, there exists a polynomial remainder $R_f$ satisfying the exact finite expansion
$$
f(z+\tau v_r)
=f(z)+\tau Df(z)v_r
+\tau^2R_f(z,v_r,\tau).
$$

Rotational invariance gives
$$
Df(z)\Omega z=0.
$$
Hence
$$
Df(z)v_r=\tau Df(z)E_r(w)
$$
and one may take
$$
g_f(r,w)=Df(C_r(w))E_r(w)
+R_f(C_r(w),v_r,\tau).
$$

This expression is continuous through zero scale. Since $C_0(w)=w$, $s_0(w)=1$, and $\tau=0$ at $r=0$,
$$
g_f(0,w)
=Df(w)E_0(w)
+\frac12D^2f(w)[\Omega w,\Omega w].
$$

### Computing the limiting drifts

Differentiating the rotational invariance of $f$ twice along the linear flow gives
$$
D^2f(w)[\Omega w,\Omega w]+Df(w)\Omega^2w=0.
$$
Combining this with (7) gives the convenient formula
$$
g_f(0,w)
=\frac12Df(w)\Omega^2w
+Df(w)\big[10\mathcal R(w)\big].
$$

The first term accounts for the net discrete-time damping. The second measures the contribution of the resonant cubic interaction.

For the two squared amplitudes, the resulting limiting drifts are
$$
d_I=K-I,\qquad d_L=9K-9L.
$$
Indeed, $\Omega^2$ acts as multiplication by $-1$ on $U$ and by $-9$ on $W$. The cubic contributions follow from
$$
\begin{aligned}
2\operatorname{Re}\big(\overline U\,10\mathcal R_1\big)&=K,\\
2\operatorname{Re}\big(\overline W\,10\mathcal R_2\big)&=9K.
\end{aligned}
$$

Taking the indicated linear combinations gives
$$
d_X=11d_I+d_L,\qquad d_Y=d_L-d_I.
$$

For the phase equation, write $Z_{\rm ph}=K+iJ$. Differentiation along $10\mathcal R$ gives
$$
\begin{aligned}
DZ_{\rm ph}(w)\big[10\mathcal R(w)\big]
={}&\frac{5i}{2}(L-I)Z_{\rm ph}\\
&+\frac32 I^2L+\frac92 I^3.
\end{aligned}
$$
Its imaginary part is
$$
\frac52(L-I)K.
$$
The contribution of $\tfrac12\Omega^2w$ to the phase drift is $-6J$, since the phase polynomial is cubic in the first oscillator and linear in the second.

The three limiting drifts are therefore
$$
\begin{aligned}
d_X&=20K-11I-9L,\\
d_Y&=8K+I-9L,\\
d_J&=-6J+\frac52YK.
\end{aligned}
\tag{10}
$$

At
$$
I=L=K=1,\qquad J=0,
$$
all three limiting drifts vanish. The normalization $r^2=10\tau$ makes the resonant contributions balance the extragradient damping at precisely this configuration.

The proof next examines a neighborhood of that balance.

**Declaration trace.** `phaseK`, `phaseJ`, `phase_identity`, `devX`, `devY`, `driftX`, `driftY`, `driftJ`, `ScaledDrift`, `scaled_of_normal`, `scaled_X`, `scaled_Y`, `scaled_J`, and `chart_of_normal`.

## 9. A region with precisely one exit direction

Let
$$
\rho=10^{-4}.
$$
Consider the closed region
$$
K\ge\frac12,\qquad
|X|\le\rho,\quad |Y|\le\rho,\quad |J|\le\rho.
\tag{11}
$$

Solving for the squared amplitudes gives
$$
I-1=\frac{X-Y}{12},\qquad
L-1=\frac{X+11Y}{12}.
$$
Both deviations have absolute value at most $\rho$.

### Controlling the phase variable

Equation (8) implies the useful linearization
$$
K=1+\frac{3(I-1)+(L-1)}2+\varepsilon,
\qquad |\varepsilon|\le\rho/100.
\tag{12}
$$

A direct algebraic estimate establishes this bound without differentiating a square root. Put
$$
b=\frac{I(I+L)}2.
$$
Then
$$
\begin{aligned}
b^2-K^2
&=\frac{I^2(I+L)^2}{4}-I^3L+J^2\\
&=\frac{I^2(L-I)^2}{4}+J^2\\
&\le2\rho^2,
\end{aligned}
$$
where the last inequality uses $I^2\le4$, $|L-I|\le\rho$, and $|J|\le\rho$.

Since $I,L\ge1-\rho$, we have $b\ge1/2$. Together with $K\ge1/2$, this gives $b+K\ge1$. Therefore
$$
0\le b-K\le2\rho^2.
$$

Expanding $b$ around $I=L=1$ gives
$$
\begin{aligned}
b={}&1+\frac{3(I-1)+(L-1)}2\\
&+\frac{(I-1)\big[(I-1)+(L-1)\big]}2.
\end{aligned}
$$
The last term has absolute value at most $\rho^2$. Hence
$$
\left|K-1-\frac{3(I-1)+(L-1)}2\right|
\le3\rho^2\le\frac{\rho}{100},
$$
which proves (12).

### Signs of the limiting drifts

Substitution into (10) yields
$$
\begin{aligned}
d_X&=\frac53X-\frac23Y+20\varepsilon,\\
d_Y&=\frac23X-\frac{17}3Y+8\varepsilon.
\end{aligned}
$$

At $X=\rho$,
$$
d_X\ge
\left(\frac53-\frac23-\frac{20}{100}\right)\rho
=\frac45\rho>0.
$$
At $X=-\rho$, the symmetric estimate gives $d_X<0$.

Thus $d_X$ points strictly outward at both $X$-faces.

At $Y=\rho$,
$$
d_Y\le
\left(\frac23-\frac{17}3+\frac8{100}\right)\rho<0.
$$
At $Y=-\rho$, the symmetric estimate gives $d_Y>0$.

Thus $d_Y$ points strictly inward at both $Y$-faces.

Equation (12) also gives
$$
\frac12<K<2.
$$
Consequently,
$$
\left|\frac52YK\right|\le5\rho.
$$
At $J=\rho$,
$$
d_J\le-6\rho+5\rho=-\rho<0,
$$
and at $J=-\rho$,
$$
d_J\ge6\rho-5\rho=\rho>0.
$$
The phase drift therefore points strictly inward at both $J$-faces.

Throughout the region, the additional inequalities
$$
K>\frac12,\qquad
\|w\|_\infty<3,\qquad
I>\frac14
$$
hold strictly. The norm bound follows directly from $I,L\le1+\rho<2$.

### Transferring the signs to positive scales

For positive $r$, impose the observable restrictions on $C_r(w)$, retaining the physical norm bound on the original state.

Write
$$
\begin{aligned}
X_r(w)&=X(C_r(w)),\\
Y_r(w)&=Y(C_r(w)),\\
J_r(w)&=J(C_r(w)),\\
K_r(w)&=K(C_r(w)).
\end{aligned}
$$
Define the side constraints by
$$
\mathcal P_r(w)\iff
\begin{cases}
\|w\|_\infty\le3,\\
K_r(w)\ge1/2,\\
|Y_r(w)|\le\rho,\\
|J_r(w)|\le\rho.
\end{cases}
$$
The $X$-constraint is kept separate because this coordinate governs exit.

The required uniform one-step assertion is that there exists a positive scale bound such that, for every sufficiently small positive $r$, whenever
$$
\mathcal P_r(w)
\quad\text{and}\quad
|X_r(w)|\le\rho,
$$
the following conclusions hold:
$$
\begin{aligned}
&\|w\|_\infty\le3,\qquad I(w)\ge1/4,\\
&\mathcal P_r(T_r(w)),\\
&X_r(w)=-\rho\ \Longrightarrow\
X_r(T_r(w))<-\rho,\\
&X_r(w)=\rho\ \Longrightarrow\
X_r(T_r(w))>\rho.
\end{aligned}
\tag{13}
$$

The first line gives the physical bounds needed for the game embedding. The second preserves every side constraint. The final two lines guarantee strict departure after a touch of either $X$-face.

The dependence of the admissible region on $r$ requires some care. The following compactness argument establishes uniformity.

Suppose that (13) failed for arbitrarily small positive $r$. There would be a sequence $r_k\downarrow0$, with $r_k\le1/20$, and admissible states $w_k$ violating one of the conclusions. Passing to a subsequence, we may assume the same conclusion fails throughout.

All the $w_k$ lie in the compact radius-three box. A further subsequence converges to some $w_*$. Joint continuity of the chart and
$$
C_0(w_*)=w_*
$$
imply that $w_*$ satisfies the limiting constraints (11).

Furthermore,
$$
T_{r_k}(w_k)\longrightarrow w_*,
$$
because the update is jointly continuous and $T_0$ is the identity.

The strict limiting inequalities
$$
\|w_*\|_\infty<3,\qquad
I(w_*)>1/4,\qquad
K(w_*)>1/2
$$
exclude violations of the corresponding physical and phase bounds for sufficiently large $k$.

Consider next the upper $Y$-constraint. If
$$
Y(w_*)<\rho,
$$
continuity already ensures
$$
Y_{r_k}(T_{r_k}(w_k))<\rho
$$
eventually. If instead $Y(w_*)=\rho$, the strict limiting drift gives
$$
g_Y(0,w_*)=d_Y(w_*)<0.
$$
Continuity of $g_Y$ preserves this sign for large $k$. By the exact identity (9),
$$
Y_{r_k}(T_{r_k}(w_k))
=Y_{r_k}(w_k)+\tau_k^2g_Y(r_k,w_k)
\le\rho.
$$
The lower $Y$-constraint and both $J$-constraints follow by the same argument with the appropriate signs.

Finally, if $X_{r_k}(w_k)=\rho$, then $X(w_*)=\rho$, so
$$
g_X(0,w_*)=d_X(w_*)>0.
$$
For large $k$, equation (9) and $\tau_k^2>0$ give
$$
X_{r_k}(T_{r_k}(w_k))>\rho.
$$
The lower $X$-face is analogous.

Every possible violation leads to a contradiction. This establishes (13) uniformly for all sufficiently small positive $r$.

The Lean proof implements the same compactness principle through local neighborhood statements, closedness of the admissible constraints, and a uniform neighborhood of zero.

**Declaration trace.** `phase_linear`, `TrapBox`, `BoxSigns`, `limiting_box_signs`, `InSides`, `StepClaims`, `closed_sides_box`, `near_closed_imp`, `near_inward`, `near_outward`, `near_step_claims`, and `uniform_at_zero`.

## 10. Connectedness supplies an infinite trajectory

Consider the continuous path of initial conditions
$$
\gamma(s)=(s,0,0,s),
\qquad \frac9{10}\le s\le\frac{11}{10}.
$$
At scale zero,
$$
I=L=s^2,\qquad K=s^4,\qquad J=Y=0,
\qquad X=12(s^2-1).
$$

The path satisfies every side constraint strictly. In particular,
$$
s^4\ge(9/10)^4>1/2.
$$
Its two endpoints lie strictly beyond opposite $X$-faces:
$$
X(\gamma(9/10))<-\rho,\qquad
X(\gamma(11/10))>\rho.
$$

Joint continuity of the chart and compactness of the parameter interval preserve these properties for all sufficiently small positive $r$. Combining this scale bound with the one from Section 9 and, if necessary, reducing it to at most $1/20$, obtain a single $\delta>0$ for which all the required conclusions hold whenever
$$
0<r<\delta.
$$

Fix such an $r$. Define
$$
f_t(s)=X\big(C_r(T_r^t(\gamma(s)))\big).
$$
For every finite $t$, this is a continuous function of $s$. The globally continuous clipped recursion ensures this even for parameters whose trajectories have already left the working region.

Let
$$
\mathcal I=[9/10,11/10].
$$
Define the upper exit set by
$$
\mathcal E_+
=\left\{s\in\mathcal I:
\exists t\in\mathbb N,\ 
f_t(s)>\rho,\ 
\forall k<t,\ f_k(s)>-\rho
\right\},
$$
and the lower exit set by
$$
\mathcal E_-
=\left\{s\in\mathcal I:
\exists t\in\mathbb N,\ 
f_t(s)<-\rho,\ 
\forall k<t,\ f_k(s)<\rho
\right\}.
$$

Each set is relatively open because membership has a finite witness involving strict inequalities between continuous functions.

The sets are disjoint. If both exits occurred for the same parameter, the earlier exit would contradict one of the preceding inequalities required by the later exit. Simultaneous opposite exits are impossible.

Both sets are nonempty by the endpoint conditions at $t=0$.

A connected interval cannot be covered by two disjoint nonempty relatively open sets. Some parameter
$$
s^*\in\mathcal I
$$
therefore belongs to neither exit set.

Let
$$
w_t=T_r^t(\gamma(s^*)).
$$

We claim that
$$
\mathcal P_r(w_t)
\quad\text{and}\quad
|X_r(w_t)|<\rho
$$
hold for every $t$.

The initial side constraints hold by construction. Suppose inductively that the side constraints hold at time $t$ and that all preceding $X$-values are strictly between the two faces.

A strict exit at time $t$ would establish membership in the corresponding exit set. Hence
$$
-\rho\le X_r(w_t)\le\rho.
$$
The one-step conclusions (13) now apply and preserve the side constraints at time $t+1$.

If $X_r(w_t)=\rho$, the outward implication gives
$$
X_r(w_{t+1})>\rho.
$$
All preceding values, including the boundary value at time $t$, are strictly above $-\rho$. This would establish membership in $\mathcal E_+$.

Similarly, if $X_r(w_t)=-\rho$, the next step would establish membership in $\mathcal E_-$.

Both possibilities are excluded. Thus
$$
|X_r(w_t)|<\rho,
$$
which completes the induction.

Applying the physical bounds in (13) at every time gives
$$
\|w_t\|_\infty\le3,\qquad
p_t^2+q_t^2\ge1/4
\qquad\forall t\in\mathbb N.
$$

We have proved the uniform dynamical assertion
$$
\boxed{
\exists\delta>0\quad
\forall r\in(0,\delta)\quad
\exists(w_t)_{t\ge0}
\quad
\begin{cases}
w_{t+1}=T_r(w_t),\\
\|w_t\|_\infty\le3,\\
p_t^2+q_t^2\ge1/4
\end{cases}
\quad\forall t.
}
$$

This argument supplies one initialization for the entire infinite horizon. The exact one-step inequalities prevent the accumulation of approximation errors over time.

**Declaration trace.** `exitSet`, `exitSet_open`, `path_no_exit`, `continuous_oscRun`, `osc_trapped_of_exit`, `entry`, `entry_side`, `entry_left`, `entry_right`, `near_entry_sides`, and `trapping_of_chart`.

## 11. Fixing the game before the step

The uniform scale bound $\delta>0$ has been obtained independently of the economic parameters and the eventual step.

Given any $0<\zeta<1$, choose a rational number $a$ satisfying
$$
0<a<\frac{1-\zeta}{1000}.
$$
Define the positive real number
$$
b=\min\{\delta,a/10\}.
$$
Then choose a rational number $e$ satisfying
$$
0<e<\frac{b^2}{100}.
$$

The two rational choices exist by density of the rationals in the reals. The auxiliary bound $b$ need not be rational.

These choices satisfy
$$
0<a,e\le10^{-3},
\qquad
12a\le1-\zeta.
$$
They therefore guarantee the parameter bounds, admissible stopping probabilities, and strict payoff bound established earlier.

Because $a,e$ and all coefficients in the matrix formulas are rational, every entry of $R$ and $S$ is rational.

**The game is now fixed.**

For $\eta\ge4$, use the pure-strategy two-cycle from Section 5. Its squared separation from equilibrium is $3/2$.

For $0<\eta<4$, set
$$
r=\sqrt{10\eta e},\qquad c=\frac ra.
$$
Then
$$
r^2=10\eta e<40e<\frac{40}{100}b^2<b^2.
$$
It follows that
$$
0<r<b\le\delta,\qquad
r<\frac a{10},\qquad
0<c<\frac1{10}.
$$
Also,
$$
r<\frac a{10}\le\frac1{10000}<\frac1{20}.
$$

All hypotheses of the normalized trapping argument and the exact game embedding are satisfied. Choose the trajectory supplied by Section 10 and define
$$
z_t=\Phi_c(w_t).
$$
Section 6 establishes that this is an actual extragradient orbit for the fixed game and the selected step $\eta$.

Equation (1) gives
$$
\begin{aligned}
\|z_t-(o,o)\|_2^2
&=c^2\left(\frac{p_t^2+q_t^2}{20}
+\frac{m_t^2+n_t^2}{36}\right)\\
&\ge\frac{c^2}{80}\\
&=\frac1{80}\left(\frac ra\right)^2\\
&=\frac{\eta e}{8a^2}>0
\end{aligned}
$$
for every $t$.

The separation bound may therefore be taken to be
$$
d_\eta=
\begin{cases}
\displaystyle\frac{\eta e}{8a^2},&0<\eta<4,\\[6pt]
\displaystyle\frac32,&\eta\ge4.
\end{cases}
$$

### An illustrative choice of stopping probabilities

Take $\zeta=1/2$ and $a=1/4000$. The four row stopping probabilities are
$$
\frac1{4006}(4002,4000,3994,4004).
$$
Every column has these same four entries.

Choose any positive rational $e$ below the bound established above. This gives an admissible instance with stopping probabilities close to one and a unique equilibrium assigning probability $1/4$ to each action.

The large-step cycle is explicit. The small-step adverse initialization is selected by connectedness. The numerical illustration specifies the stopping matrix, while the admissible payoff parameter $e$ still depends on the existential compactness bound.

### Failure of the common-step guarantee

Suppose the constructed game admitted a positive common step with convergence from every feasible start.

For that step, the preceding construction supplies a feasible initial profile and an actual orbit whose squared distance from $(o,o)$ is bounded below by $d_\eta>0$ at every iteration.

Any convergent orbit from the same initial profile must coincide with this orbit by uniqueness. Any saddle to which it converges must equal $(o,o)$ by saddle uniqueness. Convergence would then force the squared distance to tend to zero, contradicting the lower bound.

Hence the game admits no common constant step with the proposed guarantee.

The principal dependency chain is
$$
\begin{gathered}
\texttt{concrete\_normal}
\ \Longrightarrow\ \texttt{chart\_of\_normal}
\ \Longrightarrow\ \texttt{trapping\_of\_chart}\\
\Longrightarrow\ \texttt{separation\_of\_trapping}
\ \Longrightarrow\ \texttt{common\_fails}.
\end{gathered}
$$

The declarations `fails_of_trapping`, `fails_of_normal`, and `rational_counterexamples` package the failure of the common-step guarantee. The stronger declaration `separated_counterexamples` combines existence of separated orbits for every positive step with uniqueness of the saddle.

Finally, `resolution` specializes to $\zeta=1/2$, which suffices to negate `RatioEG.UniversalGuarantee`. $\square$

## 12. Attribution, scope, and limitations

The motivating question is attributed to Constantinos Daskalakis, Dylan J. Foster, and Noah Golowich, [*Independent Policy Gradient Methods for Competitive Reinforcement Learning*](https://arxiv.org/pdf/2101.04233#page=10), NeurIPS 2020, arXiv version 2021, §5.1, equation (11), and Open Problem 1, pp. 9–10.

This exposition reconstructs the supplied counterexample and proof for the stated FE-271 working formulation.

Two interpretive choices determine the conclusion.

**Stopping probabilities.** The denominator represents the probability of stopping under the current mixed profile. If a primitive matrix $C$ instead records continuation probabilities, the expected cumulative payoff under stationary play has denominator
$$
1-x^\top Cy=x^\top(\mathbf1\mathbf1^\top-C)y.
$$
The corresponding stopping matrix and its admissibility conditions must then be translated accordingly.

**Step size and initialization.** The step is common to both players, constant over time, and selected after the game is known but before initialization. The counterexample fixes a single game and supplies an adverse initialization for each positive step.

The result leaves open guarantees involving initialization-dependent steps, adaptive steps, unequal player steps, or convergence of averaged strategies. It does not establish failure at the endpoint $\zeta=1$, where the stopping matrix is constant. Nor does it assert that adverse initializations have positive measure.

The construction establishes rational existence without supplying a numerical value for the compactness threshold $\delta$. Its small-step conclusion is therefore an existence proof. In particular, the proof does not provide a fully numerical choice of the payoff parameter $e$ or an explicit formula for the adverse small-step initialization.

The mathematical argument uses exact polynomial identities, continuity, compactness, and connectedness. It requires no simulation.

The central quadratic cancellation, cubic balance, phase identity, rotational invariance, limiting drift formulas, and linearized face formulas were independently checked using exact integer polynomial coefficient arithmetic after clearing denominators.

The declaration references identify the corresponding supplied Lean source. The source defines the quotient-rule expressions directly and establishes the projection characterization and conditional uniqueness results used in the argument. The standard calculus and compactness arguments in Section 4 explain the remaining correspondence with the economic formulation.

An offline replay checked the submitted Lean file and its theorem dependencies. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The economic interpretation requires a separate review. No Comparator replay or human sign-off is recorded here.

---

## Appendix A. The cubic polynomial certificate

The polynomial correction used in Section 7 is
$$
C_r(w)=w+rQ(w)+r^2T(w),
\qquad w=(p,q,m,n),
$$
with
$$
Q(w)=
\begin{pmatrix}
\displaystyle\frac{p^2-q^2}{3}+\frac{m^2-n^2}{7}\\[5pt]
\displaystyle\frac{pq}{3}+\frac{mn}{21}\\[5pt]
\displaystyle-\frac{9(p^2-q^2)}{25}+\frac{m^2-n^2}{3}\\[5pt]
\displaystyle-\frac{27pq}{25}+\frac{mn}{3}
\end{pmatrix}.
$$

Write
$$
T(w)=\frac1{50400}
\begin{pmatrix}
T_1(w)\\T_2(w)\\T_3(w)\\T_4(w)
\end{pmatrix}.
$$

The four integer-coefficient cubic polynomials are
$$
\begin{aligned}
T_1(w)={}&-4200p^3+4920pqn+5250pn^2\\
&-1750qmn-5175m^3-675mn^2,
\end{aligned}
$$
$$
\begin{aligned}
T_2(w)={}&-2400p^2n+4680pqm-1750pmn-4200q^3\\
&+2400q^2n+5250qm^2-1725m^2n-2025n^3,
\end{aligned}
$$
$$
\begin{aligned}
T_3(w)={}&-1512p^3+1890p^2m+5670pqn-23247pm^2\\
&+23247pn^2-2646qmn-4200m^3,
\end{aligned}
$$
and
$$
\begin{aligned}
T_4(w)={}&18144p^2q+5670pqm-21546pmn+7560q^3\\
&+1890q^2n-5103qm^2+5103qn^2-4200n^3.
\end{aligned}
$$

For direct verification in real coordinates, the resonant field is
$$
\mathcal R(w)=
\begin{pmatrix}
\displaystyle-\frac{Iq}{12}
+\frac{(p^2-q^2)n-2pqm}{20}\\[7pt]
\displaystyle\frac{Ip}{12}
-\frac{(p^2-q^2)m+2pqn}{20}\\[7pt]
\displaystyle\frac9{20}(q^3-3p^2q)-\frac{Ln}{4}\\[7pt]
\displaystyle\frac9{20}(p^3-3pq^2)+\frac{Lm}{4}
\end{pmatrix},
$$
where
$$
I=p^2+q^2,\qquad L=m^2+n^2.
$$

Substitution into
$$
DQ(w)\Omega w-\Omega Q(w)+P(w)
$$
gives the zero vector of quadratic polynomials.

Likewise, substitution into
$$
DQ(w)P(w)-H(w)P(w)
+DT(w)\Omega w-\Omega T(w)-\mathcal R(w)
$$
gives the zero vector of cubic polynomials.

For coefficient-by-coefficient verification, the first residual can be multiplied by $525$ and the second by $252000$ to clear all denominators.

The Lean source represents $Q$ through the diagonal of a bilinear expression and $T$ through the diagonal of a trilinear expression. This representation permits the required first variations and finite polynomial expansions to be established directly by ring identities.

**Declaration trace.** `slopeQuad`, `quadPart`, `threeForm`, `cubicPart`, `slopeCube`, `quad_expand`, `cubic_expand`, `quad_spin`, `cubic_balance`, and `resonant`.
