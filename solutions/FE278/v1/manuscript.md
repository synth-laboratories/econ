# Optimal two-entry bundling under small smooth perturbations

FE278 · v1 · Human technical review pending

## Abstract

Starting from any joint density, can arbitrarily small changes in its values and first derivatives force every optimal monopoly menu to be arbitrarily large? No. Every admissible joint density at distance strictly below $1/2000$ from $f(a,b)=45/(1+4a+4b)^3$ in the stated $C^1$ norm has an exactly optimal menu with two entries. The entries are the grand bundle at a density-specific price in $[9/20,23/50]$ and the outside option. The proof compares the bundle with every feasible Borel mechanism, including randomized allocations. A single price balances the combined weight on two edges of the valuation square. A bounded transfer within the sale region then balances the two edges separately, even under asymmetric perturbations.

## Prior work

Patrick Lahr, Axel Niemeyer and Marek Pycia establish a density result for complex menus under uniform convergence in *Complex Menus in Discriminatory Pricing*. Their model is in [§2](https://arxiv.org/pdf/2611.07128v1), and their question about stronger topologies appears in [Remark 3, p. 16](https://arxiv.org/pdf/2611.07128v1#page=16).

The revenue identity and the assignment of interior weight to boundaries have precedents in Alejandro Manelli and Daniel Vincent, [equation (1) and §6](https://kylewoodward.com/blog-data/pdfs/references/manelli%2Bvincent-journal-of-economic-theory-2006A.pdf#page=5). Constantinos Daskalakis, Alan Deckelbaum and Christos Tzamos give general optimality and bundling criteria in [Theorems 3–5](https://www.math.toronto.edu/~mccann/1855/papers/DaskalakisDeckelbaumTzamosECMA17.pdf#page=18). Yiannis Giannakopoulos and Elias Koutsoupias split interior weight and balance a bundle price under independence in their [bundling calculation, PDF p. 8](https://arxiv.org/pdf/1510.03399#page=8).

A close comparison is the analysis of symmetric strictly regular joint densities by Yi-Chun Chen and Zhengqing Gui, which permits dependence. See their [boundary calculation](https://arxiv.org/pdf/2506.06763v5#page=14) and [Corollary 7](https://arxiv.org/pdf/2506.06763v5#page=24). The neighborhood below includes asymmetric and dependent densities. The proof uses the symmetric center to obtain bounds for both edges, then corrects the separate edge masses at the price selected for the perturbed density.

[Prior work](review/prior.md)

## Model and theorem

Write $S=[0,1]^2$ and $z=(a,b)$. Integrals on $S$ use two-dimensional Lebesgue measure, denoted by $dz$. One zero-cost seller offers two goods to one risk-neutral additive buyer. A mechanism consists of Borel maps $x:S\to S$ and $t:S\to[0,\infty)$. The coordinates of $x$ are marginal allocation probabilities. For every true type $z$ and every report $r$ in $S$, feasibility requires

$$
z\cdot x(z)-t(z)\ge z\cdot x(r)-t(r),
\qquad
z\cdot x(z)-t(z)\ge 0.
$$

These are weak incentive compatibility and individual rationality. The rules apply throughout the closed square. Revenue is $\operatorname{Rev}_g(x,t)=\int_S tg\,dz$. Menu size counts the distinct pairs $(x(z),t(z))$ assigned anywhere on $S$, with the outside option $((0,0),0)$ included once.

Let $D$ be the nonnegative densities of mass one that are $C^1$ in the interior, with the density and its true first partial derivatives extending continuously to $S$. Use those extensions for boundary values and in the norm

$$
\|h\|=\sup_S|h|+\sup_S|\partial_1h|+\sup_S|\partial_2h|.
$$

**Theorem.** The density $f(a,b)=45/(1+4a+4b)^3$ belongs to $D$. For every $g\in D$ satisfying $\|g-f\|<1/2000$, there exists a price $p\in[9/20,23/50]$ such that the mechanism assigning $((1,1),p)$ when $a+b\ge p$ and $((0,0),0)$ when $a+b<p$ maximizes revenue over all feasible mechanisms. Its menu size is exactly two.

The open set is relative to $D$ in the given norm and contains $f$. Taking $k=2$, this $f$, and $\varepsilon=1/2000$ refutes the universal statement in the question. For each admissible $g$ in that ball there is an exact maximizer whose menu size is two.

## Proof

### Normalization and uniform bounds

Set $H(a,b)=1+4a+4b$. On $S$ it lies in $[1,9]$, so the formula for $f$ is smooth on an open set containing $S$. Integrating the reciprocal cube gives

$$
\int_0^1 f(a,b)\,da
=\frac{45}{8}\bigl((1+4b)^{-2}-(5+4b)^{-2}\bigr).
$$

The antiderivative of $(c+4b)^{-2}$ is $-1/[4(c+4b)]$. Hence the mass is

$$
\int_S f\,dz
=\frac{45}{32}\left(1-\frac25+\frac19\right)=1.
$$

Both partials are $-540/H^4$. For a general density define the interior weight

$$
w_g(a,b)=3g(a,b)+a\,\partial_1g(a,b)+b\,\partial_2g(a,b).
$$

At the center the numerator of $w_f$ over $H^4$ is $135H-540(a+b)=135$. Thus

$$
w_f=\frac{135}{H^4},
\qquad
\frac{5}{243}\le w_f\le135.
$$

For $g$ in the stated ball, let $\eta_0,\eta_1,\eta_2$ be the three suprema in $\|g-f\|$. Everywhere on the closed square,

$$
|g-f|\le\frac1{2000},
\qquad
|w_g-w_f|\le 3\eta_0+\eta_1+\eta_2\le\frac3{2000}.
$$

In particular, $g\ge45/9^3-1/2000>0$, and

$$
0<\frac5{243}-\frac3{2000}\le w_g\le136.
$$

The assumption $g\in D$ supplies its unit mass. The norm bounds control its levels and derivatives independently of that normalization.

### Revenue as a functional of utility

For a feasible mechanism write $u(z)=z\cdot x(z)-t(z)$. Incentive compatibility, applied in both directions, gives

$$
(z-r)\cdot x(r)\le u(z)-u(r)\le(z-r)\cdot x(z).
$$

On a coordinate slice, an increase from $s$ to $s'$ changes utility by an amount in $[0,s'-s]$. Every such slice is therefore $1$-Lipschitz and absolutely continuous, including slices on the edges. Individual rationality and nonnegative payments give $0\le u,t\le2$. At an interior differentiability point $s$ of a utility slice, let $X(s)$ be the allocation probability in the varying coordinate. The lower incentive bound makes $s$ a local minimum of the slice utility minus the linear function with slope $X(s)$. The derivative of the slice is therefore $X(s)$ almost everywhere. This uses the allocation actually assigned at the type, with weak inequalities sufficient even at ties.

For fixed $b\in(0,1)$, the fundamental theorem of calculus gives the difference of two values of $g(\cdot,b)$ as the integral of $\partial_1g(\cdot,b)$ between them. It first applies on interior subintervals and then extends to endpoints by continuity. Letting the fixed coordinate approach an edge gives the same identity there by uniform continuity on $S$. Thus the derivative traces have the usual one-sided interpretation at slice endpoints. The proof integrates by parts on slices with the fixed coordinate in $(0,1)$, which suffice for the square integral.

On a horizontal slice, $a\mapsto a g(a,b)$ is absolutely continuous, with derivative $g(a,b)+a\,\partial_1g(a,b)$ in the interior. The product rule with the utility slice gives

$$
\int_0^1 a g(a,b)x_1(a,b)\,da
=g(1,b)u(1,b)-\int_0^1(g+a\,\partial_1g)u\,da.
$$

The lower endpoint vanishes because of the factor $a$. Applying the same argument on vertical slices gives the top boundary term $g(a,1)u(a,1)$ and the interior term with $g+b\,\partial_2g$. The integrands are bounded and Borel, so Fubini applies on the full square. Adding both identities and using $t=z\cdot x-u$ yields

$$
\begin{aligned}
\operatorname{Rev}_g(x,t)
={}&\int_0^1 g(1,s)u(1,s)\,ds\\
&+\int_0^1 g(s,1)u(s,1)\,ds-\int_S w_g u\,dz .
\end{aligned}
\tag{1}
$$

The same slice calculation with the constant test function $1$, followed by the addition of $\int_S g\,dz=1$, gives the mass identity

$$
\int_S w_g\,dz
=1+\int_0^1 g(1,s)\,ds+\int_0^1 g(s,1)\,ds.
\tag{2}
$$

### A sufficient condition for bundling

Fix $0<p<1$ and write $A_p=\{(a,b)\in S:a+b\ge p\}$. The proposed bundle mechanism is Borel because $A_p$ is closed. Its truthful utility is $u_p(a,b)=\max(0,a+b-p)$. Every report offers utility either $0$ or $a+b-p$ to type $(a,b)$. Truthful reporting attains their maximum at every type, including a cutoff type who receives the bundle and has zero utility. Payments are nonnegative. The origin and $(1,1)$ receive the outside option and the bundle, respectively, and the mechanism has no other entries.

Suppose $w_g\ge0$ on $S$ and there are nonnegative bounded Borel weights $w_R,w_T$ on $S$ with $w_R+w_T=\mathbf 1_{A_p}w_g$. Define

$$
\begin{aligned}
m_R(s)&=\int_0^1 w_R(a,s)\,da, &
E_R(s)&=g(1,s)-m_R(s),\\
m_T(s)&=\int_0^1 w_T(s,b)\,db, &
E_T(s)&=g(s,1)-m_T(s).
\end{aligned}
$$

Assume that each $E_i$, for $i=R,T$, has zero integral on $[0,1]$ and that $\int_s^1 E_i(r)\,dr\ge0$ for every $s\in[0,1]$. These conditions imply optimality.

To see this, take any feasible competitor with utility $u$ and put $v=u_p-u$. Below the cutoff, $v=-u\le0$. On $A_p$, a move to the right edge or the top edge raises $u_p$ by the full change in the corresponding coordinate. The coordinate bound on $u$ therefore gives $v(a,b)\le v(1,b)$ and $v(a,b)\le v(a,1)$. Multiplying by the nonnegative weights and integrating yields

$$
\int_S w_g v\,dz
\le\int_0^1 m_R(s)v(1,s)\,ds
+\int_0^1 m_T(s)v(s,1)\,ds.
$$

By (1), the bundle’s revenue advantage is at least the sum of $\int_0^1 E_R(s)v(1,s)\,ds$ and $\int_0^1 E_T(s)v(s,1)\,ds$. Each edge restriction of $v$ is absolutely continuous and nondecreasing, since bundle utility on either edge is $1+s-p$ and the competitor’s utility increases by at most the coordinate increment. For either residual $E$, let $P(s)=\int_0^s E(r)\,dr$. This primitive is absolutely continuous, vanishes at both endpoints, and satisfies $P(s)=-\int_s^1 E(r)\,dr\le0$. With $V$ the corresponding edge restriction of $v$, integration by parts gives

$$
\int_0^1 E(s)V(s)\,ds=-\int_0^1 P(s)V'(s)\,ds\ge0.
$$

This proves the sufficient condition for all feasible competitors.

### Existence of a balancing price

For $p\in[0,1]$ put $F_g(p)=\int_{S\setminus A_p} w_g\,dz$. At a fixed second coordinate $s$, the excluded slice has upper endpoint $\max(0,p-s)$, with inclusion of the endpoint immaterial to the integral. For $p_1\le p_2$, the upper endpoint moves by at most $p_2-p_1$. Since $|w_g|\le136$, integrating across slices gives $|F_g(p_2)-F_g(p_1)|\le136(p_2-p_1)$.

At the center, integration in the first coordinate uses the antiderivative $-45/[4(1+4s+4a)^3]$ of $w_f(a,s)$. Consequently,

$$
F_f(p)=\frac{45}{4}\int_0^p
\bigl((1+4s)^{-3}-(1+4p)^{-3}\bigr)\,ds.
$$

Writing $D_p=1+4p$, the integral in this display is $(1-D_p^{-2})/8-pD_p^{-3}$. Simplifying gives

$$
F_f(p)=\frac{45p^2(3+4p)}{2(1+4p)^3}.
$$

The differences from one at the endpoints of the price interval are

$$
1-F_f(9/20)=\frac{41}{10976},
\qquad
F_f(23/50)-1=\frac{17117}{2863288}.
$$

Both exceed $3/2000$. Since the square has area one, the weight bound gives $|F_g(p)-F_f(p)|\le3/2000$. Thus $F_g(9/20)<1<F_g(23/50)$. Continuity supplies a price $p$ in the stated interval at which $F_g(p)=1$. Fix such a price.

### Diagonal assignment and a common reference

Initially assign the part of $w_g$ on $A_p$ with $a\ge b$ to the right and the part with $a<b$ to the top. Call these weights $W_R,W_T$. Write $e_R,e_T$ for the residuals obtained by using them in place of $w_R,w_T$. For $\ell(s)=\max(s,p-s)$ the slice formulas are

$$
\begin{aligned}
e_R(s)&=g(1,s)-\int_{\ell(s)}^1 w_g(a,s)\,da,\\
e_T(s)&=g(s,1)-\int_{\ell(s)}^1 w_g(s,b)\,db.
\end{aligned}
$$

The strict inequality in the top region can remove only the lower endpoint of a slice. The displayed integrals therefore apply to every $s\in[0,1]$. By Fubini and (2), the two residual masses sum to $F_g(p)-1=0$.

Evaluate both slice formulas at $f$ using this same price $p$. The two reference residuals agree by symmetry of $f$. Denote their common value by $R_p(s)$. Since $s+\ell(s)=\max(p,2s)$, the reciprocal fourth-power integral gives

$$
R_p(s)=\frac{225}{4(5+4s)^3}
-\frac{45}{4(1+4\max(p,2s))^3}.
$$

Each edge value of $g$ differs from its reference by at most $1/2000$, and each slice integral differs by at most $3/2000$ times its length. Thus for both $i=R,T$ and every $s$,

$$
|e_i(s)-R_p(s)|\le\frac1{500}.
\tag{3}
$$

Set $d=\int_0^1 e_R(s)\,ds$, so $\int_0^1 e_T(s)\,ds=-d$. Applying (3) to their difference gives $2|d|\le 2/500$. Only the reference density has been reflected in this estimate.

Three bounds on $R_p$ will control the corrected residuals. First, when $2s\le p$, the first term is at most $9/20$, and the second term being subtracted is at least

$$
\frac{45}{4(71/25)^3}=\frac{703125}{1431644}>\frac{49}{100}.
$$

It follows that $R_p(s)\le-1/25$ there, in particular throughout $[0,1/5]$. Second, when $p\le2s$, write

$$
R_p(s)=\frac{45}{4(5+4s)^3}(5-q(s)^3),
\qquad q(s)=\frac{5+4s}{1+8s}.
$$

The ratio $q$ is decreasing. For $a\le b$, the difference of cross products in the comparison $q(a)\ge q(b)$ is $36(b-a)$. On $[4/5,1]$, $q(s)^3\le(41/37)^3<7/5$, as $5\cdot68921<7\cdot50653$. The positive factor in the display is at least $45/(4\cdot9^3)=5/324$. Hence $R_p(s)\ge1/18$ throughout $[4/5,1]$.

Third, at every $s\in[0,1]$, either $R_p\le0$ throughout $[0,s]$ or $R_p\ge0$ throughout $[s,1]$. If $2s\le p$, the first conclusion follows from the low bound. If $2s>p$ and $q(s)^3\le5$, monotonicity of $q$ gives the second. If $2s>p$ and $q(s)^3>5$, the factorization gives a nonpositive value at each earlier point with $2r>p$, and the low bound covers the other earlier points.

### Transfer and tail inequalities

Use the two intervals $L=[1/4,9/20]$ and $J=[11/20,3/4]$, each of length $1/5$. Choose $(B,C)=(L,J)$ if $d\ge0$ and $(B,C)=(J,L)$ if $d<0$. Define the signed transfer and the new weights by

$$
Q(a,b)=25d\,\mathbf 1_B(a)\mathbf 1_C(b),
\qquad
w_R=W_R+Q,\qquad w_T=W_T-Q.
$$

The box $L\times J$ lies in the top part of the sale region, and $J\times L$ lies in the right part. In either box the coordinates sum to at least $4/5>p$, and the coordinate in $J$ is strictly larger. Their sum is at most $6/5$, so $H\le6$ there. Thus on both boxes

$$
w_g\ge \frac{135}{6^4}-\frac3{2000}
=\frac5{48}-\frac3{2000}>\frac1{20}\ge |Q|.
$$

The weight from which mass is removed stays nonnegative. The other weight increases, and their sum is unchanged everywhere. All of these weights are bounded and Borel.

Integrating $Q$ in its first coordinate gives $5d\,\mathbf 1_C(s)$. Integrating in its second gives $5d\,\mathbf 1_B(s)$. The corrected residuals are therefore

$$
E_R=e_R-5d\,\mathbf 1_C,
\qquad
E_T=e_T+5d\,\mathbf 1_B.
$$

Both have mass zero since each indicator integrates to $1/5$. For either corrected residual $E$ and any subinterval $I\subset[0,1]$, (3) bounds the integral of the initial deviation by $|I|/500$. The integral of the correction has absolute value at most $|d|\le1/500$. Hence

$$
\left|\int_I (E-R_p)\,ds\right|\le\frac1{250}.
\tag{4}
$$

For $s\le1/5$, the correction is zero on $[0,s]$. On that interval $E\le-1/25+1/500<0$, so zero mass gives $\int_s^1 E=-\int_0^s E\ge0$. For $s\ge4/5$, the correction is zero on $[s,1]$, where $E\ge1/18-1/500>0$.

For $1/5\le s\le4/5$, use the sign property of $R_p$. If it is nonpositive throughout $[0,s]$, its integral there is at most $-(1/5)(1/25)=-1/125$. By (4) and zero mass,

$$
\int_s^1 E=-\int_0^s E\ge\frac1{125}-\frac1{250}>0.
$$

If $R_p$ is nonnegative throughout $[s,1]$, its integral there is at least $(1/5)(1/18)=1/90$. Equation (4) gives $\int_s^1 E\ge1/90-1/250>0$. This proves the tail inequalities for both edges, at every $s$. The sufficient condition now gives exact optimality of the two-entry bundle.

## Economic interpretation and scope

The bundle earns $p\int_{A_p}g\,dz$. Its utility increases at the largest feasible rate in either coordinate throughout the sale region. That rate bound is what permits the same revenue comparison against outright sales and lotteries. The price equates the combined edge mass with the weight of the sale region. Reassigning some of that weight between the two edges makes the comparison valid separately on each of them when the density favors one direction.

The edge terms arise from integration by parts. The edges and cutoff line have zero probability under these densities, while feasible reporting rules and the menu count apply on those sets as well. The theorem provides one two-entry optimum per density in the stated relative neighborhood, with the price chosen for that density. It allows other maximizers and concerns exact revenue in the specified two-good environment.

## Lean correspondence and correction history

The model is encoded by `FE278.Density`, `FE278.densityDist`, and `FE278.Mechanism`. The price rule, menu count, and objective use `FE278.bundle`, `FE278.menuSize`, and `FE278.Maximizes`. In namespace `FE278`, the private source declarations `center_mass`, `slice_parts`, `revenue_parts`, and `weight_mass` give the normalization and integral identities. The declarations `cutoff_exists`, `surplus_close`, `transfer_split`, and `corrected_tails` construct the weights used by `bundling_certificate`. The public conclusions are `FE278.resolution` and `FE278.negative_answer`.

This is the initial version.
