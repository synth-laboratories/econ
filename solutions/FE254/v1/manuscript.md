# Why convex elicitation of conditional value at risk requires three reports

*Mathematical exposition · FE254*

## 1. The economic question

Consider a forecaster who privately knows the probability distribution of a future monetary payoff $Y$. A principal wants to learn the severity of the lower tail of that distribution. The principal can solicit a vector of real-valued reports and impose a loss that depends on the report and the realized payoff. The forecaster minimizes expected loss under their own beliefs.

How many real numbers must the principal solicit if the loss must be convex in the report?

The statistic of interest is conditional value at risk (CVaR). Fix a tail probability $\alpha\in(0,1)$. Write $x_+=\max\{x,0\}$, and define

$$
T(p)=\inf_{r\in\mathbb R}
\mathbb E_p\left[\frac{(r-Y)_+}{\alpha}-r\right].
$$

The sign convention treats $Y$ as a payoff. A deterioration in the average payoff in the worst $\alpha$ fraction of outcomes increases the risk measure.

The distribution class $\mathcal P$ consists of all probability laws on $\mathbb R$ with a continuous, everywhere strictly positive Lebesgue density and finite first absolute moment. Throughout, $p$ denotes both a law and its density.

A surrogate mechanism consists of a loss

$$
L:\mathbb R^d\times\mathbb R\longrightarrow\mathbb R
$$

and a link $\psi:\mathbb R^d\to\mathbb R$. Its expected loss under belief $p$ is

$$
R_p(u)=\int_{\mathbb R}p(y)L(u,y)\,dy.
$$

The loss must be jointly Borel measurable and convex and lower semicontinuous in $u$ for each outcome. For every $p\in\mathcal P$, the function $y\mapsto p(y)L(u,y)$ must be Lebesgue integrable at every report $u$, and $R_p$ must attain its minimum. Exact indirect elicitation requires

$$
u\in\arg\min_v R_p(v)
\quad\Longrightarrow\quad
\psi(u)=T(p).
$$

The same link must work for every belief and every optimal report. There is no regularity restriction on the link. The coordinates of the report may have any economic interpretation or none at all.

**Theorem.** For every $\alpha\in(0,1)$, the minimum report dimension under these assumptions is exactly three.

The lower bound is the substantive difficulty. Two natural statistics characterize the relevant tail, namely its boundary quantile and its truncated first moment. The proof shows that two-dimensional convex incentives capable of identifying these statistics would have to satisfy additional global restrictions that are mutually inconsistent.

## 2. The target and its identifying statistics

Define the lower-tail mass and signed first moment at a cut $q$ by

$$
F_p(q)=\int_{-\infty}^{q}p(y)\,dy,
\qquad
M_p(q)=\int_{-\infty}^{q}yp(y)\,dy.
$$

The moment assumption makes both quantities finite. The cumulative distribution function is continuous, strictly increasing, and converges to zero and one at the respective ends of the real line. Continuity and the limiting values follow by dominated convergence. Strict monotonicity follows from the positivity of the density on every nonempty open interval.

Thus there is a unique $q_p$ satisfying

$$
F_p(q_p)=\alpha.
$$

To calculate the target, introduce the scaled threshold objective

$$
H_p(a,s)=
\mathbb E_p\left[\frac{(a-sY)_+}{\alpha}-a\right].
$$

This objective is finite for every $a,s\in\mathbb R$, since

$$
(a-sY)_+\leq |a|+|s||Y|.
$$

For arbitrary real $a,s,q,y$,

$$
(a-sy)_+\geq (a-sy)\mathbf 1_{\{y\leq q\}}.
$$

Equality holds when $a=sq$ and $s\geq0$. Integrating gives

$$
H_p(a,s)\geq
\frac{aF_p(q)-sM_p(q)}{\alpha}-a.
$$

Taking $q=q_p$ yields

$$
H_p(a,s)\geq -\frac{sM_p(q_p)}{\alpha}.
\tag{1}
$$

In particular, setting $s=1$ and $a=q_p$ establishes attainment of the defining infimum and yields

$$
\boxed{T(p)=-\frac{M_p(q_p)}{\alpha}
=-\mathbb E_p[Y\mid Y\leq q_p].}
\tag{2}
$$

The minimizing threshold is unique. To see this without differentiation, apply the hinge inequality at an arbitrary cut $r$, using equality for the threshold $r$ itself. This gives

$$
H_p(a,1)-H_p(r,1)
\geq \frac{(a-r)(F_p(r)-\alpha)}{\alpha}.
$$

If $a\neq q_p$, choose $r$ strictly between $a$ and $q_p$. Strict monotonicity of the cdf makes the right side positive. Consequently $a$ cannot minimize the threshold objective.

### An example

Let $Y$ have a Laplace distribution with location $\ell$ and scale $\sigma>0$, with density

$$
p(y)=\frac{1}{2\sigma}e^{-|y-\ell|/\sigma}.
$$

At $\alpha=1/2$, its median is $\ell$, and the conditional mean below the median is $\ell-\sigma$. Therefore

$$
T(p)=\sigma-\ell.
$$

The two parameter pairs $(\ell,\sigma)=(1/2,1)$ and $(3/2,2)$ both give CVaR equal to $1/2$, although their median thresholds differ. We will see that these beliefs cannot share an optimal surrogate report, even though the principal wants the same decoded answer from each.

## 3. A three-dimensional mechanism

First establish sufficiency. Write a report as $u=(a,s,c)$, and define

$$
\begin{aligned}
L_3(a,s,c;y)
={}&\frac{(a-sy)_+}{\alpha}-a\\
&+\frac{(s-1)^2}{2}+\frac{c^2}{2}
-(s+c)\frac{(-y)_+}{\alpha},
\\[2mm]
\psi_3(a,s,c)={}&1+c-s.
\end{aligned}
\tag{3}
$$

The hinge is convex in $(a,s)$ for fixed $y$. The quadratic terms are convex, and the remaining terms are affine in the report. Joint continuity supplies measurability and lower semicontinuity. Integrability at every report follows from the first absolute moment assumption.

Fix a belief $p$, and abbreviate

$$
t=T(p),\qquad
\mu=H_p(0,1),\qquad
s_* =1+\mu-t.
$$

Because $t$ is the minimum threshold risk, $\mu\geq t$, so $s_*\geq1$. Consider the report

$$
u_*=(s_*q_p,s_*,\mu).
$$

The expected loss at any $(a,s,c)$ is

$$
R_p(a,s,c)
=
H_p(a,s)+\frac{(s-1)^2}{2}+\frac{c^2}{2}-(s+c)\mu.
$$

By (1) and (2),

$$
R_p(a,s,c)\geq
st+\frac{(s-1)^2}{2}+\frac{c^2}{2}-(s+c)\mu.
$$

Equality holds at $u_*$, since its scale is positive and its first coordinate is the scale times the quantile. Completing the squares gives

$$
R_p(a,s,c)-R_p(u_*)
\geq
\frac{(s-s_*)^2+(c-\mu)^2}{2}.
$$

Furthermore,

$$
\psi_3(a,s,c)-t=(c-\mu)-(s-s_*).
$$

Using $(x-y)^2\leq2(x^2+y^2)$, we obtain

$$
\boxed{
R_p(a,s,c)-R_p(u_*)
\geq\frac{(\psi_3(a,s,c)-t)^2}{4}.
}
\tag{4}
$$

This proves attainment and correct decoding of every minimizer. Importantly, (1) was valid for negative scales as well. Hence the comparison covers the entire unrestricted report space.

Economically, $c$ elicits a benchmark threshold risk, while the scale increment $s-1$ incorporates the difference between that benchmark and optimized tail risk. The benchmark minus the scale increment recovers the target, since

$$
c_*-(s_*-1)=\mu-(\mu-t)=t.
$$

The benchmark ensures that a positive scale can attain the hinge bound even when the target takes arbitrary real values.

## 4. Shared optimal reports identify more than CVaR

For necessity, suppose an admissible mechanism exists with $d\leq2$.

Suppose $p,r\in\mathcal P$ share an optimal report $u$. Expected loss is affine in beliefs, so $u$ also minimizes expected loss under their midpoint mixture $m=(p+r)/2$. This mixture belongs to $\mathcal P$. Exact decoding implies

$$
T(p)=T(r)=T(m)=t.
$$

Let $k$ minimize the threshold objective under $m$. Then

$$
t=H_m(k,1)
=\frac12H_p(k,1)+\frac12H_r(k,1).
$$

Each of the two threshold risks is at least $t$. Since their average equals $t$, both risks equal $t$. Threshold uniqueness gives $k=q_p=q_r$. Equation (2) now implies

$$
F_p(k)=F_r(k)=\alpha,\qquad
M_p(k)=M_r(k)=-\alpha t.
\tag{5}
$$

Thus every collection of admissible beliefs sharing an optimal report must agree on two tail statistics. The conclusion follows from mixture incentives and exact decoding alone. It explains why the two Laplace beliefs in the example cannot share an optimizer.

The remainder of the lower-bound proof exploits the restrictions that convexity imposes on mechanisms with this property.

## 5. Richness of beliefs and auxiliary risks

The proof uses auxiliary densities that may vanish on intervals. They are continuous, nonnegative, integrate to one, and have finite first absolute moment.

These densities are analytical devices. The mechanism's elicitation obligations remain confined to $\mathcal P$.

Indeed, take an auxiliary density $f$ and a genuine admissible density $p$. Their midpoint is admissible. Since

$$
fL(u,\cdot)
=2\left(\frac{p+f}{2}\right)L(u,\cdot)-pL(u,\cdot),
$$

integrability for admissible laws implies integrability under $f$ at every report. Consequently $R_f$ is finite. Integrating the pointwise convexity inequality for $L$ against the nonnegative density $f$ shows that $R_f$ is convex.

### Constructing prescribed tail coordinates

A useful auxiliary density is a normalized triangular bump

$$
f_{m,\delta}(y)\propto(\delta-|y-m|)_+,
\qquad \delta>0.
$$

Symmetry gives mean $m$, and the density vanishes whenever $|y-m|\geq\delta$. In particular,

$$
\begin{aligned}
m+\delta\leq q
&\quad\Longrightarrow\quad
(F_f(q),M_f(q))=(1,m),\\
q\leq m-\delta
&\quad\Longrightarrow\quad
(F_f(q),M_f(q))=(0,0).
\end{aligned}
$$

For any cut $q$ and numbers $x,y$ satisfying

$$
0<x<1,\qquad y<xq,
\tag{6}
$$

one can realize $F_f(q)=x$ and $M_f(q)=y$. Put weight $x$ on a bump of mean $y/x<q$ entirely below the cut, and the remaining weight on a bump above it. The resulting lower-tail mass is $x$, and its signed first moment is $x(y/x)=y$.

The same coordinates can be realized by a genuine admissible law. Take a strictly positive reference density proportional to

$$
\frac{e^{-|y|}}{1+|y|}.
$$

Both its unnormalized mass and its unnormalized first absolute moment are bounded by the integral of $e^{-|y|}$, so normalization gives a member of $\mathcal P$.

If its cut coordinates are $(c,e)$, assign it a small positive weight $\lambda$, and construct the auxiliary component with coordinates

$$
\left(
\frac{x-\lambda c}{1-\lambda},
\frac{y-\lambda e}{1-\lambda}
\right).
$$

Strict feasibility in (6) persists for sufficiently small $\lambda>0$, by continuity at $\lambda=0$. Combining the reference density and the auxiliary component with weights $\lambda$ and $1-\lambda$ gives an everywhere positive density with exactly the desired coordinates.

This construction makes local variations of both tail statistics available independently.

## 6. What two dimensions force on supporting forms

For a finite convex function $A$, a supporting linear form at $u$ is a linear functional $g$ satisfying

$$
A(v)-A(u)\geq g(v-u)
\qquad\text{for every }v.
\tag{7}
$$

The zero form supports $A$ exactly when $u$ minimizes $A$.

Two elementary convex facts will be used.

1. Every finite convex function on the full finite-dimensional report space has a supporting form at every point.
2. Every supporting form of a sum of two such functions can be decomposed into supporting forms of the summands at the same point.

The supplied Lean argument derives both facts by eliminating homogeneous linear constraints. We give the details because the decomposition is central to the lower bound.

### Eliminating linear constraints

Let $S$ be a linear subspace, $c$ a linear functional, and $J$ a finite convex function. Suppose

$$
J(x)\geq0
\qquad\text{whenever }x\in S\text{ and }c(x)=0.
$$

We seek a scalar $a$ such that

$$
J(x)\geq ac(x)
\qquad\text{for every }x\in S.
$$

If the constraint vanishes identically on $S$, take its multiplier to be zero. Otherwise linearity guarantees points on both sides of its kernel.

Take $x,z\in S$ with $c(x)<0<c(z)$. The convex combination

$$
w=\frac{c(z)x-c(x)z}{c(z)-c(x)}
$$

satisfies $c(w)=0$. Convexity therefore gives

$$
0\leq J(w)
\leq
\frac{c(z)J(x)-c(x)J(z)}{c(z)-c(x)}.
$$

Rearranging yields

$$
\frac{J(x)}{c(x)}
\leq
\frac{J(z)}{c(z)}.
$$

Consequently,

$$
\sup_{\substack{x\in S\\c(x)<0}}\frac{J(x)}{c(x)}
\leq
\inf_{\substack{x\in S\\c(x)>0}}\frac{J(x)}{c(x)}.
$$

Both sets of ratios are nonempty, and each side provides a finite bound for the other. A scalar $a$ between these bounds gives the required inequality.

Now suppose $J$ is nonnegative on the common kernel of finitely many constraints. Apply the preceding argument to one constraint on the subspace defined by the remaining constraints. Subtracting the resulting linear multiple of that constraint preserves convexity and leaves a function nonnegative on the kernel of the remaining constraints.

Repeating the procedure gives a linear functional $g$ satisfying

$$
g(x)\leq J(x)
\qquad\text{for every }x,
$$

where $g$ vanishes on the original common kernel.

### Existence and decomposition of supporting forms

For a finite convex function $F$ and a fixed report $u$, define its increment by

$$
\Delta F(x)=F(u+x)-F(u).
$$

This function is convex and satisfies $\Delta F(0)=0$.

Impose the coordinate constraints $x_i=0$ for every report coordinate. Their common kernel consists solely of the zero displacement. Constraint elimination therefore supplies a linear functional $g$ such that

$$
g(x)\leq\Delta F(x)
\qquad\text{for every }x.
$$

Taking $x=v-u$ proves that $g$ supports $F$ at $u$.

For the decomposition, suppose $g$ supports $F+G$ at $u$. Introduce two independent displacements and define

$$
J(x,y)=\Delta F(x)+\Delta G(y)-g(y).
$$

The supporting inequality for $F+G$ says precisely that

$$
J(x,x)\geq0
\qquad\text{for every }x.
$$

Apply constraint elimination to the coordinate constraints $x_i-y_i=0$. Their common kernel is the diagonal. We obtain a linear minorant $k$ of $J$ that vanishes on the diagonal.

Every such linear functional has the form

$$
k(x,y)=f(x)-f(y).
$$

Indeed, define $f(x)=k(x,0)$. Since $k(y,y)=0$, linearity gives $k(0,y)=-f(y)$.

It follows that

$$
f(x)-f(y)\leq
\Delta F(x)+\Delta G(y)-g(y).
$$

Setting $y=0$ and then $x=0$ yields

$$
f(x)\leq\Delta F(x),\qquad
(g-f)(y)\leq\Delta G(y).
$$

Thus $f$ supports $F$, and $g-f$ supports $G$, both at $u$. Their sum is $g$.

Applying this decomposition twice shows that if $u$ minimizes a sum of three finite convex functions, then the three functions have supporting forms at $u$ whose sum is zero.

### The triangle of beliefs

Fix arbitrary $q>0$ and $t\geq0$. Define the deviation vector

$$
D(f)=\big(F_f(q)-\alpha,\,-M_f(q)-\alpha t\big).
$$

The desired coordinates $(\alpha,-\alpha t)$ are strictly feasible because

$$
-\alpha t\leq0<\alpha q.
$$

The richness construction therefore supplies three admissible densities $p_1,p_2,p_3$ with deviations

$$
(\varepsilon,0),\qquad
(0,\varepsilon),\qquad
(-\varepsilon,-\varepsilon)
$$

for sufficiently small $\varepsilon>0$.

Their equal-weight mixture

$$
\bar p=\frac{p_1+p_2+p_3}{3}
$$

has quantile $q$ and target $t$. Select an optimal report $u$ for this mixture. By (5), every admissible law optimized at $u$ has zero deviation.

Since $u$ minimizes the sum of the three vertex risks, the support decomposition supplies supporting forms $g_i$ of $R_{p_i}$ at $u$ satisfying

$$
g_1+g_2+g_3=0.
\tag{8}
$$

Now take any auxiliary density $f$ and any supporting form $g$ of its risk at $u$. Suppose that, for some real numbers $A,B$,

$$
g=A g_1+B g_2.
$$

Choose $N>\max\{0,A,B\}$. Assign the four densities $p_1,p_2,p_3,f$ respective unnormalized weights

$$
N-A,\quad N-B,\quad N,\quad 1.
$$

All are positive. By (8), the weighted sum of supporting forms is

$$
\begin{aligned}
&(N-A)g_1+(N-B)g_2+Ng_3+g\\
&\qquad=N(g_1+g_2+g_3)-Ag_1-Bg_2+g\\
&\qquad=0.
\end{aligned}
$$

Adding the corresponding supporting inequalities shows that $u$ minimizes the weighted sum of risks. After normalization, the mixture is admissible because its three strictly positive vertex densities have positive weights.

Its deviation must consequently vanish. Multiplying by the total weight and expanding gives

$$
\begin{aligned}
0
={}&(N-A)(\varepsilon,0)
+(N-B)(0,\varepsilon)\\
&+N(-\varepsilon,-\varepsilon)+D(f).
\end{aligned}
$$

Therefore

$$
D(f)=(A\varepsilon,B\varepsilon).
\tag{9}
$$

At this stage, (9) is conditional on the existence of the representation $g=Ag_1+Bg_2$. That conditional statement is enough to prove independence of $g_1,g_2$.

Indeed, the centroid density $\bar p$ has zero deviation, and its risk has supporting form zero at $u$. Any relation $Ag_1+Bg_2=0$ therefore allows us to apply (9) to $\bar p$, giving

$$
A\varepsilon=B\varepsilon=0.
$$

Since $\varepsilon>0$, both coefficients vanish.

Because $d\leq2$, these two independent forms span the dual report space. In particular, dimensions zero and one are already impossible. Every supporting form of every auxiliary risk now has the representation used in (9), whose coefficients are uniquely determined by the deviation.

Setting

$$
a=\frac{g_1}{\varepsilon},
\qquad
b=\frac{g_2}{\varepsilon},
$$

we obtain the central local conclusion.

**For every $q>0$ and $t\geq0$, there exist a report $u$ and linear forms $a,b$, with $b\neq0$, such that every auxiliary risk has the unique supporting form**

$$
\boxed{
g_f=(F_f(q)-\alpha)a+
(-M_f(q)-\alpha t)b
}
\tag{10}
$$

**at $u$.**

Call such a collection $(q,t,u,a,b)$ a *chart*, following the formalization. Uniqueness here concerns supporting forms. No uniqueness assumption on optimal reports has entered the argument.

## 7. The second supporting form must be universal

The next step turns the local representation into a global restriction.

For a convex risk $F$ with unique supports $g,h$ at reports $u,v$, respectively, the two supporting inequalities give

$$
h(u-v)\leq F(u)-F(v)\leq g(u-v).
$$

In particular,

$$
h(u-v)\leq g(u-v).
\tag{11}
$$

If equality holds in (11), then $F(u)-F(v)=g(u-v)$. For every report $x$,

$$
\begin{aligned}
F(x)-F(v)
&=F(x)-F(u)+F(u)-F(v)\\
&\geq g(x-u)+g(u-v)\\
&=g(x-v).
\end{aligned}
$$

Thus $g$ is also a support at $v$. Uniqueness implies $g=h$. Hence (11) is strict whenever the forms differ.

### Holding the target fixed

Consider charts $(q,t,u,a,b)$ and $(r,t,v,c,k)$, with $q,r>0$.

Auxiliary bumps below both cuts and above both cuts can realize common coordinates $(x,y)$ whenever

$$
0<x<1,\qquad y<x\min\{q,r\}.
$$

Specifically, put weight $x$ on a bump of mean $y/x$ below both cuts and weight $1-x$ on a bump above both.

Choose common coordinates with deviations $(\varepsilon,0)$, then $(-\varepsilon,0)$, for sufficiently small $\varepsilon>0$. Formula (10) gives supports $\varepsilon a,\varepsilon c$ for the first risk and $-\varepsilon a,-\varepsilon c$ for the second.

Applying (11) to these two risks gives

$$
\varepsilon c(u-v)\leq\varepsilon a(u-v)
$$

and

$$
-\varepsilon c(u-v)\leq-\varepsilon a(u-v).
$$

The inequalities force equality. Uniqueness of the supports then gives $\varepsilon a=\varepsilon c$, so $a=c$.

Repeating the argument with deviations $(0,\pm\varepsilon)$ gives $b=k$.

Thus, for each fixed target $t\geq0$, there is a single pair of forms $a,b$ such that for every $q>0$ some report $u$ makes $(q,t,u,a,b)$ a chart.

The order of these choices is essential. The forms can be fixed before choosing the quantile, even though the report may depend on the quantile.

### Comparing distinct targets

Take targets $0\leq t<s$, with respective form pairs $(a,b)$ and $(c,k)$. For charts at quantiles $q,r>0$, write

$$
X=b(u-v),\qquad Z=k(u-v).
$$

An auxiliary law placing mass $\alpha$ below both cuts with conditional mean $m<\min\{q,r\}$, and the remaining mass above both, has supports

$$
-\alpha(t+m)b,\qquad -\alpha(s+m)k.
$$

Equation (11) yields

$$
(t+m)X\leq(s+m)Z.
\tag{12}
$$

At $m=-t$, the first support is zero and the second is nonzero because $s>t$ and $k\neq0$. Strictness gives

$$
0<(s-t)Z,
$$

so $Z>0$.

Keeping the two reports fixed, we may also allow $m$ to become arbitrarily negative. Rearranging (12) gives

$$
m(X-Z)\leq sZ-tX.
$$

If $X<Z$, the left side becomes arbitrarily large as $m$ decreases. This is impossible. Hence

$$
0<Z\leq X.
\tag{13}
$$

### The two second forms must be proportional

Suppose $b,k$ were independent. Since the dimension is at most two, they would span the dual report space. We could therefore write

$$
(1-\alpha)a-\alpha t b+\alpha c+\alpha s k
=P b+Q k
$$

for some real numbers $P,Q$.

The fixed-target result ensures that the forms in this identity are independent of the quantiles. Consequently $P,Q$ can be chosen before the quantiles and the bump location are selected.

Now choose

$$
m=|P|+|Q|+3,\qquad q=m+1,\qquad r=1.
$$

Select chart reports $u,v$ for these quantiles at targets $t,s$, respectively.

A bump of radius one centered at $m$ lies below the first cut and above the second. Its cut coordinates are $(1,m)$ and $(0,0)$. By (10), the corresponding supporting forms are

$$
(1-\alpha)a+(-m-\alpha t)b
$$

at $u$, and

$$
-\alpha c-\alpha s k
$$

at $v$.

Subtracting the second form from the first gives

$$
P b+Q k-mb.
$$

Monotonicity therefore implies

$$
mX\leq PX+QZ.
$$

Using (13),

$$
mX\leq PX+QZ\leq(|P|+|Q|)X.
$$

Since $X>0$ and $m=|P|+|Q|+3$, this is a contradiction.

Thus $b,k$ are linearly dependent. Since $b\neq0$, there is a scalar $\lambda$ such that

$$
k=\lambda b.
$$

### The proportionality factor must equal one

For any real $m$, choose a common quantile $q>\max\{0,m\}$ for the two target families. Select chart reports at that quantile and apply (12) and (13).

The reports may change with $m$. The forms $b,k$ and the scalar $\lambda$ remain fixed. Since $Z=\lambda X$ and $X>0$, division gives

$$
t+m\leq\lambda(s+m)
\qquad\text{for every }m\in\mathbb R.
$$

Equivalently,

$$
(1-\lambda)m\leq\lambda s-t
\qquad\text{for every }m\in\mathbb R.
$$

If $1-\lambda\neq0$, the left side is unbounded above. Hence $\lambda=1$, so $k=b$.

Comparing every positive target with zero produces a single nonzero linear form $b$ that works in (10) for all $q>0$ and $t\geq0$.

More precisely, we have proved that there exists $b\neq0$ such that, for every $t\geq0$ and every $q>0$, there exist $u,a$ for which $(q,t,u,a,b)$ is a chart.

## 8. Four auxiliary risks produce the contradiction

Define the common linear functional

$$
z(u)=\alpha b(u).
$$

Because $b\neq0$, $\alpha>0$, and reports range over the entire Euclidean space, $z$ is unbounded below.

Take four triangular bumps of radius $1/10$, centered at $0,1,2,3$, and let their expected surrogate losses be $R_0,R_1,R_2,R_3$. Define four finite objectives

$$
\begin{aligned}
A&=\alpha R_0+(1-\alpha)R_2,\\
B&=\alpha R_0+(1-\alpha)R_1,\\
C&=\alpha R_1+(1-\alpha)R_3+z,\\
D&=\alpha R_2+(1-\alpha)R_3+2z.
\end{aligned}
$$

### Why these four objectives?

If two bumps straddle a chart's cut and the lower bump has mean $m$, their $\alpha,1-\alpha$ mixture has coordinates $(\alpha,\alpha m)$. Formula (10) gives supporting form

$$
-(m+t)\alpha b=-(m+t)z.
$$

Adding $(m+t)z$ therefore makes the chart report optimal.

The terms $z$ and $2z$ in $C$ and $D$ compensate for the respective lower bump means of one and two. The remaining term $tz$ is common to all four objectives.

Consequently, for every $t\geq0$, the following pairs have a common minimizer.

| Cut | Pair of objectives |
|---|---|
| $1/2$ | $A+tz,\ B+tz$ |
| $3/2$ | $A+tz,\ C+tz$ |
| $5/2$ | $C+tz,\ D+tz$ |

For example, at cut $3/2$, the bumps centered at zero and two straddle the cut, as do those centered at one and three. The same chart report therefore minimizes both $A+tz$ and $C+tz$.

The minimizing reports can differ across rows and across values of $t$.

The choice of objectives also gives two particularly simple differences,

$$
B-A=(1-\alpha)(R_1-R_2),
$$

and

$$
D-C=\alpha(R_2-R_1)+z.
$$

The risk differences have opposite signs. Appropriate positive weights will cancel them, leaving only a multiple of $z$.

### A comparison lemma for linear incentives

Suppose $A+tz$ and $B+tz$ have a common minimizer at every nonnegative $t$. We will show that their difference $B-A$ has a uniform lower bound at every minimizer of $A+tz$, independent of $t$.

Let $0\leq s\leq t$, and let $x,y$ be common minimizers at $s,t$, respectively. Comparing $B+sz$ at $x,y$ and $A+tz$ at $y,x$ gives

$$
B(x)+sz(x)\leq B(y)+sz(y),
$$

and

$$
A(y)+tz(y)\leq A(x)+tz(x).
$$

Adding the inequalities yields

$$
(B-A)(x)-(B-A)(y)
\leq(t-s)(z(x)-z(y)).
$$

For any integer $n\geq0$, subdivide $[s,t]$ into $n+1$ equal intervals. Write

$$
t_i=s+\frac{i(t-s)}{n+1},
\qquad i=0,\ldots,n+1.
$$

Choose a common minimizer $x_i$ at each $t_i$, with $x_0=x$ and $x_{n+1}=y$. Every subdivision point is nonnegative, so the assumed existence of common minimizers applies.

For each consecutive pair,

$$
(B-A)(x_i)-(B-A)(x_{i+1})
\leq
\frac{t-s}{n+1}\big(z(x_i)-z(x_{i+1})\big).
$$

Summing telescopes both differences and gives

$$
(n+1)\big((B-A)(x)-(B-A)(y)\big)
\leq(t-s)(z(x)-z(y)).
$$

The right side is independent of $n$. Taking arbitrarily large $n$ proves

$$
(B-A)(x)\leq(B-A)(y).
$$

Now let $v$ be any minimizer of $A+tz$. Comparing it with the common minimizer $y$ at $t$ gives

$$
A(v)+tz(v)=A(y)+tz(y)
$$

and

$$
B(y)+tz(y)\leq B(v)+tz(v).
$$

Subtracting yields

$$
(B-A)(y)\leq(B-A)(v).
$$

Thus a common minimizer $x$ at zero supplies the uniform bound

$$
\boxed{(B-A)(v)\geq(B-A)(x).}
\tag{14}
$$

No continuous selection of minimizers is needed.

### Cancellation and impossibility

Choose common minimizers $u,w$ at zero for the first and third rows of the table. For each $t\geq0$, choose a common minimizer $v_t$ from the middle row. Applying (14) twice gives

$$
\begin{aligned}
(B-A)(v_t)&\geq(B-A)(u),\\
(D-C)(v_t)&\geq(D-C)(w).
\end{aligned}
$$

Recall that

$$
\begin{aligned}
B-A&=(1-\alpha)(R_1-R_2),\\
D-C&=\alpha(R_2-R_1)+z.
\end{aligned}
$$

Multiplying the first identity by $\alpha$ and the second by $1-\alpha$ cancels the risk terms exactly,

$$
\alpha(B-A)+(1-\alpha)(D-C)=(1-\alpha)z.
$$

Consequently,

$$
z(v_t)\geq K,
$$

where

$$
K=
\frac{\alpha(B-A)(u)+(1-\alpha)(D-C)(w)}
{1-\alpha}
$$

is a finite constant independent of $t$.

Choose a report $x$ with $z(x)<K-1$, using unboundedness. Optimality of $v_t$ for $A+tz$ implies

$$
A(v_t)+tz(v_t)\leq A(x)+tz(x).
$$

Since $u$ minimizes $A$, we obtain

$$
\begin{aligned}
t
&\leq t\big(z(v_t)-z(x)\big)\\
&\leq A(x)-A(v_t)\\
&\leq A(x)-A(u).
\end{aligned}
$$

The right side is finite and independent of $t$. Choosing

$$
t=\max\{0,A(x)-A(u)+1\}
$$

contradicts the inequality.

This contradiction eliminates every $d\leq2$. Together with the three-coordinate construction, it proves the theorem. $\square$

## 9. Interpretation, attribution and limitations

The economic lesson is that identifying two tail statistics understates the dimensional cost of implementing them through globally convex incentives. In two dimensions, variation in beliefs exhausts the available supporting directions. Convexity then forces the direction associated with the truncated moment to be common across a large family of beliefs. The four-bump construction exploits this restriction to generate incompatible comparative statics under linear incentives.

The third coordinate in (3) provides a constructive way to accommodate the optimized threshold value while retaining globally finite convex losses. It also produces a quantitative guarantee linking excess expected loss to squared decoding error.

The motivating question is attributed to Jessie Finocchiaro, Rafael Frongillo and Bo Waggoner, [*Unifying Lower Bounds on Prediction Dimension of Consistent Convex Surrogates*](https://papers.nips.cc/paper_files/paper/2021/file/b91a76b0b2fa7ce160212f53f3d2edba-Paper.pdf#page=9), NeurIPS 2021, §4.1, following Corollary 4, p. 9. This exposition reconstructs the particular argument in the supplied Lean source. It makes no priority claim.

Three scope qualifications matter.

- **Distribution class.** “Full support” can mean positive probability on every open interval, a condition compatible with distributions having atoms or densities with zeros. The theorem here uses the specified continuous, everywhere positive density class. It establishes the stated result for that class. The lower bound also applies to any larger distribution class containing it under the same mechanism requirements, by restriction. Extending the upper-bound construction to other classes requires checking the relevant integrability and threshold conditions.
- **Report domain and finiteness.** The final contradiction uses an unrestricted domain and finite objective values at arbitrary competing reports. Constrained report domains and extended-real losses require separate analysis.
- **Elicitation criterion.** The lower bound requires only correct decoding at attained minimizers. The explicit witness additionally satisfies the quantitative excess-risk inequality (4). No general approximate-consistency assumption is imposed.

The argument is mathematical and uses no simulations. The Laplace example is an additional illustrative calculation outside the supplied formalization.

An offline Lean replay of the submitted file passed. The axiom check for `resolution` reported only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](review/decision.md) for its scope.

## Appendix. Correspondence with the Lean source

The following table identifies the principal declarations associated with each part of the argument. Declaration names omit the common `CVaR` namespace, except that the final theorem `resolution` is declared in the root namespace.

| Section | Mathematical content | Principal Lean declarations |
|---|---|---|
| §1 | Report space, admissible laws, risks and exact elicitation | `Report`, `IsLaw`, `risk`, `threshold`, `target`, `Optimal`, `Elicits` |
| §2 | Lower-tail coordinates and hinge inequalities | `below`, `cdf`, `tailMoment`, `hingeRisk`, `scaled`, `hinge_lower`, `hinge_contact` |
| §2 | Integrability and scaled threshold bounds | `IsAux.signed_moment`, `IsAux.hinge_integrable`, `IsAux.scaled_integrable`, `IsAux.cut_data`, `IsAux.hinge_bound`, `IsAux.hinge_eq`, `IsAux.scaled_lower`, `IsAux.scaled_at` |
| §2 | Quantile existence and strict monotonicity | `IsAux.cdf_continuous`, `IsAux.cdf_atBot`, `IsAux.cdf_atTop`, `IsLaw.cdf_strictMono`, `IsLaw.exists_quantile` |
| §2 | Target formula and uniqueness of the threshold | `IsAux.threshold_optimal`, `target_of_optimal`, `IsAux.target_eq`, `IsAux.target_le`, `IsAux.threshold_secant`, `IsLaw.optimal_threshold_eq` |
| §3 | Three-coordinate loss and link | `quadratic`, `threeLoss`, `threeLink` |
| §3 | Regularity, integrability and convexity of the construction | `threeLoss_continuous`, `square_combo`, `threeLoss_convex`, `threeRisk_data`, `threeLoss_open` |
| §3 | Excess-risk inequality and sufficiency | `threeLoss_excess`, `three_elicits` |
| §4 | Mixture optimality and shared reports | `risk_mix`, `Elicits.optimal_mix`, `Elicits.shared_report` |
| §5 | Auxiliary densities and their risks | `IsAux`, `IsLaw.aux`, `IsLaw.mix_aux`, `IsAux.mix_aux`, `Elicits.aux_finite`, `Elicits.aux_convex` |
| §5 | Mixtures of tail coordinates | `cdf_mix`, `tailMoment_mix` |
| §5 | Reference density and triangular bumps | `normalizeDensity`, `normalizeDensity_data`, `reference_law`, `Bump`, `exists_bump`, `Bump.low`, `Bump.high` |
| §5 | Realization of prescribed cut coordinates | `exists_aux_cut`, `positive_near_zero`, `near_zero_lt`, `exists_law_cut`, `exists_law_pair` |
| §6 | Elimination of homogeneous linear constraints | `one_constraint`, `finite_constraints` |
| §6 | Supporting forms and increments | `Form`, `Supports`, `increment`, `increment_zero`, `increment_convex`, `supports_of_increment`, `supports_zero_iff` |
| §6 | Existence and decomposition of supporting forms | `supports_exists`, `supports_split`, `supports_triple` |
| §6 | Triangle of admissible beliefs and its centroid | `CutTriangle`, `exists_cut_triangle`, `centroid`, `CutTriangle.center_law`, `CutTriangle.center_data`, `CutTriangle.center_risk`, `CutTriangle.report` |
| §6 | Weighted mixtures and the relation between supports and deviations | `Weighted`, `Supports.start_weight`, `Weighted.add_aux`, `Weighted.force`, `CutTriangle.relation` |
| §6 | Independence, spanning and the chart representation | `FreePair`, `FreePair.expand`, `UniqueSupport`, `cutForm`, `Chart`, `Elicits.chart` |
| §7 | Monotonicity and equality of unique supports | `UniqueSupport.mono`, `UniqueSupport.eq_of_le`, `UniqueSupport.strict`, `opposite_supports` |
| §7 | Common cut coordinates and agreement at a fixed target | `Chart.at_cut`, `Chart.common`, `Chart.fixed_target`, `Family`, `Elicits.family` |
| §7 | Comparisons across distinct targets | `Chart.common_below`, `Chart.compare_below`, `Chart.projections` |
| §7 | Proportionality and universality of the second form | `free_of_not_parallel`, `FreePair.expand`, `Family.same_column`, `Elicits.uniform_column` |
| §8 | Linear incentives and common minimizers | `tilt`, `mix`, `tilt_zero`, `Chart.straddle` |
| §8 | Comparison lemma | `tilt_cross_bound`, `tilt_estimate`, `tilt_compare` |
| §8 | Cancellation and the four-bump contradiction | `tilt_obstruction`, `four_bump_obstruction`, `form_unbounded`, `Elicits.dimension_ge_three` |
| §§1–9 | Exact minimum report dimension | `resolution` |

The comparison lemma in §8 uses direct subdivision into $n+1$ equal intervals to obtain the estimate stated in `tilt_estimate`. The Lean proof establishes the same estimate by induction using repeated bisection. Both arguments require $0\leq s\leq t$ and the existence of common minimizers at every nonnegative incentive level.

The final declaration `resolution` combines the universal lower bound with the existence of the explicit three-dimensional mechanism. Its mathematical content is

$$
\boxed{
\begin{gathered}
\text{For every }\alpha\in(0,1),\\
\text{every admissible exact convex surrogate has }d\geq3,\\
\text{and an admissible exact convex surrogate exists with }d=3.
\end{gathered}
}
$$
