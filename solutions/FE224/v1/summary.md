# FE-224 · Inclusive pricing under increasing information rents

Consider a seller allocating one indivisible good to two risk-neutral bidders with independent signals $X,Y\sim U[0,1]$ and symmetric common value

$$
v(x,y)=9(x+y-xy)+\max\{x,y\}.
$$

The question is whether increasing information rents guarantee revenue optimality of uniform random allocation with the highest payments consistent with interim individual rationality. Under FE-224’s stipulated interpretation, the answer is negative. A symmetric, fully allocating mechanism achieves revenue $451/90$, whereas every admissible allocation independent of bidders’ own reports yields at most $5$.

### Information rents and the benchmark

The value function is continuous, bounded, increasing in both signals and piecewise continuously differentiable. For $x>y$, the inverse-hazard-weighted marginal values satisfy

$$
(1-x)\partial_xv-(1-y)\partial_yv
=1-x\geq0,
$$

establishing increasing information rents. Symmetry supplies the corresponding ordering for $y>x$.

Integrating over the opponent’s signal gives

$$
m(x)=\mathbb E[v(x,Y)]
=5+\frac92x+\frac12x^2.
$$

Any fully allocating mechanism with own-report-independent allocation probabilities must satisfy $a(y)+b(x)=1$ everywhere. Therefore both allocation shares are constant, say $c$ and $1-c$.

For a bidder receiving share $c$, Bayesian incentive compatibility forces the expected payment to be constant across reports with integrable payment sections. Interim individual rationality bounds this payment by $c\inf_x m(x)=5c$. Joint integrability and Fubini’s theorem ensure that the bound holds even if the zero-signal payment section is exceptional, since integrable sections exist arbitrarily close to zero. Summing across bidders gives the revenue bound $5$, attained by uniform random allocation charging each bidder $5/2$.

### Constructing a superior mechanism

Partition reports into classes $L=[0,1/3)$, $M=[1/3,2/3)$ and $H=[2/3,1]$. Offer both bidders the allocation matrix and unconditional fees

$$
Q=
\begin{pmatrix}
1/2&3/5&0\\
2/5&1/2&1\\
1&0&1/2
\end{pmatrix},
\qquad
p=\begin{pmatrix}
23/18\\139/36\\107/45
\end{pmatrix}.
$$

Rows represent own reports and columns represent opponent reports. Because $Q_{jk}+Q_{kj}=1$, the mechanism always allocates the good.

The crux is that screening can exploit which opponent types a bidder wins against. High-report bidders win more frequently against low opponents, where their own signals contribute more strongly to common value. Middle-report bidders receive the greatest overall winning probability and pay the highest fee.

For opponent signals in $[a,b]$, gross expected value is

$$
\begin{aligned}
B(x;a,b)={}&5(b^2-a^2)\\
&+9x\left(b-a-\frac{b^2-a^2}{2}\right)\\
&+\frac{(x-a)_+^2-(x-b)_+^2}{2},
\end{aligned}
$$

obtained by integrating $v(x,y)=10y+9x(1-y)+(x-y)_+$.

Writing $B_k(x)$ for each class’s integral, the utility from reporting class $j$ is $U_j(x)=\sum_k Q_{jk}B_k(x)-p_j$. Substitution yields

$$
U_M-U_L=
\frac{(x-\frac13)(\frac53-x)}{20}
+\frac{11}{20}(x-\tfrac23)_+^2,
$$

which changes sign at $1/3$, and

$$
U_H-U_M=
-\frac{73}{180}+\frac{x}{2}
+\frac{3x^2}{10}
-\frac{11}{20}(x-\tfrac13)_+^2.
$$

The latter is negative below $1/3$ and, for $x\geq1/3$, equals

$$
\frac{(x-\frac23)(\frac{14}{5}-x)}4.
$$

Thus truthful reporting maximizes utility against every unilateral deviation. Furthermore, $U_L(0)=0$, and monotonicity of value implies $U_L(x)\geq0$ for every type. Incentive compatibility therefore establishes interim individual rationality.

### Revenue and scope

Each report class occurs with probability $1/3$, giving expected revenue

$$
R=\frac23\left(
\frac{23}{18}+\frac{139}{36}+\frac{107}{45}
\right)=\frac{451}{90}=5+\frac1{90}.
$$

This strictly exceeds the entire own-report-independent benchmark, including asymmetric allocation shares and arbitrary jointly integrable transfers.

The construction relies on unconditional, class-dependent fees. Implementing the same allocation through a common winner price $p$ would require simultaneously $p\leq155/16$ and $p\geq89/8$, from incentive compatibility at the two cutoffs.

The counterexample establishes strict benchmark suboptimality under Bayesian incentive compatibility and interim participation. Global optimal revenue remains undetermined. Its implications for Bergemann, Brooks and Morris’s *Countering the Winner’s Curse* depend on the original theorem’s precise pricing restrictions and hypotheses. [DOI: 10.3982/TE3797](https://doi.org/10.3982/TE3797)