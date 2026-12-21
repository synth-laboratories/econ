# Additive risk statistics on arbitrary payoff distributions

*Lean checked · Human review pending*

## 1. The economic question

Consider an economic agent whose exposure to monetary risk is described by a probability distribution over real-valued payoffs. A payoff may represent the return on an investment, the profit from a production opportunity, or the net proceeds of an insurance contract. Both gains and losses are permitted.

Suppose we wish to assign each payoff distribution a numerical measure of risk. One attractive requirement is **additivity under independent aggregation**. When two exposures are statistically independent, the risk assigned to their combined payoff should equal the sum of their individual risks.

Variance provides a familiar example. Whenever independent random variables $X$ and $Y$ have finite second moments,

$$
\operatorname{Var}(X+Y)
=
\operatorname{Var}(X)+\operatorname{Var}(Y).
$$

Variance is nonnegative and can be strictly positive. Its limitation is that some economically admissible payoff distributions have infinite second moments.

This raises a more fundamental question. Can a **nontrivial** statistic preserve nonnegativity and independent additivity while assigning a finite value to every possible real payoff distribution?

The answer is negative. Indeed, the only everywhere-finite, nonnegative statistic satisfying independent additivity on this domain is the zero statistic. The conclusion requires remarkably little structure on the statistic itself.

The question is attributed to Tobias Fritz, Xiaosheng Mu and Omer Tamuz, *Monotone Additive Statistics on Heavy-tailed Convolution Semigroups*, Sankhya A (2026), §7, first question, author PDF p. 18. This exposition reconstructs the mathematical argument in the supplied Lean development for the precise working formulation of FE-248.

## 2. The model and impossibility theorem

Let $\mathcal P$ denote the collection of all Borel probability measures on $\mathbb R$. A payoff distribution $\mu\in\mathcal P$ completely describes the monetary consequences of an exposure for purposes of the statistic.

For $\mu,\nu\in\mathcal P$, define their convolution by

$$
(\mu*\nu)(E)
=
\int_{\mathbb R}\int_{\mathbb R}
\mathbf 1_E(x+y)\,\nu(dy)\,\mu(dx)
$$

for every Borel set $E\subseteq\mathbb R$.

Equivalently, if $X\sim\mu$ and $Y\sim\nu$ are independent, then $X+Y\sim\mu*\nu$. Independence enters through the product measure in this definition.

A candidate risk statistic is a function

$$
A:\mathcal P\longrightarrow\mathbb R
$$

satisfying the following conditions.

1. **Nonnegativity.** For every $\mu\in\mathcal P$,

   $$
   A(\mu)\geq 0.
   $$

2. **Independent additivity.** For every $\mu,\nu\in\mathcal P$,

   $$
   A(\mu*\nu)=A(\mu)+A(\nu).
   $$

3. **Nontriviality.** There exists some $\rho\in\mathcal P$ such that

   $$
   A(\rho)>0.
   $$

The real codomain enforces everywhere-finite values. The domain includes discrete, continuous, singular and arbitrarily heavy-tailed distributions. No continuity, measurability or stochastic monotonicity of $A$ is assumed.

**Theorem.** Every everywhere-finite, nonnegative statistic on $\mathcal P$ that is additive under independent convolution is identically zero. Consequently, no statistic satisfies all three conditions.

The interpretation of “nonzero” deserves explicit attention. Under nonnegativity, being nonidentically zero is equivalent to being strictly positive at some distribution. The theorem therefore resolves both readings of nontriviality within the stated model.

The formal primitives are `Payoff.Law` and `Payoff.independentSum`. The existential question is encoded by `Payoff.NonzeroStatisticExists`. The stronger characterization appears in `Payoff.nonnegative_additive_iff_zero`, and the requested impossibility statement is `resolution`.

## 3. The main idea — bounding arbitrarily large portfolios

Write $\delta_x$ for the distribution concentrated at the certain payoff $x$.

An immediate consequence of additivity is

$$
A(\delta_0)=0.
$$

Indeed, $\delta_0*\delta_0=\delta_0$, so additivity gives $A(\delta_0)=2A(\delta_0)$.

Moreover,

$$
0=A(\delta_x*\delta_{-x})
  =A(\delta_x)+A(\delta_{-x}).
$$

Nonnegativity implies that both terms vanish. Thus every certain payoff receives zero risk, and adding a certain amount leaves the statistic unchanged.

The central difficulty is extending this conclusion to genuinely random payoffs.

Fix an arbitrary distribution $\mu$. A portfolio consisting of $k$ independent copies of this exposure has law $\mu^{*k}$, where the superscript denotes repeated convolution. Additivity requires

$$
A(\mu^{*k})=kA(\mu).
$$

If $A(\mu)>0$, these values grow without bound. The proof rules out this possibility by constructing a single distribution whose statistic must dominate every member of this sequence.

The relevant comparison is slightly more general than ordinary independent aggregation.

**Lemma 1 (Comparison after common noise).** Suppose that $\rho,\nu,\eta,\xi\in\mathcal P$ satisfy

$$
\rho*\xi=\nu*\eta*\xi.
\tag{1}
$$

Then every finite, nonnegative additive statistic satisfies

$$
A(\nu)\leq A(\rho).
$$

**Proof.** Applying $A$ to (1) gives

$$
A(\rho)+A(\xi)
=
A(\nu)+A(\eta)+A(\xi).
$$

All values are finite real numbers, so cancellation yields

$$
A(\rho)=A(\nu)+A(\eta)\geq A(\nu).
$$

$\square$

Economically, $\xi$ represents an auxiliary independent background risk. Once this risk is added, exposure $\rho$ produces exactly the same distribution as exposure $\nu$ augmented by an additional independent exposure $\eta$.

The comparison follows entirely from the two axioms. It requires neither a preference ordering over lotteries nor an assumption that the statistic respects stochastic dominance.

Crucially, the argument cancels the numerical quantity $A(\xi)$. It makes no assumption that the common convolution factor $\xi$ can be cancelled from an equality of distributions.

The substantive mathematical result is the following.

**Lemma 2 (Simultaneous bound).** For every sequence $(\nu_n)_{n\geq0}$ in $\mathcal P$, there exists a single $\rho\in\mathcal P$ such that, for every $n$, there exist $\eta_n,\xi_n\in\mathcal P$ satisfying

$$
\rho*\xi_n=\nu_n*\eta_n*\xi_n.
\tag{2}
$$

The order of quantifiers is indispensable. The distribution $\rho$ is common to the entire sequence, although the auxiliary distributions may depend on the index.

Once Lemma 2 is established, the theorem follows by applying it to independent copies of an arbitrary payoff.

The construction proceeds in two stages. First, we show that an arbitrary payoff law can be accommodated, after suitable independent smoothing, by two positive measures of arbitrarily small combined mass. Second, we combine countably many such corrections into a single probability law using geometric convolution series.

*Lean correspondence.* The comparison is `Payoff.le_of_noisy_factorization`. Lemma 2 is the proposition `Payoff.CommonBound`, proved by `Payoff.commonBound`.

## 4. An exact smoothing identity

The construction temporarily enlarges the mathematical domain to include finite positive Borel measures whose total mass need not equal one. For such a measure $M$, write

$$
m(M)=M(\mathbb R).
$$

Convolution extends by the same product-measure formula and satisfies

$$
m(M*N)=m(M)m(N).
$$

It is associative, commutative and distributive over measure addition. The measure $\delta_0$ is its identity.

These auxiliary measures are mathematical devices. The statistic $A$ will only be evaluated on probability distributions.

We first construct a positive measure $U$ of mass two and a probability law $V$ satisfying

$$
U*V=V*V+V.
\tag{3}
$$

The purpose of this identity becomes clearer if we temporarily use signed-measure notation. Equation (3) can then be written as

$$
(U-V)*V=V=\delta_0*V.
$$

Thus, after convolution with $V$, the difference $U-V$ behaves exactly like the point mass $\delta_0$.

This observation is useful because point masses respond poorly to small translations. For every $h\ne0$, the measures $\delta_h$ and $\delta_0$ are mutually singular, however small $|h|$ may be. By contrast, the absolutely continuous measures $U$ and $V$ constructed below admit shift discrepancies of arbitrarily small mass.

Equation (3) will allow us to combine those two discrepancies to reproduce exactly the effect of shifting a point mass after smoothing. Section 5 carries out this argument entirely with positive measures.

### 4.1 Constructing the measures

For $s\in\mathbb R$, define

$$
w_s(x)=\frac{1-\cos(sx)}{x^2},
\qquad x\ne0,
$$

and assign $w_s(0)=0$. The value at this single point has no effect on the associated Lebesgue density.

The elementary bounds

$$
0\leq w_s(x)\leq s^2,
\qquad
w_s(x)\leq \frac{2}{x^2}\quad(x\ne0)
$$

establish integrability by treating a bounded neighborhood of zero and its complement separately.

Define the common normalization

$$
C=\int_{\mathbb R}w_1(x)\,dx.
$$

This constant is finite and strictly positive, since $w_1$ is continuous and positive in a neighborhood of $\pi$.

For $s\ne0$, the identity

$$
w_s(x)=s^2w_1(sx)
$$

and a change of variables give

$$
\int_{\mathbb R}w_s(x)\,dx
=
\frac{s^2}{|s|}C
=
|s|C.
$$

The same formula holds trivially for $s=0$.

Let $M_s$ have Lebesgue density $w_s/C$, and put

$$
U=M_2,\qquad V=M_1.
$$

Consequently,

$$
m(U)=2,\qquad m(V)=1.
$$

### 4.2 The triangular frequency profile

The cosine addition formula gives

$$
\cos(tx)w_s(x)
=
\frac12\bigl(w_{t+s}(x)+w_{t-s}(x)\bigr)-w_t(x).
$$

Integrating and using the normalization above yields

$$
\int_{\mathbb R}\cos(tx)\,M_s(dx)
=
\frac{|t+s|+|t-s|}{2}-|t|
=:q_s(t).
$$

By symmetry,

$$
\int_{\mathbb R}\sin(tx)\,M_s(dx)=0.
$$

For $s>0$, the resulting cosine profile is triangular,

$$
q_s(t)=\max\{s-|t|,0\}.
$$

In particular,

$$
q_2(t)=q_1(t)+1
\qquad\text{whenever }|t|\leq1.
\tag{4}
$$

Outside this interval, $q_1(t)=0$. It follows that

$$
q_2(t)q_1(t)=q_1(t)^2+q_1(t)
$$

for every $t\in\mathbb R$.

This identity suggests that convolution with $V$ makes $U$ indistinguishable from $V+\delta_0$. The next step establishes that conclusion directly as an equality of measures.

### 4.3 From frequency information to measure equality

Consider the function

$$
b(x)=\frac1C\int_0^1(1-t)\cos(tx)\,dt.
$$

Direct integration gives, for $x\ne0$,

$$
b(x)=\frac{1-\cos x}{Cx^2}.
$$

At zero the integral supplies the removable limiting value

$$
b(0)=\frac1{2C}.
$$

Therefore $b$ is a nonnegative density representing $V$. It agrees with $w_1/C$ Lebesgue-almost everywhere.

For any finite positive measure $M$, translation invariance of Lebesgue measure and Tonelli's theorem show that $M*V$ has density

$$
x\longmapsto\int_{\mathbb R}b(x-y)\,M(dy).
$$

Substitution of the integral representation and Fubini's theorem give

$$
\frac1C\int_0^1(1-t)
\left[\int_{\mathbb R}\cos(t(x-y))\,M(dy)\right]dt.
\tag{5}
$$

The interchange is justified because

$$
|(1-t)\cos(t(x-y))|\leq1-t
$$

on the frequency interval, and

$$
\int_{\mathbb R}\int_0^1(1-t)\,dt\,M(dy)
=\frac{m(M)}2<\infty.
$$

For $M=M_s$, the cosine subtraction formula gives

$$
\begin{aligned}
\int_{\mathbb R}\cos(t(x-y))\,M_s(dy)
&=\cos(tx)\int_{\mathbb R}\cos(ty)\,M_s(dy)\\
&\quad+\sin(tx)\int_{\mathbb R}\sin(ty)\,M_s(dy)\\
&=\cos(tx)q_s(t).
\end{aligned}
$$

For $0\leq t\leq1$, equation (4) therefore implies

$$
\begin{aligned}
\int_{\mathbb R}\cos(t(x-y))\,U(dy)
&=\cos(tx)q_2(t)\\
&=\cos(tx)\bigl(q_1(t)+1\bigr)\\
&=\int_{\mathbb R}\cos(t(x-y))\,(V+\delta_0)(dy).
\end{aligned}
$$

Thus the inner integral in (5) is identical for $M=U$ and $M=V+\delta_0$. Their convolutions with $V$ have identical densities, and hence

$$
U*V=(V+\delta_0)*V=V*V+V.
$$

This proves (3).

The argument establishes the measure identity directly through a bounded interval of frequencies. No general uniqueness theorem for characteristic functions is needed.

*Lean correspondence.* Integrability and normalization appear in `waveWeight_integrable`, `waveConstant_pos`, `integral_waveWeight` and `tentMeasure_mass`. The frequency calculations are `integral_tentMeasure_cos`, `integral_tentMeasure_sin`, `tent_two_on_band` and `tent_identity`. The decisive passage to measure equality uses `bandProfile_measure`, `bandProfile_mix`, `lawConv_tent_apply` and `same_band_convolution`, culminating in `Payoff.tentMeasure_kernel`.

## 5. Arbitrarily small exact corrections

We next establish the analytical ingredient that permits countably many payoff laws to be accommodated simultaneously.

**Lemma 3 (Small corrections).** For every $\nu\in\mathcal P$ and every $\varepsilon>0$, there exist a probability law $\xi$ and finite positive measures $P,N$ satisfying

$$
m(P+N)\leq\varepsilon
\tag{6}
$$

and

$$
P*\xi+\xi=N*\xi+\nu*\xi.
\tag{7}
$$

The identity is exact even though the total correction mass can be arbitrarily small.

The idea is to shrink the original payoff until its effect on the densities of $U$ and $V$ can be represented by very small residual measures. The smoothing identity then combines these residuals into the required correction. Finally, an inverse rescaling restores the original payoff law while preserving the correction masses.

### 5.1 Controlling shifts without moment assumptions

For $c>0$, let $D_cM$ denote the pushforward of $M$ under $x\mapsto cx$. Set

$$
c_j=\frac1{j+1},
\qquad
\mu_j=D_{c_j}\nu.
$$

Take a finite positive measure $M$ with a measurable, integrable, nonnegative density $f$, continuous wherever $f$ is nonzero. Both $U$ and $V$ satisfy these conditions.

On the product space equipped with $\nu(dy)\,dx$, define

$$
u_j(y,x)=f(x-c_jy),\qquad
v(y,x)=f(x),
$$

and their common part

$$
w_j(y,x)=\min\{u_j(y,x),v(y,x)\}.
$$

For every fixed $x,y$,

$$
w_j(y,x)\longrightarrow f(x).
$$

When $f(x)>0$, this follows from continuity and $c_jy\to0$. When $f(x)=0$, the minimum is already zero.

Furthermore,

$$
0\leq w_j(y,x)\leq f(x),
$$

and the upper bound has product integral

$$
\int_{\mathbb R}\int_{\mathbb R}
f(x)\,dx\,\nu(dy)
=m(M)<\infty.
$$

Dominated convergence therefore implies

$$
I_j:=
\int_{\mathbb R}\int_{\mathbb R}
w_j(y,x)\,dx\,\nu(dy)
\longrightarrow m(M).
$$

This is the point at which unrestricted payoff tails become manageable. The dominating function is independent of $y$. No expectation of $|y|$, $y^2$, or any other unbounded function of the original payoff is required.

Define positive measures $p_j,q_j$ on the $x$-coordinate by integrating the residual densities over $y$. For every Borel set $E$,

$$
p_j(E)=
\int_{\mathbb R}\int_E
\bigl(u_j(y,x)-w_j(y,x)\bigr)\,dx\,\nu(dy),
$$

$$
q_j(E)=
\int_{\mathbb R}\int_E
\bigl(v(y,x)-w_j(y,x)\bigr)\,dx\,\nu(dy).
$$

Similarly, let $R_j$ be the measure obtained from the common density $w_j$.

The shifted density represents $\mu_j*M$, while the unshifted density represents $M$. Consequently,

$$
R_j+p_j=\mu_j*M,
\qquad
R_j+q_j=M.
$$

Rearranging these equalities gives

$$
p_j+M=q_j+\mu_j*M.
$$

To calculate the residual masses, observe that translation preserves the Lebesgue integral of the density. For every $y$,

$$
\int_{\mathbb R}f(x-c_jy)\,dx
=
\int_{\mathbb R}f(x)\,dx
=m(M).
$$

Both $u_j$ and $v$ therefore have product integral $m(M)$. Since their common part has integral $I_j$,

$$
m(p_j)=m(q_j)=m(M)-I_j.
$$

It follows that

$$
m(p_j+q_j)=2\bigl(m(M)-I_j\bigr)\longrightarrow0.
$$

We have proved the two properties

$$
\boxed{
\begin{aligned}
p_j+M&=q_j+\mu_j*M,\\
m(p_j+q_j)&\longrightarrow0.
\end{aligned}}
\tag{8}
$$

The use of the overlap $w_j$ is important. Its fixed integrable upper bound makes dominated convergence available even though the original payoff distribution may have exceptionally heavy tails.

### 5.2 Combining the two shift identities

Apply (8) separately to $U$ and $V$. Suppressing the index $j$ on the residual measures, write

$$
p+U=q+\mu_j*U,
$$

$$
r+V=s+\mu_j*V.
$$

Convolve both identities with $V$. The first becomes

$$
p*V+U*V=q*V+\mu_j*U*V.
$$

Using the smoothing identity (3) gives

$$
p*V+V*V+V
=
q*V+\mu_j*V*V+\mu_j*V.
$$

The second identity becomes

$$
r*V+V*V=s*V+\mu_j*V*V.
$$

Add the reversed second equality to the first. This yields

$$
\begin{aligned}
&p*V+V*V+V+s*V+\mu_j*V*V\\
&\qquad=
q*V+\mu_j*V*V+\mu_j*V+r*V+V*V.
\end{aligned}
$$

Cancelling the common finite measure

$$
V*V+\mu_j*V*V
$$

and collecting terms gives

$$
(p+s)*V+V=(q+r)*V+\mu_j*V.
\tag{9}
$$

This is precisely the role of the smoothing identity. The discrepancy associated with $U$, less that associated with $V$, reproduces after convolution with $V$ the discrepancy between $\mu_j$ and $\delta_0$. Equation (9) expresses this entirely with positive measures.

By (8), both $m(p+q)$ and $m(r+s)$ tend to zero as $j\to\infty$. Choose $j$ sufficiently large that

$$
m(p+q+r+s)\leq\varepsilon.
$$

Now rescale every term in (9) by $D_{1/c_j}$. Rescaling preserves total mass, distributes over measure addition and commutes with convolution. In particular,

$$
D_c(M*N)=(D_cM)*(D_cN),
$$

and

$$
D_{1/c_j}\mu_j=\nu.
$$

Set

$$
\xi=D_{1/c_j}V,\qquad
P=D_{1/c_j}(p+s),\qquad
N=D_{1/c_j}(q+r).
$$

The measure $\xi$ is a probability law, and

$$
m(P+N)=m(p+q+r+s)\leq\varepsilon.
$$

Rescaling (9) now gives

$$
P*\xi+\xi=N*\xi+\nu*\xi.
$$

This establishes (6) and (7), proving Lemma 3. $\square$

The original payoff law has been restored exactly. The limiting argument was used solely to choose sufficiently small correction measures. At no stage was continuity of $A$ invoked.

*Lean correspondence.* The overlap argument is `Payoff.shiftErrors_withDensity`, supported by `mixDensity_shift`, `min_shift_tendsto` and `residual_mass_zero`. The combination and rescaling steps are `kernel_correction` and `Payoff.smallCorrections_of_shiftErrors`. The unconditional conclusion is `Payoff.smallCorrections`.

## 6. Constructing a common bound for countably many exposures

We now prove Lemma 2.

Take any sequence $(\nu_n)_{n\geq0}$. Apply Lemma 3 to each member with correction budgets

$$
\varepsilon_n=4^{-(n+1)}.
$$

Their sum is

$$
\sum_{n\geq0}\varepsilon_n
=
\frac{1/4}{1-1/4}
=
\frac13.
$$

We obtain $P_n,N_n,\xi_n$ satisfying

$$
m(P_n+N_n)\leq\varepsilon_n
$$

and

$$
P_n*\xi_n+\xi_n
=
N_n*\xi_n+\nu_n*\xi_n.
\tag{10}
$$

Collect all corrections into one positive measure

$$
B=\sum_{n\geq0}(P_n+N_n).
$$

Writing $b=m(B)$, we have

$$
b\leq\frac13<\frac12.
$$

Define a second positive measure by the convolution series

$$
T=\sum_{k\geq1}B^{*k}.
$$

Multiplicativity of mass gives

$$
m(T)=\sum_{k\geq1}b^k
=\frac{b}{1-b}<1.
\tag{11}
$$

Separating the initial term yields the renewal identity

$$
T=B+T*B.
\tag{12}
$$

Both $B$ and $T$ are common to the entire sequence.

The choice of $T$ serves two purposes. Its renewal identity will allow each individual correction to be incorporated while preserving positivity. Its mass is strictly below one, so a further geometric convolution series can be normalized into a probability law.

### 6.1 Preserving positivity

Fix an index $n$, abbreviating

$$
P=P_n,\quad N=N_n,\quad
X=\xi_n,\quad Y=\nu_n*\xi_n.
$$

Write

$$
B=P+N+W,
$$

where $W$ is the sum of all remaining corrections. Equation (10) becomes

$$
P*X+X=N*X+Y.
\tag{13}
$$

We seek a positive measure $S$ such that

$$
S*X+Y=T*Y+X.
\tag{14}
$$

The significance of this identity will become clear in Section 6.2, where geometric convolution series turn it into the required equality of probability laws.

Positivity is essential because $S$ will ultimately generate an actual probability distribution.

#### Motivation for the construction

Temporarily allowing signed measures, write

$$
D=P-N.
$$

Equation (13) says

$$
Y=X+D*X.
$$

Substituting this into the desired identity (14) gives

$$
S*X+X+D*X=T*X+T*D*X+X.
$$

This suggests choosing

$$
S=T+T*D-D.
$$

Such a choice would satisfy the required identity by direct substitution. The difficulty is ensuring that $S$ is positive.

The renewal identity (12) resolves this difficulty. It allows us to rewrite the candidate as

$$
\begin{aligned}
S
&=B+T*B+T*D-D\\
&=(B-D)+T*(B+D).
\end{aligned}
$$

Since $B=P+N+W$, we have

$$
B-D=2N+W,
$$

$$
B+D=2P+W.
$$

Both expressions are positive measures.

This calculation explains the reason for aggregating both correction parts in $B$ and then passing to the renewal measure $T$. The aggregate contains enough of each individual correction to eliminate the potentially negative terms.

The construction can now be verified entirely within positive measures.

#### Verification with positive measures

Define

$$
F=2N+W,\qquad G=2P+W.
$$

Using (13) and $B=P+N+W$, we obtain

$$
\begin{aligned}
F*X+Y
&=(N*X+Y)+(N*X+W*X)\\
&=(P*X+X)+(N*X+W*X)\\
&=B*X+X.
\end{aligned}
$$

Thus

$$
F*X+Y=B*X+X.
\tag{15}
$$

Similarly,

$$
\begin{aligned}
G*X+X
&=(P*X+X)+(P*X+W*X)\\
&=(N*X+Y)+(P*X+W*X)\\
&=B*X+Y.
\end{aligned}
$$

Hence

$$
G*X+X=B*X+Y.
\tag{16}
$$

Convolving (16) with $T$ gives

$$
G*X*T+X*T=B*X*T+Y*T.
$$

Equation (12) implies

$$
\begin{aligned}
X*T
&=X*(B+T*B)\\
&=B*X+B*X*T.
\end{aligned}
$$

Substitution gives

$$
G*X*T+B*X+B*X*T
=
B*X*T+Y*T.
$$

Cancelling the common finite measure $B*X*T$ yields

$$
B*X+G*X*T=T*Y.
\tag{17}
$$

Now set

$$
S=F+G*T.
$$

Every term is positive and finite. Combining (15) and (17),

$$
\begin{aligned}
S*X+Y
&=F*X+Y+G*X*T\\
&=B*X+X+G*X*T\\
&=T*Y+X.
\end{aligned}
$$

This proves (14).

Taking total masses there, and remembering that $X$ and $Y$ are probability laws, gives

$$
m(S)+1=m(T)+1.
$$

Hence

$$
m(S)=m(T)<1.
$$

Although $S$ depends on the chosen index, its mass agrees with that of the common measure $T$.

### 6.2 Geometric convolution series

For any positive measure $Q$ with $m(Q)<1$, define

$$
R_Q=\sum_{k\geq0}Q^{*k},
\qquad Q^{*0}=\delta_0.
$$

This measure is finite and satisfies

$$
R_Q=\delta_0+R_Q*Q,
\qquad
m(R_Q)=\frac1{1-m(Q)}.
\tag{18}
$$

Its normalized version

$$
\Gamma(Q)=(1-m(Q))R_Q
$$

is therefore a probability law.

The purpose of these geometric series is to transform the additive measure identity (14) into a convolution factorization. In signed-measure notation, (14) could be written as

$$
(\delta_0-S)*X=(\delta_0-T)*Y.
$$

The geometric series $R_S$ and $R_T$ formally invert the corresponding factors. The following argument implements that idea using only positive measures and cancellation under addition.

We claim that (14) implies

$$
R_T*X=R_S*Y.
\tag{19}
$$

To verify this, let

$$
H=R_T*R_S.
$$

Convolve (14) with $H$, obtaining

$$
H*S*X+H*Y=H*T*Y+H*X.
$$

Using the renewal identity for $R_S$ gives

$$
\begin{aligned}
H*X
&=R_T*(\delta_0+R_S*S)*X\\
&=R_T*X+H*S*X.
\end{aligned}
$$

Similarly, using the renewal identity for $R_T$,

$$
\begin{aligned}
H*Y
&=R_S*(\delta_0+R_T*T)*Y\\
&=R_S*Y+H*T*Y.
\end{aligned}
$$

Substitution yields

$$
\begin{aligned}
&H*S*X+R_S*Y+H*T*Y\\
&\qquad=H*T*Y+R_T*X+H*S*X.
\end{aligned}
$$

All these measures are finite. Cancelling the common additive terms proves (19).

Because $S$ and $T$ have equal mass, their normalization factors coincide. Multiplying (19) by this common factor yields

$$
\Gamma(T)*X=\Gamma(S)*Y.
$$

Restoring the index, define

$$
\rho=\Gamma(T),\qquad \eta_n=\Gamma(S_n).
$$

Since $X=\xi_n$ and $Y=\nu_n*\xi_n$, associativity and commutativity of convolution give

$$
\boxed{\rho*\xi_n=\nu_n*\eta_n*\xi_n}
\qquad\text{for every }n.
$$

The construction of $\rho$ depends only on the aggregate measure $B$. Thus the same probability law works simultaneously for every exposure in the sequence, proving Lemma 2. $\square$

*Lean correspondence.* The correction aggregation uses `correction_budgets` and `split_sum_at`. The renewal construction appears in `renewal_eq` and `renewal_mass`. The central positivity calculation is `positive_transfer`. The final conversion into probability laws uses `visits_transfer`, `geometricLaw` and `factor_of_transfer`. These ingredients are assembled in `Payoff.commonBound_of_smallCorrections`.

## 7. Completing the impossibility proof

Let $A$ be any everywhere-finite, nonnegative additive statistic, and fix an arbitrary $\mu\in\mathcal P$.

Apply Lemma 2 to

$$
\nu_n=\mu^{*(n+1)},\qquad n=0,1,2,\ldots.
$$

There exists a single probability law $\rho$ such that, for every $n$, suitable probability laws $\eta_n,\xi_n$ satisfy

$$
\rho*\xi_n=\nu_n*\eta_n*\xi_n.
$$

Lemma 1 gives

$$
A(\nu_n)\leq A(\rho)
\qquad\text{for every }n.
$$

Repeated additivity yields

$$
A(\nu_n)=A(\mu)+nA(\mu)=(n+1)A(\mu).
$$

Consequently,

$$
(n+1)A(\mu)\leq A(\rho)
\qquad\text{for every }n.
$$

Suppose $A(\mu)>0$. Since $A(\rho)$ is a finite real number, the Archimedean property of $\mathbb R$ allows us to choose a natural number $n$ such that

$$
n>\frac{A(\rho)}{A(\mu)}.
$$

It follows that

$$
nA(\mu)>A(\rho).
$$

On the other hand, nonnegativity gives

$$
nA(\mu)
\leq(n+1)A(\mu)
\leq A(\rho),
$$

a contradiction.

Thus $A(\mu)\leq0$. Nonnegativity supplies the reverse inequality, so

$$
A(\mu)=0.
$$

Since $\mu$ was arbitrary,

$$
\boxed{A\equiv0.}
$$

Conversely, the zero statistic plainly satisfies nonnegativity and additivity. This establishes the full characterization and excludes strict positivity anywhere. $\square$

The formal argument uses `Payoff.copies`, `Payoff.copies_value` and `Payoff.vanishes_of_commonBound`. The characterization is `Payoff.nonnegative_additive_iff_zero`. The final existential negation follows through `Payoff.noStatistic_of_smallCorrections` and `resolution`.

## 8. Economic example and interpretation

Consider a fair gamble paying one monetary unit with probability $1/2$ and losing one monetary unit otherwise. Its law is

$$
\mu=\tfrac12\delta_{-1}+\tfrac12\delta_1.
$$

Its variance is one, and a portfolio of $k$ independent copies has variance $k$.

Suppose a proposed universal risk statistic assigns this gamble a positive value $a$. Independent additivity then assigns the portfolio risk $ka$.

The simultaneous bound constructs a single admissible payoff distribution $\rho$ whose statistic must satisfy

$$
A(\rho)\geq ka
\qquad\text{for every positive integer }k.
$$

Such a finite value cannot exist.

This example illustrates why the unrestricted domain matters even when the exposure under evaluation is exceptionally simple. The contradiction involves auxiliary distributions that need not possess the moments required by conventional risk measures.

Indeed, the smoothing law $V$ constructed in Section 4 has infinite second moment. Its density gives

$$
\begin{aligned}
\int_{\mathbb R}x^2\,V(dx)
&=\frac1C\int_{\mathbb R}(1-\cos x)\,dx\\
&=\infty.
\end{aligned}
$$

To see the divergence directly, for every $R>0$,

$$
\int_{-R}^{R}(1-\cos x)\,dx
=2R-2\sin R,
$$

which tends to infinity as $R\to\infty$.

Every positive rescaling of $V$ also has infinite second moment. For $c>0$,

$$
\int_{\mathbb R}x^2\,(D_cV)(dx)
=
c^2\int_{\mathbb R}x^2\,V(dx)
=
\infty.
$$

In particular, the auxiliary noise laws $\xi_n$ supplied by the construction in Section 5 lie outside the finite-second-moment domain.

This explains precisely why the proof cannot be applied unchanged to variance on its conventional domain. The comparison in Lemma 1 requires a finite value for the auxiliary noise, whereas variance is unavailable as a finite statistic on these smoothing laws.

The result places a precise limitation on the design of risk accounting systems. An analyst seeking a nontrivial, nonnegative and independently additive measure of risk must relinquish at least one element of the full-domain, everywhere-finite formulation. Restricting the admissible distribution class is one economically familiar response.

## 9. Scope, attribution and verification limits

The theorem concerns independent monetary aggregation. It makes no assertion about how a statistic should behave under dependent aggregation, diversification with arbitrary correlations, or stochastic dominance.

Three boundaries are particularly important.

- **Restricted distribution domains.** Variance on the class of finite-second-moment distributions demonstrates that a nontrivial statistic can exist on a smaller convolution-closed domain. The smoothing laws used in this proof fall outside that class.

- **Extended-real values.** The proof cancels finite statistic values and ultimately uses a finite upper bound. It does not establish the corresponding impossibility when $+\infty$ is permitted.

- **Signed statistics.** Nonnegativity is indispensable to the comparison in Lemma 1. The argument does not resolve the unrestricted signed-valued question.

The proof also imposes no regularity on the statistic. Dominated convergence and Fubini's theorem apply to the auxiliary measure constructions. Their use introduces no implicit continuity or measurability assumption on $A$.

The signed-measure calculations in Sections 4 and 6 serve to motivate the constructions. Every measure identity required for the proof is established using positive measures. The cancellations involved are cancellations of finite additive terms or finite real statistic values. No cancellation of a common convolution factor is assumed.

**Source attribution.** Tobias Fritz, Xiaosheng Mu and Omer Tamuz, [*Monotone Additive Statistics on Heavy-tailed Convolution Semigroups*](https://tamuz.caltech.edu/papers/monotone_homomorphisms.pdf#page=18), Sankhya A (2026), §7, first question, author PDF p. 18. The supplied FE-248 working formulation specifies the exact domain and quantifiers addressed here.

### Prior work and verification

[Tobias Fritz, Xiaosheng Mu and Omer Tamuz](https://arxiv.org/pdf/1912.01733v6#page=18) proved a result under stochastic monotonicity and asked in Section 7 whether nonnegativity alone rules out nonzero additive statistics. The result here covers arbitrary distributions, including heavy tails. It leaves the signed-valued question open.

**Classical precedents.** [Ruzsa and Székely (1983)](https://doi.org/10.1007/BF01352002) studied convolution smoothing. Their [1985 paper, Sections 3–4](https://doi.org/10.1007/BF02451431) already gives the local cancellation and Fourier techniques that also provide a route to this conclusion. [Mattner (2004)](https://doi.org/10.1007/s00440-004-0354-y) ruled out nontrivial continuous homomorphisms. We present a formalized answer without a continuity assumption and make no claim that the smoothing method is new.

[Mark Whitmeyer](https://arxiv.org/abs/2608.10883) addressed the separate second question in Section 7, about convex order and distributions with finite second moment.

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.
