# FE-152 · Can fixed observation lists beat two signals per generation for everyone?

*Checked in Lean 4.36.0 · Human review pending*

**Source and attribution.** Krishna Dasaratha and Kevin He study [fixed predecessor lists](https://kevinhe.net/papers/aggregative.pdf#page=12) and raise the [asymmetric observation question](https://kevinhe.net/papers/aggregative.pdf#page=15). The fixed-list restriction is decisive. This note also analyzes an extension allowing lists to vary with the generation.

## 1. The question and its resolution

Consider a sequential social-learning economy with a fixed number $K$ of agents in each generation. Every agent receives an independent private signal conditional on the state and observes selected actions from the immediately preceding generation. Actions reveal posterior probabilities.

Can an asymmetric observation network allow **every recurring position** to aggregate more than two private signals per generation?

**No for fixed lists.** Some position has upper cumulative rate at most $2-1/K$, even if the lists are asymmetric. Full observation attains this ceiling. **Yes for a larger class** allowing time-varying lists and measuring lower cumulative rates in sufficiently large cohorts. The distinction between the two settings matters for the original question.

Write $r_{g,i}$ for the effective number of private signals incorporated into the action at position $i$ in economic generation $g$. The principal affirmative result concerns the lower asymptotic cumulative rate

$$
\underline{\lambda}_i
=
\liminf_{g\to\infty}\frac{r_{g,i}}{g}.
$$

There exists a deterministic, time-varying observation schedule with 298 positions satisfying

$$
\boxed{
\frac{r_{g,i}}{g}\ge 2.00005
\qquad\text{for every }g\ge2
\text{ and every }i.
}
$$

A related construction with 600 positions guarantees $2.25$. Both constructions admit genuinely asymmetric observation matrices at arbitrarily late dates. A 299-position modification achieves asymmetry at every transition while preserving the lower asymptotic guarantee of $2.00005$.

The development also establishes a stronger existence result. For any prescribed finite target rate, every sufficiently large fixed cohort admits a deterministic schedule under which each agent after generation one observes exactly two distinct predecessors and every position exceeds the target in lower asymptotic rate. These schedules also have asymmetric observation matrices at arbitrarily late dates.

To specify asymmetry precisely, let $S_g(i)$ be the set of positions in generation $g$ observed by position $i$ in generation $g+1$. An observation matrix is asymmetric at transition $g$ if there exist positions $i,j$ such that

$$
j\in S_g(i)
\qquad\text{and}\qquad
i\notin S_g(j).
$$

This is the definition `AsymmetricAt` in the formal development.

An important further conclusion is that matrix asymmetry is unnecessary for the numerical gains. The 298-position construction also works with a symmetric observation matrix at every transition. Its two groups still follow different observation rules.

Time variation has a different status. Define

$$
\beta_K=2-\frac1K.
$$

Since $K$ is finite and positive, $1\le\beta_K<2$.

The affirmative results coexist with the following impossibility results.

| Interpretation or restriction | Conclusion |
|---|---|
| Lower asymptotic cumulative rates with arbitrary deterministic schedules | Every position can exceed two |
| Ordinary cumulative rate limits at every position | Some position has limiting rate at most $\beta_K$ |
| Fixed observation lists | Some position has whole-sequence limsup rate at most $\beta_K$ |
| Periodic observation lists | Some position has limsup rate at most $\beta_K$ along one calendar phase |
| Average growth of the cohort minimum over a fixed-length window | For every $\varepsilon>0$, arbitrarily late windows have average growth below $\beta_K+\varepsilon$ |
| Full observation of every preceding cohort | Every position's ordinary rate converges to $\beta_K$ |

Thus arbitrary deterministic time variation can permit cumulative learning rates that fixed or periodic schedules cannot achieve. The successful schedules necessarily exhibit nonconvergence of the cumulative rate at some recurring position.

The fixed-window conclusion rules out a fixed positive margin above $\beta_K$ sustained over every sufficiently late window of a given length. It permits growth strictly above $\beta_K$ at every sufficiently late date when the excess becomes arbitrarily small. Full observation provides an example of this distinction.

The central economic distinction is between the accumulation of information over an expanding history and its incremental acquisition over short intervals.

Throughout, economic generation $g$ corresponds to Lean index $t=g-1$. In particular,

$$
r_{g,i}=\texttt{rowCount}\ S\ (g-1)\ i,
\qquad
\frac{r_{g,i}}g=\texttt{rowRate}\ S\ i\ (g-1).
$$

The formal declaration `benchmark` defines $\beta_K$. Appendix A maps the principal mathematical claims to the corresponding Lean declarations.

## 2. Economic primitives and effective information

### 2.1 Signals, observations, and incentives

The unknown state is $\theta\in\{-1,1\}$, with common prior

$$
\Pr(\theta=1)=\pi,\qquad 0<\pi<1.
$$

Each agent receives a private signal

$$
s_{g,i}=\theta+\varepsilon_{g,i},
\qquad
\varepsilon_{g,i}\sim N(0,\sigma^2),
\qquad \sigma>0,
$$

where the disturbances are independent conditional on the state.

The position set $I$ is finite and nonempty, with $|I|=K$. An observation schedule specifies a set $S_g(i)\subseteq I$ for every transition $g$ and successor position $i$. Generation one has no social observations.

The schedule is deterministic. An agent's available information consists of its own private signal and the precisely observed actions at the designated positions in the immediately preceding generation.

An agent chooses $a\in[0,1]$ to minimize squared error in predicting the indicator of the positive state. Given posterior probability $q$, conditional expected loss is

$$
L(q,a)=q(1-a)^2+(1-q)a^2.
$$

Completing the square yields

$$
L(q,a)=L(q,q)+(a-q)^2.
$$

Consequently, for any specified posterior $q$, the unique optimal action is $a=q$. The economic importance of this specification is that a precisely observed action communicates a continuously valued belief.

There is a distinction between this pointwise decision problem and identification of an entire strategy profile. The formal economic optimality condition requires conditional loss minimization almost surely under each conditional state law. Different optimal profiles may therefore prescribe different feasible actions on null observations. Their realized reports agree almost surely under each state, as established in Section 3.

### 2.2 Measuring information in private-signal units

For an interior action $a$, define its reported evidence by removing prior log odds,

$$
\ell(a)
=
\log\frac{a}{1-a}
-
\log\frac{\pi}{1-\pi}.
$$

A single Gaussian private signal has log likelihood ratio

$$
\log\frac{f_1(s)}{f_{-1}(s)}
=
\frac{2s}{\sigma^2}.
$$

The sum of the log likelihood ratios from $m$ independent signals therefore has conditional distribution

$$
N\left(
\frac{2\theta m}{\sigma^2},
\frac{4m}{\sigma^2}
\right).
$$

This motivates a real-valued extension. An action has effective count $r\ge0$ if, under each state,

$$
\boxed{
\ell(a)\mid\theta
\sim
N\left(
\frac{2\theta r}{\sigma^2},
\frac{4r}{\sigma^2}
\right).
}
\tag{1}
$$

At $r=0$, the distribution is interpreted as a point mass at zero.

Equivalently, if $Z\sim N(0,\sigma^2)$, the evidence has the conditional law of

$$
\frac{2(\theta r+\sqrt r\,Z)}{\sigma^2}.
$$

This is the formulation used by `countLaw`.

The definition measures the statistical informativeness of the report. A fractional count is meaningful because the Gaussian experiment admits a continuous precision parameter.

The count is uniquely identified. In the positive state, for $r>0$,

$$
\Pr(\ell(a)>0\mid\theta=1)
=
\Pr(Z>-\sqrt r),
$$

which increases strictly with $r$. At count zero, the evidence is identically zero, so the probability of strictly positive evidence is zero.

The canonical reports constructed below are interior for every raw signal realization. Arbitrary optimal profiles are interior almost surely under each state law. Their ordinary log odds may be undefined on exceptional observations where they report zero or one. Any measurable real-valued extension on those null events gives the same evidence distribution. Lean's total real-valued operations provide such an extension in the formal definitions.

### 2.3 Individual and pooled information

An individual effective count measures the information communicated by a single action.

For a group $A\subseteq I$ in generation $g$, we will also consider the **pooled information** $P_g(A)$. This is the effective count available to a hypothetical Bayesian observer who sees all the reports of the group, knows their joint distribution, and receives no additional private signal.

Individual members of $A$ need not possess this pooled information. In particular, two highly correlated reports can jointly reveal substantially more information than either report reveals separately.

The affirmative constructions exploit this distinction. They create groups whose joint information becomes unusually valuable, then arrange observation transitions that make this information available to individual successors.

The next section derives the exact geometric representation of both individual and pooled information.

## 3. Why Bayesian learning becomes a projection problem

The constructive argument depends on an exact geometric representation of Bayesian aggregation.

Fix a finite horizon and collect all private signals into a vector $s$. Introduce one orthonormal coordinate $e_{g,i}$ for each private signal and let

$$
u=\sum_{g,i}e_{g,i}.
$$

Conditional on the state, the assembled signal vector has mean $\theta u$ and covariance matrix $\sigma^2 I$.

For a coefficient vector $x$, the scalar statistic $\langle s,x\rangle$ has conditional mean and variance

$$
\theta\langle u,x\rangle,
\qquad
\sigma^2\|x\|^2.
$$

We call $\langle u,x\rangle$ the **state loading** of the statistic. The squared norm $\|x\|^2$ determines its conditional noise variance up to the common factor $\sigma^2$.

Call a statistic calibrated when

$$
\langle u,x\rangle=\|x\|^2.
$$

For such a statistic, the report with net log odds $2\langle s,x\rangle/\sigma^2$ has effective count $\|x\|^2$ by (1).

We distinguish throughout between a coefficient vector $x$, the realized scalar statistic $\langle s,x\rangle$, and the posterior probability reported as an action. Linear operations on coefficient vectors represent linear operations on decoded statistics.

### 3.1 Information spaces and Bayesian reports

Suppose the available linear observations span a subspace $V$. Let $p$ be the orthogonal projection of $u$ onto $V$. Equivalently,

$$
p\in V,\qquad
\langle p,v\rangle=\langle u,v\rangle
\quad\text{for every }v\in V.
\tag{2}
$$

Taking $v=p$ proves calibration.

The candidate posterior report associated with $p$ is

$$
a(s)=
\frac{\pi\exp(2\langle s,p\rangle/\sigma^2)}
{\pi\exp(2\langle s,p\rangle/\sigma^2)+1-\pi}.
\tag{3}
$$

This report is strictly between zero and one for every $s$.

To establish feasibility, suppose predecessor actions have the form (3), with their respective coefficient vectors. Each observed action can be decoded into its scalar statistic by removing prior log odds and multiplying by $\sigma^2/2$. Every linear combination of those statistics and the agent's own private signal is consequently measurable with respect to the agent's observations.

A further argument establishes that (3) is the actual Bayesian posterior under the primitive signal laws. This step matters because observed predecessor statistics can be highly correlated.

Translate the raw signal vector by

$$
v=2(u-p).
$$

Equation (2) implies $v\perp V$. Thus the translation leaves the agent's observations unchanged. It also leaves $\langle s,p\rangle$ unchanged.

Writing $f_+$ and $f_-$ for the full conditional signal densities, expansion of the Gaussian exponent gives

$$
f_+(s+v)
=
f_-(s)
\exp\left(\frac{2\langle s,p\rangle}{\sigma^2}\right).
$$

Indeed,

$$
\begin{aligned}
\|s+v-u\|^2
&=\|s+u-2p\|^2\\
&=\|s+u\|^2-4\langle s,p\rangle,
\end{aligned}
$$

where the last equality uses calibration.

Let $O$ denote the agent's observation variable. Combining the density identity with (3), the invariance of $O$, and translation invariance of Lebesgue measure establishes

$$
\pi E_+[(1-a)h(O)]
=
(1-\pi)E_-[a h(O)]
\tag{4}
$$

for every nonnegative measurable test function $h$ of the observation variable.

Equation (4) is the integrated conditional-posterior identity. Together with feasibility and measurability, it establishes Bayesian rationality directly under the original signal distribution. The argument remains valid when the observed statistics are linearly dependent.

The Gaussian marginal calculation follows from the fact that every unit direction of the centered signal vector has distribution $N(0,\sigma^2)$. In particular, if $x$ is calibrated and has positive squared norm, then

$$
\langle s,x\rangle\mid\theta
\overset{d}{=}
\theta\|x\|^2+\|x\|Z,
\qquad Z\sim N(0,\sigma^2).
$$

Substitution into the net log odds of (3) establishes the effective-count formula.

### 3.2 The exact recursion

Write $x_{g,i}$ for the calibrated coefficient vector of the canonical report at position $i$. For a group $A\subseteq I$, define its pooled coefficient vector and pooled information by

$$
p_g(A)
=
\operatorname{proj}_{\operatorname{span}\{x_{g,j}:j\in A\}}u,
\qquad
P_g(A)=\|p_g(A)\|^2.
$$

The empty group has pooled count zero.

This projection gives the information available from observing all the actions in $A$. It accounts for their dependence through the geometry of their coefficient vectors.

The new private coordinate is orthogonal to the entire preceding history. It has unit squared norm and unit state loading. Therefore

$$
x_{1,i}=e_{1,i},
$$

and subsequent reports satisfy

$$
x_{g+1,i}
=
p_g(S_g(i))+e_{g+1,i}.
$$

Taking squared norms gives the fundamental recursion

$$
\boxed{
r_{g+1,i}=1+P_g(S_g(i)).
}
\tag{5}
$$

In particular,

$$
r_{1,i}=1,
\qquad
P_1(A)=|A|.
$$

Pooled information is monotone under inclusion of observation sets. Moreover, a pool dominates the count of every member of the group. Consequently, observing position $j$ implies

$$
r_{g+1,i}\ge r_{g,j}+1.
\tag{6}
$$

Another useful identity holds along every observation edge. If $j\in S_g(i)$, the projection equations and freshness of the private coordinate give

$$
\langle x_{g+1,i},x_{g,j}\rangle
=
\|x_{g,j}\|^2.
$$

Expanding the squared distance yields

$$
\boxed{
\|x_{g+1,i}-x_{g,j}\|^2
=
r_{g+1,i}-r_{g,j}.
}
\tag{7}
$$

Two general projection comparisons will be useful.

First, if $p=\operatorname{proj}_V u$ and $w$ is any vector satisfying

$$
\langle w,v\rangle=\langle u,v\rangle
\quad\text{for all }v\in V,
$$

then

$$
\|p\|^2\le\|w\|^2.
$$

The comparison vector $w$ may lie outside $V$. The inequality follows because $w-p$ is orthogonal to $p$.

Second, if $x\in V$, then for every real $k$,

$$
\|p\|^2
\ge
2k\langle u,x\rangle-k^2\|x\|^2.
$$

This follows from expanding $\|p-kx\|^2\ge0$. Signed linear combinations of observed statistics can therefore certify lower bounds on pooled information.

These comparisons provide complementary tools. The first will establish upper bounds for restricted schedules. The second will establish information gains in the constructive examples.

### 3.3 Identification for arbitrary optimal profiles

The geometric recursion is derived from Bayesian behavior.

Start with two feasible posterior reports $a$ and $b$ whose observation variables agree almost surely under each state law. Their respective measurable strategies allow the positive part of their difference to serve as a common observation test, up to null events.

Applying the balance identity (4) to both reports and subtracting gives

$$
\pi E_+\!\left[(a-b)_+^2\right]
+
(1-\pi)E_-\!\left[(a-b)_+^2\right]
=0.
$$

The subtraction is legitimate because the reports and the chosen test are bounded.

Both terms are nonnegative, and both prior weights are strictly positive. Hence $a\le b$ almost surely under each state law. Reversing the roles of the reports gives equality almost surely under each law.

Sequential induction now identifies arbitrary optimal profiles. In generation one, all profiles have the same private observations. Suppose their actions agree almost surely with the canonical actions through generation $g$. Since the cohort is finite, all predecessor actions observed by a successor agree simultaneously almost surely under each state. The successor's observation variable therefore agrees almost surely with its canonical counterpart. Posterior uniqueness applies again.

The equivalence between conditional quadratic-loss minimization and posterior reporting then establishes that every optimal profile satisfies

$$
A_{g,i}(s)=a^{\mathrm{can}}_{g,i}(s)
$$

almost surely under each conditional state law.

The canonical strategy is interior for every raw signal realization and uniquely optimal given its specified posterior at that realization. Arbitrary optimal profiles retain freedom on null observations. This freedom has no effect on the conditional evidence distributions or effective counts.

The finite-horizon constructions are also consistent. Extending a history preserves all earlier coefficient inner products, realized canonical statistics, reports, and observations. The longer signal law restricts to the original shorter signal law. One measurable strategy for each agent implements its canonical action on every horizon containing that agent.

Finally, the declaration `economic_counts_iff` identifies the entire economically defined count path,

$$
\texttt{EconomicCounts}\ P\ S\ r
\quad\Longleftrightarrow\quad
r=\texttt{rowCount}\ S.
$$

Here `EconomicCounts` is defined through the existence, at every finite horizon, of an optimal profile with the specified conditional evidence distributions. Its definition imposes no projection recursion on strategies.

The stronger identification result applies to every optimal profile on every finite horizon. In particular, the effective counts depend only on the schedule. The same numerical count path applies to every admissible prior, every positive noise level, and every economically optimal profile.

## 4. The two-team construction

The affirmative construction exploits differences in how groups retain and transform common inherited evidence.

Divide the cohort into two teams of equal size $n$. At every economic generation

$$
g=1,2,4,8,\ldots,
$$

the next generation observes the entire preceding cohort. Call these transitions **resets**.

Between resets, the teams use different observation rules.

- Each member of the first team observes one predecessor in that team, according to a fixed permutation.
- Each member of the second team observes every predecessor in the second team.

Fix a block beginning at reset generation $g$, and let

$$
R=P_g(I)
$$

be the information pooled at its beginning. The block contains $g$ transitions and ends at generation $2g$.

For $1\le j\le g$, let $a_j$ denote the average coefficient vector of the first team in generation $g+j$, and let $p_j$ denote the pooled coefficient vector of the second team in that generation.

The initialization at $j=0$ requires care. Define the auxiliary summaries

$$
a_0=p_0=p_g(I).
$$

These represent the common inherited whole-cohort statistic supplied by the reset. The actual first-team average and actual second-team pool in generation $g$ need not coincide.

After the reset transition, the summaries $a_1,p_1$ are the actual team summaries. All subsequent updates within the block use their respective team observation rules.

The objective is to show that the two summaries jointly contain enough information to renew a strong pooled-information bound at generation $2g$.

### 4.1 Evolution of the summaries

Let $f$ and $h$ be the respective team averages of the newest private coordinates. Their orthogonality properties imply

$$
\|f\|^2=\|h\|^2=\frac1n,
\qquad
\langle f,h\rangle=0,
$$

and both have state loading one. They are also orthogonal to the preceding history.

Suppress the subscript $j$ and use primes for the next summaries.

The first team's permutation preserves its average inherited statistic. Its update is therefore

$$
a'=a+f.
$$

The same formula holds at the first transition because every member initially inherits the common whole-cohort statistic.

For the second team, every member inherits the same pooled statistic $p$. Writing $Q=\|p\|^2$, the projection equations give

$$
p'=b(p+h),
\qquad
b=\frac{Q+1}{Q+1/n}.
\tag{8}
$$

Indeed, $p+h$ is the average of the new second-team coefficient vectors and therefore belongs to their span. The corresponding realized statistic is an average of decoded scalar statistics. Directly averaging posterior probabilities would generally give a different quantity.

For each new coefficient vector $p+e_i$,

$$
\langle p+h,p+e_i\rangle=Q+\frac1n,
$$

while its required state loading is $Q+1$. Multiplication by $b$ gives the required projection equations.

The new squared norm satisfies

$$
\begin{aligned}
\|p'\|^2
&=\frac{(Q+1)^2}{Q+1/n}\\
&=Q+2-\frac1n
+\frac{(1-1/n)^2}{Q+1/n}.
\end{aligned}
$$

For $Q\ge n\ge1$, the last term lies between zero and $1/n$. Consequently,

$$
Q+2-\frac1n\le\|p'\|^2\le Q+2.
\tag{9}
$$

Also $b\ge1$.

The two teams thus transform their inherited statistics differently. The first team preserves the inherited coefficient in its average. The second team repeatedly rescales its inherited statistic as part of Bayesian pooling.

### 4.2 A contrast with controlled noise

Suppose $R\ge n$. The key invariant, formalized as `SplitInfo`, consists of calibration of $p$, the inequalities

$$
\begin{aligned}
\langle u,a\rangle&=R+j,\\
R+(2-1/n)j&\le\|p\|^2\le R+2j,\\
\langle a,p\rangle^2&\le R\|p\|^2,
\end{aligned}
\tag{10}
$$

and the existence of some $c\in[0,1]$ such that

$$
\|a-cp\|^2\le\frac{2j}{n}.
\tag{11}
$$

At $j=0$, the auxiliary initialization gives all these properties immediately, with $c=1$.

The loading of $a$ increases by one per transition. The bounds on $\|p\|^2$ follow from (9), which remains applicable because the pooled count is always at least $R\ge n$.

For the cross-product bound, orthogonality gives

$$
\langle a',p'\rangle=b\langle a,p\rangle.
$$

Consequently,

$$
\begin{aligned}
\langle a',p'\rangle^2
&\le b^2R\|p\|^2\\
&\le b^2R\left(\|p\|^2+\frac1n\right)\\
&=R\|p'\|^2.
\end{aligned}
$$

To see why (11) persists, suppose it holds before the update. Choose

$$
c'=\frac cb.
$$

Since $b\ge1$, the new coefficient remains in $[0,1]$. Moreover,

$$
a'-c'p'=(a-cp)+(f-ch).
$$

The two terms on the right are orthogonal. The additional squared norm is

$$
\|f-ch\|^2=\frac{1+c^2}{n}\le\frac2n.
$$

Thus

$$
\|a'-c'p'\|^2
\le
\frac{2(j+1)}n.
$$

The two team summaries consequently admit a signed contrast with controlled conditional noise variance.

The information content of this contrast requires a more careful interpretation. Its own state loading is

$$
\langle u,a-cp\rangle
=
R+j-c\|p\|^2.
$$

The invariant does not establish a positive lower bound on this expression.

For example, at $j=1$, the inductively constructed coefficient is $c=1/b$, and

$$
a=p_0+f,\qquad p=b(p_0+h).
$$

Hence

$$
a-cp=f-h,
\qquad
\langle u,f-h\rangle=0.
$$

This statistic has the same marginal distribution in both states. Nevertheless, its conditional noise is correlated with the noise in the second team's pooled statistic, since

$$
\langle f-h,p\rangle=-\frac bn.
$$

Observing the contrast can therefore improve inference by helping to remove correlated noise from $p$.

The next section establishes the relevant quantitative result. It concerns the additional information available from observing $a$ jointly with $p$.

## 5. Turning pooled information into a uniform individual guarantee

Let $z$ be the full cohort's pooled coefficient vector after $j>0$ transitions of the block, and write

$$
P=\|z\|^2,\quad Q=\|p\|^2,\quad
C=\langle a,p\rangle,\quad D=\|a-cp\|^2.
$$

Both $a$ and $p$ lie in the full cohort's span. The projection equations imply

$$
\langle z-p,p\rangle=0,
\qquad
\|z-p\|^2=P-Q.
$$

The quantity $P-Q$ measures the additional information obtained by observing the full cohort beyond the information already available from the second team.

### 5.1 Residualizing the first-team statistic

To isolate the contribution of $a$ beyond $p$, define

$$
w=a-\frac{C}{Q}p.
$$

The denominator is positive because $Q\ge R\ge n\ge1$.

This is the residual obtained by projecting $a$ orthogonally away from $p$. It satisfies

$$
\boxed{
\begin{aligned}
\langle w,p\rangle&=0,\\
\langle u,w\rangle&=R+j-C,\\
\|w\|^2&\le\|a-cp\|^2\le\frac{2j}{n}.
\end{aligned}
}
\tag{12}
$$

The first identity follows from the definition of $C$. The second uses calibration of $p$, which gives $\langle u,p\rangle=Q$. The norm bound follows because $C/Q$ minimizes $\|a-dp\|^2$ over all real $d$.

More explicitly,

$$
\|a-cp\|^2
=
\|w\|^2+
Q\left(c-\frac CQ\right)^2.
$$

The residualized statistic therefore has controlled noise and a state loading that can be bounded using (10).

This distinction explains the first-transition example in Section 4.2. The raw contrast $f-h$ has zero state loading. Its residual after removing the component parallel to $p$ has loading

$$
R+1-C
=
R+1-bR
=
\frac bn>0.
$$

The joint observation provides information through the ability to distinguish correlated components of the two statistics.

The supplied Lean proof implements the same argument directly through the residual $z-p$. In particular,

$$
\begin{aligned}
\langle z-p,a-cp\rangle
&=\langle z-p,a\rangle\\
&=\langle u,a\rangle-\langle p,a\rangle\\
&=R+j-C.
\end{aligned}
$$

Here the coefficient $c$ disappears because $z-p$ is orthogonal to $p$.

Expanding the nonnegative squared norm

$$
\|(z-p)-k(a-cp)\|^2
$$

therefore gives, for every real $k$,

$$
P-Q\ge 2k(R+j-C)-k^2D.
\tag{13}
$$

The same inequality follows from applying the corresponding comparison to $w$ and using $\|w\|^2\le D$.

### 5.2 A quantitative lower bound on pooled information

Set

$$
y=1+\frac Rj.
$$

By (10),

$$
C^2\le R(R+2j)=(R+j)^2-j^2.
$$

It follows that

$$
R+j-C\ge\frac{j^2}{2(R+j)}
=\frac{j}{2y}.
$$

One way to obtain this inequality is to use

$$
2(R+j)(R+j-C)
=
(R+j)^2-C^2+(R+j-C)^2
\ge j^2.
$$

Thus the state loading of the residualized contrast is strictly positive.

Now use $D\le2j/n$ and choose $k=n/(4y)$ in (13). This gives

$$
\begin{aligned}
P-Q
&\ge
2\frac{n}{4y}\frac{j}{2y}
-
\left(\frac{n}{4y}\right)^2\frac{2j}{n}\\
&=\frac{nj}{8y^2}.
\end{aligned}
$$

Combining this with the lower bound on $Q$ yields

$$
\boxed{
\frac{P}{j}
\ge
y+1-\frac1n+\frac{n}{8y^2}.
}
\tag{14}
$$

The proof uses an explicit comparison weight and requires no division by the squared norm of the contrast.

The final term in (14) quantifies the extra information recoverable from the two team summaries. The second team's pooled statistic supplies the baseline $Q$, while the first team's average supplies an additional direction of observation.

### 5.3 Numerical certificates

For $y,c>0$, the elementary inequality

$$
(y+c)(y-2c)^2\ge0
$$

expands to

$$
y^3-3cy^2+4c^3\ge0.
$$

Consequently,

$$
y+\frac{n}{8y^2}\ge3c
\quad\text{whenever}\quad 32c^3\le n.
$$

This is the rational polynomial certificate used in the formal development.

For $n=149$, take $c=1.669$. Then

$$
32(1.669)^3=148.771241888<149
$$

and

$$
3(1.669)+1-\frac1{149}
=
6.0002885906\ldots>6.0002.
$$

Thus, for every $y>0$,

$$
y+1-\frac1{149}+\frac{149}{8y^2}>6.0002.
$$

At the block endpoint, $j=g$. Equation (14) implies

$$
P_{2g}(I)>6.0002g=3.0001(2g).
$$

Since $P_1(I)=298$, induction over powers of two establishes

$$
P_g(I)\ge3.0001g
$$

at every reset date, while maintaining the required lower bound $P_g(I)\ge149$.

For $n=300$, choose $c=2.1$. Then

$$
32(2.1)^3=296.352<300
$$

and

$$
3(2.1)+1-\frac1{300}>7.
$$

The resulting certificate gives

$$
P_g(I)\ge3.5g
$$

at every reset date of the 600-position construction, together with $P_g(I)\ge300$.

All terminating decimals in these certificates represent exact rational numbers.

### 5.4 Every position, including between resets

The pooled guarantee alone would leave the principal economic question unresolved. An individual agent might have access to only a small fraction of the cohort's pooled information.

Here the reset makes the entire inherited pool available to every successor. Every subsequent observation list is nonempty. Applying (6) repeatedly gives

$$
r_{g+j,i}\ge P_g(I)+j
$$

for every position and every $1\le j\le g$.

Consequently, in the 298-position construction,

$$
\begin{aligned}
\frac{r_{g+j,i}}{g+j}
&\ge
\frac{3.0001g+j}{g+j}\\
&\ge
\frac{3.0001+1}{2}\\
&=2.00005.
\end{aligned}
$$

The second inequality uses $j\le g$. Every generation after the first belongs to one of these intervals.

For example, the block beginning at generation 64 guarantees at least $192.0064$ pooled signals at its start. At generation 96 every position has at least $224.0064$ effective signals. At generation 128 every position has at least $256.0064$, preserving the required rate at the end of the block.

The corresponding 600-position calculation gives

$$
\frac{r_{g+j,i}}{g+j}
\ge
\frac{3.5g+j}{g+j}
\ge
\frac{3.5+1}{2}
=2.25.
$$

We have therefore established the uniform individual guarantees

$$
\boxed{
\begin{array}{ll}
K=298:& r_{g,i}/g\ge2.00005,\\[2mm]
K=600:& r_{g,i}/g\ge2.25,
\end{array}
\qquad g\ge2,\quad i\in I.
}
$$

These bounds apply simultaneously to all admissible priors, positive noise levels, and optimal profiles.

### 5.5 Why the cumulative rates fluctuate

The first team makes the distinction between cumulative and marginal information particularly transparent.

Every first-team member receives count $R+1$ immediately after the reset. Each subsequent first-team observation within the block is a singleton. Hence its inherited count is exactly its predecessor's count. Induction gives

$$
r_{g+j,i}=R+j,
\qquad
1\le j\le g,
$$

for every first-team position $i$.

Since all positions have at least this count, the cohort minimum also satisfies

$$
M_{g+j}:=\min_i r_{g+j,i}=R+j.
$$

The minimum therefore grows by exactly one per transition inside the block, following the initial reset.

For a first-team position, the difference between its cumulative rates immediately after the reset and at the block endpoint is

$$
\begin{aligned}
\frac{R+1}{g+1}-\frac{R+g}{2g}
&=
\frac{(g-1)(R-g)}{2g(g+1)}.
\end{aligned}
$$

In the 298-position example, $R\ge3.0001g$. Thus this difference is at least

$$
1.00005\,\frac{g-1}{g+1}.
$$

The difference stays bounded away from zero along large reset dates. This establishes that each first-team position fails to have an ordinary cumulative rate limit.

The corresponding conclusion follows for the 600-position construction using $R\ge3.5g$.

This is a direct deduction from the construction. The packaged 298-position assertion in `resolution` states the weaker conclusion that the cumulative rates cannot converge simultaneously at every position.

The construction achieves its high lower cumulative rate through intermittent access to a substantially enlarged pool, even though the first team's count increases by only one per generation during the intervening singleton transitions.

## 6. Asymmetry and the two-predecessor extension

### 6.1 Directed and symmetric observation matrices

Definition 4 of the source imposes conditions on how many predecessors each position observes. In the 298-position example the two teams see one and 149 predecessors respectively between resets. This violates the equal-size requirement even when the matrix is symmetric. At resets both teams see everyone. A separate construction adds a listener so that the size condition fails at every transition.

Recall that `AsymmetricAt` requires positions $i,j$ for which

$$
j\in S_g(i)
\quad\text{and}\quad
i\notin S_g(j).
$$

A three-cycle in the first team's permutation produces such a pair at every nonreset transition. More generally, it suffices that some first-team position $i$ satisfy

$$
\sigma(\sigma(i))\ne i.
$$

The reset transitions themselves have symmetric matrices because every successor observes every predecessor. Since nonreset transitions occur at arbitrarily late dates, both numerical examples can exhibit genuinely directed observation arbitrarily far into the sequence.

The numerical guarantees hold for every first-team permutation. In particular, choose the identity permutation. At a nonreset transition, the observation matrix then has block form

$$
\begin{pmatrix}
I_n&0\\
0&J_n
\end{pmatrix},
$$

where $I_n$ is the identity matrix and $J_n$ is the all-ones matrix. At a reset, the observation matrix is $J_{2n}$.

Every matrix in this schedule is symmetric. Nevertheless, the same numerical guarantees of $2.00005$ and $2.25$ hold.

This distinguishes two possible meanings of asymmetric observation sets. The two teams have heterogeneous observation rules and different numbers of predecessors between resets. Nonreciprocity of the observation matrix is an additional property that can be introduced or removed without changing these bounds.

### 6.2 Asymmetry at every transition

To obtain asymmetry everywhere, add one permanent listener who observes a designated original position $k$ and is never observed by the original agents.

The original agents' information remains unchanged. Their observation lists continue to contain precisely the same original predecessors.

Denote the listener by $\ast$. Its singleton list gives

$$
r_{g+1,\ast}=r_{g,k}+1.
$$

If the original schedule guarantees $r_{g,k}\ge cg$ eventually, then

$$
\frac{r_{g+1,\ast}}{g+1}
\ge
\frac{cg+1}{g+1}
=
c-\frac{c-1}{g+1}.
$$

It follows that

$$
\liminf_{g\to\infty}
\frac{r_{g,\ast}}g\ge c.
$$

Every transition is asymmetric because the listener observes $k$ and $k$ never observes the listener.

Applying this modification to the 298-position example gives a 299-position schedule satisfying

$$
\boxed{
\forall i,\qquad
\liminf_{g\to\infty}\frac{r_{g,i}}g
\ge2.00005
}
$$

with an asymmetric observation matrix at every transition.

The listener incurs a one-generation delay, so the stated guarantee for the enlarged cohort is asymptotic. In particular, the listener's count in generation two is only two.

### 6.3 Exactly two observations and arbitrarily high targets

The stronger construction replaces large observation lists with repeated binary aggregation.

Its conclusion is as follows. For every real target $B$, there exists an integer $h$ such that, for every fixed cohort size

$$
K\ge5\cdot2^h,
$$

there is a deterministic schedule with all the following properties.

1. Every agent after generation one observes exactly two distinct predecessors.
2. Observation matrices are asymmetric at arbitrarily late transitions.
3. For some generation $G$,

   $$
   \frac{r_{g,i}}g\ge B+1
   \qquad
   \text{for every }g\ge G\text{ and every }i.
   $$

4. The same schedule works for every admissible prior and private-signal noise level.

In particular,

$$
\forall i,\qquad
\liminf_{g\to\infty}\frac{r_{g,i}}g>B.
$$

The number of positions is fixed throughout the infinite schedule. Its required size depends on the target.

The construction proceeds in four stages.

1. **Common inheritance.** Every position observes the same two designated predecessors. This establishes a common inherited statistic and distributes its information throughout the cohort.
2. **Differential amplification.** Disjoint pairs and triples repeatedly apply different two-predecessor observation rules. Their normalized state loadings gradually separate.
3. **Binary noise reduction.** Representatives of each family are combined through binary trees. These mergers reduce the contribution of branch-specific noise while retaining enough of the loading difference.
4. **Signed recovery.** The two final roots jointly reveal a contrast whose state loading is large relative to its noise. Their pooled information is at least three times the inherited pool.

The construction repeats these stages indefinitely. The length of each block is chosen so that the enlarged pool becomes available sufficiently soon to preserve the desired individual cumulative rates.

### 6.4 Pair and triple dynamics

Suppose two designated positions in generation $g$ have pooled count $R$. At the first transition of a block, every successor observes these same two positions.

Let $z$ be their pooled coefficient vector, with

$$
\|z\|^2=\langle u,z\rangle=R.
$$

Every new coefficient vector initially has the form $z+e_i$. Its count is $R+1$, and any two distinct coefficient vectors have inner product $R$.

Organize the active positions into $2^h$ disjoint pairs and $2^h$ disjoint triples. This requires $5\cdot2^h$ positions.

During the working part of the block, use the following rules.

- Within each pair, both agents observe the two preceding members of that pair.
- Within each triple, each agent observes the other two preceding members of that triple.

For either type of group, track three scalar quantities,

$$
(q,\gamma,a).
$$

Here $q$ is the common individual count, $q-\gamma$ is the inner product of two distinct coefficient vectors within the group, and $a$ rescales a coefficient vector so that the inherited common statistic has coefficient one.

The variable $\gamma$ corresponds to the field `g` of `BranchState`. We use a different symbol to preserve $g$ for economic generation.

The initial state is

$$
(q,\gamma,a)=(R+1,1,1).
$$

Consider two calibrated parent vectors $x,y$ satisfying

$$
\|x\|^2=\|y\|^2=q,
\qquad
\langle x,y\rangle=q-\gamma.
$$

Their exact pooled coefficient vector is

$$
\frac b2(x+y),
\qquad
b=\frac{q}{q-\gamma/2},
$$

provided $q-\gamma/2>0$.

Indeed, the inner product of $(x+y)/2$ with either parent is $q-\gamma/2$. Multiplication by $b$ restores the required loading $q$.

The successor's count and normalization satisfy

$$
q'=bq+1,
\qquad
a'=\frac ab.
$$

The new within-group gap depends on the observation rule,

$$
\gamma'=
\begin{cases}
1,&\text{for a pair},\\[3pt]
1+b^2\gamma/4,&\text{for a triple}.
\end{cases}
$$

For a pair, both agents inherit the same pooled statistic. Their distinct new private coordinates account for the entire unit gap.

For a triple, two distinct agents' observation lists share exactly one parent. If those lists are $\{x,y\}$ and $\{x,w\}$, their inherited statistics have inner product

$$
\frac{b^2}{4}
\bigl(q+3(q-\gamma)\bigr).
$$

Subtracting this from the new individual count gives the stated triple gap.

For distinct branches, the normalized cross-product remains equal to $R$. To see this, suppose every cross-product between two sets of parents satisfies

$$
a_Xa_Y\langle x_i,y_j\rangle=R.
$$

The new normalized inherited statistics are simply averages of the normalized parents, because $a'b=a$. The fresh private coordinates of distinct successors are orthogonal. Hence the normalized cross-product is again $R$.

This identity holds both across different groups of the same type and across the pair and triple families.

### 6.5 Accumulating a loading difference

Define the normalized state loading and normalized fresh squared norm by

$$
L=aq,
\qquad
V=a^2q-R.
$$

For a coefficient vector $x$, these quantities are

$$
L=\langle u,ax\rangle,
\qquad
V=\|ax\|^2-R.
$$

The normalization leaves coefficient one on the inherited common statistic. The remaining squared norm measures the contribution of the branch's fresh private coordinates.

The scalar recursion gives three exact identities,

$$
\begin{aligned}
2q(a-a')&=a\gamma,\\
L'&=L+a',\\
V'&=V+(a')^2-\frac{a^2\gamma}{2}.
\end{aligned}
\tag{15}
$$

The first identity follows from

$$
a'=a\left(1-\frac{\gamma}{2q}\right).
$$

Let $j$ count the local pair or triple updates following the first common observation. Thus $j=0$ refers to the initialized state.

For $R\ge10$, induction establishes the bounds

$$
\begin{aligned}
R&\le q\le R+3(j+1),\\
1&\le\gamma\le\frac{81}{50},\\
0&<a\le1,\\
R(1-a)&\le j,\\
0&\le V\le j+1.
\end{aligned}
\tag{16}
$$

Here is the main arithmetic behind the induction. The stated bounds on $q$ and $\gamma$ give

$$
1\le b\le\frac{10}{9},
\qquad
b^2\gamma\le2.
$$

In particular, the denominator defining $b$ is positive.

The count update can be rewritten as

$$
q'=q+1+\frac{b\gamma}{2},
$$

which preserves the upper count bound. The gap update preserves the stated gap bounds. The first identity in (15) gives

$$
R(a-a')\le\frac{\gamma}{2}\le1.
$$

Finally,

$$
V'=V+(a')^2
\left(1-\frac{b^2\gamma}{2}\right),
$$

so the increment of $V$ lies between zero and one.

For a pair, the gap is always one. Its normalization therefore loses at most

$$
\frac1{2R}
$$

per update.

For a triple, after the first local update,

$$
\gamma\ge\frac54.
$$

Provided

$$
24(j+1)\le R,
$$

the bounds in (16) yield

$$
a\ge\frac{23}{24},
\qquad
q\le\frac98R.
$$

Consequently,

$$
\begin{aligned}
R(a-a')
&=\frac{Ra\gamma}{2q}\\
&\ge
\frac{(23/24)(5/4)}{2(9/8)}\\
&\ge\frac{19}{36}.
\end{aligned}
$$

After the first update, the triple normalization therefore loses at least $19/(36R)$ per update, while the pair normalization loses at most $18/(36R)$.

The first update produces identical counts and normalizations for the two families. Their gaps then differ, causing the normalizations to separate on later updates.

Let $n$ denote the working-round parameter for this construction, distinct from the team size in Sections 4–5. Use subscripts $P$ and $Q$ for the pair and triple families, respectively.

After $n+1$ local updates, provided

$$
24(n+1)\le R,
$$

summing the normalization differences gives

$$
a_P-a_Q\ge\frac{n}{36R}.
$$

Since each normalized loading increases by the new normalization, a second summation gives

$$
\boxed{
L_P-L_Q
\ge
\frac{n(n+1)}{72R}.
}
\tag{17}
$$

This accumulated loading difference is the source of the subsequent information recovery.

### 6.6 Choosing the width and working duration

Choose a real parameter $d\ge24$ and put

$$
C=576d^2.
$$

Choose an integer $h$ sufficiently large that

$$
\boxed{
2^h\ge\max\{6d,Ch,18C^2\}.
}
\tag{18}
$$

Such an integer exists because exponential growth eventually dominates the linear dependence on $h$.

The width $2^h$ remains fixed throughout the infinite schedule.

At the start of each block, the construction maintains the invariant

$$
2^h\le R.
\tag{19}
$$

Choose the working-round parameter before any signals in the block are realized,

$$
n=\left\lfloor\frac Rd\right\rfloor-2.
$$

Since $R/d\ge6$, this is a nonnegative integer. The floor inequalities give

$$
d(n+2)\le R
$$

and

$$
n\ge\frac Rd-3\ge\frac{R}{2d}.
$$

Thus

$$
\boxed{
d(n+2)\le R,
\qquad
R\le2dn.
}
\tag{20}
$$

The upper bound on the working duration guarantees the short-interval condition required for (17). The lower bound ensures that enough separation accumulates.

In addition, $C\ge d$ and $Ch\le2^h\le R$. Hence

$$
\boxed{
d(n+2+h)\le2R.
}
\tag{21}
$$

This is the duration bound used to control individual rates throughout the block.

Conditions (18)–(20) are sufficient hypotheses for the separation argument in the following section. The construction does not establish their necessity or optimality.

In particular, the width restrictions alone do not guarantee sufficient working time. With $n=0$, the pair and triple families would undergo only one local update and would still have identical normalized loadings before the mergers. The lower bound on the working duration in (20) excludes this possibility.

### 6.7 Binary mergers and recovery of the enlarged pool

After the $n+1$ local updates, select one representative from each pair and each triple. Combine the $2^h$ representatives of each type in a binary merger tree of depth $h$.

At each merger, a new active agent observes two representatives from distinct branches of the same type.

Suppose the two parent vectors have common count $q$, normalization $a$, and normalized cross-product $R$. Their ordinary inner product is $R/a^2$. Thus the gap for this merger is

$$
\gamma_{\mathrm{merge}}
=
q-\frac{R}{a^2}.
$$

Since

$$
a^2\gamma_{\mathrm{merge}}=V,
$$

and $V\geq0$, the bounds $0\leq R/a^2\leq q$ hold. The denominator $q-\gamma_{\rm merge}/2=(q+R/a^2)/2$ is strictly positive since $q>0$. We may therefore normalize the new representative. The update equations (15) become

$$
L'=L+a',
\qquad
V'=\frac V2+(a')^2.
$$

The admissibility bounds give $0<a'\le1$. Consequently,

$$
L\le L'\le L+1,
\qquad
2(V'-2)\le V-2.
$$

A merger therefore increases normalized loading by at most one and reduces any positive excess of the normalized fresh squared norm above two by at least a factor of two.

After $h$ merger levels,

$$
L_{\mathrm{before}}
\le L_{\mathrm{root}}
\le L_{\mathrm{before}}+h
$$

and

$$
V_{\mathrm{root}}
\le2+\frac{V_{\mathrm{before}}}{2^h}.
$$

We can now verify the separation of the final roots using the sufficient hypotheses established in Section 6.6.

Before merging, (17) and $R\le2dn$ give

$$
\begin{aligned}
L_{P,\mathrm{before}}-L_{Q,\mathrm{before}}
&\ge\frac{n(n+1)}{72R}\\
&\ge\frac{R}{288d^2}\\
&=\frac{2R}{C}.
\end{aligned}
$$

Merging can reduce this difference by at most $h$. Since $Ch\le R$,

$$
L_P-L_Q
\ge\frac{2R}{C}-h
\ge\frac RC.
$$

For the fresh squared norms, (16) gives a premerger bound of $n+2$ for either family. Therefore

$$
\begin{aligned}
V_P+V_Q
&\le4+\frac{2(n+2)}{2^h}\\
&\le\frac{6R}{2^h}\\
&\le\frac{R}{3C^2}.
\end{aligned}
$$

The second inequality uses $2^h\le R$ and $n+2\le R$. The final inequality uses $2^h\ge18C^2$.

The two final roots consequently satisfy

$$
\boxed{
C(L_P-L_Q)\ge R,
\qquad
3C^2(V_P+V_Q)\le R.
}
\tag{22}
$$

Let $x_P,x_Q$ be the actual final root coefficient vectors and consider the signed contrast

$$
w=a_Px_P-a_Qx_Q.
$$

Distinct normalized branches retain cross-product exactly $R$, including branches of different types. Hence

$$
\langle u,w\rangle=L_P-L_Q
$$

and

$$
\begin{aligned}
\|w\|^2
&=a_P^2q_P+a_Q^2q_Q
-2a_Pa_Q\langle x_P,x_Q\rangle\\
&=V_P+V_Q.
\end{aligned}
$$

Here the signed contrast itself has a positive lower bound on its state loading. The normalization cancels the common inherited component, and the different local dynamics produce the loading difference quantified by (22).

The contrast lies in the span of the two roots. Applying the projection comparison with coefficient $3C$ yields

$$
\begin{aligned}
P_{\mathrm{roots}}
&\ge
6C(L_P-L_Q)-9C^2(V_P+V_Q)\\
&\ge6R-3R\\
&=3R.
\end{aligned}
$$

Thus the two final roots have pooled information at least three times the inherited pool.

Every merger uses an actual observation list containing exactly two distinct predecessors. The signed comparison is a mathematical certificate for the information available from their joint observation. Bayesian agents obtain the corresponding pooled statistic through the projection rule.

### 6.8 Initialization and the infinite schedule

A block boundary consists of an economic generation $g$ and two designated positions with pooled count $R$ satisfying

$$
R\ge2^h,
\qquad
R\ge dg.
\tag{23}
$$

The construction begins with two disjoint binary trees, each having $2^h$ private-signal leaves in generation one.

Initially, distinct leaf vectors are orthogonal. When two equal-count vectors with zero inner product are pooled, the projection factor is $b=2$. Including the successor's private signal, the count update is

$$
q'=2q+1.
$$

Thus after $h$ merger levels each root has count at least $2^h$. Their pooled count is at least as large.

The first boundary occurs in economic generation $g=h+1$. The width conditions imply

$$
d(h+1)\le2^h.
$$

Indeed, $C\ge2d$ gives $dh\le2^{h-1}$, while $6d\le2^h$ gives $d\le2^h/6$. Therefore (23) holds at the first boundary.

Now suppose a boundary satisfies (23). The next block consists of

- one common observation of the designated pair,
- $n+1$ pair and triple updates,
- $h$ binary merger levels.

The total duration is $n+2+h$. By (21), the next boundary date $g'$ satisfies

$$
d(g'-g)\le2R.
$$

Since $dg\le R$,

$$
dg'\le3R.
$$

The two new roots have pooled count $R'\ge3R$. Therefore

$$
R'\ge dg',
\qquad
R'\ge2^h,
$$

and the boundary conditions renew.

It remains to control individual learning rates during the block. Every position observes the common designated pair at the first transition, so all successor counts initially equal $R+1$. Every subsequent observation list has exactly two members. Repeated application of (6) therefore ensures that every position retains at least $R$ throughout the remainder of the block.

For any economic generation $s$ satisfying $g<s\le g'$,

$$
\frac{r_{s,i}}s
\ge\frac Rs
\ge\frac R{g'}
\ge\frac d3.
$$

This bound includes the final merger generation and every position outside the active trees.

Unused positions receive valid two-parent lists by copying the list of an active position. This rule also applies during initialization. The number of economic positions consequently remains fixed even as the number of active branches shrinks during the mergers.

Each successive block preserves all earlier transitions. Boundary dates increase strictly, so every transition becomes permanent after finitely many extensions. Taking the resulting consistent schedule gives one infinite deterministic observation network.

The working duration depends on the deterministic projection count $R$. All block lengths and observation lists can therefore be fixed independently of realized private signals.

Asymmetry occurs at every common-observation transition. Since $K>2$, there is a position outside the designated pair. That position observes both designated parents, while neither designated position observes it. The infinitely many block boundaries provide arbitrarily late asymmetric transitions.

Finally, for target $B$, choose

$$
d=\max\{24,3(B+1)\}.
$$

Then $d/3\ge B+1$. The resulting schedule satisfies the desired eventual uniform bound and hence the strict lower asymptotic bound for every position.

The sufficient cohort threshold $5\cdot2^h$ is potentially enormous. The construction establishes existence for every sufficiently large fixed cohort and makes no claim of an efficient or minimal threshold.

## 7. Why stronger interpretations fail

### 7.1 A general upper bound for pooled information

A useful upper bound follows from projection minimality.

Suppose $A$ is a group in generation $g$ and $A'$ is a group in generation $g+1$ satisfying

$$
S_g(i)\subseteq A
\qquad\text{for every }i\in A'.
$$

Write

$$
P=P_g(A),
\qquad
P'=P_{g+1}(A'),
\qquad
c_i=r_{g+1,i}-1.
$$

Let $z=p_g(A)$ be the old pooled coefficient vector and $y_i=p_g(S_g(i))$ the inherited component of successor $i$'s coefficient vector.

For any real $d$, consider

$$
w=(1+d)z+\sum_{i\in A'}(1-dc_i)e_{g+1,i}.
$$

The old pool satisfies

$$
\langle z,y_i\rangle
=
\langle u,y_i\rangle
=
c_i.
$$

Consequently,

$$
\langle w,y_i+e_{g+1,i}\rangle
=
(1+d)c_i+1-dc_i
=
c_i+1.
$$

Thus $w$ matches the required state loading on every successor vector. Projection minimality and orthogonality of the fresh coordinates give

$$
\boxed{
P'
\le
(1+d)^2P+\sum_{i\in A'}(1-dc_i)^2.
}
\tag{24}
$$

Taking $d=0$ gives the coarse bound

$$
P'\le P+|A'|.
$$

Applied to the entire cohort, it implies

$$
P_g(I)\le Kg
$$

and, by (5),

$$
\boxed{
r_{g,i}\le1+(g-1)K.
}
\tag{25}
$$

In particular, all cumulative rates are bounded between zero and $K$.

### 7.2 Ordinary limiting rates

Suppose every individual cumulative rate converges,

$$
\frac{r_{g,i}}g\longrightarrow\lambda_i.
$$

Let

$$
\lambda=\min_i\lambda_i,
\qquad
A=\{i:\lambda_i=\lambda\}.
$$

The group $A$ is nonempty and eventually observes only its own members.

To see this, for any $i\in A$,

$$
\frac{r_{g+1,i}-1}{g}\longrightarrow\lambda.
$$

If $j\notin A$, then

$$
\frac{r_{g,j}}g\longrightarrow\lambda_j>\lambda.
$$

For sufficiently large $g$, these limits preclude

$$
r_{g,j}\le r_{g+1,i}-1,
$$

which would be required by an observation edge. Finiteness gives one common threshold for all such pairs $i,j$.

Write

$$
P_g=P_g(A),
\qquad m=|A|.
$$

Suppose, toward a contradiction, that

$$
\lambda>\beta_K.
$$

Choose

$$
a=\frac{1-1/K}{\lambda}
$$

and substitute $d=a/g$ into (24). Rearranging gives

$$
\begin{aligned}
P_{g+1}-P_g-\frac{P_g}{g}
\le{}&
\left(2a+\frac{a^2}{g}-1\right)\frac{P_g}{g}\\
&+\sum_{j\in A}
\left(1-a\frac{r_{g+1,j}-1}{g}\right)^2.
\end{aligned}
$$

The limiting coefficient $2a-1$ is strictly negative. Hence, eventually, the coefficient of $P_g/g$ is negative.

For any fixed $i\in A$, we have $P_g\ge r_{g,i}$. Replacing $P_g/g$ by $r_{g,i}/g$ therefore gives an upper bound on the right-hand side.

The resulting upper bound converges to

$$
\begin{aligned}
(2a-1)\lambda+m(1-a\lambda)^2
&=
2-\frac2K-\lambda+\frac{m}{K^2}\\
&\le2-\frac1K-\lambda\\
&=\beta_K-\lambda<0.
\end{aligned}
$$

Consequently, for some $\delta>0$ and every sufficiently large $g$,

$$
P_{g+1}\le P_g+\frac{P_g}{g}-\delta.
$$

This persistent deficit is impossible for a nonnegative sequence.

Indeed, the inequality implies that $P_g/g$ decreases. Starting at a sufficiently late generation $g$, induction gives

$$
P_{g+k}\le
\frac{P_g}{g}(g+k)-k\delta.
$$

Taking $k=g$ yields

$$
\frac{P_{2g}}{2g}
\le
\frac{P_g}{g}-\frac{\delta}{2}.
$$

Repeated doubling eventually forces a negative pooled rate, a contradiction.

We conclude that

$$
\boxed{
\min_i\lambda_i\le2-\frac1K.
}
\tag{26}
$$

The convergence assumption applies to every recurring position. The theorem leaves room for high lower asymptotic rates when some cumulative rate sequences fail to converge. The affirmative constructions exploit precisely that possibility.

### 7.3 A refined bound when inherited counts are close to the pool

For the fixed-window and periodic obstructions, we need a finite-date refinement of (24).

Retain the closure condition from Section 7.1. For each $i\in A'$, require $S_g(i)\subseteq A$ so the pooled predecessor set contains all information inherited by that successor. Suppose the old pooled count $P$ is positive and that all inherited counts satisfy

$$
0\le c_i\le P,
\qquad
P-c_i\le H
$$

for some $H\ge0$.

The proof selects the comparison coefficient

$$
d=\frac{1-1/K}{P}.
$$

This is a convenient explicit choice. The exact minimizer of the right-hand side of (24) would be

$$
d^*=
\frac{\sum_{i\in A'}c_i-P}
{P+\sum_{i\in A'}c_i^2},
$$

which generally differs from the selected coefficient.

Put $b=1/K$. Then

$$
1-dc_i-b=d(P-c_i).
$$

Since $0\le d\le1/P$,

$$
0\le1-dc_i-b\le\frac HP.
$$

Also $1-dc_i+b\le2$. Factoring a difference of squares gives

$$
\begin{aligned}
(1-dc_i)^2-b^2
&=(1-dc_i-b)(1-dc_i+b)\\
&\le\frac{2H}{P}.
\end{aligned}
$$

Summing over at most $K$ successors and using $Kb^2=b$, we obtain

$$
\sum_{i\in A'}(1-dc_i)^2
\le
\frac1K+\frac{2KH}{P}.
$$

Meanwhile,

$$
\begin{aligned}
(1+d)^2P
&=
P+2\left(1-\frac1K\right)
+\frac{(1-1/K)^2}{P}\\
&\le
P+2-\frac2K+\frac1P.
\end{aligned}
$$

Substitution into (24) yields

$$
\boxed{
P'\le P+\beta_K+\frac{1+2KH}{P}.
}
\tag{27}
$$

The economic implication is that a large pool whose successors inherit nearly all of its information has incremental pooled growth bounded approximately by $\beta_K$. The approximation error becomes uniformly small when $H$ is fixed and $P$ is large.

### 7.4 Observation walks and bounded pooling surplus

A directed observation walk of length $D$ from $(g,i)$ to $(g+D,k)$ is a sequence of positions connected by successive observation edges.

Repeated application of (6) gives

$$
r_{g+D,k}\ge r_{g,i}+D.
$$

Equation (7) gives a stronger geometric consequence. Let $x_0,\ldots,x_D$ be the successive coefficient vectors along the walk. Then

$$
\begin{aligned}
\|x_D-x_0\|^2
&\le
D\sum_{\ell=0}^{D-1}\|x_{\ell+1}-x_\ell\|^2\\
&=
D\bigl(\|x_D\|^2-\|x_0\|^2\bigr).
\end{aligned}
$$

Thus

$$
\boxed{
\|x_{g+D,k}-x_{g,i}\|^2
\le
D(r_{g+D,k}-r_{g,i}).
}
\tag{28}
$$

Now suppose every member of a nonempty group $A$ at generation $g$ reaches the same endpoint $k$ after $D$ steps, with

$$
r_{g+D,k}-r_{g,i}\le H
\qquad(i\in A),
$$

where $H\ge0$.

All starting counts then lie in an interval of width at most $H$. By (28), for any $i,j\in A$,

$$
\|x_{g,i}-x_{g,j}\|^2\le4DH.
$$

We next bound how much extra information pooling can recover above a single group member.

Fix $j\in A$, write $x_i=x_{g,i}$, and let $p=p_g(A)$. By the projection equations,

$$
\|p-x_j\|^2=P_g(A)-r_{g,j}.
$$

The vector $p-x_j$ is the projection of $u-x_j$ onto the group's span. For each member $i$,

$$
\begin{aligned}
\langle u-x_j,x_i\rangle
&=r_{g,i}-\langle x_j,x_i\rangle\\
&=
\frac{r_{g,i}-r_{g,j}+\|x_i-x_j\|^2}{2}.
\end{aligned}
$$

Each coefficient vector has a distinct current private coordinate with coefficient one. A comparison vector using just those private coordinates can match all the displayed loadings. Projection minimality therefore gives

$$
P_g(A)-r_{g,j}
\le
\sum_{i\in A}
\left(
\frac{r_{g,i}-r_{g,j}+\|x_i-x_j\|^2}{2}
\right)^2.
$$

Using the count-width and distance bounds yields

$$
\boxed{
0\le P_g(A)-r_{g,j}
\le
\frac K4(1+4D)^2H^2.
}
\tag{29}
$$

For later use, define

$$
\mathcal B_K(D,H)
=
H+\frac K4(1+4D)^2H^2.
$$

Suppose instead that all group members have counts at least $M$ and reach a common endpoint with count at most $M+H$ within the same number of steps, no greater than $D$. Then (29) implies

$$
P_g(A)\le M+\mathcal B_K(D,H).
\tag{30}
$$

The bound depends only on $K,D,H$. It is independent of the absolute information level $M$.

### 7.5 Following the ancestors of a future group

For a group $A$ in generation $g+n$, let

$$
\operatorname{Anc}_{g,n}(A)
$$

denote all positions in generation $g$ that have an observation walk of length $n$ into $A$.

These ancestor sets satisfy the composition rule

$$
\operatorname{Anc}_{g,m+n}(A)
=
\operatorname{Anc}_{g,m}
\left(\operatorname{Anc}_{g+m,n}(A)\right).
$$

In particular, the preceding ancestor set contains every predecessor observed by the next ancestor set. This is exactly the closure condition needed to apply (24) or (27) successively.

Let the terminal group $A$ be **nonempty**, and assume that every observation list from generation $g$ onward is nonempty. Suppose further that

- all initial ancestors have count at least $M>0$,
- every member of the terminal group reaches a common endpoint after another $d$ steps,
- the total walk length satisfies $n+d\le D$,
- the common endpoint has count at most $M+H$, where $H\ge0$.

Every intermediate ancestor group is nonempty. This follows by tracing predecessors backward from the nonempty terminal group.

Every intermediate ancestor also has count at least $M$, since nonempty observation lists propagate lower count bounds. Every member reaches the same endpoint within at most $D$ steps.

By (30), every intermediate ancestor pool is bounded above by

$$
M+\mathcal B_K(D,H).
$$

Its pooled count is also at least $M$, because the group is nonempty and the pool dominates each member's count.

Consider one transition between successive ancestor groups. Its inherited counts satisfy $c_i\ge M$, because each successor observes at least one member of the preceding ancestor group. Thus the gap between the old pool and each inherited count is at most $\mathcal B_K(D,H)$.

For $\varepsilon\ge0$, if

$$
1+2K\mathcal B_K(D,H)\le\varepsilon M,
$$

then (27) bounds the increase of the pooled count at every such transition by $\beta_K+\varepsilon$.

Summing over the $n$ transitions gives

$$
\boxed{
P_{g+n}(A)
\le
P_g\bigl(\operatorname{Anc}_{g,n}(A)\bigr)
+n(\beta_K+\varepsilon).
}
\tag{31}
$$

The nonemptiness assumption is used to justify the positive pooled counts in this argument. If $A=\varnothing$, both pooled counts in (31) are zero and the inequality follows separately.

### 7.6 Fixed-length windows

Let

$$
M_g=\min_i r_{g,i}.
$$

For every fixed positive integer $b$, every $c>\beta_K$, and every starting threshold $N$, there exists $g\ge N$ such that

$$
\boxed{
\frac{M_{g+b}-M_g}{b}<c.
}
\tag{32}
$$

Equivalently, for every fixed window length $b$ and every $\varepsilon>0$, arbitrarily late windows have average cohort-minimum growth below $\beta_K+\varepsilon$.

The quantity in (32) is the change in the cohort minimum. The minimizing position can change between the two dates. In general,

$$
M_{g+b}-M_g
\ne
\min_i(r_{g+b,i}-r_{g,i}).
$$

However,

$$
\min_i(r_{g+b,i}-r_{g,i})
\le M_{g+b}-M_g.
$$

Indeed, choose a position attaining the minimum at generation $g+b$. Its count at generation $g$ is at least $M_g$.

Thus a uniform lower bound $cb$ on every position's individual count increase over every sufficiently late $b$-window would imply the same lower bound on the change in the cohort minimum. Equation (32) rules this out for every fixed $c>\beta_K$.

In particular, since $\beta_K<2$, one may take $c=2$. For every fixed window length, arbitrarily late windows have average cohort-minimum growth strictly below two.

The precise margin matters. Equation (32) permits every sufficiently late window to exhibit average growth strictly above $\beta_K$, provided there is no fixed positive lower bound on the excess. Section 7.8 gives an explicit example.

#### Step 1. Suppose excessive window growth persists

Assume, toward a contradiction, that for some $b\ge1$, $c>\beta_K$, and $N$,

$$
M_{g+b}\ge M_g+cb
\qquad(g\ge N).
\tag{33}
$$

Iteration gives

$$
M_{g+kb}\ge M_g+ckb
\qquad(g\ge N,\ k\ge0).
\tag{34}
$$

Since counts are nonnegative and $c>0$, this implies $M_g\to\infty$, including across all residue classes modulo $b$.

In particular, every sufficiently late observation list is nonempty. An empty list would give a successor count of one by (5).

#### Step 2. Find arbitrarily late dates with simultaneous forward bounds

The general count bound gives

$$
M_g\le Kg.
$$

Call a date $g$ forward-controlled if

$$
M_{g+j}\le M_g+(K+1)j
\qquad\text{for every }j\ge0.
\tag{35}
$$

Such dates occur arbitrarily late.

Indeed, for any prescribed starting threshold, consider the penalized sequence

$$
F(g)=M_g-(K+1)g.
$$

Since $F(g)\le-g$, it attains a maximum on the remaining tail. Any maximizing date satisfies (35).

The formal proof obtains the same conclusion by maximizing over a sufficiently long finite interval.

#### Step 3. Force a bounded interval of pooled surpluses

Set

$$
\varepsilon=\frac{c-\beta_K}{2}>0.
$$

Fix an arbitrary real number $C$. Choose a sufficiently large positive multiple $D=kb$ of the window length so that

$$
\varepsilon D>C.
$$

Put

$$
H=(K+1)D,
\qquad
B=\mathcal B_K(D,H).
$$

These constants are fixed once $C$ has been chosen.

Because $M_g\to\infty$, there exists a threshold $L\ge N$ beyond which observation lists are nonempty and

$$
1+2KB\le\varepsilon M_g.
$$

Consider **any** forward-controlled date $g\ge L$. Choose a position $i$ attaining the minimum at generation $g+D$, and let

$$
A=\operatorname{Anc}_{g,D}(\{i\}).
$$

The ancestor group is nonempty. Its members have counts at least $M_g$. The common endpoint has count

$$
r_{g+D,i}
=
M_{g+D}
\le
M_g+H
$$

by the forward bound.

Equation (30) therefore gives

$$
P_g(A)-M_g\le B.
$$

Meanwhile, the ancestor growth bound (31), with terminal group $\{i\}$ and no further steps to the common endpoint, gives

$$
M_{g+D}
\le P_g(A)+D(\beta_K+\varepsilon).
$$

The assumed window growth (34) implies

$$
M_{g+D}\ge M_g+cD.
$$

Combining these inequalities,

$$
\begin{aligned}
P_g(A)-M_g
&\ge
D(c-\beta_K-\varepsilon)\\
&=\varepsilon D\\
&>C.
\end{aligned}
$$

We have proved the crucial quantified statement

$$
\boxed{
\begin{gathered}
\forall C\in\mathbb R,\quad
\exists B\in\mathbb R,\ \exists L,\quad
\forall g\ge L,\\
\text{if }g\text{ satisfies (35), then }
\exists A\subseteq I
\text{ with }
C<P_g(A)-M_g\le B.
\end{gathered}
}
\tag{36}
$$

The order of quantifiers matters. The same bounded interval $(C,B]$ must contain some subset's surplus at every sufficiently late forward-controlled date.

#### Step 4. Use finiteness at a single date

There are only $2^K$ subsets of $I$.

Starting with $C_0=0$, apply (36) to obtain an upper endpoint $C_1$ and threshold $L_1$. Apply (36) again with lower endpoint $C_1$ to obtain $C_2$ and $L_2$. Continue until there are $2^K+1$ successive disjoint intervals,

$$
(C_0,C_1],\quad
(C_1,C_2],\quad\ldots,\quad
(C_{2^K},C_{2^K+1}].
$$

Each interval is nonempty because forward-controlled dates occur arbitrarily late.

Choose one forward-controlled date $g$ greater than all their associated thresholds. Such a date exists by Step 2.

At this single date, (36) requires the finite collection of numbers

$$
\{P_g(A)-M_g:A\subseteq I\}
$$

to meet all $2^K+1$ disjoint intervals.

There are at most $2^K$ numbers in the collection. This is impossible.

The formal proof implements the same finite-family contradiction by induction. The contradiction establishes (32).

In conventional extended-real notation, the conclusion can be expressed as

$$
\boxed{
\forall b\ge1,\qquad
\liminf_{g\to\infty}
\frac{M_{g+b}-M_g}{b}
\le\beta_K.
}
\tag{37}
$$

The formal declaration `fixed_window_liminf` also establishes the inequality for Lean's real-valued `liminf`. If observation lists can become empty, window increments can be unbounded below. In that case Lean assigns zero to the supremum of the empty set of eventual real lower bounds, whereas the usual extended-real convention gives $-\infty$.

The frequent-occurrence formulation (32) avoids this convention entirely and gives the direct economic content of the obstruction.

### 7.7 Periodic observation schedules

Suppose the observation lists are periodic with positive integer period $b$,

$$
S_{g+b}(i)=S_g(i)
\qquad\text{for all }g,i.
$$

The conclusion is that there exist a phase $r\in\{0,\ldots,b-1\}$ and a recurring position $a$ such that

$$
\boxed{
\limsup_{n\to\infty}
\frac{r_{1+r+bn,a}}{1+r+bn}
\le\beta_K.
}
\tag{38}
$$

The phase is written in terms of the zero-based generation index used by Lean.

If some observation list is empty, periodicity makes that list recur indefinitely. The corresponding successor position has count one along a recurring phase, giving the result immediately.

Assume henceforth that every observation list is nonempty. Repeated use of (6) then gives

$$
r_{g,i}\ge g
$$

for every position.

#### Step 1. Find a recurring closed group

Consider the binary reachability relation on positions determined by observation walks of length $mb$, starting at generation one.

There are finitely many such relations, so two durations give the same relation. Periodicity and composition of walks imply that the sequence of relations is eventually periodic in $m$.

Choose a sufficiently large positive duration $D$, divisible by $b$, for which the ancestor map is idempotent,

$$
\operatorname{Anc}_{1,2D}(A)
=
\operatorname{Anc}_{1,D}(A)
\qquad\text{for every }A\subseteq I.
$$

Such a duration can be obtained by taking a sufficiently large multiple of the eventual repetition period of the reachability relations.

Among the sets $\operatorname{Anc}_{1,D}(\{v\})$, choose one of minimum cardinality and call it $A$. All such sets are nonempty.

Idempotence and periodicity imply

$$
\operatorname{Anc}_{1,D}(A)=A.
$$

For each $j\in A$,

$$
\operatorname{Anc}_{1,D}(\{j\})\subseteq A.
$$

By minimality, this inclusion is an equality. Thus every member of $A$ has a length-$D$ observation walk to every other member.

Periodicity transports both properties to every generation $g$ satisfying $g\equiv1\pmod b$. At such aligned dates,

$$
\operatorname{Anc}_{g,D}(A)=A
$$

and every $i,j\in A$ are connected by a length-$D$ walk from $i$ to $j$.

#### Step 2. Bound one block using three consecutive blocks of individual growth

Fix $a\in A$, and abbreviate

$$
P_g=P_g(A).
$$

For any $\varepsilon>0$, set

$$
H=\frac{DK}{\varepsilon}.
$$

At every sufficiently late aligned generation $g$, we claim that

$$
\boxed{
\begin{aligned}
P_{g+2D}
\le{}&
P_{g+D}+D(\beta_K+\varepsilon)\\
&+\varepsilon
\bigl(r_{g+3D,a}-r_{g,a}\bigr).
\end{aligned}
}
\tag{39}
$$

There are two cases.

**Bounded three-block increase.** Suppose

$$
r_{g+3D,a}-r_{g,a}\le H.
$$

Every member of $A$ at generation $g+D$ has count at least $r_{g,a}$, since position $a$ reaches every member after $D$ steps.

Every member of $A$ at generation $g+2D$ reaches position $a$ at generation $g+3D$. The ancestors of $A$ at generation $g+D$ are precisely $A$.

Thus, along the middle block from $g+D$ to $g+2D$, the ancestor growth argument applies with baseline

$$
M=r_{g,a},
$$

common endpoint at $g+3D$, total walk-length bound $2D$, and endpoint excess at most $H$.

Since $M\ge g$, for all sufficiently large $g$,

$$
1+2K\mathcal B_K(2D,H)\le\varepsilon M.
$$

Equation (31) yields

$$
P_{g+2D}\le P_{g+D}+D(\beta_K+\varepsilon).
$$

The individual count difference in (39) is nonnegative by connectivity, so (39) follows.

**Large three-block increase.** Suppose instead that

$$
r_{g+3D,a}-r_{g,a}>H.
$$

The coarse pooled growth bound, iterated over the middle block using ancestor closure, gives

$$
P_{g+2D}\le P_{g+D}+DK.
$$

By the choice of $H$,

$$
DK=\varepsilon H
<
\varepsilon(r_{g+3D,a}-r_{g,a}).
$$

Thus (39) also holds in this case.

#### Step 3. Telescope the exceptional-block contribution

Define the potential

$$
\boxed{
\Phi_g
=
P_{g+D}(A)
-\varepsilon
\bigl(r_{g,a}+r_{g+D,a}+r_{g+2D,a}\bigr).
}
\tag{40}
$$

Subtracting successive potentials gives

$$
\begin{aligned}
\Phi_{g+D}-\Phi_g
={}&P_{g+2D}-P_{g+D}\\
&-\varepsilon(r_{g+3D,a}-r_{g,a}).
\end{aligned}
$$

Equation (39) therefore implies

$$
\boxed{
\Phi_{g+D}\le\Phi_g+D(\beta_K+\varepsilon)
}
\tag{41}
$$

at every sufficiently late aligned date.

The contribution from exceptional blocks has canceled. Iteration gives an affine upper bound

$$
\Phi_g\le C_0+g(\beta_K+\varepsilon)
$$

for some finite constant $C_0$ and all aligned dates.

Here $D$ can be a strict multiple of $b$. Applying the iteration to each of the finitely many aligned residue classes modulo $D$, and taking the maximum of their initial constants, gives a common bound covering the entire calendar phase.

#### Step 4. Recover an individual rate bound

Connectivity gives

$$
r_{g,a}\le P_{g+D}(A).
$$

The general count bound (25) implies

$$
r_{g,a}+r_{g+D,a}+r_{g+2D,a}
\le 3Kg+O(1),
$$

where the constant depends on $D$ and $K$.

Using the definition of $\Phi_g$,

$$
\begin{aligned}
r_{g,a}
&\le
\Phi_g+
\varepsilon
\bigl(r_{g,a}+r_{g+D,a}+r_{g+2D,a}\bigr)\\
&\le
C_1+g\bigl(\beta_K+(1+3K)\varepsilon\bigr)
\end{aligned}
$$

for a finite constant $C_1$.

Given any $c>\beta_K$, choose

$$
\varepsilon=\frac{c-\beta_K}{2+3K}.
$$

The coefficient of $g$ in the last bound is strictly below $c$. Hence

$$
\frac{r_{g,a}}g\le c
$$

at every sufficiently late date in the chosen phase.

Since this holds for every $c>\beta_K$, we obtain (38).

A whole-sequence lower rate cannot exceed the limsup on a recurring subsequence. It follows that

$$
\boxed{
\exists i,\qquad
\liminf_{g\to\infty}\frac{r_{g,i}}g
\le\beta_K.
}
\tag{42}
$$

For fixed observation lists, take $b=1$. There is only one calendar phase, so the conclusion strengthens to

$$
\boxed{
\exists i,\qquad
\limsup_{g\to\infty}\frac{r_{g,i}}g
\le\beta_K.
}
\tag{43}
$$

Neither the periodic nor the fixed-list obstruction assumes convergence of individual cumulative rates.

For genuinely periodic lists, the formal conclusion in (38) concerns one position along one calendar phase. Equation (42) is the corresponding whole-sequence lower-rate obstruction.

### 7.8 Sharpness under full observation

The benchmark $\beta_K$ is sharp.

Consider the fixed schedule in which every successor observes the entire preceding cohort. Write

$$
P_g=P_g(I).
$$

All positions have the same count at each date, and

$$
r_{g+1,i}=P_g+1.
$$

The common-inheritance calculation (8), applied with $n=K$, gives

$$
P_{g+1}
=
\frac{(P_g+1)^2}{P_g+1/K}.
$$

Equivalently,

$$
P_{g+1}
=
P_g+\beta_K+
\frac{(1-1/K)^2}{P_g+1/K}.
$$

Since $P_1=K$,

$$
P_g\ge K+(g-1)\beta_K.
$$

In particular, the pooled count diverges, so the final correction term in the recurrence tends to zero.

The lower bound implies

$$
\liminf_{g\to\infty}\frac{r_{g,i}}g\ge\beta_K
$$

for every position. The fixed-list upper bound applies to at least one position, and all positions have identical rates. Hence

$$
\boxed{
\forall i,\qquad
\lim_{g\to\infty}\frac{r_{g,i}}g
=
2-\frac1K.
}
\tag{44}
$$

Thus the benchmark is attained simultaneously at every position by a fixed schedule.

Full observation also illustrates the precise meaning of the fixed-window obstruction. For $K>1$ and $g\ge2$,

$$
\begin{aligned}
r_{g+1,i}-r_{g,i}
&=P_g-P_{g-1}\\
&=
\beta_K+
\frac{(1-1/K)^2}{P_{g-1}+1/K}\\
&>\beta_K.
\end{aligned}
$$

Since all individual counts are equal at each date, the same formula holds for $M_{g+1}-M_g$.

For every fixed positive integer $b$ and every $g\ge2$,

$$
\frac{M_{g+b}-M_g}{b}
=
\beta_K+
\frac1b\sum_{j=0}^{b-1}
\frac{(1-1/K)^2}{P_{g+j-1}+1/K}
>\beta_K.
$$

The positive excess tends to zero as $g\to\infty$.

Consequently, every such window can have average growth strictly above the benchmark while the fixed-window liminf equals the benchmark. This is fully consistent with (32) and (37).

For $K=1$, the correction term vanishes identically and the count increases by exactly one per generation.

## 8. Interpretation, quantifiers, and limitations

### 8.1 Every recurring position and the cohort minimum

Finiteness ensures that

$$
\boxed{
\liminf_{g\to\infty}\min_i\frac{r_{g,i}}g
=
\min_i\liminf_{g\to\infty}\frac{r_{g,i}}g.
}
\tag{45}
$$

Indeed, the pointwise minimum is bounded above by each individual rate, giving one inequality.

For the reverse inequality, take any real number strictly below the smallest individual lower rate. For each position, that number is eventually a lower bound on its cumulative rate. Since there are only finitely many positions, one common threshold works simultaneously for all of them.

Consequently,

$$
\left(
\forall i,\quad
2<\liminf_{g\to\infty}\frac{r_{g,i}}g
\right)
\quad\Longleftrightarrow\quad
2<
\liminf_{g\to\infty}\frac{M_g}{g}.
$$

A changing identity of the weakest position cannot conceal a failure of the every-position requirement. Conversely, the every-position requirement supplies a common positive asymptotic margin above two.

### 8.2 What drives the affirmative result

The two-team construction preserves different transformations of shared inherited evidence. One group carries individual histories forward through singleton observations. The other repeatedly pools a common inherited statistic with new private coordinates.

At the next reset, both transformations become jointly observable. The first team's average contains a component orthogonal to the second team's pooled statistic. The proof establishes a lower bound on the state loading of this residual component and an upper bound on its noise variance.

The raw contrast used to control the noise can itself have zero state loading. Its usefulness can arise from identifying noise correlated with the second team's statistic. The relevant information gain is the contribution of the additional observation conditional on the statistic already available.

The two-predecessor construction implements a related mechanism through pair and triple observation rules and subsequent binary mergers. In that construction, the normalized root contrast directly has a positive state-loading guarantee, while the mergers control its noise.

Several distinctions follow.

**Time variation is necessary within the classes considered.** Fixed lists and periodic lists cannot achieve a lower asymptotic rate above two at every position. The successful schedules use blocks whose durations grow over time.

**Matrix directedness is unnecessary.** Choosing the identity permutation in the 298-position construction makes every observation matrix symmetric while preserving the uniform numerical guarantee. Choosing a three-cycle introduces directedness without changing that guarantee.

**Asymmetry can nevertheless be imposed at every transition.** The permanent listener supplies a directed edge at each date, including reset transitions, and retains the lower asymptotic rate.

**High cumulative rates require no favorable signal realizations.** The relevant projection coefficients, effective counts, block durations, and observation lists are deterministic.

**The results require no equilibrium selection.** Every optimal profile has the same conditional evidence distributions and effective counts. The schedules are fixed before quantifying over admissible priors and noise levels.

**Cumulative and incremental learning have different restrictions.** A high lower cumulative rate can coexist with long intervals of slow information acquisition. For each fixed window length, a uniform positive margin above $\beta_K$ cannot persist indefinitely. Strict excesses that become arbitrarily small remain possible.

### 8.3 Restrictions on cohort size and observation capacity

The general bound

$$
r_{g,i}\le1+(g-1)K
$$

implies

$$
\frac{r_{g,i}}g\le K.
$$

In particular, cohorts of size at most two cannot exceed two private-signal units per generation, regardless of how observation lists vary.

If each agent observes at most one predecessor, the pooled count of a nonempty observation list is exactly that predecessor's count. An empty list contributes zero inherited information.

Starting from $r_{1,i}=1$, induction in (5) consequently gives

$$
r_{g,i}\le g
$$

for every position and every generation. Hence

$$
\frac{r_{g,i}}g\le1.
$$

Together with the two-predecessor construction, this identifies a sharp distinction in observation capacity. One predecessor per agent imposes a universal cumulative rate ceiling of one. Two predecessors per agent suffice to exceed any prescribed finite lower cumulative rate when the fixed cohort is sufficiently large.

The order of quantifiers in the stronger existence theorem is important. For each target $B$, a sufficiently large cohort threshold can be chosen. Every fixed cohort at or above that threshold then admits a suitable schedule.

The threshold depends on $B$. The universal upper bound $r_{g,i}/g\le K$ prevents any single finite cohort from attaining arbitrarily high target rates.

The cohort sizes 298, 299, and 600 are sufficient sizes for their respective numerical and asymmetry guarantees. The development does not establish their minimality. Likewise, the width bound for the two-predecessor construction is a sufficient condition whose quantitative efficiency remains open.

### 8.4 Scope of the economic model

The analysis maintains the following assumptions.

- A binary state with an interior common prior.
- Independent Gaussian private signals conditional on the state, with a common positive noise level.
- Exact observation of real-valued posterior reports.
- Quadratic-loss incentives.
- A finite, fixed-size cohort in every generation.
- Deterministic observation schedules restricted to the immediately preceding generation.

The formal economic identification uses consistent finite-horizon signal laws and a common measurable strategy for each agent across those horizons. The infinite schedules determine a coherent sequence of effective counts through these finite-horizon constructions.

The positive results concern effective information measured through the conditional distributions of reported log odds. They do not assert that the underlying private signals can be individually reconstructed.

Discrete actions, noisy communication, other signal distributions, endogenous link formation, and alternative restrictions on temporal variation require separate analysis.

## 9. Conclusion

Under the lower asymptotic cumulative interpretation, the answer to the motivating question is affirmative.

A deterministic schedule with 298 recurring positions guarantees

$$
\frac{r_{g,i}}g\ge2.00005
$$

for every position and every economic generation after the first. A 600-position schedule guarantees $2.25$. Both can exhibit arbitrarily late asymmetric observation matrices. A 299-position schedule achieves asymmetry at every transition while guaranteeing a lower asymptotic rate of at least $2.00005$ everywhere.

More generally, every prescribed finite target can be exceeded by every recurring position in every sufficiently large fixed cohort, even when each agent after generation one observes exactly two distinct predecessors.

The answer changes under stronger interpretations. If ordinary cumulative rates converge at every position, the smallest limiting rate is at most $2-1/K$. Fixed and periodic observation schedules face corresponding obstructions without an assumed convergence condition.

For every fixed positive window length and every $\varepsilon>0$, arbitrarily late windows have average cohort-minimum growth below

$$
2-\frac1K+\varepsilon.
$$

Hence a fixed positive margin above the benchmark cannot be sustained over all sufficiently late windows of a given length. Strict growth above the benchmark remains possible at every sufficiently late date when the excess becomes arbitrarily small.

Full observation attains the benchmark $2-1/K$ simultaneously at every position, establishing its sharpness for the fixed-list problem.

The distinction between time variation and directedness is particularly important. Symmetric observation matrices can achieve the same numerical gains in the two-team construction. The mechanism depends on preserving differently processed versions of common evidence and periodically exploiting their joint information content.

In the two-team construction, even a contrast with zero marginal state loading can improve inference by revealing correlated noise. The mathematical guarantee comes from the state loading and noise of the component remaining after the second team's statistic has been accounted for.

The supplied declaration `resolution` packages the affirmative constructions, economic identification, impossibility results, and sharp benchmark.

## Appendix A. Correspondence with the Lean development

All declarations below belong to the namespace `FE152` unless otherwise indicated. The final theorem `resolution` is declared at the top level.

### A.1 Economic model and effective counts

| Mathematical content | Lean declarations |
|---|---|
| Economic parameters and observation schedules | `Parameters`, `Schedule`, `observations` |
| Fixed and periodic schedules | `FixedLists`, `PeriodicLists` |
| Benchmark | `benchmark`, `benchmark_ge_one` |
| Quadratic-loss minimization | `loss`, `loss_gap`, `optimal_report` |
| Primitive Gaussian densities and laws | `privateDensity`, `privateLaw`, `privateLaw_probability`, `signalLaw` |
| Product-law normalization and independence | `signalLaw_probability`, `signalLaw_independent` |
| Private log likelihood ratio | `private_log_likelihood` |
| Distribution of evidence from independent signals | `independent_evidence_law` |
| Real-valued effective-count law | `countLaw`, `EffectiveCount` |
| Count identification | `countLaw_strict`, `countLaw_unique`, `EffectiveCount.unique` |
| Observations induced by an arbitrary profile | `profileView`, `ActionProfile` |
| Posterior reporting and optimal behavior | `IsBayesRule`, `IsOptimalReply`, `PosteriorProfile`, `OptimalProfile` |
| Equivalence of optimality and posterior reporting | `optimal_reply_iff`, `optimal_profile_iff` |

### A.2 Projection geometry and Bayesian identification

| Mathematical content | Lean declarations |
|---|---|
| Squared norms and projection equations | `energy`, `IsPool`, `IsPool.calibrated` |
| Existence and uniqueness of finite projections | `exists_row_pool`, `poolRows`, `poolRows_spec`, `IsPool.unique` |
| Upper and lower projection comparisons | `IsPool.min_energy`, `IsPool.compare`, `IsPool.rayleigh` |
| Monotonicity and dominance | `IsPool.mono`, `IsPool.dominates` |
| Addition of a private coordinate | `Fresh`, `IsPool.with_private`, `IsPool.private_energy` |
| Private coordinates and finite histories | `PrivateBatch`, `SignalFrame`, `history_frame` |
| Recursive coefficient vectors | `networkRows`, `SignalFrame.calibrated` |
| Individual and pooled counts | `rowCount`, `pooledCount`, `rowCount_zero`, `pooledCount_zero` |
| Empty and singleton pools | `poolRows_empty`, `poolRows_one`, `pooledCount_empty` |
| Count recursion and observation-edge identities | `rowCount_step`, `count_edge`, `SignalFrame.edge` |
| Pool monotonicity | `pooledCount_mono`, `row_le_pool` |
| Posterior reporting and decoding | `posteriorReport`, `logEvidence`, `decodeReport`, `decode_posteriorReport` |
| Information spaces and projected observations | `informationSpace`, `projectedData`, `SignalFrame.information_pool`, `SignalFrame.data_eq_iff` |
| Feasibility of canonical strategies | `historyView_recovers`, `historyAction_strategy` |
| Gaussian translation argument | `hiddenShift_view`, `hiddenShift_density`, `bayes_rule_of_shift` |
| Canonical Bayesian optimality | `historyAction_bayesian`, `historyAction_optimal`, `every_schedule_bayesian` |
| Gaussian marginal laws | `unit_reading_law`, `calibrated_reading_law`, `calibrated_evidence_law` |
| Conditional evidence distribution | `historyAction_evidence_law` |
| Almost-sure posterior uniqueness | `balanced_order`, `IsBayesRule.unique_ae` |
| Identification of arbitrary optimal profiles | `PosteriorProfile.actions`, `PosteriorProfile.effective`, `PosteriorProfile.effective_iff` |
| Finite-horizon consistency | `SignalFrame.row_gram`, `prefixSample_law`, `prefix_row_reading`, `historyAction_prefix`, `historyView_prefix` |
| Common strategies across horizons | `horizon_independent_strategy` |
| Economic count-path identification | `EconomicCounts`, `economic_counts_iff` |
| Combined economic conclusions | `EconomicLaws`, `economic_laws` |

### A.3 Two-team construction

| Mathematical content | Lean declarations |
|---|---|
| Team means and private-coordinate statistics | `teamMean`, `PrivateBatch.mean_stats`, `PrivateBatch.mean_ortho` |
| Common-inheritance projection | `PrivateBatch.broadcast`, `broadcast_factor` |
| Block invariant | `SplitInfo`, `SplitInfo.initial`, `SplitInfo.ge` |
| Controlled squared norm of the contrast | `contrast_step` |
| Preservation of the block invariant | `PrivateBatch.split_step`, `SignalFrame.split_block` |
| Additional pooled-information bound | `split_bonus`, `SplitInfo.pooled` |
| Rational numerical certificates | `block_lower_bound`, `block_149`, `block_300` |
| Reset dates and block decomposition | `ResetDate`, `ResetDate.interior`, `reset_cover` |
| Team schedules and permutation invariance | `Teams`, `Teams.lists`, `Teams.reindex`, `twoTeams` |
| Pooled gain and renewal | `Teams.block_gain`, `Teams.at_resets` |
| Individual guarantees | `Teams.individual`, `Teams.uniform` |
| Numerical constructions | `geometric_298`, `geometric_600`, `economic_298`, `economic_600`, `directed_600` |
| Matrix asymmetry | `AsymmetricAt`, `asymmetric_matching`, `asymmetric_geometric_example` |
| Lower rates and failure of simultaneous convergence | `asymmetric_geometric_lower_rates`, `economic_298` |
| Permanent listener | `addListener`, `addListener_directed`, `addListener_count`, `addListener_lower`, `economic_299` |

The residualized vector $w=a-(C/Q)p$ in Section 5.1 provides an equivalent geometric explanation of the recovery argument. The declaration `SplitInfo.pooled` directly tests the original contrast against $z-p$.

The first-team nonconvergence calculation in Section 5.5 and the symmetric-matrix specialization in Section 6.1 are deductions from the underlying construction and its permutation-independent bounds.

### A.4 Two-predecessor construction

| Mathematical content | Lean declarations |
|---|---|
| Scalar branch data | `BranchState`, `BranchState.start`, `BranchState.factor`, `BranchState.advance` |
| Normalized loading and fresh squared norm | `BranchState.loading`, `BranchState.spread` |
| Exact scalar identities | `BranchState.Admissible.loss_id`, `BranchState.Admissible.loading_step`, `BranchState.Admissible.spread_step` |
| Local admissibility and induction | `BranchState.LocalBounds`, `BranchState.LocalBounds.step`, `BranchState.run_bounds` |
| Triple gap and normalization losses | `BranchState.LocalBounds.triple_gap`, `BranchState.LocalBounds.loss_cap`, `BranchState.LocalBounds.triple_loss` |
| Accumulated loading separation | `BranchState.separation` |
| Width restrictions and working duration | `BranchState.Width`, `BranchState.width_exists`, `BranchState.Width.rounds` |
| Merger dynamics | `BranchState.mergeInput`, `BranchState.merge`, `BranchState.gather` |
| Merger bounds | `BranchState.Ready.merge_step`, `BranchState.Ready.gather_bounds` |
| Final root separation | `BranchState.Separated`, `BranchState.Width.separated` |
| Pair projection and triple overlap | `BranchState.Admissible.project_pair`, `BranchState.Admissible.overlap` |
| Cross-branch inner products | `BranchState.mix_cross`, `PairStep.cross` |
| Actual two-predecessor updates | `PairStep`, `PairStep.count`, `PairStep.same`, `PairStep.overlap` |
| Signed recovery from two roots | `BranchState.Separated.recover`, `BranchState.Separated.pool_gain` |
| Exactly two predecessors | `BinaryForest.Two`, `BinaryForest.fill_round` |
| Local groups and representatives | `BinaryForest.Packet`, `BinaryForest.Packet.step`, `BinaryForest.Packet.select` |
| Working rounds | `BinaryForest.working_rounds` |
| Binary merger implementation | `BinaryForest.Level.reduce_one`, `BinaryForest.gather_levels` |
| Initialization | `BinaryForest.initial_roots`, `BinaryForest.first_boundary` |
| Renewal of the root pool | `BinaryForest.grow_roots`, `BinaryForest.next_boundary` |
| Individual rate preservation | `BinaryForest.Two.propagate`, `BinaryForest.Next.rate` |
| Infinite deterministic schedule | `BinaryForest.schedule_of_chain`, `BinaryForest.schedule_at_width` |
| Recurring asymmetry | `BinaryForest.common_asymmetric` |
| Embedding into larger cohorts | `BinaryForest.placeSites` |
| Arbitrary finite targets | `economic_two_observations` |

### A.5 Upper bounds and rate interpretations

| Mathematical content | Lean declarations |
|---|---|
| General pooled-growth comparison | `PrivateBatch.growth`, `pooledGrowth` |
| Coarse pooled-growth bound | `pooledGrowth_coarse`, `pooledCount_univ_bound` |
| Individual count and rate bounds | `rowCount_bound`, `rowRate_le_card` |
| Small cohorts and single-predecessor schedules | `small_cohort_bound`, `at_most_one_bound` |
| Limiting inherited rates | `inheritedRate_limit` |
| Closure of the minimum-rate group | `minimum_group_closed` |
| Negative-drift argument | `choose_drift`, `pooled_drift`, `no_persistent_deficit` |
| Ordinary-limit obstruction | `convergent_position_bound` |
| Refined pooled growth | `comparison_error`, `pooledGrowth_near` |
| Observation walks | `Walk`, `Walk.gain`, `SignalFrame.walk_distance` |
| Pooling surplus | `PrivateBatch.surplus`, `SignalFrame.pool_surplus`, `pooling_common_endpoint` |
| Uniform surplus bound | `poolCap`, `pool_le_cap` |
| Ancestor sets and closure | `ancestors`, `ancestors_add`, `ancestors_closed`, `ancestors_nonempty` |
| Growth through ancestor groups | `ancestors_coarse`, `growth_of_cap`, `ancestry_growth` |
| Cohort minimum | `minPos`, `minCount`, `minimumRate` |
| Consequences of sustained window growth | `iterate_window`, `window_large`, `minCount_forces_lists` |
| Simultaneous forward bounds | `late_linear_support` |
| Finite-family contradiction | `window_surplus_band`, `finite_band_obstruction` |
| Fixed-window obstruction | `fixed_window_frequent`, `fixed_window_liminf` |
| Periodic reachability | `PeriodicLists.idempotent_duration`, `PeriodicLists.group` |
| Periodic block estimate | `PeriodicGroup.block` |
| Periodic potential and affine bound | `periodicPotential`, `affine_on_multiples` |
| Periodic rate obstruction | `PeriodicGroup.upper`, `periodic_upper`, `periodic_lists_limsup`, `periodic_lower_obstruction` |
| Fixed-list obstruction | `fixed_upper`, `fixed_lists_limsup` |
| Full-observation schedule | `fullSchedule`, `fullSchedule_fixed`, `fullSchedule_same` |
| Full-observation recurrence and sharpness | `fullSchedule_pool_step`, `fullSchedule_pool_lower`, `fullSchedule_sharp` |
| Equivalence of lower-rate interpretations | `minimum_liminf_eq`, `every_position_iff_minimum` |

The strict finite-window excess under full observation in Section 7.8 follows directly from the exact pooled recurrence.

## Verification note

This exposition reconstructs and checks the mathematical argument against the supplied Lean source by offline mathematical inspection. The numerical guarantees are analytical and use exact rational certificates. No simulation was used.

An offline replay checked the submitted Lean file and its theorem dependencies. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The economic interpretation requires a separate review. No Comparator replay or human sign-off is recorded here.
