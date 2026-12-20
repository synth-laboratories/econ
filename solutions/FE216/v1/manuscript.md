# Power universality of Blackwell experiments under arbitrary support constraints

*FE216 · Human review pending*

**Question and prior work.** [Verhagen, Tomamichel and Haapasalo (2024), §6, p. 43](https://arxiv.org/pdf/2407.16581v1#page=43) proposed the four pairwise tests. [Verhagen (2026), Conjecture 3.30, p. 72](https://arxiv.org/pdf/2610.16267v1#page=72) specifies the compatibility conditions in equations (314)–(316). [Farooq, Fritz, Haapasalo and Tomamichel, Lemma 12](https://arxiv.org/html/2301.07353v2#S3.SS2) already combined statistical classification with exact correction for equal supports. [Verhagen, Tomamichel and Haapasalo, Propositions 9 and 16](https://arxiv.org/pdf/2407.16581v1) treated two further families. The argument here preserves all required zeros during the correction for every compatible finite support pattern. It concerns the classical power universality test. The adjacent conjectures on spectral comparison and homomorphisms are outside its scope.

## 1. Economic setting and characterization

An information experiment describes the distribution of observable signals conditional on an unknown economic state. Let $D$ be a finite, nonempty set of states and $X$ a finite, nonempty set of signals. An experiment is represented by a nonnegative matrix
$$
P=(P_{xi})_{x\in X,\ i\in D}.
$$
For a normalized experiment,
$$
\sum_{x\in X}P_{xi}=1
\qquad\text{for every }i\in D.
$$
Thus column $i$ is the distribution of signals when the true state is $i$.

Throughout, we work with finite, nonempty signal spaces. Matrices are considered up to permutation of rows and padding with zero rows. In particular, the zero element is represented by a matrix with at least one row, all of whose entries are zero. This convention ensures that stochastic kernels into the signal space of the zero experiment exist.

Write
$$
S_i(P)=\{x\in X:P_{xi}>0\}
$$
for the support of column $i$. Support relationships have an immediate informational interpretation. If $S_i(P)\subseteq S_j(P)$, every signal possible under $i$ is also possible under $j$. An observation that rules out $j$ must therefore rule out $i$ as well.

### Blackwell dominance

An experiment $P$ **dominates** an experiment $Q$, written $P\succeq Q$, if there exists a nonnegative column-stochastic matrix $K$ satisfying
$$
Q_{zi}=\sum_x K_{zx}P_{xi},
\qquad
\sum_zK_{zx}=1
\quad\text{for every }x.
$$

The matrix $K$ is a garbling kernel. It transforms an observed signal into a randomized output without access to the underlying state. The same transformation must reproduce every state-conditional distribution of $Q$.

Economically, a decision maker observing a normalized experiment $P$ can simulate $Q$ before choosing an action. Consequently, every decision rule available under $Q$ can be implemented under $P$, for any prior and payoff function.

### Admissible support constraints

Represent the constraint system $\Xi$ by a preorder $\preceq_\Xi$ on $D$. Reflexivity and transitivity are its defining properties. Interpret
$$
i\preceq_\Xi j
$$
as requiring $S_i(P)\subseteq S_j(P)$ for every admissible experiment.

The correspondence between the constraint labels in the working formulation and the preorder is given by the following table.

| Constraint label for $(i,j)$ | Preorder condition |
|---|---|
| Equal supports | $i\preceq_\Xi j$ and $j\preceq_\Xi i$ |
| Directed inclusion | $i\preceq_\Xi j$ and $j\npreceq_\Xi i$ |
| Reverse inclusion | $j\preceq_\Xi i$ and $i\npreceq_\Xi j$ |
| Unconstrained | $i\npreceq_\Xi j$ and $j\npreceq_\Xi i$ |

To see why this translation captures the stated compatibility requirements, begin with a compatible system of labels. Declare $i\preceq_\Xi j$ whenever the label requires equality or inclusion from $i$ to $j$, and include every reflexive comparison.

Suppose $i\preceq_\Xi j$ and $j\preceq_\Xi k$. If both comparisons carry equality labels, the compatibility rules require equality between $i$ and $k$. If at least one carries a directed inclusion label, the rules require the corresponding directed inclusion from $i$ to $k$. In either case, $i\preceq_\Xi k$. Thus the relation is transitive.

Conversely, every preorder induces labels through the table. Reversal symmetry follows immediately. Mutual comparison is an equivalence relation, so equality labels compose correctly. Moreover, if
$$
i\preceq_\Xi j\preceq_\Xi k
$$
and $k\preceq_\Xi i$, transitivity implies that all three states are mutually comparable in both directions. Consequently, a chain containing a one-way comparison cannot acquire a reverse comparison between its endpoints. This gives the required composition rule for directed inclusions.

An admissible matrix $P$ is nonnegative, satisfies every required weak support inclusion, and either is zero or has a common positive row. For a nonzero admissible matrix,
$$
\bigcap_{i\in D}S_i(P)\ne\varnothing.
$$

The common row represents an observation that remains possible in every state. It will play an essential role in the construction of an exact garbling.

The Lean structures `Constraints` and `Valid` encode these conditions. The distinction between weak constraints on general experiments and stronger conditions on the candidate universal experiment is fundamental.

### Products and power universality

Semiring addition stacks rows. Multiplication takes the columnwise tensor product,
$$
(P\otimes Q)_{(x,z),i}=P_{xi}Q_{zi}.
$$
For normalized experiments, multiplication represents conditionally independent observations given the state.

The $n$-th power of an experiment $U$ with signal space $Y$ has signal space $Y^n$ and entries
$$
U^{\otimes n}_{wi}
=\prod_{\ell=1}^{n}U_{w_\ell i}.
$$
At exponent zero, the unique empty word has probability one in every state. This is the uninformative unit experiment, denoted by $\mathbf 1$.

A normalized admissible experiment $U$ is **power universal** if, for every admissible comparison,
$$
 A\succeq B
 \quad\Longrightarrow\quad
 \exists n\geq0:\ B\otimes U^{\otimes n}\succeq A.
 \tag{1}
$$

The exponent is an integer and may depend on the comparison. Economically, sufficiently many independent observations of $U$, combined with the less informative experiment $B$, can reproduce the more informative experiment $A$ exactly.

There are two natural choices for the comparison domain in (1).

- The **full semiring domain** allows arbitrary admissible column masses, including the zero element.
- The **normalized domain** requires both $A$ and $B$ to have unit column masses.

The Lean definition `PowerUniversal` includes a Boolean parameter selecting between these domains. The characterization below holds for both.

### The characterization

**Theorem (power universality).** Let $D$ be finite and nonempty, let $\Xi$ be any compatible constraint preorder, and let $U$ be a normalized admissible experiment with a finite, nonempty signal space. Represent all comparison experiments using finite, nonempty signal spaces.

Then $U$ is power universal if and only if the following conditions hold for every ordered pair of distinct states.

1. **Directed inclusion.** If $i\preceq_\Xi j$ and $j\npreceq_\Xi i$, then
   $$
   S_i(U)\subsetneq S_j(U).
   $$

2. **Equal supports.** If $i\preceq_\Xi j$ and $j\preceq_\Xi i$, then
   $$
   S_i(U)=S_j(U)
   \quad\text{and}\quad U_{\cdot i}\ne U_{\cdot j}.
   $$

3. **Unconstrained pair.** If neither comparison is imposed, then
   $$
   S_i(U)\nsubseteq S_j(U),
   \qquad
   S_j(U)\nsubseteq S_i(U).
   $$

Quantification over ordered pairs includes both orientations of directed inclusion.

The conclusion holds both for the full semiring comparison domain and for comparisons restricted to normalized experiments.

The proof uses the equivalent compact formulation
$$
\boxed{
\begin{aligned}
S_i(U)\subseteq S_j(U)
&\iff i\preceq_\Xi j,\\
U_{\cdot i}=U_{\cdot j}
&\implies i=j.
\end{aligned}}
\tag{2}
$$
Global column distinctness introduces no additional restriction because unequal supports already distinguish columns.

In the Lean development, `Tests` expresses (2), `PairwiseTests` expresses the three explicit cases, and `tests_iff_pairwise` establishes their equivalence under admissibility. The final characterization is `Blackwell.resolution`.

## 2. Reducing universality to the simulation of normalized targets

The first step replaces comparisons between two arbitrary experiments with a simpler simulation problem.

Say that $U$ **covers** the admissible normalized experiments if
$$
\forall A\text{ admissible and normalized},\quad
\exists n\geq0:\ U^{\otimes n}\succeq A.
\tag{3}
$$
As throughout, the target $A$ has a finite, nonempty signal space.

We establish that coverage and power universality are equivalent for either comparison domain.

### Power universality implies coverage

Suppose $U$ is power universal. Every normalized experiment $A$ dominates $\mathbf 1$, since the decision maker can discard the signal. The unit experiment is admissible and normalized.

Applying (1) gives
$$
\mathbf 1\otimes U^{\otimes n}\succeq A
$$
for some $n$. Removing the redundant unit signal yields
$$
U^{\otimes n}\succeq A.
$$
This proves coverage.

### Coverage implies power universality

Conversely, suppose coverage holds and $A\succeq B$. A stochastic garbling preserves each column's total mass. Indeed, if $B=KA$, then
$$
\begin{aligned}
\sum_z B_{zi}
&=\sum_x\left(\sum_zK_{zx}\right)A_{xi}\\
&=\sum_xA_{xi}.
\end{aligned}
$$
Denote this common mass by $m_i$.

If $A\ne0$, its common positive row guarantees $m_i>0$ for every state. Define
$$
\widehat A_{xi}=\frac{A_{xi}}{m_i}.
$$
Positive column rescaling preserves all supports and the common positive row. Consequently, $\widehat A$ is an admissible normalized target.

Coverage supplies an exponent $n$ and stochastic kernel $K$ with
$$
KU^{\otimes n}=\widehat A.
$$

On observing $(z,w)$ from $B\otimes U^{\otimes n}$, use the kernel $K_{\cdot w}$, disregarding $z$. The resulting output satisfies
$$
\begin{aligned}
\sum_{z,w}K_{xw}B_{zi}U^{\otimes n}_{wi}
&=\left(\sum_zB_{zi}\right)
  \left(\sum_wK_{xw}U^{\otimes n}_{wi}\right)\\
&=m_i\widehat A_{xi}\\
&=A_{xi}.
\end{aligned}
$$

If $A=0$, mass preservation and nonnegativity give $B=0$. Choose any signal $t$ in the nonempty output space of $A$. At exponent zero, the deterministic kernel that always outputs $t$ maps $B\otimes\mathbf 1$ to $A$.

The nonempty-representative convention matters in this last case. If $A$ had no rows and $B$ had one all-zero row, then $A\succeq B$ would hold vacuously. Yet no column-stochastic kernel could map the nonempty signal space of $B\otimes U^{\otimes n}$ into the empty signal space of $A$. Representing zero by at least one zero row avoids this obstruction and agrees with the intended zero-padding convention.

We have proved the equivalence
$$
\boxed{\text{Power universality}\iff\text{coverage}.}
$$

This is `powerUniversal_iff_covers` in Lean. It resolves the normalization ambiguity in the working question. The same coverage property characterizes universality across both comparison domains.

## 3. Necessity of the pairwise conditions

Suppose $U$ is power universal. By the preceding reduction, every normalized admissible target is a garbling of some finite power of $U$.

Two informational restrictions survive repetition and garbling.

First, support inclusion survives repetition because a word possible under $i$ consists entirely of letters possible under $i$. If
$$
S_i(U)\subseteq S_j(U),
$$
every such word is also possible under $j$.

Support inclusion also survives garbling. If an output $z$ has positive probability under $i$, some input $x$ satisfies
$$
K_{zx}>0,\qquad P_{xi}>0.
$$
Support inclusion gives $P_{xj}>0$, so the same summand makes the output positive under $j$.

Second, identical columns remain identical under repeated independent observations of the same experiment and under subsequent stochastic garbling. Indeed, if $U_{\cdot i}=U_{\cdot j}$, then every word has the same likelihood under $i$ and $j$. Applying a common kernel preserves that equality.

These observations allow us to test necessity using simple binary experiments.

### Excluding unintended support inclusions

Fix $i,j$ with $i\npreceq_\Xi j$. Consider a binary experiment whose probability of the first signal in state $k$ is
$$
p_k=
\begin{cases}
1/2,&i\preceq_\Xi k,\\
0,&\text{otherwise}.
\end{cases}
$$

The second signal has probability $1-p_k$, which is positive everywhere. The first signal is possible precisely on the principal upper set of $i$.

Transitivity makes this experiment admissible. Whenever $k\preceq_\Xi l$ and the first signal is possible under $k$, we have $i\preceq_\Xi k\preceq_\Xi l$, so it is also possible under $l$.

Reflexivity gives $p_i=1/2$, whereas $p_j=0$. The target therefore violates support inclusion from $i$ to $j$.

If $U$ possessed that inclusion, every garbling of every power would inherit it, contradicting coverage. Hence $U$ has no support inclusions beyond those imposed by $\Xi$.

### Excluding identical columns

For distinct states $i,j$, consider another binary experiment with
$$
p_k=
\begin{cases}
1/2,&k=i,\\
1/3,&k\ne i.
\end{cases}
$$
Both signals occur with positive probability in every state, so this experiment respects every constraint preorder. Its columns at $i$ and $j$ differ.

Identical columns of $U$ would make simulation of this target impossible. Thus all distinct states must have different columns.

Together with admissibility, these arguments prove (2). In particular, a one-way support requirement must be realized by a strict inclusion in $U$, and an unconstrained pair must have incomparable supports.

The Lean theorem `necessary` establishes this implication for both comparison domains.

## 4. Sufficiency through classification with controlled errors

Assume (2), and fix an arbitrary admissible normalized target $A$, with signal space $X$.

The central difficulty is exact simulation. Repeated observations of distinct distributions permit increasingly accurate statistical identification of the state. Small classification errors, however, can produce positive probabilities at target entries that must equal zero. Even when all target entries are positive, approximate simulation alone does not establish Blackwell dominance.

The proof addresses these difficulties in two stages. It constructs a classifier whose possible mistakes respect the target supports. It then adjusts the output distributions attached to the classifier's labels until the induced experiment equals $A$ exactly.

### A classifier that respects the support order

For a word $w\in Y^n$, write
$$
L_i(w)=\prod_{\ell=1}^n U_{w_\ell i}.
$$

We impose the following conservative conditions to preserve support for every admissible target and to bound classification errors uniformly.

- If $i\npreceq_\Xi j$, then a positive likelihood under $j$ must prevent acceptance of $i$. Otherwise, using the target distribution for label $i$ could produce an output forbidden under the true state $j$.
- If $i\preceq_\Xi j$ and $i\ne j$, then a competitor $j$ whose likelihood matches or exceeds that of $i$ must prevent acceptance of $i$. This will ensure uniqueness and support accurate classification.

We encode these two requirements using nonnegative competitor weights. The weights are chosen so that their total mass for a single observation is strictly below one. Multiplying them across observations will then give a vanishing error bound.

For every ordered pair of states define
$$
p_{ij}(y)=
\begin{cases}
0,&i=j,\\
\sqrt{U_{yi}U_{yj}},
 &i\ne j,\ i\preceq_\Xi j,\\
U_{yi}\mathbf 1_{\{U_{yj}>0\}},
 &i\ne j,\ i\npreceq_\Xi j.
\end{cases}
$$

Let
$$
\rho_{ij}=\sum_y p_{ij}(y),
\qquad
C_{ij}(w)=\prod_{\ell=1}^n p_{ij}(w_\ell).
$$

The decisive inequality is
$$
0\leq\rho_{ij}<1
\qquad\text{for every }i,j.
\tag{4}
$$

For distinct states satisfying $i\preceq_\Xi j$, the arithmetic-geometric mean inequality gives
$$
\sum_y\sqrt{U_{yi}U_{yj}}
\leq \sum_y\frac{U_{yi}+U_{yj}}2=1.
$$
At least one inequality is strict because the two columns differ.

When $i\npreceq_\Xi j$, condition (2) supplies a signal possible under $i$ and impossible under $j$. Therefore
$$
\rho_{ij}
=\sum_{y\in S_j(U)}U_{yi}<1.
$$
At exponent zero the diagonal product is empty and equals one, so the classifier rejects the empty word. The diagonal bound uses $0^0=1$. For positive exponents the diagonal case follows from $\rho_{ii}=0$.

The classifier accepts state $i$ when
$$
L_i(w)>\sum_{j\in D}C_{ij}(w).
\tag{5}
$$
If no state is accepted, it rejects the observation, denoted by $\bot$.

To understand this rule, suppose $i$ is accepted and $L_j(w)>0$. Acceptance implies $L_i(w)>0$.

If $i\npreceq_\Xi j$, every letter of $w$ belongs to $S_j(U)$, giving
$$
C_{ij}(w)=L_i(w).
$$
This contradicts (5). Consequently, acceptance requires
$$
i\preceq_\Xi j.
\tag{6}
$$

For a distinct competitor $j$ satisfying $i\preceq_\Xi j$,
$$
C_{ij}(w)=\sqrt{L_i(w)L_j(w)}.
$$
If $L_j(w)\geq L_i(w)$, this term alone contradicts acceptance. Thus the accepted state has strictly greater likelihood than every other possible state.

In particular, acceptance is unique. The classifier
$$
g(w)\in D\cup\{\bot\}
$$
is a well-defined function of the observed word.

Equation (6) is the crucial support guarantee. Whenever $g(w)=i$ and the word can occur under the true state $j$, admissibility of $A$ implies
$$
S_i(A)\subseteq S_j(A).
\tag{7}
$$

The eventual output rule can therefore use any distribution supported on the target's $i$-th column without producing an impossible target signal under $j$.

### Making all error probabilities sufficiently small

Count both rejection and incorrect classification as errors. Under state $i$, define
$$
e_i=\sum_{w:g(w)\ne i}L_i(w).
$$

Whenever $g(w)\ne i$, acceptance of $i$ has failed. Hence
$$
L_i(w)\leq\sum_j C_{ij}(w).
$$
Summing and using the factorization of product weights gives
$$
\begin{aligned}
e_i
&\leq\sum_j\sum_w C_{ij}(w)\\
&=\sum_j\left(\sum_y p_{ij}(y)\right)^n\\
&=\sum_j\rho_{ij}^{\,n}.
\end{aligned}
\tag{8}
$$

The factorization follows from the finite-product identity
$$
\sum_{w\in Y^n}\prod_{\ell=1}^n p(w_\ell)
=\left(\sum_{y\in Y}p(y)\right)^n.
$$
It holds without any normalization assumption on the weights $p(y)$.

By (4), the bound in (8) converges exponentially to zero.

There are finitely many states and finitely many positive entries of $A$. We may therefore fix a **single finite exponent** $n$ such that simultaneously
$$
e_j<\frac14
\quad\text{and}\quad
e_j<A_{zj}\ \text{whenever }A_{zj}>0.
\tag{9}
$$

The first inequality will yield a contraction. The second will guarantee nonnegativity of the updated response distributions through a uniform estimate.

From now on, hold this exponent fixed and write
$$
P=U^{\otimes n}.
$$
The matrix $P$ is nonnegative and normalized. Indeed, the same finite-product identity gives
$$
\sum_wP_{wj}
=\left(\sum_yU_{yj}\right)^n
=1.
$$

Conditions (7) and (9) are precisely the properties collected by the Lean structure `GoodFor`. Their simultaneous attainment is established by `classifier_for`.

## 5. From controlled classification to exact garbling

Choose a common positive target row $t$, so that
$$
A_{tj}>0\qquad\text{for every }j.
$$
Such a row exists because $A$ is admissible and normalized and the state space is nonempty.

Consider the set of proposed output distributions
$$
\mathcal S_A=
\left\{
x\in\mathbb R^{X\times D}:
\begin{array}{l}
x_{zi}\geq0\quad\text{for all }z,i,\\
\sum_z x_{zi}=1\quad\text{for all }i,\\
A_{zi}=0\Rightarrow x_{zi}=0
\end{array}
\right\}.
$$

Each column of $x$ specifies a randomized response to a classifier label. The set is nonempty because $A\in\mathcal S_A$.

Define the stochastic kernel
$$
R_x(z\mid w)=
\begin{cases}
x_{zi},&g(w)=i,\\
\mathbf 1_{\{z=t\}},&g(w)=\bot.
\end{cases}
$$

Rejection always produces the common target signal. Accepted labels use their corresponding proposed distributions. Neither operation accesses the true state.

Let
$$
F(x)_{zj}=\sum_w R_x(z\mid w)P_{wj}
$$
be the induced experiment. Our objective is $F(x)=A$.

### The correction map

The discrepancy itself can have negative coordinates. The nonnegativity requirement applies to the updated response distributions.

If classification were perfect, the induced experiment would satisfy $F(x)=x$. Because classification errors are rare, $F(x)$ remains close to $x$. This suggests updating the proposed distributions by adding the discrepancy between the desired and current output laws,
$$
T(x)=x+\underbrace{(A-F(x))}_{\text{current simulation error}}.
$$

The intuition is that a change in the proposed response distributions should produce a nearly equal change in the simulated experiment. We will make this precise by proving that the update is a contraction.

Since $P$ is normalized,
$$
x_{zj}=\sum_w x_{zj}P_{wj}.
$$
Substituting into the update gives
$$
T(x)_{zj}
=A_{zj}+\sum_w
\bigl(x_{zj}-R_x(z\mid w)\bigr)P_{wj}.
\tag{10}
$$

Equivalently,
$$
T(x)=A+x-F(x).
\tag{11}
$$
Thus a fixed point of $T$ implements the target exactly.

The expression in (10) reveals why the classifier is useful. Every correctly classified word satisfies
$$
R_x(z\mid w)=x_{zj},
$$
so its contribution to the correction vanishes. Only classification errors and rejections affect the update.

### Preservation of the feasible set

We claim that
$$
T(\mathcal S_A)\subseteq\mathcal S_A.
$$

**Column normalization.** Summing (10) over $z$, the correction disappears because both $x_{\cdot j}$ and $R_x(\cdot\mid w)$ are probability vectors. Explicitly,
$$
\begin{aligned}
\sum_z T(x)_{zj}
&=\sum_z A_{zj}
+\sum_w\left(\sum_z x_{zj}
-\sum_zR_x(z\mid w)\right)P_{wj}\\
&=1+\sum_w(1-1)P_{wj}\\
&=1.
\end{aligned}
$$

**Preservation of required zeros.** Suppose $A_{zj}=0$. Then $x_{zj}=0$.

For any word of positive probability under $j$, rejection cannot produce $z$, since $t$ is a common positive row. If the classifier accepts $i$, equation (7) implies $A_{zi}=0$, hence $x_{zi}=0$.

Every summand in (10) is consequently zero, and
$$
T(x)_{zj}=0.
$$

**Nonnegativity at positive target entries.** Suppose $A_{zj}>0$. Each difference of probabilities in (10) is bounded below by $-1$, and correctly classified words contribute zero. Therefore
$$
\begin{aligned}
T(x)_{zj}
&\geq A_{zj}-\sum_{w:g(w)\ne j}P_{wj}\\
&=A_{zj}-e_j\\
&>0
\end{aligned}
$$
by (9).

The update preserves every required zero and retains nonnegativity at every other coordinate. The error threshold relative to the positive target entries provides a uniform sufficient bound guaranteeing nonnegativity of the updated response distributions. Particular targets may admit exact correction under weaker bounds.

These arguments establish the feasible-set preservation result `correct_maps`.

### Contraction and existence of a fixed point

Let $x,y\in\mathcal S_A$ and put
$$
r=\max_{z,i}|x_{zi}-y_{zi}|.
$$

For any word, changing the proposed distributions from $x$ to $y$ changes the response probability by at most $r$. A rejection response is unchanged.

On correctly classified words, the difference between the two correction terms vanishes. On all remaining words, its absolute value is at most
$$
|x_{zj}-y_{zj}|
+
|R_x(z\mid w)-R_y(z\mid w)|
\leq 2r.
$$
Consequently,
$$
\begin{aligned}
|T(x)_{zj}-T(y)_{zj}|
&\leq 2r\sum_{w:g(w)\ne j}P_{wj}\\
&=2re_j\\
&\leq\frac12r.
\end{aligned}
\tag{12}
$$

Thus $T$ is a contraction in the maximum norm.

The supplied proof establishes convergence directly. Start from $x^{(0)}=A$ and recursively define
$$
x^{(k+1)}=T(x^{(k)}).
$$
All iterates remain in $\mathcal S_A$. Any two probability entries differ by at most one, so applying (12) repeatedly yields
$$
\begin{aligned}
\left\|x^{(m+k)}-x^{(k)}\right\|_\infty
&\leq 2^{-k}
\left\|x^{(m)}-x^{(0)}\right\|_\infty\\
&\leq 2^{-k}
\end{aligned}
$$
for every $m,k\geq0$.

Each coordinate is Cauchy and converges in $\mathbb R$. Let $x^*$ denote the matrix of coordinate limits.

Nonnegativity, column normalization, and required zeros pass to the limit. Hence $x^*\in\mathcal S_A$. The correction formula consists of finite sums of continuous expressions in the proposed probabilities, so taking limits in the recursion gives
$$
T(x^*)=x^*.
$$

Equation (11) now yields
$$
F(x^*)=A.
$$
Equivalently,
$$
\sum_w R_{x^*}(z\mid w)U^{\otimes n}_{wj}
=A_{zj}
\qquad\text{for every }z,j.
$$

The kernel $R_{x^*}$ witnesses exact Blackwell dominance of $A$ by $U^{\otimes n}$.

The distinction between the two indices is crucial. The sample size $n$ was fixed before the correction iteration began. The limiting index $k$ concerns the construction of a stochastic kernel on that already finite signal space. The result therefore establishes **exact finite-power simulation**.

Since $A$ was arbitrary, coverage follows. Section 2 then gives power universality.

In Lean, `correct_fixed` establishes the existence of the fixed point, and `GoodFor.dominates` obtains the exact stochastic implementation. The theorem `Tests.covers` proves coverage from (2). The two directions of the characterization are assembled in `universal_iff_tests` and then translated into the explicit pairwise conditions by `resolution`. $\square$

## 6. Worked example

Consider two states with the directed constraint $1\preceq_\Xi2$, with $2\npreceq_\Xi1$, and take
$$
U=
\begin{pmatrix}
1&1/2\\
0&1/2
\end{pmatrix},
\qquad
A=
\begin{pmatrix}
1&1/3\\
0&2/3
\end{pmatrix}.
$$
Both experiments have a common first signal. The candidate $U$ satisfies strict support inclusion.

Call the signals $a,b$. Under state 1 every observation is $a$. Under state 2 each letter occurs with probability $1/2$.

### Classification with three observations

For the word $aaa$, the likelihoods are
$$
L_1(aaa)=1,
\qquad
L_2(aaa)=\frac18.
$$

The comparison $1\preceq_\Xi2$ uses the geometric-mean penalty, giving
$$
C_{12}(aaa)
=\sqrt{L_1(aaa)L_2(aaa)}
=\sqrt{\frac18}.
$$

The reverse comparison is absent, so the other penalty retains the state-2 likelihood on the support of state 1. Thus
$$
C_{21}(aaa)=\frac18.
$$

Both diagonal charges vanish at this positive exponent. State 1 satisfies the strict acceptance inequality because
$$
1>\sqrt{\frac18},
$$
whereas state 2 fails it because
$$
\frac18=C_{21}(aaa).
$$

For every word containing $b$, we have
$$
L_1(w)=0,\qquad
L_2(w)=\frac18,\qquad
C_{21}(w)=0.
$$
State 2 is therefore accepted on every such word.

The classifier constructed in Section 4 consequently accepts state 1 on $aaa$ and state 2 on every word containing $b$. Its error probabilities are
$$
e_1=0,\qquad e_2=\frac18.
$$
These satisfy both thresholds in (9).

### Exact correction

The response to label 1 must produce $a$, since the target assigns zero probability to $b$ under state 1.

Let $q$ be the probability of producing $b$ after label 2. Under state 2, the classifier supplies label 2 with probability $7/8$. The resulting probability of $b$ is therefore
$$
\frac78q.
$$

Exact implementation requires
$$
q=\frac{2/3}{7/8}=\frac{16}{21}.
$$

The correction iteration for this coordinate is
$$
\begin{aligned}
q^{(k+1)}
&=q^{(k)}+\left(\frac23-\frac78q^{(k)}\right)\\
&=\frac23+\frac18q^{(k)},
\end{aligned}
$$
whose fixed point is precisely $16/21$.

This example illustrates the economic mechanism. Occasional misclassification makes the second output signal too rare if the target distribution is used directly after classification. Increasing its conditional probability following label 2 compensates exactly for that loss.

### Why the error threshold is sufficient

The same example also illustrates the scope of the estimate in Section 5. Retain $U$ and its three-observation classifier, but replace the target by
$$
A'=
\begin{pmatrix}
1&15/16\\
0&1/16
\end{pmatrix}.
$$

Now
$$
e_2=\frac18>\frac1{16},
$$
so the second threshold in (9) fails. Nevertheless, the correction map for the probability $q$ of producing $b$ after label 2 is
$$
T(q)=\frac1{16}+\frac18q.
$$
It maps $[0,1]$ into
$$
\left[\frac1{16},\frac3{16}\right]\subseteq[0,1]
$$
and has the valid fixed point
$$
q=\frac1{14}.
$$

Thus the threshold relative to every positive target entry is sufficient for the general argument, while some individual targets admit exact correction even when that threshold fails.

The calculations in this section are independent mathematical applications of the proof. They are outside the supplied Lean declarations.

## 7. Scope, nonvacuity, and limitations

### Existence of qualifying candidates

The characterization has qualifying candidates for every finite compatible constraint preorder.

Choose distinct numbers $a_j\in(0,1)$. Introduce a common signal $c$ and one additional signal for each state. For each state $j$, let
$$
L_j=\{i\in D:i\preceq_\Xi j\}.
$$

Assign probability $a_j$ to the common signal $c$ and distribute the remaining probability uniformly over the signals indexed by $L_j$. Explicitly,
$$
U_{cj}=a_j,
\qquad
U_{ij}=
\begin{cases}
\dfrac{1-a_j}{|L_j|},&i\in L_j,\\
0,&i\notin L_j.
\end{cases}
$$

Reflexivity makes every $L_j$ nonempty. Each column is normalized, and
$$
S_j(U)=\{c\}\cup L_j.
$$

We have
$$
L_i\subseteq L_j\iff i\preceq_\Xi j.
$$

Indeed, if $L_i\subseteq L_j$, reflexivity gives $i\in L_i$, hence $i\in L_j$ and $i\preceq_\Xi j$. Conversely, if $i\preceq_\Xi j$, then every $k\in L_i$ satisfies
$$
k\preceq_\Xi i\preceq_\Xi j.
$$
Transitivity gives $k\in L_j$, so $L_i\subseteq L_j$.

The common-signal probabilities distinguish all columns. Consequently, this experiment satisfies (2) and is power universal by the theorem.

This construction provides an independent mathematical nonvacuity check for the characterization.

### The structural role of common support

The common positive row supplies a feasible response whenever the classifier rejects an observation. It also reflects a necessary restriction on what a candidate with common support can simulate.

Suppose $U$ has a signal $y_0$ satisfying
$$
U_{y_0i}>0
\qquad\text{for every }i.
$$
For every positive exponent $n$, the constant word
$$
w_0=(y_0,\ldots,y_0)
$$
has positive probability in every state. At exponent zero, the empty word has the same property.

Now let $K$ be any stochastic garbling of $U^{\otimes n}$. Since
$$
\sum_z K_{zw_0}=1,
$$
some output $z_0$ satisfies $K_{z_0w_0}>0$. For every state $i$,
$$
\sum_w K_{z_0w}U^{\otimes n}_{wi}
\geq K_{z_0w_0}U^{\otimes n}_{w_0i}
>0.
$$

Every garbling of every finite power therefore has a common positive row. A normalized target without such a row cannot be covered by this $U$.

Consequently, enlarging the target domain to include experiments without common support while retaining the common-support requirement on $U$ would invalidate the coverage conclusion whenever such targets are available.

### Normalization and the comparison domain

The candidate $U$ is normalized throughout the characterization.

In `resolution`, setting `normalizedOnly := false` gives the full arbitrary-mass semiring comparison domain. Setting it to `true` gives the normalized-only variant. Section 2 proves that these versions are equivalent through the common coverage property.

The full domain includes zero and nonzero experiments with unequal column masses. Every nonzero admissible experiment has strictly positive mass in every column because of its common positive row.

### Finite scope and exponent dependence

The proof uses finitely many states, finitely many signals, and a nonempty state space. All comparison experiments have nonempty signal spaces. The normalized candidate automatically has a nonempty signal space because its columns have unit mass and the state space is nonempty.

The simultaneous error thresholds in Section 4 rely on finiteness. The theorem permits a different exponent for each comparison. It establishes neither a uniform exponent for all targets nor an optimal sample complexity bound.

### Matrix representatives

The working formulation identifies matrices up to permutation of rows and padding with zero rows.

The Lean structure `RowExtension` describes an injection of the original rows into a larger signal space, preserving every original row and filling the remaining rows with zeros. Permutations and zero padding are special cases.

The original experiment dominates its extension through the deterministic embedding of signals. Conversely, the extension dominates the original experiment through a retraction that sends each embedded row back to its original signal. Padded rows have zero probability in every state and may be sent to an arbitrary original signal. The nonempty signal-space convention ensures that such a choice exists.

The associated lemmas establish invariance of admissibility, normalization, support comparisons, column equality, dominance, and the pairwise tests under these changes of representative. They also establish compatibility with stacking, tensor products, and powers. In particular, `RowExtension.words` and `RowExtension.power_iff` justify the treatment of powers and universality on representatives.

The supplied development does not construct the entire quotient semiring and prove all its algebraic laws. Its representative-level results suffice for the characterization proved here.

### Relation to the original conjecture

The working formulation describes compatible support labels through reversal symmetry and composition rules. Section 1 gives the mathematical translation between that formulation and the preorder used in Lean.

The Lean development takes the preorder as its primitive constraint structure. It does not separately formalize an equivalence between the paper's constraint language and the preorder language.

The affirmative conclusion therefore applies to the supplied finite-dimensional working formulation, with the compatibility rules, common-support requirement, and representative conventions stated above.

### Verification status

Harbor compiled the archived Lean source offline with Lean 4.36.0. The reported axioms of `Blackwell.resolution` are `propext`, `Classical.choice` and `Quot.sound`. The proof uses matrix representatives with finite nonempty state and signal spaces. The support and column equality lemmas imply invariance of the pairwise tests. Translation from the source labels to a preorder is explained in prose. Independent Comparator replay and human review remain pending. No priority claim is made.

Within these boundaries, the conclusion is affirmative. **The pairwise support and distinctness conditions characterize power universality for every compatible constraint preorder in the stated finite-dimensional setting.** The conditions identify exactly the support inclusions and column identities that repetition and garbling cannot overcome. Once those restrictions are exhausted, controlled statistical classification and a finite-dimensional correction argument suffice to reproduce every admissible normalized target exactly. Coverage then establishes power universality in both comparison domains.

## Appendix. Correspondence with the Lean development

All declarations below belong to the `Blackwell` namespace. Private auxiliary lemmas are included where they explain a particular mathematical step.

| Mathematical component | Lean declarations |
|---|---|
| Experiment matrices and column properties | `Table`, `Nonnegative`, `Normalized`, `SupportLE`, `SameColumns` |
| Constraint preorder and admissibility | `Constraints`, `Valid` |
| Stochastic kernels and Blackwell dominance | `Stochastic`, `Dominates` |
| Semiring operations and finite powers | `stack`, `tensor`, `unitExp`, `word` |
| Power universality and normalized coverage | `PowerUniversal`, `Covers` |
| Compact and explicit pairwise criteria | `Tests`, `PairwiseTests`, `tests_iff_pairwise` |
| Preservation of column masses | `Dominates.column_sum` |
| Preservation of support inclusion and column equality under garbling | `Dominates.support_mono`, `Dominates.same_mono` |
| Preservation under repetition | `word_nonnegative`, `word_support_mono`, `word_same_mono` |
| Unit experiment and removal of its redundant signal | `unit_valid`, `unit_normalized`, `forget`, `remove_unit` |
| Reduction from universality to coverage | `PowerUniversal.covers` |
| Binary necessity witnesses | `coin`, `coin_valid`, `coin_normalized` |
| Exclusion of extra inclusions and identical columns | `Covers.no_extra_inclusion`, `Covers.distinct`, `necessary` |
| Extension from normalized targets to arbitrary admissible comparisons | `lift_kernel`, `Covers.powerUniversal`, `powerUniversal_iff_covers` |
| Existence of a common positive target row | `Valid.common_of_normalized` |
| Factorization and normalization of product weights | `product_total`, `word_normalized`, `word_letter_pos` |
| One-observation competitor weights | `penalty`, `penalty_nonneg`, `geometric_mean_bound`, `penalty_total_lt` |
| Word-level competitor weights | `charge`, `charge_nonneg`, `charge_total`, `charge_dominates` |
| Acceptance, likelihood comparison, and uniqueness | `Accepts`, `Accepts.positive`, `Accepts.wins`, `Accepts.unique` |
| Classifier construction | `classify`, `accepted_of_label`, `label_of_accepted` |
| Classification error and convergence | `miss`, `miss_le`, `sum_limit_zero`, `miss_eventually_lt` |
| Simultaneous support and error guarantees | `GoodFor`, `classifier_for` |
| Feasible response distributions | `simplex`, `simplex_self` |
| Stochastic response kernel and preservation of required zeros | `rule`, `rule_stochastic`, `rule_zero` |
| Correction map and feasible-set preservation | `correct`, `correct_maps` |
| Contraction estimate | `correct_bound` |
| Coordinatewise convergence of the correction iteration | `probability_le_one`, `probability_gap`, `limit_of_tail_bound`, `iterate_limit` |
| Passage to the limit and existence of a fixed point | `finite_sum_limit`, `simplex_limit`, `fixed_of_iterate_limit`, `correct_fixed` |
| Exact stochastic implementation | `dominates_of_correct_eq`, `GoodFor.dominates` |
| Sufficiency and compact characterization | `Tests.covers`, `universal_iff_tests` |
| Composition of garblings | `Dominates.trans` |
| Row permutations and zero padding | `RowExtension`, `RowExtension.permutation`, `RowExtension.pad_zeros` |
| Invariance of support comparisons, column equality, tests, admissibility, and normalization | `RowExtension.support_iff`, `RowExtension.same_iff`, `RowExtension.tests_iff`, `RowExtension.valid_iff`, `RowExtension.normalized_iff` |
| Dominance under changes of representative | `RowExtension.forward`, `RowExtension.backward`, `RowExtension.dominates_left_iff`, `RowExtension.dominates_right_iff` |
| Compatibility with operations and powers | `RowExtension.under_stack`, `RowExtension.under_tensor`, `RowExtension.words`, `RowExtension.power_iff` |
| Final pairwise characterization for both comparison domains | `Blackwell.resolution` |