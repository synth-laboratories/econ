# Exact Nash equilibrium in random win–lose games at square-root density

*FE-214 · Proof, computational mechanism and scope*

## 1. The question and the result

Consider a two-player simultaneous-move game in which each player has $n$ pure actions. At every action profile, each player receives either zero or one. The players' interests need not be opposed. Both may win, both may lose, or exactly one may win.

The computational question is whether the statistical structure of a randomly drawn game makes an exact Nash equilibrium accessible in expected polynomial time, while preserving correctness on every realization.

The motivating question is attributed to Andrea Collevecchio, Gabor Lugosi, Adrian Vetta and Rui-Ray Zhang (2025), [arXiv:2510.12846, p. 4](https://arxiv.org/pdf/2510.12846#page=4). The working formulation in `question.md`, lines 3–11, specifies a pilot within the square-root-density regime.

**Theorem.** Let $A,B\in\{0,1\}^{n\times n}$ have jointly independent Bernoulli$(p)$ entries. There exists a single deterministic finite-control bit program which terminates on every realized game of every positive size and returns an exact rational Nash equilibrium.

Writing $T_n(g)$ for its number of elementary transitions on game $g$, there are constants $C>0$ and $D\in\mathbb N$ such that

$$
T_n(g)\leq 2^{2nD}
$$

for every input, and, for every fixed $0<\alpha\leq\beta<\infty$,

$$
\mathbb E_p T_n\leq Cn^2\log(n+1)
$$

for all sufficiently large $n$, uniformly over valid probabilities satisfying

$$
\alpha\leq p\sqrt n\leq\beta.
$$

In particular, the conclusion holds whenever $p_n\sqrt n\to c$ and

$$
e^{-52}2^{-8}<c<0.977.
$$

This is the content of `resolution` in *Solution.lean*, lines 11225–11247. All subsequent declaration references and line numbers refer to that source unless indicated otherwise.

The numerical endpoints specify the requested pilot. The uniform band theorem also covers every fixed positive finite limiting constant, including the endpoints themselves.

A further consequence of the construction, derived in Section 8 below, is the sharper estimate

$$
\boxed{\mathbb E_pT_n=\Theta(n^2)}
$$

on every fixed positive band, under the specified machine and output conventions. This refinement is a mathematical consequence of the implementation bounds. The terminal Lean theorem states the logarithmic upper bound.

The proof combines three searches. A joint win immediately supplies a pure equilibrium. A more expensive polynomial search identifies certain two-action mixed equilibria. An exponential complementary-system search guarantees correctness on every remaining game.

The decisive probabilistic step is showing that the probability of reaching the third search decays sufficiently rapidly to absorb its entire bit-computation cost.

## 2. Economic and probabilistic foundations

Write $A_{ij}$ and $B_{ij}$ for the row and column players' realized payoffs. Their strategy spaces are

$$
\Delta_n=\left\{x\in\mathbb R^n:
x_i\geq0,\quad\sum_i x_i=1\right\}.
$$

Against strategies $y$ and $x$, respectively, the pure-action payoffs are

$$
u_i(y)=\sum_j A_{ij}y_j,
\qquad
v_j(x)=\sum_i B_{ij}x_i.
$$

A profile $(x,y)\in\Delta_n^2$ is a Nash equilibrium exactly when

$$
\begin{aligned}
x_i>0&\implies u_i(y)\geq u_k(y)
                          &&\text{for every }k,\\
y_j>0&\implies v_j(x)\geq v_\ell(x)
                          &&\text{for every }\ell.
\end{aligned}
$$

These inequalities permit unused actions to tie the equilibrium payoff. They exclude arbitrary profitable mixed deviations because every mixed deviation earns a convex combination of pure-action payoffs.

The formal definitions `Game`, `Mix`, `IsDistribution`, `rowPayoff`, `colPayoff` and `IsNash` appear at lines 26–52. Strategies have rational coordinates. The same inequalities establish equilibrium against real-valued mixed deviations.

The information structure is complete information after the draw. Randomness describes the population of computational inputs. Players evaluate deviations against the realized game.

For a cell label $a=(a_1,a_2)\in\{0,1\}^2$, its probability is

$$
w_p(a)=p^{a_1+a_2}(1-p)^{2-a_1-a_2}.
$$

The probability of a complete game $g$ is therefore

$$
\Pr_p(g)=\prod_{i,j}w_p(g(i,j)).
$$

Expectations are finite weighted sums over all games. The definitions and normalization are given by `bernWeight`, `labelWeight`, `gameWeight`, `expected`, `probability_rectangle` and `gameWeight_total` at lines 629–684.

The program receives the dimension and realized payoff matrices. It receives no distributional parameter, limiting constant or convergence rate.

## 3. Two inexpensive equilibrium searches

### 3.1. Joint wins

The first search scans for a cell satisfying

$$
(A_{ij},B_{ij})=(1,1).
$$

The corresponding pure strategies form a Nash equilibrium because both players receive their maximum possible payoff. This is `pure_nash`, lines 120–128.

Let $W$ denote failure of this search. Independence gives

$$
\Pr_p(W)=(1-p^2)^{n^2}
        \leq e^{-p^2n^2}
        \leq e^{-\alpha^2n}
$$

throughout the band (`findWin_none_probability`, line 699, and `findWin_none_exp`, line 1316).

When $p\sqrt n\to c>0$, the expected number of joint wins is asymptotic to $c^2n$. Their absence is exponentially unlikely.

Nevertheless, a fallback costing $e^{Kn}$ transitions would contribute at most $e^{(K-\alpha^2)n}$ under this estimate. That expression need not be polynomially bounded. The pilot allows extremely small positive limiting constants.

The probability of $W$ can readily absorb a polynomial second search. That search must make the remaining failure probability substantially smaller.

### 3.2. An alternating square

Construct a bipartite graph whose vertices are the row and column actions. Declare a cell to be an edge when at least one player wins there. Its edge probability is

$$
q=1-(1-p)^2=2p-p^2.
$$

Choose rows $i<k$ and columns $j<\ell$. Require the four labels to have the following pattern, or the pattern obtained by interchanging the two payoff coordinates.

| | $j$ | $\ell$ |
|---|---|---|
| $i$ | $(1,0)$ | $(0,1)$ |
| $k$ | $(0,1)$ | $(1,0)$ |

Additionally require that the common neighbors of columns $j,\ell$ are exactly rows $i,k$, and that the common neighbors of rows $i,k$ are exactly columns $j,\ell$.

These conditions define a *certificate* (`Edge` and `Certificate`, lines 130–145).

Consider the uniform mixtures

$$
x=\frac{e_i+e_k}{2},
\qquad
y=\frac{e_j+e_\ell}{2}.
$$

Every supported action earns exactly $1/2$. An outside row $r$ cannot be adjacent to both selected columns. At least one relevant cell consequently has label $(0,0)$, giving

$$
u_r(y)=\frac{A_{rj}+A_{r\ell}}2\leq\frac12.
$$

The symmetric argument bounds every outside column's payoff. The proposed profile is an exact equilibrium (`Certificate.payoffs` and `Certificate.isNash`, lines 195–242).

For example, consider

| | $1$ | $2$ | $3$ |
|---|---|---|---|
| $1$ | $(1,0)$ | $(0,1)$ | $(0,1)$ |
| $2$ | $(0,1)$ | $(1,0)$ | $(0,0)$ |
| $3$ | $(1,0)$ | $(0,0)$ | $(0,0)$ |

There is no joint win. The upper-left square certifies the equilibrium $x=y=(1/2,1/2,0)$. Both unused actions tie their respective equilibrium payoffs.

The graph restrictions are stronger than the incentive inequalities require. Their additional force gives a uniqueness property essential to the probability argument.

## 4. How many certificates occur?

Let $Y$ count certified squares, using increasing indices to count each square once. For $n=1$, $Y=0$.

Suppose $n\geq2$. For a fixed square, each alternating corner pattern has probability $[p(1-p)]^4$, and the two patterns are disjoint.

Each outside row passes the common-neighbor test with probability $1-q^2$. The same holds for each outside column. These $2(n-2)$ tests use disjoint pairs of cells, all distinct from the four corners.

Consequently,

$$
\boxed{
m:=\mathbb E_pY
=\binom n2^2\,2[p(1-p)]^4
(1-q^2)^{2(n-2)}.
}
\tag{1}
$$

The factorization and counting arguments appear in `probability_pairs`, line 910, `pattern_probability`, line 1105, `certificate_probability_of_lt`, line 1136, and `expected_Y`, lines 1212–1220.

When $p\sqrt n\to c>0$, equation (1) implies

$$
\frac{\mathbb E_pY}{n^2}
\longrightarrow \frac{c^4}{2}e^{-8c^2},
$$

since $nq^2\to4c^2$.

For a uniform finite-size estimate, put

$$
a=\frac{\alpha^4e^{-16\beta^2}}{128}>0.
$$

If $n\geq2$ and $n\geq8\beta^2$, the band conditions imply $p\leq1/2$ and $q^2\leq4p^2\leq1/2$. Using

$$
\binom n2\geq\frac{n^2}{4},
\qquad
p(1-p)\geq\frac{\alpha}{2\sqrt n},
$$

and $\log(1-u)\geq-2u$ for $0\leq u\leq1/2$, we obtain

$$
(1-q^2)^{2(n-2)}
\geq e^{-4nq^2}\geq e^{-16\beta^2}.
$$

Substitution into (1) gives

$$
m\geq an^2.
\tag{2}
$$

This is `expected_Y_lower_band`, lines 1248–1314.

A quadratic mean alone cannot establish the required failure probability. Different squares share corners, outside tests and neighborhoods. The next argument controls this dependence.

## 5. A superexponential bound on certificate failure

We prove that, uniformly on the fixed band,

$$
\Pr_p(Y=0)\leq e^{-\delta n\log n}
\tag{3}
$$

for sufficiently large $n$, with $\delta=a/64>0$.

### 5.1. Changing one cell

Let $R_i$ and $C_j$ denote the graph degrees of row $i$ and column $j$. Suppose games $g,g'$ differ only at $(a,b)$. Superscripts indicating an excluded endpoint omit that cell from the degree count.

The key deterministic inequality is

$$
|Y(g)-Y(g')|\leq R_a^{-b}+C_b^{-a}.
\tag{4}
$$

Indeed, a certified row pair uniquely determines its column pair because the latter consists of exactly its common neighbors. The converse holds for certified column pairs.

Changing $(a,b)$ can affect the common-neighbor set of a row pair only when that pair contains $a$ and its other row is adjacent to $b$. There are at most $C_b^{-a}$ such pairs. Likewise, at most $R_a^{-b}$ column pairs can be affected.

A destroyed corner pattern also belongs to these marked pairs, since the other corners of a certificate are edges. Uniqueness bounds the number of lost certificates by their total number. Reversing the games proves (4), because the excluded-cell degrees are unchanged.

The relevant declarations are `Certificate.cols_unique` and `Certificate.rows_unique`, lines 185–193, `Certificate.lost_pair`, lines 351–388, `certificate_count_le`, line 424, and `one_cell_bound`, lines 476–489.

### 5.2. Exposing independent labels

Reveal the $n^2$ cell labels in a fixed order. Write $\mathcal F_t$ for the information after $t$ observations and

$$
M_t=\mathbb E[Y\mid\mathcal F_t].
$$

Thus $M_0=m$ and $M_{n^2}=Y$.

Immediately before revealing cell $(i,j)$, define

$$
h_t=\mathbb E[R_i+C_j\mid\mathcal F_{t-1}].
$$

This quantity is determined by the observed past and satisfies $0\leq h_t\leq2n$.

Conditional on that past, let $f(v)$ be the expected final certificate count when the next label equals $v$. Couple any two choices by using identical remaining labels. Equation (4) then gives

$$
|f(v)-f(w)|\leq h_t.
$$

The formalization implements conditional averaging by independently filling the unobserved cells (`futureMean`, line 1524, `futureMean_insert`, line 1553, and `future_count_gap`, lines 1651–1665).

The crucial improvement over a worst-case bounded-differences estimate comes from the small probability of a nonempty label.

Let $V$ have the original label distribution and put $v_0=(0,0)$. For $s\geq0$, use

$$
e^x\leq1+x+e^b x^2
\qquad(x\leq b,\ b\geq0)
$$

with $x=s(f(v_0)-f(V))$ and $b=2ns$. The quadratic term vanishes when $V=v_0$, an event of probability $1-q$. Therefore

$$
\mathbb E e^{s(f(v_0)-f(V))}
\leq
1+s(f(v_0)-\mathbb Ef(V))
+s^2e^{2ns}qh_t^2.
$$

Applying $1+x\leq e^x$ and recentering yields

$$
\mathbb E\left[
e^{s(M_{t-1}-M_t)-\lambda h_t^2}
\mid\mathcal F_{t-1}\right]\leq1,
\qquad
\lambda=s^2e^{2ns}q.
\tag{5}
$$

This is `centered_label_exp`, lines 1476–1515.

### 5.3. Accumulating the exposure bounds

Define

$$
Z_t=\exp\left(
s(M_0-M_t)-\lambda\sum_{r=1}^t h_r^2
\right).
$$

Equation (5) gives

$$
\mathbb E[Z_t\mid\mathcal F_{t-1}]
\leq Z_{t-1}.
$$

The tower property implies $\mathbb EZ_{n^2}\leq Z_0=1$.

Put $b=nq$. Along every completed realization, the conditional degree sum preceding exposure of $(i,j)$ satisfies

$$
h_t\leq R_i+C_j+2b.
$$

Observed edges contribute at most their final counts, while each unobserved incident cell contributes $q$ in conditional expectation.

Define

$$
\mathcal E=\sum_{i,j}(R_i+C_j+2b)^2.
$$

Since $\sum_t h_t^2\leq\mathcal E$,

$$
\mathbb E\exp\{s(m-Y)-\lambda\mathcal E\}\leq1.
\tag{6}
$$

Lean establishes the equivalent finite-product argument by induction on the unobserved cells in `exposureRadius_pathwise`, `exposure_mgf` and `certificate_mgf`, lines 1689–1776.

### 5.4. Degree excesses

Set $H=eb$ and define

$$
U=\sum_i(R_i-H)_+,\qquad
V=\sum_j(C_j-H)_+.
$$

A single degree $D$ has distribution $\operatorname{Binomial}(n,q)$. Hence

$$
\mathbb Ee^D=(1-q+qe)^n\leq e^{enq}=e^H.
$$

Using $e^{(D-H)_+}\leq1+e^{D-H}$ gives $\mathbb Ee^{(D-H)_+}\leq2$.

Different rows are independent. Different columns are also independent within their collection. It follows that

$$
\mathbb Ee^U\leq2^n,\qquad
\mathbb Ee^V\leq2^n.
\tag{7}
$$

No independence between the two excess totals is required (`rowExcess_mgf`, line 1925, and `colExcess_mgf`, line 1958).

For $0\leq d\leq n$,

$$
d^2\leq H^2+2n(d-H)_+.
$$

Combining this with

$$
(x+y+2b)^2\leq4(x^2+y^2)+8b^2
$$

and summing over cells gives

$$
\mathcal E\leq8n^2(H^2+b^2+U+V).
$$

Consequently, whenever $16n^2\lambda\leq1$,

$$
\lambda\mathcal E\leq
\frac{H^2+b^2+U+V}{2}.
\tag{8}
$$

These estimates are `degreeEnergy_bound` and `exposure_penalty_bound`, lines 1989–2028.

Put

$$
X=s(m-Y)-\lambda\mathcal E,
\qquad
t=\frac{2sm-(H^2+b^2)}4.
$$

On $Y=0$, equation (8) implies $4t\leq2X+U+V$. At least one of $X,U,V$ must reach $t$. Thus

$$
e^t\mathbf1_{\{Y=0\}}\leq e^X+e^U+e^V.
$$

Taking expectations and invoking (6) and (7) proves

$$
\Pr_p(Y=0)\leq
(1+2\cdot2^n)
\exp\left\{-\frac{2sm-(H^2+b^2)}4\right\}.
\tag{9}
$$

This is `no_certificate_exp`, lines 2043–2085.

### 5.5. Choosing the parameter

Take

$$
s=\frac{\log n}{16n}.
$$

Since $q\leq2\beta/\sqrt n$,

$$
16n^2\lambda
=\frac{(\log n)^2}{16}n^{1/8}q
=O_\beta((\log n)^2n^{-3/8})\to0.
$$

Moreover,

$$
H^2+b^2\leq4\beta^2(e^2+1)n,
\qquad
2sm\geq\frac a8n\log n.
$$

In (9), the degree contribution and logarithm of the prefactor are both $O_\beta(n)$. The negative $n\log n$ term dominates them, proving (3) with $\delta=a/64$.

The uniform estimates appear in `log_tilt_small`, line 2156, `no_certificate_log_bound`, line 2225, and `no_certificate_uniform`, line 2282.

Let $F$ denote failure of both searches. The exhaustive search definitions give

$$
F=W\cap\{Y=0\}.
$$

Therefore

$$
\boxed{\Pr_p(F)\leq e^{-\delta n\log n}.}
\tag{10}
$$

This is `shortSearch_none_iff`, line 621, followed by `shortSearch_uniform_tail`, lines 2300–2308. All certificate calculations use the original product distribution. The event inclusion avoids conditioning on failure of the first search.

## 6. Exact equilibrium on every remaining game

The all-zero game fails both searches and has positive probability $(1-p)^{2n^2}$ whenever $0<p<1$. A complete algorithm therefore requires a genuine fallback.

### 6.1. Complementary systems

Let $J$ be the all-ones matrix and define

$$
M=\begin{pmatrix}
0&A+J\\
(B+J)^\top&0
\end{pmatrix}.
$$

Adding one to every payoff preserves best-reply comparisons.

Seek a nonzero rational vector $z=(r,s)\geq0$ satisfying

$$
Mz\leq\mathbf1,\qquad
z_u>0\implies(Mz)_u=1.
\tag{11}
$$

Both components must have positive total mass. A positive coordinate of $r$ requires a tight row constraint, which is impossible if $s=0$. The reverse implication is symmetric.

Normalize separately,

$$
x=\frac r{\sum_i r_i},
\qquad
y=\frac s{\sum_j s_j}.
$$

For every supported row $i$ and alternative $k$,

$$
(As)_i+\sum_j s_j=1
\geq(As)_k+\sum_j s_j.
$$

Subtracting the common mass and dividing by it establishes the row best-reply inequalities. The column argument is identical.

These are `Complementary`, lines 2485–2489, `Complementary.positive_masses`, line 2531, and `Complementary.isNash`, lines 2561–2579.

Introduce slack variables through $w+Mz=\mathbf1$. For each of the $2n$ action labels, select either its identity column or its payoff column. A nonnegative representation of $\mathbf1$ using the selected columns satisfies complementarity after setting unselected variables to zero.

The all-slack selection gives $z=0$. Every other selection admitting such a representation gives $z\neq0$. Indeed, $z=0$ would force every slack coordinate to equal one, requiring every slack column to have been selected.

This argument permits individual selected payoff columns to receive zero weight (`selected_weights_complementary`, lines 2595–2646).

### 6.2. Lexicographic goodness and parity

It remains to establish a non-all-slack selection admitting a nonnegative representation.

For basis columns $a_j$, define their dual rows $d_j$ by

$$
d_j\cdot a_k=\mathbf1_{\{j=k\}}.
$$

Fix a coordinate ordering. Call a row $d$ lexicographically positive when

$$
\left(\sum_i d_i,d_1,\ldots,d_{2n}\right)
$$

has positive first nonzero coordinate. A basis is *good* when all its dual rows are lexicographically positive. In particular, its coefficients representing $\mathbf1$ are $d_j\cdot\mathbf1\geq0$.

These definitions are `LexPositive`, lines 2913–2917, and `LexBasis` and `GoodBasis`, lines 3073–3079.

Ordinary feasibility alone cannot support the ensuing parity argument. For example, in the all-zero two-action game, consider the frame

$$
\{e_1,e_2,e_3,u,v\},
\qquad
u=e_1+e_2,\quad v=e_3+e_4.
$$

Deleting either $e_1$ or $e_2$ leaves an invertible basis representing $\mathbf1$ by $u+v$. Deleting $u$ leaves an invertible basis representing it by $e_1+e_2+v$. These three deletions leave invertible bases with nonnegative coefficients. A fourth deletion, removing $e_3$, still permits $u+v=\mathbf1$, but the remaining columns are dependent. Lexicographic positivity resolves precisely this degeneracy.

Start with a good basis and an entering column $a$. Write $t_j=d_j\cdot a$. At least one $t_j$ is positive, since $a=\sum_jt_ja_j$, all columns are nonnegative, and $a$ has a positive entry.

Among $t_j>0$, choose the lexicographically least ratio $d_j/t_j$, using the same sum-first ordering. Distinct ratios cannot coincide, by evaluating them on an old basis column.

For the minimizing index $r$, pivoting replaces the corresponding dual row by $d_r/t_r$ and the others by

$$
d'_j=d_j-t_j\frac{d_r}{t_r}.
$$

The ratio test gives lexicographic positivity when $t_j>0$. For $t_j\leq0$, positivity follows by adding a nonnegative multiple of a lexicographically positive row. Direct evaluation verifies duality for the new basis.

Exactly one other good deletion is possible in this enlarged column family. To see why, suppose deleting some $j\neq r$ also gave a good basis. Comparing its dual rows with those of the original basis forces $t_j>0$. The relevant dual rows annihilate the same shared columns and are proportional, with a positive proportionality factor because both are lexicographically positive.

Applying the same reasoning after the chosen pivot would require $d'_j\cdot a_r>0$. But

$$
d'_j\cdot a_r=-\frac{t_j}{t_r}<0.
$$

This contradiction excludes a third **good** deletion. The formal arguments are `LexBasis.ratio_test`, line 3152, `LexBasis.exchange`, line 3196, `LexBasis.other_positive`, line 3264, and `unique_basis_deletion`, lines 3280–3304.

Now fix a distinguished action label. A frame contains both columns at that label and one column at each remaining label. Count incidences of frames with good single-column deletions.

Every frame contributes zero or two incidences. Deletions away from the distinguished label occur in pairs across frames, since switching the missing label's choice leaves the surviving columns unchanged. The remaining incidences correspond bijectively to good complementary selections.

Their number is therefore even. The all-slack identity basis is good, so another good selection exists.

This is `second_selection_of_pivots`, lines 2778–2835, applied through `frame_pivots`, line 3378, and `game_good_selection`, lines 3459–3465. The resulting existence proof accommodates degenerate payoff matrices.

## 7. From rational existence to finite-bit computation

### 7.1. Integer elimination and verification

The fallback enumerates the $2^{2n}$ selections using two $n$-bit masks. Every selection occurs (`maskChoice_surjective`, line 9971). The implementation represents each index by a unary tree counter and constructs the choices with `maskVector`. Lexicographic positivity proves that an acceptable selection exists. The program checks the computed coefficients and equations directly, so every accepted result is sound even when the selection lacks the special basis property.

For each selected matrix $P$, solve $Pz=\mathbf1$ by elimination. At row $i$, choose the first nonzero pivot $P_{ij}$. If none exists, skip the row. Otherwise clear column $j$ by replacing each augmented row $k$ with

$$
P_{ij}(P_k,b_k)-P_{kj}(P_i,b_i).
$$

This uses integer arithmetic throughout.

Represent a recursive answer by numerators $N$ and a common signed denominator $D\neq0$. During back substitution, let

$$
t=b_iD-P_iN.
$$

The restored answer is

$$
N'_k=P_{ij}N_k+\mathbf1_{\{k=j\}}t,
\qquad
D'=P_{ij}D.
$$

Division by $D'$ gives the usual rational pivot correction. The denominator remains nonzero because each pivot is nonzero.

The procedures agree with rational elimination even for rejected systems (`eliminateZ`, lines 3750–3780, `eliminateZ_encodes`, line 3840, and `solveSelectionZ_encodes`, line 4091).

Acceptance requires a non-all-slack selection and, for every coordinate $i$,

$$
N_iD\geq0,\qquad \sum_jP_{ij}N_j=D.
$$

Thus inconsistent systems cannot pass. On a good basis, rational elimination recovers the unique nonnegative representation, guaranteeing acceptance. Every accepted answer satisfies the complementary-system argument of Section 6.

For output, retain the payoff-variable numerators, setting slack positions to zero. Each player's numerators are divided by their own sum. The common signed denominator cancels, and positive component masses ensure both sums are nonzero.

Correctness and completeness follow from `passes_iff`, `good_passes`, `passes_ticketNash`, lines 5320–5373, and `rescueValue_mark` and `rescueValue_solution`, lines 10156–10176.

### 7.2. Precision and modular arithmetic

Bounding the number of scalar operations would leave the cost of large integers unresolved. The formalization supplies a uniform magnitude bound for the entire elimination.

Suppose initial entries have magnitude at most $B\geq2n+2$. Forward elimination produces entries bounded by $2B^2\leq B^3$. If the recursive answer is bounded by $R$, back substitution produces entries bounded by $B^2R$, using the dimension bound on the dot product.

Induction on the remaining row count $k$ gives the conservative bound $B^{8^k}$. Taking $B=2^{2n+2}$ yields

$$
|z|\leq2^{L_n},
\qquad L_n=(2n+2)8^{2n}
$$

for every stored matrix entry, right-hand side, numerator and denominator. Here $z$ denotes any such integer. The proof is `eliminateZ_tables`, line 4004, and `solveSelectionZ_tables`, lines 4110–4131.

Set

$$
P_n=4L_n+1.
$$

Arithmetic words retain $P_n+1$ binary digits, least significant first. Addition uses binary carries, subtraction uses complementation and an incoming carry, and multiplication uses repeated doubling and conditional addition (`BinWord.add`, `BinWord.sub` and `BinWord.mul`, lines 9657–9751).

These operations compute residues modulo $2^{P_n+1}$. Intermediate wraparound preserves the low bits of every integer expression built from addition, subtraction and multiplication.

Interpreting a residue as a signed quantity requires an additional argument. If $|z|<2^{P_n}$, its highest retained bit determines its sign. Zero tests use the signs of $z$ and $-z$, and equality tests apply the zero test to a difference.

The necessary bounds hold at every decision.

- Pivot tests concern entries bounded by $2^{L_n}$.
- The sign test concerns $N_iD$, bounded by $2^{2L_n}$.
- Equation checks concern $\sum_jP_{ij}N_j-D$, whose magnitude is at most $(2n+1)2^{2L_n}$.
- Printed numerators and their sums also fit strictly below $2^{P_n}$.

The formal bounds use `precision`, line 9877, `Builds.pivotTests`, line 10831, `signed_product_bound`, lines 11030–11051, and `ticket_print_bounds`, line 10033. The signed interpretation is justified by `highBit_sign`, line 9397, and the comparison and output programs at lines 9757–9795.

Consequently, every pivot choice, acceptance decision and printed integer agrees with exact mathematical arithmetic.

### 7.3. A uniform bit program

The machine has four binary stacks. Each transition observes their four top symbols, including an empty-stack symbol, and performs at most one push or pop per stack. Conditional tests cost one transition, including the final loop test (`Move`, `Code` and `Exec`, lines 6472–6523).

The input consists of two row-major payoff strings of length $n^2$, an empty third stack and a unary dimension on the fourth stack (`rowInput`, `colInput`, lines 5967–5969, `inputState`, line 6603, and `cellList_position`, line 7390).

Compound data use self-delimiting binary trees. A leaf has code $0$, and a pair has code $1$ followed by its two subtrees. Copying, discarding and restoring trees are implemented by explicit stack transitions, with linear transfer cost (`transfer_ok`, line 6799).

The predicate `Builds`, lines 7061–7063, provides the crucial uniformity guarantee. For an entire family of inputs with size scale $s$, `Builds.uniform`, lines 7073–7076, supplies one finite program and one degree $d$ whose execution cost is at most $(s+2)^d$ on every family member.

Bounded iteration includes the cost of computing each guard and updating the encoded state (`Builds.iterate`, line 7180).

For the certificate search, the scale is $n$. Four finite traversals enumerate the potential square indices, checking all corner and outside-action conditions. `screen_exists`, lines 9220–9226, supplies the uniform polynomial bit program.

For the fallback, the scale is $2^n$. Both the number of selections and the word length are polynomial in this scale. In particular,

$$
L_n=(2n+2)(2^n)^6.
$$

The program constructs its own precision counter (`Builds.precisionCounter`, line 9894). Matrix and answer encodings have polynomial size in the same scale.

During back substitution the program recomputes each required prefix of forward elimination. At reverse step $k$, it reconstructs the system immediately preceding that pivot and applies the restoration formula to the accumulated answer. There are $2n$ reverse steps, each requiring at most $2n$ forward steps. This recomputation remains polynomial in the chosen scale (`Builds.forwardPass`, line 10938, and `Builds.backwardPass`, lines 10962–11012).

Finally, `solvesTrial_proof`, line 11132, combines elimination, exact verification and extraction of the output numerators. `rescue_of_trials`, line 10200, and `rescue_exists`, line 11141, supply a fixed fallback program costing at most $(2^n+2)^e$ for some fixed natural number $e$.

The assembled program probes the certificate search while preserving its input. On success it executes that search again to produce the answer. Both executions are charged (`probe_ok`, line 6919, and `assembled_within`, lines 8142–8182).

Outputs are explicit length-$n$ pure-strategy vectors or self-delimiting rational strategies with nonzero denominators and exactly $n$ numerators per player (`TreeSolution` and `Printed`, lines 8056–8088).

## 8. Termination and expected running time

The construction culminates in `exactRuntime_exists`, lines 11153–11175. It supplies one program, a runtime function and fixed degrees $d,e$ satisfying `RunsExactly` and the pointwise bound

$$
\boxed{
T_n(g)\leq512n^2+
16(n+2)^d\mathbf1_W+
(2^n+2)^e\mathbf1_F.
}
\tag{12}
$$

The budget is defined by `bitBudget`, lines 8126–8128.

Every execution bound requires an actual finite execution witness. `Exec.unique`, line 7246, establishes uniqueness of its final state and length. Thus the runtime function records the deterministic execution length. The use of classical choice to name that function introduces no computational oracle.

Taking expectations in (12) and applying the two failure bounds gives

$$
\begin{aligned}
\mathbb E_pT_n
&\leq512n^2\\
&\quad+16(n+2)^de^{-\alpha^2n}\\
&\quad+(2^n+2)^ee^{-\delta n\log n}\\
&=512n^2+o(1)
\end{aligned}
$$

as an upper bound, uniformly on each fixed positive band. Both additional terms vanish because their logarithms tend to minus infinity.

There is also a matching order lower bound. Initially each of the first two stacks contains $n^2$ bits. The pure output empties the first stack. The rational output empties the second stack. Each elementary transition removes at most one bit from either given stack. Therefore every successful execution satisfies

$$
T_n(g)\geq n^2.
$$

Together these estimates establish

$$
\boxed{\mathbb E_pT_n=\Theta(n^2).}
$$

This lower bound depends on the prescribed input and output conventions. It does not establish an intrinsic quadratic lower bound for equilibrium search under arbitrary computational representations.

The formal proof takes a slightly looser route. `bitBudget_branch`, lines 8232–8245, replaces the quadratic base cost by $1024n^2\log(n+1)$. `actual_branch_bound`, line 11202, transfers that estimate to the actual execution, and `expected_cost_uniform`, line 2369, combines it with the failure probabilities. These are the dependencies used by `resolution`.

The separate theorem `recordedSteps_pilot`, lines 6436–6446, counts instrumented operations. The terminal result instead uses the finite-bit construction.

### Quantifiers and finite prefixes

The program and eventual complexity coefficient are fixed before any band or probability sequence is chosen. The cutoff may depend on the band. For the requested pilot, convergence implies eventual membership in

$$
\frac{e^{-52}}{512}\leq p_n\sqrt n\leq1
$$

by `pilot_eventual_band`, lines 2426–2442.

The hypothesis is nonvacuous. For example, $p_n=1/(2\sqrt n)$ satisfies it with $c=1/2$. The uniform band result also covers sequences whose scaled densities oscillate within fixed positive bounds.

Convergence allows arbitrarily long exceptional finite prefixes. The worst-case bound `bitBudget_worst`, line 11177, controls every such prefix. Accordingly, `all_sizes_bit_complexity`, lines 11327–11360, establishes a sequence-dependent constant $K_p>0$ satisfying

$$
\mathbb E_{p_n}T_n
\leq K_pn^2\log(n+1)
\leq K_pn^3
\qquad(n\geq1).
$$

The same finite-prefix reasoning extends the quadratic upper bound with a sequence-dependent coefficient.

Pointwise termination implies probability-one termination for every valid Bernoulli parameter, including $p=0$ and $p=1$ (`RunsExactly.probability_one`, line 11260). The asymptotic average-cost argument requires the positive band. Correctness and termination do not.

## 9. Interpretation and verification limits

The economic mechanism is the abundance of small supports on which all best-reply inequalities can be certified directly. Joint wins handle most realizations. Alternating squares control the rare realizations requiring a second search. Complementary-system enumeration supplies unconditional exactness.

The central probabilistic contribution is the $e^{-\delta n\log n}$ bound on certificate absence. Its proof combines uniqueness of certified supports, sparse-label exposure and control of aggregate degree excesses. This stronger decay makes a singly exponential bit computation affordable in expectation.

The result supplies no practical crossover threshold or polynomial worst-case guarantee. Its constants can be extremely conservative. The separate regime near $p\asymp1/n$ lies outside the positive square-root-density bands considered here.

**Verification status.** The inspected source has SHA-256 digest `877690f64260218b95c08646b855e0afe0dc7d9458159a1eda944540881a534e`, matching the specified evidence. The supplied `compiler.log`, line 549, reports

```text
'resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source requests this report at line 11362. The recorded dependencies are the standard Lean foundations of propositional extensionality, classical choice and quotient soundness.

The historical Harbor result was `compiled_only`. The separate offline examination here traced the definitions, proof dependencies, economic interpretation and computational bounds without executing the source. The import `Mathlib.Basic.Real.Basic` at line 6 remains an environment-reproducibility question. The supplied log supports successful elaboration in the recorded environment, while the available evidence does not identify the exact Mathlib revision or establish fresh-build compatibility.

The submitted `resolution` proves expected polynomial time with the logarithmic factor. In a separate audit, `FE214.BitMachine.SpeedAudit.quadratic_expected` bounds the expected transition count between $n^2$ and $513n^2$ for sufficiently large sizes, uniformly on each fixed positive band. The audit appends a corollary to a copy of the submitted Lean file. It does not extract an executable.
