# Power universality of Blackwell experiments under arbitrary support constraints

*FE-216 · Finite-dimensional resolution of the question attributed to Frits Verhagen (2026), Conjecture 3.30.*

## Setting and problem

An information experiment is a nonnegative matrix $P$ whose entry $P_{xi}$ gives the probability of observing signal $x$ in state $i$ when columns are normalized. An experiment $P$ Blackwell-dominates $Q$, written $P\succeq Q$, if $Q=KP$ for a column-stochastic matrix $K$. A decision maker observing $P$ can therefore simulate $Q$ without knowing the state.

Let states and signal spaces be finite and nonempty. Write $S_i(P)=\{x:P_{xi}>0\}$. A constraint preorder $\preceq_\Xi$ requires $S_i(P)\subseteq S_j(P)$ whenever $i\preceq_\Xi j$. Every nonzero admissible experiment must also have a signal possible in every state.

A normalized admissible experiment $U$ is **power universal** if every admissible comparison satisfies
$$
A\succeq B
\quad\Longrightarrow\quad
\exists n\geq0:\ B\otimes U^{\otimes n}\succeq A.
$$
Thus finitely many conditionally independent observations of $U$ can compensate exactly for any admissible loss of information.

## The exact characterization

**Theorem.** For every compatible constraint preorder, $U$ is power universal if and only if
$$
\boxed{
\begin{aligned}
S_i(U)\subseteq S_j(U)&\iff i\preceq_\Xi j,\\
U_{\cdot i}=U_{\cdot j}&\implies i=j.
\end{aligned}}
$$

Every one-way inclusion must therefore be strict, states required to share supports must have distinct distributions, and unconstrained pairs must have incomparable supports.

The result holds for both normalized comparisons and the full semiring of admissible matrices with arbitrary column masses.

## Reduction and necessity

Universality is equivalent to the ability to simulate every normalized admissible target $A$ using some $U^{\otimes n}$. Necessity follows by taking $B$ to be the uninformative experiment. Conversely, dominance preserves column masses $m_i$. For nonzero $A$, simulate $\widehat A_{\cdot i}=A_{\cdot i}/m_i$ and ignore the signal from $B$. The resulting column is $m_i\widehat A_{\cdot i}=A_{\cdot i}$. The zero case is immediate.

Repetition and garbling preserve support inclusions and identical columns. If $i\npreceq_\Xi j$, an admissible binary target with first-signal probability
$$
p_k=\tfrac12\mathbf1_{\{i\preceq_\Xi k\}}
$$
violates inclusion from $i$ to $j$. Likewise, a full-support binary target assigning probabilities $1/2$ and $1/3$ to different states distinguishes identical columns. Universality therefore requires both conditions.

## The crux and constructive proof

Accurate statistical identification alone cannot establish exact simulation. Even rare classification errors can assign positive probability to forbidden outputs.

For a word $w$, let $L_i(w)=\prod_\ell U_{w_\ell i}$. For distinct states define
$$
p_{ij}(y)=
\begin{cases}
\sqrt{U_{yi}U_{yj}},&i\preceq_\Xi j,\\
U_{yi}\mathbf1_{\{U_{yj}>0\}},&i\npreceq_\Xi j.
\end{cases}
$$
Each $\rho_{ij}=\sum_y p_{ij}(y)<1$, by strict arithmetic-geometric mean inequality or a missing support point. Accept label $i$ when
$$
L_i(w)>\sum_{j\ne i}\prod_\ell p_{ij}(w_\ell),
$$
and reject if none qualifies. Acceptance is unique and implies $i\preceq_\Xi j$ whenever $L_j(w)>0$. Summing the failed acceptance inequality bounds classification errors, including rejections, by
$$
e_i\leq\sum_{j\ne i}\rho_{ij}^{\,n}.
$$

Choose finite $n$ making every error smaller than $1/4$ and every positive target entry. Assign each accepted label $i$ a response distribution $x_{\cdot i}$ supported on $S_i(A)$, and send rejections to a common target signal.

Let $F(x)$ denote the resulting experiment. Correct the responses through
$$
T(x)=A+x-F(x).
$$
Correct classifications cancel from the correction. Consequently, support compatibility preserves zeros, column sums remain one, and positive entries satisfy $T(x)_{zj}\geq A_{zj}-e_j>0$. Moreover,
$$
\|T(x)-T(y)\|_\infty
\leq2\max_j e_j\,\|x-y\|_\infty.
$$
This contraction has a feasible fixed point $x^*$, yielding $F(x^*)=A$.

**The simulation is exact at a finite sample size.** Only the construction of the garbling kernel involves a limit. The exponent may depend on the target, and the characterization assumes common support throughout the nonzero admissible domain.