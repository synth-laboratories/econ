# FE-094 · Revealed Preference with an Unknown Axis

## Abstract

Can every consistent pair of menu and choice marginals be rationalized by random preferences that are single-peaked on some common axis, chosen separately for each dataset? The answer is negative. Four alternatives suffice, even when every nonempty menu has positive probability. The impossibility persists under perturbations that give the unrestricted preference distribution full support.

## 1. Framework and question

The marginal stochastic choice framework follows Yaron Azrieli and John Rehbeck, [*Marginal Stochastic Choice*](https://onlinelibrary.wiley.com/doi/full/10.3982/TE6021). This manuscript reports an offline investigation of the additional restriction imposed by an unknown common axis.

Let $X$ be a finite set of alternatives, $\mathcal M=2^X\setminus\{\varnothing\}$ the menu space, and $\mathcal R$ the set of strict rankings of $X$. Represent each ranking $r$ by a bijection from $X$ to $\{0,\ldots,|X|-1\}$, with smaller positions preferred.

The observed data consist of a menu distribution $\mu$ and an unconditional choice distribution $\lambda$. A probability distribution $p$ over rankings **rationalizes** these marginals if

$$
\lambda(x)=
\sum_{r\in\mathcal R}p(r)
\sum_{A\in\mathcal M}\mu(A)
\mathbf 1\{x\in A,\ r(x)=\min_{y\in A}r(y)\}
$$

for every $x\in X$. Thus menus and rankings are drawn independently, and the decision maker chooses the best available alternative. The data are **consistent** if such a distribution exists.

An axis $L$ is a linear ordering of $X$. A ranking $r$ is single-peaked on $L$ if, whenever $x<_L y<_L z$,

$$
r(y)<r(x)\quad\text{or}\quad r(y)<r(z).
$$

This no-valley condition characterizes strict single-peakedness. On either side of the best alternative, preference declines with distance along the axis.

The question is whether consistency implies the existence of an axis $L$ and a rationalizing distribution $p$ such that every ranking with $p(r)>0$ is single-peaked on $L$. The axis may depend on the observed marginals.

## 2. Theorem

**Theorem.** Let $X=\{a,b,c,d\}$ and assign probability $1/15$ to each nonempty menu. The choice marginal

$$
\lambda(a)=\frac8{15},
\qquad
\lambda(b)=\lambda(c)=\lambda(d)=\frac7{45}
$$

is consistent but admits no common-axis single-peaked rationalization.

Moreover, let $u$ denote the uniform choice distribution. For every $0<\varepsilon<2/17$, the marginal

$$
\lambda_\varepsilon=(1-\varepsilon)\lambda+\varepsilon u
$$

admits a full-support unrestricted ranking rationalization and admits no common-axis single-peaked rationalization.

## 3. Proof

**Deterministic choice probabilities.** Fix a ranking $r$. An alternative occupying position $i$ is chosen exactly when the menu contains it, excludes all higher-ranked alternatives, and contains any subset of the $3-i$ lower-ranked alternatives. Its choice probability is therefore

$$
s(i)=\frac{2^{3-i}}{15}.
$$

The four positions yield probabilities $8/15$, $4/15$, $2/15$, and $1/15$. Consequently, any ranking distribution $p$ induces

$$
\lambda_p(x)=\sum_r p(r)s(r(x)).
$$

**Unrestricted consistency.** Let $p_0$ assign probability $1/6$ to each of the six rankings placing $a$ first and zero otherwise. Then $a$ is chosen with probability $8/15$. Permutation symmetry among $b,c,d$ divides the remaining probability equally, giving

$$
\frac{1-8/15}{3}=\frac7{45}.
$$

Thus $p_0$ rationalizes $\lambda$.

**A necessary common-axis inequality.** Suppose distinct alternatives $i,k$ are nonadjacent on an axis $L$. Choose an alternative $j$ strictly between them. Single-peakedness requires $j$ to outrank at least one endpoint. Hence $i$ and $k$ cannot jointly occupy the two best positions.

Their combined deterministic choice probability is consequently at most

$$
s(0)+s(2)=\frac{10}{15}=\frac23.
$$

Averaging over any ranking distribution supported on preferences single-peaked on $L$ preserves this inequality. Thus every nonadjacent pair satisfies

$$
\lambda_p(i)+\lambda_p(k)\leq\frac23.
$$

Every linear axis on four alternatives leaves at least one alternative $x\ne a$ nonadjacent to $a$, since $a$ has at most two immediate neighbors. Yet for every such $x$,

$$
\lambda(a)+\lambda(x)=\frac{31}{45}>\frac23.
$$

This excludes every candidate axis and every associated rationalizing distribution.

**Full-support perturbations.** Let $q$ be uniform over all 24 rankings and define

$$
p_\varepsilon=(1-\varepsilon)p_0+\varepsilon q.
$$

For $0<\varepsilon<2/17$, this probability distribution assigns each ranking at least $\varepsilon/24$. By symmetry, $q$ induces $u(x)=1/4$. Linearity of the marginal choice formula therefore establishes that $p_\varepsilon$ rationalizes $\lambda_\varepsilon$.

For every $x\ne a$,

$$
\begin{aligned}
\lambda_\varepsilon(a)+\lambda_\varepsilon(x)
&=(1-\varepsilon)\frac{31}{45}+\frac{\varepsilon}{2}\\
&=\frac23+\frac{2-17\varepsilon}{90}\\
&>\frac23.
\end{aligned}
$$

The same nonadjacency argument excludes every common axis. $\square$

## 4. Lean witness and economic interpretation

The Lean theorem `resolution` uses `Fin 4` to represent $a,b,c,d$ by $0,1,2,3$. Both rankings and axes are permutations assigning positions to alternatives. `Chooses` implements strict preference maximization over nonempty menus, while `choiceMarginal` integrates this decision rule against the product of the ranking and menu distributions.

The formal proof establishes the deterministic probability formula through a bijection between menus choosing $x$ and subsets of ranking positions whose minimum is $r(x)$. This counting argument connects the finite combinatorial witness directly to observable economic choice probabilities.

`topLaw` implements $p_0$. The theorem establishes its rationalization, consistency, and full menu support. `CommonAxisRationalizable` existentially quantifies over both an axis and a ranking distribution, imposing single-peakedness on every positively weighted ranking. Its negation therefore rules out alternative rationalizations as well as alternative axes.

The discovery argument for the original example uses the maximal marginal $\lambda(a)=8/15$ to force $a$ into first place almost surely. The checked proof uses the stronger nonadjacent-pair inequality for both the original and perturbed witnesses. It explicitly supplies $\delta=2/17$ for the perturbation statement.

## 5. Limitations

The result concerns strict rankings, independent menu and preference draws, and a shared linear axis. It establishes that four alternatives suffice for failure of universal rationalizability. It provides neither a minimality result nor a general characterization of common-axis rationalizable marginals. The perturbation bound is sufficient, with no claim of sharpness.