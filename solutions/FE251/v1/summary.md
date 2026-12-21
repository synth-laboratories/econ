# FE-251 · Can nonlinear aggregation outperform linear extremization?

## Setting and result

A decision maker forecasts a square-integrable outcome $Y$ using the known prior mean $\mu=\mathbb E[Y]$ and the posterior means of $k$ informed experts. The joint distribution of signals and outcomes is unknown. The economic difficulty is informational redundancy. Averaging works well when experts share information but can substantially understate the implications of independent evidence.

Could a nonlinear aggregator exploit observed agreement, dispersion, or relative forecast magnitudes to improve its worst-case performance?

**Theorem.** For every $k\geq3$, under projective substitutes, the optimal uniform guarantee among all Borel-measurable aggregation rules is attained by a fixed linear extremization rule

$$
L_d=\mu+d(\bar x-\mu),
\qquad
\bar x=\frac1k\sum_{i=1}^k x_i.
$$

The coefficient may depend on $k$ but must remain fixed across information structures. More strongly, for every $k>0$, the two classes attain exactly the same sets of real performance rates.

## Information and performance

Let $N=\{1,\ldots,k\}$, let $\mathcal F_A$ denote coalition $A$'s pooled signal information, and write $Y_A=\mathbb E[Y\mid\mathcal F_A]$. Expert $i$ reports $x_i=Y_{\{i\}}$.

Define the uncertainty of coalition $A$ about coalition $B$'s forecast by

$$
D(A,B)=\mathbb E[(Y_B-\mathbb E[Y_B\mid\mathcal F_A])^2].
$$

Projective substitutes requires, for every $A,B\subseteq N$ and expert $i$,

$$
D(A,B)\geq D(A\cup\{i\},B\cup\{i\}).
$$

Under quadratic loss, an estimate's value is

$$
v(X)=\mathbb E[(Y-\mu)^2]-\mathbb E[(Y-X)^2].
$$

A rule guarantees $r$ if it produces square-integrable estimates and satisfies $v(X)\geq rV$ under every admissible law, where $V=v(Y_N)$ measures the value of pooling all underlying signals. This formulation includes $V=0$.

## Proof strategy and crux

Set $Z=\bar x-\mu$, $p=\mathbb E[(Y-\mu)Z]$, and $b=\mathbb E[Z^2]$. Expanding squared loss gives

$$
v(L_d)=2dp-d^2b.
$$

For a moment triple $m=(V,p,b)$, define the surplus $s_m(r,d)=2dp-d^2b-rV$.

The crux is that mixing information structures directly may reveal their identities through the reports, allowing nonlinear adaptation. The proof instead combines their **conditional-expectation geometry**.

Represent centered outcomes, coalition forecasts, and forecasts of other coalitions’ forecasts as vectors in $L^2$. Weighted orthogonal direct sums preserve projection identities and substitute inequalities. Summing over expert permutations then makes regression on the average satisfy every individual regression equation.

The difficult step realizes this geometry through genuine individual signals. Draw a uniform point from a finite-dimensional unit ball and represent vectors by their inner products with that point. Encode coalition observations using shared masked entries and private random masks. Each coalition can recover its prescribed observations. Reflections reverse prediction residuals while compensating adjustments to missing masks preserve everything the coalition observes. This verifies all conditional expectations simultaneously.

A further reflection preserves every individual report while reversing the regression residual, establishing

$$
\mathbb E[Y\mid\mu,x_1,\ldots,x_k]=L_d.
$$

Thus linear prediction is optimal even among measurable rules on the constructed law. Consequently, any uniformly attainable rate satisfies, for every admissible pair $m,n$ and $u,v\geq0$,

$$
\exists d:\quad us_m(r,d)+vs_n(r,d)\geq0.
$$

## From pairwise tests to one optimal coefficient

Completing the square shows that each law with $b>0$ permits the coefficient interval

$$
I_m=\left[\frac{p-\sqrt{p^2-brV}}b,
\frac{p+\sqrt{p^2-brV}}b\right].
$$

Disjoint intervals would allow positive weights making the combined surplus attain a strictly negative maximum between them, contradicting the pairwise test. Pairwise intersection therefore yields a common coefficient by taking the supremum of lower endpoints. When $b=0$, $p=0$, so the constraint is coefficient-independent.

The optimal rate $R$ lies in $[0,1]$. The constructed-law inequalities persist at the supremum, so the same interval argument proves attainment.

**Scope.** The result permits unrestricted signal spaces and asymmetric measurable rules observing only the prior and ordered reports. It establishes equality and attainment without identifying a general closed-form optimum. For three experts, the proof additionally yields $R\leq3/4$, an upper bound. The exact three-expert optimum is left open by this argument.
