## Verdict
disproof

Four alternatives suffice for a counterexample, even when every nonempty menu has positive probability.

## Construction

Let \(X=\{a,b,c,d\}\), and let the menu distribution be uniform over all 15 nonempty subsets of \(X\). Thus
\[
\mu(A)=\frac1{15}\qquad(\varnothing\ne A\subseteq X).
\]

Consider the choice marginal
\[
\lambda(a)=\frac8{15},\qquad
\lambda(b)=\lambda(c)=\lambda(d)=\frac7{45}.
\]

A random preference rationalization draws a strict ranking independently of the menu and chooses its highest-ranked available alternative.

**Consistency.** Draw uniformly from the six strict rankings that put \(a\) first. Alternative \(a\) is chosen from precisely the eight menus containing it. The remaining seven menus generate equal choice probabilities for \(b,c,d\) by symmetry. This produces exactly the stated marginal.

## Impossibility of a common single-peaked axis

Under the uniform menu distribution, an alternative ranked \(r\)-th in a deterministic ranking is chosen with probability
\[
\frac{2^{4-r}}{15}.
\]

Indeed, the menu must contain that alternative, exclude every higher-ranked alternative, and may contain any subset of lower-ranked alternatives.

Consequently, the four ranks generate choice probabilities
\[
\frac8{15},\quad\frac4{15},\quad
\frac2{15},\quad\frac1{15},
\]
respectively.

Since \(\lambda(a)=8/15\) attains the maximum possible choice probability, **every ranking receiving positive probability must put \(a\) first.**

Now suppose some common linear axis rationalizes the data through single-peaked preferences.

In a strict single-peaked ranking with peak \(a\), the second-ranked alternative must be an immediate neighbor of \(a\) on the axis. Otherwise, an intervening alternative would be strictly preferred to it by single-peakedness.

Every position on a linear axis has at most two immediate neighbors. Hence there exists an alternative \(x\in\{b,c,d\}\) that is not adjacent to \(a\).

This alternative must rank third or fourth in every ranking receiving positive probability. Its marginal choice probability therefore satisfies
\[
\lambda(x)\leq\frac2{15}
=\frac6{45}
<\frac7{45}.
\]

This contradicts the specified choice marginal. The argument applies to every possible axis. \(\square\)

## Robustness

The counterexample does not depend on attaining a boundary point of the unrestricted rationalizable set.

For any two nonadjacent alternatives \(i,j\) on a common single-peaked axis, they cannot occupy the first two ranks together. Consequently,
\[
\lambda(i)+\lambda(j)
\leq\frac8{15}+\frac2{15}
=\frac23.
\]

But the constructed marginal satisfies, for every \(x\ne a\),
\[
\lambda(a)+\lambda(x)
=\frac{31}{45}>\frac23.
\]

All three inequalities remain violated under sufficiently small perturbations. In particular, mixing the constructed preference distribution with a sufficiently small positive weight on the uniform distribution over all 24 rankings yields a full-support unrestricted rationalization that still admits no common single-peaked axis.

Thus **allowing the axis to depend on the dataset does not restore universal rationalizability.**

## Attribution

The marginal stochastic choice framework is from Yaron Azrieli and John Rehbeck, *Marginal Stochastic Choice*, [DOI: 10.3982/TE6021](https://onlinelibrary.wiley.com/doi/full/10.3982/TE6021). The counterexample and proof above were derived independently in this offline attempt.