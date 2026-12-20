# FE-107 · Persuasion with diminishing returns

*Based on a question raised by Jia, Wang and Xu, [Persuasion by Parts, §5](https://arxiv.org/pdf/2611.02845#page=23).*

## Setting and result

A sender wants a receiver to accept a proposal whose consequences depend on finitely many independent sources of uncertainty $X_i\sim\mu_i$. The sender commits to an information policy before the state is realized. A joint policy can condition messages on the entire state. A product policy must generate each message independently using only its corresponding source,

$$
K(m\mid x)=\prod_i K_i(m_i\mid x_i).
$$

The receiver observes all messages and accepts when the posterior expected payoff difference $f(X)$ is nonnegative, or strictly positive under an alternative tie convention.

Suppose each source is linearly ordered and $f$ is increasing and submodular,

$$
f(x\wedge y)+f(x\vee y)\leq f(x)+f(y).
$$

Economically, improving one source contributes less when other sources are already favorable.

**Theorem.** If the joint persuasion supremum $J\geq q>0$, some product experiment with finite local message alphabets achieves acceptance probability at least

$$
\boxed{\frac{q^4}{2^{22}}.}
$$

The guarantee is independent of the number of sources, their distributions and the payoff function. It holds under either consistent tie convention.

## The crux

Joint persuasion can subsidize numerous modestly unfavorable states with rare, highly profitable states. Decentralized persuasion must identify profitable pooling opportunities from individual source realizations alone. The central insight is that diminishing returns force sufficiently valuable local opportunities to exist.

## Proof strategy and derivation

First consider finite sources. Every joint experiment induces an acceptance probability $g(x)\in[0,1]$ satisfying Bayesian obedience, $E[gf]\geq0$. Since $J\geq q$, choose such a certificate with $E[g]>q/2$, allowing for an unattained supremum.

Set

$$
t=q/4,\qquad \eta=t^2/128,\qquad U=E[f_+].
$$

If full revelation achieves $\eta^2$, we are done. Otherwise $\Pr(f>0)<\eta^2$. When $U=0$, obedience confines acceptance to zero-payoff states, so revelation suffices. For $U>0$, put $d=U/t$. Since

$$
dE[g]\leq U+d\Pr(f\geq-d),
$$

we obtain $\Pr(f\geq-d)>t$. Call these states ordinary.

The key technical step converts rare aggregate upside into identifiable local upside. Write $f_{i,y}(x)=f(x_{-i},y)$, and define

$$
T(v)=\Pr(f>v),\qquad
C(v)=\sum_i\Pr_{Y_i}\!\left(\Pr_X(f_{i,Y_i}>v)>\eta\right).
$$

Submodularity, positive association and second-moment estimates on random finite grids yield the dimension-independent recurrence

$$
t^2T(2v+d)\leq \frac{t^2}{4}T(v)+4C(v).
$$

Let $w_i(y)$ be the largest attainable payoff satisfying $\Pr(f_{i,y}\geq w_i(y))>\eta$. Integrating the recurrence over $v\geq d$, using $U=dt$ and the rarity of positive payoffs, gives

$$
\sum_iE[(w_i(X_i)-d)_+]\geq\frac{dt^3}{32}.
$$

Moreover, diminishing returns make the event that inserting $y$ generates a gain below $w_i(y)$ increasing. Positive association then implies that each $w_i(y)>d$ produces payoff at least $w_i(y)-d$ on ordinary states of probability exceeding $t-\eta$.

The sender independently pools favorable and ordinary realizations in relative posterior weights $1:(w_i(y)-d)/(2d)$. The resulting payoff numerator is proportional to at least $(w_i(y)-d)/2>0$. Normalizing aggregate pooling probability to $\delta=t^3/256$ and counting announcements with exactly one pooling message gives

$$
\Pr(\mathrm{accept})
\geq(t-\eta-\delta)\delta
\geq\eta^2
=\frac{q^4}{2^{22}}.
$$

## Scope and sharp limitations

Column elimination reduces each finite source’s alphabet to at most $|A_i|$ messages, so binary sources require only two. Finite lower approximations extend the guarantee to measurable chains with jointly measurable comparisons and integrable measurable payoffs, preserving the receiver’s original cutoff.

Two counterexamples delimit the result.

- **Incomparable bundles.** Two independent sources can have $J=1/2$ while product success is at most $2/\sqrt n$, even with bounded monotone submodular valuations and arbitrary measurable signals.
- **Universal two-message cap.** Independent ternary sources and an additional fair bit can have $J\geq1/2$ while product success is $O(1/n)$.

Thus both source ordering and adequate local communication matter. The theorem establishes existence without claiming computational efficiency or optimality of the quartic bound.
