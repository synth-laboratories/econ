# FE-264 · Greedy persuasion with an initially uninformed sender

*Motivated by Arieli, Babichenko, Shaiderman and Shi, [Persuading while Learning](https://arxiv.org/pdf/2407.13964) (2024).*

## Setting and result

A sender privately learns about an uncertain state while trying to persuade a receiver to adopt as early as possible. Her posterior $X_t$ follows a symmetric random walk on the uniform grid $\{0,1/m,\ldots,1\}$, with absorbing endpoints and a deterministic, commonly known initial belief.

The sender commits to a randomized stopping time $\tau$, possibly conditioning on her entire belief history. The receiver observes only the timing of the recommendation. Adoption requires

$$
\mathbb E[X_t\mid\tau=t]\geq\ell,
$$

and the sender maximizes $V(\tau)=\sum_{t\leq T}\delta^t\Pr(\tau=t)$. Never recommending yields zero.

A greedy policy maximizes feasible adoption at each date, selecting higher beliefs first and treating equal beliefs uniformly.

**Theorem.** For every integer $m\geq3$, every $0<\delta<1$, and every finite or infinite horizon containing date 3, set

$$
X_1=\frac2m,\qquad \ell=\frac{2+\delta/4}{m}.
$$

A greedy policy exists. A feasible policy recommending only at dates 2 and 3 is globally optimal among all randomized stopping policies and strictly outperforms every greedy policy.

## Why greed fails

Measure beliefs in grid units $I_t=mX_t$, and write $L=m\ell=2+a$, where $a=\delta/4$.

Date-1 persuasion is impossible. At date 2, equal masses arrive at indices 1 and 3. Greedy persuasion recommends every history at 3 and a fraction $(1-a)/(1+a)$ at 1. Its recommendation mass is

$$
p_G=\frac1{1+a}.
$$

Only index-1 histories survive. Their next indices are 0 and 2, both below threshold, making date-3 persuasion impossible.

Greedy existence follows by repeating this rule on even dates and remaining silent on odd dates. Surviving index-2 histories regenerate equal masses at 1 and 3, while zeros remain absorbed.

The crucial insight is that retaining favorable histories allows the sender to persuade recovering histories tomorrow.

## Two constraints determine the optimum

Let $p=\Pr(\tau=2)$ and $q=\Pr(\tau=3)$. Since $I_t$ is a nonnegative martingale, summing the expected index removed by recommendations through any finite date gives

$$
(2+a)\sum_t\Pr(\tau=t)\leq2.
$$

Taking limits yields the aggregate adoption bound $B=2/(2+a)$.

Now let $v$ denote the conditional stopping probability at index 3 on date 2. Obedience implies $(1+a)p\leq v$. At date 3, lower-branch descendants contribute no positive excess above index 2. Each surviving upper-branch history contributes at most one unit of expected positive excess, whether index 3 is absorbing or moves to 2 and 4. Hence $aq\leq(1-v)/2$.

Combining these restrictions gives

$$
p+q\leq B,\qquad (1+a)p+2aq\leq1.
$$

Their intersection determines the candidate optimum,

$$
q^*=\frac{a}{(1-a)(2+a)},\qquad
p^*=1-(2-a)q^*.
$$

Implement it by retaining unconditional masses $2(1-a)q^*$ at index 1 and $aq^*$ at index 3 on date 2. Recommend every surviving positive-index history on date 3. Half the retained lower branch recovers to 2, producing total recommendation mass $q^*$. Both recommendation events have conditional mean exactly $2+a$.

## Global optimality and scope

Even granting every remaining adoption the date-4 discount weight, any feasible policy satisfies

$$
V\leq\delta^4B+\delta^2(1-\delta)
[(1+\delta)p+\delta q].
$$

The bracketed objective is a positive combination of the two constraints because

$$
(1+\delta,\delta)=
\frac{(1+a,2a)}{1-a}
+\frac{\delta-(2+\delta)a}{1-a}(1,1).
$$

Both coefficients are positive whenever $0<a<\delta/(2+\delta)$, including $a=\delta/4$. The constructed policy attains both bounds and therefore earns the globally optimal payoff $\delta^2p^*+\delta^3q^*$.

Every greedy policy leaves strictly positive unused capacity by date 3,

$$
B-p_G=\frac{a}{(2+a)(1+a)}>0,
$$

so even its best possible continuation earns strictly less.

The result covers every discount factor through a discount-dependent, off-grid threshold. It leaves grid-aligned thresholds unresolved and imposes obedience only upon recommendation. Its economic lesson is that favorable histories have intertemporal value. Preserving some today can accelerate overall adoption despite discounting.