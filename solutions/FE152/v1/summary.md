# FE-152 · Can fixed observation lists beat two signals per generation for everyone?

**No.** With fixed lists and $K$ positions, some position has upper cumulative learning rate at most $2-1/K$. Full observation attains this bound. This answers the fixed-list reading of [Dasaratha and He’s question](https://kevinhe.net/papers/aggregative.pdf#page=15). Changing the lists across generations permits a different result. A 298-position construction beats two at every position from the second generation onward when we divide cumulative effective signal counts by elapsed generations.

### Setting and problem

Each generation contains $K$ agents. The unknown state is $\theta\in\{-1,1\}$, with interior common prior $\pi$. Agents receive conditionally independent signals $s=\theta+\varepsilon$, where $\varepsilon\sim N(0,\sigma^2)$, and observe selected actions from the preceding generation. Quadratic loss makes reporting the posterior probability uniquely optimal.

An action $a$ communicates $r$ effective private signals when its net log odds satisfy

$$
\log\frac{a}{1-a}-\log\frac{\pi}{1-\pi}
\;\Big|\;\theta
\sim N\left(\frac{2\theta r}{\sigma^2},
\frac{4r}{\sigma^2}\right).
$$

Write $r_{g,i}$ for this count at generation $g$, position $i$. Full observation yields limiting cumulative rate $\beta_K=2-1/K$. Can selective observation improve upon two at every position?

### The crux

Different groups can preserve differently weighted versions of common evidence. Observing both versions later allows Bayesian agents to remove correlated noise and recover information unavailable from either group alone.

Represent private signals by orthonormal coordinates and let $u$ be the all-ones vector. Gaussian likelihood calculations identify the Bayesian statistic with the orthogonal projection of $u$ onto the span of available statistics. Its squared norm equals its effective count. Writing $P_g(A)$ for the information pooled from positions $A$, independence of fresh signals gives

$$
r_{g+1,i}=1+P_g(S_g(i)).
$$

This recursion accounts exactly for overlapping information.

### Construction and derivation

Divide the cohort into two teams of size $n$. At generations $g=1,2,4,8,\ldots$, every successor observes the entire cohort. Between these resets, first-team agents observe one teammate according to a permutation, while second-team agents observe their entire team.

Let $R=P_g(I)$ be the initial pool. After $j$ transitions, let $a$ be the first team's average coefficient vector and $p$ the second team's pooled vector, with $Q=\|p\|^2$. Their updates are

$$
a'=a+f,\qquad
p'=\frac{Q+1}{Q+1/n}(p+h),
$$

where $f,h$ are independent fresh team averages with squared norms $1/n$. Consequently,

$$
Q'=\frac{(Q+1)^2}{Q+1/n}.
$$

Starting from the common inherited statistic, induction gives

$$
R+(2-1/n)j\le Q\le R+2j,
\qquad \langle a,p\rangle^2\le RQ.
$$

The crucial step removes the component of $a$ parallel to $p$. For $w=a-\langle a,p\rangle p/Q$, the updates imply

$$
\|w\|^2\le\frac{2j}{n},\qquad
\langle u,w\rangle\ge\frac{j^2}{2(R+j)}.
$$

Since $w\perp p$, its information adds to $Q$. Setting $y=1+R/j$ yields

$$
\frac{P_{g+j}(I)}j
\ge y+1-\frac1n+\frac{n}{8y^2}.
$$

For $n=149$, the right side exceeds $6.0002$ uniformly, using $y+n/(8y^2)\ge3(n/32)^{1/3}$. At $j=g$, this renews the reset bound $P_g(I)\ge3.0001g$. Every successor inherits that pool, and subsequent observations add at least one signal each. Therefore

$$
\boxed{\frac{r_{g+j,i}}{g+j}
\ge\frac{3.0001g+j}{g+j}\ge2.00005}
\qquad(1\le j\le g).
$$

### Scope and limits

With 600 positions the guarantee rises to $2.25$. A three-cycle creates directed observation between resets. Symmetric matrices achieve identical bounds. Adding an unobserved listener produces asymmetry at every transition with 299 positions and preserves the lower asymptotic guarantee.

For any finite target there is a cohort-size threshold. Every cohort at least that large admits a time-varying schedule exceeding the target at all positions in lower cumulative rate using exactly two predecessors per agent. One predecessor imposes a ceiling of one.

The distinction between cumulative and incremental learning is essential. If all cumulative rates converge, some limit is at most $\beta_K$. Fixed and periodic schedules likewise cannot exceed that benchmark everywhere. For every fixed window length, the cohort minimum experiences arbitrarily late windows with average growth below $\beta_K+\varepsilon$, for every $\varepsilon>0$.

The gains arise through intermittent pooling over increasingly long intervals. All guarantees hold for every admissible prior, positive noise level and optimal profile, assuming exact observation of posterior reports.
