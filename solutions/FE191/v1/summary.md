# FE-191 · The value of commitment in the joint large-game limit

*Research question attributed to Emir Kamenica and Xiao Lin (2026), [Commitment and Randomization in Communication, p. 16](https://papers.xiao-lin.com/Commitment_and_Randomization_in_Communication.pdf#page=16).*

### Setting and result

A sender privately observes one of $n$ states and communicates with a receiver who chooses among $m$ actions. The prior $p$ has full support, and all entries of the sender and receiver payoff arrays $S,R$ are independently uniform on $[0,1]$. Preferences and the prior are common knowledge.

Under Bayesian persuasion, the sender commits to an information policy before observing the state. Under cheap talk, the sender chooses messages after observing it. Let $V_P$ and $V_{CT}$ denote the optimal persuasion payoff and the highest sender payoff attainable in a cheap-talk equilibrium, respectively.

**Theorem.** Commitment is strictly valuable with probability approaching one as both dimensions grow.

$$
\boxed{\lim_{\substack{n\to\infty\\m\to\infty}}
\inf_{p\in\Delta^\circ(I)}
\Pr(V_P>V_{CT})=1.}
$$

The convergence is uniform over full-support priors and imposes no restriction on relative growth rates. The key finite-game bound, valid for every integer $1\le r\le n$, is

$$
\boxed{\Pr(V_P=V_{CT})\le\frac{r^2}{m}+\frac{e^2}{r}.}
$$

### The crux of equality

Writing $x_{ai}$ for the joint probability of state $i$ and recommended action $a$, persuasion solves

$$
\begin{aligned}
\max_{x\ge0}\quad&\sum_{a,i}x_{ai}S_{ia}\\
\text{subject to}\quad&
\sum_a x_{ai}=p_i,\\
&\sum_i x_{ai}(R_{ia}-R_{ib})\ge0
\quad\forall a,b.
\end{aligned}
$$

Every cheap-talk outcome satisfies these constraints, so $V_P\ge V_{CT}$. Both maxima are attained. Cheap-talk messages can be compressed by their posterior and response supports, yielding a compact finite optimization problem.

Almost surely, the persuasion optimizer is unique because the objective has independent continuous coefficients conditional on receiver payoffs. Sender rankings and receiver rankings on every prior-weighted subset of states are also strict.

Suppose equality holds. Any mixed receiver response at an occupied message could be replaced by its sender-preferred pure best response while preserving persuasion optimality. Uniqueness rules out such mixing. Since every sender type can imitate every message, the equilibrium assigns each state its favorite action from the on-path menu $C$,

$$
g(i)=\arg\max_{a\in C}S_{ia}.
$$

Each action must be strictly receiver-optimal over its assigned group of states.

Now let $B_i=\arg\max_b R_{ib}$. Commitment permits transferring a small mass $d>0$ of state $i$ from $g(i)$ to $B_i$. Strict obedience survives at the original recommendation, while the added mass supports obedience at the destination. The payoff change is $d(S_{iB_i}-S_{i,g(i)})$. Optimality therefore requires

$$
S_{i,g(i)}\ge S_{iB_i}\qquad\forall i.
$$

### Counting the exceptional games

Test any $r$ states. Their receiver favorites are independent uniform actions, so the probability of a collision is at most $r^2/m$. Otherwise, a menu of size $k$ omits at least $(r-k)_+$ tested favorites.

Fix a menu and assignment. Conditional on the entire receiver table, the assigned action must maximize sender utility over $C\cup\{B_i\}$ in every state. Independence across sender rows bounds this probability by

$$
k^{-n}\left(\frac{k}{k+1}\right)^{(r-k)_+}.
$$

Receiver obedience contributes at most $m^{-k}$, since the $k$ disjoint groups have independent, uniformly distributed winning actions. Conditioning first avoids assuming independence between group winners and individual favorites. Summing over $k^n$ assignments cancels the factor $k^{-n}$.

Writing $q=k/(k+1)$, induction gives $(k+d)q^d\le k$ for every integer $d\ge0$. Hence $rq^{(r-k)_+}\le k\le2^k$. Summing over menus yields

$$
\begin{aligned}
\Pr(V_P=V_{CT})
&\le\frac{r^2}{m}
+\frac1r\sum_{k=1}^m\binom mk(2/m)^k\\
&\le\frac{r^2}{m}+\frac{e^2}{r}.
\end{aligned}
$$

### Joint limit and scope

Choose $r$ large enough that $e^2/r<\varepsilon/2$, then take $n\ge r$ and $m>2r^2/\varepsilon$. Equality has probability below $\varepsilon$, proving the theorem.

The prior must be fixed before payoffs are drawn, although individual state probabilities may be arbitrarily small. The result assumes unrestricted public communication and independent uniform payoffs. It establishes strict profitability of commitment without guaranteeing any minimum magnitude of the gain.