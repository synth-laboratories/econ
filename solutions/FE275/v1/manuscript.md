## Verdict

`disproof`

The answer to FE-275 is **no**. For every memory length $n \ge 3$ and every admissible parameter tuple $(b, c, \varepsilon)$ with $b > c > 0$, $0 < \varepsilon < 1/2$, and $c/b < 1 - 2\varepsilon$ (the exact regime in which any reactive-$n$ partner exists at $\varepsilon$), there exist valid reactive-$n$ partners at $\varepsilon$ that do **not** belong to the candidate affine family.

The obstruction is the existence of **nonlinear discrete-time coboundaries** $f(d_1, \dots, d_{n-1}) - f(d_2, \dots, d_n)$, which vanish identically in expectation under every stationary action process (so they preserve payoff equalization against arbitrary memory-$n$ deviations using both players' histories) and vanish at the all-cooperation and all-defection histories $(1, \dots, 1)$ and $(0, \dots, 0)$, yet introduce genuine nonlinear interactions in the probability rule whenever $n \ge 3$.

Specifically, at $n = 3$, $b = 4$, $c = 1$, $\varepsilon = 1/4$, the reactive-$3$ rule
$$p(d_1, d_2, d_3) = \frac{1}{2} + \frac{1}{4}\bigl(d_1 + d_3 + d_1 d_2 - d_2 d_3\bigr) \in \left\{\frac{1}{2}, \frac{3}{4}, 1\right\}$$
satisfies:
1. $\pi_{1/4}(q, p) = 2 = \pi_{1/4}(p, p)$ for **every** nominal memory-$3$ strategy $q$ (including arbitrary deviations depending on both players' histories);
2. $\pi_u(p, p) = \frac{3}{1 + 2u}$ for every $u \in (0, 1/2)$, hence $\lim_{u \downarrow 0} \pi_u(p, p) = 3 = b - c$;
3. $p(1, 1, 0) - p(1, 0, 0) - p(0, 1, 0) + p(0, 0, 0) = \frac{1}{4} \ne 0$, whereas every rule in the candidate family is affine in $(d_1, d_2, d_3)$ and has cross-difference $0$.

More completely, we prove a **Complete Characterization Theorem** for all $n \ge 1$:
- A reactive-$n$ partner at $\varepsilon$ exists **if and only if** $\alpha := \frac{c}{b(1 - 2\varepsilon)} < 1$ (equivalently $c/b < 1 - 2\varepsilon$).
- Every reactive-$n$ partner at $\varepsilon$ is an equalizer of the exact coboundary form
  $$p(d_1, \dots, d_n) = 1 - \alpha(1 - d_1) + f(d_1, \dots, d_{n-1}) - f(d_2, \dots, d_n)$$
  for some $f : \{0, 1\}^{n-1} \to \mathbb{R}$ (constant for $n = 1$) such that $p(d) \in [0, 1]$ for all $d \in \{0, 1\}^n$.
- Consequently, the candidate family captures **all** reactive-$n$ partners when $n \in \{1, 2\}$ (where every $f : \{0, 1\}^{n-1} \to \mathbb{R}$ is affine), and is strictly smaller for **every** $n \ge 3$ whenever $\alpha < 1$ (being the $(n - 1)$-dimensional affine slice of a $(2^{n-1} - 1)$-dimensional convex polytope of partners).

---

## Statement

### Model and definitions

Fix an integer $n \ge 1$, real payoffs $b > c > 0$, and an error probability $\varepsilon \in (0, 1/2)$. Two players repeatedly and simultaneously choose actions in $\{C, D\}$, which we encode numerically by $\{1, 0\}$ ($1$ for $C$, $0$ for $D$). If Player 1 realizes $x \in \{0, 1\}$ and Player 2 realizes $y \in \{0, 1\}$, then Player 1's stage payoff is $b y - c x$ and Player 2's stage payoff is $b x - c y$. Each player's intended action is independently reversed with probability $u \in (0, 1/2)$ (in particular $u = \varepsilon$ at the evaluation error rate). Both players observe both realized actions.

Let $H_n := \{0, 1\}^n \times \{0, 1\}^n$ denote the set of $4^n$ histories of the last $n$ realized action pairs from a focal player's perspective: an element $h = (a, d) \in H_n$ records $a = (a_1, \dots, a_n)$ (the focal player's realized actions $1, \dots, n$ rounds ago) and $d = (d_1, \dots, d_n)$ (the opponent's realized actions $1, \dots, n$ rounds ago).

- A **nominal memory-$n$ strategy** is a map $q : H_n \to [0, 1]$, where $q(a, d)$ is the probability of intending $C$ given history $(a, d)$, implemented with independent private randomization.
- A **reactive-$n$ strategy** is a nominal memory-$n$ strategy $p : H_n \to [0, 1]$ that depends only on $d = (d_1, \dots, d_n)$; by abuse of notation we write $p : \{0, 1\}^n \to [0, 1]$.
- Under error rate $u \in (0, 1/2)$, a nominal probability $r \in [0, 1]$ yields an effective probability of realized $C$ equal to
  $$\tilde{r}_u := (1 - u) r + u(1 - r) = (1 - 2u) r + u \in [u, 1 - u].$$
  When Player 1 uses $q$ and Player 2 uses $p$ at error rate $u \in (0, 1/2)$, the $n$-round history pair $S_t = ((X_t, \dots, X_{t-n+1}), (Y_t, \dots, Y_{t-n+1})) \in H_n$ (with $X_t, Y_t \in \{0, 1\}$ denoting realized actions of Players 1 and 2 in round $t$) evolves as a finite Markov chain on $H_n$ with transition matrix $T_u(q, p)$: from state $(x, y) \in H_n$, Player 1 realizes $X' \sim \operatorname{Bern}(\tilde{q}_u(x, y))$ and independently Player 2 realizes $Y' \sim \operatorname{Bern}(\tilde{p}_u(y, x))$, transitioning to $((X', x_1, \dots, x_{n-1}), (Y', y_1, \dots, y_{n-1}))$.
- As proved in Lemma 1 below, for every $u \in (0, 1/2)$ the matrix $T_u(q, p)^n$ has every entry at least $u^{2n} > 0$, so $T_u(q, p)$ admits a **unique** stationary distribution $\mu_u(q, p)$ on $H_n$. The stationary expected stage payoff of Player 1 using $q$ against $p$ at error rate $u$ is
  $$\pi_u(q, p) := \mathbb{E}_{\mu_u(q, p)}[b Y_1 - c X_1] = b \mathbb{E}_{\mu_u(q, p)}[Y_1] - c \mathbb{E}_{\mu_u(q, p)}[X_1].$$
- A reactive-$n$ strategy $p$ is a **partner at $\varepsilon$** if, holding the nominal rule $p$ fixed:
  1. $\lim_{u \downarrow 0} \pi_u(p, p) = b - c$, and
  2. $\pi_\varepsilon(p, p) \ge \pi_\varepsilon(q, p)$ for every nominal memory-$n$ strategy $q : H_n \to [0, 1]$.

### Candidate family and target question

For $h = (a, d) \in H_n$, write $g_j := b a_j - c d_j$ for the opponent's stage payoff $j$ rounds ago. Then algebraically
$$a_j - \frac{g_j}{b} = a_j - \frac{b a_j - c d_j}{b} = \frac{c}{b} d_j \qquad (j = 1, \dots, n).$$
Setting
$$\alpha := \frac{c}{b(1 - 2\varepsilon)} > 0,$$
the candidate family $\mathcal{C}_{n, b, c, \varepsilon}$ consists of all valid probability rules $p : H_n \to [0, 1]$ for which there exist weights $\lambda_1, \dots, \lambda_n \ge 0$ with $\sum_{j=1}^n \lambda_j = 1$ such that, for every $h = (a, d) \in H_n$,
$$p(h) = \frac{\sum_{j=1}^n \lambda_j (a_j - g_j/b) + 1 - c/b - 2\varepsilon}{1 - 2\varepsilon} = 1 - \alpha + \alpha \sum_{j=1}^n \lambda_j d_j.$$
Notice that every member of $\mathcal{C}_{n, b, c, \varepsilon}$ is automatically reactive-$n$ and **affine** in $(d_1, \dots, d_n) \in \{0, 1\}^n$.

**Question (FE-275):** *For every admissible $n \ge 1$, $b > c > 0$, and $\varepsilon \in (0, 1/2)$, must every reactive-$n$ partner at $\varepsilon$ belong to $\mathcal{C}_{n, b, c, \varepsilon}$?*

**Answer:** **No.** We prove:
- **Theorem 1 (Disproof for all $n \ge 3$):** For every $n \ge 3$ and every admissible $(b, c, \varepsilon)$ with $c/b < 1 - 2\varepsilon$, there exist explicit reactive-$n$ partners at $\varepsilon$ outside $\mathcal{C}_{n, b, c, \varepsilon}$.
- **Theorem 2 (Complete Characterization for all $n \ge 1$):** A reactive-$n$ strategy $p$ is a partner at $\varepsilon$ if and only if $\alpha < 1$ and $p(d_1, \dots, d_n) = 1 - \alpha(1 - d_1) + f(d_1, \dots, d_{n-1}) - f(d_2, \dots, d_n)$ for some $f : \{0, 1\}^{n-1} \to \mathbb{R}$ (constant if $n = 1$) with $p(d) \in [0, 1]$ for all $d \in \{0, 1\}^n$. In particular, the claim of FE-275 holds for $n \in \{1, 2\}$ (and vacuously whenever $c/b \ge 1 - 2\varepsilon$) and fails for every $n \ge 3$ whenever $c/b < 1 - 2\varepsilon$.

---

## Argument

### Preliminaries: uniqueness and full support of stationary distributions

**Lemma 1 (Unique strictly positive stationary distribution).** *For every $n \ge 1$, $u \in (0, 1/2)$, and pair of nominal memory-$n$ strategies $(q, p)$, the transition matrix $T = T_u(q, p)$ on $H_n$ satisfies $T^n(s, s') \ge u^{2n} > 0$ for all $s, s' \in H_n$. Consequently, $T$ has a unique stationary distribution $\mu_u(q, p)$, and $\mu_u(q, p)(s) \ge u^{2n} > 0$ for every $s \in H_n$. Moreover, when $q = p$, $\mu_u(p, p)$ is invariant under swapping the two players, so $\mathbb{E}_{\mu_u(p, p)}[X_1] = \mathbb{E}_{\mu_u(p, p)}[Y_1]$ and $\pi_u(p, p) = (b - c)\mathbb{E}_{\mu_u(p, p)}[X_1]$.*

*Proof.* For every $(x, y) \in H_n$, both $\tilde{q}_u(x, y)$ and $\tilde{p}_u(y, x)$ lie in $[u, 1 - u]$, and since $u < 1/2$ we have $1 - u > u$, so every realized action pair $(x', y') \in \{0, 1\}^2$ occurs with probability at least $u^2$. Given any starting state $s \in H_n$ and any target state $s' = ((x'_1, \dots, x'_n), (y'_1, \dots, y'_n)) \in H_n$, realizing the $n$ action pairs $(x'_n, y'_n), (x'_{n-1}, y'_{n-1}), \dots, (x'_1, y'_1)$ in order transitions $s$ to $s'$ in $n$ steps with probability at least $(u^2)^n = u^{2n} > 0$.

For uniqueness (via elementary Doeblin $\ell_1$-contraction): let $\mu, \nu$ be any two probability distributions on $H_n$ with $\mu T = \mu$ and $\nu T = \nu$, and set $\delta := \mu - \nu$. Then $\delta = \delta T^n$ and $\sum_{s \in H_n} \delta(s) = 0$. Write $\delta_+(s) = \max(\delta(s), 0)$ and $\delta_-(s) = \max(-\delta(s), 0)$, so $\sum_s \delta_+(s) = \sum_s \delta_-(s) = \frac{1}{2}\|\delta\|_1$. Since $T^n(s, s') \ge u^{2n}$, setting $Q(s, s') := T^n(s, s') - u^{2n} \ge 0$ gives $\sum_{s'} Q(s, s') = 1 - 4^n u^{2n}$ and
$$(\delta T^n)(s') = \sum_s \delta(s) Q(s, s') + u^{2n} \sum_s \delta(s) = \sum_s \delta(s) Q(s, s').$$
Hence
$$\|\delta\|_1 = \|\delta T^n\|_1 \le \sum_s |\delta(s)| \sum_{s'} Q(s, s') = (1 - 4^n u^{2n}) \|\delta\|_1.$$
Since $4^n u^{2n} > 0$, this forces $\|\delta\|_1 = 0$, i.e., $\mu = \nu$. Existence follows from Brouwer's fixed-point theorem (or Perron–Frobenius) on the compact convex simplex $\Delta(H_n)$. For every $s' \in H_n$, $\mu(s') = \sum_s \mu(s) T^n(s, s') \ge u^{2n} \sum_s \mu(s) = u^{2n} > 0$.

Finally, let $\sigma : H_n \to H_n$ be the player-swap involution $\sigma(x, y) = (y, x)$. When $q = p$, $T_u(p, p)(\sigma(s), \sigma(s')) = T_u(p, p)(s, s')$, so $\mu_u(p, p) \circ \sigma$ is also stationary for $T_u(p, p)$. By uniqueness, $\mu_u(p, p) \circ \sigma = \mu_u(p, p)$, which implies $\mathbb{E}_{\mu_u(p, p)}[X_1] = \mathbb{E}_{\mu_u(p, p)}[Y_1]$ and $\pi_u(p, p) = (b - c)\mathbb{E}_{\mu_u(p, p)}[X_1]$. $\square$

---

### Proof of Theorem 1 (Disproof of FE-275 for all $n \ge 3$)

We first present the simplest concrete counterexample at $n = 3$, then prove the universal construction for every $n \ge 3$ and every admissible $(b, c, \varepsilon)$ with $c/b < 1 - 2\varepsilon$.

#### Concrete counterexample ($n = 3, b = 4, c = 1, \varepsilon = 1/4$)

Set $n = 3$, $b = 4$, $c = 1$, and $\varepsilon = 1/4$ (so $b > c > 0$, $0 < \varepsilon < 1/2$, $1 - 2\varepsilon = 1/2$, and $\alpha = \frac{c}{b(1 - 2\varepsilon)} = \frac{1}{2}$). Define the reactive-$3$ strategy $p : \{0, 1\}^3 \to [0, 1]$ by
$$p(d_1, d_2, d_3) := \frac{1}{2} + \frac{1}{4}\bigl(d_1 + d_3 + d_1 d_2 - d_2 d_3\bigr).$$

**Step 1 (Validity).** Evaluating $d_1 + d_3 + d_1 d_2 - d_2 d_3$ on all $8$ triples in $\{0, 1\}^3$ gives:

| $(d_1, d_2, d_3)$ | $(0,0,0)$ | $(0,0,1)$ | $(0,1,0)$ | $(0,1,1)$ | $(1,0,0)$ | $(1,0,1)$ | $(1,1,0)$ | $(1,1,1)$ |
| --- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $d_1 + d_3 + d_1 d_2 - d_2 d_3$ | $0$ | $1$ | $0$ | $0$ | $1$ | $2$ | $2$ | $2$ |
| $p(d_1, d_2, d_3)$ | $1/2$ | $3/4$ | $1/2$ | $1/2$ | $3/4$ | $1$ | $1$ | $1$ |

Thus $p(d) \in \{1/2, 3/4, 1\} \subset [0, 1]$ for every $d \in \{0, 1\}^3$, and $p$ depends only on the opponent's last $3$ actions, so $p$ is a valid reactive-$3$ strategy.

**Step 2 (No profitable memory-$3$ deviation at $\varepsilon = 1/4$).** At $\varepsilon = 1/4$, the effective cooperation probability of $p$ is
$$\tilde{p}_{1/4}(d_1, d_2, d_3) = \frac{1}{2} p(d_1, d_2, d_3) + \frac{1}{4} = \frac{1}{2} + \frac{1}{8}\bigl(d_1 + d_3 + d_1 d_2 - d_2 d_3\bigr).$$
Let $q : H_3 \to [0, 1]$ be **any** nominal memory-$3$ strategy (which may depend arbitrarily on both players' histories), and let $(X_t, Y_t)_{t \in \mathbb{Z}}$ be the stationary realized-action process under $\mu_{1/4}(q, p)$. Conditional on the history $\mathcal{F}_{t-1}$ up to round $t - 1$, Player 2 realizes $Y_t = 1$ with probability $\tilde{p}_{1/4}(X_{t-1}, X_{t-2}, X_{t-3})$. By the tower property and stationarity of $(X_t)_{t \in \mathbb{Z}}$:
$$\mathbb{E}[Y_t] = \frac{1}{2} + \frac{1}{8}\Bigl(\mathbb{E}[X_{t-1}] + \mathbb{E}[X_{t-3}] + \mathbb{E}[X_{t-1} X_{t-2}] - \mathbb{E}[X_{t-2} X_{t-3}]\Bigr) = \frac{1}{2} + \frac{1}{4}\mathbb{E}[X_t],$$
because $\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = \mathbb{E}[X_t]$ and $\mathbb{E}[X_{t-1} X_{t-2}] = \mathbb{E}[X_{t-2} X_{t-3}]$. Therefore,
$$\pi_{1/4}(q, p) = 4\mathbb{E}[Y_t] - \mathbb{E}[X_t] = 4\left(\frac{1}{2} + \frac{1}{4}\mathbb{E}[X_t]\right) - \mathbb{E}[X_t] = 2.$$
In particular, $\pi_{1/4}(p, p) = 2 = \pi_{1/4}(q, p)$ for every nominal memory-$3$ strategy $q$.

*(Alternative Bellman certificate, independent of process notation.)* Define the relative-value function $h : H_3 \to \mathbb{R}$ by
$$h(x, y) := x_1 + \frac{1}{2} x_2 + \frac{1}{2} x_3 - \frac{1}{2} x_2 x_3.$$
For any state $s = (x, y) \in H_3$ and any intended cooperation probability $q(s) \in [0, 1]$ with effective probability $\tilde{a} = \frac{1}{2} q(s) + \frac{1}{4}$, the expected one-step payoff is $r(s, q(s)) = 4\tilde{p}_{1/4}(x) - \tilde{a} = 2 + \frac{1}{2}(x_1 + x_3 + x_1 x_2 - x_2 x_3) - \tilde{a}$, and the expected next-state value is $\mathbb{E}[h(S') \mid s, q(s)] = \tilde{a} + \frac{1}{2} x_1 + \frac{1}{2} x_2 - \frac{1}{2} x_1 x_2$. Adding and subtracting $h(x, y)$ gives the exact pointwise identity
$$r(s, q(s)) + \sum_{s' \in H_3} T_{1/4}(q, p)(s, s') h(s') - h(s) = 2 \qquad \forall s \in H_3.$$
Multiplying by $\mu_{1/4}(q, p)(s)$ and summing over $s \in H_3$, the $h$-terms cancel by stationarity $\mu T = \mu$, yielding $\pi_{1/4}(q, p) = 2$.

**Step 3 (Vanishing-noise limit).** Fix any $u \in (0, 1/2)$, and let $(X_t, Y_t)_{t \in \mathbb{Z}}$ be the stationary process under $\mu_u(p, p)$. By Lemma 1, $s(u) := \mathbb{E}[X_t] = \mathbb{E}[Y_t]$. Since
$$\tilde{p}_u(d_1, d_2, d_3) = (1 - 2u)\left(\frac{1}{2} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)\right) + u = \frac{1}{2} + \frac{1 - 2u}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3),$$
taking expectations and using stationarity ($\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = s(u)$ and $\mathbb{E}[X_{t-1} X_{t-2}] = \mathbb{E}[X_{t-2} X_{t-3}]$) yields
$$s(u) = \frac{1}{2} + \frac{1 - 2u}{2} s(u) \implies \frac{1 + 2u}{2} s(u) = \frac{1}{2} \implies s(u) = \frac{1}{1 + 2u}.$$
Hence, for every $u \in (0, 1/2)$,
$$\pi_u(p, p) = (b - c) s(u) = \frac{3}{1 + 2u}, \qquad \lim_{u \downarrow 0} \pi_u(p, p) = 3 = b - c.$$
Thus $p$ is a reactive-$3$ partner at $\varepsilon = 1/4$.

**Step 4 (Non-membership in the candidate family).** Every rule $p_{\text{cand}} \in \mathcal{C}_{3, 4, 1, 1/4}$ has the affine form $p_{\text{cand}}(d_1, d_2, d_3) = 1 - \alpha + \alpha(\lambda_1 d_1 + \lambda_2 d_2 + \lambda_3 d_3)$, which satisfies the discrete cross-difference identity
$$p_{\text{cand}}(1, 1, 0) - p_{\text{cand}}(1, 0, 0) - p_{\text{cand}}(0, 1, 0) + p_{\text{cand}}(0, 0, 0) = 0.$$
For our strategy $p$,
$$p(1, 1, 0) - p(1, 0, 0) - p(0, 1, 0) + p(0, 0, 0) = 1 - \frac{3}{4} - \frac{1}{2} + \frac{1}{2} = \frac{1}{4} \ne 0.$$
Hence $p \notin \mathcal{C}_{3, 4, 1, 1/4}$ (indeed, $p$ cannot even be written as an affine function of $(d_1, d_2, d_3)$ with arbitrary real weights). This disproves FE-275.

#### Universal counterexample for every $n \ge 3$ and every $(b, c, \varepsilon)$ with $c/b < 1 - 2\varepsilon$

**Theorem 1.** *Let $n \ge 3$, $b > c > 0$, and $\varepsilon \in (0, 1/2)$ satisfy $\alpha := \frac{c}{b(1 - 2\varepsilon)} < 1$. Define $p : \{0, 1\}^n \to [0, 1]$ by*
$$p(d_1, \dots, d_n) := 1 - \alpha + \frac{\alpha}{2}\bigl(d_1 + d_3 + d_1 d_2 - d_2 d_3\bigr).$$
*Then $p$ is a reactive-$n$ partner at $\varepsilon$ with $p \notin \mathcal{C}_{n, b, c, \varepsilon}$.*

*Proof.*
1. **Validity:** As tabulated above, $d_1 + d_3 + d_1 d_2 - d_2 d_3 \in \{0, 1, 2\}$ for all $(d_1, d_2, d_3) \in \{0, 1\}^3$. Since $0 < \alpha < 1$, we have $p(d) \in \{1 - \alpha, 1 - \alpha/2, 1\} \subset (0, 1] \subset [0, 1]$ for all $d \in \{0, 1\}^n$.
2. **Payoff equalization at $\varepsilon$:** Since $(1 - 2\varepsilon)\alpha = c/b$,
   $$\tilde{p}_\varepsilon(d) = (1 - 2\varepsilon)p(d) + \varepsilon = 1 - \varepsilon - \frac{c}{b} + \frac{c}{2b}\bigl(d_1 + d_3 + d_1 d_2 - d_2 d_3\bigr).$$
   For any nominal memory-$n$ strategy $q$, taking expectations under $\mu_\varepsilon(q, p)$ and using stationarity ($\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = \mathbb{E}[X_t]$ and $\mathbb{E}[X_{t-1} X_{t-2}] = \mathbb{E}[X_{t-2} X_{t-3}]$) gives $\mathbb{E}[Y_t] = 1 - \varepsilon - \frac{c}{b} + \frac{c}{b}\mathbb{E}[X_t]$, so $\pi_\varepsilon(q, p) = b\mathbb{E}[Y_t] - c\mathbb{E}[X_t] = b(1 - \varepsilon) - c = \pi_\varepsilon(p, p)$. Equivalently, the relative-value function $h(x, y) := c x_1 + \frac{c}{2} x_2 + \frac{c}{2} x_3 - \frac{c}{2} x_2 x_3$ satisfies $r(s, a) + \mathbb{E}[h(S') \mid s, a] - h(s) = b(1 - \varepsilon) - c$ identically for all $s \in H_n$ and $a \in \{0, 1\}$.
3. **Vanishing-noise limit:** At any $u \in (0, 1/2)$, under $\mu_u(p, p)$ we have $\mathbb{E}[Y_t] = \mathbb{E}[X_t] =: s(u)$ by Lemma 1, and stationarity yields
   $$s(u) = (1 - 2u)\bigl(1 - \alpha + \alpha s(u)\bigr) + u \implies \bigl(1 - \alpha + 2\alpha u\bigr) s(u) = 1 - \alpha + (2\alpha - 1)u.$$
   Since $1 - \alpha > 0$ and $2\alpha u > 0$, dividing gives
   $$s(u) = 1 - \frac{u}{1 - \alpha + 2\alpha u} \xrightarrow[u \downarrow 0]{} 1, \qquad \lim_{u \downarrow 0} \pi_u(p, p) = (b - c) \cdot 1 = b - c.$$
4. **Non-membership:** With $0_{n-3} := (0, \dots, 0) \in \{0, 1\}^{n-3}$, every rule in $\mathcal{C}_{n, b, c, \varepsilon}$ has zero discrete cross-difference in $(d_1, d_2)$, whereas
   $$p(1, 1, 0, 0_{n-3}) - p(1, 0, 0, 0_{n-3}) - p(0, 1, 0, 0_{n-3}) + p(0, 0, 0, 0_{n-3}) = \frac{\alpha}{2} > 0.$$
   Hence $p \notin \mathcal{C}_{n, b, c, \varepsilon}$. $\square$

*Remark (Strictly-interior variant).* If one additionally desires $p(d) < 1$ for every $d \ne (1, \dots, 1)$ (so that $(1, \dots, 1)$ is the unique history with intended cooperation probability $1$), the uniform-weight coboundary rule
$$p_{\text{int}}(d_1, \dots, d_n) := 1 - \alpha\left(1 - \frac{1}{n}\sum_{j=1}^n d_j\right) + \frac{\alpha}{2n}\bigl(d_1 d_2 - d_2 d_3\bigr)$$
also works for every $n \ge 3$ and $\alpha \in (0, 1)$: letting $k = \sum_{j=1}^n (1 - d_j)$, whenever $d_1 d_2 - d_2 d_3 = +1$ we have $k \ge 1$ so $p_{\text{int}}(d) \le 1 - \frac{\alpha}{2n} < 1$, and whenever $d_1 d_2 - d_2 d_3 = -1$ we have $k \le n - 2$ so $p_{\text{int}}(d) \ge 1 - \alpha\frac{n-2}{n} - \frac{\alpha}{2n} = 1 - \alpha + \frac{3\alpha}{2n} > 0$. It achieves the exact same $\pi_\varepsilon(q, p_{\text{int}}) = b(1 - \varepsilon) - c$ and $\pi_u(p_{\text{int}}, p_{\text{int}}) = (b - c)(1 - \frac{u}{1 - \alpha + 2\alpha u})$ with cross-difference $\frac{\alpha}{2n} > 0$.

---

### Proof of Theorem 2 (Complete characterization for all $n \ge 1$)

To confirm that $n = 3$ is the exact threshold where FE-275 first fails—and that no non-equalizer reactive-$n$ partner exists for any $n \ge 1$—we now prove the complete characterization.

**Theorem 2.** *Fix $n \ge 1$, $b > c > 0$, and $\varepsilon \in (0, 1/2)$, and let $\alpha := \frac{c}{b(1 - 2\varepsilon)}$. A reactive-$n$ strategy $p : \{0, 1\}^n \to [0, 1]$ is a partner at $\varepsilon$ if and only if $\alpha < 1$ and there exists a function $f : \{0, 1\}^{n-1} \to \mathbb{R}$ (taken to be constant when $n = 1$, so the difference vanishes) such that*
$$p(d_1, \dots, d_n) = 1 - \alpha(1 - d_1) + f(d_1, \dots, d_{n-1}) - f(d_2, \dots, d_n) \qquad \forall d \in \{0, 1\}^n.$$

We establish Theorem 2 via four short lemmas.

#### Step A: Achievable $n$-block distributions of Player 1

For any strategy pair $(q, p)$ at error rate $\varepsilon$, let $w_{q, p} \in \Delta(\{0, 1\}^n)$ be the stationary marginal distribution of Player 1's last $n$ realized actions:
$$w_{q, p}(d_1, \dots, d_n) := \mathbb{P}_{\mu_\varepsilon(q, p)}(X_1 = d_1, \dots, X_n = d_n).$$
Since $p$ is reactive-$n$, conditional on the history at time $t - 1$ Player 2 realizes $Y_t = 1$ with probability $\tilde{p}_\varepsilon(X_{t-1}, \dots, X_{t-n})$, so
$$\pi_\varepsilon(q, p) = b \mathbb{E}_{\mu_\varepsilon(q, p)}[\tilde{p}_\varepsilon(X_1, \dots, X_n)] - c \mathbb{E}_{\mu_\varepsilon(q, p)}[X_1] = \sum_{d \in \{0, 1\}^n} \psi(d) w_{q, p}(d), \qquad \psi(d) := b \tilde{p}_\varepsilon(d) - c d_1.$$

For $n \ge 2$, define the affine subspace $\mathcal{A}^{(n)} \subset \mathbb{R}^{\{0, 1\}^n}$ of normalized shift-invariant vectors by
$$\mathcal{A}^{(n)} := \left\{ w \in \mathbb{R}^{\{0, 1\}^n} : \sum_{d \in \{0, 1\}^n} w(d) = 1 \text{ and } \sum_{a \in \{0, 1\}} w(a, u) = \sum_{b \in \{0, 1\}} w(u, b) \;\;\forall u \in \{0, 1\}^{n-1} \right\},$$
and for $w \in \mathcal{A}^{(n)}$ write $w_{\text{marg}}(u) := \sum_{a \in \{0, 1\}} w(a, u) = \sum_{b \in \{0, 1\}} w(u, b)$. Define the polytope
$$\mathcal{W}_\varepsilon^{(n)} := \left\{ w \in \mathcal{A}^{(n)} : w \ge 0 \text{ and } \varepsilon \, w_{\text{marg}}(u) \le w(1, u) \le (1 - \varepsilon) w_{\text{marg}}(u) \;\;\forall u \in \{0, 1\}^{n-1} \right\}.$$
For $n = 1$, set $\mathcal{A}^{(1)} := \{w \in \mathbb{R}^{\{0, 1\}} : w(0) + w(1) = 1\}$ and $\mathcal{W}_\varepsilon^{(1)} := \{w \in \mathcal{A}^{(1)} : \varepsilon \le w(1) \le 1 - \varepsilon\}$.

**Lemma 2 (Exact achievability of $\mathcal{W}_\varepsilon^{(n)}$).** *For every $w \in \mathcal{W}_\varepsilon^{(n)}$, there exists a nominal memory-$n$ strategy $q_w$ (depending only on Player 1's own last $n - 1$ actions) such that $w_{q_w, p} = w$ for every reactive-$n$ strategy $p$.*

*Proof.* For $n = 1$, choose the constant rule $q_w \equiv \frac{w(1) - \varepsilon}{1 - 2\varepsilon} \in [0, 1]$; then $\tilde{q}_w \equiv w(1)$ and $w_{q_w, p} = w$.

For $n \ge 2$, we first show $w_{\text{marg}}(v) > 0$ for all $v \in \{0, 1\}^{n-1}$. Since $\sum_u w_{\text{marg}}(u) = 1$, some $u^{(0)} \in \{0, 1\}^{n-1}$ has $w_{\text{marg}}(u^{(0)}) > 0$. Whenever $w_{\text{marg}}(u_1, \dots, u_{n-1}) > 0$, the bounds $\varepsilon w_{\text{marg}}(u) \le w(1, u) \le (1 - \varepsilon) w_{\text{marg}}(u)$ imply $w(a, u_1, \dots, u_{n-1}) \ge \varepsilon w_{\text{marg}}(u) > 0$ for both $a \in \{0, 1\}$; by shift invariance,
$$w_{\text{marg}}(a, u_1, \dots, u_{n-2}) = \sum_{b \in \{0, 1\}} w(a, u_1, \dots, u_{n-2}, b) \ge w(a, u_1, \dots, u_{n-2}, u_{n-1}) > 0.$$
Iterating $n - 1$ times shifts $u^{(0)}$ to every $v \in \{0, 1\}^{n-1}$, proving $w_{\text{marg}}(v) > 0$ everywhere.

Now define $q_w : H_n \to [0, 1]$ by
$$q_w(a, d) := \frac{w(1, a_1, \dots, a_{n-1}) / w_{\text{marg}}(a_1, \dots, a_{n-1}) - \varepsilon}{1 - 2\varepsilon} \in [0, 1].$$
Because $q_w$ ignores $d$, under $(q_w, p)$ Player 1's $n$-block $(X_t, \dots, X_{t-n+1})$ evolves autonomously as a primitive Markov chain on $\{0, 1\}^n$ with transition probability $P((a', u) \mid (u, b)) = \tilde{q}_w(a' \mid u) = w(a', u) / w_{\text{marg}}(u) \in [\varepsilon, 1 - \varepsilon]$. Direct substitution verifies stationarity of $w$:
$$\sum_{d \in \{0, 1\}^n} w(d) P((a', u) \mid d) = \sum_{b \in \{0, 1\}} w(u, b) \frac{w(a', u)}{w_{\text{marg}}(u)} = w_{\text{marg}}(u) \frac{w(a', u)}{w_{\text{marg}}(u)} = w(a', u).$$
Since $P^n > 0$, $w$ is the unique stationary distribution of $P$, so the $X$-marginal of $\mu_\varepsilon(q_w, p)$ must equal $w$. $\square$

#### Step B: Strict relative interiority of $w_{p, p}$

**Lemma 3 (Strict interiority).** *If $p$ is a reactive-$n$ partner at $\varepsilon$, then $p \not\equiv 0$, $p \not\equiv 1$, and $w^* := w_{p, p}$ satisfies every defining inequality of $\mathcal{W}_\varepsilon^{(n)}$ strictly: for $n = 1$, $\varepsilon < w^*(1) < 1 - \varepsilon$; for $n \ge 2$, $\varepsilon w^*_{\text{marg}}(u) < w^*(1, u) < (1 - \varepsilon) w^*_{\text{marg}}(u)$ for every $u \in \{0, 1\}^{n-1}$.*

*Proof.* If $p \equiv 0$, then $\tilde{p}_u \equiv u$ so $\pi_u(p, p) = (b - c)u \to 0 < b - c$, contradicting the partner limit. If $p \equiv 1$, then $\tilde{p}_\varepsilon \equiv 1 - \varepsilon$, so $\pi_\varepsilon(\text{ALLD}, p) = b(1 - \varepsilon) - c\varepsilon > (b - c)(1 - \varepsilon) = \pi_\varepsilon(p, p)$ (since $c > 0$ and $\varepsilon < 1 - \varepsilon$), contradicting partner optimality. Thus there exist $d^+, d^- \in \{0, 1\}^n$ with $\tilde{p}_\varepsilon(d^+) > \varepsilon$ and $\tilde{p}_\varepsilon(d^-) < 1 - \varepsilon$.

For $n \ge 2$ and any $u \in \{0, 1\}^{n-1}$, shift stationarity gives $w^*(1, u) = \mathbb{P}_{\mu_\varepsilon(p, p)}(X_t = 1, (X_{t-1}, \dots, X_{t-n+1}) = u)$. Conditioning on the state $S_{t-1} = (x, y) \in H_n$, Player 1 (using $p$) realizes $X_t = 1$ with probability $\tilde{p}_\varepsilon(y)$, so
$$(1 - \varepsilon) w^*_{\text{marg}}(u) - w^*(1, u) = \sum_{\substack{x \in \{0, 1\}^n \\ (x_1, \dots, x_{n-1}) = u}} \sum_{y \in \{0, 1\}^n} \mu_\varepsilon(p, p)(x, y)\bigl((1 - \varepsilon) - \tilde{p}_\varepsilon(y)\bigr) > 0,$$
because $\mu_\varepsilon(p, p)(x, y) \ge \varepsilon^{2n} > 0$ for all $(x, y)$ by Lemma 1, every summand is nonnegative, and the terms with $y = d^-$ are strictly positive. Replacing $(1 - \varepsilon) - \tilde{p}_\varepsilon(y)$ by $\tilde{p}_\varepsilon(y) - \varepsilon$ and evaluating at $y = d^+$ gives $w^*(1, u) - \varepsilon w^*_{\text{marg}}(u) > 0$. The $n = 1$ case is identical without conditioning on $u$. $\square$

#### Step C: Orthogonal complement of the shift-invariance tangent space

**Lemma 4 (Coboundary characterization).** *Let $T(\mathcal{A}^{(n)}) := \{w - w' : w, w' \in \mathcal{A}^{(n)}\} \subset \mathbb{R}^{\{0, 1\}^n}$ be the tangent subspace of $\mathcal{A}^{(n)}$. A vector $\psi \in \mathbb{R}^{\{0, 1\}^n}$ satisfies $\langle \psi, v \rangle = 0$ for all $v \in T(\mathcal{A}^{(n)})$ if and only if there exist a constant $V \in \mathbb{R}$ and a function $g : \{0, 1\}^{n-1} \to \mathbb{R}$ (constant if $n = 1$) such that*
$$\psi(d_1, \dots, d_n) = V + g(d_1, \dots, d_{n-1}) - g(d_2, \dots, d_n) \qquad \forall d \in \{0, 1\}^n.$$
*Moreover, the subspace of coboundaries $\{d \mapsto g(d_1, \dots, d_{n-1}) - g(d_2, \dots, d_n)\}$ has dimension $2^{n-1} - 1$.*

*Proof.* For $n = 1$, $T(\mathcal{A}^{(1)}) = \{v : v(0) + v(1) = 0\} = \mathbf{1}^\perp$, so $T(\mathcal{A}^{(1)})^\perp = \operatorname{span}\{\mathbf{1}\}$ and the coboundary subspace is $\{0\}$ of dimension $2^0 - 1 = 0$.

For $n \ge 2$, $T(\mathcal{A}^{(n)}) = \ker M$, where the rows of $M$ are $\mathbf{1} \in \mathbb{R}^{\{0, 1\}^n}$ and, for each $u \in \{0, 1\}^{n-1}$, the vector $r_u(d_1, \dots, d_n) := \mathbf{1}_{\{(d_2, \dots, d_n) = u\}} - \mathbf{1}_{\{(d_1, \dots, d_{n-1}) = u\}}$. Indeed, $\langle r_u, v \rangle = \sum_a v(a, u) - \sum_b v(u, b)$. By finite-dimensional linear algebra, $T(\mathcal{A}^{(n)})^\perp = (\ker M)^\perp = \operatorname{rowspace}(M)$, so $\psi \in T(\mathcal{A}^{(n)})^\perp$ if and only if there exist $V \in \mathbb{R}$ and $(c_u)_{u \in \{0, 1\}^{n-1}}$ such that
$$\psi(d_1, \dots, d_n) = V + \sum_{u \in \{0, 1\}^{n-1}} c_u r_u(d_1, \dots, d_n) = V + g(d_1, \dots, d_{n-1}) - g(d_2, \dots, d_n),$$
where $g(u) := -c_u$. Finally, the linear map $L : \mathbb{R}^{\{0, 1\}^{n-1}} \to \mathbb{R}^{\{0, 1\}^n}$ sending $g \mapsto (d \mapsto g(d_1, \dots, d_{n-1}) - g(d_2, \dots, d_n))$ has $\ker L$ consisting of functions invariant along every directed edge $(u_1, \dots, u_{n-1}) \to (u_2, \dots, u_{n-1}, b)$ of the de Bruijn graph $B(2, n - 1)$. Since $B(2, n - 1)$ is strongly connected (any $u$ reaches any $v$ in $n - 1$ shifts), $\ker L$ is the $1$-dimensional space of constant functions, so $\dim(\operatorname{im} L) = 2^{n-1} - 1$. $\square$

#### Step D: Vanishing-noise boundary conditions and completion of Theorem 2

**Lemma 5 (Necessity of $p(1, \dots, 1) = 1$).** *If a reactive-$n$ strategy $p$ satisfies $\lim_{u \downarrow 0} \pi_u(p, p) = b - c$, then $p(1, \dots, 1) = 1$.*

*Proof.* Write $s(u) := \mathbb{E}_{\mu_u(p, p)}[X_1]$. By Lemma 1, $\pi_u(p, p) = (b - c)s(u)$, so $b > c$ forces $\lim_{u \downarrow 0} s(u) = 1$. By the union bound and stationarity,
$$\mathbb{P}_{\mu_u(p, p)}(Y_{t-1} = \dots = Y_{t-n} = 1) \ge 1 - \sum_{j=1}^n \mathbb{P}_{\mu_u(p, p)}(Y_{t-j} = 0) = 1 - n(1 - s(u)).$$
Conditioning on $(Y_{t-1}, \dots, Y_{t-n}) = (1, \dots, 1)$ gives
$$1 - s(u) = \mathbb{P}_{\mu_u(p, p)}(X_t = 0) \ge \bigl(1 - n(1 - s(u))\bigr)\bigl(1 - \tilde{p}_u(1, \dots, 1)\bigr).$$
Letting $u \downarrow 0$, the left-hand side converges to $0$ while the right-hand side converges to $1 - p(1, \dots, 1) \ge 0$, forcing $p(1, \dots, 1) = 1$. $\square$

*Proof of Theorem 2.*

**($\Rightarrow$ Necessity):** Let $p$ be a reactive-$n$ partner at $\varepsilon$, and set $w^* := w_{p, p}$ and $\psi(d) := b\tilde{p}_\varepsilon(d) - c d_1$. For any $v \in T(\mathcal{A}^{(n)})$, Lemma 3 ensures $w^*$ satisfies every inequality of $\mathcal{W}_\varepsilon^{(n)}$ strictly (and $w^*(d) > 0$ for all $d$), so there exists $\tau > 0$ such that $w^* \pm \tau v \in \mathcal{W}_\varepsilon^{(n)}$. By Lemma 2, there exist nominal memory-$n$ strategies $q_\pm$ with $w_{q_\pm, p} = w^* \pm \tau v$. Partner optimality $\pi_\varepsilon(p, p) \ge \pi_\varepsilon(q_\pm, p)$ reads
$$\langle \psi, w^* \rangle \ge \langle \psi, w^* \pm \tau v \rangle = \langle \psi, w^* \rangle \pm \tau \langle \psi, v \rangle,$$
forcing $\langle \psi, v \rangle = 0$ for all $v \in T(\mathcal{A}^{(n)})$. By Lemma 4, there exist $V \in \mathbb{R}$ and $g : \{0, 1\}^{n-1} \to \mathbb{R}$ with
$$b\tilde{p}_\varepsilon(d) - c d_1 = V + g(d_1, \dots, d_{n-1}) - g(d_2, \dots, d_n) \qquad \forall d \in \{0, 1\}^n.$$
Setting $f := \frac{g}{b(1 - 2\varepsilon)}$ and $C := \frac{V/b - \varepsilon}{1 - 2\varepsilon}$ yields
$$p(d_1, \dots, d_n) = C + \alpha d_1 + f(d_1, \dots, d_{n-1}) - f(d_2, \dots, d_n).$$
By Lemma 5, $p(1, \dots, 1) = 1$; since $f(1, \dots, 1) - f(1, \dots, 1) = 0$, this gives $C + \alpha = 1$, i.e., $C = 1 - \alpha$ (and $V = b(1 - \varepsilon) - c$). Thus
$$p(d_1, \dots, d_n) = 1 - \alpha(1 - d_1) + f(d_1, \dots, d_{n-1}) - f(d_2, \dots, d_n).$$
Evaluating at $d = (0, \dots, 0)$ gives $0 \le p(0, \dots, 0) = 1 - \alpha$, so $\alpha \le 1$. Finally, for any $u \in (0, 1/2)$, taking expectations of $\tilde{p}_u(X_{t-1}, \dots, X_{t-n})$ under $\mu_u(p, p)$ cancels the coboundary by stationarity and gives
$$s(u) = (1 - 2u)\bigl(1 - \alpha + \alpha s(u)\bigr) + u \implies \bigl(1 - \alpha + 2\alpha u\bigr) s(u) = 1 - \alpha + (2\alpha - 1)u.$$
If $\alpha = 1$, this reduces to $2u s(u) = u$, so $s(u) = 1/2$ for every $u \in (0, 1/2)$ and $\lim_{u \downarrow 0} \pi_u(p, p) = \frac{b - c}{2} < b - c$, a contradiction. Therefore $\alpha < 1$.

**($\Leftarrow$ Sufficiency):** Suppose $\alpha < 1$ and $p(d) = 1 - \alpha(1 - d_1) + f(d_1, \dots, d_{n-1}) - f(d_2, \dots, d_n) \in [0, 1]$ for all $d \in \{0, 1\}^n$. Then for every nominal memory-$n$ strategy $q$, taking expectations of $\tilde{p}_\varepsilon(X_{t-1}, \dots, X_{t-n}) = 1 - \varepsilon - \frac{c}{b} + \frac{c}{b} X_{t-1} + (1 - 2\varepsilon)(f(X_{t-1}, \dots, X_{t-n+1}) - f(X_{t-2}, \dots, X_{t-n}))$ under $\mu_\varepsilon(q, p)$ cancels the coboundary and yields $\pi_\varepsilon(q, p) = b(1 - \varepsilon) - c = \pi_\varepsilon(p, p)$. Likewise, for every $u \in (0, 1/2)$, the stationary cooperation rate under $\mu_u(p, p)$ satisfies $s(u) = 1 - \frac{u}{1 - \alpha + 2\alpha u} \to 1$ as $u \downarrow 0$ (since $1 - \alpha > 0$), so $\lim_{u \downarrow 0} \pi_u(p, p) = b - c$. Hence $p$ is a reactive-$n$ partner at $\varepsilon$. $\square$

#### Corollaries explaining the exact $n \le 2$ vs. $n \ge 3$ dichotomy

**Corollary 1 (Exact truth for $n \in \{1, 2\}$).** *For $n \in \{1, 2\}$ and all admissible $b > c > 0$, $\varepsilon \in (0, 1/2)$, every reactive-$n$ partner at $\varepsilon$ belongs to $\mathcal{C}_{n, b, c, \varepsilon}$.*

*Proof.* By Theorem 2, if $\alpha \ge 1$ no reactive-$n$ partner exists (vacuously true). If $\alpha < 1$:
- For $n = 1$, $f$ is constant, so $p(d_1) = 1 - \alpha + \alpha d_1 \in \mathcal{C}_{1, b, c, \varepsilon}$ ($\lambda_1 = 1$).
- For $n = 2$, every $f : \{0, 1\} \to \mathbb{R}$ is affine ($f(d) = f(0) + \beta d$ with $\beta = f(1) - f(0)$), so $p(d_1, d_2) = 1 - \alpha + \alpha(\lambda_1 d_1 + \lambda_2 d_2)$ with $\lambda_1 := 1 + \beta/\alpha$ and $\lambda_2 := -\beta/\alpha$ summing to $1$. Evaluating $p(1, 0) = 1 - \alpha \lambda_2 \le 1$ and $p(0, 1) = 1 - \alpha \lambda_1 \le 1$ with $\alpha > 0$ forces $\lambda_1, \lambda_2 \ge 0$, so $p \in \mathcal{C}_{2, b, c, \varepsilon}$. $\square$

**Corollary 2 (Exact geometric relationship between $\mathcal{C}_{n, b, c, \varepsilon}$ and the full partner set).** *When $\alpha < 1$, the set of all reactive-$n$ partners at $\varepsilon$ is a convex polytope of full dimension $2^{n-1} - 1$ (since $p_0(d) := 1 - \alpha(1 - \frac{1}{n}\sum_j d_j)$ lies strictly inside $(0, 1)$ on every $d \ne (1, \dots, 1)$ while every coboundary vanishes at $(1, \dots, 1)$, so an open ball in the $(2^{n-1} - 1)$-dimensional coboundary space around $p_0$ stays in $[0, 1]^{\{0, 1\}^n}$). The candidate family $\mathcal{C}_{n, b, c, \varepsilon}$ is precisely the $(n - 1)$-dimensional affine slice of this polytope (as evaluating any affine partner $1 - \alpha + \sum_j c_j d_j$ at the single-$0$ histories forces $c_j \ge 0$ and $\sum_j c_j = \alpha$). The nonlinear excess dimension is $2^{n-1} - n$, which equals $0$ if and only if $n \in \{1, 2\}$ and is strictly positive for all $n \ge 3$.*

---

## Adversarial checks

Every claim above was audited against potential loopholes and verified in exact rational arithmetic (`fractions.Fraction`, zero floating-point rounding) by `/Users/joshuapurtell/GitHub/FrontierEcon/jobs/next-5-c/work/FE275/verify.py` (run with `PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3`, exit code `0`).

1. **Notation and definition audit.**
   - Re-checked `specs/275.md`: focal player cooperation indicator $a_j$, opponent cooperation indicator $d_j$, opponent stage payoff $g_j = b a_j - c d_j$. Indeed $a_j - g_j/b = (c/b) d_j$, confirming that every rule in $\mathcal{C}_{n, b, c, \varepsilon}$ is reactive-$n$ and affine in $(d_1, \dots, d_n)$.
   - Confirmed "holding the nominal rule fixed, $\lim_{u \downarrow 0} \pi_u(p, p) = b - c$": in our counterexample, the nominal probabilities $p(d) \in \{1/2, 3/4, 1\}$ are fixed independently of $u$, and the effective probabilities $\tilde{p}_u(d) = (1 - 2u) p(d) + u$ vary with $u$.

2. **Full two-player history deviations (not merely reactive deviations).**
   - A critical subtlety of FE-275 is that deviations $q$ may condition on **both** players' past $n$ actions. In our proof of Theorem 1, the coboundary expectation vanishes for every stationary process $(X_t, Y_t)$ regardless of how $X_t$ depends on past $(X, Y)$.
   - Independently, `verify.py` certifies this exhaustively on the full $4^3 = 64$-state Markov decision process for the concrete counterexample ($n = 3, b = 4, c = 1, \varepsilon = 1/4$): checking all $64 \times 2 = 128$ state-action pairs confirms $r(s, a) + \sum_{s'} P(s' \mid s, a) h(s') - h(s) = 2$ identically in `Fraction` arithmetic. It also solves the exact $64 \times 64$ stationary linear system $\mu T = \mu$ for $(p, p)$ and $12$ diverse memory-$3$ deviations (including `ALLC`, `ALLD`, `TFT`, `WSLS`, `GRIM3`, `STICKY`, `FLIP`, `ALT_PAIR`, `BOTH_HIST_XOR`, `ONLY_OWN_3`, `ADVERSARIAL_MIXED`, and `RANDOM_RATIONAL`), confirming $\pi_{1/4}(q, p) = 2$ identically for all $12$.
   - The universal counterexample families (`clean` and `interior`) were likewise verified exhaustively via the exact Bellman identity across $4$ admissible parameter sets $(b, c, \varepsilon)$ and $n \in \{3, 4, 5\}$ (full $4^n$-state Bellman check for $n \in \{3, 4\}$, i.e., $128$ and $512$ state-action pairs; reduced $2^n$-state Bellman check for $n = 5$).

3. **Zero-noise limit and potential spurious absorbing classes.**
   - In the concrete $3$-value counterexample $p(d_1, d_2, d_3) = \frac{1}{2} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$, one has $p(1, 0, 1) = p(1, 1, 0) = p(1, 1, 1) = 1$, which might prompt the worry that a non-cooperative cycle could trap $(p, p)$ at $u = 0$.
   - We checked this three independent ways: (i) the algebraic stationary identity proves $\pi_u(p, p) = \frac{3}{1 + 2u}$ exactly for every $u \in (0, 1/2)$ (verified by exact $64 \times 64$ linear solves at $u \in \{1/3, 1/4, 1/5, 1/10, 1/100, 1/1000\}$); (ii) exact reachability on the $64$-state $u = 0$ transition graph confirms that $((1, 1, 1), (1, 1, 1))$ is the unique closed communicating class; and (iii) the strictly-interior variant $p_{\text{int}}$ satisfies $p_{\text{int}}(d) < 1$ for every $d \ne (1, \dots, 1)$ while still disproving FE-275.

4. **Boundary regime $\alpha = 1$ ($c/b = 1 - 2\varepsilon$) and sufficiency subtlety.**
   - At $\alpha = 1$, the candidate family $\mathcal{C}_{n, b, c, \varepsilon}$ is nonempty (e.g., Tit-for-Tat $p(1) = 1, p(0) = 0$ for $n = 1$), yet Theorem 2 proves no reactive-$n$ partner exists at $\alpha = 1$ even with nonlinear coboundaries: every equalizer satisfying $p(1, \dots, 1) = 1$ yields $s(u) = 1/2$ and $\pi_u(p, p) = (b - c)/2 < b - c$ identically for all $u \in (0, 1/2)$. Verified in `verify.py` at $n = 3, b = 4, c = 2, \varepsilon = 1/4$ for the nonlinear coboundary rule $p(d_1, d_2, d_3) = \frac{1}{2}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ across $u \in \{1/3, 1/4, 1/10, 1/100\}$.

5. **Why self-history deviations are genuinely essential in Theorem 2 ($n = 2$ check).**
   - For $n = 2$, the achievable $(s_1, r_1)$ region is the convex quadrilateral with the four vertices `ALLD` $= (\varepsilon, \varepsilon^2)$, `ALLC` $= (1 - \varepsilon, (1 - \varepsilon)^2)$, `STICKY` $= (1/2, (1 - \varepsilon)/2)$, and `FLIP` $= (1/2, \varepsilon/2)$.
   - As verified in `verify.py` at $b = 4, c = 1, \varepsilon = 1/8$, Generous Tit-for-Two-Tats $(p_{11}, p_{10}, p_{01}, p_{00}) = (1, 1, 1, 2/3)$ strictly beats `ALLD`, `ALLC`, and `STICKY` ($\pi(p, p) \approx 2.61239 > 2.609375 = \pi(\text{ALLD}, p) = \pi(\text{ALLC}, p) > 2.5625 = \pi(\text{STICKY}, p)$), and is eliminated solely by the self-history deviation `FLIP` ($\pi(\text{FLIP}, p) = 2.9375$). Thus allowing non-reactive deviations using the player's own history is indispensable for Theorem 2.

6. **Exact rank checks and negative lag-1 marginal effects.**
   - Exact rational Gaussian elimination in `verify.py` verifies $\dim(\operatorname{im} L) = 2^{n-1} - 1$ and $\dim T(\mathcal{A}^{(n)}) = 2^{n-1}$ for $n = 1, 2, 3, 4, 5$, confirming that the nonlinear excess $2^{n-1} - n$ is $0, 0, 1, 4, 11$ respectively.
   - `verify.py` also verifies that nonlinear coboundaries at $n = 3$ allow reactive-$3$ partners whose marginal effect of $d_1$ is strictly negative on some histories (specifically $p(d) = \frac{2}{3} + \frac{1}{3}(-\frac{1}{3} d_1 + \frac{1}{3} d_2 + d_3) + \frac{1}{6}(d_1 d_2 - d_2 d_3)$ at $b = 4, c = 1, \varepsilon = 1/8$, which satisfies $p(1, 0, 0) = 5/9 < 2/3 = p(0, 0, 0)$ yet passes the full $128$-pair Bellman certificate and exact vanishing-noise check).

---

## Lean plan

Formalizing the disproof of FE-275 in Lean 4 + Mathlib is unusually clean and modular. We organize it into **Track A** (a short, completely self-contained formalization of the disproof via the concrete $n = 3$ counterexample, roughly 250–350 lines) and **Track B** (optional extension formalizing the full Theorem 2 characterization for all $n \ge 1$).

### Track A: Complete formalization of the disproof (minimal path)

**Mathlib imports:** `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.Matrix.Basic`, `Mathlib.Topology.Order.Basic`, `Mathlib.Analysis.SpecificLimits.Basic`, `Mathlib.Tactic`.

1. **Model types and transition kernel (`FE275/Model.lean`, ~90 lines):**
   - `abbrev Hist (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)` (finite via `Fintype`).
   - `abbrev Strategy (n : ℕ) := Hist n → ℝ` with validity predicate `IsValidStrategy (q : Strategy n) : Prop := ∀ h, q h ∈ Set.Icc (0 : ℝ) 1` and reactivity predicate `IsReactive (p : Strategy n) : Prop := ∀ a₁ a₂ d, p (a₁, d) = p (a₂, d)`.
   - Effective probability `eff (u r : ℝ) : ℝ := (1 - 2 * u) * r + u` and one-step transition matrix `transMat (u : ℝ) (q p : Strategy n) : Matrix (Hist n) (Hist n) ℝ`.
   - `IsStationary (T : Matrix S S ℝ) (μ : S → ℝ) : Prop := (∀ s, 0 ≤ μ s) ∧ (∑ s, μ s = 1) ∧ (∀ s', ∑ s, μ s * T s s' = μ s')`.
   - Define `stagePayoff (b c : ℝ) (s : Hist n) : ℝ` (or `expStagePayoff b c u q p s`) and `stationaryPayoff b c u q p` via `Classical.choose` on the uniqueness lemma below (or directly quantify over any stationary `μ` since it is unique).
   - Define `InCandidateFamily (n : ℕ) (b c ε : ℝ) (p : Strategy n) : Prop` matching `specs/275.md` verbatim (`∃ lam : Fin n → ℝ, (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ ∀ h, p h = ...`).

2. **Existence and uniqueness of stationary distribution (`FE275/Markov.lean`, ~80 lines):**
   - `lemma transMat_pow_pos`: prove `(transMat u q p ^ n) s s' ≥ u ^ (2 * n)` by induction on `n` (explicit path of $n$ single-step transitions).
   - `lemma stationary_unique`: implement the 10-line Doeblin $\ell_1$-contraction proof from Lemma 1 directly using `Finset.sum_abs` and `Q s s' := (T ^ n) s s' - u ^ (2 * n) ≥ 0`.
   - `lemma stationary_exists`: either via Brouwer / Schauder on the finite simplex, or (avoiding heavy topology for Track A!) for a fixed Markov kernel prove existence via Cesàro limit compactness on `Fin (4^n) → ℝ` (Bolzano–Weierstrass on the compact simplex `IsCompact.exists_isClusterPt` in Mathlib: a cluster point of `N⁻¹ ∑_{k<N} μ₀ T^k` satisfies `μ T = μ` in ~25 lines!).
   - `lemma stationary_swap_symm`: uniqueness implies `μ (y, x) = μ (x, y)` when `q = p`.

3. **Concrete $n = 3$ counterexample and disproof (`FE275/Disproof.lean`, ~100 lines):**
   - Define `b := (4 : ℝ)`, `c := (1 : ℝ)`, `ε := (1 / 4 : ℝ)`, and `pCounter : Strategy 3` using `Bool.toNat` indicators:
     `pCounter (_, d) = 1/2 + 1/4 * (ind (d 0) + ind (d 2) + ind (d 0) * ind (d 1) - ind (d 1) * ind (d 2))`.
   - `lemma pCounter_valid` and `lemma pCounter_reactive`: closed by `fin_cases` / `cases` + `norm_num`.
   - `def hBias (s : Hist 3) : ℝ := ind (s.1 0) + 1/2 * ind (s.1 1) + 1/2 * ind (s.1 2) - 1/2 * ind (s.1 1) * ind (s.1 2)`.
   - `lemma pCounter_bellman`: for all `s : Hist 3` and `q : Strategy 3`,
     `expStagePayoff 4 1 (1/4) q pCounter s + ∑ s', transMat (1/4) q pCounter s s' * hBias s' - hBias s = 2`.
     Proved algebraically by expanding the 4-term sum over `(nx, ny) : Bool × Bool` and calling `ring` (zero case explosion!).
   - `lemma pCounter_payoff_eq_two`: multiply `pCounter_bellman` by `μ s`, sum over `s : Hist 3`, use `Finset.sum_comm` and `IsStationary` to cancel `∑ μ s * hBias s`, yielding `pi_(1/4)(q, pCounter) = 2` for every valid `q : Strategy 3`.
   - `lemma pCounter_self_payoff_u`: for any `u ∈ Set.Ioo (0 : ℝ) (1/2)`, take expectation of `eff u (pCounter (y, x))` under `μ_u(pCounter, pCounter)`, apply shift-invariance (`∑ μ(x, y) * ind (x 0) = ∑ μ(x, y) * ind (x 2)` and `∑ μ(x, y) * ind (x 0) * ind (x 1) = ∑ μ(x, y) * ind (x 1) * ind (x 2)`, proved directly from `μ T = μ`!) and `stationary_swap_symm` to deduce `s(u) = 1 / (1 + 2 * u)` and `pi_u(pCounter, pCounter) = 3 / (1 + 2 * u)`.
   - `lemma pCounter_tendsto`: `Filter.Tendsto (fun u => 3 / (1 + 2 * u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 3)` via `ContinuousAt.tendsto` + `norm_num`.
   - `lemma pCounter_not_candidate`: assume `InCandidateFamily 3 4 1 (1/4) pCounter`, instantiate the defining identity at `d = (1,1,0), (1,0,0), (0,1,0), (0,0,0)`, take the alternating sum, and close with `linarith` (`1/4 = 0`).
   - `theorem fe275_disproof`: package the witnesses `n = 3, b = 4, c = 1, ε = 1/4, pCounter` to refute the universal claim of FE-275.

### Track B: Optional extension to Theorem 2 (full characterization)

- Formalize `ShiftInvariantSpace n` as `LinearMap.ker M` where `M` encodes normalization and the $2^{n-1}$ shift-invariance rows $r_u$.
- Use `Submodule.orthogonal_orthogonal` on `EuclideanSpace ℝ (Fin n → Bool)` to prove Lemma 4 (`(ker M)ᗮ = range Mᵀ`).
- Formalize Lemma 2 (autonomous Markov chain $q_w$ with primitive transition matrix on `Fin n → Bool`), Lemma 3 (strict interiority using `μ s ≥ ε^(2n) > 0`), and Lemma 5 (union bound on $1 - s(u)$), completing the exact characterization for all $n \ge 1$ and the $n \in \{1, 2\}$ affirmative corollary.
