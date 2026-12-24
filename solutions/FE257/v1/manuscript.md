# FE-257 · Is the finite-player error bound for correlated equilibria sharp?

## Verdict

**disproof**

No such choice of deviation class (CE or CCE), fixed game, fixed device $\rho$ (finitely supported or not), and $c > 0$ exists. For every fixed finite-horizon, finite-state/action game with Euclidean-Lipschitz rewards and transitions, every Borel probability measure $\rho$ on $\Delta(\Pi)$, and either deviation class (CE or CCE), there is an explicit constant $C_0 = C_0(T, |X|, L_r, L_p, R_{\mathrm{osc}}) < \infty$ — independent of $N$, $\rho$, and even $|\Pi|$ — such that
$$|D_N - D_\infty| \le C_0 \left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2})\, C_0}{\sqrt{N}} \qquad \text{for all } N \ge 1,$$
and the identical bound holds for the nonnegative incentive tolerances $\varepsilon_N := \max(0, D_N)$ and $\varepsilon_\infty := \max(0, D_\infty)$. In particular, for any $c > 0$, $D_N - D_\infty < c N^{-1/4}$ for all $N > \big((1 + \sqrt{2}) C_0 / c\big)^4$, so $D_N - D_\infty \ge c N^{-1/4}$ can hold for at most finitely many $N$. Moreover, the true sharp rate is $\Theta(N^{-1/2})$: we construct an explicit fixed game and non-finitely-supported $\rho$ with $D_N - D_\infty = \frac{1}{4}\binom{2\lfloor N/2\rfloor}{\lfloor N/2\rfloor} 2^{-2\lfloor N/2\rfloor} \sim \frac{1}{2\sqrt{2\pi}} N^{-1/2}$ for both CE and CCE.

## Statement

Fix a finite horizon with dates $t \in \{0, 1, \dots, T-1\}$ ($T \ge 1$), finite non-empty state and action sets $X, A$, and an initial state distribution $\mu_0 \in \Delta(X) := \{m \in \mathbb{R}_{\ge 0}^{|X|} : \sum_{x \in X} m(x) = 1\}$. Let $\Pi$ be the finite set of deterministic Markov policies; allowing time-dependent policies $\pi = (\pi_0, \dots, \pi_{T-1})$ with $\pi_t : X \to A$ and time-dependent rewards/transitions $(r_t, p_t)$ covers both stationary formulations with time encoded in $X$ and explicitly time-indexed formulations.

Suppose there exist constants $L_r \ge 0$ and $L_p \ge 0$ such that for all $t$, all $(x, a) \in X \times A$, and all $m, m' \in \Delta(X)$:
$$|r_t(x, a, m) - r_t(x, a, m')| \le L_r \|m - m'\|_2, \qquad \|p_t(\cdot \mid x, a, m) - p_t(\cdot \mid x, a, m')\|_2 \le L_p \|m - m'\|_2,$$
where $\|\cdot\|_2$ is the Euclidean norm on $\mathbb{R}^{|X|}$. (By norm equivalence on finite-dimensional $\mathbb{R}^{|X|}$, componentwise or $\ell_1$/total-variation Lipschitzness in $m$ is equivalent up to a factor depending only on $|X|$.) Because $X, A, \{0,\dots,T-1\}$ are finite and $\Delta(X)$ is compact, the reward oscillation
$$R_{\mathrm{osc}} := \max_{0 \le t \le T-1} \left( \max_{x,a,m} r_t(x, a, m) - \min_{x,a,m} r_t(x, a, m) \right)$$
is finite (and at most $2 \max_{t,x,a,m} |r_t(x,a,m)|$).

A correlation device is a Borel probability measure $\rho$ on the compact simplex $\Delta(\Pi)$.

- **Mean-field limit ($D_\infty$).** Conditional on $\nu \in \Delta(\Pi)$, define the policy-type state laws $\mu_t^{\nu, \pi} \in \Delta(X)$ (for all $\pi \in \Pi$) and aggregate population flow $m_t^\nu \in \Delta(X)$ inductively by
  $$\mu_0^{\nu, \pi} = \mu_0, \qquad m_t^\nu = \sum_{\pi \in \Pi} \nu(\pi) \mu_t^{\nu, \pi}, \qquad \mu_{t+1}^{\nu, \pi}(x') = \sum_{x \in X} \mu_t^{\nu, \pi}(x)\, p_t(x' \mid x, \pi_t(x), m_t^\nu).$$
  A tagged agent playing any policy $\pi' \in \Pi$ against the fixed flow $m^\nu = (m_0^\nu, \dots, m_{T-1}^\nu)$ starts from $\mu_0$, evolves by $p_t(\cdot \mid x, \pi'_t(x), m_t^\nu)$ (hence has state law $\mu_t^{\nu, \pi'}$ at date $t$), and obtains expected total reward
  $$J_\infty(\pi'; m^\nu) := \sum_{t=0}^{T-1} \sum_{x \in X} \mu_t^{\nu, \pi'}(x)\, r_t(x, \pi'_t(x), m_t^\nu).$$
  Let $\mathcal{U}$ be either $\mathcal{U}_{\mathrm{CE}} := \{u : \Pi \to \Pi\}$ (correlated equilibrium) or $\mathcal{U}_{\mathrm{CCE}} := \{u : \Pi \to \Pi \text{ constant}\}$ (coarse correlated equilibrium). For each $u \in \mathcal{U}$, let
  $$V_\infty^{\mathrm{obey}}(\nu) := \sum_{\pi \in \Pi} \nu(\pi) J_\infty(\pi; m^\nu), \qquad V_\infty^{\mathrm{dev}}(u \mid \nu) := \sum_{\pi \in \Pi} \nu(\pi) J_\infty(u(\pi); m^\nu),$$
  $$\Delta_\infty(u) := \int_{\Delta(\Pi)} \big(V_\infty^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{obey}}(\nu)\big)\, \rho(d\nu), \qquad D_\infty := \max_{u \in \mathcal{U}} \Delta_\infty(u).$$

- **$N$-player implementation ($D_N$).** For $N \ge 1$, draw one $\nu \sim \rho$; conditional on $\nu$, draw recommendations $\pi^1, \dots, \pi^N \stackrel{\text{i.i.d.}}{\sim} \nu$ and independently draw initial states $X_0^1, \dots, X_0^N \stackrel{\text{i.i.d.}}{\sim} \mu_0$. Under any realized profile $(\tilde{\pi}^1, \dots, \tilde{\pi}^N)$, at each date $t$ the empirical state distribution of all $N$ players is $\hat{m}_t^N := \frac{1}{N} \sum_{i=1}^N \delta_{X_t^i}$, player $i$ plays $A_t^i = \tilde{\pi}_t^i(X_t^i)$ and receives $r_t(X_t^i, A_t^i, \hat{m}_t^N)$, and conditional on current states and actions the next states $X_{t+1}^i \sim p_t(\cdot \mid X_t^i, A_t^i, \hat{m}_t^N)$ are drawn independently across $i = 1, \dots, N$. Let $V_N^{\mathrm{obey}}$ be player $1$'s expected total reward under $(\pi^1, \pi^2, \dots, \pi^N)$, and for $u \in \mathcal{U}$ let $V_N^{\mathrm{dev}}(u)$ be player $1$'s expected total reward under $(u(\pi^1), \pi^2, \dots, \pi^N)$ with the population evolving under the policies actually played. Define
  $$\Delta_N(u) := V_N^{\mathrm{dev}}(u) - V_N^{\mathrm{obey}}, \qquad D_N := \max_{u \in \mathcal{U}} \Delta_N(u).$$

**Question (FE-257).** Does there exist a choice of deviation class ($\mathcal{U}_{\mathrm{CE}}$ or $\mathcal{U}_{\mathrm{CCE}}$), a fixed game, a fixed non-finitely-supported Borel probability measure $\rho$ on $\Delta(\Pi)$, and $c > 0$ such that $D_N - D_\infty \ge c N^{-1/4}$ (equivalently $\varepsilon_N - \varepsilon_\infty \ge c N^{-1/4}$ where $\varepsilon_N = (D_N)_+$, $\varepsilon_\infty = (D_\infty)_+$) for infinitely many $N$?

**Answer.** **No.** We prove a universal $O(N^{-1/2})$ upper bound holding for all fixed games, both deviation classes, and all Borel probability measures $\rho$ on $\Delta(\Pi)$.

## Argument

The core observation is that conditional on a single realization $\nu \in \Delta(\Pi)$, we can couple the $N$-player interacting particle system directly to $N$ independent McKean–Vlasov trajectories driven by the deterministic flow $m^\nu$ via a step-by-step maximal (total-variation) coupling on the finite state space $X$. Crucially, in the independent system, the players' states $Y_t^2, \dots, Y_t^N$ are i.i.d. draws from the mixture distribution $m_t^\nu = \sum_\pi \nu(\pi)\mu_t^{\nu,\pi}$ *without* conditioning on empirical policy counts. Consequently, the empirical measure error has mean-square Euclidean norm at most $(N+1)/N^2$ uniformly over all $\nu \in \Delta(\Pi)$, with no dependence on $\nu$, $\rho$, or $|\Pi|$. Integrating this $\nu$-uniform $O(N^{-1/2})$ bound against an arbitrary Borel measure $\rho$ immediately yields $|D_N - D_\infty| = O(N^{-1/2})$.

### Step 1: Elementary norm, variance, and maximal coupling lemmas

Set $\tilde{L}_p := \frac{\sqrt{|X|}}{2} L_p$ and $\alpha := 1 + \sqrt{2}\,\tilde{L}_p = 1 + \sqrt{\frac{|X|}{2}}\, L_p$.

**Lemma 1 (Norm and variance identities on $\Delta(X)$).**
1. For all $P, Q \in \Delta(X)$, the total variation distance $d_{\mathrm{TV}}(P, Q) := \frac{1}{2}\sum_{x \in X} |P(x) - Q(x)|$ satisfies
   $$d_{\mathrm{TV}}(P, Q) \le \frac{\sqrt{|X|}}{2}\|P - Q\|_2.$$
2. For all $x, y \in X$ and $m \in \Delta(X)$,
   $$\|\delta_x - \delta_y\|_2 = \sqrt{2}\,\mathbf{1}_{\{x \ne y\}}, \qquad \|\delta_x - m\|_2^2 \le 2.$$
3. If $Y$ is an $X$-valued random variable with law $m \in \Delta(X)$, then $\mathbb{E}[\delta_Y - m] = 0 \in \mathbb{R}^{|X|}$ and
   $$\mathbb{E}\big[\|\delta_Y - m\|_2^2\big] = 1 - \|m\|_2^2 \le 1.$$

*Proof.*
(1) By Cauchy–Schwarz on $\mathbb{R}^{|X|}$, $\sum_{x \in X} |P(x) - Q(x)| \le \sqrt{|X|}\|P - Q\|_2$; divide by $2$.
(2) If $x = y$ then $\delta_x - \delta_y = 0$; if $x \ne y$ then $\delta_x - \delta_y$ has one $+1$ entry, one $-1$ entry, and zeros elsewhere, so $\|\delta_x - \delta_y\|_2 = \sqrt{2}$. For any $x \in X$ and $m \in \Delta(X)$,
$$\|\delta_x - m\|_2^2 = (1 - m(x))^2 + \sum_{y \ne x} m(y)^2 \le (1 - m(x))^2 + \left(\sum_{y \ne x} m(y)\right)^2 = 2(1 - m(x))^2 \le 2.$$
(3) For each $x \in X$, $(\delta_Y)_x = \mathbf{1}_{\{Y=x\}}$ has mean $m(x)$ and variance $m(x)(1 - m(x))$. Summing over $x \in X$ yields $\mathbb{E}[\|\delta_Y - m\|_2^2] = \sum_{x \in X} m(x)(1 - m(x)) = 1 - \|m\|_2^2 \le 1$. $\square$

**Lemma 2 (Explicit maximal coupling on finite $X$).**
For any $P, Q \in \Delta(X)$, let $w(x) := \min(P(x), Q(x))$ and $\theta := \sum_{x \in X} w(x) = 1 - d_{\mathrm{TV}}(P, Q) \in [0, 1]$. Define $\Gamma(P, Q)$ on $X \times X$ by
$$\Gamma(P, Q)(x, y) := \begin{cases} P(x)\,\mathbf{1}_{\{x = y\}} & \text{if } \theta = 1, \\[4pt] w(x)\,\mathbf{1}_{\{x = y\}} + \dfrac{(P(x) - w(x))(Q(y) - w(y))}{1 - \theta} & \text{if } \theta < 1. \end{cases}$$
Then $\Gamma(P, Q) \in \Delta(X \times X)$ has first marginal $P$, second marginal $Q$, and disagreement probability
$$\sum_{x \ne y} \Gamma(P, Q)(x, y) = d_{\mathrm{TV}}(P, Q).$$

*Proof.*
Since $\min(a, b) = \frac{1}{2}(a + b - |a - b|)$, summing over $x \in X$ gives $\theta = \frac{1}{2}(1 + 1) - d_{\mathrm{TV}}(P, Q) = 1 - d_{\mathrm{TV}}(P, Q)$. If $\theta = 1$, then $\sum_x (P(x) - w(x)) = 0$ with each term nonnegative, so $P = Q = w$, the marginals are $P$ and $Q$, and the off-diagonal sum is $0 = d_{\mathrm{TV}}(P, Q)$. If $\theta < 1$, then $w(x) \ge 0$, $P(x) - w(x) \ge 0$, $Q(y) - w(y) \ge 0$, and $1 - \theta > 0$, so $\Gamma(P, Q) \ge 0$. Since $\sum_y (Q(y) - w(y)) = 1 - \theta$, the first marginal is
$$\sum_{y \in X} \Gamma(P, Q)(x, y) = w(x) + \frac{P(x) - w(x)}{1 - \theta}(1 - \theta) = P(x),$$
and symmetrically the second marginal is $Q(y)$ (hence the total mass is $1$). Finally, for every $x \in X$ at least one of $P(x) - w(x)$ and $Q(x) - w(x)$ vanishes, so $\Gamma(P, Q)(x, x) = w(x)$, whence $\sum_{x \ne y} \Gamma(P, Q)(x, y) = 1 - \sum_{x \in X} w(x) = 1 - \theta = d_{\mathrm{TV}}(P, Q)$. $\square$

### Step 2: Coupled finite-space construction for fixed $\nu$

Fix $N \ge 1$ and $\nu \in \Delta(\Pi)$. Let $J_N(\pi'; \nu)$ denote player $1$'s expected total reward in the $N$-player game when player $1$ executes a fixed deterministic policy $\pi' \in \Pi$ while players $2, \dots, N$ independently draw $\pi^2, \dots, \pi^N \stackrel{\text{i.i.d.}}{\sim} \nu$ and obey them, with $X_0^1, \dots, X_0^N \stackrel{\text{i.i.d.}}{\sim} \mu_0$.

We consider two parallel regimes on the finite sample space $\Omega_{N,2} := \Pi^N \times (X^N)^T \times (X^N)^T$:
- **Case (a) (tagged / deviating policy $\pi' \in \Pi$):** set $\pi^1 = \pi'$ deterministically and draw $\pi^2, \dots, \pi^N \stackrel{\text{i.i.d.}}{\sim} \nu$.
- **Case (b) (obeying profile):** draw $\pi^1, \dots, \pi^N \stackrel{\text{i.i.d.}}{\sim} \nu$.

In both cases, construct a joint law for $(\pi^1, \dots, \pi^N, X_{0:T-1}^1, \dots, X_{0:T-1}^N, Y_{0:T-1}^1, \dots, Y_{0:T-1}^N)$ recursively:
1. At $t = 0$, independently of $(\pi^1, \dots, \pi^N)$, draw $X_0^1, \dots, X_0^N \stackrel{\text{i.i.d.}}{\sim} \mu_0$, and set $Y_0^i := X_0^i$ for all $i = 1, \dots, N$. Let $\mathcal{F}_0 := \sigma(\pi^{1:N}, X_0^{1:N}, Y_0^{1:N})$.
2. For $t = 0, \dots, T-2$, given $\mathcal{F}_t$, let $\hat{m}_t^N := \frac{1}{N}\sum_{i=1}^N \delta_{X_t^i}$, and for each $i \in \{1, \dots, N\}$ set
   $$P_t^i := p_t(\cdot \mid X_t^i, \pi_t^i(X_t^i), \hat{m}_t^N), \qquad Q_t^i := p_t(\cdot \mid Y_t^i, \pi_t^i(Y_t^i), m_t^\nu).$$
   Draw $(X_{t+1}^i, Y_{t+1}^i) \sim \Gamma(P_t^i, Q_t^i)$ independently across $i = 1, \dots, N$, and set $\mathcal{F}_{t+1} := \sigma(\mathcal{F}_t, X_{t+1}^{1:N}, Y_{t+1}^{1:N})$.

**Lemma 3 (Marginals and empirical concentration of the coupled $Y$-system).**
Let $\bar{m}_t^N := \frac{1}{N} \sum_{i=1}^N \delta_{Y_t^i}$. Under the coupled construction above:
1. The marginal law of $(\pi^{1:N}, X_{0:T-1}^{1:N})$ is the exact $N$-player game law for Case (a) or Case (b), respectively.
2. The $N$ tuples $(\pi^i, Y_{0:T-1}^i)$ ($i = 1, \dots, N$) are mutually independent. In Case (a), $Y_t^1 \sim \mu_t^{\nu, \pi'}$ and $Y_t^2, \dots, Y_t^N \stackrel{\text{i.i.d.}}{\sim} m_t^\nu$ for every $t$. In Case (b), $Y_t^1, \dots, Y_t^N \stackrel{\text{i.i.d.}}{\sim} m_t^\nu$, and $\mathbb{E}\big[\sum_{t=0}^{T-1} r_t(Y_t^1, \pi_t^1(Y_t^1), m_t^\nu)\big] = V_\infty^{\mathrm{obey}}(\nu)$.
3. For every $t \in \{0, \dots, T-1\}$,
   $$\mathbb{E}\big[\|\bar{m}_t^N - m_t^\nu\|_2\big] \le \eta_N := \begin{cases} \dfrac{\sqrt{N+1}}{N} & \text{in Case (a)}, \\[8pt] \dfrac{1}{\sqrt{N}} & \text{in Case (b)}. \end{cases}$$

*Proof.*
(1) By Lemma 2, conditional on $\mathcal{F}_t$, the next states $X_{t+1}^1, \dots, X_{t+1}^N$ are independent with marginals $P_t^i = p_t(\cdot \mid X_t^i, \pi_t^i(X_t^i), \hat{m}_t^N)$, which depend only on $(\pi^{1:N}, X_t^{1:N})$. Iterating the tower property from $t = T-2$ down to $0$ reproduces the exact $N$-player transition law.
(2) Similarly, conditional on $\mathcal{F}_t$, the variables $Y_{t+1}^1, \dots, Y_{t+1}^N$ are independent with marginals $Q_t^i = p_t(\cdot \mid Y_t^i, \pi_t^i(Y_t^i), m_t^\nu)$, which depend only on $(\pi^i, Y_t^i)$ and the deterministic vector $m_t^\nu$. Peeling off $t = T-2, \dots, 0$ via the tower property shows that for every $(\pi^{(1:N)}, y_{0:T-1}^{(1:N)})$,
$$\mathbb{P}\big(\pi^{1:N} = \pi^{(1:N)},\, Y_{0:T-1}^{1:N} = y_{0:T-1}^{(1:N)}\big) = \prod_{i=1}^N \left[ \mathbb{P}(\pi^i = \pi^{(i)})\, \mu_0(y_0^{(i)}) \prod_{t=0}^{T-2} p_t\big(y_{t+1}^{(i)} \mid y_t^{(i)}, \pi_t^{(i)}(y_t^{(i)}), m_t^\nu\big) \right].$$
Hence the tuples $(\pi^i, Y_{0:T-1}^i)$ are mutually independent. For any player $i$ with fixed policy $\pi$, induction on $t$ gives $\mathrm{Law}(Y_t^i \mid \pi^i = \pi) = \mu_t^{\nu, \pi}$; averaging over $\pi^i \sim \nu$ yields $\mathbb{P}(Y_t^i = x) = \sum_{\pi \in \Pi} \nu(\pi)\mu_t^{\nu,\pi}(x) = m_t^\nu(x)$. Thus $Y_t^2, \dots, Y_t^N$ (and also $Y_t^1$ in Case (b)) are i.i.d. with law $m_t^\nu$. In Case (a), $\mathrm{Law}(Y_t^1) = \mu_t^{\nu, \pi'}$, so $\mathbb{E}[\sum_{t=0}^{T-1} r_t(Y_t^1, \pi'_t(Y_t^1), m_t^\nu)] = J_\infty(\pi'; m^\nu)$; in Case (b), averaging over $\pi^1 \sim \nu$ gives $V_\infty^{\mathrm{obey}}(\nu)$.
(3) Fix $t$ and set $Z_i := \delta_{Y_t^i} - m_t^\nu \in \mathbb{R}^{|X|}$ for $i = 1, \dots, N$. By (2), $Z_1, \dots, Z_N$ are mutually independent, and $\mathbb{E}[Z_i] = 0$ for every $i \ge 2$ (and also $i = 1$ in Case (b)). For every pair $i \ne j$, at least one index is $\ge 2$, so by independence $\mathbb{E}[\langle Z_i, Z_j \rangle] = \langle \mathbb{E}[Z_i], \mathbb{E}[Z_j] \rangle = 0$. Therefore all cross terms vanish:
$$\mathbb{E}\big[\|\bar{m}_t^N - m_t^\nu\|_2^2\big] = \frac{1}{N^2} \sum_{i=1}^N \mathbb{E}\big[\|Z_i\|_2^2\big].$$
By Lemma 1(3), $\mathbb{E}[\|Z_i\|_2^2] \le 1$ whenever $Y_t^i \sim m_t^\nu$, and by Lemma 1(2), $\mathbb{E}[\|Z_1\|_2^2] \le 2$ in Case (a). Thus $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2]$ is at most $\frac{2 + (N-1)}{N^2} = \frac{N+1}{N^2}$ in Case (a) and at most $\frac{N}{N^2} = \frac{1}{N}$ in Case (b). Applying Jensen's inequality $\mathbb{E}[W] \le (\mathbb{E}[W^2])^{1/2}$ finishes the proof. $\square$

### Step 3: Inductive propagation of chaos along the coupling

**Lemma 4 (Coupling error recursion).**
In either Case (a) or Case (b) with its corresponding $\eta_N$ from Lemma 3(3), define
$$D_t^i := \mathbf{1}_{\{X_t^i \ne Y_t^i\}}, \qquad \bar{D}_t := \frac{1}{N}\sum_{i=1}^N D_t^i, \qquad e_t := \mathbb{E}[\bar{D}_t], \qquad M_t := \mathbb{E}\big[\|\hat{m}_t^N - m_t^\nu\|_2\big].$$
Then for every $t \in \{0, \dots, T-1\}$,
$$M_t \le \alpha^t \eta_N, \qquad e_t \le \frac{\alpha^t - 1}{\sqrt{2}}\,\eta_N, \qquad \mathbb{E}[D_t^1] \le \frac{\alpha^t - 1}{\sqrt{2}}\,\eta_N,$$
where $\alpha = 1 + \sqrt{2}\,\tilde{L}_p = 1 + \sqrt{\frac{|X|}{2}}\,L_p$.

*Proof.*
By the triangle inequality and Lemma 1(2), for every realization and every $t$,
$$\|\hat{m}_t^N - \bar{m}_t^N\|_2 = \left\|\frac{1}{N}\sum_{i=1}^N (\delta_{X_t^i} - \delta_{Y_t^i})\right\|_2 \le \frac{1}{N}\sum_{i=1}^N \|\delta_{X_t^i} - \delta_{Y_t^i}\|_2 = \sqrt{2}\,\bar{D}_t.$$
Hence by the triangle inequality and Lemma 3(3),
$$M_t \le \mathbb{E}\big[\|\hat{m}_t^N - \bar{m}_t^N\|_2\big] + \mathbb{E}\big[\|\bar{m}_t^N - m_t^\nu\|_2\big] \le \sqrt{2}\,e_t + \eta_N =: S_t.$$
Next, for any $t \in \{0, \dots, T-2\}$ and any $i \in \{1, \dots, N\}$, Lemma 2 gives
$$\mathbb{P}(D_{t+1}^i = 1 \mid \mathcal{F}_t) = d_{\mathrm{TV}}(P_t^i, Q_t^i).$$
We bound $d_{\mathrm{TV}}(P_t^i, Q_t^i)$ by splitting on $D_t^i$:
- On $\{D_t^i = 1\}$, $d_{\mathrm{TV}}(P_t^i, Q_t^i) \le 1 = D_t^i$.
- On $\{D_t^i = 0\}$, we have $X_t^i = Y_t^i$, hence $\pi_t^i(X_t^i) = \pi_t^i(Y_t^i)$ (the same policy $\pi^i$ is used in both systems). Applying Lemma 1(1) and the Lipschitz hypothesis on $p_t$ yields
  $$d_{\mathrm{TV}}(P_t^i, Q_t^i) \le \frac{\sqrt{|X|}}{2}\|p_t(\cdot \mid X_t^i, \pi_t^i(X_t^i), \hat{m}_t^N) - p_t(\cdot \mid X_t^i, \pi_t^i(X_t^i), m_t^\nu)\|_2 \le \tilde{L}_p \|\hat{m}_t^N - m_t^\nu\|_2.$$

Combining the two cases gives $\mathbb{P}(D_{t+1}^i = 1 \mid \mathcal{F}_t) \le D_t^i + \tilde{L}_p \|\hat{m}_t^N - m_t^\nu\|_2$. Taking expectations yields
$$\mathbb{E}[D_{t+1}^i] \le \mathbb{E}[D_t^i] + \tilde{L}_p M_t \qquad \forall i \in \{1, \dots, N\},\; t \in \{0, \dots, T-2\}. \tag{1}$$
Averaging (1) over $i = 1, \dots, N$ gives $e_{t+1} \le e_t + \tilde{L}_p M_t$. Therefore
$$S_{t+1} = \sqrt{2}\,e_{t+1} + \eta_N \le \sqrt{2}\,(e_t + \tilde{L}_p M_t) + \eta_N \le S_t + \sqrt{2}\,\tilde{L}_p S_t = \alpha S_t.$$
At $t = 0$, $X_0^i = Y_0^i$ for all $i$, so $e_0 = 0$ and $S_0 = \eta_N$. By induction on $t$, $S_t \le \alpha^t \eta_N$ for all $t = 0, \dots, T-1$. This immediately implies $M_t \le S_t \le \alpha^t \eta_N$ and $e_t = (S_t - \eta_N)/\sqrt{2} \le \frac{\alpha^t - 1}{\sqrt{2}} \eta_N$.

Finally, summing (1) for $i = 1$ from $s = 0$ to $t - 1$ with $\mathbb{E}[D_0^1] = 0$ gives
$$\mathbb{E}[D_t^1] \le \tilde{L}_p \sum_{s=0}^{t-1} M_s \le \tilde{L}_p \eta_N \sum_{s=0}^{t-1} \alpha^s = \frac{\alpha^t - 1}{\sqrt{2}}\,\eta_N,$$
where the final equality holds for $\tilde{L}_p > 0$ because $\alpha - 1 = \sqrt{2}\,\tilde{L}_p$, and holds trivially ($0 = 0$) when $\tilde{L}_p = 0$ or $t = 0$. $\square$

### Step 4: Uniform payoff error and universal $O(N^{-1/2})$ disproof of FE-257

Define the game constant
$$C_0 := \sum_{t=0}^{T-1} \left(\frac{R_{\mathrm{osc}}}{\sqrt{2}}(\alpha^t - 1) + L_r \alpha^t\right) < \infty,$$
which depends only on $(T, |X|, L_r, L_p, R_{\mathrm{osc}})$ and is independent of $N$, $\nu$, $\rho$, and $|\Pi|$. (Note that $C_0 = T L_r$ if $L_p = 0$, and $C_0 = (\frac{R_{\mathrm{osc}}}{\sqrt{2}} + L_r)\frac{\alpha^T - 1}{\alpha - 1} - \frac{R_{\mathrm{osc}}}{\sqrt{2}} T$ if $L_p > 0$.)

**Theorem 1 (Uniform payoff approximation for fixed $\nu$).**
For every $\nu \in \Delta(\Pi)$, every $\pi' \in \Pi$, every $u : \Pi \to \Pi$, and every $N \ge 1$:
1. $|J_N(\pi'; \nu) - J_\infty(\pi'; m^\nu)| \le C_0 \dfrac{\sqrt{N+1}}{N}$,
2. $|V_N^{\mathrm{obey}}(\nu) - V_\infty^{\mathrm{obey}}(\nu)| \le \dfrac{C_0}{\sqrt{N}}$,
3. $|V_N^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{dev}}(u \mid \nu)| \le C_0 \dfrac{\sqrt{N+1}}{N}$.

*Proof.*
In Case (a), by Lemma 3(1)–(2),
$$|J_N(\pi'; \nu) - J_\infty(\pi'; m^\nu)| \le \sum_{t=0}^{T-1} \mathbb{E}\Big[\big|r_t(X_t^1, \pi'_t(X_t^1), \hat{m}_t^N) - r_t(Y_t^1, \pi'_t(Y_t^1), m_t^\nu)\big|\Big].$$
At each $t$, on $\{D_t^1 = 0\}$ we have $X_t^1 = Y_t^1$ and thus the integrand is at most $L_r \|\hat{m}_t^N - m_t^\nu\|_2$; on $\{D_t^1 = 1\}$ it is at most $R_{\mathrm{osc}}$. Hence pointwise
$$\big|r_t(X_t^1, \pi'_t(X_t^1), \hat{m}_t^N) - r_t(Y_t^1, \pi'_t(Y_t^1), m_t^\nu)\big| \le R_{\mathrm{osc}}\, D_t^1 + L_r \|\hat{m}_t^N - m_t^\nu\|_2.$$
Taking expectations and substituting Lemma 4 with $\eta_N = \frac{\sqrt{N+1}}{N}$ yields (1).
Applying the exact same estimate in Case (b) (where player $1$ follows $\pi^1$ in both $X$ and $Y$, and $\eta_N = \frac{1}{\sqrt{N}}$) yields (2).
For (3), note that in the $N$-player deviating game conditional on $\nu$, expanding the finite sum over $(\pi^{1:N}, x_{0:T-1}^{1:N})$ by the realized value of $\pi^1 \in \Pi$ gives the algebraic identity
$$V_N^{\mathrm{dev}}(u \mid \nu) = \sum_{\pi \in \Pi} \nu(\pi)\, J_N(u(\pi); \nu),$$
because conditional on $\nu$, $\pi^1$ is independent of $(\pi^2, \dots, \pi^N)$ and $X_0^{1:N}$. Comparing term-by-term with $V_\infty^{\mathrm{dev}}(u \mid \nu) = \sum_{\pi \in \Pi} \nu(\pi)\, J_\infty(u(\pi); m^\nu)$ via (1) yields
$$|V_N^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{dev}}(u \mid \nu)| \le \sum_{\pi \in \Pi} \nu(\pi)\, |J_N(u(\pi); \nu) - J_\infty(u(\pi); m^\nu)| \le C_0 \frac{\sqrt{N+1}}{N}. \qquad \square$$

**Theorem 2 (Universal $O(N^{-1/2})$ bound and Disproof of FE-257).**
Let $\rho$ be *any* Borel probability measure on $\Delta(\Pi)$ (finitely supported or not), and let $\mathcal{U} \subseteq \Pi^\Pi$ be any non-empty deviation class (in particular $\mathcal{U}_{\mathrm{CE}}$ or $\mathcal{U}_{\mathrm{CCE}}$). Then for every $N \ge 1$:
1. For every $u \in \mathcal{U}$,
   $$|\Delta_N(u) - \Delta_\infty(u)| \le C_0 \left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2})\, C_0}{\sqrt{N}}.$$
2. Both the raw maximum gains $D_N, D_\infty$ and the nonnegative incentive tolerances $\varepsilon_N := (D_N)_+$, $\varepsilon_\infty := (D_\infty)_+$ satisfy
   $$|\varepsilon_N - \varepsilon_\infty| \le |D_N - D_\infty| \le C_0 \left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2})\, C_0}{\sqrt{N}}.$$
3. Consequently, for every $c > 0$, $D_N - D_\infty < c N^{-1/4}$ and $\varepsilon_N - \varepsilon_\infty < c N^{-1/4}$ for all $N > \big((1 + \sqrt{2}) C_0 / c\big)^4$. Therefore FE-257 has a negative answer.

*Proof.*
First verify integrability/measurability: for each fixed $N$ and $u$, the finite-space probabilities of each realization $(\pi^{1:N}, x_{0:T-1}^{1:N})$ under the obeying and deviating kernels are monomials of degree $N$ in $\nu \in \Delta(\Pi)$, so $\nu \mapsto V_N^{\mathrm{obey}}(\nu)$ and $\nu \mapsto V_N^{\mathrm{dev}}(u \mid \nu)$ are polynomials on $\Delta(\Pi)$, hence continuous and bounded. By induction on $t$, $\nu \mapsto (\mu_t^{\nu,\pi}, m_t^\nu)$ is continuous on $\Delta(\Pi)$ (as $p_t$ is Lipschitz in $m$), so $\nu \mapsto V_\infty^{\mathrm{obey}}(\nu)$ and $\nu \mapsto V_\infty^{\mathrm{dev}}(u \mid \nu)$ are also continuous and bounded on $\Delta(\Pi)$. Thus the joint-law expectations decompose directly as
$$\Delta_N(u) = \int_{\Delta(\Pi)} \big(V_N^{\mathrm{dev}}(u \mid \nu) - V_N^{\mathrm{obey}}(\nu)\big)\,\rho(d\nu).$$
Subtracting $\Delta_\infty(u)$ and applying the triangle inequality with Theorem 1(2)–(3) yields
$$|\Delta_N(u) - \Delta_\infty(u)| \le \int_{\Delta(\Pi)} \left(C_0 \frac{\sqrt{N+1}}{N} + \frac{C_0}{\sqrt{N}}\right)\rho(d\nu) = C_0\left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2}) C_0}{\sqrt{N}},$$
since $\sqrt{N+1}/N = \sqrt{1 + 1/N}/\sqrt{N} \le \sqrt{2}/\sqrt{N}$ for all $N \ge 1$. This proves (1).

For (2), because $|\max_{u \in \mathcal{U}} a_u - \max_{u \in \mathcal{U}} b_u| \le \max_{u \in \mathcal{U}} |a_u - b_u|$ for any finite index set $\mathcal{U}$ and real numbers $(a_u), (b_u)$, and $x \mapsto x_+ = \max(0, x)$ is $1$-Lipschitz, we obtain
$$|\varepsilon_N - \varepsilon_\infty| \le |D_N - D_\infty| \le \max_{u \in \mathcal{U}} |\Delta_N(u) - \Delta_\infty(u)| \le C_0\left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2}) C_0}{\sqrt{N}}.$$
For (3), if $N > ((1 + \sqrt{2}) C_0 / c)^4$ then $N^{1/4} > (1 + \sqrt{2}) C_0 / c$, so $(1 + \sqrt{2}) C_0 N^{-1/2} < c N^{-1/4}$. Hence $D_N - D_\infty \ge c N^{-1/4}$ cannot hold for infinitely many $N$. $\square$

### Step 5: Exact order-sharpness of the $N^{-1/2}$ rate

To show that $N^{-1/2}$ is the true optimal exponent (not an artifact of the proof), we record an elementary witness with a non-finitely-supported device.

**Proposition 3 (Sharpness of $N^{-1/2}$ for CE and CCE with non-finitely-supported $\rho$).**
Take $T = 1$, $X = \{0, 1\}$, $A = \{0, 1\}$, $\mu_0 = (\frac{1}{2}, \frac{1}{2})$, $\Pi = A^X = \{\pi_{00}, \pi_{01}, \pi_{10}, \pi_{11}\}$ (where $\pi_{a_0 a_1}(x) = a_x$), and
$$r(x, 0, m) = 0, \qquad r(x, 1, m) = \left|m(1) - \frac{1}{2}\right|.$$
Then $r$ is Euclidean-Lipschitz in $m$ with $L_r = 1/\sqrt{2}$ (and $L_p = 0$). Let $\rho = \mathrm{Unif}(\Delta(\Pi))$ be the normalized Lebesgue (Dirichlet $\mathrm{Dir}(1,1,1,1)$) measure on the $3$-simplex $\Delta(\Pi)$, which is non-finitely-supported. Then for *both* CE and CCE, $D_\infty = 0$ and for every $N \ge 1$,
$$D_N - D_\infty = \frac{1}{4} \binom{2\lfloor N/2 \rfloor}{\lfloor N/2 \rfloor} 2^{-2\lfloor N/2 \rfloor} \ge \frac{1}{4\sqrt{2N + 1}} \ge \frac{1}{4\sqrt{3}}\, N^{-1/2},$$
with exact asymptotics $\sqrt{N}(D_N - D_\infty) \to \frac{1}{2\sqrt{2\pi}}$ as $N \to \infty$.

*Proof.*
For any $m, m' \in \Delta(\{0,1\})$, $\|m - m'\|_2 = \sqrt{2}\,|m(1) - m'(1)|$, so $|r(x,a,m) - r(x,a,m')| \le |m(1) - m'(1)| = \frac{1}{\sqrt{2}}\|m - m'\|_2$. At $t = 0$, $m_0^\nu = \mu_0 = (\frac{1}{2}, \frac{1}{2})$, so $r(x, a, m_0^\nu) \equiv 0$, $J_\infty(\pi; m_0^\nu) \equiv 0$, and $D_\infty = 0$ for both CE and CCE.

In the $N$-player game, let $S_N := \sum_{i=1}^N X_0^i \sim \mathrm{Bin}(N, \frac{1}{2})$ and $a_N := \mathbb{E}[|S_N/N - \frac{1}{2}|]$. Because $(X_0^1, \dots, X_0^N) \stackrel{d}{=} (1 - X_0^1, \dots, 1 - X_0^N)$ leaves $|S_N/N - \frac{1}{2}|$ invariant, we have $\mathbb{E}[\mathbf{1}_{\{X_0^1 = 1\}} |S_N/N - \frac{1}{2}|] = \mathbb{E}[\mathbf{1}_{\{X_0^1 = 0\}} |S_N/N - \frac{1}{2}|] = \frac{1}{2} a_N$. Hence for every $\nu \in \Delta(\Pi)$,
$$J_N(\pi_{00}; \nu) = 0, \qquad J_N(\pi_{01}; \nu) = J_N(\pi_{10}; \nu) = \frac{1}{2} a_N, \qquad J_N(\pi_{11}; \nu) = a_N.$$
By symmetry of $\rho = \mathrm{Unif}(\Delta(\Pi))$, $\int_{\Delta(\Pi)} \nu(\pi)\,\rho(d\nu) = \frac{1}{4}$ for each $\pi \in \Pi$. Thus $V_N^{\mathrm{obey}} = \frac{1}{4}(0 + \frac{1}{2} + \frac{1}{2} + 1) a_N = \frac{1}{2} a_N$, and in both CE and CCE the maximum is attained by the constant map $u \equiv \pi_{11}$, giving $D_N = a_N - \frac{1}{2} a_N = \frac{1}{2} a_N$.

To evaluate $a_N$ in closed form, set $c_m := \binom{2m}{m} 2^{-2m}$ for $m \ge 0$:
- If $N = 2m$ ($m \ge 1$), symmetry of $\binom{2m}{k}$ and $k\binom{2m}{k} = 2m\binom{2m-1}{k-1}$ give
  $$\sum_{k=m+1}^{2m} (k - m)\binom{2m}{k} = 2m\sum_{j=m}^{2m-1}\binom{2m-1}{j} - m\left(2^{2m-1} - \frac{1}{2}\binom{2m}{m}\right) = \frac{m}{2}\binom{2m}{m},$$
  so $a_{2m} = \frac{2}{2m \cdot 2^{2m}} \cdot \frac{m}{2}\binom{2m}{m} = \frac{1}{2} c_m$.
- If $N = 2m + 1$ ($m \ge 0$), similarly $\sum_{k=m+1}^{2m+1} \binom{2m+1}{k} = 2^{2m}$ and $\sum_{k=m+1}^{2m+1} k\binom{2m+1}{k} = (2m+1)\sum_{j=m}^{2m}\binom{2m}{j} = (2m+1)(2^{2m-1} + \frac{1}{2}\binom{2m}{m})$, giving
  $$\sum_{k=m+1}^{2m+1} (2k - (2m+1))\binom{2m+1}{k} = (2m+1)\binom{2m}{m},$$
  so $a_{2m+1} = \frac{1}{(2m+1)2^{2m+1}} \cdot (2m+1)\binom{2m}{m} = \frac{1}{2} c_m$.

Hence $D_N = \frac{1}{2} a_N = \frac{1}{4} c_{\lfloor N/2 \rfloor}$ for all $N \ge 1$. For the elementary lower bound, observe that $c_0^2(4\cdot 0 + 1) = 1$, and for every $m \ge 0$,
$$\frac{c_{m+1}^2 (4m + 5)}{c_m^2 (4m + 1)} = \left(\frac{2m+1}{2m+2}\right)^2 \frac{4m+5}{4m+1} = \frac{16m^3 + 36m^2 + 24m + 5}{16m^3 + 36m^2 + 24m + 4} > 1.$$
By induction, $c_m^2(4m + 1) \ge 1$ for all $m \ge 0$. Since $4\lfloor N/2 \rfloor + 1 \le 2N + 1 \le 3N$, it follows that $D_N \ge \frac{1}{4\sqrt{2N+1}} \ge \frac{1}{4\sqrt{3}} N^{-1/2}$. By Stirling's formula, $c_m \sim (\pi m)^{-1/2}$, yielding $\sqrt{N}\,D_N \to \frac{1}{2\sqrt{2\pi}}$. $\square$

## Adversarial checks

### Why suboptimal $O(N^{-1/4})$ bounds appear and why no hidden obstruction exists

A natural suspicion is that non-finitely-supported $\rho$ might allow mass arbitrarily close to the boundary of $\Delta(\Pi)$ (where some policy type $\pi$ has tiny probability $\nu(\pi) \ll 1$), potentially defeating an $O(N^{-1/2})$ rate if one first conditions on the empirical policy counts $N_\pi = |\{i : \pi^i = \pi\}|$ or approximates $\rho$ by finitely supported measures / truncates rare policy types at threshold $\delta \asymp N^{-1/4}$ (or applies a Markov/Chebyshev cutoff $\delta + C/(\delta\sqrt{N}) \asymp N^{-1/4}$). Our proof bypasses both pitfalls completely:
1. We never condition on $N_\pi$ or require the empirical policy distribution $\hat{\nu}_N \in \Delta(\Pi)$ to approximate $\nu$ inside $\Delta(\Pi)$. Instead, for fixed $\nu$, the uncoupled states $Y_t^2, \dots, Y_t^N$ are unconditionally i.i.d. draws from the mixture $m_t^\nu \in \Delta(X)$, whose variance $\mathbb{E}[\|\delta_{Y_t^i} - m_t^\nu\|_2^2] = 1 - \|m_t^\nu\|_2^2 \le 1$ is bounded uniformly in $\nu$ and independently of $|\Pi|$.
2. Every constant in Theorem 1 ($\alpha$, $C_0$) depends solely on $(T, |X|, L_r, L_p, R_{\mathrm{osc}})$ — never on $\nu$, $\rho$, or $\min_\pi \nu(\pi)$ — so integrating against *any* Borel measure $\rho$ on $\Delta(\Pi)$ preserves the exact $O(N^{-1/2})$ rate without discretization or boundary truncation.

### Audit of model variants and edge cases

- **Time encoding vs. time-indexed policies/dynamics:** The proof handles explicitly time-dependent $(r_t, p_t, \pi_t)$, which subsumes both stationary formulations with time encoded in $X$ and time-indexed deterministic Markov policies $\Pi = A^{\{0,\dots,T-1\}\times X}$.
- **Lipschitz convention on $p$:** If transition Lipschitzness is stated componentwise ($|p_t(x'|x,a,m) - p_t(x'|x,a,m')| \le L_p^{\mathrm{comp}}\|m - m'\|_2$), then $\|p_t(\cdot|x,a,m) - p_t(\cdot|x,a,m')\|_2 \le \sqrt{|X|}L_p^{\mathrm{comp}}\|m - m'\|_2$ and Theorem 2 holds with $\tilde{L}_p = \frac{|X|}{2}L_p^{\mathrm{comp}}$. If stated in $\ell_1$ or TV norm, $\tilde{L}_p$ is even smaller.
- **Negative $D_\infty$ in CCE and nonnegative tolerance $\varepsilon_\infty = (D_\infty)_+$:** Because $\mathcal{U}_{\mathrm{CCE}}$ contains only constant maps (not necessarily $\mathrm{id}$), $D_\infty$ can be strictly negative when obeying strictly beats every fixed policy (as verified in Test 4 below, where $D_\infty^{\mathrm{CCE}} = -0.38117$). Because $x \mapsto x_+$ is $1$-Lipschitz, Theorem 2(2) controls both $|D_N - D_\infty|$ and $|\varepsilon_N - \varepsilon_\infty|$ simultaneously.
- **Interim (recommendation-conditional) vs. ex ante regret:** Even if one replaced ex ante regret by conditional regret given $\pi^1 = \pi$ (whenever $q(\pi) := \int \nu(\pi)\,\rho(d\nu) > 0$), Theorem 1(1) gives
  $$\frac{1}{q(\pi)} \int_{\Delta(\Pi)} \nu(\pi)\big|J_N(\pi';\nu) - J_N(\pi;\nu) - (J_\infty(\pi';m^\nu) - J_\infty(\pi;m^\nu))\big|\,\rho(d\nu) \le 2 C_0 \frac{\sqrt{N+1}}{N},$$
  because $\int \nu(\pi)\,\rho(d\nu) = q(\pi)$ cancels identically.
- **Empirical measure over $N$ vs. $N-1$ players:** The specification uses all $N$ players ($\hat{m}_t^N = \frac{1}{N}\sum_{i=1}^N \delta_{X_t^i}$), including player $1$'s possibly deviating state; our Lemma 3(3) explicitly handles the asymmetric player-$1$ term via $\mathbb{E}[\|Z_1\|_2^2] \le 2$ and zero cross terms, valid for all $N \ge 1$ including $N = 1$.
- **Degenerate parameters ($N = 1$, $T = 1$, $|X| = 1$, $L_p = 0$, $L_r = 0$):** All formulas remain valid without division by zero; when $L_p = 0$ we have $\alpha = 1$ and $C_0 = T L_r$; when $N = 1$, $\frac{\sqrt{N+1}}{N} = \sqrt{2}$ matches $\|\delta_{Y_t^1} - m_t^\nu\|_2 \le \sqrt{2}$.

### Computational verification summary (`verify.py`)

Running `PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 verify.py` (stdlib only, exit code `0`) independently validates all lemmas, theorems, edge cases, and the sharpness witness:

1. **Test 1 (Exact rational check of Lemmas 1–2):** Verified in exact `fractions.Fraction` arithmetic on 7 pairs $(P, Q)$ spanning $|X| \in \{1, 2, 3, 5\}$ (identical, disjoint, partial overlap, boundary zeros) that $\Gamma(P, Q)$ is nonnegative, has exact marginals $P$ and $Q$, has exact off-diagonal probability $d_{\mathrm{TV}}(P, Q)$, and satisfies all Lemma 1 bounds.
2. **Test 2 (Exact rational check of Proposition 3, $T = 1$ witness):** Verified in exact `Fraction` arithmetic for $N = 1, \dots, 20$ that $D_N^{\mathrm{CE}} = D_N^{\mathrm{CCE}} = \frac{1}{4}\binom{2\lfloor N/2\rfloor}{\lfloor N/2\rfloor} 2^{-2\lfloor N/2\rfloor}$ for $\rho = \mathrm{Unif}(\Delta(\Pi))$, verified $c_m^2(4m+1) \ge 1$ for $m = 0, \dots, 50$, and checked up to $N = 1000$ that $\sqrt{N}\,D_N \to \frac{1}{2\sqrt{2\pi}} \approx 0.199471$ while strictly respecting Theorem 2's upper bound.
3. **Test 3 (Exact DP for $T = 2$ with non-linear $p$, kinked $r$, boundary-heavy $\rho = \mathrm{Beta}(0.2, 0.2)$):** Verified pointwise single-policy bounds at boundary $\nu$ with $\nu(\pi) = 10^{-6}$, and verified exact CE and CCE gaps across $N \in \{1, 2, 4, 8, 16, 32, 64\}$ with $C_0 = 1.7232$; at $N = 64$, $|D_N - D_\infty|$ is $0.014452$ (CE, $\sqrt{N}\cdot\text{err} = 0.1156$) and $0.015904$ (CCE) versus bound $0.432481$.
4. **Test 4 (Exact type-count DP for $T = 3$ with multi-period policy persistence and arcsine $\rho = \mathrm{Beta}(0.5, 0.5)$):** Tracks exact counts $(x_t^1, n_{1,A}, n_{1,B})$ across $t = 0, 1, 2$ so $X_1^i$ and $\pi^i$ are genuinely correlated conditional on $\nu$, with exact Gauss–Chebyshev integration against $\mathrm{Beta}(0.5, 0.5)$ and deviations to all policies in $\Pi$ (including outside $\mathrm{supp}(\nu)$). Confirms an exact mean-field CE ($D_\infty^{\mathrm{CE}} = 0.00000$) with strictly negative baseline CCE gain ($D_\infty^{\mathrm{CCE}} = -0.38117 < 0$), and verifies all Theorem 1 and Theorem 2 bounds for $N \in \{1, 2, 3, 5, 8, 12\}$.
5. **Test 5 (Direct maximal-coupling simulation for $T = 4$, $|X| = 3$):** Directly executes the coupled $(X, Y)$ Markov chain using $\Gamma(P, Q)$ at $N = 50$ ($400$ trials) and $N = 200$ ($150$ trials) for a deviating policy outside $\mathrm{supp}(\nu)$. Every intermediate Lemma 4 bound holds with wide margin and exhibits clean $N^{-1/2}$ halving from $N = 50$ to $N = 200$ (e.g., at $t = 3$, empirical $M_3$ drops from $0.1058$ to $0.0516$ vs. bounds $0.3652$ and $0.1812$; empirical $e_3$ drops from $0.0269$ to $0.0126$ vs. bounds $0.1572$ and $0.0780$).
6. **Test 6 (Degenerate edge cases):** Verified $N = 1$, $|X| = 1$, $L_p = 0$, $L_r = 0$, and the closed-form geometric-sum identity for $C_0$.

## Lean plan

Because the entire inner propagation-of-chaos argument (Lemmas 1–4 and Theorem 1) lives on *finite* spaces for fixed $\nu \in \Delta(\Pi)$, and only Theorem 2 integrates a continuous bounded function over $(\Delta(\Pi), \rho)$, the proof decomposes cleanly into five Lean 4 / Mathlib modules with minimal measure-theoretic friction:

1. **`SimplexNorms.lean` (Lemma 1 & Lemma 2).**
   - Parameterize finite spaces `[Fintype X] [DecidableEq X] [Nonempty X]` and represent distributions as `Prob X := {p : X → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}` (or `PMF X` converted to `X → ℝ` via `ENNReal.toReal`).
   - Prove `tv_le_sqrt_card_mul_l2` directly from `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz).
   - Prove `dirac_sub_prob_l2_sq_le_two` and `exp_dirac_sub_l2_sq_eq` by elementary `Finset.sum` algebra.
   - Define `maxCoupling (P Q : Prob X) : Prob (X × X)` explicitly using `if h : θ = 1 then ... else ...` and prove `maxCoupling_fst`, `maxCoupling_snd`, and `maxCoupling_offDiag_eq_tv` by finite sum identities (`Finset.sum_ite`, `min_def`).

2. **`MeanFieldAndNPlayer.lean` (Model definitions).**
   - Define `Game X A T` bundling `μ₀ : Prob X`, `r : Fin T → X → A → (X → ℝ) → ℝ`, `p : Fin T → X → A → (X → ℝ) → Prob X`, and Lipschitz hypotheses `L_r, L_p` in `Real.sqrt (∑ x, (m x - m' x)^2)`.
   - Define `typeFlow` ($\mu_t^{\nu,\pi}$) and `popFlow` ($m_t^\nu$) by recursion on `t : Fin T`, and prove `Continuous (fun ν => popFlow G ν t)` using continuity of `p` and finite sums/products.
   - Define the finite-space $N$-player trajectory distributions `obeyTrajLaw N ν` and `devTrajLaw N ν π'` as explicit finite-support probability weights on `(Fin N → Π) × (Fin T → Fin N → X)` via product formulas, and prove `V_N_obey`, `V_N_dev` are continuous (polynomial in `ν`) and satisfy the algebraic decomposition `V_N_dev u ν = ∑ π, ν π * J_N (u π) ν`.

3. **`CoupledSystem.lean` (Lemma 3).**
   - Define the joint trajectory distribution `coupledLaw N ν` on `(Fin N → Π) × (Fin T → Fin N → X × X)` directly by multiplying initial weights and step-by-step `∏ i, maxCoupling (P_t i) (Q_t i) (x_{t+1} i, y_{t+1} i)`.
   - Prove marginal preservation (`coupledLaw_fst_eq`, `coupledLaw_snd_factorizes`) by backward induction on `t` using `Fintype.sum_prod_type` and `Finset.prod_sum` (distributing sums over products — zero abstract disintegration needed!).
   - Prove `exp_mbar_sub_m_l2_le` by expanding `∑ x, (1/N * ∑ i, Z i x)^2`, showing cross terms vanish from the exact product factorization of the `Y`-marginal, and applying `Real.sqrt` Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq` weighted by the finite probability weights).

4. **`PropagationOfChaos.lean` (Lemma 4 & Theorem 1).**
   - Define finite expectations `M_t`, `e_t`, `d1_t` as weighted `Finset.sum`s under `coupledLaw`.
   - Prove the one-step inequality `exp_D_next_le : E[D_{t+1}^i] ≤ E[D_t^i] + L_p_tilde * M_t` by peeling off step `t+1` in the finite sum and applying `maxCoupling_offDiag_eq_tv` + case split on `X_t i = Y_t i`.
   - Prove `M_t_le`, `e_t_le`, `d1_t_le` by induction on `t : Fin T` (using `geom_sum_mul` for `∑ s < t, α^s`), and conclude `abs_J_N_sub_J_inf_le` and `abs_V_N_obey_sub_V_inf_le` (`Theorem 1`).

5. **`DisproofFE257.lean` (Theorem 2 & Proposition 3).**
   - Equip `Δ(Π) := stdSimplex ℝ Π` with its subspace Borel measurable space and a `MeasureTheory.IsProbabilityMeasure ρ`.
   - Use `Continuous.integrable_of_hasCompactSupport` (since `stdSimplex ℝ Π` is compact via `isCompact_stdSimplex`) and `MeasureTheory.norm_integral_le_of_norm_le_const` to integrate Theorem 1 directly over `ρ`, obtaining `abs_Delta_N_sub_Delta_inf_le`.
   - Apply finite `Finset.sup'` contraction (`|sup' a - sup' b| ≤ sup' |a - b|`) and `abs_max_zero_sub_max_zero_le` to prove `abs_D_N_sub_D_inf_le` and `not_exists_quarter_rate` (choosing `N₀ = Nat.ceil (((1 + Real.sqrt 2) * C_0 / c) ^ 4) + 1` and showing `∀ N ≥ N₀, D_N - D_inf < c * (N : ℝ) ^ (-(1:ℝ)/4)`).
   - Optionally include `Proposition 3` in a companion file using `Nat.choose` identities and the polynomial induction `c_m^2 * (4*m + 1) ≥ 1` (`linarith` / `nlinarith`).
