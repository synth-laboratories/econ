# FE257 · Blind Reader Response

## 1. Game primitives, deviation classes, $D_\infty$ vs. $D_N$, and universal bound

### Primitives and Lipschitz assumptions
- **Horizon, spaces, and initial law:** Finite horizon $t \in \{0, \dots, T-1\}$ with $T \ge 1$; finite nonempty state set $X$ and action set $A$; initial state law $\mu_0 \in \Delta(X)$.
- **Policies:** Finite set $\Pi$ of deterministic Markov policies—either time-indexed $\pi = (\pi_0, \dots, \pi_{T-1})$ with $\pi_t : X \to A$, or stationary $\pi : X \to A$ when time is encoded in $X$.
- **Rewards and transitions:** For each $t \in \{0, \dots, T-1\}$, $x \in X$, $a \in A$, and population state distribution $m \in \Delta(X)$, rewards $r_t(x, a, m) \in \mathbb{R}$ and transition kernels $p_t(\cdot \mid x, a, m) \in \Delta(X)$ are **uniformly Euclidean-Lipschitz in $m$**:
  $$|r_t(x, a, m) - r_t(x, a, m')| \le L_r \|m - m'\|_2, \qquad \|p_t(\cdot \mid x, a, m) - p_t(\cdot \mid x, a, m')\|_2 \le L_p \|m - m'\|_2.$$
  By finiteness of $X, A, \{0, \dots, T-1\}$ and compactness of $\Delta(X)$ (together with continuity of $r_t$), the reward oscillation $R_{\mathrm{osc}} := \max_t (\max_{x,a,m} r_t - \min_{x,a,m} r_t)$ is finite.
- **Correlation device:** Any Borel probability measure $\rho$ on the compact simplex $\Delta(\Pi)$.

### Deviation classes
- **Correlated equilibrium (CE):** $\mathcal{U}_{\mathrm{CE}} = \{u : \Pi \to \Pi\}$ (all recommendation-contingent policy-modification maps).
- **Coarse correlated equilibrium (CCE):** $\mathcal{U}_{\mathrm{CCE}} = \{\text{constant } u : \Pi \to \Pi\}$ (unconditional deviations to a fixed policy independent of the recommendation).

### Distinction between $D_\infty$ and $D_N$
- **Mean-field limit ($D_\infty$):** Draw $\nu \sim \rho$. Each policy type $\pi \in \Pi$ starts at $\mu_0^{\nu,\pi} = \mu_0$ and evolves deterministically with the aggregate flow $m_t^\nu = \sum_{\pi \in \Pi} \nu(\pi)\mu_t^{\nu,\pi}$ via $\mu_{t+1}^{\nu,\pi}(x') = \sum_{x \in X} \mu_t^{\nu,\pi}(x)\,p_t(x' \mid x, \pi_t(x), m_t^\nu)$. A tagged agent playing $\pi'$ against this *fixed, unperturbed* flow $m^\nu$ earns
  $$J_\infty(\pi'; m^\nu) = \sum_{t=0}^{T-1}\sum_{x \in X} \mu_t^{\nu,\pi'}(x)\,r_t(x, \pi'_t(x), m_t^\nu).$$
  With $V_\infty^{\mathrm{obey}}(\nu) = \sum_\pi \nu(\pi) J_\infty(\pi; m^\nu)$, $V_\infty^{\mathrm{dev}}(u \mid \nu) = \sum_\pi \nu(\pi) J_\infty(u(\pi); m^\nu)$, and $\Delta_\infty(u) = \int_{\Delta(\Pi)} \big(V_\infty^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{obey}}(\nu)\big)\,\rho(d\nu)$, the mean-field maximum deviation gain is $D_\infty = \max_{u \in \mathcal{U}} \Delta_\infty(u)$ (with nonnegative incentive tolerance $\varepsilon_\infty = \max(0, D_\infty)$).
- **$N$-player implementation ($D_N$):** Draw one $\nu \sim \rho$, then i.i.d. recommendations $\pi^1, \dots, \pi^N \sim \nu$ and independently i.i.d. initial states $X_0^1, \dots, X_0^N \sim \mu_0$. Using the *stochastic empirical state distribution* $\hat{m}_t^N = \frac{1}{N}\sum_{i=1}^N \delta_{X_t^i}$ of all $N$ players, players independently draw next states from $p_t(\cdot \mid X_t^i, A_t^i, \hat{m}_t^N)$ conditional on current states and actions. Let $V_N^{\mathrm{obey}}$ be player $1$'s expected total reward under $(\pi^1, \dots, \pi^N)$ and $V_N^{\mathrm{dev}}(u)$ under $(u(\pi^1), \pi^2, \dots, \pi^N)$ with the population evolving under the *actually played policies* (so player $1$'s deviation enters $\hat{m}_t^N$ and perturbs all players' transitions and rewards). Setting $\Delta_N(u) = V_N^{\mathrm{dev}}(u) - V_N^{\mathrm{obey}}$, the finite-player maximum deviation gain is $D_N = \max_{u \in \mathcal{U}} \Delta_N(u)$ (with $\varepsilon_N = \max(0, D_N)$).

In short, $D_\infty$ evaluates unilateral deviations against a deterministic, unperturbed mean-field flow $m^\nu$, whereas $D_N$ evaluates unilateral deviations in the interacting $N$-player stochastic system where $\hat{m}_t^N$ fluctuates randomly and reflects player $1$'s actual deviation.

### Universal upper bound and parameter dependencies
Define $\tilde{L}_p := \frac{\sqrt{|X|}}{2} L_p$, $\alpha := 1 + \sqrt{2}\,\tilde{L}_p = 1 + \sqrt{|X|/2}\,L_p$, and
$$C_0 := \sum_{t=0}^{T-1}\left(\frac{R_{\mathrm{osc}}}{\sqrt{2}}(\alpha^t - 1) + L_r \alpha^t\right).$$
For every fixed game, every Borel probability measure $\rho$ on $\Delta(\Pi)$ (finitely supported or not), either deviation class ($\mathcal{U}_{\mathrm{CE}}$ or $\mathcal{U}_{\mathrm{CCE}}$), and all $N \ge 1$:
$$|\varepsilon_N - \varepsilon_\infty| \le |D_N - D_\infty| \le C_0\left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2})\,C_0}{\sqrt{N}}.$$
- **Parameters entering $C_0$:** exclusively $(T, |X|, L_r, L_p, R_{\mathrm{osc}})$.
- **Parameters NOT entering $C_0$:** $N$, $\nu$, $\rho$, and $|\Pi|$ (and $|A|, \mu_0$ do not appear explicitly).

---

## 2. Why standard analyses degrade to $O(N^{-1/4})$ and how fixed-$\nu$ coupling avoids both pitfalls

### Source of the suboptimal $O(N^{-1/4})$ rate
Standard general-device analyses (such as Muller et al., 2022, Theorem 25, in contrast to Theorem 24's $O(N^{-1/2})$ for finitely supported $\rho$) degrade to $O(N^{-1/4})$ when they either:
1. Condition on empirical policy counts $N_\pi = |\{i : \pi^i = \pi\}|$ (approximating $\nu$ by empirical policy frequencies and tracking per-policy subpopulations), or
2. Approximate a general $\rho$ by finitely supported measures and truncate rare policy types at a probability threshold $\delta \asymp N^{-1/4}$, balancing the truncation error $\delta$ against a concentration error of order $1/(\delta\sqrt{N})$ ($\delta = 1/(\delta\sqrt{N}) \implies \delta = N^{-1/4}$).

### How fixed-$\nu$ McKean–Vlasov coupling bypasses both pitfalls
1. **Avoids discretizing $\rho$:** The proof conditions on a *single fixed realized* $\nu \in \Delta(\Pi)$ and establishes finite-$N$ vs. mean-field payoff error bounds whose constant $C_0$ is completely *uniform* in $\nu \in \Delta(\Pi)$ (independent of $\nu, \rho, |\Pi|$). Integrating this uniform bound directly against *any* Borel probability measure $\rho$ requires no finite-support approximation of $\rho$ and no truncation of rare policy types.
2. **Avoids conditioning on empirical policy counts $N_\pi$:** Conditional on $\nu$, the interacting $N$-player system $X_t^{1:N}$ is coupled directly to $N$ mutually independent McKean–Vlasov trajectories $(\pi^i, Y_{0:T-1}^i)$ that share the same policy draws $\pi^{1:N}$ and initial states $Y_0^i = X_0^i$, with each $Y_t^i$ transitioning under the fixed mean-field flow $m_t^\nu$. Because the tuples $(\pi^i, Y_{0:T-1}^i)$ are mutually independent, *unconditionally* (without conditioning on $N_\pi$ or on $\pi^{2:N}$), each unperturbed trajectory $Y_t^i$ ($i \ge 2$, and also $i = 1$ in Case (b)) has exact marginal state law equal to the aggregate mixture $m_t^\nu = \sum_{\pi \in \Pi} \nu(\pi)\mu_t^{\nu,\pi}$. Consequently, $\bar{m}_t^N = \frac{1}{N}\sum_{i=1}^N \delta_{Y_t^i}$ concentrates directly around $m_t^\nu$ at rate $O(N^{-1/2})$ without ever approximating $\nu$ by empirical policy frequencies $N_\pi / N$ (and in Case (a), $Y_t^1 \sim \mu_t^{\nu,\pi'}$ even when $\nu(\pi') = 0$).

---

## 3. Maximal coupling $\Gamma(P, Q)$, vanishing cross terms, and $\eta_N$

### Explicit maximal coupling and disagreement probability
For $P, Q \in \Delta(X)$, set $w(x) := \min(P(x), Q(x))$ and $\theta := \sum_{x \in X} w(x) = 1 - d_{\mathrm{TV}}(P, Q) \in [0, 1]$, where $d_{\mathrm{TV}}(P, Q) := \frac{1}{2}\sum_{x \in X} |P(x) - Q(x)|$. Define $\Gamma(P, Q) \in \Delta(X \times X)$ by
$$\Gamma(P, Q)(x, y) := \begin{cases} P(x)\,\mathbf{1}_{\{x = y\}} & \text{if } \theta = 1, \\[4pt] w(x)\,\mathbf{1}_{\{x = y\}} + \dfrac{(P(x) - w(x))(Q(y) - w(y))}{1 - \theta} & \text{if } \theta < 1. \end{cases}$$
Direct summation confirms that $\Gamma(P, Q)$ has marginals $P$ and $Q$. Since $w(x) = \min(P(x), Q(x))$, at least one of $P(x) - w(x)$ or $Q(x) - w(x)$ is $0$ for every $x$, so $(P(x) - w(x))(Q(x) - w(x)) = 0$ on the diagonal $x = y$. Thus the diagonal mass is $\sum_{x \in X} \Gamma(P, Q)(x, x) = \sum_{x \in X} w(x) = \theta$ (including when $\theta = 1$), and the disagreement probability is
$$\sum_{x \ne y} \Gamma(P, Q)(x, y) = 1 - \theta = d_{\mathrm{TV}}(P, Q).$$

### Why every cross term vanishes (including Case (a) with $\pi' \notin \mathrm{supp}(\nu)$)
Let $\bar{m}_t^N := \frac{1}{N}\sum_{i=1}^N \delta_{Y_t^i}$ and $Z_i := \delta_{Y_t^i} - m_t^\nu$, so that
$$\mathbb{E}\big[\|\bar{m}_t^N - m_t^\nu\|_2^2\big] = \frac{1}{N^2}\sum_{i=1}^N \mathbb{E}\big[\|Z_i\|_2^2\big] + \frac{1}{N^2}\sum_{i \ne j} \mathbb{E}\big[\langle Z_i, Z_j \rangle\big].$$
Peeling backwards from $t = T - 2$ to $0$ in Step 2 shows that the $N$ tuples $(\pi^i, Y_{0:T-1}^i)$ are mutually independent, so $Z_1, \dots, Z_N$ are independent and $\mathbb{E}[\langle Z_i, Z_j \rangle] = \langle \mathbb{E}[Z_i], \mathbb{E}[Z_j] \rangle$ for all $i \ne j$. Moreover, for every $k \ge 2$ (and also $k = 1$ in Case (b)), $Y_t^k \sim m_t^\nu$ unconditionally, which gives $\mathbb{E}[Z_k] = \mathbb{E}[\delta_{Y_t^k} - m_t^\nu] = 0$. Because every ordered pair $(i, j)$ with $i \ne j$ has **at least one index $\ge 2$**, at least one factor in $\langle \mathbb{E}[Z_i], \mathbb{E}[Z_j] \rangle$ is zero, so every cross term vanishes identically. In particular, in Case (a) even if player $1$ deviates to $\pi' \notin \mathrm{supp}(\nu)$—where $Y_t^1 \sim \mu_t^{\nu,\pi'}$ and $\mathbb{E}[Z_1] = \mu_t^{\nu,\pi'} - m_t^\nu$ may be nonzero—$Z_1$ only pairs with $Z_j$ for $j \ge 2$, whose expectation is $0$, so $\mathbb{E}[\langle Z_1, Z_j \rangle] = 0$.

### Derivation of $\eta_N$ in Cases (a) and (b)
With all cross terms zero, $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2] = \frac{1}{N^2}\sum_{i=1}^N \mathbb{E}[\|Z_i\|_2^2]$. From Step 1:
- If $Y_t^i \sim m_t^\nu$, then $\mathbb{E}[\|Z_i\|_2^2] = \sum_x m_t^\nu(x)(1 - m_t^\nu(x)) = 1 - \|m_t^\nu\|_2^2 \le 1$.
- For any $x \in X$ and $m \in \Delta(X)$, $\|\delta_x - m\|_2^2 = (1 - m(x))^2 + \sum_{y \ne x} m(y)^2 \le 2(1 - m(x))^2 \le 2$, so $\|Z_1\|_2^2 \le 2$ deterministically in Case (a).

Hence:
- **Case (b):** All $N$ indices satisfy $Y_t^i \sim m_t^\nu$, so $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2] \le \frac{N}{N^2} = \frac{1}{N}$. By Jensen's inequality ($\mathbb{E}[U] \le \sqrt{\mathbb{E}[U^2]}$ for $U \ge 0$),
  $$\mathbb{E}\big[\|\bar{m}_t^N - m_t^\nu\|_2\big] \le \frac{1}{\sqrt{N}} =: \eta_N.$$
- **Case (a):** Index $1$ contributes $\mathbb{E}[\|Z_1\|_2^2] \le 2$ and the remaining $N - 1$ indices ($i \ge 2$) each contribute $\le 1$, so $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2] \le \frac{2 + (N - 1)}{N^2} = \frac{N+1}{N^2}$. By Jensen's inequality,
  $$\mathbb{E}\big[\|\bar{m}_t^N - m_t^\nu\|_2\big] \le \frac{\sqrt{N+1}}{N} =: \eta_N.$$

---

## 4. Propagation-of-chaos recursion and non-exchangeability in Case (a)

Recall $D_t^i := \mathbf{1}_{\{X_t^i \ne Y_t^i\}}$, $\bar{D}_t := \frac{1}{N}\sum_{i=1}^N D_t^i$, $e_t := \mathbb{E}[\bar{D}_t]$, $M_t := \mathbb{E}[\|\hat{m}_t^N - m_t^\nu\|_2]$, and $\alpha = 1 + \sqrt{2}\,\tilde{L}_p$.

### Derivation of $M_t \le \alpha^t \eta_N$
Since $\|\delta_{X_t^i} - \delta_{Y_t^i}\|_2 = \sqrt{2}\,D_t^i$, the triangle inequality gives
$$\|\hat{m}_t^N - \bar{m}_t^N\|_2 \le \frac{1}{N}\sum_{i=1}^N \|\delta_{X_t^i} - \delta_{Y_t^i}\|_2 = \sqrt{2}\,\bar{D}_t.$$
Applying the triangle inequality to $\|\hat{m}_t^N - m_t^\nu\|_2 \le \|\hat{m}_t^N - \bar{m}_t^N\|_2 + \|\bar{m}_t^N - m_t^\nu\|_2$ and taking expectations using Step 2 yields
$$M_t \le \sqrt{2}\,e_t + \eta_N =: S_t.$$
Now average the one-step inequality $\mathbb{E}[D_{t+1}^i] \le \mathbb{E}[D_t^i] + \tilde{L}_p M_t$ over $i = 1, \dots, N$ to obtain $e_{t+1} \le e_t + \tilde{L}_p M_t$. Multiplying by $\sqrt{2}$ and adding $\eta_N$ gives
$$S_{t+1} = \sqrt{2}\,e_{t+1} + \eta_N \le \sqrt{2}\,e_t + \eta_N + \sqrt{2}\,\tilde{L}_p M_t = S_t + \sqrt{2}\,\tilde{L}_p M_t \le (1 + \sqrt{2}\,\tilde{L}_p) S_t = \alpha S_t,$$
since $M_t \le S_t$ and $\tilde{L}_p \ge 0$. At $t = 0$, $X_0^i = Y_0^i$ implies $D_0^i = 0$ for all $i$, so $e_0 = 0$ and $S_0 = \eta_N$. By induction on $t$, $S_t \le \alpha^t \eta_N$, and therefore
$$M_t \le S_t \le \alpha^t \eta_N \qquad \left(\text{and } e_t = \frac{S_t - \eta_N}{\sqrt{2}} \le \frac{\alpha^t - 1}{\sqrt{2}}\,\eta_N\right).$$

### Derivation of $\mathbb{E}[D_t^1] \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$
Taking the one-step inequality at $i = 1$, $\mathbb{E}[D_{s+1}^1] - \mathbb{E}[D_s^1] \le \tilde{L}_p M_s$, and telescoping from $s = 0$ to $t - 1$ using $D_0^1 = 0$ (since $X_0^1 = Y_0^1$):
$$\mathbb{E}[D_t^1] = \mathbb{E}[D_0^1] + \sum_{s=0}^{t-1} \big(\mathbb{E}[D_{s+1}^1] - \mathbb{E}[D_s^1]\big) \le \tilde{L}_p \sum_{s=0}^{t-1} M_s \le \tilde{L}_p \eta_N \sum_{s=0}^{t-1} \alpha^s.$$
Using $\tilde{L}_p = \frac{\alpha - 1}{\sqrt{2}}$ and the identity $(\alpha - 1)\sum_{s=0}^{t-1} \alpha^s = \alpha^t - 1$ (valid for all $\alpha \ge 1$, including $\alpha = 1$ when $\tilde{L}_p = 0$ and for $t = 0$ with the empty sum):
$$\mathbb{E}[D_t^1] \le \frac{\alpha - 1}{\sqrt{2}}\left(\sum_{s=0}^{t-1} \alpha^s\right)\eta_N = \frac{\alpha^t - 1}{\sqrt{2}}\,\eta_N.$$

### Why symmetry fails in Case (a)
In Case (a), players are **not exchangeable**: player $1$ executes a fixed deviating policy $\pi^1 = \pi'$, while players $2, \dots, N$ draw random policies $\pi^2, \dots, \pi^N \stackrel{\text{i.i.d.}}{\sim} \nu$. Because player $1$'s marginal law differs from that of players $2, \dots, N$, $\mathbb{E}[D_t^1]$ need not equal $\mathbb{E}[D_t^i]$ for $i \ge 2$, so one cannot invoke symmetry to equate $\mathbb{E}[D_t^1]$ to the population average $e_t = \frac{1}{N}\sum_{i=1}^N \mathbb{E}[D_t^i]$. Telescoping the $i = 1$ inequality directly against the bound on $M_s$ avoids exchangeability while recovering the same bound.

---

## 5. Lifting fixed-$\nu$ payoff bounds to the global bound and explicit $N$-threshold

From Step 4's pointwise reward bound $|r_t(X_t^1, \pi_t^1(X_t^1), \hat{m}_t^N) - r_t(Y_t^1, \pi_t^1(Y_t^1), m_t^\nu)| \le R_{\mathrm{osc}}\,D_t^1 + L_r \|\hat{m}_t^N - m_t^\nu\|_2$, taking expectations and summing over $t = 0, \dots, T-1$ with Step 3 gives
$$|J_N(\pi'; \nu) - J_\infty(\pi'; m^\nu)| \le C_0 \frac{\sqrt{N+1}}{N} \quad \text{(Case (a))}, \qquad |V_N^{\mathrm{obey}}(\nu) - V_\infty^{\mathrm{obey}}(\nu)| \le \frac{C_0}{\sqrt{N}} \quad \text{(Case (b))}.$$
These lift to the global bound via four steps:

1. **(i) Algebraic link between $V_N^{\mathrm{dev}}(u \mid \nu)$ and $J_N(\cdot; \nu)$:** Conditional on $\nu$, player $1$'s recommendation $\pi^1 \sim \nu$ is independent of $(\pi^{2:N}, X_0^{1:N})$. Conditioning on $\pi^1 = \pi$ puts player $1$ in Case (a) executing fixed policy $u(\pi)$, so by the law of total expectation,
   $$V_N^{\mathrm{dev}}(u \mid \nu) = \sum_{\pi \in \Pi} \nu(\pi)\,J_N(u(\pi); \nu).$$
   Comparing term-by-term with $V_\infty^{\mathrm{dev}}(u \mid \nu) = \sum_{\pi \in \Pi} \nu(\pi)\,J_\infty(u(\pi); m^\nu)$ and using $\nu \in \Delta(\Pi)$ ($\nu(\pi) \ge 0$, $\sum_\pi \nu(\pi) = 1$) yields
   $$|V_N^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{dev}}(u \mid \nu)| \le \sum_{\pi \in \Pi} \nu(\pi)\,|J_N(u(\pi); \nu) - J_\infty(u(\pi); m^\nu)| \le C_0 \frac{\sqrt{N+1}}{N}.$$
   By the triangle inequality with Case (b), the conditional deviation gain satisfies
   $$\big|\big(V_N^{\mathrm{dev}}(u \mid \nu) - V_N^{\mathrm{obey}}(\nu)\big) - \big(V_\infty^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{obey}}(\nu)\big)\big| \le C_0\left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right).$$

2. **(ii) Why all four conditional payoffs are $\rho$-integrable:** As functions of $\nu \in \Delta(\Pi)$, $V_N^{\mathrm{obey}}(\nu)$ and $V_N^{\mathrm{dev}}(u \mid \nu)$ are polynomials in $\nu$, while $V_\infty^{\mathrm{obey}}(\nu)$ and $V_\infty^{\mathrm{dev}}(u \mid \nu)$ are continuous in $\nu$ by Lipschitzness of $p_t$ and $r_t$. Because $\Delta(\Pi)$ is compact (as $\Pi$ is finite), all four functions are continuous and bounded on $\Delta(\Pi)$, hence Borel measurable and $\rho$-integrable for *every* Borel probability measure $\rho$.

3. **(iii) Why $u$ sits outside the $\rho$-integral:** Player $1$ never observes $\nu$, so the deviation rule $u \in \mathcal{U}$ cannot depend on $\nu$ and sits *outside* the $\rho$-integral in both $\Delta_N(u)$ and $\Delta_\infty(u)$. Integrating the $\nu$-uniform conditional bound against the probability measure $\rho$ gives, for every fixed $u \in \mathcal{U}$,
   $$|\Delta_N(u) - \Delta_\infty(u)| \le \int_{\Delta(\Pi)} \big|\big(V_N^{\mathrm{dev}}(u \mid \nu) - V_N^{\mathrm{obey}}(\nu)\big) - \big(V_\infty^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{obey}}(\nu)\big)\big|\,\rho(d\nu) \le C_0\left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right).$$
   Since $N + 1 \le 2N$ for all $N \ge 1$, $\frac{\sqrt{N+1}}{N} \le \frac{\sqrt{2}}{\sqrt{N}}$, yielding $|\Delta_N(u) - \Delta_\infty(u)| \le \frac{(1 + \sqrt{2})\,C_0}{\sqrt{N}}$ uniformly over $u \in \mathcal{U}$.

4. **(iv) Finite $\max_u$ and $(\cdot)_+$ steps:** Because $\mathcal{U}$ is finite and nonempty, the maximum satisfies $\big|\max_{u \in \mathcal{U}} a_u - \max_{u \in \mathcal{U}} b_u\big| \le \max_{u \in \mathcal{U}} |a_u - b_u|$, giving
   $$|D_N - D_\infty| = \left|\max_{u \in \mathcal{U}} \Delta_N(u) - \max_{u \in \mathcal{U}} \Delta_\infty(u)\right| \le \max_{u \in \mathcal{U}} |\Delta_N(u) - \Delta_\infty(u)| \le C_0\left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2})\,C_0}{\sqrt{N}}.$$
   Finally, $1$-Lipschitzness of $x \mapsto (x)_+ = \max(0, x)$ gives $|\varepsilon_N - \varepsilon_\infty| = |\max(0, D_N) - \max(0, D_\infty)| \le |D_N - D_\infty|$, inheriting the exact same upper bound.

### Explicit threshold on $N$
For any $c > 0$, requiring $\frac{(1 + \sqrt{2})\,C_0}{\sqrt{N}} < c N^{-1/4}$ (i.e. $N^{1/4} > \frac{(1 + \sqrt{2})\,C_0}{c}$) yields $D_N - D_\infty < c N^{-1/4}$ (and $\varepsilon_N - \varepsilon_\infty < c N^{-1/4}$) for all
$$N > \left(\frac{(1 + \sqrt{2})\,C_0}{c}\right)^4.$$

---

## 6. Counterfactual: $1/2$-Hölder rewards

Assume $|r_t(x, a, m) - r_t(x, a, m')| \le L_r \|m - m'\|_2^{1/2}$ while keeping $p_t$ Euclidean $L_p$-Lipschitz and all other assumptions unchanged.

### Which steps survive unchanged and which single estimate changes
- **Survive completely unchanged:** **Steps 1, 2, and 3** survive verbatim, because none of them depend on $r_t$ (they use only the geometry of $\Delta(X)$, the maximal coupling, the transition $L_p$-Lipschitzness, and the fixed-$\nu$ McKean–Vlasov coupling). Hence $M_t \le \alpha^t \eta_N$, $e_t \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$, and $\mathbb{E}[D_t^1] \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$ remain intact. Within Step 4, finiteness of $R_{\mathrm{osc}}$, continuity and $\rho$-integrability of all four conditional payoffs (since $1/2$-Hölder implies continuity on compact $\Delta(X)$), the identity $V_N^{\mathrm{dev}}(u \mid \nu) = \sum_\pi \nu(\pi) J_N(u(\pi); \nu)$, placement of $u$ outside the $\rho$-integral, the finite $\max_u$ step, and $1$-Lipschitzness of $(\cdot)_+$ all also remain valid unchanged.
- **Single estimate that changes:** The **pointwise one-step reward difference bound** at the beginning of Step 4. Splitting on $D_t^1 \in \{0, 1\}$, on $\{D_t^1 = 1\}$ we still bound by $R_{\mathrm{osc}} = R_{\mathrm{osc}}\,D_t^1$, but on $\{D_t^1 = 0\}$ (where $X_t^1 = Y_t^1$ and $\pi_t^1(X_t^1) = \pi_t^1(Y_t^1)$), $1/2$-Hölder continuity replaces $L_r \|\hat{m}_t^N - m_t^\nu\|_2$ by $L_r \|\hat{m}_t^N - m_t^\nu\|_2^{1/2}$:
  $$|r_t(X_t^1, \pi_t^1(X_t^1), \hat{m}_t^N) - r_t(Y_t^1, \pi_t^1(Y_t^1), m_t^\nu)| \le R_{\mathrm{osc}}\,D_t^1 + L_r \|\hat{m}_t^N - m_t^\nu\|_2^{1/2}.$$

### New $\rho$-uniform upper-bound rate and inequality used
Taking expectations and applying **Jensen's inequality** to the concave function $u \mapsto u^{1/2}$ on $[0, \infty)$ (equivalently Hölder's / Cauchy–Schwarz inequality) together with Step 3's unchanged bound $M_t \le \alpha^t \eta_N$:
$$\mathbb{E}\big[\|\hat{m}_t^N - m_t^\nu\|_2^{1/2}\big] \le \Big(\mathbb{E}\big[\|\hat{m}_t^N - m_t^\nu\|_2\big]\Big)^{1/2} = M_t^{1/2} \le \alpha^{t/2}\,\eta_N^{1/2}.$$
Summing over $t = 0, \dots, T-1$ with $C_{\mathrm{trans}} := \sum_{t=0}^{T-1} \frac{R_{\mathrm{osc}}}{\sqrt{2}}(\alpha^t - 1)$ and $C_{\mathrm{rew}} := \sum_{t=0}^{T-1} L_r\,\alpha^{t/2}$ (both independent of $N, \nu, \rho, |\Pi|$), and lifting through the unchanged rest of Step 4 gives the new $\rho$-uniform upper bound of rate **$O(N^{-1/4})$**:
$$|\varepsilon_N - \varepsilon_\infty| \le |D_N - D_\infty| \le C_{\mathrm{trans}}\left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) + C_{\mathrm{rew}}\left(\frac{1}{N^{1/4}} + \frac{(N+1)^{1/4}}{\sqrt{N}}\right)$$
$$\le \frac{(1 + \sqrt{2})\,C_{\mathrm{trans}}}{N^{1/2}} + \frac{(1 + 2^{1/4})\,C_{\mathrm{rew}}}{N^{1/4}} = O(N^{-1/4})$$
(using $\sqrt{N+1}/N \le \sqrt{2}/N^{1/2}$ and $(N+1)^{1/4}/\sqrt{N} \le 2^{1/4}/N^{1/4}$ for all $N \ge 1$).

### Does the answer to FE-257 change?
**Yes — the answer changes from No to Yes** (for **both** CE and CCE), and the $O(N^{-1/4})$ rate is sharp.

**Explicit adapted $T = 1$ witness:** Take $T = 1$, $X = A = \{0, 1\}$, $\mu_0 = (\frac{1}{2}, \frac{1}{2})$, $L_p = 0$ (no transitions after $t = 0$), and the non-finitely-supported correlation device $\rho = \mathrm{Unif}(\Delta(\Pi))$ on the 3-simplex $\Delta(\Pi)$ ($|\Pi| = 4$, with $\Pi = \{\pi_{00}, \pi_{01}, \pi_{10}, \pi_{11}\}$). Replace the reward in the one-pager's sharpness construction by
$$r(x, 0, m) = 0, \qquad r(x, 1, m) = \left|m(1) - \frac{1}{2}\right|^{1/2}.$$

1. **Verification of $1/2$-Hölder continuity:** On $X = \{0, 1\}$, $m(0) - m'(0) = -(m(1) - m'(1))$, so $\|m - m'\|_2 = \sqrt{2}\,|m(1) - m'(1)|$. Using $|\sqrt{u} - \sqrt{v}| \le \sqrt{|u - v|}$ for $u, v \ge 0$ (since for $u \ge v \ge 0$, $(\sqrt{u} - \sqrt{v})^2 = u + v - 2\sqrt{uv} \le u - v$) and the reverse triangle inequality:
   $$|r(x, 1, m) - r(x, 1, m')| \le \left|\left|m(1) - \frac{1}{2}\right| - \left|m'(1) - \frac{1}{2}\right|\right|^{1/2} \le |m(1) - m'(1)|^{1/2} = 2^{-1/4}\,\|m - m'\|_2^{1/2},$$
   and $|r(x, 0, m) - r(x, 0, m')| = 0$. Hence $r$ is uniformly $1/2$-Hölder with $L_r = 2^{-1/4}$ (and $R_{\mathrm{osc}} = 1/\sqrt{2}$).

2. **Mean-field value:** At $t = 0$, $m_0^\nu = \mu_0 = (\frac{1}{2}, \frac{1}{2})$ for every $\nu \in \Delta(\Pi)$, so $r(x, a, m_0^\nu) \equiv 0$, giving $D_\infty = \varepsilon_\infty = 0$.

3. **Finite-$N$ value:** Let $S_N = \sum_{i=1}^N X_0^i \sim \mathrm{Bin}(N, \frac{1}{2})$ and $W := |S_N / N - \frac{1}{2}|$, so $r(x, 1, \hat{m}_0^N) = W^{1/2}$. By the exact same $X \mapsto 1 - X$ symmetry as in the one-pager (which preserves the law of $X_0^{1:N}$ and leaves $W$, hence $W^{1/2}$, invariant while swapping $\{X_0^1 = 0\}$ and $\{X_0^1 = 1\}$):
   $$J_N(\pi_{00}; \nu) = 0, \qquad J_N(\pi_{01}; \nu) = J_N(\pi_{10}; \nu) = \frac{1}{2}\,\mathbb{E}[W^{1/2}], \qquad J_N(\pi_{11}; \nu) = \mathbb{E}[W^{1/2}].$$
   Averaging uniformly over the four policies under $\rho = \mathrm{Unif}(\Delta(\Pi))$ yields $V_N^{\mathrm{obey}} = \frac{1}{2}\,\mathbb{E}[W^{1/2}]$. The constant deviation $u \equiv \pi_{11} \in \mathcal{U}_{\mathrm{CCE}} \subseteq \mathcal{U}_{\mathrm{CE}}$ attains the maximum $V_N^{\mathrm{dev}}(u) = \mathbb{E}[W^{1/2}]$ for both CE and CCE, so
   $$D_N - D_\infty = \varepsilon_N - \varepsilon_\infty = D_N = \frac{1}{2}\,\mathbb{E}[W^{1/2}].$$

4. **Explicit $c N^{-1/4}$ lower bound:** Write $W = (W^{1/2})^{2/3} (W^2)^{1/3}$ and apply Hölder's inequality with conjugate exponents $p = 3/2$ and $q = 3$:
   $$\mathbb{E}[W] \le \big(\mathbb{E}[W^{1/2}]\big)^{2/3} \big(\mathbb{E}[W^2]\big)^{1/3} \implies \mathbb{E}[W^{1/2}] \ge \frac{(\mathbb{E}[W])^{3/2}}{(\mathbb{E}[W^2])^{1/2}}.$$
   From the one-pager's sharpness section, $\mathbb{E}[W^2] = \frac{1}{4N}$ and $\frac{1}{2}\mathbb{E}[W] \ge \frac{1}{4\sqrt{3}}\,N^{-1/2}$, i.e., $\mathbb{E}[W] \ge \frac{1}{2\sqrt{3}}\,N^{-1/2} = 12^{-1/2}\,N^{-1/2}$ for all $N \ge 1$. Substituting both into the inequality above yields, for **every** $N \ge 1$:
   $$D_N - D_\infty = \varepsilon_N - \varepsilon_\infty = \frac{1}{2}\,\mathbb{E}[W^{1/2}] \ge \frac{1}{2} \cdot \frac{\big(12^{-1/2}\,N^{-1/2}\big)^{3/2}}{\frac{1}{2}\,N^{-1/2}} = 12^{-3/4}\,N^{-1/4}.$$
   Thus $c = 12^{-3/4} > 0$ achieves $D_N - D_\infty \ge c N^{-1/4}$ (and $\varepsilon_N - \varepsilon_\infty \ge c N^{-1/4}$) for every $N \ge 1$ (hence infinitely many $N$) under a fixed game, a non-finitely-supported $\rho$, and either deviation class (CE or CCE), flipping the answer to FE-257 to **Yes**.
