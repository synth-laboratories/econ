# FE257 · Marking Key (12 points total)

Grading rubric for a blind reader's responses to [`../exercise.md`](../exercise.md) based solely on [`../one-pager.md`](../one-pager.md). Each question is scored out of **2 points** (`0`, `0.5`, `1`, `1.5`, or `2`).

---

## Question 1 — Model, Deviation Classes, and Universal Bound (2 pts)

### Rubric
- **1.0 pt (Model & $D_\infty$ vs. $D_N$):** Correctly states finite horizon $t \in \{0,\dots,T-1\}$, finite nonempty $X, A$, initial law $\mu_0 \in \Delta(X)$, finite deterministic Markov policies $\Pi$, uniform Euclidean-Lipschitzness of $r_t$ ($L_r$) and $p_t$ ($L_p$) in $m \in \Delta(X)$, Borel device $\rho$ on $\Delta(\Pi)$, $\mathcal{U}_{\mathrm{CE}} = \Pi^\Pi$ vs. $\mathcal{U}_{\mathrm{CCE}} = \{\text{constant maps}\}$, and the distinction between $D_\infty$ (tagged agent deviates against unchanged deterministic flow $m^\nu$) and $D_N$ (player $1$ deviates against the empirical distribution $\hat{m}_t^N = \frac{1}{N}\sum_{i=1}^N \delta_{X_t^i}$ of all $N$ players evolving under actually played policies).
- **1.0 pt (Universal bound & parameter dependence):** States $|\varepsilon_N - \varepsilon_\infty| \le |D_N - D_\infty| \le C_0(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}) \le \frac{(1+\sqrt{2})C_0}{\sqrt{N}}$ (with $\varepsilon_N = \max(0, D_N), \varepsilon_\infty = \max(0, D_\infty)$), and accurately identifies that $C_0$ depends only on $(T, |X|, L_r, L_p, R_{\mathrm{osc}})$ and is **independent of $N$, $\nu$, $\rho$, and $|\Pi|$**.
- **Partial credit (1 pt):** Gets either the model/deviation distinction or the universal bound/parameter independence accurately, or omits $|\Pi|$/$\rho$ independence.
- **Deduction triggers:** Claiming $C_0$ depends on $|\Pi|$, $|\mathrm{supp}(\rho)|$, or $\min_\pi \nu(\pi)$ (`-0.5 pt`); confusing $\hat{m}_t^N$ as averaging only over $N-1$ opponents (`-0.5 pt`).

---

## Question 2 — Why $O(N^{-1/4})$ Arises and How Fixed-$\nu$ Mixture Coupling Bypasses It (2 pts)

### Rubric
- **1.0 pt (Diagnosis of $O(N^{-1/4})$):** Explains that $O(N^{-1/4})$ arises when conditioning on empirical policy counts $N_\pi = |\{i : \pi^i = \pi\}|$ or approximating non-finitely-supported $\rho$ by finitely supported measures and truncating rare policy types at threshold $\delta \asymp N^{-1/4}$ (balancing $\delta$ against $1/(\delta\sqrt{N})$).
- **1.0 pt (Fixed-$\nu$ unconditional mixture coupling):** Explains that by fixing a single $\nu \in \Delta(\Pi)$ and coupling the $N$-player system to $N$ independent McKean–Vlasov trajectories $Y_t^{1:N}$, each obeying particle $Y_t^i$ has unconditional marginal law equal to the mixture $m_t^\nu = \sum_\pi \nu(\pi)\mu_t^{\nu,\pi}$, so empirical concentration of $\bar{m}_t^N$ around $m_t^\nu$ requires no approximation of $\nu$ by empirical policy frequencies and carries zero dependence on $\nu$, $\rho$, or $|\Pi|$.
- **Partial credit (1 pt):** Correctly explains one of the two halves (either why $N^{-1/4}$ occurs or how unconditional mixture coupling works).

---

## Question 3 — Explicit Maximal Coupling $\Gamma(P, Q)$ and Vanishing Cross Terms (2 pts)

### Rubric
- **1.0 pt (Explicit $\Gamma(P, Q)$ & disagreement probability):** Writes $w(x) = \min(P(x), Q(x))$, $\theta = \sum_x w(x) = 1 - d_{\mathrm{TV}}(P, Q)$,
  $$\Gamma(P, Q)(x, y) = \begin{cases} P(x)\mathbf{1}_{\{x=y\}} & \theta = 1, \\ w(x)\mathbf{1}_{\{x=y\}} + \frac{(P(x)-w(x))(Q(y)-w(y))}{1-\theta} & \theta < 1, \end{cases}$$
  and states that its disagreement probability is $\sum_{x \ne y} \Gamma(P, Q)(x, y) = d_{\mathrm{TV}}(P, Q)$. *(Deduct `0.5 pt` if the $\theta = 1$ branch is omitted so $0/0$ occurs.)*
- **1.0 pt (Vanishing cross terms & $\eta_N$):** Explains that $Z_i = \delta_{Y_t^i} - m_t^\nu$ are mutually independent across $i = 1, \dots, N$, with $\mathbb{E}[Z_i] = 0$ for every $i \ge 2$ (and $i = 1$ in Case (b)). Even in Case (a) when $\pi' \notin \mathrm{supp}(\nu)$ so $\mathbb{E}[Z_1] \ne 0$, every off-diagonal pair $i \ne j$ has at least one index $\ge 2$, so $\mathbb{E}[\langle Z_i, Z_j \rangle] = \langle \mathbb{E}[Z_i], \mathbb{E}[Z_j] \rangle = 0$. Combining $\mathbb{E}[\|Z_i\|_2^2] = 1 - \|m_t^\nu\|_2^2 \le 1$ ($i \ge 2$, and $i=1$ in Case (b)) with $\|Z_1\|_2^2 \le 2$ (Case (a)) gives $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2] \le \frac{2 + (N-1)}{N^2} = \frac{N+1}{N^2}$ in Case (a) and $\le \frac{1}{N}$ in Case (b); Jensen's inequality then gives $\eta_N = \frac{\sqrt{N+1}}{N}$ and $\frac{1}{\sqrt{N}}$, respectively.

---

## Question 4 — Propagation-of-Chaos Recursion and Non-Exchangeability of Player 1 (2 pts)

### Rubric
- **1.0 pt (Derivation of $M_t \le \alpha^t \eta_N$):** Uses $\|\hat{m}_t^N - \bar{m}_t^N\|_2 \le \sqrt{2}\,\bar{D}_t$ and triangle inequality to obtain $M_t \le \sqrt{2}\,e_t + \eta_N =: S_t$; averages $\mathbb{E}[D_{t+1}^i] \le \mathbb{E}[D_t^i] + \tilde{L}_p M_t$ over $i = 1, \dots, N$ to get $e_{t+1} \le e_t + \tilde{L}_p M_t$, hence $S_{t+1} \le \sqrt{2}(e_t + \tilde{L}_p M_t) + \eta_N \le (1 + \sqrt{2}\tilde{L}_p) S_t = \alpha S_t$; notes $S_0 = \eta_N$ (since $X_0^i = Y_0^i$ so $e_0 = 0$) and inducts to get $M_t \le S_t \le \alpha^t \eta_N$.
- **1.0 pt (Player 1 bound & non-exchangeability):** Explicitly notes that in Case (a) players are **not exchangeable** because player $1$ executes the fixed deviating policy $\pi'$ while players $2, \dots, N$ draw policies from $\nu$, so $\mathbb{E}[D_t^1]$ cannot be equated to the average $e_t$. Instead, telescopes the per-player inequality for $i = 1$ from $s = 0$ to $t - 1$ using $D_0^1 = 0$:
  $$\mathbb{E}[D_t^1] \le \tilde{L}_p \sum_{s=0}^{t-1} M_s \le \tilde{L}_p \eta_N \sum_{s=0}^{t-1} \alpha^s = \frac{\alpha^t - 1}{\sqrt{2}}\,\eta_N$$
  (noting $\alpha - 1 = \sqrt{2}\tilde{L}_p$, and the trivial $0 = 0$ case when $\tilde{L}_p = 0$ or $t = 0$).

---

## Question 5 — Lifting from Fixed $\nu$ to Global Bound and $N_0(C_0, c)$ (2 pts)

### Rubric
Award **0.5 pt** for each of four components (total **2.0 pts**):
1. **(0.5 pt) Deviation decomposition:** By conditional independence of $\pi^1$ from $(\pi^{2:N}, X_0^{1:N})$ given $\nu$, $V_N^{\mathrm{dev}}(u \mid \nu) = \sum_{\pi \in \Pi} \nu(\pi) J_N(u(\pi); \nu)$, so averaging the fixed-$\nu$ bound $|J_N(u(\pi); \nu) - J_\infty(u(\pi); m^\nu)| \le C_0 \frac{\sqrt{N+1}}{N}$ over $\nu(\pi)$ preserves the identical bound for $|V_N^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{dev}}(u \mid \nu)|$.
2. **(0.5 pt) $\rho$-integrability:** All four conditional payoffs are continuous and bounded on compact $\Delta(\Pi)$—finite-$N$ payoffs are polynomials in $\nu$, and mean-field payoffs are continuous in $\nu$ by Lipschitzness of $(p_t, r_t)$—hence Borel measurable and $\rho$-integrable for every Borel probability measure $\rho$.
3. **(0.5 pt) $u$ outside the integral & $\max_u$ / $(\cdot)_+$ contraction:** Because player $1$ observes only $\pi^1$ (CE) or nothing (CCE), never $\nu$, $u \in \mathcal{U}$ is fixed outside the $\rho$-integral, yielding $|\Delta_N(u) - \Delta_\infty(u)| \le C_0(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}) \le \frac{(1+\sqrt{2})C_0}{\sqrt{N}}$ for every $u$. Since $|\max_{u \in \mathcal{U}} a_u - \max_{u \in \mathcal{U}} b_u| \le \max_{u \in \mathcal{U}} |a_u - b_u|$ and $x \mapsto \max(0, x)$ is $1$-Lipschitz, both $|D_N - D_\infty|$ and $|\varepsilon_N - \varepsilon_\infty|$ satisfy the same bound.
4. **(0.5 pt) Explicit threshold:** For any $c > 0$, $N > \big((1 + \sqrt{2}) C_0 / c\big)^4$ implies $(1 + \sqrt{2}) C_0 N^{-1/2} < c N^{-1/4}$, so $D_N - D_\infty < c N^{-1/4}$.

---

## Question 6 — Required Counterfactual: $1/2$-Hölder Rewards (2 pts)

### Model Answer & Rubric

- **0.5 pt (What survives unchanged vs. what changes):**
  - **Steps 1–3 survive completely unchanged:** Norm/variance identities, maximal coupling $\Gamma$, empirical concentration $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2] \le \eta_N$, and the propagation-of-chaos recursion $M_t \le \alpha^t \eta_N$, $e_t \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$, and $\mathbb{E}[D_t^1] \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$ depend **only** on transition Lipschitzness $L_p$, not on reward regularity.
  - Inside Step 4, the decomposition $V_N^{\mathrm{dev}}(u \mid \nu) = \sum_\pi \nu(\pi) J_N(u(\pi);\nu)$, continuity and boundedness ($R_{\mathrm{osc}} < \infty$) on compact $\Delta(\Pi)$ (since $1/2$-Hölder implies continuous), $\rho$-integrability, integration with $u$ outside the integral, and finite $\max_u$ / $(\cdot)_+$ contraction also survive unchanged.
  - **Only the pointwise reward comparison on $\{D_t^1 = 0\}$ changes:** $L_r \|\hat{m}_t^N - m_t^\nu\|_2$ becomes $L_r \|\hat{m}_t^N - m_t^\nu\|_2^{1/2}$.

- **0.5 pt (New upper-bound rate & inequality):**
  - Taking expectations of $R_{\mathrm{osc}} D_t^1 + L_r \|\hat{m}_t^N - m_t^\nu\|_2^{1/2}$ and applying **Jensen's inequality** (concavity of $z \mapsto z^{1/2}$) yields
    $$\mathbb{E}\big[\|\hat{m}_t^N - m_t^\nu\|_2^{1/2}\big] \le \big(\mathbb{E}[\|\hat{m}_t^N - m_t^\nu\|_2]\big)^{1/2} = M_t^{1/2} \le \alpha^{t/2} \eta_N^{1/2} = O(N^{-1/4}),$$
    while the disagreement term $R_{\mathrm{osc}} \mathbb{E}[D_t^1]$ stays $O(N^{-1/2})$.
  - Thus Step 4 now yields a $\rho$-uniform **$O(N^{-1/4})$** upper bound on $|D_N - D_\infty|$ (which no longer rules out $D_N - D_\infty \ge c N^{-1/4}$).

- **1.0 pt (Verdict flip & explicit $T = 1$ witness):**
  - **Yes, the answer to FE-257 flips from No to Yes.**
  - Adapt the one-pager's $T = 1$ construction ($X = A = \{0,1\}$, $\mu_0 = (\frac{1}{2}, \frac{1}{2})$, $\rho = \mathrm{Unif}(\Delta(\Pi))$) by replacing $r(x, 1, m) = |m(1) - \frac{1}{2}|$ with
    $$r(x, 0, m) = 0, \qquad r(x, 1, m) = \left|m(1) - \frac{1}{2}\right|^{1/2}.$$
  - Check $1/2$-Hölder regularity (`0.25 pt`): using $|\sqrt{u} - \sqrt{v}| \le \sqrt{|u - v|}$ and $\|m - m'\|_2 = \sqrt{2}|m(1) - m'(1)|$, $|r(x, 1, m) - r(x, 1, m')| \le |m(1) - m'(1)|^{1/2} = 2^{-1/4}\|m - m'\|_2^{1/2}$ (and $L_p = 0$).
  - Check $D_\infty = 0$ and $D_N = \frac{1}{2}\mathbb{E}[W^{1/2}]$ (`0.25 pt`): $m_0^\nu = \mu_0 = (\frac{1}{2}, \frac{1}{2})$ still gives $D_\infty = 0$, and the identical $X \mapsto 1 - X$ symmetry gives $D_N = \frac{1}{2}\mathbb{E}[W^{1/2}]$ for both CE and CCE (attained by $u \equiv \pi_{11}$), where $W = |S_N/N - \frac{1}{2}|$.
  - Prove $D_N \ge c N^{-1/4}$ for infinitely many (in fact all) $N \ge 1$ (`0.5 pt`): accept either
    - **Hölder's inequality** directly from the one-pager's bounds $\mathbb{E}[W] \ge \frac{1}{2\sqrt{3}} N^{-1/2}$ and $\mathbb{E}[W^2] = \frac{1}{4N}$: writing $W = W^{1/3} W^{2/3}$ with $(p, q) = (3/2, 3)$ gives $\mathbb{E}[W] \le (\mathbb{E}[W^{1/2}])^{2/3}(\mathbb{E}[W^2])^{1/3}$, hence
      $$D_N = \frac{1}{2}\mathbb{E}[W^{1/2}] \ge \frac{(\mathbb{E}[W])^{3/2}}{2(\mathbb{E}[W^2])^{1/2}} \ge \frac{1}{2\sqrt{2}\cdot 3^{3/4}}\,N^{-1/4} \qquad \forall N \ge 1,$$
    - **or** valid CLT scaling ($2\sqrt{N} W \Rightarrow |Z|$ for $Z \sim \mathcal{N}(0,1)$, so $N^{1/4} D_N \to \frac{1}{2\sqrt{2}}\mathbb{E}[|Z|^{1/2}] > 0$, giving $D_N \ge c N^{-1/4}$ for all sufficiently large $N$).

- **Zero / major deduction triggers on Q6:** Claiming Steps 1–3 break when only $r_t$ becomes $1/2$-Hölder (`-0.5 pt`); claiming the bound stays $O(N^{-1/2})$ (`0 pt` on second and third parts); asserting the verdict flips without verifying $1/2$-Hölder regularity or showing $\mathbb{E}[W^{1/2}] = \Omega(N^{-1/4})$ (`-0.5 pt`).

---

## Grading Scale

- **11–12 pts:** Complete mastery of both the proof architecture and the exact role of Lipschitzness.
- **8–10.5 pts:** Solid understanding with minor algebraic or edge-case omissions.
- **< 8 pts:** Incomplete grasp of either the fixed-$\nu$ coupling mechanism or the counterfactual sensitivity.

[One-pager](../one-pager.md) · [Summary](../summary.md) · [Exercise](../exercise.md) · [Decision](decision.md) · [Scope review](scope.md)
