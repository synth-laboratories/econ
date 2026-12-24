# FE279 Comprehension Check — Blind Reader Response

All answers below rely strictly on `one-pager.md`.

## 1. Setup, Axioms, Finiteness Restriction, and Omitted Regularity

- **State space:** A finite set $\Theta$.
- **Belief objects:**
  - $P$: the probability simplex over $\Theta$, including all boundary faces.
  - $R$: the set of Borel probability laws on $P$, equipped with the weak topology.
  - $T \subseteq R$: the set of point masses ($\delta_p$ for $p \in P$).
  - $b(\pi)$: the mean belief under $\pi \in R$ (i.e., $b(\pi) = \int_P q\,d\pi(q)$).
  - For a Polish-signal experiment $\sigma$ and prior $p \in P$, $H(\sigma,p) \in R$ denotes the induced posterior belief law.
- **Required axioms for an admissible cost $C : R \to [0,\infty)$:**
  1. **Nonnegativity and finiteness:** $0 \le C(\pi) < \infty$ for every $\pi \in R$.
  2. **Zero on point masses:** $C(\pi) = 0$ for every $\pi \in T$.
  3. **Non-triviality:** $C(\pi) > 0$ for some $\pi \in R$.
  4. **Identical-support prior invariance:** For every Polish-signal experiment $\sigma$ and any priors $p, p' \in P$ with $\mathrm{supp}(p) = \mathrm{supp}(p')$, $C(H(\sigma,p)) = C(H(\sigma,p'))$.
  5. **Fixed-point optimality ($\Psi(C) = C$):** For every $\pi \in R$,
     $$\Psi(C)(\pi) = \inf_{\Lambda} \left(C(\alpha) + \int C(\rho)\,d\Lambda(\rho)\right) = C(\pi),$$
     where the infimum runs over Borel probability laws $\Lambda$ on $R$ with first-round law $\alpha = b_\#\Lambda$ and terminal mixture $\beta = \int \rho\,d\Lambda(\rho)$ required to be a mean-preserving spread of $\pi$ (same mean $b(\beta) = b(\pi)$, and weakly higher expectation of every continuous convex function on $P$).
- **Finiteness restriction on $\Lambda$:** $\mathrm{supp}(\Lambda) \setminus T$ must be finite (outside the point masses $T$, $\Lambda$ is supported on finitely many second-round laws).
- **Omitted regularity assumptions:** Neither **continuity** nor **separability** of $C$ is assumed.

## 2. The Witness $C^*$ on $\Theta = \{1,2,3\}$

Recall $M(\pi) = \int h_{b(\pi)}(q)\,d\pi(q)$, where $h_p(q) = 1 - \min_{\theta \in \mathrm{supp}(p)} q(\theta)/p(\theta) \in [0,1]$ is continuous and convex on $P$. On $\Theta = \{1,2,3\}$, the witness is
$$C^*(\pi) = \begin{cases} 2M(\pi) & \text{if } |\mathrm{supp}(b(\pi))| = 3, \\ M(\pi) & \text{if } |\mathrm{supp}(b(\pi))| \le 2. \end{cases}$$
(This agrees identically with the general family $C_\lambda(\pi) = \lambda_{\mathrm{supp}(b(\pi))} M(\pi)$ for $\lambda_{\{1,2,3\}} = 2$, $\lambda_F = 1$ when $|F| = 2$, and $\lambda_F = 0$ on singletons, because $|\mathrm{supp}(b(\pi))| = 1$ implies $\pi = \delta_{e_\theta} \in T$ and hence $M(\pi) = 0$. Since these weights are nonnegative, zero on singletons, and not all zero, $C^*$ is admissible; moreover, because $\lambda_G \le \lambda_F$ for $G \subseteq F$ with $|G| \ge 2$, $C^*$ is even weakly lower semicontinuous.)

To see that no single $\lambda > 0$ satisfies $C^*(\pi) = \lambda M(\pi)$ for all $\pi \in R$, evaluate at
$$\pi_3 = \frac{1}{3}(\delta_{e_1} + \delta_{e_2} + \delta_{e_3}) \qquad \text{and} \qquad \pi_2 = \frac{1}{2}(\delta_{e_1} + \delta_{e_2}).$$
- $b(\pi_3) = (\tfrac{1}{3}, \tfrac{1}{3}, \tfrac{1}{3})$ has support $\{1,2,3\}$ (size $3$). Each vertex $e_i$ vanishes on the other two states in $\{1,2,3\}$, so $\min_{\theta \in \{1,2,3\}} e_i(\theta)/(1/3) = 0$ and $h_{b(\pi_3)}(e_i) = 1$. Hence $M(\pi_3) = 1$ and $C^*(\pi_3) = 2 \cdot 1 = 2$.
- $b(\pi_2) = (\tfrac{1}{2}, \tfrac{1}{2}, 0)$ has support $\{1,2\}$ (size $2$). Each vertex $e_1, e_2$ vanishes on the other state in $\{1,2\}$, so $\min_{\theta \in \{1,2\}} e_i(\theta)/(1/2) = 0$ and $h_{b(\pi_2)}(e_i) = 1$. Hence $M(\pi_2) = 1$ and $C^*(\pi_2) = 1 \cdot 1 = 1$.

If $C^* = \lambda M$ held for a single $\lambda > 0$, we would simultaneously need $\lambda = C^*(\pi_3)/M(\pi_3) = 2$ and $\lambda = C^*(\pi_2)/M(\pi_2) = 1$, a contradiction.

## 3. Upper Bound $\Psi(C_\lambda)(\pi) \le C_\lambda(\pi)$ and Subface Support Restriction

- **Upper bound:** Choose the degenerate law $\Lambda = \delta_\pi$ on $R$.
  - It is admissible: $\mathrm{supp}(\delta_\pi) \setminus T \subseteq \{\pi\}$ is finite; $\alpha = b_\#\delta_\pi = \delta_{b(\pi)} \in T$; and $\beta = \int \rho\,d\delta_\pi(\rho) = \pi$ is trivially a mean-preserving spread of $\pi$.
  - Since $C_\lambda$ vanishes on $T$, the objective value is $C_\lambda(\delta_{b(\pi)}) + \int C_\lambda(\rho)\,d\delta_\pi(\rho) = 0 + C_\lambda(\pi) = C_\lambda(\pi)$.
  - Taking the infimum over admissible $\Lambda$ yields $\Psi(C_\lambda)(\pi) \le C_\lambda(\pi)$.
- **Subface support restriction:** Fix $\pi \in R$ with mean $p = b(\pi)$ and support $F = \mathrm{supp}(p)$, and let $\Lambda$ be any admissible law with terminal mixture $\beta = \int \rho\,d\Lambda(\rho)$.
  - Because $\beta$ is a mean-preserving spread of $\pi$, $b(\beta) = p$, so $b(\beta)(\theta) = 0$ for every $\theta \notin F$.
  - Since $b(\beta)(\theta) = \int b(\rho)(\theta)\,d\Lambda(\rho)$ and $b(\rho)(\theta) \ge 0$ for all $\rho \in R$, we must have $b(\rho)(\theta) = 0$ for $\Lambda$-almost every $\rho$.
  - Because $\Theta \setminus F$ is finite, intersecting these finitely many full-measure sets shows that for $\Lambda$-almost every $\rho$, the mean $r = b(\rho)$ is supported on some subface $G = \mathrm{supp}(r) \subseteq F$. (By the same nonnegativity argument applied to $0 = r(\theta) = \int_P q(\theta)\,d\rho(q)$ for $\theta \notin G$, $\rho$-almost every posterior $q$ vanishes outside $G$, so $\rho$ itself is supported on the subface of $P$ with support contained in $G \subseteq F$.)

## 4. Lower Bound $\Psi(C_\lambda)(\pi) \ge C_\lambda(\pi)$: Same Face vs. Strict Subface

Fix $\pi$ with mean $p = b(\pi)$ and support $F = \mathrm{supp}(p)$, and any admissible $\Lambda$ with $\alpha = b_\#\Lambda$ and $\beta = \int \rho\,d\Lambda(\rho)$. Because $b(\alpha) = \int b(\rho)\,d\Lambda(\rho) = b(\beta) = p$ has support $F$, the first-round cost is $C_\lambda(\alpha) = \lambda_F \int h_p(b(\rho))\,d\Lambda(\rho)$. Writing $r = b(\rho)$ and $G = \mathrm{supp}(r) \subseteq F$ (which holds for $\Lambda$-a.e. $\rho$), the total cost is
$$C_\lambda(\alpha) + \int C_\lambda(\rho)\,d\Lambda(\rho) = \int \Big(\lambda_F h_p(r) + \lambda_G M(\rho)\Big)\,d\Lambda(\rho).$$

We bound the integrand pointwise for $\Lambda$-a.e. $\rho$ by $\lambda_F \int h_p(q)\,d\rho(q)$ in two cases:

| Case | Mechanism | Bound on $\lambda_F h_p(r) + \lambda_G M(\rho)$ | Requirement on $\lambda_G$ |
| --- | --- | --- | --- |
| $G = F$ (same face) | Set $a = \min_{\theta \in F} r(\theta)/p(\theta)$ and $u(q) = \min_{\theta \in F} q(\theta)/r(\theta)$. Both lie in $[0,1]$ (nonnegative, and $\sum_{\theta\in F} r(\theta) = \sum_{\theta\in F} p(\theta) = 1 \ge \sum_{\theta\in F} q(\theta)$). For all $\theta \in F$, $q(\theta)/p(\theta) = (r(\theta)/p(\theta))(q(\theta)/r(\theta)) \ge a\,u(q)$, so $h_p(q) \le 1 - a\,u(q)$. Since $(1-a)(1-u(q)) \ge 0$, we obtain $h_p(r) + h_r(q) = (1-a) + (1-u(q)) \ge 1 - a\,u(q) \ge h_p(q)$. | Integrating over $\rho$ gives $h_p(r) + M(\rho) \ge \int h_p\,d\rho$. Since $\lambda_G = \lambda_F \ge 0$, $\lambda_F h_p(r) + \lambda_G M(\rho) = \lambda_F(h_p(r) + M(\rho)) \ge \lambda_F \int h_p\,d\rho$. | Shares the weight $\lambda_F$ of face $F$ (both rounds jointly carry the bound). |
| $G \subsetneq F$ (strict subface) | Some $\theta_0 \in F$ has $r(\theta_0) = 0 < p(\theta_0)$, so $\min_{\theta \in F} r(\theta)/p(\theta) = 0$ and therefore $h_p(r) = 1$. | Since $h_p \le 1$ and $\lambda_G M(\rho) \ge 0$, the first-round term alone gives $\lambda_F h_p(r) + \lambda_G M(\rho) = \lambda_F + \lambda_G M(\rho) \ge \lambda_F \ge \lambda_F \int h_p\,d\rho$. | Any $\lambda_G \ge 0$ suffices. |

- **Why boundary saturation decouples $\lambda_G$ from $\lambda_F$:** When $G = F$, the first-round term $\lambda_F h_p(r)$ need not exceed $\lambda_F \int h_p\,d\rho$ on its own and relies on $\lambda_G M(\rho)$ (with matching weight $\lambda_G = \lambda_F$) to complete the bound. When $G \subsetneq F$, $h_p(r)$ saturates at its global upper bound $1$, so the first-round cost $\lambda_F$ alone already dominates $\lambda_F \int h_p\,d\rho$. Nothing is demanded of the second-round term $\lambda_G M(\rho)$ except nonnegativity, freeing $\lambda_G \ge 0$ to be chosen independently of $\lambda_F$ (smaller, equal, or larger).
- **Where the mean-preserving spread property is used:**
  1. Its **same-mean** requirement ($b(\beta) = p$) forces $\Lambda$-a.e. $\rho$ onto a subface $G \subseteq F$, identifies $b(\alpha) = p$ (so $C_\lambda(\alpha) = \lambda_F \int h_p(b(\rho))\,d\Lambda(\rho)$), and gives $\int h_p\,d\beta = M(\beta)$ after integrating over $\Lambda$:
     $$C_\lambda(\alpha) + \int C_\lambda(\rho)\,d\Lambda(\rho) \ge \lambda_F \int \left(\int h_p(q)\,d\rho(q)\right) d\Lambda(\rho) = \lambda_F \int h_p(q)\,d\beta(q) = \lambda_F M(\beta).$$
  2. Its **convex-order** requirement (weakly higher expectation for every continuous convex function) applies directly to the continuous convex function $h_p : P \to [0,1]$, yielding $\int h_p\,d\beta \ge \int h_p\,d\pi = M(\pi)$. Since $\lambda_F \ge 0$, this gives $\lambda_F M(\beta) \ge \lambda_F M(\pi) = C_\lambda(\pi)$.

Taking the infimum over admissible $\Lambda$ gives $\Psi(C_\lambda)(\pi) \ge C_\lambda(\pi)$, completing $\Psi(C_\lambda) = C_\lambda$.

## 5. Meet-Deficit Identity and Identical-Support Prior Invariance

Let $\sigma = (\sigma_\theta)_{\theta \in \Theta}$ be an experiment on a Polish signal space $S$, and let $p \in P$ have support $F = \mathrm{supp}(p)$.

1. **Dominating measure and Radon–Nikodym densities:** Define $\nu_F = \sum_{\theta \in F} \sigma_\theta$. Since $0 \le \sigma_\theta \le \nu_F$ for each $\theta \in F$, each $\sigma_\theta$ is absolutely continuous with respect to $\nu_F$, so Borel Radon–Nikodym densities $g_\theta = d\sigma_\theta/d\nu_F \ge 0$ exist and satisfy $\sum_{\theta \in F} g_\theta = 1$ $\nu_F$-a.e. Normalizing on the $\nu_F$-null set where the sum differs from $1$ ensures $\sum_{\theta \in F} g_\theta(s) = 1$ for every $s \in S$ while preserving $\sigma_\theta = g_\theta\,d\nu_F$.
2. **Marginal signal law and Bayes posterior:** The marginal signal law under $p$ is
   $$\mu_p = \sum_{\theta \in F} p(\theta)\sigma_\theta = Z_p\,\nu_F, \qquad Z_p(s) = \sum_{\theta \in F} p(\theta) g_\theta(s).$$
   Because $p(\theta) > 0$ for all $\theta \in F$ and $\sum_{\theta \in F} g_\theta(s) = 1$ everywhere, we have $Z_p(s) \ge \min_{\theta \in F} p(\theta) > 0$ for every $s \in S$. The Bayes posterior $q_p(s) \in P$ is therefore well-defined everywhere by
   $$q_p(s)(\theta) = \begin{cases} \dfrac{p(\theta) g_\theta(s)}{Z_p(s)} & \text{if } \theta \in F, \\ 0 & \text{if } \theta \notin F. \end{cases}$$
   It is a probability vector (nonnegative and summing to $1$), satisfies $\int_A q_p(s)(\theta)\,d\mu_p(s) = p(\theta)\sigma_\theta(A)$ for every Borel $A \subseteq S$ and $\theta \in F$ (and $0$ for $\theta \notin F$), and setting $A = S$ shows that the posterior law $H(\sigma,p) = (q_p)_\#\mu_p$ has mean $b(H(\sigma,p)) = p$.
3. **Cancellation of $Z_p$:** For every $s \in S$ and $\theta \in F$, $q_p(s)(\theta)/p(\theta) = g_\theta(s)/Z_p(s)$. Because $Z_p(s) > 0$ does not depend on $\theta$, it factors out of the minimum over $F$:
   $$h_p(q_p(s)) = 1 - \min_{\theta \in F} \frac{q_p(s)(\theta)}{p(\theta)} = 1 - \frac{1}{Z_p(s)} \min_{\theta \in F} g_\theta(s).$$
   Integrating against $d\mu_p = Z_p\,d\nu_F$ cancels $Z_p(s)$ (with $\int_S Z_p\,d\nu_F = \mu_p(S) = 1$):
   $$M(H(\sigma,p)) = \int_S h_p(q_p(s))\,Z_p(s)\,d\nu_F(s) = 1 - \int_S \min_{\theta \in F} g_\theta(s)\,d\nu_F(s).$$
4. **Identical-support prior invariance for $C_\lambda$:** For any two priors $p, p' \in P$ with the same support $F = \mathrm{supp}(p) = \mathrm{supp}(p')$:
   - Both $b(H(\sigma,p)) = p$ and $b(H(\sigma,p')) = p'$ have support $F$, so both incur the same face weight $\lambda_F$.
   - The measure $\nu_F$ and the normalized Radon–Nikodym densities $(g_\theta)_{\theta \in F}$ (unique $\nu_F$-a.e.) depend only on $\sigma$ and $F$, not on the positive values of $p$ or $p'$ on $F$. Hence $M(H(\sigma,p)) = 1 - \int_S \min_{\theta \in F} g_\theta(s)\,d\nu_F(s) = M(H(\sigma,p'))$.

   Therefore $C_\lambda(H(\sigma,p)) = \lambda_F M(H(\sigma,p)) = \lambda_F M(H(\sigma,p')) = C_\lambda(H(\sigma,p'))$.

## 6. Counterfactual: Flipped Weights $C_{\mathrm{flip}}$

Here $C_{\mathrm{flip}} = C_\lambda$ on $\Theta = \{1,2,3\}$ with $\lambda_{\{1,2,3\}} = 1$, $\lambda_F = 5$ for $|F| = 2$, and $\lambda_F = 0$ for $|F| = 1$.

- **Which required axioms still hold:** **All required admissibility axioms still hold**—finiteness (and nonnegativity, $C_{\mathrm{flip}} \in [0,5]$), vanishing on $T$, positivity somewhere (e.g., $C_{\mathrm{flip}}(\pi_3) = 1 > 0$), identical-support prior invariance, and $\Psi(C_{\mathrm{flip}}) = C_{\mathrm{flip}}$. The general proof for $C_\lambda$ requires only $\lambda_F \ge 0$ (with $\lambda_F = 0$ on singletons and not all zero), never monotonicity $\lambda_G \le \lambda_F$. (It also still fails to equal $\lambda M$ for a single $\lambda > 0$, since $C_{\mathrm{flip}}(\pi_3) = 1 \neq 5 = C_{\mathrm{flip}}(\pi_2)$.)
- **Why the two-round inequality survives when an interior belief splits onto a two-state face:** Suppose $p = b(\pi)$ has support $F = \{1,2,3\}$ ($\lambda_F = 1$) and a second-round law $\rho$ has mean $r = b(\rho)$ on a two-state face $G \subsetneq F$ ($\lambda_G = 5$). Because some $\theta_0 \in \{1,2,3\} \setminus G$ satisfies $r(\theta_0) = 0 < p(\theta_0)$, the first-round term saturates at $h_p(r) = 1$. Since $M(\rho) \ge 0$ and $h_p(q) \le 1$ on $P$,
  $$\lambda_F h_p(r) + \lambda_G M(\rho) = 1 + 5M(\rho) \ge 1 \ge \int h_p(q)\,d\rho(q) = \lambda_F \int h_p(q)\,d\rho(q).$$
  Increasing $\lambda_G$ from $1$ to $5$ only adds nonnegative second-round cost and cannot break the lower bound.
- **Which extra regularity property fails:** **Weak lower semicontinuity** fails (and therefore weak continuity fails as well).
- **Justification via $\pi_n = (1 - \frac{1}{n})\pi_2 + \frac{1}{n}\delta_{e_3}$ ($n \ge 2$):**
  1. **Weak convergence:** For every bounded continuous function $f : P \to \mathbb{R}$,
     $$\int f\,d\pi_n = \left(1 - \frac{1}{n}\right)\int f\,d\pi_2 + \frac{1}{n}f(e_3) \xrightarrow{n \to \infty} \int f\,d\pi_2,$$
     so $\pi_n \to \pi_2$ weakly in $R$.
  2. **Cost along the sequence:** For every $n \ge 2$, the mean is
     $$b(\pi_n) = \left(\frac{n-1}{2n},\; \frac{n-1}{2n},\; \frac{1}{n}\right),$$
     which has strictly positive coordinates and hence $|\mathrm{supp}(b(\pi_n))| = 3$, giving weight $\lambda_{\{1,2,3\}} = 1$. Because $\pi_n$ is supported exclusively on the vertices $\{e_1, e_2, e_3\}$ and each vertex omits two states of $\{1,2,3\}$, we have $h_{b(\pi_n)}(e_i) = 1$ for $i = 1,2,3$. Therefore $M(\pi_n) = 1$ and
     $$C_{\mathrm{flip}}(\pi_n) = 1 \cdot M(\pi_n) = 1 \qquad \text{for all } n \ge 2.$$
  3. **Cost at the limit:** At $\pi_2 = \frac{1}{2}(\delta_{e_1} + \delta_{e_2})$, the mean $b(\pi_2) = (\frac{1}{2}, \frac{1}{2}, 0)$ has support $\{1,2\}$ of size $2$ and $M(\pi_2) = 1$, so
     $$C_{\mathrm{flip}}(\pi_2) = 5 \cdot M(\pi_2) = 5.$$
  4. **Violation:** Thus
     $$\liminf_{n \to \infty} C_{\mathrm{flip}}(\pi_n) = 1 < 5 = C_{\mathrm{flip}}(\pi_2),$$
     contradicting weak lower semicontinuity ($\liminf C(\pi_n) \ge C(\pi)$ whenever $\pi_n \to \pi$ weakly).
