# FE-253 Blind Reader Response

---

## 1. Primitives, Exact Passage Probabilities (Proposition 1.2), and Headline Theorems

### Primitives of FE-253
- **Citizen space:** Citizens are uniformly distributed on the $k$-dimensional unit cube $[0, 1]^k$ equipped with $k$-dimensional Lebesgue measure $\lambda_k$.
- **Policy outcome process:** A proposed policy delivers outcome $f(x)$ to citizen $x \in [0, 1]^k$, where $\{f(x)\}_{x \in [0, 1]^k}$ is a Gaussian process with constant mean $\mu \in \mathbb{R}$, isotropic covariance $\operatorname{Cov}(f(x), f(y)) = \tau(\|x - y\|_2)$, and jointly measurable, integrable sample paths.
- **Admissible covariance kernel $\tau$:** A single dimension-independent function $\tau : [0, \infty) \to \mathbb{R}$ satisfying:
  1. $\tau \in C^2([0, \infty))$;
  2. $\tau(d) > 0$ for all $d \ge 0$, with $\tau(0) = 1$;
  3. weak convexity $\tau''(d) \ge 0$ for all $d \ge 0$;
  4. strictly negative finite derivative $-\infty < \tau'(d) < 0$ for all $d \ge 0$;
  5. asymptotic decay $\lim_{d \to \infty} \tau(d) = 0$;
  6. $\tau(\|\cdot\|_2)$ is a valid (positive semidefinite) covariance kernel on $[0, 1]^k$ for every $k \ge 1$.
- **Status quo and voting rule:** Fix a status quo payoff $v_0 > \mu$, and set $\Delta := v_0 - \mu > 0$, together with a fixed approval quota $q \in (0, 1]$. After observing public evidence $\mathcal{E}$, citizen $x \in [0, 1]^k$ votes for the policy if and only if $\mathbb{E}[f(x) \mid \mathcal{E}] \ge v_0$. The policy passes if and only if the approving mass satisfies
  $$\lambda_k\bigl(\{x \in [0, 1]^k : \mathbb{E}[f(x) \mid \mathcal{E}] \ge v_0\}\bigr) \;\ge\; q.$$
- **Advocate's ex ante commitment:** Before observing outcomes, an advocate commits to reveal truthfully either:
  - the **population statistic** $\bar{f} := \int_{[0, 1]^k} f(y)\,dy$, yielding ex ante passage probability $P_k^{\mathrm{stat}}(q)$; or
  - a **single anecdote** $(x_0, f(x_0))$ for a pre-selected citizen $x_0 \in [0, 1]^k$, yielding ex ante passage probability $P_k^{\mathrm{anec}}(x_0; q)$.

### Derivation of Exact Passage Probabilities (Lemma 1.1 & Proposition 1.2)
Let $\Phi_{\mathcal{N}}(z) := \frac{1}{\sqrt{2\pi}}\int_{-\infty}^z e^{-t^2/2}\,dt$ denote the standard normal CDF.

**Step 1: Joint Gaussianity (Lemma 1.1).** Since $\tau$ is weakly convex on $[0, \infty)$ with $\tau(0) = 1$ and $-\infty < \tau'(0) < 0$, we have $1 - \tau(d) \le |\tau'(0)|\,d$ for all $d \ge 0$, whence $\mathbb{E}[(f(x) - f(y))^2] = 2(1 - \tau(\|x - y\|_2)) \le 2|\tau'(0)|\,\|x - y\|_2$. Using uniform continuity of $\tau(\|\cdot\|_2)$ on $[0, 1]^{2k}$ and joint measurability (or Kolmogorov's continuity theorem for Gaussian increments), the Riemann sums $n^{-k}\sum_j f(j/n)$ converge to $\bar{f}$ in $L^2$. Because $L^2$ limits of jointly Gaussian random variables remain jointly Gaussian, every pair $(f(x), \bar{f})$ is bivariate normal with $\mathbb{E}[\bar{f}] = \mu$ and strictly positive covariances (as $\tau > 0$):
$$c_k(x) := \operatorname{Cov}(f(x), \bar{f}) = \int_{[0, 1]^k} \tau(\|x - y\|_2)\,dy > 0, \qquad \sigma_k^2 := \operatorname{Var}(\bar{f}) = \iint_{[0, 1]^k \times [0, 1]^k} \tau(\|x - y\|_2)\,dx\,dy > 0.$$

**Step 2: Statistic passage probability.** Define the upper $q$-quantile of $c_k$:
$$c_k^{(q)} := \sup\bigl\{t \in \mathbb{R} : \lambda_k(\{x \in [0, 1]^k : c_k(x) \ge t\}) \ge q\bigr\}.$$
Setting $Z := (\bar{f} - \mu)/\sigma_k \sim \mathcal{N}(0, 1)$, bivariate normality yields
$$\mathbb{E}[f(x) \mid \bar{f}] = \mu + \frac{c_k(x)}{\sigma_k} Z.$$
Citizen $x$ approves if and only if $c_k(x) Z \ge \Delta \sigma_k$. Since $c_k(x) > 0$ and $\Delta \sigma_k > 0$:
- When $Z \le 0$, no citizen approves, so the policy fails (as $q > 0$).
- When $Z > 0$, citizen $x$ approves if and only if $c_k(x) \ge \Delta \sigma_k / Z$.

Consider the survival function $F_{\mathrm{stat}}(t) := \lambda_k(\{x \in [0, 1]^k : c_k(x) \ge t\})$. It is nonincreasing, and by continuity from above of the finite measure $\lambda_k$ (if $t_n \uparrow t$, then $\{c_k \ge t_n\} \downarrow \{c_k \ge t\}$), it is left-continuous. Therefore, the supremum $c_k^{(q)}$ is attained ($F_{\mathrm{stat}}(c_k^{(q)}) \ge q$), and $F_{\mathrm{stat}}(t) \ge q \iff t \le c_k^{(q)}$. Moreover, because $c_k$ is continuous and strictly positive on compact $[0, 1]^k$, $c_k^{(q)} \ge \min_{x \in [0, 1]^k} c_k(x) > 0$. Consequently, the policy passes if and only if $Z > 0$ and $\Delta \sigma_k / Z \le c_k^{(q)}$, i.e., $Z \ge \Delta \sigma_k / c_k^{(q)}$, yielding
$$P_k^{\mathrm{stat}}(q) \;=\; \mathbb{P}\!\left(Z \ge \frac{\Delta \sigma_k}{c_k^{(q)}}\right) \;=\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta \sigma_k}{c_k^{(q)}}\right).$$

**Step 3: Single-anecdote passage probability.** For $x_0 \in [0, 1]^k$, define the $q$-mass Euclidean ball radius around $x_0$:
$$r_k(x_0; q) := \inf\bigl\{r \ge 0 : \lambda_k(B_2(x_0, r) \cap [0, 1]^k) \ge q\bigr\}, \qquad B_2(x_0, r) := \{x \in \mathbb{R}^k : \|x - x_0\|_2 \le r\}.$$
Since $\operatorname{Var}(f(x_0)) = \tau(0) = 1$, $W := f(x_0) - \mu \sim \mathcal{N}(0, 1)$, and bivariate normality gives
$$\mathbb{E}[f(x) \mid f(x_0)] = \mu + \tau(\|x - x_0\|_2) W.$$
The ball-volume function $V_{x_0}(r) := \lambda_k(B_2(x_0, r) \cap [0, 1]^k)$ is continuous (Euclidean spheres have $\lambda_k$-measure zero) and strictly increasing from $0$ to $1$ on $[0, \max_{x \in [0, 1]^k}\|x - x_0\|_2]$ (since $[0, 1]^k$ is convex with nonempty interior). Hence $r_k(x_0; q) > 0$ is the unique radius satisfying $V_{x_0}(r_k(x_0; q)) = q$. Because $\tau > 0$ is continuous and strictly decreasing:
- If $W \ge \Delta / \tau(r_k(x_0; q))$, then for every $x \in B_2(x_0, r_k(x_0; q)) \cap [0, 1]^k$ we have $\tau(\|x - x_0\|_2) W \ge \tau(r_k(x_0; q)) W \ge \Delta$, so the approving mass is at least $V_{x_0}(r_k(x_0; q)) = q$ (passage).
- If $W < \Delta / \tau(r_k(x_0; q))$, then for $W \le 0$ no citizen approves; for $0 < W < \Delta / \tau(r_k(x_0; q))$, every $x$ with $\|x - x_0\|_2 \ge r_k(x_0; q)$ satisfies $\tau(\|x - x_0\|_2) W \le \tau(r_k(x_0; q)) W < \Delta$ and votes no. Thus the approving set is strictly contained inside the open ball of radius $r_k(x_0; q)$ (in fact inside a strictly smaller closed ball by continuity of $\tau$), so its mass is strictly less than $V_{x_0}(r_k(x_0; q)) = q$ (failure).

Therefore, passage holds if and only if $W \ge \Delta / \tau(r_k(x_0; q))$, giving
$$P_k^{\mathrm{anec}}(x_0; q) \;=\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\tau(r_k(x_0; q))}\right).$$
*(Note: this characterization requires only that $\tau > 0$ be continuous and strictly decreasing, and remains exact for constant $\tau \equiv 1$ as well.)*

### Independence from $(\mu, v_0)$ and Reduction to Effective Signal Scales
Because $\Delta = v_0 - \mu > 0$, the function $s \mapsto 1 - \Phi_{\mathcal{N}}(\Delta / s)$ is continuous and strictly increasing on $(0, \infty)$. Continuity and strict monotonicity commute with taking suprema over $x_0 \in [0, 1]^k$, so
$$\sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\sup_{x_0 \in [0, 1]^k} \tau(r_k(x_0; q))}\right),$$
and hence
$$P_k^{\mathrm{stat}}(q) > \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q) \;\iff\; \frac{c_k^{(q)}}{\sigma_k} > \sup_{x_0 \in [0, 1]^k} \tau\bigl(r_k(x_0; q)\bigr).$$
Neither side of the right-hand inequality depends on $\mu$ or $v_0$, so the comparison is completely independent of $(\mu, v_0)$ whenever $v_0 > \mu$.

### Headline Theorems
1. **`FE253.fe253_q_eq_one` (Unanimous quota, every dimension $k \ge 1$):** For every admissible $(\mu, v_0, \tau)$ with $v_0 > \mu$, every dimension $k \ge 1$, every probability space $(\Omega, P)$ carrying a Gaussian process $f$ on $[0, 1]^k$ with mean $\mu$ and covariance $\tau(\|\cdot\|_2)$, and any conditional-expectation versions $m_{\mathrm{stat}}$ (given $\bar{f}$) and $m_{\mathrm{anec}}(x_0)$ (given $f(x_0)$ for $x_0 \in [0, 1]^k$),
   $$\sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; 1) \;<\; P_k^{\mathrm{stat}}(1).$$
   Thus $k_0 = 1$ suffices universally at $q = 1$.

2. **`FE253.fe253_main` (Arbitrary fixed quota $q \in (0, 1]$, high-dimensional dominance):** For every admissible $(\mu, v_0, \tau)$ with $v_0 > \mu$ and every fixed quota $q \in (0, 1]$, there exists a finite threshold $k_0 = k_0(q, \tau) \ge 1$ such that for every $k \ge k_0$ (and any probability space, Gaussian process $f$ on $[0, 1]^k$ with mean $\mu$ and kernel $\tau$, and conditional-expectation versions as above),
   $$\sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q) \;<\; P_k^{\mathrm{stat}}(q),$$
   without assuming a unique crossover or a particular optimal anecdote location. *(In fact, the proof establishes this for every continuous isotropic covariance kernel valid in all dimensions with $\tau(0) = 1$ and $\lim_{d \to \infty}\tau(d) = 0$, without requiring convexity of $\tau$.)*

---

## 2. Center Optimality (Lemma 2.1) and Schoenberg Representation (Lemma 3.1)

### Proof of Center Optimality (Lemma 2.1)
Let $\mathbf{m}_k := (\frac{1}{2}, \dots, \frac{1}{2}) \in [0, 1]^k$ be the center of the unit cube. We prove that
$$V_{x_0}(r) := \lambda_k\bigl(B_2(x_0, r) \cap [0, 1]^k\bigr) \;\le\; \lambda_k\bigl(B_2(\mathbf{m}_k, r) \cap [0, 1]^k\bigr) =: V_{\mathbf{m}_k}(r)$$
for all $x_0 \in [0, 1]^k$ and $r \ge 0$ by replacing the coordinates of $x_0$ with $\frac{1}{2}$ one at a time.

Fix an index $i \in \{1, \dots, k\}$ and all other coordinates $y_{-i} \in [0, 1]^{k-1}$, and let $\rho^2 := r^2 - \sum_{j \ne i}(y_j - x_{0,j})^2$. For any choice $u \in [0, 1]$ of the $i$-th center coordinate, the 1D slice of the intersected ball at $y_{-i}$ is $\{y_i \in [0, 1] : (y_i - u)^2 \le \rho^2\}$.
- If $\rho^2 < 0$, this slice is empty (length $0$) for every $u \in [0, 1]$.
- If $\rho \ge 0$, the slice is $[0, 1] \cap [u - \rho, u + \rho]$, whose 1D Lebesgue length is
  $$L(u, \rho) \;=\; \max\bigl(0,\, \min(1, u + \rho) - \max(0, u - \rho)\bigr).$$
  Because $[0, 1] \cap [u - \rho, u + \rho]$ is a subset of both $[0, 1]$ (length $1$) and $[u - \rho, u + \rho]$ (length $2\rho$), we have $L(u, \rho) \le \min(1, 2\rho)$. At $u = \frac{1}{2}$, the interval $[\frac{1}{2} - \rho, \frac{1}{2} + \rho]$ covers $[0, 1]$ whenever $\rho \ge \frac{1}{2}$ (giving length $1$) and lies wholly inside $[0, 1]$ whenever $0 \le \rho < \frac{1}{2}$ (giving length $2\rho$), so
  $$L(u, \rho) \;\le\; \min(1, 2\rho) \;=\; L(\tfrac{1}{2}, \rho) \qquad \forall u \in [0, 1].$$

Integrating both sides over $y_{-i} \in [0, 1]^{k-1}$ by Fubini's theorem shows that replacing $x_{0,i}$ by $\frac{1}{2}$ weakly increases the intersected ball volume. Iterating over $i = 1, \dots, k$ yields $V_{x_0}(r) \le V_{\mathbf{m}_k}(r)$ for all $r \ge 0$.

**Deduction of center optimality:** Since $V_{x_0}(r) \le V_{\mathbf{m}_k}(r)$ for every $r \ge 0$, $\{r \ge 0 : V_{x_0}(r) \ge q\} \subseteq \{r \ge 0 : V_{\mathbf{m}_k}(r) \ge q\}$. Taking infima gives $r_k(x_0; q) \ge r_k(\mathbf{m}_k; q) =: r_k$. Because $\tau$ is strictly decreasing (indeed nonincreasing suffices), $\tau(r_k(x_0; q)) \le \tau(r_k)$ for all $x_0 \in [0, 1]^k$, with equality at $x_0 = \mathbf{m}_k$. Since $s \mapsto 1 - \Phi_{\mathcal{N}}(\Delta / s)$ is strictly increasing on $(0, \infty)$,
$$\sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q) \;=\; P_k^{\mathrm{anec}}(\mathbf{m}_k; q) \;=\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\tau(r_k)}\right).$$
Hence the target strict dominance reduces to proving $c_k^{(q)} > \sigma_k \cdot \tau(r_k)$.

### Proof of Schoenberg Representation and Spectral Formulas (Lemma 3.1)
**Step 1: Isometric cube embedding $[0, R]^d \hookrightarrow [0, 1]^{d R^2}$.** Fix any dimension $d \ge 1$, any finite collection of points $y^{(1)}, \dots, y^{(m)} \in \mathbb{R}^d$, and any real weights $a_1, \dots, a_m \in \mathbb{R}$. Choose a translation vector $v \in \mathbb{R}^d$ and an integer $R \ge 1$ large enough that $z^{(j)} := y^{(j)} + v \in [0, R]^d$ for all $j = 1, \dots, m$. Set $k := d R^2$ and define $x^{(j)} \in [0, 1]^k$ by concatenating $R^2$ identical copies of $\frac{1}{R} z^{(j)} \in [0, 1]^d$. Then all pairwise Euclidean distances are preserved identically:
$$\|x^{(i)} - x^{(j)}\|_2^2 \;=\; R^2 \left\|\frac{1}{R} z^{(i)} - \frac{1}{R} z^{(j)}\right\|_2^2 \;=\; \|z^{(i)} - z^{(j)}\|_2^2 \;=\; \|y^{(i)} - y^{(j)}\|_2^2.$$
Because $\tau(\|\cdot\|_2)$ is positive semidefinite on $[0, 1]^k$,
$$\sum_{i, j = 1}^m a_i a_j \tau\bigl(\|y^{(i)} - y^{(j)}\|_2\bigr) \;=\; \sum_{i, j = 1}^m a_i a_j \tau\bigl(\|x^{(i)} - x^{(j)}\|_2\bigr) \;\ge\; 0.$$
Thus $\tau(\|\cdot\|_2)$ is radially positive semidefinite on $\mathbb{R}^d$ for every $d \ge 1$.

**Step 2: Schoenberg–Bernstein theorem and $\nu(\{0\}) = 0$.** By the Schoenberg–Bernstein theorem, a continuous radial kernel $\tau(\|x - y\|_2)$ is positive semidefinite on every $\mathbb{R}^d$ ($d \ge 1$) if and only if there exists a unique finite nonnegative Borel measure $\nu$ on $[0, \infty)$ such that
$$\tau(d) \;=\; \int_{[0, \infty)} e^{-s d^2}\,d\nu(s) \qquad \forall d \ge 0.$$
Evaluating at $d = 0$ gives $\nu([0, \infty)) = \tau(0) = 1$, so $\nu$ is a Borel probability measure on $[0, \infty)$. Moreover, as $d \to \infty$, we have $0 \le e^{-s d^2} \le 1$ (dominated by the $\nu$-integrable constant $1$) and $e^{-s d^2} \to \mathbf{1}_{\{0\}}(s)$ pointwise for every $s \in [0, \infty)$. By the Dominated Convergence Theorem,
$$\nu(\{0\}) \;=\; \int_{[0, \infty)} \mathbf{1}_{\{0\}}(s)\,d\nu(s) \;=\; \lim_{d \to \infty} \int_{[0, \infty)} e^{-s d^2}\,d\nu(s) \;=\; \lim_{d \to \infty} \tau(d) \;=\; 0.$$
Therefore $\nu((0, \infty)) = 1$, and $\tau(d) = \int_{(0, \infty)} e^{-s d^2}\,d\nu(s)$ for all $d \ge 0$.

**Step 3: 1D spectral primitives and exact representations.** For $s \ge 0$ and $u \in [0, 1]$, define
$$\psi_s(u) := \int_0^1 e^{-s(u - v)^2}\,dv, \qquad M_s := \int_0^1 \psi_s(u)\,du = \iint_{[0, 1]^2} e^{-s(u - v)^2}\,du\,dv = \mathbb{E}[e^{-s D}],$$
where $D := (U - V)^2$ for independent $U, V \sim \mathrm{Unif}[0, 1]$ (with $\mathbb{E}[D] = \frac{1}{6}$, $\mathbb{E}[D^2] = \frac{1}{15}$, $\operatorname{Var}(D) = \frac{7}{180}$). Since $e^{-s\|x - y\|_2^2} = \prod_{i=1}^k e^{-s(x_i - y_i)^2} > 0$, Tonelli's theorem exchanges the integrals over $[0, 1]^k$ and $(0, \infty)$ to yield:
$$c_k(x) \;=\; \int_{(0, \infty)} \left(\prod_{i=1}^k \psi_s(x_i)\right) d\nu(s), \qquad \sigma_k^2 \;=\; \int_{(0, \infty)} M_s^k\,d\nu(s), \qquad \tau(r_k) \;=\; \int_{(0, \infty)} e^{-s r_k^2}\,d\nu(s).$$

---

## 3. Decreasing-Ratio Association Lemma (Lemma 5.2) and Unanimous Quota $q = 1$ (Theorem 4.2)

### Statement and Proof of Lemma 5.2 (Decreasing-Ratio Association Lemma)
**Lemma 5.2.** *Let $S$ be a real-valued random variable, and let $f, g > 0$ be bounded measurable functions such that both $g$ and $h := f / g$ are nonincreasing (with $h$ bounded, which holds automatically on any domain with a finite left endpoint or on $\mathbb{R}$ when $f, g$ are bounded and $h$ is nonincreasing on that domain). Then*
$$\mathbb{E}[f(S)] \cdot \bigl(\mathbb{E}[g(S)^2]\bigr)^{1/2} \;\le\; \mathbb{E}\bigl[f(S)\,g(S)\bigr].$$

*Proof.* Since $g > 0$ is nonincreasing, $g^2$ is also nonincreasing. Because both $g^2$ and $h$ are nonincreasing, for two independent copies $S_1, S_2$ of $S$ we have $\bigl(g(S_1)^2 - g(S_2)^2\bigr)\bigl(h(S_1) - h(S_2)\bigr) \ge 0$ everywhere. Expanding and taking expectations yields Chebyshev's association inequality:
$$\mathbb{E}[g(S)^2]\,\mathbb{E}[h(S)] \;\le\; \mathbb{E}\bigl[g(S)^2 h(S)\bigr] \;=\; \mathbb{E}\bigl[f(S) g(S)\bigr].$$
Next, factor $f = (g\sqrt{h}) \cdot \sqrt{h}$ and apply Cauchy–Schwarz:
$$\bigl(\mathbb{E}[f(S)]\bigr)^2 \;\le\; \mathbb{E}\bigl[g(S)^2 h(S)\bigr]\,\mathbb{E}[h(S)] \;=\; \mathbb{E}\bigl[f(S) g(S)\bigr]\,\mathbb{E}[h(S)].$$
Multiplying both sides by $\mathbb{E}[g(S)^2] > 0$ and substituting Chebyshev's inequality gives
$$\bigl(\mathbb{E}[f(S)]\bigr)^2\,\mathbb{E}[g(S)^2] \;\le\; \mathbb{E}\bigl[f(S) g(S)\bigr]\cdot\bigl(\mathbb{E}[g(S)^2]\,\mathbb{E}[h(S)]\bigr) \;\le\; \bigl(\mathbb{E}[f(S) g(S)]\bigr)^2.$$
Taking positive square roots completes the proof. $\blacksquare$

*(Monotonicity of the ratio $h = f/g$ is essential: if $f, g > 0$ are strictly decreasing but $f/g$ is increasing, the inequality can fail.)*

### Coordinate Factorization and Pointwise 1D Bound
For $s > 0$ and $u \in [0, 1]$, set $w := |u - \frac{1}{2}| \in [0, \frac{1}{2}]$ and substitute $v = \frac{1}{2} + t$ ($t \in [-\frac{1}{2}, \frac{1}{2}]$):
$$\psi_s(\tfrac{1}{2} \pm w) = \int_{-1/2}^{1/2} e^{-s(t \mp w)^2}\,dt = e^{-s w^2}\int_{-1/2}^{1/2} e^{-s t^2} e^{\pm 2 s w t}\,dt = e^{-s w^2}\phi_s(w),$$
where the odd $\sinh(2swt)$ term integrates to $0$ by symmetry of $e^{-st^2}$ on $[-\frac{1}{2}, \frac{1}{2}]$, leaving
$$\phi_s(w) := \int_{-1/2}^{1/2} e^{-s t^2}\cosh(2 s w t)\,dt.$$
Notice that $\phi_s(0) = \psi_s(\frac{1}{2})$, $\phi_s(\frac{1}{2}) = e^{s/4}\psi_s(0)$, and
$$\phi_s'(w) = 2s \int_{-1/2}^{1/2} t\,e^{-s t^2}\sinh(2 s w t)\,dt = 4s \int_0^{1/2} t\,e^{-s t^2}\sinh(2 s w t)\,dt > 0 \qquad \forall w \in (0, \tfrac{1}{2}],$$
so $\phi_s$ is strictly increasing on $[0, \frac{1}{2}]$.

**Pointwise 1D inequality $\sqrt{M_s}\,e^{-s/4} < \psi_s(0)$ for all $s > 0$:** By symmetry of $\psi_s$ around $\frac{1}{2}$, strict monotonicity of $\phi_s$ on $[0, \frac{1}{2}]$, and $\cosh(s t) \ge 1$,
$$M_s \;=\; 2\int_0^{1/2} e^{-s w^2}\phi_s(w)\,dw \;<\; \phi_s(\tfrac{1}{2})\cdot 2\int_0^{1/2} e^{-s w^2}\,dw \;=\; \phi_s(\tfrac{1}{2})\int_{-1/2}^{1/2} e^{-s t^2}\,dt \;\le\; \phi_s(\tfrac{1}{2})\int_{-1/2}^{1/2} e^{-s t^2}\cosh(s t)\,dt \;=\; \phi_s(\tfrac{1}{2})^2.$$
Taking square roots and multiplying by $e^{-s/4} > 0$ yields
$$\sqrt{M_s}\,e^{-s/4} \;<\; \phi_s(\tfrac{1}{2})\,e^{-s/4} \;=\; \psi_s(0) \qquad \forall s > 0.$$

### Strict Decrease of $e^{-s k / 4} / M_s^{k/2}$ via $h_0(s) < \frac{1}{6}$
Define the tilted mean
$$h_0(s) := -\frac{d}{ds}\log M_s = \frac{\mathbb{E}[D e^{-s D}]}{\mathbb{E}[e^{-s D}]}.$$
At $s = 0$, $h_0(0) = \mathbb{E}[D] = \frac{1}{6}$. Differentiating with respect to $s$ yields
$$h_0'(s) = -\frac{\mathbb{E}[D^2 e^{-s D}]\mathbb{E}[e^{-s D}] - (\mathbb{E}[D e^{-s D}])^2}{(\mathbb{E}[e^{-s D}])^2} = -\operatorname{Var}_s(D) < 0,$$
where $\operatorname{Var}_s(D) > 0$ is the variance of the non-degenerate random variable $D$ under the exponentially tilted law $d\mathbb{Q}_s \propto e^{-s D}\,d\mathbb{P}$. Hence $h_0(s) < h_0(0) = \frac{1}{6}$ for all $s > 0$.

Now set $f(s) := e^{-s k / 4}$ and $g(s) := M_s^{k/2}$ on $(0, \infty)$. Both $f, g$ are bounded in $(0, 1]$, $g$ is strictly decreasing (since $M_s' = -\mathbb{E}[D e^{-s D}] < 0$), and the ratio $h(s) := f(s)/g(s) = e^{-s k / 4}/M_s^{k/2}$ satisfies
$$\frac{d}{ds}\log h(s) \;=\; -\frac{k}{4} + \frac{k}{2} h_0(s) \;<\; -\frac{k}{4} + \frac{k}{12} \;=\; -\frac{k}{6} \;<\; 0 \qquad \forall s > 0.$$
Thus $h$ is strictly decreasing on $(0, \infty)$ (and bounded in $(0, 1]$, since $\lim_{s\downarrow 0} h(s) = 1$).

### Proof of Theorem 4.2 ($q = 1$, every $k \ge 1$)
For every $s > 0$, $\psi_s'(u) = e^{-s u^2} - e^{-s(1 - u)^2}$ is positive on $(0, \frac{1}{2})$ and negative on $(\frac{1}{2}, 1)$, so $\psi_s(x_i) \ge \psi_s(0) = \psi_s(1)$ for all $x_i \in [0, 1]$. Consequently, $c_k(x)$ is minimized at the corners of the cube, giving
$$c_k^{(1)} \;=\; \min_{x \in [0, 1]^k} c_k(x) \;=\; c_k(\mathbf{0}) \;=\; \int_{(0, \infty)} \psi_s(0)^k\,d\nu(s).$$
Meanwhile, the $q = 1$ ball radius around $\mathbf{m}_k$ is the corner distance $r_k = r_k(\mathbf{m}_k; 1) = \max_{x \in [0, 1]^k}\|x - \mathbf{m}_k\|_2 = \frac{\sqrt{k}}{2}$, so $r_k^2 = \frac{k}{4}$ and $\tau(r_k) = \int_{(0, \infty)} e^{-s k / 4}\,d\nu(s)$.

Applying Lemma 5.2 under the probability measure $\nu$ on $(0, \infty)$ with $f(s) = e^{-s k / 4}$ and $g(s) = M_s^{k/2}$, and then applying the strict pointwise bound $\sqrt{M_s}\,e^{-s/4} < \psi_s(0)$ (strict on all of $(0, \infty)$, which has full $\nu$-measure $1$), we obtain for every $k \ge 1$:
$$\sigma_k \cdot \tau(r_k) \;=\; \left(\int_{(0, \infty)} f(s)\,d\nu(s)\right)\left(\int_{(0, \infty)} g(s)^2\,d\nu(s)\right)^{1/2} \;\le\; \int_{(0, \infty)} \bigl(\sqrt{M_s}\,e^{-s/4}\bigr)^k\,d\nu(s) \;<\; \int_{(0, \infty)} \psi_s(0)^k\,d\nu(s) \;=\; c_k^{(1)}.$$
By Proposition 1.2 and Lemma 2.1, $P_k^{\mathrm{stat}}(1) > \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; 1)$ holds in every dimension $k \ge 1$. $\blacksquare$

---

## 4. Interior Quotas $q \in (0, 1)$: Universal Spectral Bounds, Empirical Lower Bound, and Concentration

### Geometric-Mean Spectral Factor and Universal 1D Inequalities (Lemma 5.1, U1–U5)
Define the geometric-mean spectral factor $\Phi(s) > 0$ by
$$\log \Phi(s) := 2\int_0^{1/2} \log\phi_s(w)\,dw \;=\; \frac{s}{12} + \int_0^1 \log\psi_s(u)\,du$$
(the second equality follows from $\int_0^1 \log\psi_s(u)\,du = 2\int_0^{1/2}(-s w^2 + \log\phi_s(w))\,dw = -\frac{s}{12} + \log\Phi(s)$). With universal constants $c_1 := \frac{1}{3000}$ and $c_4 := \frac{7}{180 e}$ (independent of $k, q, \nu$), every $s > 0$ satisfies:

- **(U1)** $U_1(s) := \log\Phi(s) - \frac{1}{2}\log M_s = T_1(s) - G_1(s) \ge c_1\min(s^2, s)$, where
  $$T_1(s) := \frac{s}{12} + \frac{1}{2}\log M_s \quad \bigl(\text{increasing, with } T_1(s) \ge \tfrac{7}{360}(s - 1 + e^{-s})\bigr), \qquad G_1(s) := \log M_s - \int_0^1 \log\psi_s(u)\,du.$$
  In `Solution.lean`, `spectral_U1` certifies (U1) analytically across regimes:
  1. *Small-$s$ regime* $(0, \frac{7}{5}]$: an analytic Taylor/variance bound comparing $G_1(s) \le \frac{s^2 e^{s/2}}{360}$ against $T_1(s) \ge \frac{7}{360}\bigl(\frac{s^2}{2} - \frac{s^3}{6} + \frac{s^4}{24} - \frac{s^5}{120}\bigr)$;
  2. *Mid-interval regimes* $[\frac{7}{5}, \frac{33}{20}]$, $[\frac{33}{20}, 2]$, and $[2, 3]$: three compact rational interval certificates using a $\frac{3}{4}$-secant upper bound on $G_1$ and alternating Taylor bounds on $M_s$;
  3. *Large-$s$ tail* $[3, \infty)$: an analytic linear-growth bound combining $T_1(s) \ge \frac{7}{360}(s - 1)$ with the secant cap on $G_1$ derived from $\psi_s(0) > \frac{1}{2}\psi_s(\frac{1}{2})$.
  *(An equivalent 4-regime certification uses symmetric Poincaré + Popoviciu bounds on $G_1$ and a 3-piece Jensen bound on $M_s$.)*
- **(U2)** $\frac{s}{12} + \log\Phi(s) = U_1(s) + \bigl(\frac{s}{12} + \frac{1}{2}\log M_s\bigr) > U_1(s) \ge c_1\min(s^2, s)$, since strict Jensen gives $M_s = \mathbb{E}[e^{-s D}] > e^{-s\mathbb{E}[D]} = e^{-s/6}$.
- **(U3)** $0 < \log\phi_s(\frac{1}{2}) - \log\phi_s(0) \le \frac{1}{4}\min(s^2, s)$ (positivity from strict increase of $\phi_s$; upper bound from $\cosh(s t) \le e^{s^2 t^2/2} \le e^{s^2/8}$ for $|t| \le \frac{1}{2}$, giving $\le \frac{1}{8}s^2 \le \frac{1}{4}s^2$, and $\phi_s(\frac{1}{2}) = e^{s/4}\psi_s(0) < e^{s/4}\psi_s(\frac{1}{2}) = e^{s/4}\phi_s(0)$, giving $\le \frac{1}{4}s$).
- **(U4)** $\frac{1}{6} - h_0(s) \ge c_4\min(s, 1)$ (since $D \in [0, 1]$ implies $M_u \le 1$ and $e^{-u D} \ge e^{-u}$, so $\operatorname{Var}_u(D) = \inf_a \frac{\mathbb{E}[(D-a)^2 e^{-u D}]}{M_u} \ge e^{-u}\operatorname{Var}(D) = \frac{7}{180} e^{-u}$; integrating $-h_0'(u) = \operatorname{Var}_u(D)$ over $[0, \min(s, 1)]$ gives $\frac{1}{6} - h_0(s) \ge \frac{7}{180 e}\min(s, 1) = c_4\min(s, 1)$).
- **(U5)** $-\frac{s}{12} \le \frac{1}{2}\log M_s \le -\frac{s}{12} + \frac{s^2}{60}$ (lower bound by Jensen; upper bound from $e^{-x} \le 1 - x + \frac{x^2}{2}$ for $x \ge 0$ and $1 + y \le e^y$ with $\mathbb{E}[D] = \frac{1}{6}$ and $\mathbb{E}[D^2] = \frac{1}{15}$, yielding $M_s \le 1 - \frac{s}{6} + \frac{s^2}{30} \le e^{-s/6 + s^2/30}$).

### Simultaneous Empirical Lower Bound on $c_k^{(q)}$
Let $X \sim \mathrm{Unif}([0, 1]^k)$, so $W_i := |X_i - \frac{1}{2}| \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}[0, \frac{1}{2}]$ with population CDF $t \mapsto 2t$. Define the empirical CDF and the good empirical event:
$$G_k(t; x) := \frac{1}{k}\sum_{i=1}^k \mathbf{1}\bigl\{|x_i - \tfrac{1}{2}| \le t\bigr\}, \qquad B_k := \left\{x \in [0, 1]^k : \sup_{t \in [0, 1/2]} |G_k(t; x) - 2t| \le \varepsilon_k\right\}.$$
On a uniform grid of $m_k$ points in $[0, \frac{1}{2}]$ with spacing $\frac{1}{2 m_k} \le \frac{1}{4}\varepsilon_k$, monotonicity of $G_k(\cdot; x)$ and $2t$ reduces control of the supremum over $[0, \frac{1}{2}]$ to control at the grid points. Fixing $\varepsilon_k := \frac{1}{1500} = 2 c_1$ and $m_k := 3000$, Chebyshev's inequality plus a union bound over the grid yields $\lambda_k(B_k^c) \le \delta_k := \frac{2.7 \times 10^{10}}{k} \to 0$ (alternatively, $\varepsilon_k = k^{-1/3}$ with Hoeffding gives exponentially decaying $\delta_k \to 0$).

For any $C^1$ nondecreasing function $g$ on $[0, \frac{1}{2}]$, writing $g(w) = g(\frac{1}{2}) - \int_0^{1/2} g'(t)\mathbf{1}\{w \le t\}\,dt$ and averaging over $w_i = |x_i - \frac{1}{2}|$ versus $2\,dw$ gives the exact FTC / integration-by-parts identity:
$$\frac{1}{k}\sum_{i=1}^k g(w_i) - 2\int_0^{1/2} g(w)\,dw \;=\; \int_0^{1/2} g'(t)\bigl(2t - G_k(t; x)\bigr)\,dt.$$
Applying this to $g(w) = \log\phi_s(w)$ (which has $g'(t) \ge 0$), every $x \in B_k$ satisfies, simultaneously for **all** $s > 0$,
$$\frac{1}{k}\sum_{i=1}^k \log\phi_s(w_i) \;\ge\; \log\Phi(s) - \varepsilon_k\int_0^{1/2} (\log\phi_s)'(t)\,dt \;=\; \log\Phi(s) - \varepsilon_k\bigl(\log\phi_s(\tfrac{1}{2}) - \log\phi_s(0)\bigr) \;=:\; \log\Phi_{\varepsilon_k}(s).$$
Whenever $q + \delta_k < 1$, set $\tilde{r}_k := r_k(\mathbf{m}_k; q + \delta_k) \ge r_k$ and $A_k := B_2(\mathbf{m}_k, \tilde{r}_k) \cap [0, 1]^k$. Then $\lambda_k(A_k \cap B_k) \ge \lambda_k(A_k) - \lambda_k(B_k^c) \ge (q + \delta_k) - \delta_k = q$. For every $x \in A_k \cap B_k$ and every $s > 0$, the coordinate factorization yields
$$\prod_{i=1}^k \psi_s(x_i) \;=\; e^{-s\|x - \mathbf{m}_k\|_2^2}\prod_{i=1}^k \phi_s(w_i) \;\ge\; e^{-s\tilde{r}_k^2}\Phi_{\varepsilon_k}(s)^k \;=:\; F_k(s).$$
Integrating against $\nu$ shows $c_k(x) \ge \int_{(0, \infty)} F_k(s)\,d\nu(s)$ on the set $A_k \cap B_k$ of mass at least $q$; by definition of $c_k^{(q)}$,
$$c_k^{(q)} \;\ge\; \int_{(0, \infty)} F_k(s)\,d\nu(s).$$

### Chebyshev Ball-Radius Bound and Efron–Stein Poincaré Quantile Continuity
Write $\|X - \mathbf{m}_k\|_2^2 = \sum_{i=1}^k (X_i - \frac{1}{2})^2$, a sum of $k$ i.i.d. terms each with mean $\frac{1}{12}$ and variance $\frac{1}{180}$, so $\mathbb{E}[\|X - \mathbf{m}_k\|_2^2] = \frac{k}{12}$ and $\operatorname{Var}(\|X - \mathbf{m}_k\|_2^2) = \frac{k}{180}$.

1. **Chebyshev radius concentration:** Set $K_q := \max\bigl(\sqrt{\frac{1}{90 q}}, \sqrt{\frac{1}{90(1 - q)}}\bigr)$, so $\frac{1}{180 K_q^2} \le \frac{1}{2}\min(q, 1 - q)$. By Chebyshev's inequality,
   $$\mathbb{P}\!\left(\left|\|X - \mathbf{m}_k\|_2^2 - \frac{k}{12}\right| \ge K_q\sqrt{k}\right) \;\le\; \frac{k/180}{K_q^2 k} \;=\; \frac{1}{180 K_q^2} \;\le\; \frac{1}{2}\min(q, 1 - q).$$
   Thus $\mathbb{P}(\|X - \mathbf{m}_k\|_2^2 \le \frac{k}{12} - K_q\sqrt{k}) \le \frac{q}{2} < q$ and $\mathbb{P}(\|X - \mathbf{m}_k\|_2^2 \le \frac{k}{12} + K_q\sqrt{k}) \ge 1 - \frac{1 - q}{2} > q$, directly giving
   $$\left|r_k^2 - \frac{k}{12}\right| \;\le\; K_q\sqrt{k} \qquad \forall k \ge 1.$$

2. **Quantile continuity via Efron–Stein Poincaré:** For any $h > 0$, define the clamped shell ramp
   $$\varphi(x) := \min\!\left(1,\, \max\!\left(0,\, \frac{\|x - \mathbf{m}_k\|_2^2 - r_k^2}{h}\right)\right).$$
   Let $A := \{\|x - \mathbf{m}_k\|_2^2 \le r_k^2\}$ ($\lambda_k(A) = q$, $\varphi = 0$), $B := \{\|x - \mathbf{m}_k\|_2^2 > r_k^2 + h\}$ ($\lambda_k(B) = 1 - q_h$ where $q_h := V_{\mathbf{m}_k}(\sqrt{r_k^2 + h})$, $\varphi = 1$), and $E := \{r_k^2 < \|x - \mathbf{m}_k\|_2^2 \le r_k^2 + h\}$ ($\lambda_k(E) = q_h - q$).
   - *Variance lower bound:* Let $m := \mathbb{E}[\varphi]$. Splitting $\operatorname{Var}(\varphi) \ge \int_A m^2 + \int_B (1 - m)^2 = q m^2 + (1 - q_h)(1 - m)^2$: if $m \le \frac{1}{2}$ then $(1 - m)^2 \ge \frac{1}{4}$ gives $\operatorname{Var}(\varphi) \ge \frac{1}{4}(1 - q_h) \ge \frac{1}{4} q(1 - q_h)$; if $m \ge \frac{1}{2}$ then $m^2 \ge \frac{1}{4}$ gives $\operatorname{Var}(\varphi) \ge \frac{1}{4} q \ge \frac{1}{4} q(1 - q_h)$. In both cases, $\operatorname{Var}(\varphi) \ge \frac{1}{4} q(1 - q_h)$.
   - *Variance upper bound:* Holding $x_{-i}$ fixed and varying $x_i \in [0, 1]$, $\varphi$ depends on $x_i$ only through $w^2 = (x_i - \frac{1}{2})^2$ and changes only on the interval $w \in [t_1, t_2] \subseteq [0, \frac{1}{2}]$ where the 1D slice meets the shell $E$. Since $t_1 + t_2 \le 1$, for all $u, v \in [0, 1]$ we have $|\varphi(x^{(i, u)}) - \varphi(x^{(i, v)})| \le \frac{t_2^2 - t_1^2}{h} \le \frac{t_2 - t_1}{h}$. Using $t_2 - t_1 \le \frac{1}{2}$ and $\lambda_1(E_{\text{slice}}) = 2(t_2 - t_1) \ge t_2 - t_1$, the conditional variance along coordinate $i$ satisfies
     $$\operatorname{Var}_i(\varphi) \;\le\; \frac{(t_2 - t_1)^2}{h^2} \;\le\; \frac{t_2 - t_1}{2 h^2} \;\le\; \frac{1}{2 h^2}\lambda_1(E_{\text{slice}}).$$
     Applying the Efron–Stein Poincaré inequality $\operatorname{Var}(\varphi) \le \sum_{i=1}^k \mathbb{E}[\operatorname{Var}_i(\varphi)]$ on $[0, 1]^k$ gives
     $$\frac{1}{4} q(1 - q_h) \;\le\; \operatorname{Var}(\varphi) \;\le\; \frac{k}{2 h^2}\lambda_k(E) \;=\; \frac{k}{2 h^2}(q_h - q).$$
   - *Closing the quantile shift:* Setting $h := \sqrt{\frac{2 k \delta_k}{q(1 - q - \delta_k)}}$ (when $q + \delta_k < 1$) forces $q_h \ge q + \delta_k$, since $q_h < q + \delta_k$ would imply the contradiction
     $$\frac{1}{4} q(1 - q - \delta_k) \;<\; \frac{1}{4} q(1 - q_h) \;\le\; \frac{k}{2 h^2}(q_h - q) \;<\; \frac{k}{2 h^2}\delta_k \;=\; \frac{1}{4} q(1 - q - \delta_k).$$
     By strict monotonicity of $V_{\mathbf{m}_k}$, $V_{\mathbf{m}_k}(\sqrt{r_k^2 + h}) = q_h \ge q + \delta_k = V_{\mathbf{m}_k}(\tilde{r}_k)$ implies $\tilde{r}_k^2 \le r_k^2 + h$. Therefore,
     $$0 \;\le\; \tilde{r}_k^2 - r_k^2 \;=\; \gamma_k\sqrt{k} \;\le\; \sqrt{\frac{2 k \delta_k}{q(1 - q - \delta_k)}}, \qquad \gamma_k := \frac{\tilde{r}_k^2 - r_k^2}{\sqrt{k}} \;\le\; \sqrt{\frac{2 \delta_k}{q(1 - q - \delta_k)}} \;\xrightarrow{k \to \infty}\; 0,$$
     so $\tilde{r}_k^2 - r_k^2 = o(\sqrt{k})$.

---

## 5. Three-Region Spectral Assembly, Cross-Term Bounds, and Finite-$k$ Non-Monotonicity

### Acyclic Constant Selection
Set $c_0 := \frac{c_1}{2} = \frac{1}{6000}$. Since $\varepsilon_k \le 2 c_1$, inequalities (U1)–(U3) immediately give, for all $s > 0$,
$$\log\Phi_{\varepsilon_k}(s) - \frac{1}{2}\log M_s \;\ge\; c_0\min(s^2, s), \qquad \frac{s}{12} + \log\Phi_{\varepsilon_k}(s) \;\ge\; c_0\min(s^2, s).$$
Fix constants in strict acyclic order:
1. **$M = M(q) \ge 1$:** choose $M$ satisfying $M > \frac{2 K_q}{c_4}$ and $e^{-c_0 M^2 / 8} \le \frac{1}{10}$.
2. **$(C(q), \kappa)$:** set $C(q) := \frac{(K_q + 1)^2}{4 c_0}$ and $\kappa := \min\bigl(e^{-C(q)},\, \exp(-1 - K_q M - \frac{M^2}{60})\bigr) > 0$.
3. **$\eta = \eta(q, M, \nu) \in (0, 1]$:** using $\nu(\{0\}) = 0 \implies \lim_{\eta \downarrow 0}\nu((0, \eta]) = 0$, choose $\eta$ so that $\frac{\sqrt{\nu((0, \eta])}\,e^{C(q)/2}}{2\sqrt{\kappa}} \le \frac{1}{10}$.
4. **$k_0 = k_0(q, M, \eta, \nu) \ge 1$:** choose $k_0$ so that for all $k \ge k_0$:
   - $q + \delta_k < 1$ and $s_k := M k^{-1/2} < \eta$;
   - $\gamma_k \le \min\bigl(1,\, \frac{1}{M},\, \frac{c_0 M}{8}\bigr)$;
   - $\sqrt{k} \ge \max\bigl(M,\, \frac{2 K_q}{c_4},\, \frac{2(K_q + 1)}{c_0 \eta}\bigr)$;
   - $\frac{\sqrt{\nu((0, s_k])}}{\kappa} \le \frac{1}{10}$ (using $\nu((0, s_k]) \to 0$);
   - $-\frac{M}{24}\sqrt{k} + \frac{M^2}{60} + 1 \le -\frac{c_0}{8} M^2$;
   - $\frac{e^{-c_0 \eta^2 k / 4}}{2\sqrt{\kappa}} \le \frac{1}{10}$.

### Three-Region Partition and Pointwise Bounds (P1)–(P4)
For $k \ge k_0$, partition $(0, \infty)$ into $I_1 := (0, s_k]$, $J_2 := (s_k, \eta]$, and $J_3 := (\eta, \infty)$, with $I_2 := J_2 \cup J_3 = (s_k, \infty)$. For any measurable $E \subseteq (0, \infty)$, write
$$S_E := \int_E M_s^k\,d\nu(s), \qquad A_E := \int_E e^{-s r_k^2}\,d\nu(s), \qquad C_E := \int_E F_k(s)\,d\nu(s),$$
and abbreviate $S_j, A_j, C_j$ for $E = I_j$ ($j = 1, 2$). Four pointwise bounds hold:
- **(P1)** For all $s > 0$, $\log\frac{F_k(s)}{e^{-2 s r_k^2}} = k(\frac{s}{12} + \log\Phi_{\varepsilon_k}(s)) + s(r_k^2 - \frac{k}{12}) - s(\tilde{r}_k^2 - r_k^2) \ge c_0 k\min(s^2, s) - (K_q + 1)s\sqrt{k} \ge -C(q)$ (completing the square on $(0, 1]$ and using $\sqrt{k} \ge \frac{2(K_q+1)}{c_0}$ on $(1, \infty)$), so $e^{-2 s r_k^2} \le e^{C(q)} F_k(s)$ everywhere. On $J_3 = (\eta, \infty)$, $\sqrt{k} \ge \frac{2(K_q + 1)}{c_0 \eta}$ improves this to $e^{-2 s r_k^2} \le e^{-\frac{1}{2} c_0 \eta^2 k} F_k(s)$.
- **(P2)** On $I_1 = (0, M k^{-1/2}]$, using $\log\Phi_{\varepsilon_k}(s) - \frac{1}{2}\log M_s \ge 0$, (U5) ($\frac{s}{12} + \frac{1}{2}\log M_s \le \frac{s^2}{60}$), and $\gamma_k \le \frac{1}{M}$ gives $\log\frac{F_k(s)}{M_s^k} \ge -M\gamma_k - s K_q\sqrt{k} - \frac{k s^2}{60} \ge -1 - K_q M - \frac{M^2}{60}$. By definition of $\kappa$, both $M_s^k \le \kappa^{-1} F_k(s)$ and (by (P1)) $e^{-2 s r_k^2} \le \kappa^{-1} F_k(s)$ hold on $I_1$.
- **(P3)** On $I_2 = (s_k, \infty)$, $\log\frac{F_k(s)}{e^{-s r_k^2} M_s^{k/2}} \ge c_0 k\min(s^2, s) - s\gamma_k\sqrt{k} \ge \frac{c_0}{2} M^2$ (since $s\sqrt{k} > M$ on $(s_k, 1]$, $\sqrt{k} \ge M$ on $(1, \infty)$, and $\gamma_k \le \frac{c_0 M}{8}$), so $e^{-s r_k^2} M_s^{k/2} \le e^{-\frac{c_0}{2} M^2} F_k(s) \le \frac{1}{10} F_k(s)$.
- **(P4)** On $I_2 = (s_k, \infty)$, Chebyshev ($|\frac{k}{12} - r_k^2| \le K_q\sqrt{k}$) and (U4) ($\frac{1}{6} - h_0(s) \ge c_4\min(s, 1)$) yield
  $$\frac{d}{ds}\log\frac{e^{-s r_k^2}}{M_s^{k/2}} \;=\; \left(\frac{k}{12} - r_k^2\right) - \frac{k}{2}\left(\frac{1}{6} - h_0(s)\right) \;\le\; K_q\sqrt{k} - \frac{c_4}{2} k\min(s, 1) \;<\; 0,$$
  because on $(s_k, 1]$ we have $k s > M\sqrt{k}$ with $M > \frac{2 K_q}{c_4}$, and on $(1, \infty)$ we have $\sqrt{k} \ge M > \frac{2 K_q}{c_4}$. Hence $h(s) := e^{-s r_k^2} / M_s^{k/2}$ is strictly decreasing on $I_2$.

### Bounding the Five Cross Terms and Closing the Proof
Using $\sigma_k = \sqrt{S_1 + S_2} \le \sqrt{S_1} + \sqrt{S_2}$ and $\tau(r_k) = A_1 + A_{J_2} + A_{J_3} = A_1 + A_2$, we expand
$$\sigma_k \cdot \tau(r_k) \;\le\; \sqrt{S_1}\,A_1 + \sqrt{S_2}\,A_2 + \sqrt{S_1}\,A_{J_2} + \sqrt{S_1}\,A_{J_3} + \sqrt{S_2}\,A_1,$$
and bound each term by $\frac{1}{10}$ of $C_1$, $C_2$, or $C_1 + C_2$:

1. **$\sqrt{S_1}\,A_1 \le \frac{1}{10} C_1$:** By Cauchy–Schwarz on $I_1$ and (P2),
   $$\sqrt{S_1}\,A_1 \;\le\; \sqrt{S_1}\cdot \sqrt{\nu(I_1)}\left(\int_{I_1} e^{-2 s r_k^2}\,d\nu\right)^{1/2} \;\le\; \frac{\sqrt{\nu(I_1)}}{\kappa} C_1 \;\le\; \frac{1}{10} C_1.$$
2. **$\sqrt{S_2}\,A_2 \le \frac{1}{10} C_2$:** If $\nu(I_2) = 0$ both sides vanish. Otherwise, apply Lemma 5.2 to the conditional probability measure $\nu_2(\cdot) := \nu(\cdot \cap I_2)/\nu(I_2)$ with $f(s) = e^{-s r_k^2}$ and $g(s) = M_s^{k/2}$ (valid because $g$ is decreasing and $h = f/g$ is strictly decreasing by (P4) and bounded on $I_2$ by $h(s_k)$). Since $\nu(I_2) \le 1$, this yields $\sqrt{S_2}\,A_2 \le \sqrt{\nu(I_2)}\int_{I_2} e^{-s r_k^2} M_s^{k/2}\,d\nu \le \int_{I_2} e^{-s r_k^2} M_s^{k/2}\,d\nu$; applying (P3) gives $\le e^{-\frac{c_0}{2} M^2} C_2 \le \frac{1}{10} C_2$.
3. **$\sqrt{S_1}\,A_{J_2} \le \frac{1}{10}(C_1 + C_2)$:** By Cauchy–Schwarz on $J_2$, $\nu(J_2) \le \nu((0, \eta])$, (P1), (P2), and AM–GM ($\sqrt{C_1 C_{J_2}} \le \frac{1}{2}(C_1 + C_{J_2})$),
   $$\sqrt{S_1}\,A_{J_2} \;\le\; \frac{\sqrt{\nu((0, \eta])}\,e^{C(q)/2}}{\sqrt{\kappa}}\sqrt{C_1 C_{J_2}} \;\le\; \frac{\sqrt{\nu((0, \eta])}\,e^{C(q)/2}}{2\sqrt{\kappa}}(C_1 + C_{J_2}) \;\le\; \frac{1}{10}(C_1 + C_2).$$
4. **$\sqrt{S_1}\,A_{J_3} \le \frac{1}{10}(C_1 + C_2)$:** By Cauchy–Schwarz on $J_3$ (with $\nu(J_3) \le 1$), (P1) on $J_3$, (P2), and AM–GM,
   $$\sqrt{S_1}\,A_{J_3} \;\le\; \frac{e^{-\frac{1}{4} c_0 \eta^2 k}}{\sqrt{\kappa}}\sqrt{C_1 C_{J_3}} \;\le\; \frac{e^{-\frac{1}{4} c_0 \eta^2 k}}{2\sqrt{\kappa}}(C_1 + C_{J_3}) \;\le\; \frac{1}{10}(C_1 + C_2).$$
5. **$\sqrt{S_2}\,A_1 \le \frac{1}{10} C_1$:** Because $M_s$ is decreasing and $\nu(I_2) \le 1$, $S_2 \le M_{s_k}^k$, so $\sqrt{S_2}\,A_1 \le \int_{I_1} M_{s_k}^{k/2} e^{-s r_k^2}\,d\nu(s)$. Compare the integrand with $F_k(s)$ by splitting $I_1 = (0, s_k]$ at $\frac{1}{2} s_k$:
   - On $[\frac{1}{2} s_k, s_k]$: $\log M_{s_k} \le \log M_s$, so $\log\frac{M_{s_k}^{k/2} e^{-s r_k^2}}{F_k(s)} \le -c_0 k s^2 + s\gamma_k\sqrt{k} \le -\frac{c_0}{8} M^2$ (using $s\sqrt{k} \ge \frac{M}{2}$ and $\gamma_k \le \frac{c_0 M}{8}$).
   - On $(0, \frac{1}{2} s_k)$: dropping $-k(\log\Phi_{\varepsilon_k}(s) - \frac{1}{2}\log M_s) \le 0$ and applying (U5) gives $\log\frac{M_{s_k}^{k/2} e^{-s r_k^2}}{F_k(s)} \le \frac{k}{2}(\log M_{s_k} - \log M_s) + s\gamma_k\sqrt{k} \le -\frac{M}{24}\sqrt{k} + \frac{M^2}{60} + 1 \le -\frac{c_0}{8} M^2$.
   Hence $M_{s_k}^{k/2} e^{-s r_k^2} \le e^{-\frac{c_0}{8} M^2} F_k(s) \le \frac{1}{10} F_k(s)$ on all of $I_1$, yielding $\sqrt{S_2}\,A_1 \le \frac{1}{10} C_1$.

Summing all five bounds—and noting $C_1 + C_2 = \int_{(0, \infty)} F_k(s)\,d\nu(s) > 0$ since $F_k(s) > 0$ on $(0, \infty)$ and $\nu((0, \infty)) = 1$—closes the proof for all $k \ge k_0$:
$$\sigma_k \cdot \tau(r_k) \;\le\; \frac{4}{10} C_1 + \frac{3}{10} C_2 \;<\; C_1 + C_2 \;\le\; c_k^{(q)}. \qquad \blacksquare$$

### Why $k_0 > 1$ Is Needed for $q < 1$ and Why Non-Monotone Reversals Occur (Yet Only Finitely Often)
- **Necessity of $k_0 > 1$ for $q < 1$:** In dimension $k = 1$ with $q = 0.05$ and exponential kernel $\tau(d) = e^{-\lambda d}$, exact integration shows the center anecdote strictly beats the statistic: $0.9753 > 0.9170$ for $\lambda = 1$, $0.8825 > 0.6481$ for $\lambda = 5$, and $0.7788 > 0.4681$ for $\lambda = 10$.
- **Mechanism of non-monotone finite-$k$ reversals:** Whenever $q < \frac{1}{2}$, the $q$-ball radius satisfies $r_k^2 < \frac{k}{12}$, so $\frac{d}{ds}\log h(s) = (\frac{k}{12} - r_k^2) - \frac{k}{2}(\frac{1}{6} - h_0(s))$ is *positive* on an initial interval $(0, s^*(k))$ with $s^*(k) \asymp k^{-1/2}$. Thus $h(s) = e^{-s r_k^2}/M_s^{k/2}$ *increases* on $(0, s^*(k))$, preventing Lemma 5.2 from applying on all of $(0, \infty)$. Exploiting this exact mechanism, a two-scale Gaussian mixture $\tau(d) = w_1 e^{-s_1 d^2} + (1 - w_1) e^{-s_2 d^2}$ ($s_1 = 10^{-12}$, $s_2 \approx 0.1789$, $w_1 \approx 2.93 \times 10^{-123}$, quantile $z = -8$) reverses non-monotonically: the statistic wins at $k = 1{,}000$ and $k = 5{,}000$ (saddlepoint signal-scale ratios $1.134$ and $2.438$), the anecdote **re-overtakes** the statistic at $k = 10{,}000$ (ratio $0.1244$), and the statistic permanently wins from $k = 15{,}000$ onward (ratio $\approx 1.63 \times 10^{30}$).
- **Why reversals cannot repeat infinitely often for a fixed $\nu$:** Triggering an anecdote reversal at dimension $k_n \to \infty$ requires non-vanishing $\nu$-mass in the increasing-ratio window $s \asymp k_n^{-1/2} \to 0$. Because $\nu$ is a fixed finite Borel measure with $\nu(\{0\}) = 0$, continuity from above forces $\lim_{\eta \downarrow 0} \nu((0, \eta]) = 0$. Once $s_k = M k^{-1/2}$ falls below the scale carrying $\nu$'s mass, the near-zero region $I_1 = (0, s_k]$ is starved of mass and the statistic permanently dominates for all $k \ge k_0$.

---

## 6. Counterfactual Analysis: $\lim_{d \to \infty} \tau(d) = c \in (0, 1]$

Now replace $\lim_{d \to \infty}\tau(d) = 0$ by $\lim_{d \to \infty}\tau(d) = c \in (0, 1]$, keeping all other primitives unchanged. Equivalently, $\tau(d) = c + (1 - c)\tilde{\tau}(d)$ where (for $c \in (0, 1)$) $\tilde{\tau}$ is an isotropic Schoenberg kernel with $\tilde{\tau}(0) = 1$ and $\lim_{d \to \infty}\tilde{\tau}(d) = 0$, and the Schoenberg probability measure on $[0, \infty)$ decomposes as
$$\nu \;=\; c\,\delta_0 + (1 - c)\,\tilde{\nu}, \qquad \nu(\{0\}) = c, \quad \tilde{\nu}((0, \infty)) = 1.$$

### (a) Which Proof Steps Survive Verbatim, and Which Exact Step Breaks

**Steps that survive verbatim:**
1. **Lemma 1.1 & Proposition 1.2 (Joint Gaussianity, exact passage probabilities, and signal-scale reduction):** Survive verbatim for every $c \in (0, 1]$. Uniform continuity of $\tau(\|\cdot\|_2)$ on $[0, 1]^{2k}$ and joint measurability still give $L^2$ convergence of Riemann sums to $\bar{f}$ and bivariate normality with $c_k(x) > 0, \sigma_k^2 > 0$. Both $P_k^{\mathrm{stat}}(q) = 1 - \Phi_{\mathcal{N}}(\Delta \sigma_k / c_k^{(q)})$ and $P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}(\Delta / \tau(r_k(x_0; q)))$ remain exact (for $c \in (0, 1)$ because $\tau > 0$ is continuous and strictly decreasing, and for $c = 1$ because constant $\tau \equiv 1$ satisfies the same formula), and comparison still reduces to $c_k^{(q)}/\sigma_k$ versus $\sup_{x_0}\tau(r_k(x_0; q))$.
2. **Lemma 2.1 (Center optimality):** Survives verbatim for every $c \in (0, 1]$. The coordinatewise 1D Fubini symmetrization depends only on the Euclidean geometry of $[0, 1]^k$, giving $r_k(x_0; q) \ge r_k(\mathbf{m}_k; q) = r_k$, and since $\tau$ is nonincreasing, $\sup_{x_0} P_k^{\mathrm{anec}}(x_0; q) = P_k^{\mathrm{anec}}(\mathbf{m}_k; q) = 1 - \Phi_{\mathcal{N}}(\Delta/\tau(r_k))$.
3. **Lemma 3.1 (Isometric embedding and Schoenberg–Bernstein representation):** The isometric embedding $[0, R]^d \hookrightarrow [0, 1]^{d R^2}$, the representation $\tau(d) = \int_{[0, \infty)} e^{-s d^2}\,d\nu(s)$ with $\nu([0, \infty)) = 1$, and the Dominated Convergence calculation all survive verbatim—except DCT now yields $\nu(\{0\}) = \lim_{d \to \infty}\tau(d) = c > 0$ rather than $0$. The spectral formulas hold over $[0, \infty)$ (splitting out the $s = 0$ atom, where $\psi_0 \equiv 1$, $M_0 = 1$, $e^{-0 \cdot r_k^2} = 1$):
   $$c_k(x) = c + (1 - c)\int_{(0, \infty)}\left(\prod_{i=1}^k \psi_s(x_i)\right) d\tilde{\nu}(s), \qquad \sigma_k^2 = c + (1 - c)\int_{(0, \infty)} M_s^k\,d\tilde{\nu}(s), \qquad \tau(r_k) = c + (1 - c)\int_{(0, \infty)} e^{-s r_k^2}\,d\tilde{\nu}(s).$$
4. **Lemma 5.2 and Theorem 4.2 ($q = 1$, all $k \ge 1$):** Lemma 5.2 is a general probability inequality and survives verbatim. For $q = 1$ and $c \in (0, 1)$, Theorem 4.2 **also survives verbatim** upon integrating over $[0, \infty)$: $g(s) = M_s^{k/2}$ and $h(s) = e^{-sk/4}/M_s^{k/2}$ remain continuous, bounded in $(0, 1]$, and strictly decreasing on all of $[0, \infty)$. Lemma 5.2 gives $\sigma_k \tau(r_k) \le c + (1 - c)\int_{(0, \infty)}(\sqrt{M_s}\,e^{-s/4})^k\,d\tilde{\nu}(s)$; since $\sqrt{M_s}\,e^{-s/4} < \psi_s(0)$ strictly on $(0, \infty)$ and $1 - c > 0$, the strict inequality $\sigma_k \tau(r_k) < c_k^{(1)}$ still holds for every $k \ge 1$. (Only at $c = 1$ does $1 - c = 0$ collapse the strict inequality to $1 = 1$.)
5. **Section 5 machinery:** Universal 1D bounds (U1)–(U5), the simultaneous empirical lower bound $c_k^{(q)} \ge \int_{[0, \infty)} F_k(s)\,d\nu(s) = c + (1 - c)\int_{(0, \infty)} F_k(s)\,d\tilde{\nu}(s)$ (with $F_k(0) = 1$), the Chebyshev bound $|r_k^2 - \frac{k}{12}| \le K_q\sqrt{k}$, and the Efron–Stein Poincaré bound $0 \le \tilde{r}_k^2 - r_k^2 \le \sqrt{2 k \delta_k / (q(1 - q - \delta_k))}$ all survive verbatim.

**The exact step of the $q \in (0, 1)$ three-region proof that breaks:**
The three-region proof in Section 6 relies critically on $\nu(\{0\}) = 0$, which fails when $\nu(\{0\}) = c > 0$:
- If one keeps the open-at-zero partition $(0, \infty) = I_1 \cup J_2 \cup J_3$, it **omits the mass-$c$ atom $\{0\}$**, breaking the exact decompositions $\sigma_k^2 = S_1 + S_2$, $\tau(r_k) = A_1 + A_2$, and $\int F_k\,d\nu = C_1 + C_2$.
- If instead one includes the atom in the near-zero region by setting $I_1 := [0, s_k]$, then
  $$\lim_{k \to \infty} \nu(I_1) \;=\; \lim_{k \to \infty} \nu([0, s_k]) \;=\; \nu(\{0\}) \;=\; c \;>\; 0.$$
  This directly breaks **Step 4's selection of $k_0$** requiring $\frac{\sqrt{\nu(I_1)}}{\kappa} \le \frac{1}{10}$ (since $\frac{\sqrt{\nu(I_1)}}{\kappa} \ge \frac{\sqrt{c}}{\kappa}$ stays strictly bounded away from $0$, and indeed $\kappa \le e^{-C(q)} < e^{-1500}$), and breaks **Cross Term 1** ($\sqrt{S_1}\,A_1 \le \frac{1}{10} C_1$). Crucially, this is not merely a loose Cauchy–Schwarz artifact: because $M_0^k = e^{-0\cdot r_k^2} = F_k(0) = 1$, we have $S_1 \to c$, $A_1 \to c$, and $C_1 \to c$ as $k \to \infty$, so
  $$\frac{\sqrt{S_1}\,A_1}{C_1} \;\xrightarrow{k \to \infty}\; \sqrt{c},$$
  which literally violates $\sqrt{S_1}\,A_1 \le \frac{1}{10} C_1$ whenever $c > \frac{1}{100}$ (and approaches $1$ as $c \to 1$, violating the final closing budget $\frac{4}{10} C_1 + \frac{3}{10} C_2 < C_1 + C_2$). *(Note: in Step 3 / Cross Term 3, the region $J_2 = (s_k, \eta]$ excludes $0$, so $\nu(J_2) \le \nu((0, \eta]) = (1 - c)\tilde{\nu}((0, \eta]) \to 0$ as $\eta \downarrow 0$ actually still holds; the failure is concentrated specifically at the atom $\{0\}$ inside $I_1$—or in Step 3 as well if $\nu((0, \eta])$ were replaced by $\nu([0, \eta])$.)*

---

### (b) Exact Limits for $c \in (0, 1)$, Dominance, Limiting Probabilities, and Economic Intuition

Fix $c \in (0, 1)$ and any quota $q \in (0, 1]$.

**1. Exact limit of $\tau(r_k)$:**
- For $q = 1$, $r_k = \frac{\sqrt{k}}{2} \to \infty$.
- For $q \in (0, 1)$, Chebyshev concentration gives $|r_k^2 - \frac{k}{12}| \le K_q\sqrt{k}$, so $r_k^2 = \frac{k}{12} + O(\sqrt{k}) \to \infty$ and hence $r_k \to \infty$.

Since $\lim_{d \to \infty} \tau(d) = c$ (equivalently, $e^{-s r_k^2} \to 0$ pointwise on $(0, \infty)$ with $0 < e^{-s r_k^2} \le 1$, so $\tilde{\tau}(r_k) \to 0$ by DCT),
$$\lim_{k \to \infty} \tau(r_k) \;=\; c.$$

**2. Exact limit of $\sigma_k$:**
For every $s > 0$, $0 < M_s = \mathbb{E}[e^{-s D}] < 1$ (since $D > 0$ a.s.), so $M_s^k \to 0$ pointwise on $(0, \infty)$ as $k \to \infty$. Since $0 < M_s^k \le 1$ and $\tilde{\nu}((0, \infty)) = 1$, the Dominated Convergence Theorem gives $\lim_{k \to \infty} \int_{(0, \infty)} M_s^k\,d\tilde{\nu}(s) = 0$. Therefore,
$$\lim_{k \to \infty} \sigma_k^2 \;=\; c \qquad \Longrightarrow \qquad \lim_{k \to \infty} \sigma_k \;=\; \sqrt{c}.$$

**3. Exact limit of $c_k^{(q)}$:**
For every $s > 0$ and $u \in [0, 1]$, we have $0 < \psi_s(u) \le \psi_s(\frac{1}{2}) < 1$. Hence, uniformly over all $x \in [0, 1]^k$,
$$c \;<\; c_k(x) \;\le\; c_k(\mathbf{m}_k) \;=\; c + (1 - c)\int_{(0, \infty)} \psi_s(\tfrac{1}{2})^k\,d\tilde{\nu}(s).$$
Taking upper $q$-quantiles yields, for every $q \in (0, 1]$ and $k \ge 1$,
$$c \;\le\; c_k^{(q)} \;\le\; c + (1 - c)\int_{(0, \infty)} \psi_s(\tfrac{1}{2})^k\,d\tilde{\nu}(s).$$
Since $0 < \psi_s(\frac{1}{2}) < 1$ for every $s > 0$, $\psi_s(\frac{1}{2})^k \to 0$ pointwise on $(0, \infty)$ as $k \to \infty$, and $0 < \psi_s(\frac{1}{2})^k \le 1$, DCT gives $\lim_{k \to \infty}\int_{(0, \infty)} \psi_s(\frac{1}{2})^k\,d\tilde{\nu}(s) = 0$. By the squeeze theorem,
$$\lim_{k \to \infty} c_k^{(q)} \;=\; c.$$

**4. High-dimensional dominance and exact limiting passage probabilities:**
Combining the three limits yields the asymptotic effective signal scales:
$$\lim_{k \to \infty} \frac{c_k^{(q)}}{\sigma_k} \;=\; \frac{c}{\sqrt{c}} \;=\; \sqrt{c} \;>\; c \;=\; \lim_{k \to \infty} \tau(r_k),$$
where the strict inequality $\sqrt{c} > c$ holds because $0 < c < 1$. **Yes:** the high-dimensional strict dominance
$$P_k^{\mathrm{stat}}(q) \;>\; \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q)$$
**still holds for all sufficiently large $k$** (and in fact for all $k \ge 1$ when $q = 1$). Because $\Delta = v_0 - \mu > 0$ and $\Phi_{\mathcal{N}}$ is continuous and strictly increasing, the exact limiting passage probabilities are
$$\lim_{k \to \infty} P_k^{\mathrm{stat}}(q) \;=\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\sqrt{c}}\right) \;>\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{c}\right) \;=\; \lim_{k \to \infty} \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q),$$
both strictly positive, separated by a non-vanishing $O(1)$ gap, and asymptotically independent of the quota $q \in (0, 1]$.

**5. Economic intuition:**
Covariance $\tau(\|x - y\|_2) = c + (1 - c)\tilde{\tau}(\|x - y\|_2)$ corresponds to an orthogonal **common-shock plus idiosyncratic-component** representation of policy outcomes:
$$f(x) \;=\; \mu + \sqrt{c}\,\zeta + \sqrt{1 - c}\,\tilde{f}(x),$$
where $\zeta \sim \mathcal{N}(0, 1)$ is an aggregate policy-wide shock shared equally by all citizens, and $\{\tilde{f}(x)\}$ is an independent mean-zero, unit-variance Gaussian process with decaying spatial covariance $\tilde{\tau}(\|x - y\|_2) \to 0$.
- **Population statistic $\bar{f} = \mu + \sqrt{c}\,\zeta + \sqrt{1 - c}\,\overline{\tilde{f}}$:** As $k \to \infty$, spatial averaging completely washes out the idiosyncratic component ($\operatorname{Var}(\overline{\tilde{f}}) = \tilde{\sigma}_k^2 \to 0$). Thus $\bar{f}$ becomes a **noiseless measurement of the aggregate shock $\zeta$**. Every citizen updates to $\mathbb{E}[f(x) \mid \bar{f}] \to \mu + \sqrt{c}\,\zeta$ (unanimous in the limit, explaining $q$-independence), which crosses $v_0$ whenever $\zeta \ge \Delta / \sqrt{c}$, giving passage probability $1 - \Phi_{\mathcal{N}}(\Delta / \sqrt{c})$.
- **Single anecdote $f(x_0) = \mu + \sqrt{c}\,\zeta + \sqrt{1 - c}\,\tilde{f}(x_0)$:** As $k \to \infty$, the distance from $x_0$ to any positive share $q$ of the cube diverges ($r_k \to \infty$), so $\tilde{f}(x_0)$ becomes asymptotically uncorrelated with almost every citizen's idiosyncratic outcome $\tilde{f}(x)$. Rather than conveying useful local information, $\sqrt{1 - c}\,\tilde{f}(x_0)$ acts as **pure observation noise** masking the common shock $\zeta$. Citizens attenuate their inference of $\sqrt{c}\,\zeta$ by the signal-to-noise ratio: $\mathbb{E}[f(x) \mid f(x_0)] \to \mu + c(f(x_0) - \mu)$, whose standard deviation is only $c$ instead of $\sqrt{c}$. Because $v_0 > \mu$, the advocate benefits from higher posterior dispersion (more informative evidence), so filtering out idiosyncratic noise gives the statistic a strict, non-vanishing advantage.

---

### (c) Boundary Case $c = 1$ ($\tau \equiv 1$) and Why $c = 0$ Is the Mathematically Difficult Regime

**1. Boundary case $c = 1$ ($\tau \equiv 1$, $\nu = \delta_0$):**
When $\tau \equiv 1$, $\mathbb{E}[(f(x) - f(y))^2] = 2(1 - 1) = 0$ for all $x, y \in [0, 1]^k$, so policy outcomes are identical across all citizens almost surely: $f(x) = f(x_0) = \bar{f} = \mu + \zeta$ (pure common shock, zero idiosyncratic variation). Algebraically, $c_k(x) \equiv 1$, $c_k^{(q)} = 1$, $\sigma_k = 1$, and $\tau(r_k(x_0; q)) = 1$ for every $k \ge 1$, every $x_0 \in [0, 1]^k$, and every $q \in (0, 1]$. Consequently,
$$P_k^{\mathrm{stat}}(q) \;=\; P_k^{\mathrm{anec}}(x_0; q) \;=\; 1 - \Phi_{\mathcal{N}}(\Delta) \qquad \forall k \ge 1,\; \forall q \in (0, 1],\; \forall x_0 \in [0, 1]^k.$$
Strict dominance **fails completely** (even at $q = 1$ and in the $k \to \infty$ limit): every single anecdote is informationally identical to the population statistic, and the gap $\sqrt{c} - c$ vanishes at $c = 1$.

**2. What comparing $c \in (0, 1)$ with $c = 0$ reveals about why $\lim_{d \to \infty}\tau(d) = 0$ is the mathematically difficult case:**
- **Macroscopic separation ($c \in (0, 1)$) versus degenerate $0$-vs.-$0$ race ($c = 0$):**
  For $c \in (0, 1)$, the two effective signal scales converge to strictly separated positive constants ($\sqrt{c} > c$, ratio $1/\sqrt{c} > 1$). Proving asymptotic dominance takes three lines of Dominated Convergence and the squeeze theorem—no spectral inequalities, no empirical-process control, no quantile-continuity estimate, and no multi-region decomposition are needed.

  By contrast, when $c = 0$, **all three primitives vanish as $k \to \infty$** ($c_k^{(q)} \to 0$, $\sigma_k \to 0$, $\tau(r_k) \to 0$), and **both effective signal scales collapse to $0$**: $\tau(r_k) \to 0$, and by Markov's inequality on the nonnegative function $c_k$ (whose integral over $[0, 1]^k$ equals $\sigma_k^2$),
  $$q\,c_k^{(q)} \;\le\; \int_{\{c_k \ge c_k^{(q)}\}} c_k(x)\,dx \;\le\; \int_{[0, 1]^k} c_k(x)\,dx \;=\; \sigma_k^2 \qquad \Longrightarrow \qquad 0 \;<\; \frac{c_k^{(q)}}{\sigma_k} \;\le\; \frac{\sigma_k}{q} \;\xrightarrow{k \to \infty}\; 0.$$
  Thus both passage probabilities converge to $0$ ($P_k^{\mathrm{stat}}(q) \to 0$ and $P_k^{\mathrm{anec}}(\mathbf{m}_k; q) \to 0$). Determining which signal wins is no longer a first-order law-of-large-numbers effect about a persistent aggregate shock; it is a delicate comparison of **vanishing tail rates** ($c_k^{(q)} > \sigma_k \tau(r_k)$) in a regime where both signals become asymptotically uninformative.

- **Why the full FE-253 machinery is forced at $c = 0$:**
  Because there is no aggregate shock $c > 0$ to dominate the comparison, the proof must extract the **second-order** advantage of averaging over single-point sampling uniformly across arbitrary spectral measures $\nu$ on $(0, \infty)$—including multi-scale mixtures whose mass concentrates arbitrarily close to $s = 0$ and can cause genuine non-monotone finite-$k$ reversals at $s \asymp k^{-1/2}$ when $q < \frac{1}{2}$. Winning that $0$-vs.-$0$ race requires every load-bearing component of FE-253: the universal 1D second-order spectral gaps (U1)–(U5), the simultaneous empirical-CDF/FTC lower bound on the quantile $c_k^{(q)}$, the Chebyshev and Efron–Stein Poincaré radius bounds controlling the $o(\sqrt{k})$ quantile shift, the Decreasing-Ratio Association Lemma on the large-$s$ region $I_2$, and the three-region assembly driven by $\lim_{\eta \downarrow 0}\nu((0, \eta]) = 0$.
