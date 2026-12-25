# Anecdotes versus statistics in high-dimensional electorates

**Question.** Citizens are uniformly distributed on the $k$-dimensional unit cube $[0, 1]^k$ with Lebesgue measure $\lambda_k$. A proposed policy delivers outcome $f(x)$ to citizen $x \in [0, 1]^k$, where $\{f(x)\}_{x \in [0, 1]^k}$ is a Gaussian process with constant mean $\mu \in \mathbb{R}$ and isotropic covariance $\operatorname{Cov}(f(x), f(y)) = \tau(\|x - y\|_2)$. Fix $\mu$, status quo $v_0 > \mu$, and a single dimension-independent function $\tau : [0, \infty) \to \mathbb{R}$ that is twice continuously differentiable ($C^2([0, \infty))$), positive ($\tau(d) > 0$), weakly convex ($\tau''(d) \ge 0$), with $\tau(0) = 1$, strictly negative finite derivative ($-\infty < \tau'(d) < 0$ for all $d \ge 0$), and $\lim_{d \to \infty} \tau(d) = 0$. Assume $\tau(\|\cdot\|_2)$ is a valid covariance kernel on $[0, 1]^k$ for every $k \ge 1$ and that the process has jointly measurable, integrable sample paths.

Before seeing outcomes, an advocate commits to reveal truthfully either the **population statistic** $\bar{f} := \int_{[0, 1]^k} f(y)\,dy$ or a **single anecdote** $(x_0, f(x_0))$ for a pre-selected citizen $x_0 \in [0, 1]^k$. After observing the public evidence $\mathcal{E}$, citizen $x$ votes for the policy if and only if $\mathbb{E}[f(x) \mid \mathcal{E}] \ge v_0$, and the policy passes when the approving mass satisfies $\lambda_k(\{x \in [0, 1]^k : \mathbb{E}[f(x) \mid \mathcal{E}] \ge v_0\}) \ge q$. Let $P_k^{\mathrm{stat}}(q)$ and $P_k^{\mathrm{anec}}(x_0; q)$ denote the ex ante passage probabilities. For every admissible $(\mu, v_0, \tau)$ and every fixed quota $q \in (0, 1]$, must there exist a finite $k_0 = k_0(q, \tau) \ge 1$ such that for all $k \ge k_0$,
$$P_k^{\mathrm{stat}}(q) \;>\; \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q),$$
without assuming a unique crossover or a particular optimal anecdote location?

**Answer: Yes (proof).** For every admissible $(\mu, v_0, \tau)$ with $v_0 > \mu$ and every fixed $q \in (0, 1]$, there exists a finite threshold $k_0 = k_0(q, \tau) \ge 1$ such that $P_k^{\mathrm{stat}}(q) > \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q)$ for all $k \ge k_0$ (`FE253.fe253_main`). Moreover, two sharp structural refinements emerge:

1. **Unanimous quota ($q = 1$) holds in every dimension ($k_0 = 1$):** for every $k \ge 1$, the statistic strictly beats the supremum over all single anecdotes (`FE253.fe253_q_eq_one`).
2. **Broader kernel validity and genuine finite-$k$ non-monotonicity:** the asymptotic dominance holds for *every* continuous isotropic covariance kernel valid in all dimensions with $\tau(0) = 1$ and $\lim_{d\to\infty}\tau(d) = 0$ (no convexity assumption needed). Conversely, for $q < 1$, not only can $k_0 > 1$ be required, but multi-scale mixtures can reverse the statistic-versus-anecdote ranking **non-monotonically** at large finite dimensions (statistic wins at $k = 5{,}000$, loses at $k = 10{,}000$, and permanently wins for $k \ge 15{,}000$), confirming that no unique crossover holds in general.

This resolves the fixed-quota high-dimensional conjecture of Arjada Bardhi and Nina Bobkova, *Anecdotes or Statistics?* (10 July 2026 draft, PDF pp. 30–31).

---

## Proof architecture

Set $\Delta := v_0 - \mu > 0$ and let $\Phi_{\mathcal{N}}(z) := \frac{1}{\sqrt{2\pi}}\int_{-\infty}^z e^{-t^2/2}\,dt$ be the standard normal CDF. (We reserve $\Phi(s)$ below for a spectral geometric-mean factor.)

### 1. Exact passage probabilities and reduction to effective signal scales (Lemma 1.1 & Proposition 1.2)

**Joint Gaussianity (Lemma 1.1).** Because $\tau$ is weakly convex on $[0, \infty)$ with $\tau(0) = 1$ and $-\infty < \tau'(0) < 0$, we have $1 - \tau(d) \le |\tau'(0)|\,d$ for all $d \ge 0$, so $\mathbb{E}[(f(x) - f(y))^2] = 2(1 - \tau(\|x - y\|_2)) \le 2|\tau'(0)|\,\|x - y\|_2$. By Kolmogorov's continuity theorem for Gaussian increments (or directly by $L^2$ convergence of Riemann sums $n^{-k}\sum_j f(j/n) \to \bar{f}$ using uniform continuity of $\tau(\|\cdot\|_2)$ on $[0, 1]^{2k}$ and joint measurability), every pair $(f(x), \bar{f})$ is bivariate normal with $\mathbb{E}[\bar{f}] = \mu$ and strictly positive covariances
$$c_k(x) := \operatorname{Cov}(f(x), \bar{f}) = \int_{[0, 1]^k} \tau(\|x - y\|_2)\,dy > 0, \qquad \sigma_k^2 := \operatorname{Var}(\bar{f}) = \iint_{[0, 1]^k \times [0, 1]^k} \tau(\|x - y\|_2)\,dx\,dy > 0.$$

**Exact passage probabilities (Proposition 1.2).** Define for $q \in (0, 1]$ and $x_0 \in [0, 1]^k$ the upper $q$-quantile of $c_k$ and the $q$-mass Euclidean ball radius around $x_0$:
$$c_k^{(q)} := \sup\bigl\{t \in \mathbb{R} : \lambda_k(\{x \in [0, 1]^k : c_k(x) \ge t\}) \ge q\bigr\}, \qquad r_k(x_0; q) := \inf\bigl\{r \ge 0 : \lambda_k(B_2(x_0, r) \cap [0, 1]^k) \ge q\bigr\},$$
where $B_2(x_0, r) := \{x \in \mathbb{R}^k : \|x - x_0\|_2 \le r\}$. Then:
- *Statistic:* Writing $Z := (\bar{f} - \mu)/\sigma_k \sim \mathcal{N}(0, 1)$, citizen $x$'s conditional expectation is $\mathbb{E}[f(x) \mid \bar{f}] = \mu + \frac{c_k(x)}{\sigma_k} Z$. For $Z \le 0$ no citizen approves (as $c_k(x) > 0, \Delta > 0$); for $Z > 0$, citizen $x$ approves iff $c_k(x) \ge \Delta \sigma_k / Z$. The survival function $F_{\mathrm{stat}}(t) := \lambda_k(\{x \in [0, 1]^k : c_k(x) \ge t\})$ is nonincreasing and left-continuous (by continuity from above of the finite measure $\lambda_k$), so $F_{\mathrm{stat}}(t) \ge q \iff t \le c_k^{(q)}$ (with $c_k^{(q)} \ge \min_x c_k(x) > 0$). Thus passage holds iff $Z \ge \Delta \sigma_k / c_k^{(q)}$.
- *Single anecdote:* Since $\operatorname{Var}(f(x_0)) = \tau(0) = 1$, $W := f(x_0) - \mu \sim \mathcal{N}(0, 1)$ and $\mathbb{E}[f(x) \mid f(x_0)] = \mu + \tau(\|x - x_0\|_2) W$. The ball-volume function $V_{x_0}(r) := \lambda_k(B_2(x_0, r) \cap [0, 1]^k)$ is continuous (spheres have $\lambda_k$-measure zero) and strictly increasing from $0$ to $1$ on $[0, \max_{x \in [0, 1]^k}\|x - x_0\|_2]$ (since $[0, 1]^k$ is convex with nonempty interior), so $r_k(x_0; q) > 0$ is the unique radius with $V_{x_0}(r_k(x_0; q)) = q$. Because $\tau > 0$ is continuous and strictly decreasing: if $W \ge \Delta / \tau(r_k(x_0; q))$, every $x \in B_2(x_0, r_k(x_0; q)) \cap [0, 1]^k$ satisfies $\tau(\|x - x_0\|_2) W \ge \Delta$ (approving mass $\ge q$); if $W < \Delta / \tau(r_k(x_0; q))$, every $x$ with $\|x - x_0\|_2 \ge r_k(x_0; q)$ votes no (and for $W \le 0$, all citizens vote no), so the approving set is strictly contained inside the open ball of radius $r_k(x_0; q)$ (or a strictly smaller closed ball) and has mass $< q$. (Note this characterization uses only that $\tau > 0$ is continuous and strictly decreasing—and remains exact for constant $\tau \equiv 1$ as well.)

Hence the exact ex ante passage probabilities are
$$P_k^{\mathrm{stat}}(q) = 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta \sigma_k}{c_k^{(q)}}\right), \qquad P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\tau(r_k(x_0; q))}\right).$$
Since $\Delta = v_0 - \mu > 0$ and $s \mapsto 1 - \Phi_{\mathcal{N}}(\Delta / s)$ is strictly increasing on $(0, \infty)$, the comparison is completely independent of $\mu$ and $v_0 > \mu$, reducing to the effective signal scales:
$$P_k^{\mathrm{stat}}(q) > \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q) \iff \frac{c_k^{(q)}}{\sigma_k} > \sup_{x_0 \in [0, 1]^k} \tau\bigl(r_k(x_0; q)\bigr).$$

### 2. Center optimality for a single anecdote (Lemma 2.1)

Let $\mathbf{m}_k := (\frac{1}{2}, \dots, \frac{1}{2}) \in [0, 1]^k$ be the cube center. We prove $\lambda_k(B_2(x_0, r) \cap [0, 1]^k) \le \lambda_k(B_2(\mathbf{m}_k, r) \cap [0, 1]^k)$ for every $x_0 \in [0, 1]^k$ and $r \ge 0$ by replacing coordinates of $x_0$ with $\frac{1}{2}$ one at a time. Fixing $i \in \{1, \dots, k\}$ and $y_{-i} \in [0, 1]^{k-1}$, set $\rho^2 := r^2 - \sum_{j \neq i}(y_j - x_{0,j})^2$. If $\rho^2 < 0$ the 1D slice is empty for all $u \in [0, 1]$; if $\rho \ge 0$, the 1D slice $[0, 1] \cap [u - \rho, u + \rho]$ has length
$$L(u, \rho) = \max\bigl(0, \min(1, u + \rho) - \max(0, u - \rho)\bigr) \;\le\; \min(1, 2\rho) \;=\; L(\tfrac{1}{2}, \rho),$$
since at $u = \frac{1}{2}$ the interval is $[0, 1]$ (length $1$) when $\rho \ge \frac{1}{2}$ and lies wholly inside $[0, 1]$ (length $2\rho$) when $0 \le \rho < \frac{1}{2}$. Integrating over $y_{-i} \in [0, 1]^{k-1}$ by Fubini's theorem and iterating over $i = 1, \dots, k$ yields $V_{x_0}(r) \le V_{\mathbf{m}_k}(r)$ for all $r \ge 0$. Taking lower $q$-quantiles gives $r_k(x_0; q) \ge r_k(\mathbf{m}_k; q) =: r_k$, and strict decrease of $\tau$ gives
$$\sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q) \;=\; P_k^{\mathrm{anec}}(\mathbf{m}_k; q) \;=\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\tau(r_k)}\right).$$
Our objective therefore reduces to proving $c_k^{(q)} > \sigma_k \cdot \tau(r_k)$ for all $k \ge k_0$ (and all $k \ge 1$ when $q = 1$).

### 3. Schoenberg representation via isometric cube embedding (Lemma 3.1)

**Isometric cube embedding.** Given any $d \ge 1$, any finite points $y^{(1)}, \dots, y^{(m)} \in \mathbb{R}^d$, and any weights $a_1, \dots, a_m \in \mathbb{R}$, pick a shift $v \in \mathbb{R}^d$ and integer $R \ge 1$ such that $z^{(j)} := y^{(j)} + v \in [0, R]^d$ for all $j$. Setting $k := d R^2$ and defining $x^{(j)} \in [0, 1]^k$ by concatenating $R^2$ copies of $\frac{1}{R} z^{(j)} \in [0, 1]^d$ preserves all pairwise Euclidean distances identically:
$$\|x^{(i)} - x^{(j)}\|_2^2 \;=\; R^2 \left\|\frac{1}{R} z^{(i)} - \frac{1}{R} z^{(j)}\right\|_2^2 \;=\; \|z^{(i)} - z^{(j)}\|_2^2 \;=\; \|y^{(i)} - y^{(j)}\|_2^2.$$
Because $\tau(\|\cdot\|_2)$ is positive semidefinite on $[0, 1]^k$, we get $\sum_{i,j} a_i a_j \tau(\|y^{(i)} - y^{(j)}\|_2) \ge 0$: the kernel is radially positive semidefinite on $\mathbb{R}^d$ for every $d \ge 1$.

**Schoenberg–Bernstein theorem.** By Schoenberg (1938) and Bernstein (1928) (and proved from scratch via Helly selection in `Solution.lean`), a continuous radial kernel $\tau(\|x - y\|_2)$ is positive semidefinite on every $\mathbb{R}^d$ if and only if
$$\tau(d) \;=\; \int_{[0, \infty)} e^{-s d^2}\,d\nu(s) \qquad \forall d \ge 0$$
for a unique finite nonnegative Borel measure $\nu$ on $[0, \infty)$. Evaluating at $d = 0$ gives $\nu([0, \infty)) = \tau(0) = 1$. Since $0 \le e^{-s d^2} \le 1$ and $e^{-s d^2} \to \mathbf{1}_{\{0\}}(s)$ pointwise as $d \to \infty$, the Dominated Convergence Theorem yields
$$\nu(\{0\}) \;=\; \lim_{d \to \infty} \tau(d) \;=\; 0,$$
so $\nu$ is a Borel probability measure supported strictly on $(0, \infty)$: $\nu((0, \infty)) = 1$.

**1D spectral primitives and exact factorization.** For $s \ge 0$ and $u \in [0, 1]$, define
$$\psi_s(u) := \int_0^1 e^{-s(u - v)^2}\,dv, \qquad M_s := \int_0^1 \psi_s(u)\,du = \iint_{[0, 1]^2} e^{-s(u - v)^2}\,du\,dv = \mathbb{E}[e^{-s D}],$$
where $D := (U - V)^2$ for independent $U, V \sim \mathrm{Unif}[0, 1]$ (with $\mathbb{E}[D] = \frac{1}{6}$, $\mathbb{E}[D^2] = \frac{1}{15}$, $\operatorname{Var}(D) = \frac{7}{180}$). Since $e^{-s\|x-y\|_2^2} = \prod_{i=1}^k e^{-s(x_i - y_i)^2}$, Tonelli's theorem gives the exact spectral representations
$$c_k(x) = \int_{(0, \infty)} \left(\prod_{i=1}^k \psi_s(x_i)\right) d\nu(s), \qquad \sigma_k^2 = \int_{(0, \infty)} M_s^k\,d\nu(s), \qquad \tau(r_k) = \int_{(0, \infty)} e^{-s r_k^2}\,d\nu(s).$$
At $s = 0$, $\psi_0(u) \equiv 1$ and $M_0 = 1$. For every $s > 0$: $\psi_s'(u) = e^{-s u^2} - e^{-s(1 - u)^2}$, so $\psi_s$ is symmetric about $\frac{1}{2}$, strictly increasing on $[0, \frac{1}{2}]$, and satisfies $0 < \psi_s(0) = \psi_s(1) < M_s < \psi_s(\frac{1}{2}) < \min(1, 2\psi_s(0))$. Writing $w := |u - \frac{1}{2}| \in [0, \frac{1}{2}]$ and substituting $v = \frac{1}{2} + t$ yields the exact coordinate factorization
$$\psi_s(\tfrac{1}{2} \pm w) = e^{-s w^2}\phi_s(w), \qquad \phi_s(w) := \int_{-1/2}^{1/2} e^{-s t^2}\cosh(2 s w t)\,dt, \qquad \prod_{i=1}^k \psi_s(x_i) = e^{-s\|x - \mathbf{m}_k\|_2^2}\prod_{i=1}^k \phi_s(w_i),$$
where $w_i := |x_i - \frac{1}{2}|$, $\phi_s(0) = \psi_s(\frac{1}{2})$, $\phi_s(\frac{1}{2}) = e^{s/4}\psi_s(0)$, and $\phi_s'(w) = 4 s \int_0^{1/2} t e^{-s t^2}\sinh(2 s w t)\,dt > 0$ on $(0, \frac{1}{2}]$ (so $\phi_s$ is strictly increasing).

### 4. Decreasing-Ratio Association Lemma and unanimous quota $q = 1$ (all $k \ge 1$)

The spectral engine driving *both* $q = 1$ and $q \in (0, 1)$ is a three-line association inequality:

**Decreasing-Ratio Association Lemma (Lemma 5.2).** *Let $S$ be a real-valued random variable and let $f, g > 0$ be bounded measurable functions such that both $g$ and $h := f/g$ are nonincreasing (note $h$ is automatically bounded when defined on a domain with a finite left endpoint or on $\mathbb{R}$). Then*
$$\mathbb{E}[f(S)] \cdot \bigl(\mathbb{E}[g(S)^2]\bigr)^{1/2} \;\le\; \mathbb{E}\bigl[f(S)\,g(S)\bigr].$$

*Proof.* Because $g^2$ and $h$ are both nonincreasing, $(g(S_1)^2 - g(S_2)^2)(h(S_1) - h(S_2)) \ge 0$ for i.i.d. copies $S_1, S_2$, giving Chebyshev's association inequality $\mathbb{E}[g^2]\,\mathbb{E}[h] \le \mathbb{E}[g^2 h] = \mathbb{E}[f g]$. By Cauchy–Schwarz applied to $f = (g\sqrt{h})\cdot\sqrt{h}$, $(\mathbb{E}[f])^2 \le \mathbb{E}[g^2 h]\,\mathbb{E}[h] = \mathbb{E}[f g]\,\mathbb{E}[h]$. Multiplying by $\mathbb{E}[g^2] > 0$ and substituting Chebyshev yields $(\mathbb{E}[f])^2 \mathbb{E}[g^2] \le \mathbb{E}[fg]\cdot (\mathbb{E}[g^2]\mathbb{E}[h]) \le (\mathbb{E}[fg])^2$; taking square roots finishes the proof. $\blacksquare$

*(Monotonicity of $h = f/g$ is essential: if $f, g > 0$ are strictly decreasing but $f/g$ is increasing, the inequality can fail—for instance on a 2-point law with $\mathbb{E}f^{1/2} = 0.0505 > 0.0105 = \mathbb{E}[fg]$.)*

**Theorem 4.2 ($q = 1$, every $k \ge 1$).** *For every $k \ge 1$, $P_k^{\mathrm{stat}}(1) > \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; 1)$.*

*Proof.* Since $\psi_s(x_i) \ge \psi_s(0)$ for all $x_i \in [0, 1]$ and $s > 0$, $c_k^{(1)} = \min_{x \in [0, 1]^k} c_k(x) = c_k(\mathbf{0}) = \int_{(0, \infty)} \psi_s(0)^k\,d\nu(s)$, while $r_k(\mathbf{m}_k; 1) = \max_{x \in [0, 1]^k}\|x - \mathbf{m}_k\|_2 = \frac{\sqrt{k}}{2}$, so $r_k^2 = \frac{k}{4}$.
1. *Pointwise 1D bound:* For every $s > 0$, because $\phi_s(w)$ is strictly increasing on $[0, \frac{1}{2}]$ and $\cosh \ge 1$,
   $$M_s = 2\int_0^{1/2} e^{-s w^2}\phi_s(w)\,dw \;<\; \phi_s(\tfrac{1}{2}) \cdot 2\int_0^{1/2} e^{-s w^2}\,dw \;\le\; \phi_s(\tfrac{1}{2})^2.$$
   Taking square roots and multiplying by $e^{-s/4}$ gives $\sqrt{M_s}\,e^{-s/4} < \phi_s(\frac{1}{2}) e^{-s/4} = \psi_s(0)$ for all $s > 0$.
2. *Decreasing ratio on all of $(0, \infty)$:* Define the tilted mean $h_0(s) := -\frac{d}{ds}\log M_s = \frac{\mathbb{E}[D e^{-s D}]}{\mathbb{E}[e^{-s D}]}$. Since $h_0(0) = \mathbb{E}[D] = \frac{1}{6}$ and $h_0'(s) = -\operatorname{Var}_s(D) < 0$ (variance under the tilted law $d\mathbb{Q}_s \propto e^{-s D}\,d\mathbb{P}$), we have $h_0(s) < \frac{1}{6}$ for all $s > 0$. Setting $f(s) := e^{-s k / 4}$ and $g(s) := M_s^{k/2}$, both $g$ and $h(s) = f(s)/g(s)$ are strictly decreasing on $(0, \infty)$ since $\frac{d}{ds}\log h(s) = -\frac{k}{4} + \frac{k}{2} h_0(s) < -\frac{k}{4} + \frac{k}{12} = -\frac{k}{6} < 0$.
3. *Association:* Applying Lemma 5.2 under the probability measure $\nu$ on $(0, \infty)$ yields
   $$\sigma_k \cdot \tau(r_k) \;=\; \left(\int_{(0, \infty)} f(s)\,d\nu(s)\right)\left(\int_{(0, \infty)} g(s)^2\,d\nu(s)\right)^{1/2} \;\le\; \int_{(0, \infty)} \bigl(\sqrt{M_s}\,e^{-s/4}\bigr)^k\,d\nu(s) \;<\; \int_{(0, \infty)} \psi_s(0)^k\,d\nu(s) \;=\; c_k^{(1)}. \quad \blacksquare$$

*(Remark: an alternative proof via Hölder $(4, 4/3)$ establishes $\psi_s(0) > e^{-s/3}$ by Jensen and $\psi_s(0) > M_s^2$ by exact power series; the unified association proof above is what `Solution.lean` formalizes.)*

### 5. Universal spectral bounds, empirical lower bound, and Chebyshev + Efron–Stein concentration ($q \in (0, 1)$)

Now fix any interior quota $q \in (0, 1)$. Define the geometric-mean spectral factor $\Phi(s) > 0$ by
$$\log \Phi(s) := 2\int_0^{1/2} \log\phi_s(w)\,dw = \frac{s}{12} + \int_0^1 \log\psi_s(u)\,du.$$

**Universal 1D spectral inequalities (Lemma 5.1, U1–U5).** With universal constants $c_1 := \frac{1}{3000}$ and $c_4 := \frac{7}{180 e}$ (independent of $k, q, \nu$), every $s > 0$ satisfies:
- **(U1)** $U_1(s) := \log\Phi(s) - \frac{1}{2}\log M_s = T_1(s) - G_1(s) \ge c_1 \min(s^2, s)$, where $T_1(s) := \frac{s}{12} + \frac{1}{2}\log M_s$ (increasing, with $T_1(s) \ge \frac{7}{360}(s - 1 + e^{-s})$) and $G_1(s) := \log M_s - \int_0^1 \log\psi_s(u)\,du$. In `Solution.lean`, `spectral_U1` certifies (U1) analytically in four regimes: (i) an analytic small-$s$ Taylor/variance bound on $(0, \frac{7}{5}]$ (bounding $G_1(s) \le s^2 e^{s/2}/360$ against $T_1(s) \ge \frac{7}{360}(s^2/2 - s^3/6 + s^4/24 - s^5/120)$); (ii) three compact rational mid-interval certificates on $[\frac{7}{5}, \frac{33}{20}]$, $[\frac{33}{20}, 2]$, and $[2, 3]$ via a $\frac{3}{4}$-secant upper bound on $G_1$ and alternating Taylor bounds on $M_s$; and (iii) an analytic linear-growth tail on $[3, \infty)$ using $T_1(s) \ge \frac{7}{360}(s - 1)$ and the $\psi_s(0) > \frac{1}{2}\psi_s(\frac{1}{2})$ secant cap. *(An equivalent 4-regime proof uses symmetric Poincaré + Popoviciu bounds on $G_1$ and a 3-piece Jensen bound on $M_s$.)*
- **(U2)** $\frac{s}{12} + \log\Phi(s) = U_1(s) + (\frac{s}{12} + \frac{1}{2}\log M_s) > U_1(s) \ge c_1 \min(s^2, s)$ (by strict Jensen, $M_s = \mathbb{E}[e^{-s D}] > e^{-s/6}$).
- **(U3)** $0 < \log\phi_s(\frac{1}{2}) - \log\phi_s(0) \le \frac{1}{4}\min(s^2, s)$ (from $\cosh(s t) \le e^{s^2 t^2 / 2} \le e^{s^2/8}$ for $|t| \le \frac{1}{2}$ and $\phi_s(\frac{1}{2}) = e^{s/4}\psi_s(0) < e^{s/4}\phi_s(0)$).
- **(U4)** $\frac{1}{6} - h_0(s) \ge c_4 \min(s, 1)$ (since $D \in [0, 1]$ gives $\operatorname{Var}_u(D) = \inf_a \frac{\mathbb{E}[(D-a)^2 e^{-u D}]}{M_u} \ge e^{-u}\operatorname{Var}(D) = \frac{7}{180} e^{-u}$, integrated over $[0, \min(s, 1)]$).
- **(U5)** $-\frac{s}{12} \le \frac{1}{2}\log M_s \le -\frac{s}{12} + \frac{s^2}{60}$ (Jensen for the lower bound; $e^{-x} \le 1 - x + \frac{x^2}{2}$ and $1 + y \le e^y$ with $\mathbb{E}[D] = \frac{1}{6}, \mathbb{E}[D^2] = \frac{1}{15}$ give $M_s \le 1 - \frac{s}{6} + \frac{s^2}{30} \le e^{-s/6 + s^2/30}$).

**Uniform empirical lower bound on $c_k^{(q)}$.** Let $X \sim \mathrm{Unif}([0, 1]^k)$, $W_i := |X_i - \frac{1}{2}| \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}[0, \frac{1}{2}]$, and $G_k(t; x) := \frac{1}{k}\sum_{i=1}^k \mathbf{1}\{|x_i - \frac{1}{2}| \le t\}$ (population CDF $2t$). Define the good empirical event $B_k := \{x \in [0, 1]^k : \sup_{t \in [0, 1/2]} |G_k(t; x) - 2t| \le \varepsilon_k\}$. On a uniform grid of $m_k$ points with spacing $\frac{1}{2 m_k} \le \frac{1}{4}\varepsilon_k$, monotonicity of $G_k(\cdot; x)$ and $2t$ reduces the supremum to grid points; in `Solution.lean`, fixing $\varepsilon_k := \frac{1}{1500} = 2 c_1$ and $m_k := 3000$ with Chebyshev's inequality + union bound gives $\lambda_k(B_k^c) \le \delta_k := \frac{2.7 \times 10^{10}}{k} \to 0$ (alternatively, $\varepsilon_k = k^{-1/3}$ with Hoeffding gives exponential $\delta_k \to 0$). For any $C^1$ nondecreasing $g$ on $[0, \frac{1}{2}]$, the Fundamental Theorem of Calculus yields the exact integration-by-parts identity
$$\frac{1}{k}\sum_{i=1}^k g(w_i) - 2\int_0^{1/2} g(w)\,dw \;=\; \int_0^{1/2} g'(t)\bigl(2t - G_k(t; x)\bigr)\,dt.$$
Applying this to $g(w) = \log\phi_s(w)$ gives, for every $x \in B_k$ and *all* $s > 0$ simultaneously,
$$\frac{1}{k}\sum_{i=1}^k \log\phi_s(w_i) \;\ge\; \log\Phi(s) - \varepsilon_k\bigl(\log\phi_s(\tfrac{1}{2}) - \log\phi_s(0)\bigr) \;=:\; \log\Phi_{\varepsilon_k}(s).$$
When $q + \delta_k < 1$, set $\tilde{r}_k := r_k(\mathbf{m}_k; q + \delta_k) \ge r_k$ and $A_k := B_2(\mathbf{m}_k, \tilde{r}_k) \cap [0, 1]^k$. Then $\lambda_k(A_k \cap B_k) \ge (q + \delta_k) - \delta_k = q$, and on $A_k \cap B_k$ we have $\prod_{i=1}^k \psi_s(x_i) \ge e^{-s\tilde{r}_k^2}\Phi_{\varepsilon_k}(s)^k =: F_k(s)$ for every $s > 0$. Integrating against $\nu$ yields the simultaneous lower bound
$$c_k^{(q)} \;\ge\; \int_{(0, \infty)} F_k(s)\,d\nu(s).$$

**Chebyshev and Efron–Stein Poincaré radius bounds.** Since $\|X - \mathbf{m}_k\|_2^2 = \sum_{i=1}^k (X_i - \frac{1}{2})^2$ has exact mean $\frac{k}{12}$ and variance $\frac{k}{180}$:
1. *Ball-radius concentration (Chebyshev):* Setting $K_q := \max\bigl(\sqrt{\frac{1}{90 q}}, \sqrt{\frac{1}{90(1 - q)}}\bigr)$ makes $\frac{1}{180 K_q^2} \le \frac{1}{2}\min(q, 1 - q)$, so Chebyshev's inequality $\mathbb{P}(|\|X - \mathbf{m}_k\|_2^2 - \frac{k}{12}| \ge K_q\sqrt{k}) \le \frac{1}{180 K_q^2}$ directly gives $|r_k^2 - \frac{k}{12}| \le K_q\sqrt{k}$ for *every* $k \ge 1$ (without invoking a CLT).
2. *Quantile continuity via Efron–Stein Poincaré:* For any $h > 0$, define the clamped shell ramp $\varphi(x) := \min\bigl(1, \max\bigl(0, (\|x - \mathbf{m}_k\|_2^2 - r_k^2)/h\bigr)\bigr)$, which equals $0$ on the inner ball $A$ ($\lambda_k(A) = q$), equals $1$ on $B := \{\|x - \mathbf{m}_k\|_2^2 > r_k^2 + h\}$ ($\lambda_k(B) = 1 - q_h$ where $q_h := V_{\mathbf{m}_k}(\sqrt{r_k^2 + h})$), and varies only on the shell $E := \{r_k^2 < \|x - \mathbf{m}_k\|_2^2 \le r_k^2 + h\}$ ($\lambda_k(E) = q_h - q$). Splitting $\int (\varphi - m)^2$ over $A$ and $B$ (and checking $m \le \frac{1}{2}$ vs $m \ge \frac{1}{2}$) forces $\operatorname{Var}(\varphi) \ge \frac{1}{4} q(1 - q_h)$. Meanwhile, holding $x_{-i}$ fixed and varying $x_i \in [0, 1]$, $\varphi$ only changes on the interval $|x_i - \frac{1}{2}| \in [t_1, t_2] \subseteq [0, \frac{1}{2}]$ where the 1D slice meets $E$, giving $|\varphi(x^{(i,u)}) - \varphi(x^{(i,v)})| \le \frac{t_2 - t_1}{h}$ and hence $\operatorname{Var}_i(\varphi) \le \frac{(t_2 - t_1)^2}{h^2} \le \frac{t_2 - t_1}{2 h^2} \le \frac{1}{2 h^2}\lambda_1(E_{\text{slice}})$ (since $t_2 - t_1 \le \frac{1}{2}$). By the Efron–Stein Poincaré inequality on $[0, 1]^k$ ($\operatorname{Var}(\varphi) \le \sum_{i=1}^k \mathbb{E}[\operatorname{Var}_i(\varphi)]$),
   $$\frac{1}{4} q(1 - q_h) \;\le\; \operatorname{Var}(\varphi) \;\le\; \frac{k}{2 h^2}\lambda_k(E) \;=\; \frac{k}{2 h^2}(q_h - q).$$
   Setting $h := \sqrt{\frac{2 k \delta_k}{q(1 - q - \delta_k)}}$ forces $q_h \ge q + \delta_k$ (if $q_h < q + \delta_k$, then $\frac{1}{4} q(1 - q - \delta_k) < \frac{1}{4} q(1 - q_h) \le \frac{k}{2 h^2}(q_h - q) < \frac{k}{2 h^2}\delta_k = \frac{1}{4} q(1 - q - \delta_k)$, contradiction). Therefore
   $$0 \;\le\; \tilde{r}_k^2 - r_k^2 \;=\; \gamma_k\sqrt{k} \;\le\; \sqrt{\frac{2 k \delta_k}{q(1 - q - \delta_k)}}, \qquad \gamma_k := \frac{\tilde{r}_k^2 - r_k^2}{\sqrt{k}} \;\xrightarrow{k \to \infty}\; 0.$$

### 6. Three-region spectral assembly and finite-$k$ non-monotonicity

Set $c_0 := \frac{c_1}{2} = \frac{1}{6000}$. Since $\varepsilon_k \le 2 c_1$, (U1)–(U3) imply $\log\Phi_{\varepsilon_k}(s) - \frac{1}{2}\log M_s \ge c_0\min(s^2, s)$ and $\frac{s}{12} + \log\Phi_{\varepsilon_k}(s) \ge c_0\min(s^2, s)$ for all $s > 0$. Fix constants in strict acyclic order:
1. $M = M(q) \ge 1$ with $M > \frac{2 K_q}{c_4}$ and $e^{-c_0 M^2 / 8} \le \frac{1}{10}$;
2. $C(q) := \frac{(K_q + 1)^2}{4 c_0}$ and $\kappa := \min\bigl(e^{-C(q)},\, \exp(-1 - K_q M - \frac{M^2}{60})\bigr) > 0$;
3. Using $\nu(\{0\}) = 0 \implies \lim_{\eta \downarrow 0}\nu((0, \eta]) = 0$, pick $\eta = \eta(q, M, \nu) \in (0, 1]$ with $\frac{\sqrt{\nu((0, \eta])}\,e^{C(q)/2}}{2\sqrt{\kappa}} \le \frac{1}{10}$;
4. Pick $k_0 = k_0(q, M, \eta, \nu) \ge 1$ so that for all $k \ge k_0$: $q + \delta_k < 1$, $s_k := M k^{-1/2} < \eta$, $\gamma_k \le \min(1, \frac{1}{M}, \frac{c_0 M}{8})$, $\sqrt{k} \ge \max(M, \frac{2 K_q}{c_4}, \frac{2(K_q + 1)}{c_0 \eta})$, $\frac{\sqrt{\nu((0, s_k])}}{\kappa} \le \frac{1}{10}$, $-\frac{M}{24}\sqrt{k} + \frac{M^2}{60} + 1 \le -\frac{c_0}{8} M^2$, and $\frac{e^{-c_0 \eta^2 k / 4}}{2\sqrt{\kappa}} \le \frac{1}{10}$.

For $k \ge k_0$, partition $(0, \infty)$ into three regions: $I_1 := (0, s_k]$, $J_2 := (s_k, \eta]$, $J_3 := (\eta, \infty)$, with $I_2 := J_2 \cup J_3 = (s_k, \infty)$. For any $E \subseteq (0, \infty)$, write $S_E := \int_E M_s^k\,d\nu$, $A_E := \int_E e^{-s r_k^2}\,d\nu$, $C_E := \int_E F_k(s)\,d\nu$ (and $S_j, A_j, C_j$ for $I_j$). Four pointwise bounds hold:
- **(P1)** For all $s > 0$, $\log\frac{F_k(s)}{e^{-2 s r_k^2}} \ge c_0 k\min(s^2, s) - (K_q + 1) s\sqrt{k} \ge -C(q)$ (completing the square on $(0, 1]$), so $e^{-2 s r_k^2} \le e^{C(q)} F_k(s)$ everywhere; on $J_3 = (\eta, \infty)$, $\sqrt{k} \ge \frac{2(K_q+1)}{c_0 \eta}$ improves this to $e^{-2 s r_k^2} \le e^{-\frac{1}{2} c_0 \eta^2 k} F_k(s)$.
- **(P2)** On $I_1 = (0, M k^{-1/2}]$, (U5) gives $\log\frac{F_k(s)}{M_s^k} \ge -M\gamma_k - s K_q\sqrt{k} - \frac{k s^2}{60} \ge -1 - K_q M - \frac{M^2}{60}$, so both $M_s^k \le \kappa^{-1} F_k(s)$ and $e^{-2 s r_k^2} \le \kappa^{-1} F_k(s)$ hold on $I_1$.
- **(P3)** On $I_2 = (s_k, \infty)$, $\log\frac{F_k(s)}{e^{-s r_k^2} M_s^{k/2}} \ge c_0 k\min(s^2, s) - s\gamma_k\sqrt{k} \ge \frac{c_0}{2} M^2$, so $e^{-s r_k^2} M_s^{k/2} \le e^{-\frac{c_0}{2} M^2} F_k(s) \le \frac{1}{10} F_k(s)$.
- **(P4)** On $I_2$, (U4) gives $\frac{d}{ds}\log\frac{e^{-s r_k^2}}{M_s^{k/2}} = (\frac{k}{12} - r_k^2) - \frac{k}{2}(\frac{1}{6} - h_0(s)) \le K_q\sqrt{k} - \frac{c_4}{2} k\min(s, 1) < 0$ (using $M > \frac{2 K_q}{c_4}$ on $(s_k, 1]$ and $\sqrt{k} > \frac{2 K_q}{c_4}$ on $(1, \infty)$), so $h(s) := e^{-s r_k^2}/M_s^{k/2}$ is strictly decreasing on $I_2$.

Splitting $\sigma_k = \sqrt{S_1 + S_2} \le \sqrt{S_1} + \sqrt{S_2}$ and $\tau(r_k) = A_1 + A_{J_2} + A_{J_3} = A_1 + A_2$ produces five cross terms, each bounded by $\frac{1}{10}$ of $C_1$, $C_2$, or $C_1 + C_2$:
1. $\sqrt{S_1}\,A_1 \le \frac{\sqrt{\nu(I_1)}}{\kappa} C_1 \le \frac{1}{10} C_1$ (Cauchy–Schwarz on $I_1$ + (P2));
2. $\sqrt{S_2}\,A_2 \le e^{-\frac{c_0}{2} M^2} C_2 \le \frac{1}{10} C_2$ (Lemma 5.2 on $\nu_2(\cdot) = \nu(\cdot \cap I_2)/\nu(I_2)$ via (P4), then (P3));
3. $\sqrt{S_1}\,A_{J_2} \le \frac{\sqrt{\nu((0, \eta])}\,e^{C(q)/2}}{2\sqrt{\kappa}}(C_1 + C_{J_2}) \le \frac{1}{10}(C_1 + C_2)$ (Cauchy–Schwarz + (P1), (P2) + AM–GM);
4. $\sqrt{S_1}\,A_{J_3} \le \frac{e^{-\frac{1}{4} c_0 \eta^2 k}}{2\sqrt{\kappa}}(C_1 + C_{J_3}) \le \frac{1}{10}(C_1 + C_2)$ (Cauchy–Schwarz + (P1), (P2) + AM–GM);
5. $\sqrt{S_2}\,A_1 \le \int_{I_1} M_{s_k}^{k/2} e^{-s r_k^2}\,d\nu(s) \le e^{-\frac{c_0}{8} M^2} C_1 \le \frac{1}{10} C_1$ (using $S_2 \le M_{s_k}^k$ and splitting $I_1$ at $\frac{1}{2} s_k$: on $[\frac{1}{2} s_k, s_k]$, $\log M_{s_k} \le \log M_s$ leaves $-c_0 k s^2 + s\gamma_k\sqrt{k} \le -\frac{c_0}{8} M^2$; on $(0, \frac{1}{2} s_k)$, (U5) gives $\frac{k}{2}(\log M_{s_k} - \log M_s) + s\gamma_k\sqrt{k} \le -\frac{M}{24}\sqrt{k} + \frac{M^2}{60} + 1 \le -\frac{c_0}{8} M^2$).

Summing all five bounds (with $C_1 + C_2 = \int_{(0,\infty)} F_k\,d\nu > 0$ since $F_k > 0$ and $\nu((0, \infty)) = 1$) gives, for all $k \ge k_0$,
$$\sigma_k \cdot \tau(r_k) \;\le\; \frac{4}{10} C_1 + \frac{3}{10} C_2 \;<\; C_1 + C_2 \;\le\; c_k^{(q)}.$$

**Why $k_0 > 1$ is needed for $q < 1$, and why no unique crossover holds.** For $k = 1$ and $q = 0.05$ with $\tau(d) = e^{-\lambda d}$, exact integration shows the center anecdote strictly beats the statistic for $\lambda = 1$ ($0.9753 > 0.9170$), $\lambda = 5$ ($0.8825 > 0.6481$), and $\lambda = 10$ ($0.7788 > 0.4681$). More subtly, when $q < \frac{1}{2}$, $r_k^2 < \frac{k}{12}$, so $h(s) = e^{-s r_k^2}/M_s^{k/2}$ actually *increases* on $(0, s^*(k))$ with $s^*(k) \asymp k^{-1/2}$ (preventing Lemma 5.2 from applying on all of $(0, \infty)$). Exploiting this exact mechanism, a two-scale Gaussian mixture $\tau(d) = w_1 e^{-s_1 d^2} + (1 - w_1) e^{-s_2 d^2}$ ($s_1 = 10^{-12}$, $s_2 \approx 0.1789$, $w_1 \approx 2.93 \times 10^{-123}$, quantile $z = -8$) reverses non-monotonically: the statistic wins at $k = 1{,}000$ and $k = 5{,}000$ (saddlepoint signal-scale ratios $1.134$ and $2.438$), the anecdote **re-overtakes** the statistic at $k = 10{,}000$ (ratio $0.1244$), and the statistic permanently wins from $k = 15{,}000$ onward (ratio $\approx 1.63 \times 10^{30}$). Such reversals cannot repeat infinitely often for a fixed $\nu$ because triggering a reversal at $s \asymp k_n^{-1/2}$ requires putting non-vanishing $\nu$-mass near $k_n^{-1/2}$, contradicting $\lim_{\eta \downarrow 0} \nu((0, \eta]) = 0$.

---

## Lean 4 formalization

Formalized end-to-end in `9,113` lines of Lean `4.36.0` (standard axioms `[propext, Classical.choice, Quot.sound]` only, double `leanchecker` replay passed, independent scope review `ACCEPT`, zero escape hatches). Every piece—including Schoenberg's representation via Helly selection (`schoenberg_representation`), center optimality (`anec_prob_le_center`), the unified association proof for $q = 1$, the analytic 4-piece `spectral_U1` certificate, Chebyshev + Efron–Stein Poincaré radius concentration, and the three-region assembly—is proved from scratch inside [Solution.lean](lean/Solution.lean). Headline theorems:

```lean
theorem fe253_q_eq_one {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {k : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → (Fin k → ℝ) → ℝ) (hf : IsGaussianProcessOnCube P k μ τ f)
    (m_stat : Ω → (Fin k → ℝ) → ℝ)
    (hm_stat : IsCondExpVersion P k f (statIntegral k f) m_stat)
    (m_anec : (Fin k → ℝ) → Ω → (Fin k → ℝ) → ℝ)
    (hm_anec : ∀ x₀ ∈ Cube k, IsCondExpVersion P k f (fun ω => f ω x₀) (m_anec x₀)) :
    sSup ((fun x₀ => passageProb P k v₀ 1 (m_anec x₀)) '' Cube k) <
      passageProb P k v₀ 1 m_stat

theorem fe253_main {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (f : Ω → (Fin k → ℝ) → ℝ) (_hf : IsGaussianProcessOnCube P k μ τ f)
        (m_stat : Ω → (Fin k → ℝ) → ℝ)
        (_hm_stat : IsCondExpVersion P k f (statIntegral k f) m_stat)
        (m_anec : (Fin k → ℝ) → Ω → (Fin k → ℝ) → ℝ)
        (_hm_anec : ∀ x₀ ∈ Cube k, IsCondExpVersion P k f (fun ω => f ω x₀) (m_anec x₀)),
        sSup ((fun x₀ => passageProb P k v₀ q (m_anec x₀)) '' Cube k) <
          passageProb P k v₀ q m_stat
```

[Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md) · Human review pending
