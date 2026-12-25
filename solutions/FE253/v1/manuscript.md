## Verdict

**`proof`**

For every admissible choice of primitives $(\mu, v_0, \tau)$ with $v_0 > \mu$ and every fixed quota $q \in (0, 1]$, there exists a finite dimension $k_0 = k_0(q, \tau)$ such that for all $k \ge k_0$, the ex ante adoption probability under the population statistic $\bar{f} = \int_{[0,1]^k} f(x)\,dx$ strictly exceeds the supremum of the ex ante adoption probability over all single-anecdote locations $x_0 \in [0,1]^k$.

Moreover, two sharp structural refinements emerge from the proof:
1. **Unanimous quota ($q = 1$) holds in every dimension ($k_0 = 1$):** for every $k \ge 1$, the statistic strictly beats the optimal single anecdote.
2. **No convexity or unique-crossover assumption is needed:** the asymptotic strict dominance holds for *every* continuous isotropic kernel valid in all dimensions with $\tau(0) = 1$ and $\lim_{d\to\infty}\tau(d) = 0$ (i.e., every Borel probability measure $\nu$ on $(0,\infty)$ in Schoenberg's representation). At the same time, we construct an explicit multi-scale mixture showing that the statistic-versus-anecdote ranking can reverse non-monotonically at large finite dimensions (e.g., statistic wins at $k = 5{,}000$, loses at $k = 10{,}000$, and permanently wins for $k \ge 15{,}000$), confirming that no unique crossover exists in general and explaining why the proof's three-region spectral decomposition is structurally necessary.

All exact rational certificates, analytical bounds, and numerical experiments are verified in verify.py.

## Statement

Let $k \ge 1$ be an integer, and let citizens be uniformly distributed on the $k$-dimensional unit cube $[0,1]^k$ equipped with Lebesgue measure $\lambda_k$. Fix $\mu \in \mathbb{R}$, $v_0 > \mu$, and a function $\tau : [0, \infty) \to \mathbb{R}$ independent of $k$ such that:
1. $\tau \in C^2([0,\infty))$, $\tau(d) > 0$ and $\tau''(d) \ge 0$ for all $d \in [0,\infty)$ (twice continuously differentiable, positive, weakly convex);
2. $\tau(0) = 1$, $-\infty < \tau'(d) < 0$ for all $d \in [0,\infty)$, and $\lim_{d\to\infty}\tau(d) = 0$;
3. for every $k \ge 1$, the kernel $K_k(x, y) := \tau(\|x - y\|_2)$ is a valid covariance kernel on $[0,1]^k$, and the centered-shifted Gaussian process $\{f(x)\}_{x \in [0,1]^k}$ with constant mean $\mathbb{E}[f(x)] = \mu$ and covariance $\operatorname{Cov}(f(x), f(y)) = \tau(\|x - y\|_2)$ has jointly measurable, integrable sample paths.

Before outcomes are realized, the advocate commits either to reveal the population statistic
$$
\bar{f} := \int_{[0,1]^k} f(y)\,dy,
$$
or to reveal $(x_0, f(x_0))$ for a pre-selected citizen $x_0 \in [0,1]^k$. After observing the public evidence $\mathcal{E}$, citizen $x \in [0,1]^k$ votes for the proposal if and only if $\mathbb{E}[f(x) \mid \mathcal{E}] \ge v_0$. For a fixed quota $q \in (0, 1]$, the proposal passes if and only if the approving mass satisfies
$$
\lambda_k\bigl(\{x \in [0,1]^k : \mathbb{E}[f(x) \mid \mathcal{E}] \ge v_0\}\bigr) \ge q.
$$
Let $P_k^{\mathrm{stat}}(q)$ and $P_k^{\mathrm{anec}}(x_0; q)$ denote the ex ante passage probabilities under $\bar{f}$ and under the single anecdote $(x_0, f(x_0))$, respectively.

**Theorem.** *For every admissible $(\mu, v_0, \tau)$ and every fixed $q \in (0, 1]$, there exists a finite integer $k_0 = k_0(q, \tau) \ge 1$ (with $k_0 = 1$ when $q = 1$) such that for all $k \ge k_0$,*
$$
P_k^{\mathrm{stat}}(q) > \sup_{x_0 \in [0,1]^k} P_k^{\mathrm{anec}}(x_0; q).
$$

## Argument

### 1. Exact passage probabilities and reduction to effective signal scales

Set $\Delta := v_0 - \mu > 0$, and let $\Phi_{\mathcal{N}}(z) := \frac{1}{\sqrt{2\pi}}\int_{-\infty}^z e^{-t^2/2}\,dt$ denote the standard normal cumulative distribution function. (We reserve $\Phi(s)$ below for a spectral integral.)

**Lemma 1.1 (Joint Gaussianity of $(f(x), \bar{f})$).** *For every $k \ge 1$ and every $x \in [0,1]^k$, the pair $(f(x), \bar{f})$ is bivariate normal with $\mathbb{E}[\bar{f}] = \mu$,*
$$
c_k(x) := \operatorname{Cov}(f(x), \bar{f}) = \int_{[0,1]^k} \tau(\|x - y\|_2)\,dy, \qquad \sigma_k^2 := \operatorname{Var}(\bar{f}) = \iint_{[0,1]^k \times [0,1]^k} \tau(\|x - y\|_2)\,dx\,dy.
$$

*Proof.* Since $\tau$ is weakly convex on $[0,\infty)$ with $\tau(0) = 1$ and $-\infty < \tau'(0) < 0$, we have $1 - \tau(d) \le |\tau'(0)|\,d$ for all $d \ge 0$. Hence $\mathbb{E}[(f(x) - f(y))^2] = 2(1 - \tau(\|x - y\|_2)) \le 2|\tau'(0)|\,\|x - y\|_2$ for all $x, y \in [0,1]^k$. The canonical Gaussian pseudometric satisfies $d_f(x, y) \le \sqrt{2|\tau'(0)|}\,\|x - y\|_2^{1/2}$, whose covering numbers on $[0,1]^k$ satisfy $N(\varepsilon, [0,1]^k, d_f) \lesssim \varepsilon^{-2k}$. By Dudley's entropy integral theorem (or Kolmogorov's continuity theorem for Gaussian increments, since $\mathbb{E}[(f(x)-f(y))^{2p}] = (2p-1)!!\,(2(1-\tau(\|x-y\|_2)))^p \le C_p \|x-y\|_2^p$ for $p > k$), there exists a modification $\tilde{f}$ of $f$ with everywhere continuous sample paths on $[0,1]^k$. Because $f$ is jointly measurable, Tonelli's theorem yields
$$
\mathbb{E}\left[\int_{[0,1]^k} \mathbf{1}\{f(\omega, y) \neq \tilde{f}(\omega, y)\}\,dy\right] = \int_{[0,1]^k} \mathbb{P}\bigl(f(y) \neq \tilde{f}(y)\bigr)\,dy = 0,
$$
so almost surely $f(\omega, y) = \tilde{f}(\omega, y)$ for $\lambda_k$-a.e. $y \in [0,1]^k$, and thus $\bar{f} = \int_{[0,1]^k} \tilde{f}(y)\,dy$ almost surely. Because $\tilde{f}$ is continuous on the compact cube $[0,1]^k$, the Riemann sums $\tilde{g}_n := n^{-k}\sum_{j \in \{0,\dots,n-1\}^k} \tilde{f}(j/n)$ converge almost surely (and in $L^2$, by uniform continuity of $\tau(\|u-v\|_2)$ on $[0,1]^k \times [0,1]^k$) to $\bar{f}$. For each fixed $x$, $f(x) = \tilde{f}(x)$ a.s., and each $(\tilde{f}(x), \tilde{g}_n)$ is bivariate normal; taking $n \to \infty$ gives bivariate normality of $(f(x), \bar{f})$ with the stated mean and covariances. $\blacksquare$

Because $\tau > 0$ everywhere and $[0,1]^k$ is compact, $c_k$ is continuous and strictly positive on $[0,1]^k$, and $\sigma_k^2 = \int_{[0,1]^k} c_k(x)\,dx > 0$.

**Proposition 1.2 (Exact passage probabilities).** *Define for $q \in (0, 1]$ and $x_0 \in [0,1]^k$:*
$$
c_k^{(q)} := \sup\bigl\{t \in \mathbb{R} : \lambda_k(\{x \in [0,1]^k : c_k(x) \ge t\}) \ge q\bigr\},
$$
$$
r_k(x_0; q) := \inf\bigl\{r \ge 0 : \lambda_k(B_2(x_0, r) \cap [0,1]^k) \ge q\bigr\},
$$
*where $B_2(x_0, r) := \{x \in \mathbb{R}^k : \|x - x_0\|_2 \le r\}$. Then*
$$
P_k^{\mathrm{stat}}(q) = 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta \sigma_k}{c_k^{(q)}}\right), \qquad P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\tau(r_k(x_0; q))}\right).
$$

*Proof.*
- *Statistic:* Writing $Z := (\bar{f} - \mu)/\sigma_k \sim \mathcal{N}(0, 1)$, the canonical version of citizen $x$'s conditional expectation is $\mathbb{E}[f(x) \mid \bar{f}] = \mu + \frac{c_k(x)}{\sigma_k} Z$. For $Z \le 0$, no citizen votes yes (since $c_k(x) > 0$ and $\Delta > 0$). For $Z > 0$, citizen $x$ votes yes iff $c_k(x) \ge \Delta \sigma_k / Z$. The survival function $F_{\mathrm{stat}}(t) := \lambda_k(\{x \in [0,1]^k : c_k(x) \ge t\})$ is nonincreasing and left-continuous (by continuity from above of the finite measure $\lambda_k$). Therefore $F_{\mathrm{stat}}(c_k^{(q)}) \ge q$ while $F_{\mathrm{stat}}(t) < q$ for all $t > c_k^{(q)}$, so $F_{\mathrm{stat}}(t) \ge q \iff t \le c_k^{(q)}$. Note $c_k^{(q)} \ge \min_{x \in [0,1]^k} c_k(x) > 0$. Thus the policy passes iff $Z > 0$ and $\Delta \sigma_k / Z \le c_k^{(q)}$, i.e., iff $Z \ge \Delta \sigma_k / c_k^{(q)}$, giving $P_k^{\mathrm{stat}}(q) = 1 - \Phi_{\mathcal{N}}(\Delta \sigma_k / c_k^{(q)})$.
- *Single anecdote:* Since $\operatorname{Var}(f(x_0)) = \tau(0) = 1$, $W := f(x_0) - \mu \sim \mathcal{N}(0, 1)$ and $\mathbb{E}[f(x) \mid f(x_0)] = \mu + \tau(\|x - x_0\|_2) W$. The volume function $V_{x_0}(r) := \lambda_k(B_2(x_0, r) \cap [0,1]^k)$ is continuous on $[0,\infty)$ (spheres have $\lambda_k$-measure zero), equals $0$ at $r = 0$, equals $1$ at $r = \max_{x \in [0,1]^k}\|x - x_0\|_2$, and is strictly increasing on $[0, \max_{x \in [0,1]^k}\|x - x_0\|_2]$ because $[0,1]^k$ is convex with nonempty interior. Hence $r_k(x_0; q) > 0$ is the unique radius with $V_{x_0}(r_k(x_0; q)) = q$, and $V_{x_0}(r) \ge q \iff r \ge r_k(x_0; q)$. Since $\tau$ is continuous and strictly decreasing from $1$ to $0$, for $W > 0$ with $\Delta/W \le 1$, citizen $x$ votes yes iff $\|x - x_0\|_2 \le \tau^{-1}(\Delta/W)$, so passage holds iff $\tau^{-1}(\Delta/W) \ge r_k(x_0; q) \iff W \ge \Delta / \tau(r_k(x_0; q))$. Because $\tau(r_k(x_0; q)) \in (0, 1)$, this condition automatically implies $W > \Delta > 0$, giving $P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}(\Delta / \tau(r_k(x_0; q)))$. $\blacksquare$

Since $\Delta > 0$ and $s \mapsto 1 - \Phi_{\mathcal{N}}(\Delta/s)$ is strictly increasing on $(0,\infty)$, the comparison between statistic and anecdote is independent of $\mu$ and $v_0 > \mu$:
$$
P_k^{\mathrm{stat}}(q) > \sup_{x_0 \in [0,1]^k} P_k^{\mathrm{anec}}(x_0; q) \iff \frac{c_k^{(q)}}{\sigma_k} > \sup_{x_0 \in [0,1]^k} \tau\bigl(r_k(x_0; q)\bigr).
$$

### 2. Optimality of the cube center for a single anecdote

Let $\mathbf{m}_k := (\tfrac{1}{2}, \dots, \tfrac{1}{2}) \in [0,1]^k$ denote the center of the cube.

**Lemma 2.1 (Center optimality).** *For every $k \ge 1$, every $x_0 \in [0,1]^k$, and every $r \ge 0$,*
$$
\lambda_k\bigl(B_2(x_0, r) \cap [0,1]^k\bigr) \le \lambda_k\bigl(B_2(\mathbf{m}_k, r) \cap [0,1]^k\bigr).
$$
*Consequently, $r_k(x_0; q) \ge r_k(\mathbf{m}_k; q)$ for all $x_0 \in [0,1]^k$ and $q \in (0, 1]$, and*
$$
\sup_{x_0 \in [0,1]^k} P_k^{\mathrm{anec}}(x_0; q) = P_k^{\mathrm{anec}}(\mathbf{m}_k; q) = 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\tau(r_k(\mathbf{m}_k; q))}\right).
$$

*Proof.* We replace the coordinates of $x_0 = (x_{0,1}, \dots, x_{0,k})$ by $\tfrac{1}{2}$ one at a time. Fix $i \in \{1, \dots, k\}$ and all other coordinates $y_{-i} \in [0,1]^{k-1}$, and set $\rho^2 := r^2 - \sum_{j \neq i} (y_j - x_{0,j})^2$. If $\rho^2 < 0$, the one-dimensional slice $\{y_i \in [0,1] : |y_i - u| \le \rho\}$ is empty for every $u \in [0,1]$. If $\rho^2 \ge 0$ (taking $\rho \ge 0$), the slice is $[0,1] \cap [u - \rho, u + \rho]$, whose one-dimensional Lebesgue measure is
$$
L(u, \rho) := \max\bigl(0, \min(1, u + \rho) - \max(0, u - \rho)\bigr).
$$
At $u = \tfrac{1}{2}$, if $\rho \ge \tfrac{1}{2}$ then $[0,1] \cap [\tfrac{1}{2} - \rho, \tfrac{1}{2} + \rho] = [0,1]$ has length $1 \ge L(u, \rho)$; if $0 \le \rho < \tfrac{1}{2}$ then $[\tfrac{1}{2} - \rho, \tfrac{1}{2} + \rho] \subseteq [0,1]$ has length $2\rho \ge L(u, \rho)$. Integrating over $y_{-i} \in [0,1]^{k-1}$ by Fubini's theorem shows that replacing $x_{0,i}$ with $\tfrac{1}{2}$ never decreases $\lambda_k(B_2(x_0, r) \cap [0,1]^k)$. Iterating over $i = 1, \dots, k$ yields the first claim. Since $V_{x_0}(r) \le V_{\mathbf{m}_k}(r)$ for all $r \ge 0$, taking lower $q$-quantiles gives $r_k(x_0; q) \ge r_k(\mathbf{m}_k; q)$, and strict monotonicity of $\tau$ gives the supremum identity. $\blacksquare$

Writing $r_k := r_k(\mathbf{m}_k; q)$, our goal is therefore to prove that for all sufficiently large $k$ (and all $k \ge 1$ when $q = 1$),
$$
c_k^{(q)} > \sigma_k \cdot \tau(r_k).
$$

### 3. Schoenberg representation via isometric cube embedding

**Lemma 3.1 (Schoenberg representation).** *There exists a unique Borel probability measure $\nu$ on $(0,\infty)$ such that*
$$
\tau(d) = \int_{(0,\infty)} e^{-s d^2}\,d\nu(s) \qquad \forall d \ge 0.
$$

*Proof.* First, we show that $(x, y) \mapsto \tau(\|x - y\|_2)$ is positive semidefinite on $\mathbb{R}^d$ for every $d \ge 1$. Given any $m \ge 1$, any $y^{(1)}, \dots, y^{(m)} \in \mathbb{R}^d$, and any $a_1, \dots, a_m \in \mathbb{R}$, choose a shift $v \in \mathbb{R}^d$ and an integer $R \ge 1$ such that $z^{(j)} := y^{(j)} + v \in [0, R]^d$ for all $j = 1, \dots, m$. Let $k := d R^2$ and define $x^{(j)} \in [0,1]^k$ by concatenating $R^2$ identical copies of $\frac{1}{R} z^{(j)} \in [0,1]^d$. Then for all $i, j \in \{1, \dots, m\}$,
$$
\|x^{(i)} - x^{(j)}\|_2^2 = R^2 \cdot \left\|\frac{1}{R} z^{(i)} - \frac{1}{R} z^{(j)}\right\|_2^2 = \|z^{(i)} - z^{(j)}\|_2^2 = \|y^{(i)} - y^{(j)}\|_2^2.
$$
Because $\tau(\|\cdot\|_2)$ is a valid covariance kernel on $[0,1]^k$, we obtain $\sum_{i,j} a_i a_j \tau(\|y^{(i)} - y^{(j)}\|_2) = \sum_{i,j} a_i a_j \tau(\|x^{(i)} - x^{(j)}\|_2) \ge 0$.

By Schoenberg's theorem (1938) and Bernstein's theorem on completely monotone functions, a continuous function $\tau : [0,\infty) \to \mathbb{R}$ defines a positive semidefinite radial kernel $\tau(\|x - y\|_2)$ on $\mathbb{R}^d$ for every $d \ge 1$ if and only if $\tau(d) = \int_{[0,\infty)} e^{-s d^2}\,d\nu(s)$ for a unique finite nonnegative Borel measure $\nu$ on $[0,\infty)$. Evaluating at $d = 0$ gives $\nu([0,\infty)) = \tau(0) = 1$. Since $0 \le e^{-s d^2} \le 1$ and $e^{-s d^2} \to \mathbf{1}_{\{0\}}(s)$ pointwise as $d \to \infty$, the Dominated Convergence Theorem yields $\nu(\{0\}) = \lim_{d\to\infty}\tau(d) = 0$. Hence $\nu((0,\infty)) = 1$. $\blacksquare$

For $s > 0$ and $u \in [0, 1]$, define the one-dimensional Gaussian primitives
$$
\psi_s(u) := \int_0^1 e^{-s(u - v)^2}\,dv, \qquad M_s := \int_0^1 \psi_s(u)\,du = \iint_{[0,1]^2} e^{-s(u - v)^2}\,du\,dv.
$$
Because $e^{-s\|x-y\|_2^2} = \prod_{i=1}^k e^{-s(x_i - y_i)^2} > 0$ is jointly continuous and nonnegative, Tonelli's theorem gives the exact spectral representations
$$
c_k(x) = \int_{(0,\infty)} \left(\prod_{i=1}^k \psi_s(x_i)\right) d\nu(s), \qquad \sigma_k^2 = \int_{(0,\infty)} M_s^k\,d\nu(s), \qquad \tau(r_k) = \int_{(0,\infty)} e^{-s r_k^2}\,d\nu(s).
$$
Notice that $\psi_s'(u) = \frac{d}{du}\int_{-u}^{1-u} e^{-s t^2}\,dt = e^{-s u^2} - e^{-s(1 - u)^2}$, so for every $s > 0$, $\psi_s(u)$ is symmetric about $u = \tfrac{1}{2}$, strictly increasing on $[0, \tfrac{1}{2}]$, and strictly decreasing on $[\tfrac{1}{2}, 1]$, with
$$
\psi_s(0) = \psi_s(1) = \int_0^1 e^{-s t^2}\,dt < M_s < \psi_s(\tfrac{1}{2}) = 2\int_0^{1/2} e^{-s t^2}\,dt < 2\psi_s(0).
$$
Furthermore, since $|U - V|$ for independent $U, V \sim \mathrm{Unif}[0,1]$ has density $2(1 - t)$ on $[0,1]$,
$$
M_s = 2\int_0^1 (1 - t)e^{-s t^2}\,dt = 2\psi_s(0) - \frac{1 - e^{-s}}{s}.
$$

### 4. Unanimous quota $q = 1$: strict dominance for every $k \ge 1$

We first resolve $q = 1$ completely for *all* dimensions $k \ge 1$.

**Lemma 4.1 (Exact spectral inequalities for $q = 1$).** *For every $s > 0$,*
$$
\psi_s(0) > e^{-s/3} \qquad \text{and} \qquad \psi_s(0) > M_s^2.
$$

*Proof.* The first inequality is strict Jensen's inequality applied to the strictly convex function $y \mapsto e^{-s y}$ and the nonconstant random variable $T^2$ ($T \sim \mathrm{Unif}[0,1]$, $\mathbb{E}[T^2] = \tfrac{1}{3}$): $\psi_s(0) = \mathbb{E}[e^{-s T^2}] > e^{-s/3}$.

For the second inequality, multiply by $e^{2s}$ and expand in power series in $s > 0$:
$$
e^s \psi_s(0) = \int_0^1 e^{s(1 - t^2)}\,dt = \sum_{m=0}^\infty \frac{a_m}{m!} s^m, \qquad e^s M_s = 2\int_0^1 (1 - t)e^{s(1 - t^2)}\,dt = \sum_{m=0}^\infty \frac{b_m}{m!} s^m,
$$
where
$$
a_m := \int_0^1 (1 - t^2)^m\,dt = \frac{4^m (m!)^2}{(2m+1)!}, \qquad b_m := 2\int_0^1 (1 - t)(1 - t^2)^m\,dt = 2 a_m - \frac{1}{m + 1}.
$$
Notice $a_0 = 1$, $a_{m+1} = \frac{2m+2}{2m+3} a_m$ (so $(a_m)$ is strictly decreasing), and $0 < b_m < 2 a_m$ for all $m \ge 0$. Multiplying $e^s \psi_s(0)$ by $e^s = \sum_{r=0}^\infty \frac{s^r}{r!}$ and symmetrizing $(m, r)$ gives
$$
e^{2s}\bigl(\psi_s(0) - M_s^2\bigr) = \sum_{n=0}^\infty c_n s^n, \qquad c_n := \sum_{m=0}^n \frac{1}{m!(n-m)!}\, P(m, n-m),
$$
where $P(m, r) := \frac{a_m + a_r}{2} - b_m b_r$. Direct exact arithmetic for $n = 0, 1, 2, 3, 4$ (using $a_0 = 1, b_0 = 1$; $a_1 = \frac{2}{3}, b_1 = \frac{5}{6}$; $a_2 = \frac{8}{15}, b_2 = \frac{11}{15}$; $a_3 = \frac{16}{35}, b_3 = \frac{93}{140}$; $a_4 = \frac{128}{315}, b_4 = \frac{193}{315}$) yields
$$
c_0 = 0, \qquad c_1 = 0, \qquad c_2 = \frac{1}{180} > 0, \qquad c_3 = \frac{13}{1260} > 0, \qquad c_4 = \frac{29}{3150} > 0.
$$
We claim that $P(m, r) > 0$ whenever $\max(m, r) \ge 3$, which immediately implies $c_n > 0$ for all $n \ge 5$, and hence $e^{2s}(\psi_s(0) - M_s^2) > 0$ for all $s > 0$. By symmetry assume $m \ge r$ and $m \ge 3$. First observe that $a_{12} = \frac{4194304}{16900975} < \frac{1}{4}$ (since $4 \times 4194304 = 16777216 < 16900975$), so $a_m < \frac{1}{4}$ for all $m \ge 12$.
- *Case 1: $m \ge 3$ and $r \ge 3$.* For every $j \ge 12$, $b_j < 2 a_j$ and $a_j < \frac{1}{4}$ give $b_j^2 < 4 a_j^2 < a_j$. For $3 \le j \le 11$, direct rational verification (checked in verify.py) confirms $a_j > b_j^2$:
  - $j=3$: $\frac{16}{35} > (\frac{93}{140})^2$ ($0.4571 > 0.4413$); $j=4$: $0.4063 > 0.3754$; $j=5$: $0.3694 > 0.3274$; $j=6$: $0.3410 > 0.2907$; $j=7$: $0.3183 > 0.2617$; $j=8$: $0.2995 > 0.2381$; $j=9$: $0.2838 > 0.2186$; $j=10$: $0.2703 > 0.2022$; $j=11$: $0.2585 > 0.1881$.
  Thus $a_j > b_j^2$ for all $j \ge 3$. By AM–GM, $\frac{a_m + a_r}{2} \ge \sqrt{a_m a_r} > b_m b_r$, so $P(m, r) > 0$.
- *Case 2: $m \ge 3$ and $r \in \{0, 1, 2\}$.* Substituting $b_m = 2 a_m - \frac{1}{m+1}$ gives
  $$
  P(m, 0) = \frac{1}{2} - \frac{3}{2}a_m + \frac{1}{m+1}, \qquad P(m, 1) = \frac{1}{3} - \frac{7}{6}a_m + \frac{5}{6(m+1)}, \qquad P(m, 2) = \frac{4}{15} - \frac{29}{30}a_m + \frac{11}{15(m+1)}.
  $$
  For all $m \ge 12$, $a_m < \frac{1}{4}$ implies $\frac{1}{2} - \frac{3}{2}a_m > \frac{1}{8} > 0$, $\frac{1}{3} - \frac{7}{6}a_m > \frac{1}{24} > 0$, and $\frac{4}{15} - \frac{29}{30}a_m > \frac{1}{40} > 0$. For $3 \le m \le 11$ and $r \in \{0, 1, 2\}$, all $27$ rational values are strictly positive (verified exactly in verify.py).

Therefore $c_n > 0$ for every $n \ge 2$, proving $\psi_s(0) > M_s^2$ for all $s > 0$. $\blacksquare$

**Theorem 4.2 ($q = 1$, all $k \ge 1$).** *For every $k \ge 1$, $P_k^{\mathrm{stat}}(1) > \sup_{x_0 \in [0,1]^k} P_k^{\mathrm{anec}}(x_0; 1)$.*

*Proof.* Since $\psi_s(x_i) \ge \psi_s(0)$ for all $x_i \in [0,1]$ and all $s > 0$, integrating over $\nu$ yields $c_k(x) \ge c_k(\mathbf{0}) = \int_{(0,\infty)} \psi_s(0)^k\,d\nu(s)$ for all $x \in [0,1]^k$, so $c_k^{(1)} = \min_{x \in [0,1]^k} c_k(x) = c_k(\mathbf{0})$. Meanwhile $r_k(\mathbf{m}_k; 1) = \max_{x \in [0,1]^k}\|x - \mathbf{m}_k\|_2 = \frac{\sqrt{k}}{2}$, so $r_k^2 = \frac{k}{4}$. Since $\nu$ is a probability measure on $(0,\infty)$, Jensen's inequality (equivalently Hölder's inequality on a probability space) and Lemma 4.1 give:
$$
\sigma_k = \left(\int_{(0,\infty)} M_s^k\,d\nu(s)\right)^{1/2} \le \left(\int_{(0,\infty)} M_s^{2k}\,d\nu(s)\right)^{1/4} < \left(\int_{(0,\infty)} \psi_s(0)^k\,d\nu(s)\right)^{1/4} = \bigl(c_k^{(1)}\bigr)^{1/4},
$$
$$
\tau(r_k) = \int_{(0,\infty)} e^{-s k / 4}\,d\nu(s) \le \left(\int_{(0,\infty)} e^{-\frac{4}{3}\cdot\frac{s k}{4}}\,d\nu(s)\right)^{3/4} = \left(\int_{(0,\infty)} e^{-s k / 3}\,d\nu(s)\right)^{3/4} < \bigl(c_k^{(1)}\bigr)^{3/4}.
$$
Multiplying the two strict inequalities gives $\sigma_k \tau(r_k) < (c_k^{(1)})^{1/4}(c_k^{(1)})^{3/4} = c_k^{(1)}$. $\blacksquare$

### 5. Universal 1D spectral lemmas and the Decreasing-Ratio Association Lemma

Now fix any interior quota $q \in (0, 1)$. For $s > 0$ and $w \in [0, \tfrac{1}{2}]$, write $u = \tfrac{1}{2} + w$ and substitute $v = \tfrac{1}{2} + t$ ($t \in [-\tfrac{1}{2}, \tfrac{1}{2}]$) in $\psi_s(u)$:
$$
\psi_s(\tfrac{1}{2} + w) = \int_{-1/2}^{1/2} e^{-s(w - t)^2}\,dt = e^{-s w^2} \int_{-1/2}^{1/2} e^{-s t^2} \cosh(2 s w t)\,dt =: e^{-s w^2} \phi_s(w).
$$
Notice that $\phi_s(w) > 0$ is $C^\infty$ on $[0, \tfrac{1}{2}]$ and strictly increasing in $w$ because
$$
\phi_s'(w) = 4 s \int_0^{1/2} t e^{-s t^2} \sinh(2 s w t)\,dt > 0 \qquad \forall w \in (0, \tfrac{1}{2}], \; s > 0.
$$
For any $x \in [0,1]^k$, setting $w_i := |x_i - \tfrac{1}{2}| \in [0, \tfrac{1}{2}]$, symmetry $\psi_s(\tfrac{1}{2} - w_i) = \psi_s(\tfrac{1}{2} + w_i)$ yields the exact factorization
$$
\prod_{i=1}^k \psi_s(x_i) = e^{-s\|x - \mathbf{m}_k\|_2^2} \prod_{i=1}^k \phi_s(w_i).
$$
Define the geometric-mean spectral factor $\Phi(s) > 0$ by
$$
\log \Phi(s) := 2\int_0^{1/2} \log \phi_s(w)\,dw = 2\int_0^{1/2} \bigl(s w^2 + \log \psi_s(\tfrac{1}{2} + w)\bigr)\,dw = \frac{s}{12} + \int_0^1 \log \psi_s(u)\,du.
$$
Also define the logarithmic tilt derivative $h_0(s) := -\frac{d}{ds}\log M_s = \frac{\mathbb{E}[D e^{-s D}]}{\mathbb{E}[e^{-s D}]}$, where $D := (U - V)^2 \in [0, 1]$ for independent $U, V \sim \mathrm{Unif}[0,1]$. Recall that $\mathbb{E}[D] = \frac{1}{6}$, $\mathbb{E}[D^2] = \frac{1}{15}$, and $\operatorname{Var}(D) = \frac{1}{15} - \frac{1}{36} = \frac{7}{180}$.

We collect five elementary universal inequalities on $(0,\infty)$ (all independent of $k, q, \nu$):

**Lemma 5.1 (Universal spectral inequalities U1–U5).** *Set $c_1 := \frac{1}{3000}$ and $c_4 := \frac{7}{180 e}$. For every $s > 0$:*
- **(U1)** $U_1(s) := \log \Phi(s) - \frac{1}{2}\log M_s \ge c_1 \min(s^2, s)$.
- **(U2)** $\frac{s}{12} + \log \Phi(s) > U_1(s) \ge c_1 \min(s^2, s)$.
- **(U3)** $0 < \log \phi_s(\tfrac{1}{2}) - \log \phi_s(0) \le \frac{1}{4}\min(s^2, s)$.
- **(U4)** $\frac{1}{6} - h_0(s) \ge c_4 \min(s, 1)$.
- **(U5)** $-\frac{s}{12} \le \frac{1}{2}\log M_s \le -\frac{s}{12} + \frac{s^2}{60}$.

*Proof.*
- *(U5):* By Jensen's inequality, $M_s = \mathbb{E}[e^{-s D}] \ge e^{-s\mathbb{E}[D]} = e^{-s/6}$, giving $\frac{1}{2}\log M_s \ge -\frac{s}{12}$. Since $e^{-x} \le 1 - x + \frac{x^2}{2}$ for all $x \ge 0$ and $1 + y \le e^y$ for all $y \in \mathbb{R}$,
  $$
  M_s \le 1 - s\mathbb{E}[D] + \frac{s^2}{2}\mathbb{E}[D^2] = 1 - \frac{s}{6} + \frac{s^2}{30} \le \exp\!\left(-\frac{s}{6} + \frac{s^2}{30}\right),
  $$
  giving $\frac{1}{2}\log M_s \le -\frac{s}{12} + \frac{s^2}{60}$.
- *(U4):* Since $h_0(0) = \mathbb{E}[D] = \frac{1}{6}$ and $h_0'(u) = -\operatorname{Var}_u(D) < 0$ (where $\operatorname{Var}_u$ is variance under the tilted law $d\mathbb{Q}_u \propto e^{-u D} d\mathbb{P}$), $h_0$ is strictly decreasing. Because $D \in [0, 1]$ and $e^{-u} \le e^{-u D} \le 1$ (and $M_u \le 1$), for every $u \ge 0$,
  $$
  \operatorname{Var}_u(D) = \inf_{a \in \mathbb{R}} \frac{\mathbb{E}[(D - a)^2 e^{-u D}]}{M_u} \ge e^{-u} \inf_{a \in \mathbb{R}} \mathbb{E}[(D - a)^2] = \frac{7}{180} e^{-u}.
  $$
  For $s \in (0, 1]$, $\frac{1}{6} - h_0(s) = \int_0^s \operatorname{Var}_u(D)\,du \ge \frac{7}{180 e} s$; for $s > 1$, monotonicity gives $\frac{1}{6} - h_0(s) \ge \frac{1}{6} - h_0(1) \ge \frac{7}{180 e}$.
- *(U3):* Strict positivity holds since $\phi_s$ is strictly increasing. Using $\cosh(x) = \sum_{n=0}^\infty \frac{x^{2n}}{(2n)!} \le \sum_{n=0}^\infty \frac{x^{2n}}{2^n n!} = e^{x^2/2}$ and $|t| \le \frac{1}{2}$, we get $\cosh(s t) \le e^{s^2 t^2/2} \le e^{s^2/8}$, hence $\phi_s(\tfrac{1}{2}) \le e^{s^2/8}\phi_s(0)$, i.e., $\log\phi_s(\tfrac{1}{2}) - \log\phi_s(0) \le \frac{s^2}{8}$. Also $\phi_s(\tfrac{1}{2}) = e^{s/4}\psi_s(0) < e^{s/4}\psi_s(\tfrac{1}{2}) = e^{s/4}\phi_s(0)$, giving $\log\phi_s(\tfrac{1}{2}) - \log\phi_s(0) \le \frac{s}{4}$. Thus the difference is at most $\min(\frac{s^2}{8}, \frac{s}{4}) \le \frac{1}{4}\min(s^2, s)$.
- *(U2) from (U1):* Since $M_s = \mathbb{E}[e^{-s D}] > e^{-s/6}$ strictly for $s > 0$, $\frac{s}{12} + \frac{1}{2}\log M_s > 0$, so $\frac{s}{12} + \log\Phi(s) = U_1(s) + (\frac{s}{12} + \frac{1}{2}\log M_s) > U_1(s)$.
- *(U1):* Decompose $U_1(s) = T_1(s) - G_1(s)$, where
  $$
  T_1(s) := \frac{s}{12} + \frac{1}{2}\log M_s, \qquad G_1(s) := \log M_s - \int_0^1 \log\psi_s(u)\,du.
  $$
  *Step A (Upper bounds on $G_1(s)$):* Set $c_{\log} := 4\log 2 - 2 \in (0.772, 0.773)$. Consider $q(t) := c_{\log}(t-1)^2 - (t - 1 - \log t)$ on $[\frac{1}{2}, \infty)$. We have $q(\frac{1}{2}) = q(1) = 0$ and $q'(t) = \frac{(t-1)(2 c_{\log} t - 1)}{t}$, whose unique interior zero $\frac{1}{2 c_{\log}} \approx 0.647 \in (\frac{1}{2}, 1)$ is a local maximum ($q' > 0$ on $(\frac{1}{2}, \frac{1}{2 c_{\log}})$, $q' < 0$ on $(\frac{1}{2 c_{\log}}, 1)$, and $q' > 0$ on $(1, \infty)$). Hence $(t-1) - \log t \le c_{\log}(t-1)^2$ for all $t \ge \frac{1}{2}$. For $U \sim \mathrm{Unif}[0,1]$, set $Y := \psi_s(U)/M_s$. Since $\psi_s(0) \le \psi_s(u) \le \psi_s(\frac{1}{2}) < 2\psi_s(0)$ and $\psi_s(0) < M_s < \psi_s(\frac{1}{2})$, we have $Y > \frac{1}{2}$ everywhere, $\mathbb{E}[Y] = 1$, and $\max Y - \min Y = \frac{\psi_s(1/2) - \psi_s(0)}{M_s} < \frac{\psi_s(0)}{M_s} < 1$. Taking expectations yields
  $$
  G_1(s) = \mathbb{E}[-\log Y] \le c_{\log}\,\operatorname{Var}(Y) = \frac{c_{\log}}{M_s^2}\,\operatorname{Var}\bigl(\psi_s(U)\bigr).
  $$
  This gives two elementary upper bounds valid for all $s > 0$:
  1. *Popoviciu bound:* $\operatorname{Var}(Y) \le \frac{1}{4}(\max Y - \min Y)^2 < \frac{1}{4}$, so $G_1(s) \le \frac{c_{\log}}{4} = \log 2 - \frac{1}{2} < 0.1932$.
  2. *Symmetric Poincaré bound:* Since $\psi_s(1-u) = \psi_s(u)$ is $C^1$ on $[0,1]$, its cosine Fourier series on $[0,1]$ has only even modes $\cos(2\pi n u)$ ($n \ge 0$), so Parseval's identity gives $\operatorname{Var}(\psi_s(U)) \le \frac{1}{4\pi^2} I(s)$, where
     $$
     I(s) := \int_0^1 \psi_s'(u)^2\,du = 2\int_0^{1/2} \bigl(e^{-s u^2} - e^{-s(1-u)^2}\bigr)^2 du = 2\int_0^{1/2} e^{-2 s u^2}\bigl(1 - e^{-s(1-2u)}\bigr)^2 du.
     $$
     Writing $\frac{I(s)}{s^2} = 2\int_0^{1/2} e^{-2 s u^2}\bigl((1-2u)\int_0^1 e^{-s(1-2u)\theta}\,d\theta\bigr)^2 du$ shows immediately that $s \mapsto I(s)/s^2$ is strictly decreasing on $(0, \infty)$ with limit $\lim_{s\to 0^+} I(s)/s^2 = 2\int_0^{1/2}(1-2u)^2\,du = \frac{1}{3}$, so $I(s) \le \frac{s^2}{3}$ for all $s > 0$. Expanding the square and substituting $y = 2u - 1$ in the cross term also yields the closed form
     $$
     I(s) = 2\psi_{2s}(0) - 2 e^{-s/2}\psi_{s/2}(0).
     $$

  *Step B (Lower bounds on $T_1(s)$):* Note $T_1(0) = 0$ and $T_1'(s) = \frac{1}{12} - \frac{1}{2} h_0(s) > 0$, so $T_1$ is strictly increasing. Using $\operatorname{Var}_u(D) \ge \frac{7}{180} e^{-u}$ from (U4),
  $$
  T_1(s) = \frac{1}{2}\int_0^s \int_0^v \operatorname{Var}_u(D)\,du\,dv \ge \frac{7}{360}\int_0^s (1 - e^{-v})\,dv = \frac{7}{360}(s - 1 + e^{-s}) \ge \frac{7}{360}\left(\frac{s^2}{2} - \frac{s^3}{6}\right).
  $$
  Additionally, two elementary lower bounds on $M_s$ hold for all $s \ge 0$:
  1. *Alternating Taylor bound:* Since $e^{-x} \ge \sum_{n=0}^5 \frac{(-x)^n}{n!}$ for all $x \ge 0$, integrating against $2(1-t)\,dt$ gives $M_s \ge M_{\mathrm{poly},5}(s) := \sum_{n=0}^5 \frac{(-s)^n}{n!(n+1)(2n+1)}$.
  2. *3-piece Jensen bound:* Partitioning $[0,1]$ into $[0, \frac{1}{3}], [\frac{1}{3}, \frac{2}{3}], [\frac{2}{3}, 1]$ under density $2(1-t)\,dt$ yields interval weights $(\frac{5}{9}, \frac{1}{3}, \frac{1}{9})$ and conditional means of $t^2$ equal to $(\frac{1}{30}, \frac{13}{54}, \frac{11}{18})$. Applying Jensen's inequality to $y \mapsto e^{-s y}$ on each subinterval gives
     $$
     M_s \ge M_3(s) := \frac{5}{9} e^{-s/30} + \frac{1}{3} e^{-13 s / 54} + \frac{1}{9} e^{-11 s / 18}.
     $$

  *Step C (Four-regime certification):*
  1. *$s \in (0, 0.5]$:* Using $T_1(s) \ge \frac{7}{360}(\frac{1}{2} - \frac{s}{6}) s^2 \ge \frac{35}{4320} s^2$, $I(s) \le \frac{s^2}{3}$, and $M_s \ge e^{-s/6}$ (so $M_s^{-2} \le e^{s/3} \le e^{1/6}$),
     $$
     \frac{U_1(s)}{s^2} \ge \frac{35}{4320} - \frac{c_{\log} e^{1/6}}{12\pi^2} > 0.008101 - 0.007707 = 0.000394 > \frac{1}{3000}.
     $$
  2. *$s \in [0.5, 7.0]$:* On any subinterval $[a, b] \subset (0, \infty)$, monotonicity of $T_1$, $M_s$, and $I(s)/s^2$ implies $T_1(s) \ge \frac{a}{12} + \frac{1}{2}\log M_{\mathrm{lb}}(a)$, $M_s \ge M_{\mathrm{lb}}(b)$ where $M_{\mathrm{lb}}(x) := \max(M_3(x), M_{\mathrm{poly},5}(x))$, and
     $$
     I(s) \le \min\!\left(\frac{b^2}{a^2} I_{\mathrm{ub}}(a),\; \sqrt{\frac{\pi}{2a}} - 2 e^{-2 b/3}\right),
     $$
     where $I_{\mathrm{ub}}(a) := 2\psi_0^{\mathrm{ub}}(2a) - 2 e^{-a/2}\psi_0^{\mathrm{lb}}(a/2)$ uses the exact alternating Taylor bounds $\psi_0^{\mathrm{ub}}(x) := \min\bigl(\sum_{n=0}^6 \frac{(-x)^n}{n!(2n+1)}, \frac{1}{2}\sqrt{\frac{\pi}{x}}\bigr) \ge \psi_x(0)$ and $\psi_0^{\mathrm{lb}}(x) := \max\bigl(\sum_{n=0}^5 \frac{(-x)^n}{n!(2n+1)}, e^{-x/3}\bigr) \le \psi_x(0)$, while the second bound uses $2\psi_{2s}(0) < \sqrt{\frac{\pi}{2s}} \le \sqrt{\frac{\pi}{2a}}$ and $2 e^{-s/2}\psi_{s/2}(0) \ge 2 e^{-2s/3} \ge 2 e^{-2b/3}$. On the 9-interval grid $0.5 < 0.6 < 0.75 < 0.95 < 1.2 < 1.5 < 2.0 < 2.8 < 4.2 < 7.0$, every interval satisfies $(T_1^{\mathrm{lb}}(a) - G_1^{\mathrm{ub}}(a, b)) / \max_{s\in[a,b]}\min(s^2, s) \ge 0.00067 > \frac{1}{3000}$ (verified in verify.py).
  3. *$s \in [7.0, 9.0]$:* Using monotonicity of $T_1$, $M_7 \ge M_3(7)$, and the Popoviciu bound,
     $$
     U_1(s) \ge \left(\frac{7}{12} + \frac{1}{2}\log M_3(7)\right) - \left(\log 2 - \frac{1}{2}\right) > 0.2400 - 0.1932 = 0.0468 > \frac{9}{3000} \ge \frac{s}{3000}.
     $$
  4. *$s \in [9.0, \infty)$:* Dropping the last two terms of $M_3(s)$ gives $M_s \ge \frac{5}{9} e^{-s/30}$, so $T_1(s) \ge \frac{s}{12} - \frac{s}{60} - \frac{1}{2}\log\frac{9}{5} = \frac{s}{15} - \frac{1}{2}\log\frac{9}{5}$. With Popoviciu's bound,
     $$
     U_1(s) \ge \frac{s}{15} - \left(\frac{1}{2}\log\frac{9}{5} + \log 2 - \frac{1}{2}\right) > \frac{s}{15} - 0.4871 \ge \left(\frac{1}{15} - \frac{0.4871}{9}\right) s > 0.0125\, s > \frac{s}{3000}.
     $$
  This proves (U1) for all $s > 0$. $\blacksquare$

The core spectral engine of our proof is the following three-line association inequality.

**Lemma 5.2 (Decreasing-Ratio Association Lemma).** *Let $S$ be a real-valued random variable, and let $f, g : \mathbb{R} \to (0,\infty)$ be bounded measurable functions such that both $g$ and $h := f/g$ are nonincreasing. Then*
$$
\mathbb{E}[f(S)] \cdot \bigl(\mathbb{E}[g(S)^2]\bigr)^{1/2} \le \mathbb{E}[f(S)\,g(S)].
$$

*Proof.* Since $g^2$ and $h$ are both nonincreasing and bounded, Chebyshev's association inequality (noting $(g(S_1)^2 - g(S_2)^2)(h(S_1) - h(S_2)) \ge 0$ pointwise for i.i.d. copies $S_1, S_2$) gives
$$
\mathbb{E}[g(S)^2]\cdot \mathbb{E}[h(S)] \le \mathbb{E}[g(S)^2 h(S)] = \mathbb{E}[f(S) g(S)].
$$
Meanwhile, Cauchy–Schwarz applied to $f = (g\sqrt{h}) \cdot \sqrt{h}$ gives
$$
\bigl(\mathbb{E}[f(S)]\bigr)^2 \le \mathbb{E}[g(S)^2 h(S)] \cdot \mathbb{E}[h(S)] = \mathbb{E}[f(S) g(S)] \cdot \mathbb{E}[h(S)].
$$
Multiplying the second inequality by $\mathbb{E}[g(S)^2] > 0$ and substituting the first yields
$$
\bigl(\mathbb{E}[f(S)]\bigr)^2 \cdot \mathbb{E}[g(S)^2] \le \mathbb{E}[f(S) g(S)] \cdot \bigl(\mathbb{E}[g(S)^2]\,\mathbb{E}[h(S)]\bigr) \le \bigl(\mathbb{E}[f(S) g(S)]\bigr)^2.
$$
Taking square roots completes the proof. $\blacksquare$

### 6. High-dimensional proof for every fixed interior quota $q \in (0, 1)$

Fix $q \in (0, 1)$ and let $\nu$ be the Schoenberg probability measure on $(0,\infty)$ representing $\tau$. Let $X = (X_1, \dots, X_k) \sim \mathrm{Unif}([0,1]^k)$, and set $W_i := |X_i - \tfrac{1}{2}| \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}[0, \tfrac{1}{2}]$.

**Step 1 (Uniform empirical lower bound on $c_k^{(q)}$).** Let $G_k(t; x) := \frac{1}{k}\sum_{i=1}^k \mathbf{1}\{|x_i - \tfrac{1}{2}| \le t\}$ be the empirical CDF of $(|x_i - \tfrac{1}{2}|)_{i=1}^k$ on $[0, \tfrac{1}{2}]$, whose population CDF is $G(t) = 2t$. Set
$$
\varepsilon_k := k^{-1/3}, \qquad m_k := \lceil 2 k^{1/3} \rceil, \qquad \delta_k := 2 m_k e^{-\frac{1}{2} k^{1/3}} \xrightarrow{k\to\infty} 0.
$$
Define the event $B_k := \bigl\{x \in [0,1]^k : \sup_{t \in [0, 1/2]} |G_k(t; x) - 2t| \le \varepsilon_k\bigr\}$. On the uniform grid $t_j := \frac{j}{2 m_k}$ ($j = 0, \dots, m_k$), we have $2(t_{j+1} - t_j) = \frac{1}{m_k} \le \frac{1}{2}\varepsilon_k$. By monotonicity of $G_k(\cdot; x)$ and $t \mapsto 2t$, if $|G_k(t_j; x) - 2 t_j| \le \frac{1}{2}\varepsilon_k$ for every $j \in \{1, \dots, m_k - 1\}$ (noting $G_k(0; x) = 0$ a.s. and $G_k(\frac{1}{2}; x) = 1$), then $|G_k(t; x) - 2t| \le \varepsilon_k$ for all $t \in [0, \frac{1}{2}]$. By Hoeffding's inequality and a union bound,
$$
\lambda_k(B_k^c) \le \sum_{j=1}^{m_k - 1} \mathbb{P}\!\left(|G_k(t_j; X) - 2 t_j| > \frac{1}{2}\varepsilon_k\right) \le 2 m_k \exp\!\left(-2 k \cdot \frac{1}{4}\varepsilon_k^2\right) = \delta_k.
$$
For any $C^1$ nondecreasing function $g : [0, \tfrac{1}{2}] \to \mathbb{R}$, the Fundamental Theorem of Calculus gives $g(w) = g(0) + \int_0^{1/2} g'(t)\mathbf{1}\{w \ge t\}\,dt$, and averaging over $w_1, \dots, w_k$ (noting $\frac{1}{k}\sum_{i=1}^k \mathbf{1}\{w_i \ge t\} = 1 - G_k(t; x)$ for $\lambda_1$-a.e. $t$) yields the exact identity
$$
\frac{1}{k}\sum_{i=1}^k g(w_i) - 2\int_0^{1/2} g(w)\,dw = \int_0^{1/2} g'(t)\bigl(2t - G_k(t; x)\bigr)\,dt.
$$
Applying this to the increasing function $g(w) = \log\phi_s(w)$, for every $x \in B_k$ and *every* $s > 0$ simultaneously:
$$
\frac{1}{k}\sum_{i=1}^k \log\phi_s(w_i) \ge \log\Phi(s) - \varepsilon_k\bigl(\log\phi_s(\tfrac{1}{2}) - \log\phi_s(0)\bigr) =: \log\Phi_{\varepsilon_k}(s).
$$
For $k$ large enough that $q + \delta_k < 1$, set $\tilde{r}_k := r_k(\mathbf{m}_k; q + \delta_k) \ge r_k$ and $A_k := \{x \in [0,1]^k : \|x - \mathbf{m}_k\|_2 \le \tilde{r}_k\}$. Then $\lambda_k(A_k) = q + \delta_k$, so $\lambda_k(A_k \cap B_k) \ge \lambda_k(A_k) - \lambda_k(B_k^c) \ge q$. For every $x \in A_k \cap B_k$ and every $s > 0$,
$$
\prod_{i=1}^k \psi_s(x_i) = e^{-s\|x - \mathbf{m}_k\|_2^2}\prod_{i=1}^k \phi_s(w_i) \ge e^{-s\tilde{r}_k^2}\,\Phi_{\varepsilon_k}(s)^k =: F_k(s).
$$
Integrating over $s \in (0,\infty)$ against $\nu$ shows $c_k(x) \ge \int_{(0,\infty)} F_k(s)\,d\nu(s)$ for all $x \in A_k \cap B_k$. Because $\lambda_k(A_k \cap B_k) \ge q$, the definition of $c_k^{(q)}$ implies
$$
c_k^{(q)} \ge \int_{(0,\infty)} F_k(s)\,d\nu(s).
$$

**Step 2 (Central Limit Theorem asymptotics for $r_k^2$ and $\tilde{r}_k^2$).** Since $\|X - \mathbf{m}_k\|_2^2 = \sum_{i=1}^k (X_i - \tfrac{1}{2})^2$ is a sum of i.i.d. bounded random variables with mean $\frac{1}{12}$ and variance $\frac{1}{180}$, the Central Limit Theorem gives
$$
\frac{r_k^2 - k/12}{\sqrt{k/180}} \xrightarrow{k\to\infty} \Phi_{\mathcal{N}}^{-1}(q).
$$
Because $\delta_k \to 0$, for any fixed $\zeta \in (0, 1 - q)$ we eventually have $q \le q + \delta_k \le q + \zeta$, so $\limsup_{k\to\infty} \frac{\tilde{r}_k^2 - k/12}{\sqrt{k/180}} \le \Phi_{\mathcal{N}}^{-1}(q + \zeta)$; sending $\zeta \downarrow 0$ shows $\frac{\tilde{r}_k^2 - k/12}{\sqrt{k/180}} \to \Phi_{\mathcal{N}}^{-1}(q)$ as well. Defining $K_q := \frac{|\Phi_{\mathcal{N}}^{-1}(q)| + 1}{\sqrt{180}} > 0$ and $\gamma_k := \frac{\tilde{r}_k^2 - r_k^2}{\sqrt{k}} \ge 0$, we obtain $\gamma_k \to 0$ and, for all sufficiently large $k$,
$$
\left|r_k^2 - \frac{k}{12}\right| \le K_q \sqrt{k}, \qquad 0 \le \tilde{r}_k^2 - r_k^2 = \gamma_k \sqrt{k}.
$$

**Step 3 (Choice of constants in strict dependency order).** Set $c_0 := \frac{c_1}{2} = \frac{1}{6000}$. Whenever $\varepsilon_k \le 2 c_1$, Lemmas 5.1 (U1)–(U3) imply that for *all* $s > 0$:
$$
\log\Phi_{\varepsilon_k}(s) - \frac{1}{2}\log M_s \ge c_0 \min(s^2, s), \qquad \frac{s}{12} + \log\Phi_{\varepsilon_k}(s) \ge c_0 \min(s^2, s).
$$
Now fix constants in the following non-circular order:
1. Choose $M = M(q) \ge 1$ large enough that
   $$
   M > \frac{2 K_q}{c_4} \qquad \text{and} \qquad e^{-\frac{c_0}{8} M^2} \le \frac{1}{10}.
   $$
2. Set the $(q, M)$-constants
   $$
   C(q) := \frac{(K_q + 1)^2}{4 c_0}, \qquad \kappa := \min\!\left(e^{-C(q)},\; \exp\!\left(-1 - K_q M - \frac{M^2}{60}\right)\right) > 0.
   $$
3. Since $\nu$ is a finite Borel measure on $(0,\infty)$ (no atom at $0$), $\lim_{\eta \downarrow 0} \nu((0, \eta]) = 0$. Fix $\eta = \eta(q, M, \nu) \in (0, 1]$ small enough that $\varepsilon_\eta := \nu((0, \eta])$ satisfies
   $$
   \frac{\sqrt{\varepsilon_\eta}\, e^{C(q)/2}}{2\sqrt{\kappa}} \le \frac{1}{10}.
   $$
4. Choose $k_0 = k_0(q, M, \eta, \nu)$ so that for all $k \ge k_0$:
   - $q + \delta_k < 1$, $\varepsilon_k = k^{-1/3} \le 2 c_1$, and $s_k := M k^{-1/2} < \eta \le 1$;
   - $|r_k^2 - \frac{k}{12}| \le K_q \sqrt{k}$, $\gamma_k \le \min\bigl(1, \frac{1}{M}, \frac{c_0 M}{8}\bigr)$, and $\sqrt{k} \ge \max\bigl(M, \frac{2 K_q}{c_4}, \frac{2(K_q + 1)}{c_0 \eta}\bigr)$;
   - $\frac{\sqrt{\nu((0, s_k])}}{\kappa} \le \frac{1}{10}$ (possible since $s_k \downarrow 0 \implies \nu((0, s_k]) \to 0$);
   - $-\frac{M}{24}\sqrt{k} + \frac{M^2}{60} + 1 \le -\frac{c_0}{8} M^2$;
   - $\frac{e^{-\frac{1}{4} c_0 \eta^2 k}}{2\sqrt{\kappa}} \le \frac{1}{10}$.

**Step 4 (Pointwise comparison of $F_k(s)$ across three spectral regions).** Fix any $k \ge k_0$ and partition $(0,\infty)$ into
$$
I_1 := (0, s_k], \qquad J_2 := (s_k, \eta], \qquad J_3 := (\eta, \infty), \qquad I_2 := J_2 \cup J_3 = (s_k, \infty).
$$
For any Borel subset $E \subseteq (0,\infty)$, write $S_E := \int_E M_s^k\,d\nu(s)$, $A_E := \int_E e^{-s r_k^2}\,d\nu(s)$, and $C_E := \int_E F_k(s)\,d\nu(s)$, with shorthand $S_j := S_{I_j}$, $A_j := A_{I_j}$, $C_j := C_{I_j}$ for $j \in \{1, 2\}$. We verify four pointwise bounds for $k \ge k_0$:

- *(P1) Everywhere comparison with $e^{-2 s r_k^2}$:* For all $s > 0$,
  $$
  \log\frac{F_k(s)}{e^{-2 s r_k^2}} = k\left(\frac{s}{12} + \log\Phi_{\varepsilon_k}(s)\right) + s\left(r_k^2 - \frac{k}{12}\right) - s(\tilde{r}_k^2 - r_k^2) \ge c_0 k \min(s^2, s) - (K_q + 1) s\sqrt{k}.
  $$
  Completing the square on $s \in (0, 1]$ gives $c_0 k s^2 - (K_q + 1) s\sqrt{k} \ge -\frac{(K_q + 1)^2}{4 c_0} = -C(q)$, while on $s > 1$ we have $(c_0 k - (K_q + 1)\sqrt{k}) s \ge 0$. Hence $e^{-2 s r_k^2} \le e^{C(q)} F_k(s)$ for all $s > 0$. Moreover, for $s \in J_3 = (\eta, \infty)$, since $\sqrt{k} \ge \frac{2(K_q + 1)}{c_0 \eta}$, we obtain $c_0 k s^2 - (K_q + 1) s\sqrt{k} \ge \frac{1}{2} c_0 \eta^2 k$ for $s \in (\eta, 1]$ and $(c_0 k - (K_q + 1)\sqrt{k}) s \ge \frac{1}{2} c_0 k \ge \frac{1}{2} c_0 \eta^2 k$ for $s > 1$; hence $e^{-2 s r_k^2} \le e^{-\frac{1}{2} c_0 \eta^2 k} F_k(s)$ on $J_3$.

- *(P2) Comparison with $M_s^k$ on $I_1$:* For all $s \in I_1 = (0, M k^{-1/2}]$, Lemma 5.1 (U5) gives $\frac{1}{2}\log M_s \le -\frac{s}{12} + \frac{s^2}{60}$, so
  $$
  \log\frac{F_k(s)}{M_s^k} = k\left(\log\Phi_{\varepsilon_k}(s) - \frac{1}{2}\log M_s\right) - s(\tilde{r}_k^2 - r_k^2) + \left(-s r_k^2 - \frac{k}{2}\log M_s\right)
  $$
  $$
  \ge -M\gamma_k - s K_q\sqrt{k} - \frac{k s^2}{60} \ge -1 - K_q M - \frac{M^2}{60}.
  $$
  Thus both $M_s^k \le \frac{1}{\kappa} F_k(s)$ and $e^{-2 s r_k^2} \le \frac{1}{\kappa} F_k(s)$ hold for every $s \in I_1$.

- *(P3) Exponential margin over $e^{-s r_k^2} M_s^{k/2}$ on $I_2$:* For $s \in (s_k, 1]$, since $c_0 k s \ge c_0 M\sqrt{k} \ge 2\gamma_k\sqrt{k}$,
  $$
  \log\frac{F_k(s)}{e^{-s r_k^2} M_s^{k/2}} \ge c_0 k s^2 - s\gamma_k\sqrt{k} \ge \frac{c_0}{2} k s^2 \ge \frac{c_0}{2} M^2.
  $$
  For $s > 1$, $c_0 k s - s\gamma_k\sqrt{k} \ge \frac{c_0}{2} k s \ge \frac{c_0}{2} M^2$. Hence $e^{-s r_k^2} M_s^{k/2} \le e^{-\frac{c_0}{2} M^2} F_k(s) \le \frac{1}{10} F_k(s)$ on $I_2$.

- *(P4) Monotonicity of $h(s) := e^{-s r_k^2} / M_s^{k/2}$ on $I_2$:* By Lemma 5.1 (U4), for every $s \in I_2 = (M k^{-1/2}, \infty)$,
  $$
  \frac{d}{ds}\log h(s) = \left(\frac{k}{12} - r_k^2\right) - \frac{k}{2}\left(\frac{1}{6} - h_0(s)\right) \le K_q\sqrt{k} - \frac{c_4}{2} k\min(s, 1) < 0,
  $$
  using $M > \frac{2 K_q}{c_4}$ on $(s_k, 1]$ and $\sqrt{k} > \frac{2 K_q}{c_4}$ on $(1, \infty)$. Thus $h$ is strictly decreasing and bounded ($0 < h(s) \le h(s_k) < \infty$) on $I_2$.

**Step 5 (Bounding the five cross terms).** Using $\sigma_k = \sqrt{S_1 + S_2} \le \sqrt{S_1} + \sqrt{S_2}$ and $\tau(r_k) = A_1 + A_{J_2} + A_{J_3} = A_1 + A_2$:
$$
\sigma_k \cdot \tau(r_k) \le \sqrt{S_1}\,A_1 + \sqrt{S_2}\,A_2 + \sqrt{S_1}\,A_{J_2} + \sqrt{S_1}\,A_{J_3} + \sqrt{S_2}\,A_1.
$$
We bound each term for $k \ge k_0$:
1. *Term $\sqrt{S_1}\,A_1$:* By Cauchy–Schwarz on $I_1$ (with $p_1 := \nu(I_1)$) and (P2), $A_1 \le \sqrt{p_1}\bigl(\int_{I_1} e^{-2 s r_k^2}\,d\nu\bigr)^{1/2} \le \sqrt{p_1/\kappa}\,\sqrt{C_1}$ and $\sqrt{S_1} \le \kappa^{-1/2}\sqrt{C_1}$, so
   $$
   \sqrt{S_1}\,A_1 \le \frac{\sqrt{p_1}}{\kappa}\, C_1 \le \frac{1}{10} C_1.
   $$
2. *Term $\sqrt{S_2}\,A_2$:* If $p_2 := \nu(I_2) = 0$, both sides vanish. If $p_2 > 0$, applying Lemma 5.2 under the probability measure $\nu_2(\cdot) := \nu(\cdot \cap I_2)/p_2$ to the decreasing bounded functions $g(s) = M_s^{k/2}$ and $h(s) = e^{-s r_k^2}/M_s^{k/2}$ (via (P4)), and then applying (P3), yields
   $$
   \sqrt{S_2}\,A_2 \le \sqrt{p_2}\int_{I_2} e^{-s r_k^2} M_s^{k/2}\,d\nu(s) \le e^{-\frac{c_0}{2} M^2} C_2 \le \frac{1}{10} C_2.
   $$
3. *Term $\sqrt{S_1}\,A_{J_2}$:* By Cauchy–Schwarz on $J_2$ (with $\nu(J_2) \le \varepsilon_\eta$), (P1), (P2), and AM–GM,
   $$
   \sqrt{S_1}\,A_{J_2} \le \frac{1}{\sqrt{\kappa}}\sqrt{C_1} \cdot \sqrt{\varepsilon_\eta}\, e^{C(q)/2}\sqrt{C_{J_2}} \le \frac{\sqrt{\varepsilon_\eta}\,e^{C(q)/2}}{2\sqrt{\kappa}}(C_1 + C_{J_2}) \le \frac{1}{10}(C_1 + C_2).
   $$
4. *Term $\sqrt{S_1}\,A_{J_3}$:* By Cauchy–Schwarz on $J_3$ ($\nu(J_3) \le 1$), (P1), (P2), and AM–GM,
   $$
   \sqrt{S_1}\,A_{J_3} \le \frac{1}{\sqrt{\kappa}}\sqrt{C_1} \cdot e^{-\frac{1}{4} c_0 \eta^2 k}\sqrt{C_{J_3}} \le \frac{e^{-\frac{1}{4} c_0 \eta^2 k}}{2\sqrt{\kappa}}(C_1 + C_{J_3}) \le \frac{1}{10}(C_1 + C_2).
   $$
5. *Term $\sqrt{S_2}\,A_1$:* Since $s \mapsto M_s^k$ is decreasing, $S_2 = \int_{I_2} M_s^k\,d\nu(s) \le M_{s_k}^k$, so $\sqrt{S_2}\,A_1 \le \int_{I_1} M_{s_k}^{k/2} e^{-s r_k^2}\,d\nu(s)$. For every $s \in I_1 = (0, s_k]$,
   $$
   \log\frac{M_{s_k}^{k/2} e^{-s r_k^2}}{F_k(s)} \le \frac{k}{2}(\log M_{s_k} - \log M_s) - c_0 k s^2 + s\gamma_k\sqrt{k}.
   $$
   - If $s \in [\frac{1}{2} s_k, s_k]$: $\log M_{s_k} \le \log M_s$, and $-c_0 k s^2 + s\gamma_k\sqrt{k} \le -\frac{c_0}{4} M^2 + M\gamma_k \le -\frac{c_0}{8} M^2$.
   - If $s \in (0, \frac{1}{2} s_k)$: Lemma 5.1 (U5) gives $\frac{k}{2}(\log M_{s_k} - \log M_s) \le -\frac{k}{12}(s_k - s) + \frac{k s_k^2}{60} \le -\frac{M}{24}\sqrt{k} + \frac{M^2}{60}$, and $s\gamma_k\sqrt{k} \le \frac{1}{2} M\gamma_k \le 1$, so the sum is at most $-\frac{M}{24}\sqrt{k} + \frac{M^2}{60} + 1 \le -\frac{c_0}{8} M^2$.
   In both cases $M_{s_k}^{k/2} e^{-s r_k^2} \le e^{-\frac{c_0}{8} M^2} F_k(s) \le \frac{1}{10} F_k(s)$ pointwise on $I_1$, so $\sqrt{S_2}\,A_1 \le \frac{1}{10} C_1$.

Summing all five bounds and noting $C_1 + C_2 = \int_{(0,\infty)} F_k(s)\,d\nu(s) > 0$ (since $F_k(s) > 0$ everywhere and $\nu((0,\infty)) = 1$) gives, for every $k \ge k_0$,
$$
\sigma_k \cdot \tau(r_k) \le \frac{4}{10} C_1 + \frac{3}{10} C_2 < C_1 + C_2 \le c_k^{(q)}.
$$
Combining this with Proposition 1.2, Lemma 2.1, and Theorem 4.2 completes the proof for every fixed $q \in (0, 1]$. $\blacksquare$

## Adversarial checks

1. **Non-vacuity of the primitive assumptions (and why pure Gaussians are excluded):**
   The specification requires $\tau \in C^2(0,\infty))$ to be positive, weakly convex ($\tau'' \ge 0$), with $\tau(0) = 1$, strictly negative finite derivative $\tau'(d) \in (-\infty, 0)$, $\tau(d) \to 0$, and valid in every dimension $k$. Note that a pure Gaussian kernel $\tau(d) = e^{-a d^2}$ fails both weak convexity ($\tau''(0) = -2a < 0$) and strictly negative derivative at $0$ ($\tau'(0) = 0$). By contrast, rich families satisfy *every* primitive condition (verified in Check 5 of [verify.py):
   - Exponential kernels $\tau(d) = e^{-\lambda d}$ ($\lambda > 0$), whose Schoenberg measure is the Lévy($\frac{1}{2}$) subordinator $d\nu(s) = \frac{\lambda}{2\sqrt{\pi}\,s^{3/2}} e^{-\lambda^2/(4s)}\,ds$;
   - Power-law kernels $\tau(d) = (1 + c d)^{-\alpha}$ ($c, \alpha > 0$), which are Laplace mixtures of $e^{-\lambda d}$;
   - Tempered Gaussian kernels $\tau(d) = e^{-c d - a d^2}$ with $a > 0$ and $c \ge \sqrt{2a}$ (valid for all $k$ by the Schur product theorem, with $\tau''(d) = ((c + 2ad)^2 - 2a)\tau(d) \ge 0$ everywhere);
   - Smooth stretched-exponential kernels $\tau(d) = \exp(-c d - b((1 + d^2)^{\alpha/2} - 1))$ for $\alpha \in (1, 2]$, $b > 0$, $c \ge \sqrt{b\alpha}$.
   Our proof holds for all of these—and in fact for *any* probability measure $\nu$ on $(0,\infty)$, including pure Gaussians and arbitrary positive-definite mixtures.

2. **Why $k_0 > 1$ is genuinely required for $q < 1$ (and why $q = 1$ needs only $k_0 = 1$):**
   In Check 6 of verify.py, exact $k = 1$ integration for $\tau(d) = e^{-\lambda d}$ shows that at $q = 0.05$ the single anecdote strictly beats the statistic for $\lambda = 1$ ($0.9753 > 0.9170$), $\lambda = 5$ ($0.8825 > 0.6481$), and $\lambda = 10$ ($0.7788 > 0.4681$). As dimension grows ($k = 20, 50$), Monte Carlo evaluation for $\tau(d) = e^{-d}$ at $q = 0.05$ confirms that the statistic overtakes the anecdote and widens its lead. Meanwhile, at $q = 1$, exact $k = 1$ values confirm $s_1^{\mathrm{stat}}(1) > s_1^{\mathrm{anec}}(\frac{1}{2}; 1)$ for every $\lambda$, matching Theorem 4.2.

3. **Stress-testing the association lemma and non-monotone multi-scale reversals:**
   Could the Decreasing-Ratio Association Lemma (Lemma 5.2) be simplified by dropping monotonicity of $h = f/g$? No: Check 3 of verify.py exhibits a 2-point distribution with strictly decreasing $f, g > 0$ where $f/g$ is increasing and $\mathbb{E}f^{1/2} = 0.05050 > 0.01050 = \mathbb{E}[fg]$.
   Crucially, for fixed $q < \frac{1}{2}$, the ratio $h(s) = e^{-s r_k^2}/M_s^{k/2}$ genuinely *is* increasing on $(0, s^*(k))$ with $s^*(k) \asymp k^{-1/2}$ because $r_k^2 = \frac{k}{12} - |z_q|\sqrt{k/180} + o(\sqrt{k}) < \frac{k}{12}$. We exploited this exact mechanism to build an adversarial two-scale mixture $\tau(d) = w_1 e^{-s_1 d^2} + (1 - w_1) e^{-s_2 d^2}$ ($z = 8.0$, $s_2 \approx 0.1789$, $s_1 = 10^{-12}$, $w_1 \approx 2.93 \times 10^{-123}$). Check 6c of verify.py shows the signal-scale ratio $s_k^{\mathrm{stat}}/s_k^{\mathrm{anec}}$ evolves non-monotonically:
   - $k = 1{,}000$: $1.249$ (statistic wins),
   - $k = 5{,}000$: $3.036$ (statistic wins),
   - $k = 10{,}000$: $0.1352$ (**anecdote re-overtakes the statistic!**),
   - $k = 15{,}000$: $1.48 \times 10^{30}$ (statistic permanently wins).
   Why can this adversarial reversal NOT be repeated infinitely often along a sequence $k_n \to \infty$ for a fixed measure $\nu$? Because executing the reversal at scale $s \asymp k_n^{-1/2}$ requires putting mass $w \ge e^{-z^2/48}$ near $s \asymp k_n^{-1/2}$, whereas $\nu((0, \eta]) \to 0$ as $\eta \downarrow 0$ forces the available mass near $k_n^{-1/2}$ to vanish. This confirms both that no unique crossover holds in general and that the proof's three-region partition $(0, s_k] \cup (s_k, \eta] \cup (\eta, \infty)$ captures the exact analytical threshold.

4. **Check for edge cases in null-measure regions and $\tilde{r}_k^2 - r_k^2$ shifts:**
   Every bound in Step 5 holds even when any of $\nu(I_1), \nu(J_2), \nu(J_3), \nu(I_2)$ equals $0$ (in particular when $\nu$ has compact support bounded away from $0$, where $I_1$ and $J_2$ eventually carry zero mass). The quantile shift $\tilde{r}_k^2 - r_k^2 = \gamma_k \sqrt{k}$ with $\gamma_k \to 0$ requires only the plain Lindenberg–Lévy CLT (not Berry–Esseen), because $s \cdot \gamma_k \sqrt{k} = o(1)$ on $I_1$ and $s \cdot \gamma_k \sqrt{k} = o(k\min(s^2, s))$ on $I_2$.

5. **Audit of the exact rational and interval bounds:**
   Check 1 of verify.py verifies all rational identities in Lemma 4.1 with exact `fractions.Fraction` arithmetic (zero floating-point approximation). Check 2 verifies all four regimes of Lemma 5.1 (U1) with margin above $c_1 = \frac{1}{3000}$, plus direct checks of (U2)–(U5). Check 7 instantiates the complete constant chain $(c_1, c_0, c_4, K_q, M, C(q), \kappa, \eta)$ for $\tau(d) = e^{-d}$ at $q = 0.5$ and $q = 0.01$ in log space, confirming every inequality holds with zero circularity.

## Lean plan

A Lean 4 / Mathlib formalization separates cleanly into six modular files with minimal external dependencies:

1. **`FE253/SpectralPrimitives.lean` (Exact 1D calculus lemmas):**
   - Define `psi s u := ∫ v in (0:ℝ)..1, Real.exp (-s * (u - v)^2)`, `M s := ∫ u in (0:ℝ)..1, psi s u`, `phi s w := Real.exp (s * w^2) * psi s (1/2 + w)`, and `logPhi s := s / 12 + ∫ u in (0:ℝ)..1, Real.log (psi s u)`.
   - Formalize Lemma 4.1 (`psi s 0 > Real.exp (-s / 3)` via `ConvexOn.map_integral_le` and `psi s 0 > (M s)^2` via the exact power series of `Real.exp (2*s) * (psi s 0 - (M s)^2)`, discharging the finite rational cases `n ≤ 4` and `3 ≤ m ≤ 11` directly by `norm_num`).
   - Formalize Lemma 5.1 (U1)–(U5): prove the quadratic log-gap bound `(4 * Real.log 2 - 2) * (t - 1)^2 ≥ (t - 1) - Real.log t` for `t ≥ 1/2` by derivative sign analysis (`strictMonoOn_of_deriv_pos`); prove the symmetric Wirtinger/Poincaré inequality on `[0, 1]` using Mathlib's `Fourier` / `OrthonormalBasis` for cosine modes; prove the 3-piece Jensen bound `M s ≥ M3 s`; discharge the 9 rational intervals of Regime 2 via `norm_num` + Taylor bounds for `Real.exp`.

2. **`FE253/Association.lean` (Decreasing-Ratio Association Lemma):**
   - Formalize Lemma 5.2 (`Antitone g → Antitone (fun s => f s / g s) → (∫ s, f s ∂μ) * √(∫ s, (g s)^2 ∂μ) ≤ ∫ s, f s * g s ∂μ`) for any probability measure `μ` on `ℝ`, using Fubini on `μ.prod μ` for Chebyshev's inequality (`(g x^2 - g y^2) * (h x - h y) ≥ 0`) and `MeasureTheory.integral_mul_le_L2_norm_mul_L2_norm` for Cauchy–Schwarz.

3. **`FE253/CenterOptimality.lean` (Coordinatewise 1D Fubini symmetrization):**
   - Formalize Lemma 2.1 on `EuclideanSpace ℝ (Fin k)` restricted to `Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)` by induction on the number of coordinates differing from `1/2`, applying `MeasureTheory.Measure.volume_pi` and Fubini to the 1D interval length inequality `L u ρ ≤ L (1/2) ρ`.

4. **`FE253/Schoenberg.lean` (Isometric cube embedding + Schoenberg representation):**
   - Formalize the isometric embedding `[0, R]^d ↪ [0, 1]^{d * R^2}` directly in Lean (pure finite-sum algebra).
   - Axiomatize or import Schoenberg's theorem (complete monotonicity of `t ↦ τ(√t)` from positive semidefiniteness on all `ℝ^d`) plus Bernstein's theorem (`τ d = ∫ s in Set.Ioi 0, Real.exp (-s * d^2) ∂ν`), noting that Schoenberg + Bernstein are the only non-Mathlib classical harmonic-analysis theorems in the proof; alternatively, state the main theorem directly for any Schoenberg mixture `τ(d) = ∫_{s>0} e^{-s d^2} dν(s)` as a zero-axiom core theorem, with the bridge from the specification isolated in one cleanly documented lemma.

5. **`FE253/EmpiricalCLT.lean` (Hoeffding empirical CDF bound & CLT quantile asymptotics):**
   - Formalize Step 1's grid-Hoeffding bound using Mathlib's `ProbabilityTheory.HasSubgaussianMGF` for Bernoulli indicators and the Fundamental Theorem of Calculus identity `k⁻¹ ∑ g(w_i) - 2 ∫ g = ∫ g'(t)(2t - G_k(t)) dt`.
   - Formalize Step 2's quantile convergence `(r_k^2 - k/12) / √(k/180) → Φ⁻¹(q)` from the Lindenberg–Lévy CLT for i.i.d. bounded random variables `(X_i - 1/2)^2`.

6. **`FE253/MainTheorem.lean` (Model reduction, $q = 1$ theorem, and $q \in (0, 1)$ three-region assembly):**
   - Formalize Proposition 1.2 (exact passage probability formulas from bivariate Gaussian conditioning) and Theorem 4.2 ($q = 1$, all $k \ge 1$) directly via `MeasureTheory.lintegral_rpow_le` / Hölder.
   - Assemble Steps 3–5 for $q \in (0, 1)$: partition `Set.Ioi 0` into `I1`, `J2`, `J3`, invoke `Association.lean`, `SpectralPrimitives.lean`, and `EmpiricalCLT.lean`, and close with `0.4 * C1 + 0.3 * C2 < C1 + C2`.
