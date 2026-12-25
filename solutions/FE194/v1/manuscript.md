# FE-194 · Polynomial Oracle Complexity for Simulating Bayesian Agreement

## 1. Problem Statement

We study the black-box oracle complexity of simulating Scott Aaronson's (2004/2005, *The Complexity of Agreement*, §4 and §5 third bullet) bounded-length Bayesian agreement conversation, matching `specs/194.md` and the FE-194 specification:

- **Environment.** Two agents, Alice and Bob, share a finite state space $\Omega = \{0, 1\}^n \times \{0, 1\}^n$, a common prior distribution $\mathcal{D}$ on $(X, Y) \in \Omega$, and a common $[0, 1]$-valued function $f : \{0, 1\}^n \times \{0, 1\}^n \to [0, 1]$. Nature draws $(X, Y) \sim \mathcal{D}$; Alice observes $X$ and Bob observes $Y$.

- **Target ideal Bayesian conversation (§4 smoothed standard protocol).** Fix an agreement accuracy $\varepsilon \in (0, 1)$ and failure probability $\delta \in (0, 1]$. Let the conversation length be
  $$T := \left\lceil \frac{2}{\delta \varepsilon^2} \right\rceil.$$
  Choose a mesh parameter $b \ge \log_2(200/\varepsilon)$ and an integer $L \ge 1$ satisfying $L \cdot 2^{-b} \in [\varepsilon/50, \varepsilon/40]$ (such an integer always exists because $\frac{\varepsilon}{40} - \frac{\varepsilon}{50} = \frac{\varepsilon}{200} \ge 2^{-b}$). Fix any mesh rounding rule $\mathrm{round}_{2^{-b}} : \mathbb{R} \to 2^{-b}\mathbb{Z}$ satisfying $|\mathrm{round}_{2^{-b}}(z) - z| \le 2^{-b}$ for all $z \in [0, 1]$ (this covers floor, ceiling, and nearest-mesh rounding; Lemmas 1 and 3 hold verbatim if $\mathrm{round}_{2^{-b}}$ is instead a randomized bracket-rounding Markov kernel supported on $[z - 2^{-b}, z + 2^{-b}] \cap 2^{-b}\mathbb{Z}$).
  The ideal alternating Bayesian conversation $(M_1, \dots, M_T)$ proceeds for rounds $t = 1, 2, \dots, T$:
  - On odd rounds $t$, Alice computes her exact Bayesian posterior expectation
    $$\mu_t := \mathbb{E}_{(X', Y') \sim \mathcal{D}}\bigl[ f(X', Y') \;\big|\; X' = X,\; M_1 = m_1, \dots, M_{t-1} = m_{t-1} \bigr],$$
    rounds $\mu_t$ to the mesh $2^{-b}\mathbb{Z}$, and sends $M_t := \mathrm{round}_{2^{-b}}(\mu_t) + J_t \cdot 2^{-b}$, where $J_t \in \{-L, \dots, L\}$ is drawn independently from the triangular distribution
    $$\Pr[J_t = j] = \frac{L - |j|}{L^2} \qquad (|j| \le L).$$
  - On even rounds $t$, Bob computes his exact Bayesian posterior expectation
    $$\mu_t := \mathbb{E}_{(X', Y') \sim \mathcal{D}}\bigl[ f(X', Y') \;\big|\; Y' = Y,\; M_1 = m_1, \dots, M_{t-1} = m_{t-1} \bigr],$$
    and sends $M_t := \mathrm{round}_{2^{-b}}(\mu_t) + J_t \cdot 2^{-b}$ with an independent triangular noise draw $J_t$.
  After $T$ messages, the ideal conversation guarantees that Alice's and Bob's posterior expectations are within $\varepsilon$ with probability at least $1 - \delta$.

- **Oracle model and simulation requirement.** Neither agent has any description of $\mathcal{D}$ or $f$ beyond black-box access to:
  1. Value-evaluation oracle $\mathcal{O}_f(x', y') \mapsto f(x', y')$ for any $(x', y') \in \{0, 1\}^n \times \{0, 1\}^n$.
  2. Conditional-sampling oracles $\mathcal{O}_{Y|X}(x') \mapsto Y' \sim \mathcal{D}(\cdot \mid X = x')$ for any supported $x'$, and $\mathcal{O}_{X|Y}(y') \mapsto X' \sim \mathcal{D}(\cdot \mid Y = y')$ for any supported $y'$.

  A randomized simulator $\widetilde{\Pi}$ (producing a transcript $\widetilde{M}_{1:T} = (\widetilde{M}_1, \dots, \widetilde{M}_T)$) achieves **simulation error $\eta \in [0, 1/2)$** if, for every common prior $\mathcal{D}$ on $\{0, 1\}^n \times \{0, 1\}^n$ and every $f : \{0, 1\}^n \times \{0, 1\}^n \to [0, 1]$, the joint law of state and simulated messages is statistically indistinguishable from the ideal conversation in total variation distance:
  $$d_{\mathrm{TV}}\!\Bigl( (X, Y, \widetilde{M}_1, \dots, \widetilde{M}_T),\; (X, Y, M_1, \dots, M_T) \Bigr) \le \eta.$$
  We allow $\widetilde{\Pi}$ to be **centralized** (a single randomized oracle algorithm given *both* private strings $(X, Y)$ simultaneously, arbitrary shared randomness, and unlimited access to $\mathcal{O}_{Y|X}$ and $\mathcal{O}_{X|Y}$—in fact, complete white-box knowledge of $\mathcal{D}$); any query lower bound against centralized simulators immediately implies the same lower bound for two-party distributed simulators where Alice knows only $X$ and Bob knows only $Y$.

- **FE-194 Question.** *Can a black-box simulator achieve simulation error $\eta < 1/2$ using a number of oracle calls polynomial in $1/\varepsilon$ and $1/\delta$, uniformly in the private input length $n$?*

---

## 2. Verdict

**Verdict: `disproof` (unconditional).**

No black-box simulator can simulate Aaronson's bounded-length Bayesian agreement conversation to within any fixed constant total variation error $\eta < 1/2$ in $\mathrm{poly}(1/\varepsilon, 1/\delta)$ oracle queries uniformly in $n$—nor even in $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$ oracle queries.

We prove an **unconditional exponential lower bound** of
$$Q \;=\; \Omega\!\left( (1 - 2\eta) \cdot 2^{\min\bigl(c_\eta / \varepsilon^2,\; 1 / (\delta \varepsilon^2)\bigr)} \right), \qquad c_\eta := \frac{16}{\ln\bigl(6/(1 - 2\eta)\bigr)},$$
on the worst-case number of value-evaluation queries to $\mathcal{O}_f$ (and an analogous $\Omega\bigl((1 - 2\eta)^2 \cdot 2^{\Omega(1/\varepsilon^2)}\bigr)$ lower bound on the *expected* number of queries for Las Vegas simulators).

The hard family is maximally elementary:
- The common prior $\mathcal{D} = \mathrm{Unif}(\{0, 1\}^n \times \{0, 1\}^n)$ is the **fixed, known uniform product distribution**, so $\mathcal{O}_{Y|X}$ and $\mathcal{O}_{X|Y}$ provide no information beyond private coin flips and the lower bound holds even with white-box knowledge of $\mathcal{D}$.
- Every target function $f_\omega : \{0, 1\}^n \times \{0, 1\}^n \to \{0, 1\}$ is **binary-valued** ($\{0, 1\} \subset [0, 1]$).
- The lower bound holds even against a **centralized simulator** given both $X$ and $Y$ simultaneously, and already attains $Q = 2^{\Omega(1/\varepsilon^2)} = 2^{\Omega(n)}$ at $n = \Theta(1/\varepsilon^2)$ (ruling out $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$ as well), while already becoming superpolynomial in $1/\varepsilon$ as soon as $n = \omega(\log(1/\varepsilon))$ (which is sharp).

**Core mechanism.** We construct an exact **2-step-delayed stopped alternating martingale** over $2r = \Theta(1/\varepsilon^2)$ rounds using a secret product-space parity chain $W_1 = \alpha_1$, $W_2 = \alpha_1\beta_1$, $W_3 = \alpha_2\beta_1$, $\dots$, $W_{2r} = \alpha_r\beta_r \tau(\alpha_{<r}, \beta_{<r})$ hidden behind uniformly random balanced fiber maps $\pi_A, \pi_B : \{0, 1\}^n \to \{-1, +1\}^r \times \mathbb{Z}_{2^{n-r}}$ and lifted to a $\{0, 1\}$-valued function $f_\omega$ via uniformly shifted cyclic fiber blocks of exact density $\mu_\omega(\alpha, \beta)$. Because each step size $d_k$ inspects the walk only up to step $k - 2$, every future increment has **exact conditional mean zero** for both Alice and Bob at every round while the trajectory remains **strictly inside $[0, 1]$** for all $r$. With probability $1 - \frac{1-2\eta}{3}$, the walk stays alive through step $2r - 2$, revealing $(\alpha_{<r}, \beta_{<r})$ cleanly despite the triangular noise and making Bob's $2r$-th message $M_{2r}$ determine the secret bit $\tau(\alpha_{<r}, \beta_{<r})$ with probability $1$. Yet lifting to a $\{0, 1\}$-valued function hides $\tau(\alpha_{<r}, \beta_{<r})$ behind a Bernoulli mean shift of $2\gamma = O(\varepsilon)$ at the single known point $(X, Y)$, forcing even a centralized simulator given $(X, Y)$ to discover a *second* string $x' \neq X$ or $y' \neq Y$ in the exponentially small target fiber of density $2^{-(r-1)}$.

---

## 3. Main Theorems

**Theorem 1 (Unconditional Exponential Worst-Case Oracle Lower Bound).**
*Fix any simulation error threshold $\eta \in [0, 1/2)$, any $\delta \in (0, 1]$, any $\varepsilon \in (0, 1)$ satisfying $\varepsilon \le \frac{10}{3}(1 - 2\eta)$, and any valid rounding parameters $(b, L)$ with $b \ge \log_2(200/\varepsilon)$ and $L \cdot 2^{-b} \in [\varepsilon/50, \varepsilon/40]$. Set $T := \lceil 2/(\delta\varepsilon^2) \rceil$,*
$$d := \lceil \log_2(20/\varepsilon) \rceil, \qquad \gamma := 2^{-d} \in \left(\frac{\varepsilon}{40},\; \frac{\varepsilon}{20}\right],$$
*and*
$$r_{\max}(\varepsilon, \delta, \eta) := \min\!\left( \left\lfloor \frac{(1/2 - 2\gamma)^2}{4 \gamma^2 \ln\bigl(\frac{6}{1 - 2\eta}\bigr)} \right\rfloor,\; \left\lfloor \frac{T}{2} \right\rfloor \right).$$
*Then for every $n \ge r_{\max}(\varepsilon, \delta, \eta) + d$, every randomized (even centralized) simulator making at most $Q$ worst-case queries to $\mathcal{O}_f$ (with arbitrary access to $\mathcal{O}_{Y|X}, \mathcal{O}_{X|Y}$ and white-box knowledge of $\mathcal{D}$) that achieves total variation error at most $\eta$ on $(X, Y, M_1, \dots, M_T)$ for the uniform prior $\mathcal{D} = \mathrm{Unif}(\{0, 1\}^n \times \{0, 1\}^n)$ and every $\{0, 1\}$-valued function $f : \{0, 1\}^n \times \{0, 1\}^n \to \{0, 1\}$ must satisfy*
$$Q \;\ge\; \frac{1 - 2\eta}{24} \cdot 2^{r_{\max}(\varepsilon, \delta, \eta)}.$$
*In particular, since $r_{\max}(\varepsilon, \delta, \eta) \ge \min\!\left(\frac{16}{\ln(6/(1 - 2\eta))},\; \frac{1}{\delta}\right)\frac{1}{\varepsilon^2} - 1 \ge \min\!\left(\frac{16}{\ln(6/(1 - 2\eta))},\; 1\right)\frac{1}{\varepsilon^2} - 1$ and $n_{\min} := r_{\max} + d = O_\eta(1/\varepsilon^2)$, no simulator can achieve $\mathrm{poly}(1/\varepsilon, 1/\delta)$ oracle queries uniformly in $n$, nor even $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$ oracle queries.*

**Theorem 2 (Arbitrary Input Length $n$, Round-by-Round Scaling, and Expected Query Complexity).**
*Under the parameter hypotheses of Theorem 1:*
1. *(Arbitrary $n$ and truncated conversations.) For every $n \ge d + 1$ and every integer $r$ with $1 \le r \le \min\bigl(n - d,\; r_{\max}(\varepsilon, \delta, \eta)\bigr)$, simulating even the first $2r$ messages $(M_1, \dots, M_{2r})$ to within total variation error $\eta < 1/2$ requires at least*
   $$Q \;\ge\; \frac{1 - 2\eta}{24} \cdot 2^r$$
   *worst-case $\mathcal{O}_f$ queries. Consequently, as soon as $n = \omega(\log(1/\varepsilon))$, simulating the conversation already requires superpolynomial $\Omega\bigl((1 - 2\eta) \cdot \min(\varepsilon 2^n, 2^{r_{\max}})\bigr) = (1/\varepsilon)^{\omega(1)}$ queries; and for every fixed round count $2r \le 2 r_{\max}$, query complexity grows exponentially as $\Omega((1 - 2\eta) \cdot 2^r)$.*
2. *(Expected / Las Vegas query complexity.) Suppose $\varepsilon \le \frac{5}{3}(1 - 2\eta)$, and set $\eta' := \eta + \frac{1 - 2\eta}{4} = \frac{1}{2} - \frac{1 - 2\eta}{4} < \frac{1}{2}$ and $r' := \min\bigl(n - d,\; r_{\max}(\varepsilon, \delta, \eta')\bigr)$ for any $n \ge d + 1$. Any randomized simulator achieving total variation error at most $\eta$ whose expected number of $\mathcal{O}_f$ queries (averaged over $(X, Y) \sim \mathcal{D}$ and internal randomness) is at most $\overline{Q}$ for every $f$ must satisfy*
   $$\overline{Q} \;\ge\; \frac{(1 - 2\eta)^2}{192} \cdot 2^{r'}.$$

**Proposition 3 (Tightness of the $n = \omega(\log(1/\varepsilon))$ Threshold).**
*When the prior $\mathcal{D}$ is known (e.g., $\mathcal{D} = \mathrm{Unif}(\{0, 1\}^n \times \{0, 1\}^n)$) and $n \le c \log_2(1/\varepsilon)$ for a constant $c > 0$, querying $\mathcal{O}_f(x', y')$ at all $2^{2n} \le (1/\varepsilon)^{2c} = \mathrm{poly}(1/\varepsilon)$ state pairs recovers $f$ completely and enables exact simulation ($\eta = 0$) in $\mathrm{poly}(1/\varepsilon)$ queries. Thus the $n = \omega(\log(1/\varepsilon))$ regime in Theorem 2(1) is asymptotically sharp.*

---

## 4. Complete Proofs

### 4.1. Strict Support Separation of Triangular-Smoothed Reports

**Lemma 1 (Strict Support Separation).**
*Let $\varepsilon \in (0, 1)$, $b \ge \log_2(200/\varepsilon)$, and $L \in \mathbb{Z}_{\ge 1}$ with $L \cdot 2^{-b} \in [\varepsilon/50, \varepsilon/40]$. Set $d := \lceil \log_2(20/\varepsilon) \rceil \ge 5$ and $\gamma := 2^{-d}$. Then:*
1. *$\frac{\varepsilon}{40} < \gamma \le \frac{\varepsilon}{20} < \frac{1}{20}$, and $\frac{1}{2} \in \gamma \mathbb{Z}$.*
2. *For every $\mu \in [0, 1]$, every rounding map $\mathrm{round}_{2^{-b}}$ with $|\mathrm{round}_{2^{-b}}(\mu) - \mu| \le 2^{-b}$, and every $j$ in the support of the triangular law $\Pr[J = j] = (L - |j|)/L^2$:*
   $$\bigl|\mathrm{round}_{2^{-b}}(\mu) + j \cdot 2^{-b} - \mu\bigr| \;\le\; \frac{\varepsilon}{40} \;<\; \gamma.$$
3. *Consequently, for any $c \in \mathbb{R}$, the message distributions generated from $\mu_+ = c + \gamma$ and $\mu_- = c - \gamma$ have strictly disjoint supports: $M_+ > c$ almost surely and $M_- < c$ almost surely.*

*Proof.*
By definition of $d = \lceil \log_2(20/\varepsilon) \rceil$, we have $\log_2(20/\varepsilon) \le d < \log_2(20/\varepsilon) + 1 = \log_2(40/\varepsilon)$, so $20/\varepsilon \le 2^d < 40/\varepsilon$, giving $\frac{\varepsilon}{40} < \gamma = 2^{-d} \le \frac{\varepsilon}{20}$. Since $\varepsilon < 1$, $20/\varepsilon > 20$, so $d \ge 5$, whence $\frac{1}{2} = 2^{d-1} \gamma \in \gamma \mathbb{Z}$ and $\gamma < \frac{1}{20}$.

For the triangular PMF $\Pr[J = j] = (L - |j|)/L^2$ on $|j| \le L$, note that $\sum_{j = -(L-1)}^{L-1} (L - |j|) = L + 2\sum_{k=1}^{L-1} k = L^2$, and the endpoints $j = \pm L$ have probability $0$. Hence $|J| \le L - 1$ almost surely. By the triangle inequality,
$$\bigl|\mathrm{round}_{2^{-b}}(\mu) + J \cdot 2^{-b} - \mu\bigr| \;\le\; 2^{-b} + (L - 1) 2^{-b} \;=\; L \cdot 2^{-b} \;\le\; \frac{\varepsilon}{40} \;<\; \gamma.$$
Finally, if $\mu_+ = c + \gamma$, then $M_+ \ge c + \gamma - \frac{\varepsilon}{40} > c$ almost surely; if $\mu_- = c - \gamma$, then $M_- \le c - \gamma + \frac{\varepsilon}{40} < c$ almost surely. $\square$

---

### 4.2. The 2-Step-Delayed Stopped Alternating Martingale and Binary Lift

Fix $\varepsilon \in (0, 1)$, $d = \lceil \log_2(20/\varepsilon) \rceil$, $\gamma = 2^{-d}$, an integer $r \ge 1$, and $n \ge r + d$. Set the fiber size $F := 2^{n - r}$, noting that $2^d \mid F$ since $n - r \ge d$.

Let $\Omega_{\mathrm{inst}}$ denote the finite family of all tuples $\omega = (\pi_A, \pi_B, \tau, s)$, where:
- $\pi_A : \{0, 1\}^n \to \{-1, +1\}^r \times \mathbb{Z}_F$ is a bijection, written coordinatewise as $\pi_A(x) = (a(x), \phi(x))$ with $a(x) = (a_1(x), \dots, a_r(x)) \in \{-1, +1\}^r$ and $\phi(x) \in \mathbb{Z}_F$;
- $\pi_B : \{0, 1\}^n \to \{-1, +1\}^r \times \mathbb{Z}_F$ is a bijection, written $\pi_B(y) = (b(y), \psi(y))$ with $b(y) = (b_1(y), \dots, b_r(y)) \in \{-1, +1\}^r$ and $\psi(y) \in \mathbb{Z}_F$;
- $\tau : \{-1, +1\}^{2r - 2} \to \{-1, +1\}$ is an arbitrary sign table (for $r = 1$, $\tau$ is a single sign in $\{-1, +1\}$);
- $s : \{-1, +1\}^r \times \{-1, +1\}^r \to \mathbb{Z}_F$ is an arbitrary shift table.

For $\alpha = (\alpha_1, \dots, \alpha_r) \in \{-1, +1\}^r$ and $\beta = (\beta_1, \dots, \beta_r) \in \{-1, +1\}^r$, write $\alpha_{<j} := (\alpha_1, \dots, \alpha_{j-1})$, $\alpha_{\le j} := (\alpha_1, \dots, \alpha_j)$, and similarly $\beta_{<j}, \beta_{\le j}$.

**The 2-step-delayed stopped walk.** Given $\tau$, define the sign sequence $(W_1, \dots, W_{2r}) \in \{-1, +1\}^{2r}$ by
$$W_1 := \alpha_1, \qquad W_{2j - 1} := \alpha_j \beta_{j-1} \;\;(2 \le j \le r),$$
$$W_{2j} := \alpha_j \beta_j \;\;(1 \le j \le r - 1), \qquad W_{2r} := \alpha_r \beta_r \cdot \tau(\alpha_{<r}, \beta_{<r}).$$
Define the step sizes $d_1, \dots, d_{2r} \in \{0, \gamma\}$, increments $\Delta_1, \dots, \Delta_{2r}$, and martingale partial sums $V_0, V_1, \dots, V_{2r}$ recursively by $V_0 := \frac{1}{2}$ and, for $k = 1, \dots, 2r$:
$$d_k := \begin{cases} \gamma & \text{if } V_s \in [2\gamma,\; 1 - 2\gamma] \text{ for all } 0 \le s \le k - 2, \\ 0 & \text{otherwise,} \end{cases} \qquad \Delta_k := d_k W_k, \qquad V_k := V_{k-1} + \Delta_k.$$
(For $k = 1$, the condition $0 \le s \le -1$ is vacuous, so $d_1 = \gamma$; for $k = 2$, $V_0 = \frac{1}{2} \in [2\gamma, 1 - 2\gamma]$ since $\gamma < \frac{1}{20}$, so $d_2 = \gamma$.)

Observe the **crucial measurability property** of the 2-step delay:
- For every $j \in \{1, \dots, r\}$, $V_0, \dots, V_{2j-3}$ depend only on $(\alpha_{<j}, \beta_{<j-1})$, so **$d_{2j-1}$ depends only on $(\alpha_{<j}, \beta_{<j-1})$**—in particular, $d_{2j-1}$ is independent of both $\alpha_j$ and $\beta_{j-1}$ (and all later coordinates).
- For every $j \in \{1, \dots, r\}$, $V_0, \dots, V_{2j-2}$ depend only on $(\alpha_{<j}, \beta_{<j})$, so **$d_{2j}$ depends only on $(\alpha_{<j}, \beta_{<j})$**—in particular, $d_{2j}$ is independent of both $\alpha_j$ and $\beta_j$ (and all later coordinates).

Define the **alive event**
$$G_{\mathrm{alive}}(\alpha, \beta) := \bigl\{ V_s \in [2\gamma,\; 1 - 2\gamma] \text{ for all } 0 \le s \le 2r - 2 \bigr\} = \bigl\{ d_{2r}(\alpha_{<r}, \beta_{<r}) = \gamma \bigr\},$$
which depends only on $u := (\alpha_{<r}, \beta_{<r}) \in \{-1, +1\}^{2r-2}$ and **not** on $\alpha_r$, $\beta_r$, or $\tau$.

**Binary lift $f_\omega$.** Set $\mu_\omega(\alpha, \beta) := V_{2r}(\alpha, \beta)$ and $K_\omega(\alpha, \beta) := F \cdot \mu_\omega(\alpha, \beta)$. Define $f_\omega : \{0, 1\}^n \times \{0, 1\}^n \to \{0, 1\}$ by
$$f_\omega(x, y) := \mathbf{1}\!\Bigl[ \bigl(\phi(x) + \psi(y) + s(a(x), b(y))\bigr) \bmod F \;<\; K_\omega\bigl(a(x), b(y)\bigr) \Bigr].$$

**Lemma 2 (Boundedness and Exact Fiber Averages).**
*For every $\omega \in \Omega_{\mathrm{inst}}$:*
1. *$V_k(\alpha, \beta) \in [0, 1] \cap \gamma\mathbb{Z}$ for every $0 \le k \le 2r$ and every $(\alpha, \beta) \in \{-1, +1\}^{2r}$. Consequently, $K_\omega(\alpha, \beta) \in \{0, 1, \dots, F\}$ is an exact integer and $f_\omega(x, y) \in \{0, 1\} \subset [0, 1]$ everywhere.*
2. *Let $A_\alpha := a^{-1}(\alpha)$ and $B_\beta := b^{-1}(\beta)$. Then $|A_\alpha| = |B_\beta| = F$ for all $\alpha, \beta \in \{-1, +1\}^r$, and for every $x \in A_\alpha$ and every $y \in B_\beta$:*
   $$\frac{1}{F}\sum_{y' \in B_\beta} f_\omega(x, y') \;=\; \mu_\omega(\alpha, \beta) \;=\; \frac{1}{F}\sum_{x' \in A_\alpha} f_\omega(x', y).$$

*Proof.*
For (1), since $V_0 = \frac{1}{2} \in \gamma\mathbb{Z}$ (Lemma 1) and each $\Delta_k \in \{-\gamma, 0, +\gamma\}$, every $V_k \in \gamma\mathbb{Z}$. Let $s^*$ be the smallest index $s \in \{0, \dots, 2r\}$ with $V_s \notin [2\gamma, 1 - 2\gamma]$ (if no such index exists, $V_k \in [2\gamma, 1-2\gamma] \subset [0, 1]$ for all $k$). Since $V_0 = \frac{1}{2} \in [2\gamma, 1 - 2\gamma]$, we have $s^* \ge 1$ and $V_{s^*-1} \in [2\gamma, 1 - 2\gamma]$, so $V_{s^*} = V_{s^*-1} \pm \gamma \in [\gamma, 1 - \gamma]$. At step $s^* + 1$ (if $s^* + 1 \le 2r$), $|\Delta_{s^*+1}| \le \gamma$, so $V_{s^*+1} \in [0, 1]$. For every $k \ge s^* + 2$, $s^* \le k - 2$ forces $d_k = 0$ and $\Delta_k = 0$, so $V_k = V_{s^*+1} \in [0, 1]$. Thus $V_k \in [0, 1] \cap \gamma\mathbb{Z}$ for all $k$. Because $F = 2^{n-r}$ is divisible by $2^d = \gamma^{-1}$, $K_\omega(\alpha, \beta) = F \cdot V_{2r}(\alpha, \beta) \in \{0, 1, \dots, F\}$ is an exact integer.

For (2), because $\pi_A$ and $\pi_B$ are bijections onto $\{-1, +1\}^r \times \mathbb{Z}_F$, $|A_\alpha| = |B_\beta| = F$, $\phi|_{A_\alpha} : A_\alpha \to \mathbb{Z}_F$ is a bijection, and $\psi|_{B_\beta} : B_\beta \to \mathbb{Z}_F$ is a bijection. Fixing $x \in A_\alpha$ and $\beta$, as $y'$ ranges over $B_\beta$, $(\phi(x) + \psi(y') + s(\alpha, \beta)) \bmod F$ visits every residue in $\{0, 1, \dots, F-1\}$ exactly once, so exactly $K_\omega(\alpha, \beta)$ of them are strictly less than $K_\omega(\alpha, \beta)$. Dividing by $F$ yields $\mu_\omega(\alpha, \beta)$. The column average over $x' \in A_\alpha$ is identical. $\square$

**Lemma 3 (Exact Ideal Bayesian Conversation on $f_\omega$).**
*Fix any $\omega \in \Omega_{\mathrm{inst}}$, let $\mathcal{D} = \mathrm{Unif}(\{0, 1\}^n \times \{0, 1\}^n)$, and run the ideal §4 Bayesian agreement conversation $(M_1, \dots, M_T)$ for any $T \ge 2r$. On every realization $(X, Y) = (x, y)$ with $\alpha = a(x)$ and $\beta = b(y)$, let $s^*(\alpha, \beta) := \min(\{s \in \{0, \dots, 2r-2\} : V_s(\alpha, \beta) \notin [2\gamma, 1 - 2\gamma]\} \cup \{2r - 1\})$, and set $k^* := \min(s^* + 1,\; 2r)$. Then, almost surely:*
1. *For every round $t \in \{1, \dots, T\}$, the speaker's exact Bayesian posterior expectation satisfies*
   $$\mu_t \;=\; V_{\min(t,\, 2r)}(\alpha, \beta) \;=\; V_{\min(t,\, k^*)}(\alpha, \beta).$$
2. *Immediately after message $2r$ and in every subsequent round $t \in \{2r + 1, \dots, T\}$, Alice's and Bob's exact posterior expectations are both identically equal to $\mu_\omega(\alpha, \beta)$ (hence $|\mu^A - \mu^B| = 0 \le \varepsilon$ with probability $1 \ge 1 - \delta$).*
3. *Whenever $G_{\mathrm{alive}}(\alpha, \beta)$ holds, $k^* = 2r$, $\mu_{2r} = V_{2r-1}(\alpha, \beta) + \gamma \alpha_r \beta_r \tau(\alpha_{<r}, \beta_{<r})$, and the round-$2r$ message $M_{2r}$ satisfies*
   $$\mathrm{sign}\!\bigl(M_{2r} - V_{2r-1}(\alpha, \beta)\bigr) \;=\; \alpha_r \beta_r \tau(\alpha_{<r}, \beta_{<r}) \qquad \text{almost surely.}$$

*Proof.*
First, we verify the exact zero-mean property of future increments for uniform $(\alpha', \beta')$ conditioned on any prefix:
- Fix $j \in \{1, \dots, r\}$, any $\alpha' \in \{-1, +1\}^r$, and any $\beta'_{<j} \in \{-1, +1\}^{j-1}$, and draw $\beta'_{\ge j} \sim \mathrm{Unif}(\{-1, +1\}^{r-j+1})$. For every $k \ge 2j$:
  - If $k = 2\ell$ with $\ell \ge j$, then $\Delta_{2\ell} = d_{2\ell}(\alpha'_{<\ell}, \beta'_{<\ell}) \cdot \alpha'_\ell \beta'_\ell$ (times $\tau(\alpha'_{<r}, \beta'_{<r})$ when $\ell = r$). Conditioning on $\beta'_{<\ell}$, the factor $\beta'_\ell$ is uniform on $\{-1, +1\}$ while all other factors are fixed, so $\mathbb{E}[\Delta_{2\ell} \mid \alpha', \beta'_{<j}] = 0$.
  - If $k = 2\ell - 1$ with $\ell \ge j + 1$, then $\Delta_{2\ell-1} = d_{2\ell-1}(\alpha'_{<\ell}, \beta'_{<\ell-1}) \cdot \alpha'_\ell \beta'_{\ell-1}$. Since $\ell - 1 \ge j$, conditioning on $\beta'_{<\ell-1}$ leaves $\beta'_{\ell-1}$ uniform on $\{-1, +1\}$, so $\mathbb{E}[\Delta_{2\ell-1} \mid \alpha', \beta'_{<j}] = 0$.
  Hence
  $$\mathbb{E}_{\beta'_{\ge j}}\bigl[\mu_\omega(\alpha', \beta')\bigr] \;=\; \frac{1}{2} + \sum_{k=1}^{2j-1} \Delta_k(\alpha', \beta') \;=\; V_{2j-1}(\alpha', \beta'). \tag{1}$$
- Symmetrically, fix $j \in \{1, \dots, r\}$, any $\beta' \in \{-1, +1\}^r$, and any $\alpha'_{\le j} \in \{-1, +1\}^j$, and draw $\alpha'_{>j} \sim \mathrm{Unif}(\{-1, +1\}^{r-j})$. For every $k \ge 2j + 1$:
  - If $k = 2\ell - 1$ with $\ell \ge j + 1$, $\Delta_{2\ell-1} = d_{2\ell-1}(\alpha'_{<\ell}, \beta'_{<\ell-1}) \cdot \alpha'_\ell \beta'_{\ell-1}$ has fresh zero-mean factor $\alpha'_\ell$.
  - If $k = 2\ell$ with $\ell \ge j + 1$, $\Delta_{2\ell} = d_{2\ell}(\alpha'_{<\ell}, \beta'_{<\ell}) \cdot \alpha'_\ell \beta'_\ell$ (times $\tau$ for $\ell = r$) has fresh zero-mean factor $\alpha'_\ell$.
  Hence
  $$\mathbb{E}_{\alpha'_{>j}}\bigl[\mu_\omega(\alpha', \beta')\bigr] \;=\; \frac{1}{2} + \sum_{k=1}^{2j} \Delta_k(\alpha', \beta') \;=\; V_{2j}(\alpha', \beta'). \tag{2}$$

We now prove by induction on $t = 0, 1, \dots, 2r$ that on every positive-probability transcript prefix $h_t = (m_1, \dots, m_t)$, writing $p_t := \min(t, k^*(\alpha, \beta))$:
- $h_t$ uniquely determines the prefix $\bigl(\alpha_1, \dots, \alpha_{\lceil p_t / 2 \rceil},\; \beta_1, \dots, \beta_{\lfloor p_t / 2 \rfloor}\bigr)$ (and hence determines $V_0, \dots, V_{p_t}$ and whether $t \ge k^*$),
- the posterior law of $(X', Y')$ given $H_t = h_t$ is **exact uniform** on the product fiber
  $$\mathcal{R}_t(h_t) := \bigl\{x' : a_{\le \lceil p_t/2 \rceil}(x') = \alpha_{\le \lceil p_t/2 \rceil}\bigr\} \times \bigl\{y' : b_{\le \lfloor p_t/2 \rfloor}(y') = \beta_{\le \lfloor p_t/2 \rfloor}\bigr\},$$
- and (for $t \ge 1$) the speaker's exact posterior mean in round $t$ equals $V_{\min(t, k^*)}(\alpha, \beta) = V_t(\alpha, \beta)$.

*Base case $t = 0$:* $p_0 = 0$, $h_0$ is empty, and $\mathcal{R}_0 = \{0, 1\}^n \times \{0, 1\}^n$ with uniform prior.

*Inductive step ($t - 1 \to t$, for $1 \le t \le 2r$):* Assume the claim holds at $t - 1$. Consider odd $t = 2j - 1$ (Alice speaks; the even case $t = 2j$ is identical with the roles of $\alpha$ and $\beta$ interchanged and using (2) in place of (1)). By the induction hypothesis, given $H_{t-1} = h_{t-1}$, $(X', Y')$ is uniform on $\mathcal{R}_{t-1}(h_{t-1})$.
- **Case A: $t - 1 < k^*$.** Then $p_{t-1} = 2j - 2$, so $h_{t-1}$ fixes $(\alpha_{<j}, \beta_{<j})$ and $V_0, \dots, V_{2j-2}$, and moreover $s^* \ge 2j - 2$ implies $V_s \in [2\gamma, 1 - 2\gamma]$ for all $0 \le s \le 2j - 3$, so $d_{2j-1} = \gamma$. Given $X' = x' \in A_{\alpha'}$ (with $\alpha'_{<j} = \alpha_{<j}$) and $H_{t-1} = h_{t-1}$, $Y'$ is uniform on $\bigcup_{\beta'_{\ge j}} B_{(\beta_{<j}, \beta'_{\ge j})}$. By Lemma 2(2) and equation (1), Alice's posterior mean is
  $$\mu_{2j-1}(x', h_{t-1}) = \mathbb{E}_{\beta'_{\ge j}}\!\left[\frac{1}{F}\sum_{y' \in B_{(\beta_{<j}, \beta'_{\ge j})}} f_\omega(x', y')\right] = \mathbb{E}_{\beta'_{\ge j}}\bigl[\mu_\omega(\alpha', (\beta_{<j}, \beta'_{\ge j}))\bigr] = V_{2j-1}(\alpha', \beta) = V_{2j-2} + \gamma W_{2j-1},$$
  where $W_1 = \alpha'_1$ (for $j=1$) or $W_{2j-1} = \alpha'_j \beta_{j-1}$ (for $j \ge 2$). Note two consequences:
  1. $\mu_{2j-1}(x', h_{t-1})$ depends on $x'$ **solely through $a_j(x') = \alpha'_j$**, taking the two values $V_{2j-2} + \gamma$ and $V_{2j-2} - \gamma$.
  2. By Lemma 1(3), the noisy message $m_{2j-1}$ satisfies $m_{2j-1} > V_{2j-2}$ when $W_{2j-1} = +1$ and $m_{2j-1} < V_{2j-2}$ when $W_{2j-1} = -1$. Since $h_{t-1}$ already fixes $V_{2j-2}$ (and $\beta_{j-1}$ if $j \ge 2$), $m_{2j-1}$ uniquely determines $\alpha_j$ (and $V_{2j-1}$), while giving identical likelihood to every $x'$ with $a_{\le j}(x') = \alpha_{\le j}$ and every $y'$ with $b_{<j}(y') = \beta_{<j}$. Thus the posterior on $(X', Y')$ given $H_t = h_t$ is exact uniform on $\mathcal{R}_t(h_t)$ (with $p_t = t$).
  (In the even case $t = 2r$ under Case A, $G_{\mathrm{alive}}(\alpha, \beta)$ holds, $d_{2r} = \gamma$, $\mu_{2r} = V_{2r-1} + \gamma \alpha_r \beta_r \tau(\alpha_{<r}, \beta_{<r})$, and Lemma 1(3) yields claim (3) and uniquely determines $\beta_r$ from $m_{2r}$ since $\tau(\alpha_{<r}, \beta_{<r})$ and $\alpha_r$ are fixed by $h_{2r-1}$.)
- **Case B: $t - 1 \ge k^*$.** Then $s^* \le k^* - 1 \le t - 2$, so $d_k = 0$ for all $k \ge k^* + 1$. Consequently $\mu_\omega(\alpha', \beta') = V_{k^*}(\alpha, \beta)$ is **constant** over all $(\alpha', \beta')$ compatible with $\mathcal{R}_{t-1}(h_{t-1})$. By Lemma 2(2), $\mu_t(x', h_{t-1}) = V_{k^*}(\alpha, \beta) = V_t(\alpha, \beta)$ identically for every $x'$ in $\mathcal{R}_{t-1}(h_{t-1})$. Therefore the distribution of $M_t$ is independent of $(X', Y')$ on $\mathcal{R}_{t-1}(h_{t-1})$, so Bayes' rule leaves the posterior unchanged: exact uniform on $\mathcal{R}_t(h_t) = \mathcal{R}_{t-1}(h_{t-1})$.

This completes the induction through $t = 2r$. Immediately after message $2r$, both cases have reached $p_{2r} = k^*$ where $\mu_\omega(\alpha', \beta') = V_{k^*}(\alpha, \beta) = V_{2r}(\alpha, \beta) = \mu_\omega(\alpha, \beta)$ is constant on $\mathcal{R}_{2r}(h_{2r})$; hence by Lemma 2(2), both Alice's and Bob's exact posterior expectations given $H_{2r} = h_{2r}$ (and in every subsequent round $t \in \{2r + 1, \dots, T\}$) equal $\mu_\omega(\alpha, \beta)$ identically, proving (1) and (2). $\square$

---

### 4.3. Survival Probability of the Walk

**Lemma 4 (Survival Probability of $G_{\mathrm{alive}}$).**
*Draw $(\alpha, \beta) \sim \mathrm{Unif}(\{-1, +1\}^r \times \{-1, +1\}^r)$ and let $m := 2r - 2 \ge 0$ and $a := \frac{1/2 - 2\gamma}{\gamma} > 0$. Then*
$$\Pr\bigl[\neg G_{\mathrm{alive}}(\alpha, \beta)\bigr] \;\le\; 2 \exp\!\left(-\frac{a^2}{2m}\right)$$
*(interpreting the right-hand side as $0$ when $m = 0$). In particular, if $1 \le r \le \frac{(1/2 - 2\gamma)^2}{4\gamma^2 \ln(6/(1 - 2\eta))}$, then*
$$\Pr\bigl[\neg G_{\mathrm{alive}}(\alpha, \beta)\bigr] \;\le\; \frac{1 - 2\eta}{3}.$$

*Proof.*
When $r = 1$, $m = 0$ and $G_{\mathrm{alive}} = \{V_0 \in [2\gamma, 1 - 2\gamma]\}$ holds with probability $1$. Assume $r \ge 2$, so $m = 2r - 2 \ge 2$.
Notice that the map $(\alpha_1, \dots, \alpha_{r-1}, \beta_1, \dots, \beta_{r-1}) \mapsto (W_1, W_2, \dots, W_{2r-2}) = (\alpha_1, \alpha_1\beta_1, \alpha_2\beta_1, \dots, \alpha_{r-1}\beta_{r-1})$ is a bijection on $\{-1, +1\}^{2r-2}$ (inverted sequentially by $\alpha_1 = W_1$, $\beta_1 = W_1 W_2$, $\alpha_2 = \beta_1 W_3$, etc.). Hence $(W_1, \dots, W_m)$ are i.i.d. uniform on $\{-1, +1\}$.

Let $S_k := \sum_{i=1}^k W_i$ for $0 \le k \le m$. Until the first time $k \le m$ that $|S_k| > a$, we have $V_s = \frac{1}{2} + \gamma S_s \in [2\gamma, 1 - 2\gamma]$ for all $s < k$, so $d_1 = \dots = d_k = \gamma$ and $V_k = \frac{1}{2} + \gamma S_k$. Thus
$$\neg G_{\mathrm{alive}}(\alpha, \beta) \;=\; \Bigl\{ \max_{1 \le k \le m} |S_k| > a \Bigr\} \;\subseteq\; \Bigl\{ \max_{1 \le k \le m} S_k \ge a \Bigr\} \cup \Bigl\{ \max_{1 \le k \le m} (-S_k) \ge a \Bigr\}.$$
For any $\theta > 0$, define $Y_k := \exp(\theta S_k - k \ln \cosh \theta)$. Since $\mathbb{E}[e^{\theta W_k}] = \cosh \theta$, $(Y_k)_{k=0}^m$ is a non-negative martingale with $Y_0 = 1$. Let $\sigma := \min(\{1 \le k \le m : S_k \ge a\} \cup \{m\})$. By the optional stopping theorem for bounded stopping times, $\mathbb{E}[Y_\sigma] = \mathbb{E}[Y_0] = 1$. Using $\ln \cosh \theta \le \theta^2 / 2$ (as $\cosh \theta = \sum_{i=0}^\infty \frac{\theta^{2i}}{(2i)!} \le \sum_{i=0}^\infty \frac{(\theta^2/2)^i}{i!} = e^{\theta^2/2}$), on the event $\{\max_{1 \le k \le m} S_k \ge a\}$ we have $S_\sigma \ge a$ and $\sigma \le m$, so $Y_\sigma \ge \exp(\theta a - m \theta^2 / 2)$. By Markov's inequality,
$$\Pr\Bigl[\max_{1 \le k \le m} S_k \ge a\Bigr] \;\le\; \frac{\mathbb{E}[Y_\sigma]}{\exp(\theta a - m\theta^2 / 2)} \;=\; \exp\!\left(-\theta a + \frac{m\theta^2}{2}\right).$$
Choosing $\theta = a / m > 0$ yields $\Pr[\max_{1 \le k \le m} S_k \ge a] \le \exp(-a^2 / (2m))$. By symmetry for $(-S_k)$ and a union bound, $\Pr[\neg G_{\mathrm{alive}}] \le 2\exp(-a^2/(2m))$.

Finally, since $m = 2r - 2 < 2r$, whenever $r \le \frac{(1/2 - 2\gamma)^2}{4\gamma^2 \ln(6/(1 - 2\eta))} = \frac{a^2}{4 \ln(6/(1 - 2\eta))}$, we have $\frac{a^2}{2m} > \frac{a^2}{4r} \ge \ln\bigl(\frac{6}{1 - 2\eta}\bigr)$, and therefore $\Pr[\neg G_{\mathrm{alive}}] \le 2 \cdot \frac{1 - 2\eta}{6} = \frac{1 - 2\eta}{3}$. $\square$

---

### 4.4. Involution Coupling and Adaptive Bijection-Symmetry Lemma

Let $\omega = (\pi_A, \pi_B, \tau, s) \sim \mathrm{Unif}(\Omega_{\mathrm{inst}})$ and $(X, Y) \sim \mathrm{Unif}(\{0, 1\}^n \times \{0, 1\}^n)$ independently. For any $(\omega, x, y)$, let $\alpha = a(x)$, $\beta = b(y)$, $u^* := (\alpha_{<r}, \beta_{<r}) \in \{-1, +1\}^{2r-2}$, and define the **flipped instance**
$$\omega' = \mathrm{Flip}(\omega; x, y) := (\pi_A, \pi_B, \tau', s), \qquad \tau'(u) := \begin{cases} -\tau(u) & \text{if } u = u^*, \\ \tau(u) & \text{if } u \neq u^*. \end{cases}$$
Also define the **bad rectangle**
$$G^*(\omega, x, y) := \bigl\{x' \in \{0, 1\}^n : a_{<r}(x') = \alpha_{<r}\bigr\} \times \bigl\{y' \in \{0, 1\}^n : b_{<r}(y') = \beta_{<r}\bigr\}.$$

**Lemma 5 (Involution & One-Point Coupling).**
1. *The map $(\omega, x, y) \mapsto (\mathrm{Flip}(\omega; x, y), x, y)$ is an involution on $\Omega_{\mathrm{inst}} \times \{0, 1\}^n \times \{0, 1\}^n$, hence measure-preserving under the uniform distribution.*
2. *For every $(\omega, x, y)$ and every $(x', y') \notin G^*(\omega, x, y)$, we have $f_\omega(x', y') = f_{\omega'}(x', y')$.*
3. *Under $(\omega, X, Y) \sim \mathrm{Unif}(\Omega_{\mathrm{inst}} \times \{0, 1\}^n \times \{0, 1\}^n)$,*
   $$\Pr_{\omega, X, Y}\bigl[ f_\omega(X, Y) \neq f_{\omega'}(X, Y) \bigr] \;=\; 2\gamma \cdot \Pr[G_{\mathrm{alive}}] \;\le\; 2\gamma.$$

*Proof.*
Claim (1) is immediate because $\mathrm{Flip}$ leaves $(\pi_A, \pi_B, s, x, y)$ fixed (hence leaves $u^*$ fixed) and negates $\tau(u^*)$ twice.

For (2), if $(x', y') \notin G^*(\omega, x, y)$, then $(a_{<r}(x'), b_{<r}(y')) \neq u^*$, so $\tau'(a_{<r}(x'), b_{<r}(y')) = \tau(a_{<r}(x'), b_{<r}(y'))$. Because $V_0, \dots, V_{2r-1}$ do not depend on $\tau$ at all and $\Delta_{2r}$ only queries $\tau$ at $(a_{<r}(x'), b_{<r}(y'))$, we have $K_\omega(a(x'), b(y')) = K_{\omega'}(a(x'), b(y'))$ and therefore $f_\omega(x', y') = f_{\omega'}(x', y')$.

For (3), condition on any fixed $(\pi_A, \pi_B, \tau, X, Y)$ (which fixes $\alpha = a(X)$, $\beta = b(Y)$, $G_{\mathrm{alive}}$, $K_\omega(\alpha, \beta)$, and $K_{\omega'}(\alpha, \beta)$). On $\neg G_{\mathrm{alive}}$, $d_{2r} = 0$, so $K_\omega(\alpha, \beta) = K_{\omega'}(\alpha, \beta)$ and $f_\omega(X, Y) = f_{\omega'}(X, Y)$. On $G_{\mathrm{alive}}$, $|K_\omega(\alpha, \beta) - K_{\omega'}(\alpha, \beta)| = F \cdot 2\gamma$. Since $s(\alpha, \beta)$ is uniform on $\mathbb{Z}_F$ independent of $(\pi_A, \pi_B, \tau, X, Y)$, the residue $(\phi(X) + \psi(Y) + s(\alpha, \beta)) \bmod F$ is uniform on $\{0, 1, \dots, F - 1\}$, so it falls between $\min(K_\omega, K_{\omega'})$ and $\max(K_\omega, K_{\omega'})$ with exact probability $\frac{2\gamma F}{F} = 2\gamma$. Averaging over $(\pi_A, \pi_B, \tau, X, Y)$ yields $\Pr[f_\omega(X, Y) \neq f_{\omega'}(X, Y)] = 2\gamma \cdot \Pr[G_{\mathrm{alive}}] \le 2\gamma$. $\square$

**Lemma 6 (Adaptive Bijection-Symmetry Bound).**
*Let $\mathcal{C}$ be any randomized centralized algorithm that takes $(X, Y)$ and makes at most $Q < 2^n$ adaptive queries $(x'_1, y'_1), \dots, (x'_Q, y'_Q)$ to $\mathcal{O}_{f_\omega}$. Let $E_{\mathrm{hit}}$ be the event that $\mathcal{C}^{f_\omega}(X, Y)$ queries at least one pair $(x'_t, y'_t) \in G^*(\omega, X, Y) \setminus \{(X, Y)\}$. Then*
$$\Pr_{\omega, X, Y, R}[E_{\mathrm{hit}}] \;\le\; \frac{2 Q (2^{n - r + 1} - 1)}{2^n - Q}.$$

*Proof.*
Without loss of generality, pad any branch on which $\mathcal{C}$ halts before $Q$ queries with dummy repeated queries $(X, Y)$ (which lie outside $G^*(\omega, X, Y) \setminus \{(X, Y)\}$ and do not affect $E_{\mathrm{hit}}$), so that every execution path reaches exact depth $Q$. Every pair $(x'_t, y'_t) \in G^*(\omega, X, Y) \setminus \{(X, Y)\}$ satisfies at least one of the two events:
- $E_X$: there exists $t \in \{1, \dots, Q\}$ with $x'_t \neq X$ and $a_{<r}(x'_t) = a_{<r}(X)$;
- $E_Y$: there exists $t \in \{1, \dots, Q\}$ with $y'_t \neq Y$ and $b_{<r}(y'_t) = b_{<r}(Y)$.

We bound $\Pr[E_X]$; by symmetry, $\Pr[E_Y]$ obeys the identical bound. Condition on any fixed realization of $(X, Y, R, \pi_B, \tau, s) = (x, y, r_{\mathrm{coins}}, \pi_B, \tau, s)$. With these variables fixed, $\mathcal{C}$ is a deterministic adaptive query tree of exact depth $Q$ whose only remaining randomness is the uniformly random bijection $\pi_A : \{0, 1\}^n \to \{-1, +1\}^r \times \mathbb{Z}_F$.

For each $t \in \{1, \dots, Q\}$, let $W_{t-1} := \{x, x'_1, \dots, x'_{t-1}\}$ be the set of $x$-coordinates seen before query $t$ (noting $|W_{t-1}| \le t \le Q$). Observe that $E_X$ occurs if and only if there exists $t \in \{1, \dots, Q\}$ such that $x'_t \notin W_{t-1}$ and $a_{<r}(x'_t) = a_{<r}(x)$ (since any $x'_t \in W_{t-1} \setminus \{x\}$ was already a fresh element at its first appearance).

Fix $t \in \{1, \dots, Q\}$ and consider any node $v$ at depth $t - 1$ in the deterministic query tree. Along the path to $v$, the previous queries $(x'_1, y'_1), \dots, (x'_{t-1}, y'_{t-1})$, the set $W_{t-1}(v) = \{x, x'_1, \dots, x'_{t-1}\}$, and the next query $(x'_t(v), y'_t(v))$ are completely fixed. Crucially, the oracle answers $f_\omega(x'_1, y'_1), \dots, f_\omega(x'_{t-1}, y'_{t-1})$ depend on $\pi_A$ **solely through the restriction $\pi_A|_{W_{t-1}(v)}$** (and the already-fixed $\pi_B, \tau, s$). Consequently, for every injection $\rho : W_{t-1}(v) \hookrightarrow \{-1, +1\}^r \times \mathbb{Z}_F$ that realizes path $v$, the event $\{\text{path} = v \text{ and } \pi_A|_{W_{t-1}(v)} = \rho\}$ equals $\{\pi_A|_{W_{t-1}(v)} = \rho\}$. Conditioned on this event, $\pi_A$ is a uniformly random bijection from $\{0, 1\}^n \setminus W_{t-1}(v)$ onto $\bigl(\{-1, +1\}^r \times \mathbb{Z}_F\bigr) \setminus \rho(W_{t-1}(v))$.

If $x'_t(v) \notin W_{t-1}(v)$, then $\pi_A(x'_t(v))$ is uniform over the $2^n - |W_{t-1}(v)|$ remaining image elements. In all of $\{-1, +1\}^r \times \mathbb{Z}_F$, exactly $2 \cdot F = 2^{n-r+1}$ elements have first $r - 1$ bits equal to $a_{<r}(x)$; at least one of them (namely $\rho(x) = \pi_A(x)$, since $x \in W_{t-1}(v)$) is already occupied in $\rho(W_{t-1}(v))$. Hence at most $2^{n-r+1} - 1$ remaining image elements match $a_{<r}(x)$, so
$$\Pr_{\pi_A}\Bigl[ x'_t(v) \notin W_{t-1}(v) \text{ and } a_{<r}(x'_t(v)) = a_{<r}(x) \;\Big|\; \pi_A|_{W_{t-1}(v)} = \rho \Bigr] \;\le\; \frac{2^{n - r + 1} - 1}{2^n - |W_{t-1}(v)|} \;\le\; \frac{2^{n - r + 1} - 1}{2^n - Q}.$$
Summing over the partition of all $(v, \rho)$, taking expectation over $(X, Y, R, \pi_B, \tau, s)$, and union-bounding over $t = 1, \dots, Q$ yields $\Pr[E_X] \le \frac{Q (2^{n-r+1} - 1)}{2^n - Q}$. Applying the identical bound to $E_Y$ gives $\Pr[E_{\mathrm{hit}}] \le \Pr[E_X] + \Pr[E_Y] \le \frac{2Q(2^{n-r+1} - 1)}{2^n - Q}$. $\square$

---

### 4.5. Proofs of Theorems 1, 2, and Proposition 3

#### Proof of Theorem 1 and Theorem 2(1)

Let $\varepsilon \in (0, 1)$, $\delta \in (0, 1]$, $\eta \in [0, 1/2)$ with $\varepsilon \le \frac{10}{3}(1 - 2\eta)$, $d = \lceil \log_2(20/\varepsilon) \rceil$, $\gamma = 2^{-d}$, and any $n \ge d + 1$ and integer $r$ satisfying $1 \le r \le \min\bigl(n - d,\; r_{\max}(\varepsilon, \delta, \eta)\bigr)$. Note that $n - r \ge d \ge 5$, so $2^{n-1} \ge 2^{r + d - 1} \ge 16 \cdot 2^r > \frac{1 - 2\eta}{24} \cdot 2^r$. Thus if $Q \ge 2^{n-1}$, the claimed lower bound holds trivially. Assume henceforth that $Q < 2^{n-1}$ (in particular $2^n - Q > 2^{n-1}$).

Let $\mathcal{C}$ be any randomized centralized simulator making at most $Q$ worst-case queries to $\mathcal{O}_f$ (with internal randomness $R$, and note that for $\mathcal{D} = \mathrm{Unif}(\{0, 1\}^n \times \{0, 1\}^n)$, any calls to $\mathcal{O}_{Y|X}$ or $\mathcal{O}_{X|Y}$ simply return fresh uniform $n$-bit strings and may be absorbed into $R$ without changing the query count to $\mathcal{O}_f$). Suppose $\mathcal{C}$ outputs a transcript $\widetilde{M}^{(\omega)}_{1:2r}$ satisfying
$$d_{\mathrm{TV}}\!\Bigl( (X, Y, \widetilde{M}^{(\omega)}_{1:2r}),\; (X, Y, M^{(\omega)}_{1:2r}) \Bigr) \;\le\; \eta \qquad \forall \omega \in \Omega_{\mathrm{inst}}$$
(which is implied by TV error $\le \eta$ on the full $T$-message transcript since $2r \le T$).

For any tuple $(\omega, x, y, m_{1:2r})$, define the referee's correctness event
$$\mathcal{E}_{\mathrm{ok}}(\omega, x, y, m_{1:2r}) \;:=\; \bigl(\neg G_{\mathrm{alive}}(a(x), b(y))\bigr) \;\lor\; \Bigl(\mathrm{sign}\bigl(m_{2r} - V_{2r-1}(\omega, x, y)\bigr) = a_r(x) b_r(y) \tau(u^*)\Bigr).$$
By Lemma 3(3), for every $\omega \in \Omega_{\mathrm{inst}}$, the ideal conversation satisfies $\Pr[\mathcal{E}_{\mathrm{ok}}(\omega, X, Y, M^{(\omega)}_{1:2r})] = 1$. Since $d_{\mathrm{TV}} \le \eta$ for every $\omega$, the simulated transcript satisfies
$$\Pr_{X, Y, R}\bigl[\neg \mathcal{E}_{\mathrm{ok}}(\omega, X, Y, \widetilde{M}^{(\omega)}_{1:2r})\bigr] \;\le\; \eta \qquad \forall \omega \in \Omega_{\mathrm{inst}}.$$
Averaging over $\omega \sim \mathrm{Unif}(\Omega_{\mathrm{inst}})$ gives $\Pr_{\omega, X, Y, R}[\neg \mathcal{E}_{\mathrm{ok}}(\omega, X, Y, \widetilde{M}^{(\omega)}_{1:2r})] \le \eta$. Because $(\omega, X, Y) \mapsto (\omega', X, Y)$ (where $\omega' = \mathrm{Flip}(\omega; X, Y)$) is a measure-preserving involution (Lemma 5(1)) and $R$ is independent of $(\omega, X, Y)$, we likewise have
$$\Pr_{\omega, X, Y, R}\bigl[\neg \mathcal{E}_{\mathrm{ok}}(\omega', X, Y, \widetilde{M}^{(\omega')}_{1:2r})\bigr] \;\le\; \eta.$$

Now couple $\mathcal{C}^{f_\omega}(X, Y; R)$ and $\mathcal{C}^{f_{\omega'}}(X, Y; R)$ using the same $(\omega, X, Y, R)$. Whenever $G_{\mathrm{alive}}$, $\mathcal{E}_{\mathrm{ok}}(\omega, X, Y, \widetilde{M}^{(\omega)}_{1:2r})$, and $\mathcal{E}_{\mathrm{ok}}(\omega', X, Y, \widetilde{M}^{(\omega')}_{1:2r})$ all hold simultaneously, $\tau'(u^*) = -\tau(u^*)$ while $V_{2r-1}$, $a_r(X)$, and $b_r(Y)$ are invariant under $\mathrm{Flip}$, so
$$\mathrm{sign}\bigl(\widetilde{M}^{(\omega)}_{2r} - V_{2r-1}\bigr) = a_r(X) b_r(Y) \tau(u^*) \neq -a_r(X) b_r(Y) \tau(u^*) = \mathrm{sign}\bigl(\widetilde{M}^{(\omega')}_{2r} - V_{2r-1}\bigr),$$
forcing $\widetilde{M}^{(\omega)}_{1:2r} \neq \widetilde{M}^{(\omega')}_{1:2r}$. By the union bound and Lemma 4,
$$\Pr_{\omega, X, Y, R}\bigl[\widetilde{M}^{(\omega)}_{1:2r} \neq \widetilde{M}^{(\omega')}_{1:2r}\bigr] \;\ge\; 1 - \Pr[\neg G_{\mathrm{alive}}] - 2\eta \;\ge\; 1 - 2\eta - \frac{1 - 2\eta}{3} \;=\; \frac{2}{3}(1 - 2\eta). \tag{3}$$

On the other hand, if neither $f_\omega(X, Y) \neq f_{\omega'}(X, Y)$ nor $E_{\mathrm{hit}}$ (the event that $\mathcal{C}^{f_\omega}(X, Y; R)$ queries a point in $G^*(\omega, X, Y) \setminus \{(X, Y)\}$) occurs, then by Lemma 5(2) every query made by $\mathcal{C}^{f_\omega}(X, Y; R)$ receives the identical answer from $f_{\omega'}$. By induction on query index $t = 1, \dots, Q$, both executions follow the exact same trajectory and output $\widetilde{M}^{(\omega)}_{1:2r} = \widetilde{M}^{(\omega')}_{1:2r}$. Combining Lemmas 5(3) and 6 with $2^n - Q > 2^{n-1}$ gives
$$\Pr_{\omega, X, Y, R}\bigl[\widetilde{M}^{(\omega)}_{1:2r} \neq \widetilde{M}^{(\omega')}_{1:2r}\bigr] \;\le\; \Pr\bigl[f_\omega(X, Y) \neq f_{\omega'}(X, Y)\bigr] + \Pr[E_{\mathrm{hit}}] \;\le\; 2\gamma + \frac{2 Q (2^{n - r + 1} - 1)}{2^n - Q} \;\le\; 2\gamma + 8 Q \cdot 2^{-r}. \tag{4}$$

Combining (3) and (4):
$$8 Q \cdot 2^{-r} \;\ge\; \frac{2}{3}(1 - 2\eta) - 2\gamma.$$
By Lemma 1(1) and the hypothesis $\varepsilon \le \frac{10}{3}(1 - 2\eta)$, we have $2\gamma \le \frac{\varepsilon}{10} \le \frac{1}{3}(1 - 2\eta)$, so $\frac{2}{3}(1 - 2\eta) - 2\gamma \ge \frac{1}{3}(1 - 2\eta)$. Therefore
$$Q \;\ge\; \frac{1 - 2\eta}{24} \cdot 2^r.$$
Finally, for the asymptotic expression in Theorem 1: since $\varepsilon < 1$, $\gamma \le \frac{\varepsilon}{20} < \frac{1}{20}$, so $\frac{1}{2} - 2\gamma > \frac{2}{5}$ and $\frac{(1/2 - 2\gamma)^2}{4\gamma^2} > \frac{4/25}{4 \cdot \varepsilon^2 / 400} = \frac{16}{\varepsilon^2}$. Meanwhile $\lfloor T/2 \rfloor = \lfloor \lceil 2/(\delta\varepsilon^2) \rceil / 2 \rfloor \ge \frac{1}{\delta\varepsilon^2} - \frac{1}{2}$. Hence
$$r_{\max}(\varepsilon, \delta, \eta) \;\ge\; \min\!\left(\frac{16}{\ln\bigl(\frac{6}{1 - 2\eta}\bigr)},\; \frac{1}{\delta}\right)\frac{1}{\varepsilon^2} - 1.$$
Setting $r = r_{\max}$ (for $n \ge r_{\max} + d$) proves Theorem 1, and keeping $r \le \min(n - d, r_{\max})$ general proves Theorem 2(1). $\square$

#### Proof of Theorem 2(2) (Expected Query Complexity)

Let $\mathcal{C}$ be a randomized simulator achieving total variation error at most $\eta < 1/2$ whose expected number of $\mathcal{O}_f$ queries is at most $\overline{Q}$ for every $f : \{0, 1\}^n \times \{0, 1\}^n \to \{0, 1\}$. Set $\kappa := \frac{4}{1 - 2\eta} > 4$ and $Q_{\max} := \lfloor \kappa \overline{Q} \rfloor \in \mathbb{Z}_{\ge 0}$, so that $Q_{\max} \le \kappa \overline{Q} < Q_{\max} + 1$.

Let $\mathcal{C}_{\mathrm{trunc}}$ be the worst-case $Q_{\max}$-query algorithm that simulates $\mathcal{C}$ and halts with default output $0^T$ if $\mathcal{C}$ attempts to make a $(Q_{\max} + 1)$-st query to $\mathcal{O}_f$. By Markov's inequality, for every $f$,
$$d_{\mathrm{TV}}\!\Bigl( (X, Y, \widetilde{M}_{\mathrm{trunc}}),\; (X, Y, \widetilde{M}) \Bigr) \;\le\; \Pr\bigl[\#\text{queries} \ge Q_{\max} + 1\bigr] \;\le\; \frac{\overline{Q}}{Q_{\max} + 1} \;<\; \frac{1}{\kappa} \;=\; \frac{1 - 2\eta}{4}.$$
By the triangle inequality, $\mathcal{C}_{\mathrm{trunc}}$ achieves total variation error at most $\eta' := \eta + \frac{1 - 2\eta}{4} = \frac{1}{2} - \frac{1 - 2\eta}{4} < \frac{1}{2}$, which satisfies $1 - 2\eta' = \frac{1 - 2\eta}{2}$. Since $\varepsilon \le \frac{5}{3}(1 - 2\eta) = \frac{10}{3}(1 - 2\eta')$, applying Theorem 2(1) to $\mathcal{C}_{\mathrm{trunc}}$ at error threshold $\eta'$ and $r' = \min\bigl(n - d,\; r_{\max}(\varepsilon, \delta, \eta')\bigr)$ yields
$$\frac{4}{1 - 2\eta} \overline{Q} \;=\; \kappa \overline{Q} \;\ge\; Q_{\max} \;\ge\; \frac{1 - 2\eta'}{24} \cdot 2^{r'} \;=\; \frac{1 - 2\eta}{48} \cdot 2^{r'},$$
and multiplying by $\frac{1 - 2\eta}{4}$ gives $\overline{Q} \ge \frac{(1 - 2\eta)^2}{192} \cdot 2^{r'}$. $\square$

#### Proof of Proposition 3

When $\mathcal{D}$ is known explicitly and $n \le c \log_2(1/\varepsilon)$, the state space has size $|\{0, 1\}^n \times \{0, 1\}^n| = 2^{2n} \le (1/\varepsilon)^{2c} = \mathrm{poly}(1/\varepsilon)$. Each agent queries $\mathcal{O}_f(x', y')$ on every pair $(x', y') \in \{0, 1\}^n \times \{0, 1\}^n$ in $2^{2n} = \mathrm{poly}(1/\varepsilon)$ queries, obtaining the exact function $f$, and then computes exact Bayesian posteriors $\mu_t$ directly from $(\mathcal{D}, f)$ with zero simulation error ($\eta = 0$). $\square$

---

## 5. Verification Receipts

All algebraic, measure-theoretic, and numerical components of the construction and proofs are independently verified in verify.py (self-contained Python 3, exit code `0`):

1. **Exact rational-arithmetic verification of the 2-step-delayed stopped martingale and binary lift (`[1]`):**
   - On `active-stopping-r3` ($r = 3$, $n = 6$, $N = 64$, $F = 8$, $\gamma = 1/8$, $b = 5$, $L = 3$), $48/64$ fiber pairs stay alive and $16/64$ actively trigger the 2-step-delayed stopping boundary $[1/4, 3/4]$. Every single row and column fiber average of the $64 \times 64$ binary matrix $f_\omega \in \{0, 1\}^{64 \times 64}$ matches $\mu_\omega(\alpha, \beta)$ identically in `fractions.Fraction`.
   - **Direct uncollapsed raw-state Bayes verification:** Running exact Bayes' rule directly on the full $64 \times 64 = 4096$ raw states $(x, y) \in \{0, 1\}^6 \times \{0, 1\}^6$ with exact triangular likelihoods verifies $\mu_t = V_{\min(t, 2r)}(\alpha, \beta)$ at every round $t = 1, \dots, 2r+2$ on both alive and stopped trajectories.
   - On both `active-stopping-r3` and `specs-eps-half-r2` ($\varepsilon = 1/2$, $d = 6$, $\gamma = 1/64$, $b = 9$, $L = 6$, $r = 2$, $n = 8$), all three rounding modes (`floor`, `nearest`, `ceil`) verify exact Bayesian updates, zero disagreement for $t \ge 2r + 1$, strict sign separation at round $2r$ on $G_{\mathrm{alive}}$, and exact coupling probability $\Pr[f_\omega(X, Y) \neq f_{\omega'}(X, Y)] = 2\gamma \cdot \Pr[G_{\mathrm{alive}}]$ ($3/16 \le 1/4$ and $1/32 \le 1/32$).
2. **Exact parameter checks (`[2]`):** Verified existence of valid $(b, L)$ and strict separation $L \cdot 2^{-b} \le \varepsilon/40 < \gamma \le \varepsilon/20$ across $\varepsilon \in \{1/2, 1/5, 1/10, 1/20, 1/100, 3/1000, 1/1000\}$ and multiple $b$.
3. **Exact DP verification of the exponential-martingale maximal inequality (`[3]`):** Exact dynamic-programming exit probabilities of simple symmetric random walks for $d \in \{5, 6, 7\}$ and $m \in \{4, 10, 20, 40, 80\}$ all satisfy $\Pr[\neg G_{\mathrm{alive}}] \le 2 \exp(-a^2/(2m))$.
4. **Concrete quantitative lower bounds (`[4]`):** Verified concrete query lower bounds from Theorems 1 and 2:

   | $\varepsilon$ | $\delta$ | $\eta$ | $T = \lceil 2/(\delta\varepsilon^2)\rceil$ | $d$ | $r_{\max}$ | $n_{\min} = r_{\max} + d$ | $\log_2 Q_{\mathrm{lb}}$ (exact margin) | $\log_2 Q_{\mathrm{cf}}$ (Thm 1) | $\log_2 \overline{Q}_{\mathrm{lb}}$ (Thm 2) |
   | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
   | $0.200$ | $0.50$ | $0.25$ | $100$ | $7$ | $50$ | $57$ | $45.35$ | $44.42$ | $40.42$ |
   | $0.100$ | $0.50$ | $0.25$ | $400$ | $8$ | $200$ | $208$ | $195.38$ | $194.42$ | $190.42$ |
   | $0.100$ | $0.10$ | $0.40$ | $2000$ | $8$ | $1000$ | $1008$ | $994.01$ | $993.09$ | $956.77$ |
   | $0.050$ | $0.10$ | $0.45$ | $8000$ | $9$ | $3939$ | $3948$ | $3932.01$ | $3931.09$ | $3353.77$ |
   | $0.010$ | $0.10$ | $0.49$ | $200000$ | $11$ | $45780$ | $45791$ | $45770.66$ | $45769.77$ | $40800.13$ |

5. **Adaptive bijection-symmetry sanity check (`[5]`):** Monte Carlo test ($20{,}000$ trials, $n = 6, r = 4, Q = 5$) yields empirical hit rate $0.4528 \le 0.5932$ (the Lemma 6 bound).

---

## 6. Honest Scope & Related Open Directions

FE-194 as specified in `specs/194.md` is **completely and unconditionally resolved in the negative**: no black-box simulator achieves $\mathrm{poly}(1/\varepsilon, 1/\delta)$ oracle queries uniformly in $n$ (nor even $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$) for simulating Aaronson's bounded-length Bayesian agreement conversation to within any fixed constant total variation error $\eta < 1/2$.

We explicitly distinguish three related questions that lie *outside* FE-194's scope and remain open:

1. **Tightening the exponent in $1/\varepsilon$ and $1/\delta$.** Our lower bound is $2^{\Omega(1/\varepsilon^2)}$ (uniformly for all $\delta \in (0, 1]$), whereas Aaronson's (2005) §4 simulation upper bound is exponential in a higher polynomial of $1/\varepsilon$ (specifically $\exp(\mathrm{poly}(1/\varepsilon, 1/\delta))$, reported in the paper as exponential in $1/\varepsilon^6$ for constant $\delta$). Determining the exact optimal exponent—in particular, whether the query complexity at *fixed* $\varepsilon$ as $\delta \to 0$ is polynomial in $1/\delta$ or superpolynomial in $1/\delta$—remains open. (Because Aaronson's martingale variance bound limits the expected number of $\Omega(\varepsilon)$ moves to $O(1/\varepsilon^2)$ independently of $\delta$, any superpolynomial-in-$1/\delta$ lower bound at fixed $\varepsilon$ and constant $\eta < 1/2$ would need a mechanism distinct from constant-probability $\Omega(\varepsilon)$ steps.)
2. **Alternative (non-§4) agreement protocols.** Our impossibility relies on the §4 statistical indistinguishability requirement against the alternating Bayesian conversation of length $T = \lceil 2/(\delta\varepsilon^2) \rceil$ (which forces the simulator to condition on deep, high-entropy Bayesian transcripts). Reaching $(\varepsilon, \delta)$-agreement without faithfully simulating the alternating Bayesian transcript (for instance, by relaxing the referee's indistinguishability requirement or using a different communication protocol) is a separate problem.
3. **Structured priors or white-box circuits.** Our lower bound applies to black-box value evaluation $\mathcal{O}_f$ (even when $\mathcal{D}$ is uniform and known). Under structured function classes (e.g., low-degree polynomials, small circuits, or bounded VC-dimension/Fourier sparsity) or stronger oracles (such as conditional sampling from the posterior given arbitrary transcripts), polynomial-query simulation may still be achievable.
