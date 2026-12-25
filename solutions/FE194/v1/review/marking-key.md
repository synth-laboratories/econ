# FE194 · Marking Key (12 points total)

Grading rubric for a blind reader answering [exercise.md](../exercise.md) from [one-pager.md](../one-pager.md) alone (without access to `research.md` or [Solution.lean](../lean/Solution.lean)). Award **2**, **1**, or **0** points per question (12 points maximum).

---

## Question 1 — Model, Unconditional Disproof, Simulator Strength, and Sharp Threshold (2 pts)

**Required elements:**
- **Model:** State space $\Omega = \{0, 1\}^n \times \{0, 1\}^n$, common prior $\mathcal{D}$, $[0, 1]$-valued function $f$, black-box access only to value evaluation $\mathcal{O}_f(x', y')$ and conditional sampling $\mathcal{O}_{Y|X}(x')$, $\mathcal{O}_{X|Y}(y')$. Ideal §4 alternating Bayesian conversation runs for $T = \lceil 2/(\delta\varepsilon^2) \rceil$ messages: odd rounds Alice, even rounds Bob compute exact posterior mean $\mu_t$, round to mesh $2^{-b}$ ($b \ge \log_2(200/\varepsilon)$), and add $J_t \cdot 2^{-b}$ with independent triangular noise $\Pr[J_t = j] = (L - |j|)/L^2$ ($|j| \le L$, $L \cdot 2^{-b} \in [\varepsilon/50, \varepsilon/40]$), achieving agreement within $\varepsilon$ w.p. $\ge 1 - \delta$. Referee requires $d_{\mathrm{TV}}((X, Y, \widetilde{M}_{1:T}), (X, Y, M_{1:T})) \le \eta < 1/2$.
- **Exact negative resolution:** Unconditional disproof ruling out both $\mathrm{poly}(1/\varepsilon, 1/\delta)$ (uniformly in $n$) and $\mathrm{poly}(n, 1/\varepsilon, 1/\delta)$:
  - *Worst-case (Theorems 1 & 2(1)):* For $\varepsilon \le \frac{10}{3}(1 - 2\eta)$, $d = \lceil \log_2(20/\varepsilon) \rceil$, $r_{\max} = \min(\lfloor (1/2 - 2\gamma)^2 / (4\gamma^2 \ln(6/(1 - 2\eta))) \rfloor, \lfloor T/2 \rfloor) \ge \min(\frac{16}{\ln(6/(1-2\eta))}, \frac{1}{\delta})\frac{1}{\varepsilon^2} - 1$, $Q \ge \frac{1 - 2\eta}{24} \cdot 2^{r_{\max}}$ for $n \ge r_{\max} + d$, and $Q \ge \frac{1 - 2\eta}{24} \cdot 2^r$ for any $n \ge d + 1$ and $1 \le r \le \min(n - d, r_{\max})$ (even for the first $2r$ messages).
  - *Expected / Las Vegas (Theorem 2(2)):* For $\varepsilon \le \frac{5}{3}(1 - 2\eta)$, $\eta' = \eta + \frac{1 - 2\eta}{4}$, $r' = \min(n - d, r_{\max}(\varepsilon, \delta, \eta'))$, $\overline{Q} \ge \frac{(1 - 2\eta)^2}{192} \cdot 2^{r'}$.
- **Why $\mathcal{D} = \mathrm{Unif}$ and centralized simulators strengthen the disproof:** Fixing $\mathcal{D} = \mathrm{Unif}$ makes conditional-sampling oracles equivalent to private coin flips (holding even with white-box knowledge of $\mathcal{D}$), and a centralized simulator given both $(X, Y)$ simultaneously strictly subsumes any two-party distributed protocol.
- **Sharpness of $n = \omega(\log(1/\varepsilon))$ (Proposition 3):** When $\mathcal{D}$ is known and $n \le c\log_2(1/\varepsilon)$, querying all $2^{2n} \le (1/\varepsilon)^{2c} = \mathrm{poly}(1/\varepsilon)$ state pairs recovers $f$ completely and enables exact simulation ($\eta = 0$).

**Scoring:**
- **2 pts:** Accurately states the full §4 model, both worst-case and Las Vegas lower bounds with exact scaling, why uniform prior + centralized simulator strengthens the disproof, and Proposition 3's sharpness argument.
- **1 pt:** Gets the model and unconditional disproof mostly right, but omits or blurs either the Las Vegas bound, the uniform-prior/centralized strengthening point, or Proposition 3.
- **0 pts:** Misstates the verdict, model, or asymptotic bounds.

---

## Question 2 — Lemma 1 (Strict Support Separation) and Lemma 2 (2-Step-Delayed Martingale & Binary Lift) (2 pts)

**Required elements:**
- **Lemma 1:** $d = \lceil \log_2(20/\varepsilon) \rceil$ satisfies $\log_2(20/\varepsilon) \le d < \log_2(20/\varepsilon) + 1 = \log_2(40/\varepsilon)$, giving $\frac{\varepsilon}{40} < \gamma = 2^{-d} \le \frac{\varepsilon}{20}$ strictly (and $\varepsilon < 1 \implies d \ge 5$, $\gamma < \frac{1}{20}$, $\frac{1}{2} = 2^{d-1}\gamma \in \gamma\mathbb{Z}$). Because $\Pr[J = \pm L] = 0$ and $\sum_{j=-(L-1)}^{L-1} (L - |j|) = L^2$, $|J| \le L - 1$ a.s. By the triangle inequality, $|\mathrm{round}_{2^{-b}}(\mu) + J \cdot 2^{-b} - \mu| \le 2^{-b} + (L - 1)2^{-b} = L \cdot 2^{-b} \le \frac{\varepsilon}{40} < \gamma$, so $\mu_+ = c + \gamma$ gives $M_+ > c$ and $\mu_- = c - \gamma$ gives $M_- < c$ almost surely (preserving separation under $[0, 1]$-clamping when $c \in [\gamma, 1 - \gamma]$).
- **Hard family & 2-step-delayed martingale:** $\Omega_{\mathrm{inst}}$ consists of $\omega = (\pi_A, \pi_B, \tau, s)$ with bijections $\pi_A(x) = (a(x), \phi(x))$, $\pi_B(y) = (b(y), \psi(y))$ onto $\{-1, +1\}^r \times \mathbb{Z}_F$ ($F = 2^{n-r}$, divisible by $2^d$), $\tau : \{-1, +1\}^{2r-2} \to \{-1, +1\}$, and $s : \{-1, +1\}^r \times \{-1, +1\}^r \to \mathbb{Z}_F$. Parity chain $W_1 = \alpha_1$, $W_{2j-1} = \alpha_j\beta_{j-1}$ ($2 \le j \le r$), $W_{2j} = \alpha_j\beta_j$ ($1 \le j \le r - 1$), $W_{2r} = \alpha_r\beta_r\tau(\alpha_{<r}, \beta_{<r})$; $V_0 = \frac{1}{2}$, $d_k = \gamma$ iff $V_s \in [2\gamma, 1 - 2\gamma]$ for all $0 \le s \le k - 2$ (else $0$), $\Delta_k = d_k W_k$, $V_k = V_{k-1} + \Delta_k$. Cyclic binary lift $f_\omega(x, y) = \mathbf{1}[(\phi(x) + \psi(y) + s(a(x), b(y))) \bmod F < K_\omega(a(x), b(y))]$ with $K_\omega = F \cdot V_{2r}$.
- **Lemma 2:** At the first exit $s^* \ge 1$ from $[2\gamma, 1 - 2\gamma]$, $V_{s^*-1} \in [2\gamma, 1 - 2\gamma] \implies V_{s^*} \in [\gamma, 1 - \gamma]$; one further step $d_{s^*+1} = \gamma$ yields $V_{s^*+1} \in [0, 1]$; then $d_k = 0$ for all $k \ge s^* + 2$, keeping $V_k \in [0, 1] \cap \gamma\mathbb{Z}$ for all $k$. Since $2^d \mid F$, $K_\omega \in \{0, \dots, F\}$ is an exact integer. Bijectivity of $\phi|_{A_\alpha}$ and $\psi|_{B_\beta}$ onto $\mathbb{Z}_F$ ensures that fixing $x \in A_\alpha$ and averaging over $y' \in B_\beta$ traverses $\mathbb{Z}_F$ once, yielding exact average $K_\omega/F = \mu_\omega(\alpha, \beta)$ (and symmetrically for column averages).

**Scoring:**
- **2 pts:** Proves both Lemma 1 (including $|J| \le L - 1$ a.s. and strict inequality $\varepsilon/40 < \gamma$) and Lemma 2 (exact definitions of $\Omega_{\mathrm{inst}}, W_k, d_k, V_k, f_\omega$, range proof $[0, 1] \cap \gamma\mathbb{Z}$, and cyclic fiber average bijection).
- **1 pt:** Gets one of the two lemmas cleanly, or omits a key step (such as $|J| \le L - 1$, why $V_{s^*+1} \in [0, 1]$ under the 2-step delay, or why $K_\omega$ is an exact integer).
- **0 pts:** Fails to derive strict separation and bounded fiber averages.

---

## Question 3 — Lemma 3 (Exact Ideal Bayesian Conversation on $f_\omega$) (2 pts)

**Required elements:**
- **(i) Zero-mean future increments (Eqs. (1) & (2)):** By the 2-step delay, $d_{2\ell - 1}$ depends only on $(\alpha_{<\ell}, \beta_{<\ell - 1})$ (independent of $\alpha_\ell, \beta_{\ell - 1}$) and $d_{2\ell}$ depends only on $(\alpha_{<\ell}, \beta_{<\ell})$ (independent of $\alpha_\ell, \beta_\ell$). Fixing $(\alpha', \beta'_{<j})$ and averaging over uniform $\beta'_{\ge j}$, every $\Delta_{2\ell}$ ($\ell \ge j$) carries fresh zero-mean $\beta'_\ell$ and every $\Delta_{2\ell - 1}$ ($\ell \ge j + 1$) carries fresh zero-mean $\beta'_{\ell - 1}$, giving $\mathbb{E}_{\beta'_{\ge j}}[\mu_\omega(\alpha', \beta')] = V_{2j-1}(\alpha', \beta')$ (Eq. (1)). Symmetrically, fixing $(\beta', \alpha'_{\le j})$ and averaging over uniform $\alpha'_{>j}$, every $\Delta_{2\ell - 1}, \Delta_{2\ell}$ ($\ell \ge j + 1$) carries fresh zero-mean $\alpha'_\ell$, giving $\mathbb{E}_{\alpha'_{>j}}[\mu_\omega(\alpha', \beta')] = V_{2j}(\alpha', \beta')$ (Eq. (2)).
- **(ii) Round-by-round induction on $t = 0, \dots, 2r$:** With $k^* = \min(s^* + 1, 2r)$ and $p_t = \min(t, k^*)$, $h_t$ uniquely determines $(\alpha_{\le \lceil p_t/2 \rceil}, \beta_{\le \lfloor p_t/2 \rfloor})$, $V_0, \dots, V_{p_t}$, and whether $t \ge k^*$, and leaves the posterior exact uniform on $\mathcal{R}_t(h_t)$:
  - *Active Case A ($t - 1 < k^*$):* $d_t = \gamma$; by Lemma 2 and Eq. (1) (odd $t$) or Eq. (2) (even $t$), the speaker's posterior mean is $V_{t-1} + \gamma W_t$, depending solely on the next private bit ($\alpha'_j$ or $\beta'_j$). Lemma 1 strictly separates $m_t > V_{t-1}$ from $m_t < V_{t-1}$, revealing that bit while giving identical likelihood to every state in $\mathcal{R}_t(h_t)$, preserving uniformity.
  - *Stopped Case B ($t - 1 \ge k^*$):* $d_k = 0$ for all $k > k^*$, so $\mu_\omega \equiv V_{k^*}$ is constant on $\mathcal{R}_{t-1}(h_{t-1})$, $\mu_t \equiv V_{k^*}$, and the message distribution is independent of $(X', Y')$ on $\mathcal{R}_{t-1}(h_{t-1})$, leaving the uniform posterior unchanged.
- **(iii) Agreement & $G_{\mathrm{alive}}$ sign recovery:** Immediately after message $2r$ and in every round $t \ge 2r$, $\mu_\omega$ is constant on $\mathcal{R}_{2r}(h_{2r})$, so both Alice's and Bob's exact posterior means equal $\mu_\omega(\alpha, \beta)$ identically (zero disagreement w.p. $1 \ge 1 - \delta$). On $G_{\mathrm{alive}}$, $k^* = 2r$, $\mu_{2r} = V_{2r-1} + \gamma \alpha_r\beta_r\tau(u^*)$, and Lemma 1 gives $\mathrm{sign}(M_{2r} - V_{2r-1}(\alpha, \beta)) = \alpha_r\beta_r\tau(u^*)$ almost surely.

**Scoring:**
- **2 pts:** Cleanly derives Eqs. (1)–(2) from 2-step-delay measurability, completes both Case A and Case B of the uniform-posterior induction, and deduces zero-disagreement agreement at $t \ge 2r$ plus a.s. sign recovery on $G_{\mathrm{alive}}$.
- **1 pt:** Gets the overall Bayes picture right, but blurs either the 2-step-delay measurability justification for Eqs. (1)–(2), Case B (stopped invariance), or why uniformity on $\mathcal{R}_t(h_t)$ is preserved.
- **0 pts:** Fails to prove the exact Bayesian evolution.

---

## Question 4 — Lemma 4 (Survival Probability) and Lemma 5 (Involution & One-Point Coupling) (2 pts)

**Required elements:**
- **Lemma 4:** For $r = 1$, $\Pr[G_{\mathrm{alive}}] = 1$. For $r \ge 2$ ($m = 2r - 2$, $a = (1/2 - 2\gamma)/\gamma$), $(\alpha_{<r}, \beta_{<r}) \mapsto (W_1, \dots, W_m)$ is a bijection on $\{-1, +1\}^m$ (sequentially inverted by $\alpha_1 = W_1, \beta_1 = W_1 W_2, \dots$), so $(W_1, \dots, W_m)$ are i.i.d. uniform on $\{-1, +1\}$, and $\neg G_{\mathrm{alive}} = \{\max_{1 \le k \le m} |S_k| > a\}$. The nonnegative martingale $Y_k = \exp(\theta S_k - k\ln\cosh\theta)$ ($Y_0 = 1$), optional stopping at $\sigma = \min(\{1 \le k \le m : S_k \ge a\} \cup \{m\})$, $\ln\cosh\theta \le \theta^2/2$, and Markov's inequality at $\theta = a/m$ give $\Pr[\max S_k \ge a] \le \exp(-a^2/(2m))$; symmetry and union bound yield $\Pr[\neg G_{\mathrm{alive}}] \le 2\exp(-a^2/(2m))$. Since $m = 2r - 2 < 2r$, $r \le \frac{a^2}{4\ln(6/(1-2\eta))}$ gives $\Pr[\neg G_{\mathrm{alive}}] \le \frac{1 - 2\eta}{3}$.
- **Lemma 5:** $\omega' = \mathrm{Flip}(\omega; x, y) = (\pi_A, \pi_B, \tau', s)$ negates $\tau$ only at $u^* = (a_{<r}(x), b_{<r}(y))$; $G^*(\omega, x, y) = \{x' : a_{<r}(x') = a_{<r}(x)\} \times \{y' : b_{<r}(y') = b_{<r}(y)\}$.
  1. Involution: `Flip` fixes $(\pi_A, \pi_B, s, x, y)$ (hence $u^*$) and negates $\tau(u^*)$ twice, so it is a measure-preserving involution under uniform $(\omega, X, Y)$.
  2. Agreement outside $G^*$: $(x', y') \notin G^* \implies (a_{<r}(x'), b_{<r}(y')) \neq u^* \implies \tau' = \tau$ at that prefix $\implies K_\omega = K_{\omega'} \implies f_\omega(x', y') = f_{\omega'}(x', y')$.
  3. One-point disagreement: conditioned on $(\pi_A, \pi_B, \tau, X, Y)$, on $\neg G_{\mathrm{alive}}$ we have $d_{2r} = 0$ so $f_\omega(X, Y) = f_{\omega'}(X, Y)$; on $G_{\mathrm{alive}}$, $|K_\omega - K_{\omega'}| = 2\gamma F$, and the independent uniform shift $s(a(X), b(Y)) \in \mathbb{Z}_F$ makes $(\phi(X) + \psi(Y) + s) \bmod F$ uniform on $\mathbb{Z}_F$, giving disagreement probability $2\gamma F / F = 2\gamma$; averaging yields $2\gamma \Pr[G_{\mathrm{alive}}] \le 2\gamma$.

**Scoring:**
- **2 pts:** Cleanly proves both Lemma 4 (bijection to i.i.d. Rademachers, exponential martingale + optional stopping + $\theta = a/m$, $m < 2r$ threshold) and all three claims of Lemma 5 (involution, agreement outside $G^*$, and uniform-shift one-point disagreement $2\gamma \Pr[G_{\mathrm{alive}}]$).
- **1 pt:** Gets one of the two lemmas completely and the other partially, or omits the bijection justifying i.i.d. $W_i$ or the uniform-shift mechanism in Lemma 5(3).
- **0 pts:** Fails to derive the exit bound and the `Flip` coupling properties.

---

## Question 5 — Lemma 6 (Adaptive Bijection Symmetry), Main Coupling Assembly, and Las Vegas Truncation (2 pts)

**Required elements:**
- **Lemma 6:** Pad halted branches with dummy repeated queries $(X, Y)$ (outside $G^* \setminus \{(X, Y)\}$) so all paths reach depth $Q$. Decompose $E_{\mathrm{hit}} \subseteq E_X \cup E_Y$ where $E_X = \{\exists t \le Q : x'_t \neq X \wedge a_{<r}(x'_t) = a_{<r}(X)\}$. Condition on $(X, Y, R, \pi_B, \tau, s)$, fixing a depth-$Q$ deterministic tree; at depth $t - 1$ node $v$, $W_{t-1}(v) = \{x, x'_1, \dots, x'_{t-1}\}$ ($|W_{t-1}(v)| \le Q$), and all oracle answers up to $t - 1$ depend on $\pi_A$ **solely through $\pi_A|_{W_{t-1}(v)}$**. Conditioned on $\{\text{path} = v, \pi_A|_{W_{t-1}(v)} = \rho\}$, $\pi_A$ is uniform on remaining bijections, so any fresh $x'_t(v) \notin W_{t-1}(v)$ hits the at most $2F - 1 = 2^{n-r+1} - 1$ remaining matching image elements (since $\rho(x)$ occupies one) out of $2^n - |W_{t-1}(v)| \ge 2^n - Q$. Summing over $(v, \rho)$, union-bounding over $t = 1, \dots, Q$, and adding symmetric $E_Y$ gives $\Pr[E_{\mathrm{hit}}] \le \frac{2Q(2^{n-r+1}-1)}{2^n - Q}$.
- **Theorems 1 & 2(1) assembly:** Handle $Q \ge 2^{n-1}$ trivially ($2^{n-1} \ge 16 \cdot 2^r > \frac{1-2\eta}{24} 2^r$); for $Q < 2^{n-1}$, $2^n - Q > 2^{n-1}$ gives $\Pr[E_{\mathrm{hit}}] \le 8Q \cdot 2^{-r}$. On the shared coupling $(\omega, X, Y, R)$, $\mathcal{E}_{\mathrm{ok}}$ holds w.p. $1$ ideally, so failure is $\le \eta$ on both $\omega$ and $\omega'$; simultaneous $G_{\mathrm{alive}} \wedge \mathcal{E}_{\mathrm{ok}}(\omega) \wedge \mathcal{E}_{\mathrm{ok}}(\omega')$ forces opposite signs of $\widetilde{M}_{2r} - V_{2r-1}$, giving $\Pr[\widetilde{M}^{(\omega)}_{1:2r} \neq \widetilde{M}^{(\omega')}_{1:2r}] \ge 1 - \Pr[\neg G_{\mathrm{alive}}] - 2\eta \ge \frac{2}{3}(1 - 2\eta)$. Conversely, $f_\omega(X, Y) = f_{\omega'}(X, Y)$ and $\neg E_{\mathrm{hit}}$ force identical query answers and identical transcripts, so $\Pr[\widetilde{M}^{(\omega)}_{1:2r} \neq \widetilde{M}^{(\omega')}_{1:2r}] \le 2\gamma + 8Q \cdot 2^{-r}$. Since $2\gamma \le \frac{\varepsilon}{10} \le \frac{1}{3}(1 - 2\eta)$, $8Q \cdot 2^{-r} \ge \frac{1}{3}(1 - 2\eta) \implies Q \ge \frac{1 - 2\eta}{24} \cdot 2^r$. From $\gamma < \frac{1}{20} \implies \frac{1}{2} - 2\gamma > \frac{2}{5}$, derive $r_{\max} \ge \min(\frac{16}{\ln(6/(1-2\eta))}, \frac{1}{\delta})\frac{1}{\varepsilon^2} - 1$.
- **Theorem 2(2) (Las Vegas truncation):** Truncating $\mathcal{C}$ at $Q_{\max} = \lfloor \frac{4}{1 - 2\eta}\overline{Q} \rfloor$ incurs TV error $\le \Pr[\#\text{queries} \ge Q_{\max} + 1] \le \frac{\overline{Q}}{Q_{\max} + 1} < \frac{1 - 2\eta}{4}$ by Markov's inequality, giving TV error $\le \eta' = \eta + \frac{1 - 2\eta}{4}$ with $1 - 2\eta' = \frac{1 - 2\eta}{2}$ and $\varepsilon \le \frac{5}{3}(1 - 2\eta) = \frac{10}{3}(1 - 2\eta')$. Applying Theorem 2(1) yields $\frac{4}{1 - 2\eta}\overline{Q} \ge Q_{\max} \ge \frac{1 - 2\eta}{48} \cdot 2^{r'} \implies \overline{Q} \ge \frac{(1 - 2\eta)^2}{192} \cdot 2^{r'}$.

**Scoring:**
- **2 pts:** Cleanly proves Lemma 6 (padding + $\pi_A|_{W_{t-1}(v)}$ invariance + exact counting), combines the coupling lower and upper bounds to derive $Q \ge \frac{1-2\eta}{24} 2^r$ and $r_{\max} = \Omega_\eta(1/\varepsilon^2)$, and derives Theorem 2(2) via Markov truncation.
- **1 pt:** Gets two of the three components cleanly, or omits a key step (such as why oracle answers depend only on $\pi_A|_{W_{t-1}(v)}$, the $2\gamma \le \frac{1}{3}(1-2\eta)$ budget split, or the exact Markov truncation parameters).
- **0 pts:** Fails to prove Lemma 6 and the final coupling derivation.

---

## Question 6 — Required Counterfactual: Replacing the $2$-Step Delay by a $1$-Step Delay (2 pts)

**Required elements (uniquely determined by [one-pager.md](../one-pager.md)):**
1. **What survives:**
   - **Lemma 1** survives verbatim (depends only on $\varepsilon, b, L, d, \gamma$).
   - **Lemma 2** survives verbatim—in fact with a tighter range $V'_k \in [\gamma, 1 - \gamma] \cap \gamma\mathbb{Z} \subset [0, 1]$ (at first exit $s^*$ from $[2\gamma, 1 - 2\gamma]$, $V'_{s^*} \in [\gamma, 1 - \gamma]$ and $d'_k = 0$ immediately for all $k \ge s^* + 1$), so $K'_\omega \in \{0, \dots, F\}$ is still an exact integer, $f'_\omega \in \{0, 1\}$, and cyclic fiber averages equal $\mu'_\omega(\alpha, \beta) = V'_{2r}(\alpha, \beta)$.
   - **Lemma 4** survives with $m' = 2r - 1$ replacing $m = 2r - 2$: $(\alpha_1, \dots, \alpha_r, \beta_1, \dots, \beta_{r-1}) \mapsto (W_1, \dots, W_{2r-1})$ is still a bijection on $\{-1, +1\}^{2r-1}$ (i.i.d. uniform $\pm 1$), and since $m' = 2r - 1 < 2r$ still holds, $\Pr[\neg G'_{\mathrm{alive}}] \le 2\exp(-a^2/(2(2r-1))) \le \frac{1 - 2\eta}{3}$ still holds for the identical $r_{\max}$.
   - **Lemma 5** survives verbatim: $G'_{\mathrm{alive}}$ now depends on $\alpha_r$ (via $V'_{2r-1}$) but still not on $\tau$ or $\beta_r$, so `Flip` is still a measure-preserving involution, $f'_\omega = f'_{\omega'}$ outside $G^*$, and $\Pr[f'_\omega(X, Y) \neq f'_{\omega'}(X, Y)] = 2\gamma \Pr[G'_{\mathrm{alive}}] \le 2\gamma$.
   - **Lemma 6** survives verbatim (depends only on $\pi_A, \pi_B$ and $G^*$).
2. **Parity asymmetry in Lemma 3 — Equation (1) (Alice) SURVIVES, Equation (2) (Bob) BREAKS:**
   - Because $d \ge 5$, $V'_0 / \gamma = 2^{d-1}$ is **even**, and both band endpoints $2$ and $2^d - 2$ are **even**. Prior to first exit, $V'_s / \gamma \equiv s \pmod 2$.
   - At any odd step $2\ell - 3$ inside $[2\gamma, 1 - 2\gamma]$, $V'_{2\ell - 3}/\gamma \in \{3, 5, \dots, 2^d - 3\}$, so stepping by $\pm 1$ to even step $2\ell - 2$ always lands in $\{2, 4, \dots, 2^d - 2\} \subseteq [2, 2^d - 2]$; thus the walk can **never** first exit at an even step!
   - Consequently, inspecting $V'_0, \dots, V'_{2\ell - 2}$ is equivalent to inspecting $V'_0, \dots, V'_{2\ell - 3}$: **$d'_{2\ell - 1}$ still depends only on $(\alpha_{<\ell}, \beta_{<\ell - 1})$** (independent of $\beta_{\ell - 1}$), and $d'_{2\ell}$ depends only on $(\alpha_{\le \ell}, \beta_{<\ell})$ (independent of $\beta_\ell$). Thus **Equation (1) (Alice's conditional expectation $\mathbb{E}_{\beta'_{\ge j}}[V'_{2r}(\alpha, \beta')] = V'_{2j-1}(\alpha, \beta)$) STILL HOLDS IDENTICALLY**.
   - By contrast, exits **do** occur at **odd** steps $2\ell - 1$ (from $1 - 2\gamma$ to $1 - \gamma$, or from $2\gamma$ to $\gamma$), making **$d'_{2\ell}$ depend on $\alpha_\ell$** (through $W_{2\ell - 1} = \alpha_\ell\beta_{\ell - 1}$) and **BREAKING Equation (2) (Bob's conditional expectation)**.
3. **Exact calculation at $V'_{2r-2} = 1 - 2\gamma$ and impact on Lemma 3:**
   - Given $\alpha_{<r}$ and $\beta$ (which fix $u^*$, $\tau(u^*)$, and $V'_0, \dots, V'_{2r-2}$ with $V'_{2r-2} = 1 - 2\gamma \in [2\gamma, 1 - 2\gamma]$), $d'_{2r-1} = \gamma$, so $\mathbb{E}_{\alpha_r}[\Delta'_{2r-1}] = \gamma \beta_{r-1} \mathbb{E}_{\alpha_r}[\alpha_r] = 0$.
   - For $\Delta'_{2r} = d'_{2r} \alpha_r \beta_r \tau(u^*)$: when $\alpha_r = \beta_{r-1}$ (prob. $1/2$), $V'_{2r-1} = 1 - \gamma \notin [2\gamma, 1 - 2\gamma] \implies d'_{2r} = 0 \implies \Delta'_{2r} = 0$; when $\alpha_r = -\beta_{r-1}$ (prob. $1/2$), $V'_{2r-1} = 1 - 3\gamma \in [2\gamma, 1 - 2\gamma] \implies d'_{2r} = \gamma \implies \Delta'_{2r} = -\gamma \beta_{r-1}\beta_r \tau(u^*)$.
   - Averaging over $\alpha_r \sim \mathrm{Unif}(\{-1, +1\})$ yields the exact nonzero bias:
     $$\mathbb{E}_{\alpha_r}\bigl[V'_{2r}(\alpha, \beta) \;\big|\; \alpha_{<r},\; \beta\bigr] \;=\; V'_{2r-2} - \frac{\gamma}{2}\,\beta_{r-1}\beta_r\,\tau(u^*) \;\neq\; V'_{2r-2}.$$
   - Thus Bob's round-$(2r-2)$ posterior mean no longer equals $V'_{2r-2}$ and no longer depends on $y'$ solely through $\beta_{r-1}$: it leaks the future coordinate $\beta_r$ (and $\tau(u^*)$), splitting $1 - 2\gamma$ into $1 - \frac{3}{2}\gamma$ and $1 - \frac{5}{2}\gamma$. This destroys the uniform product-fiber posterior invariant on $\mathcal{R}_{2r-2}(h_{2r-2})$ (different $\beta_r$ values induce different triangular message likelihoods) and shrinks the gap to $V'_{2r-3} = 1 - 3\gamma$ from $\gamma$ down to $\frac{\gamma}{2} \le \frac{\varepsilon}{40}$, breaking Lemma 1's strict noise separation ($L \cdot 2^{-b} \in [\frac{\varepsilon}{50}, \frac{\varepsilon}{40}]$).
4. **Conclusion about polynomial-query simulation:**
   - **Nothing** can be concluded about the existence or non-existence of a polynomial-query simulator for FE-194 from this modified $1$-step-delay proof attempt alone—the breakdown of Equation (2) merely demonstrates why the $2$-step delay is structurally necessary to decouple $d_k$ from both factors of $W_k$.

**Scoring:**
- **2 pts:** Accurately identifies that Lemmas 1, 2 (tighter $[\gamma, 1 - \gamma]$ range), 4 (with $m' = 2r - 1 < 2r$), 5, and 6 survive; proves via the even parity of $V'_0/\gamma = 2^{d-1}$ and $[2, 2^d - 2]$ that **Equation (1) (Alice) survives** while **Equation (2) (Bob) breaks**; computes the exact conditional expectation $V'_{2r-2} - \frac{\gamma}{2}\beta_{r-1}\beta_r\tau(u^*)$ at $V'_{2r-2} = 1 - 2\gamma$ and explains the breakdown of uniform posteriors and noise separation ($\frac{\gamma}{2} \le \frac{\varepsilon}{40}$); and concludes that nothing about simulator existence follows from this broken attempt alone.
- **1 pt:** Correctly identifies that Lemmas 1/2/4/5/6 survive and that $d'_{2\ell}$ couples to $\alpha_\ell$ breaking Equation (2) with the $-\frac{\gamma}{2}\beta_{r-1}\beta_r\tau(u^*)$ bias, but misses either the parity proof that Equation (1) survives, the noise-separation/uniform-posterior consequence, or the careful conclusion that nothing about simulator existence follows from the broken attempt alone.
- **0 pts:** Incorrectly claims Lemma 2, 4, 5, or 6 breaks, fails to compute the nonzero bias in Lemma 3, claims the proof still works, or claims the breakdown proves a polynomial-query simulator exists.

---

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [decision.md](decision.md) · [scope.md](scope.md) · [prior.md](prior.md)
