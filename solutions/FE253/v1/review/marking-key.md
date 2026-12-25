# FE253 · Marking key (12 points total)

This rubric grades a blind reader's answers to [exercise.md](../exercise.md) based solely on [one-pager.md](../one-pager.md). Award 0, 0.5, 1, 1.5, or 2 points per question according to the itemized criteria below.

---

## Question 1 · Model, exact Gaussian reduction, and headline theorems (2 pts)

**Model answer:**
- **Primitives & voting mechanism (0.5 pt):** Citizens uniform on $[0, 1]^k$ ($\lambda_k$); Gaussian process $f(x)$ with constant mean $\mu$ and covariance $\tau(\|x - y\|_2)$; fixed $\mu$, status quo $v_0 > \mu$ ($\Delta := v_0 - \mu > 0$), and dimension-independent $\tau \in C^2([0, \infty))$ that is positive, weakly convex ($\tau'' \ge 0$), with $\tau(0) = 1$, $-\infty < \tau'(d) < 0$, $\lim_{d\to\infty}\tau(d) = 0$, valid covariance kernel on $[0, 1]^k$ for every $k \ge 1$, measurable integrable paths. Advocate pre-commits to reveal either $\bar{f} = \int_{[0, 1]^k} f(y)\,dy$ or $(x_0, f(x_0))$; citizen $x$ votes yes iff $\mathbb{E}[f(x) \mid \mathcal{E}] \ge v_0$; passes iff approving mass $\ge q \in (0, 1]$.
- **Exact passage formulas (0.75 pt):** Joint Gaussianity of $(f(x), \bar{f})$ gives $c_k(x) = \int_{[0, 1]^k} \tau(\|x - y\|_2)\,dy > 0$ and $\sigma_k^2 = \iint_{[0, 1]^{2k}} \tau(\|x - y\|_2)\,dx\,dy > 0$. Writing $Z = (\bar{f} - \mu)/\sigma_k \sim \mathcal{N}(0, 1)$, left-continuity of $F_{\mathrm{stat}}(t) = \lambda_k(\{c_k(x) \ge t\})$ gives passage iff $Z \ge \Delta \sigma_k / c_k^{(q)}$ (where $c_k^{(q)} = \sup\{t : F_{\mathrm{stat}}(t) \ge q\}$), yielding $P_k^{\mathrm{stat}}(q) = 1 - \Phi_{\mathcal{N}}(\Delta \sigma_k / c_k^{(q)})$. Writing $W = f(x_0) - \mu \sim \mathcal{N}(0, 1)$, continuity and strict monotonicity of $V_{x_0}(r) = \lambda_k(B_2(x_0, r) \cap [0, 1]^k)$ and strict decrease of $\tau > 0$ give passage iff $W \ge \Delta / \tau(r_k(x_0; q))$ (where $r_k(x_0; q) = \inf\{r \ge 0 : V_{x_0}(r) \ge q\}$), yielding $P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}(\Delta / \tau(r_k(x_0; q)))$.
- **Scale reduction & $(\mu, v_0)$-independence (0.25 pt):** Because $\Delta > 0$ and $s \mapsto 1 - \Phi_{\mathcal{N}}(\Delta / s)$ is strictly increasing on $(0, \infty)$, the comparison is independent of $(\mu, v_0)$ and reduces to $c_k^{(q)} / \sigma_k > \sup_{x_0 \in [0, 1]^k} \tau(r_k(x_0; q))$.
- **Headline theorems (0.5 pt):** `FE253.fe253_q_eq_one` proves strict dominance for $q = 1$ in **every** dimension $k \ge 1$ ($k_0 = 1$); `FE253.fe253_main` proves that for every admissible $(\mu, v_0, \tau)$ and every fixed $q \in (0, 1]$, there exists finite $k_0 = k_0(q, \tau) \ge 1$ such that $P_k^{\mathrm{stat}}(q) > \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q)$ for all $k \ge k_0$ (without unique-crossover or optimal-location assumptions).

**Partial-credit guidance:** Deduct 0.5 pt if the definitions of $c_k^{(q)}$ and $r_k(x_0; q)$ or the derivation of either normal tail probability are missing; deduct 0.25–0.5 pt if $k_0 = 1$ for $q = 1$ or the $(\mu, v_0)$-independence is omitted.

---

## Question 2 · Center optimality and Schoenberg representation (2 pts)

**Model answer:**
- **Center optimality — Lemma 2.1 (0.75 pt):** Replace coordinates of $x_0$ with $\frac{1}{2}$ one at a time. Fixing $i$ and $y_{-i} \in [0, 1]^{k-1}$ with $\rho^2 = r^2 - \sum_{j \neq i}(y_j - x_{0,j})^2 \ge 0$, the 1D slice $[0, 1] \cap [u - \rho, u + \rho]$ has length $L(u, \rho) \le \min(1, 2\rho) = L(\frac{1}{2}, \rho)$ (at $u = \frac{1}{2}$, length is $1$ if $\rho \ge \frac{1}{2}$ and $2\rho$ if $0 \le \rho < \frac{1}{2}$). Integrating over $y_{-i}$ by Fubini and iterating over $i = 1, \dots, k$ gives $\lambda_k(B_2(x_0, r) \cap [0, 1]^k) \le \lambda_k(B_2(\mathbf{m}_k, r) \cap [0, 1]^k)$ for all $r \ge 0$. Hence $r_k(x_0; q) \ge r_k(\mathbf{m}_k; q) =: r_k$, and strict decrease of $\tau$ implies $\sup_{x_0} P_k^{\mathrm{anec}}(x_0; q) = P_k^{\mathrm{anec}}(\mathbf{m}_k; q)$.
- **Isometric cube embedding (0.5 pt):** Given $y^{(1)}, \dots, y^{(m)} \in \mathbb{R}^d$, shift by $v$ and choose integer $R \ge 1$ so $z^{(j)} = y^{(j)} + v \in [0, R]^d$. Concatenating $R^2$ copies of $\frac{1}{R} z^{(j)} \in [0, 1]^d$ produces $x^{(j)} \in [0, 1]^{d R^2}$ with $\|x^{(i)} - x^{(j)}\|_2^2 = R^2 \|\frac{1}{R}(z^{(i)} - z^{(j)})\|_2^2 = \|y^{(i)} - y^{(j)}\|_2^2$. Validity on $[0, 1]^{d R^2}$ implies positive semidefiniteness of $\tau(\|\cdot\|_2)$ on every $\mathbb{R}^d$.
- **Schoenberg–Bernstein & $\nu(\{0\}) = 0$ (0.5 pt):** By Schoenberg (1938) and Bernstein (1928), $\tau(d) = \int_{[0, \infty)} e^{-s d^2}\,d\nu(s)$ for a unique finite nonnegative Borel measure $\nu$ on $[0, \infty)$. Evaluating at $d = 0$ gives $\nu([0, \infty)) = \tau(0) = 1$; since $0 \le e^{-s d^2} \le 1$ and $e^{-s d^2} \to \mathbf{1}_{\{0\}}(s)$ pointwise as $d \to \infty$, Dominated Convergence yields $\nu(\{0\}) = \lim_{d\to\infty}\tau(d) = 0$, so $\nu((0, \infty)) = 1$.
- **Spectral formulas (0.25 pt):** With $\psi_s(u) = \int_0^1 e^{-s(u - v)^2}\,dv$ and $M_s = \int_0^1 \psi_s(u)\,du$, Tonelli gives $c_k(x) = \int_{(0, \infty)} (\prod_{i=1}^k \psi_s(x_i))\,d\nu(s)$, $\sigma_k^2 = \int_{(0, \infty)} M_s^k\,d\nu(s)$, and $\tau(r_k) = \int_{(0, \infty)} e^{-s r_k^2}\,d\nu(s)$.

**Partial-credit guidance:** Deduct 0.5 pt if the explicit $R^2$-copy isometric embedding or the DCT justification of $\nu(\{0\}) = 0$ is missing, or if the 1D slice inequality $L(u, \rho) \le \min(1, 2\rho) = L(\frac{1}{2}, \rho)$ is omitted.

---

## Question 3 · Decreasing-Ratio Association Lemma and unanimous quota $q = 1$ (2 pts)

**Model answer:**
- **Decreasing-Ratio Association Lemma — Lemma 5.2 (0.75 pt):** For bounded measurable $f, g > 0$ with $g$ and $h := f/g$ nonincreasing:
  1. Because $g^2$ and $h$ are both nonincreasing, Chebyshev's association inequality (from $(g(S_1)^2 - g(S_2)^2)(h(S_1) - h(S_2)) \ge 0$) gives $\mathbb{E}[g^2]\,\mathbb{E}[h] \le \mathbb{E}[g^2 h] = \mathbb{E}[fg]$;
  2. Cauchy–Schwarz on $f = (g\sqrt{h})\cdot\sqrt{h}$ gives $(\mathbb{E}[f])^2 \le \mathbb{E}[g^2 h]\,\mathbb{E}[h] = \mathbb{E}[fg]\,\mathbb{E}[h]$;
  3. Multiplying (2) by $\mathbb{E}[g^2] > 0$, substituting (1), and taking square roots yields $\mathbb{E}[f]\,(\mathbb{E}[g^2])^{1/2} \le \mathbb{E}[fg]$.
- **Pointwise 1D bound $\sqrt{M_s}\,e^{-s/4} < \psi_s(0)$ (0.5 pt):** From $\psi_s(\frac{1}{2} \pm w) = e^{-s w^2}\phi_s(w)$ with $\phi_s(w) = \int_{-1/2}^{1/2} e^{-s t^2}\cosh(2 s w t)\,dt$ strictly increasing on $[0, \frac{1}{2}]$ and $\phi_s(\frac{1}{2}) = e^{s/4}\psi_s(0)$,
  $$M_s = 2\int_0^{1/2} e^{-s w^2}\phi_s(w)\,dw < \phi_s(\tfrac{1}{2}) \cdot 2\int_0^{1/2} e^{-s w^2}\,dw \le \phi_s(\tfrac{1}{2})^2$$
  (using $\cosh \ge 1$). Taking square roots and multiplying by $e^{-s/4}$ gives $\sqrt{M_s}\,e^{-s/4} < \phi_s(\frac{1}{2}) e^{-s/4} = \psi_s(0)$ for all $s > 0$.
- **Unanimous quota $q = 1$, all $k \ge 1$ — Theorem 4.2 (0.75 pt):** Since $\psi_s(x_i) \ge \psi_s(0)$ for all $x_i \in [0, 1]$, $c_k^{(1)} = \min_x c_k(x) = c_k(\mathbf{0}) = \int_{(0, \infty)} \psi_s(0)^k\,d\nu(s)$, while $r_k(\mathbf{m}_k; 1) = \frac{\sqrt{k}}{2}$ ($r_k^2 = \frac{k}{4}$). For $h_0(s) = -\frac{d}{ds}\log M_s = \frac{\mathbb{E}[D e^{-s D}]}{\mathbb{E}[e^{-s D}]}$, $h_0(0) = \frac{1}{6}$ and $h_0'(s) = -\operatorname{Var}_s(D) < 0$ imply $h_0(s) < \frac{1}{6}$ on $(0, \infty)$. Thus $f(s) = e^{-sk/4}$ and $g(s) = M_s^{k/2}$ satisfy $\frac{d}{ds}\log(f/g) = -\frac{k}{4} + \frac{k}{2} h_0(s) < -\frac{k}{6} < 0$, so both $g$ and $f/g$ are strictly decreasing on $(0, \infty)$. Applying Lemma 5.2 under $\nu$ gives
  $$\sigma_k \tau(r_k) \le \int_{(0, \infty)} (\sqrt{M_s}\,e^{-s/4})^k\,d\nu(s) < \int_{(0, \infty)} \psi_s(0)^k\,d\nu(s) = c_k^{(1)}.$$

**Partial-credit guidance:** Deduct 0.5 pt if the Cauchy–Schwarz + Chebyshev derivation of Lemma 5.2 is incomplete, or if the monotonicity verification $h_0(s) < \frac{1}{6}$ or the strict bound $M_s < \phi_s(\frac{1}{2})^2$ is omitted.

---

## Question 4 · Universal spectral bounds (U1)–(U5), empirical lower bound, and Chebyshev + Efron–Stein concentration (2 pts)

**Model answer:**
- **Universal spectral bounds (U1)–(U5) (0.75 pt):** With $\log\Phi(s) = 2\int_0^{1/2}\log\phi_s(w)\,dw = \frac{s}{12} + \int_0^1 \log\psi_s(u)\,du$, $c_1 = \frac{1}{3000}$, and $c_4 = \frac{7}{180 e}$:
  - (U1) $U_1(s) = \log\Phi(s) - \frac{1}{2}\log M_s = T_1(s) - G_1(s) \ge c_1 \min(s^2, s)$ (where $T_1(s) = \frac{s}{12} + \frac{1}{2}\log M_s$, $G_1(s) = \log M_s - \int_0^1\log\psi_s(u)\,du$), certified analytically across regimes (e.g., Lean's 4-piece certification: small-$s$ Taylor/variance on $(0, \frac{7}{5}]$, three mid-intervals $[\frac{7}{5}, \frac{33}{20}], [\frac{33}{20}, 2], [2, 3]$ via $\frac{3}{4}$-secant + alternating Taylor, and linear-growth tail on $[3, \infty)$);
  - (U2) $\frac{s}{12} + \log\Phi(s) > U_1(s) \ge c_1 \min(s^2, s)$;
  - (U3) $0 < \log\phi_s(\frac{1}{2}) - \log\phi_s(0) \le \frac{1}{4}\min(s^2, s)$;
  - (U4) $\frac{1}{6} - h_0(s) \ge c_4 \min(s, 1)$;
  - (U5) $-\frac{s}{12} \le \frac{1}{2}\log M_s \le -\frac{s}{12} + \frac{s^2}{60}$.
- **Simultaneous empirical lower bound on $c_k^{(q)}$ (0.5 pt):** On $B_k = \{x : \sup_{t \in [0, 1/2]} |G_k(t; x) - 2t| \le \varepsilon_k\}$ (with $\lambda_k(B_k^c) \le \delta_k \to 0$ via grid discretization + Chebyshev or Hoeffding), applying the exact FTC/IBP identity $\frac{1}{k}\sum_{i=1}^k g(w_i) - 2\int_0^{1/2} g = \int_0^{1/2} g'(t)(2t - G_k(t; x))\,dt$ to the increasing function $g(w) = \log\phi_s(w)$ gives $\frac{1}{k}\sum \log\phi_s(w_i) \ge \log\Phi_{\varepsilon_k}(s)$ simultaneously for all $s > 0$. Intersecting with $A_k = B_2(\mathbf{m}_k, \tilde{r}_k) \cap [0, 1]^k$ (where $\tilde{r}_k = r_k(\mathbf{m}_k; q + \delta_k)$) gives $\lambda_k(A_k \cap B_k) \ge q$, hence $c_k^{(q)} \ge \int_{(0, \infty)} F_k(s)\,d\nu(s)$ with $F_k(s) = e^{-s\tilde{r}_k^2}\Phi_{\varepsilon_k}(s)^k$.
- **Chebyshev & Efron–Stein Poincaré radius bounds (0.75 pt):**
  - *Chebyshev:* $\|X - \mathbf{m}_k\|_2^2$ has mean $\frac{k}{12}$ and variance $\frac{k}{180}$; setting $K_q = \max(\sqrt{\frac{1}{90 q}}, \sqrt{\frac{1}{90(1-q)}})$ gives $\mathbb{P}(|\|X - \mathbf{m}_k\|_2^2 - \frac{k}{12}| \ge K_q\sqrt{k}) \le \frac{1}{180 K_q^2} \le \frac{1}{2}\min(q, 1 - q)$, yielding $|r_k^2 - \frac{k}{12}| \le K_q\sqrt{k}$.
  - *Efron–Stein Poincaré:* For the clamped shell ramp $\varphi(x) = \min(1, \max(0, (\|x - \mathbf{m}_k\|_2^2 - r_k^2)/h))$ ($0$ on $A$, $1$ on $B$, varying on shell $E$ of mass $q_h - q$), variance over $A \cup B$ gives $\operatorname{Var}(\varphi) \ge \frac{1}{4} q(1 - q_h)$, while 1D slice oscillation $(t_2 - t_1)/h$ ($t_2 - t_1 \le \frac{1}{2}$) and Efron–Stein on $[0, 1]^k$ give $\operatorname{Var}(\varphi) \le \sum_i \mathbb{E}[\operatorname{Var}_i(\varphi)] \le \frac{k}{2 h^2}(q_h - q)$. Choosing $h = \sqrt{\frac{2 k \delta_k}{q(1 - q - \delta_k)}}$ forces $q_h \ge q + \delta_k$ by contradiction, proving $0 \le \tilde{r}_k^2 - r_k^2 \le \sqrt{\frac{2 k \delta_k}{q(1 - q - \delta_k)}} = o(\sqrt{k})$.

**Partial-credit guidance:** Deduct 0.5 pt if the FTC identity or Efron–Stein contradiction mechanism is omitted; deduct 0.25 pt for missing one of (U1)–(U5).

---

## Question 5 · Three-region spectral assembly and finite-$k$ non-monotonicity (2 pts)

**Model answer:**
- **Acyclic constant chain & three-region partition (0.5 pt):** Fix $c_0 = \frac{c_1}{2} = \frac{1}{6000}$; pick $M(q) \ge 1$ with $M > \frac{2 K_q}{c_4}$ and $e^{-c_0 M^2 / 8} \le \frac{1}{10}$; set $C(q) = \frac{(K_q+1)^2}{4 c_0}$ and $\kappa = \min(e^{-C(q)}, e^{-1 - K_q M - M^2/60})$; use $\lim_{\eta\downarrow 0}\nu((0, \eta]) = 0$ to choose $\eta(q, M, \nu) \in (0, 1]$ making $\frac{\sqrt{\nu((0, \eta])} e^{C(q)/2}}{2\sqrt{\kappa}} \le \frac{1}{10}$; then pick $k_0(q, M, \eta, \nu)$ so $s_k = M k^{-1/2} < \eta$, $\frac{\sqrt{\nu((0, s_k])}}{\kappa} \le \frac{1}{10}$, $\gamma_k \le \min(1, \frac{1}{M}, \frac{c_0 M}{8})$, and the $J_3$ and $I_1$ tail conditions hold. Partition $(0, \infty) = I_1 \cup J_2 \cup J_3$ with $I_1 = (0, s_k]$, $J_2 = (s_k, \eta]$, $J_3 = (\eta, \infty)$, $I_2 = J_2 \cup J_3$.
- **All five cross terms & closure (1.0 pt):**
  - (P4) On $I_2 = (M k^{-1/2}, \infty)$, (U4) gives $\frac{d}{ds}\log(e^{-s r_k^2}/M_s^{k/2}) \le K_q\sqrt{k} - \frac{c_4}{2} k\min(s, 1) < 0$ (via $M > \frac{2 K_q}{c_4}$ and $\sqrt{k} > \frac{2 K_q}{c_4}$), making $h(s) = e^{-s r_k^2}/M_s^{k/2}$ strictly decreasing on $I_2$.
  - Five bounds:
    1. $\sqrt{S_1} A_1 \le \frac{\sqrt{\nu(I_1)}}{\kappa} C_1 \le \frac{1}{10} C_1$ (Cauchy–Schwarz + (P2));
    2. $\sqrt{S_2} A_2 \le e^{-\frac{c_0}{2} M^2} C_2 \le \frac{1}{10} C_2$ (Lemma 5.2 on $\nu_2$ via (P4), plus (P3));
    3. $\sqrt{S_1} A_{J_2} \le \frac{\sqrt{\nu((0, \eta])} e^{C(q)/2}}{2\sqrt{\kappa}}(C_1 + C_{J_2}) \le \frac{1}{10}(C_1 + C_2)$ (Cauchy–Schwarz + (P1), (P2) + AM–GM);
    4. $\sqrt{S_1} A_{J_3} \le \frac{e^{-c_0 \eta^2 k/4}}{2\sqrt{\kappa}}(C_1 + C_{J_3}) \le \frac{1}{10}(C_1 + C_2)$ (Cauchy–Schwarz + (P1), (P2) + AM–GM);
    5. $\sqrt{S_2} A_1 \le \int_{I_1} M_{s_k}^{k/2} e^{-s r_k^2}\,d\nu \le e^{-\frac{c_0}{8} M^2} C_1 \le \frac{1}{10} C_1$ (using $S_2 \le M_{s_k}^k$ and splitting $I_1$ at $\frac{1}{2} s_k$ with (U5)).
  - Summing yields $\sigma_k \tau(r_k) \le \frac{4}{10} C_1 + \frac{3}{10} C_2 < C_1 + C_2 \le c_k^{(q)}$ (strict because $F_k > 0$ and $\nu((0, \infty)) = 1$).
- **Finite-$k$ necessity & non-monotone reversal (0.5 pt):** For $q < 1$ (e.g., $k = 1, q = 0.05$, $\tau(d) = e^{-\lambda d}$), the anecdote strictly beats the statistic, so $k_0 > 1$ is genuinely required. When $q < \frac{1}{2}$, $r_k^2 < \frac{k}{12}$, so $h(s)$ *increases* on $(0, s^*(k))$ with $s^*(k) \asymp k^{-1/2}$; a two-scale Gaussian mixture exploits this to make the statistic win at $k = 1{,}000$ and $5{,}000$, lose at $k = 10{,}000$, and permanently win for $k \ge 15{,}000$. Such reversals cannot occur infinitely often for a fixed $\nu$ because triggering one at scale $s \asymp k_n^{-1/2}$ requires non-vanishing $\nu$-mass near $k_n^{-1/2}$, contradicting $\lim_{\eta\downarrow 0}\nu((0, \eta]) = 0$.

**Partial-credit guidance:** Deduct 0.5 pt if two or more of the five cross-term bounds (especially Term 2's use of Lemma 5.2 or Term 5's $\frac{1}{2} s_k$ split) are omitted; deduct 0.5 pt if the non-monotone reversal mechanism and why it cannot repeat infinitely often are missing.

---

## Question 6 · Required counterfactual: dropping $\lim_{d \to \infty}\tau(d) = 0$ so $\nu(\{0\}) = c \in (0, 1]$ (2 pts)

**Model answer:**
- **(a) Surviving steps vs. exact point of breakdown (0.5 pt):**
  - *Survives verbatim:* Lemma 1.1 and Proposition 1.2 (exact passage probability formulas $P_k^{\mathrm{stat}}(q) = 1 - \Phi_{\mathcal{N}}(\Delta\sigma_k / c_k^{(q)})$ and $P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}(\Delta / \tau(r_k(x_0; q)))$, and reduction to $c_k^{(q)}/\sigma_k > \tau(r_k)$ since $\tau > 0$ is continuous and strictly decreasing for $c < 1$, and trivially valid for $\tau \equiv 1$); Lemma 2.1 (center optimality is purely geometric on $[0, 1]^k$); and Lemma 3.1's isometric embedding + Schoenberg–Bernstein representation on $[0, \infty)$—except now $\nu(\{0\}) = \lim_{d\to\infty}\tau(d) = c > 0$ instead of $0$, so $\nu = c\,\delta_0 + (1 - c)\tilde{\nu}$ with $\tilde{\nu}((0, \infty)) = 1$.
  - *Exact breakdown in the three-region proof:* Step 3's mass-vanishing condition near $0$ breaks: $\nu([0, \eta]) \ge \nu(\{0\}) = c > 0$ for every $\eta > 0$ (and $\nu([0, s_k]) \ge c > 0$ for all $k$), so one can no longer choose $\eta$ or $s_k = M k^{-1/2}$ to make the low-frequency mass arbitrarily small ($\frac{\sqrt{\nu([0, s_k])}}{\kappa} \le \frac{1}{10}$ and $\frac{\sqrt{\nu([0, \eta])} e^{C(q)/2}}{2\sqrt{\kappa}} \le \frac{1}{10}$ fail for Terms 1 and 3 if $0$ is kept inside $I_1$).
- **(b) Exact high-dimensional outcome for $c \in (0, 1)$ (1.0 pt):**
  - *Exact limits:* Using $\nu = c\,\delta_0 + (1 - c)\tilde{\nu}$ together with $\psi_0 \equiv 1$, $M_0 = 1$, $e^0 = 1$:
    $$c_k(x) = c + (1 - c)\int_{(0, \infty)} \left(\prod_{i=1}^k \psi_s(x_i)\right) d\tilde{\nu}(s), \qquad \sigma_k^2 = c + (1 - c)\int_{(0, \infty)} M_s^k\,d\tilde{\nu}(s), \qquad \tau(r_k) = c + (1 - c)\int_{(0, \infty)} e^{-s r_k^2}\,d\tilde{\nu}(s).$$
    For every $s > 0$: $0 < \psi_s(u) \le \psi_s(\frac{1}{2}) < 1$ implies $0 \le \prod_{i=1}^k \psi_s(x_i) \le \psi_s(\frac{1}{2})^k \to 0$ uniformly in $x \in [0, 1]^k$; $0 < M_s < 1$ implies $M_s^k \to 0$; and $r_k^2 \to \infty$ (via $|r_k^2 - \frac{k}{12}| \le K_q\sqrt{k}$ for $q \in (0, 1)$, and $r_k^2 = \frac{k}{4}$ for $q = 1$) implies $e^{-s r_k^2} \to 0$. By the Dominated Convergence Theorem, all three $(0, \infty)$-integrals vanish as $k \to \infty$ (uniformly in $x$ for $c_k(x)$), giving:
    $$\lim_{k \to \infty} c_k^{(q)} \;=\; c, \qquad \lim_{k \to \infty} \sigma_k \;=\; \sqrt{c}, \qquad \lim_{k \to \infty} \tau(r_k) \;=\; c.$$
  - *Strict dominance STILL HOLDS (and becomes strictly stronger!):* Comparing effective signal scales,
    $$\lim_{k \to \infty} \frac{c_k^{(q)}}{\sigma_k} \;=\; \frac{c}{\sqrt{c}} \;=\; \sqrt{c} \;>\; c \;=\; \lim_{k \to \infty} \tau(r_k) \qquad (\text{since } c \in (0, 1)).$$
    Therefore, for every $c \in (0, 1)$ and every fixed $q \in (0, 1]$, strict dominance $P_k^{\mathrm{stat}}(q) > \sup_{x_0} P_k^{\mathrm{anec}}(x_0; q)$ **still holds** for all sufficiently large $k$, with a strictly positive limiting passage-probability gap:
    $$\lim_{k \to \infty} P_k^{\mathrm{stat}}(q) \;=\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{\sqrt{c}}\right) \;>\; 1 - \Phi_{\mathcal{N}}\!\left(\frac{\Delta}{c}\right) \;=\; \lim_{k \to \infty} \sup_{x_0 \in [0, 1]^k} P_k^{\mathrm{anec}}(x_0; q).$$
  - *Economic intuition:* When $\tau(d) \to c \in (0, 1)$, $f(x)$ decomposes as a common shock of variance $c$ plus an independent spatial component of variance $1 - c$. As $k \to \infty$, the population statistic $\bar{f}$ averages out the spatial noise completely and cleanly isolates the common shock (signal scale $\sqrt{c}$), whereas a single anecdote $f(x_0)$ remains contaminated by idiosyncratic noise uncorrelated with typical citizens at distance $r_k \to \infty$, attenuating its regression slope to $c < \sqrt{c}$.
- **(c) Boundary $c = 1$ and why $c = 0$ is the hard regime (0.5 pt):**
  - *At $c = 1$ ($\tau \equiv 1$):* All citizens receive the exact same random outcome $f(x) \equiv Z \sim \mathcal{N}(\mu, 1)$, so $c_k^{(q)}/\sigma_k = 1 = \tau(r_k)$ and $P_k^{\mathrm{stat}}(q) = P_k^{\mathrm{anec}}(x_0; q) = 1 - \Phi_{\mathcal{N}}(\Delta)$ in every dimension $k$ (**strict dominance fails; exact tie**).
  - *Why $c = 0$ ($\lim_{d\to\infty}\tau(d) = 0$) is the hard case:* For $c \in (0, 1)$, the statistic wins automatically by a non-vanishing first-order limit gap $\sqrt{c} - c > 0$ using Dominated Convergence alone. By contrast, when $c = 0$, *both* effective signal scales vanish ($c_k^{(q)}/\sigma_k \to 0$ and $\tau(r_k) \to 0$, so both passage probabilities tend to $0$), forcing the proof to compare their **asymptotic decay rates** across all frequencies $s \in (0, \infty)$ via (U1)–(U5), Decreasing-Ratio Association, and the three-region decomposition.

**Partial-credit guidance:**
- Deduct 0.5–1.0 pt if the reader erroneously claims that dropping $\lim_{d\to\infty}\tau(d) = 0$ causes the theorem's conclusion to *fail* for $c \in (0, 1)$ (confusing breakdown of the three-region proof with falsity of the theorem).
- Deduct 0.5 pt if the exact limits $(c, \sqrt{c}, c)$ and $\sqrt{c} > c$ comparison are not derived rigorously via Dominated Convergence, or if the $c = 1$ exact tie and comparison with $c = 0$ are omitted.

---

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [Lean formalization](../lean/Solution.lean) · [decision.md](decision.md) · [scope.md](scope.md) · [prior.md](prior.md)
