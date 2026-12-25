# FE210 · Marking Key (12 points total)

Grading rubric for a blind reader answering [exercise.md](../exercise.md) from [one-pager.md](../one-pager.md) alone (without access to `research.md` or [Solution.lean](../lean/Solution.lean)). Award **2**, **1**, or **0** points per question (12 points maximum).

---

## Question 1 — Model, Verdict, Balanced fPO Duality, Exact Replication, and $3v + 1$ Shift (2 pts)

**Required elements:**
- **Model, Definition 1, and Verdict:** $n$ agents, $m$ indivisible goods, additive $v_{i, g} \in \mathbb{Z}_{\ge 0}$, $\ell = \lfloor m / n \rfloor$, $u = \lceil m / n \rceil$, balancedness $\ell \le |A_i| \le u$, EF1 ($v_i(A_i) \ge v_i(A_j \setminus \{g^*\})$ for some $g^* \in A_j$), balanced fPO over $\mathcal{F}_{\mathrm{bal}}$, and $\mathrm{poly}(n, m, v_{\max})$ time. All five conditions of $\varepsilon$-HZ equilibrium (unit supply, unit demand, $\min_g p^{\mathrm{HZ}}_g = 0$, $p^{\mathrm{HZ}} \cdot \hat{x}_i \le 1 + \varepsilon$, and $u^0_i \cdot \hat{x}_i \ge u^0_i \cdot y - \varepsilon$ for all affordable $y \in \Delta(G)$). Conditional disproof verdict (Theorem 1: no $\mathrm{poly}(n, m, v_{\max})$ algorithm unless $\mathrm{PPAD} \subseteq \mathrm{P}$, contrasting with unconstrained BKV 2018 and the $n = 2$ strongly polynomial $O(m^2 \log m)$ positive boundary).
- **(i) Balanced fPO duality:** $\mathcal{U}$ is a compact polytope; $A$ is balanced fPO iff $\mathrm{cone}(\mathcal{U} - u^A) \cap \mathbb{R}_{\ge 0}^n = \{0\}$; Stiemke's theorem gives $w \in \mathbb{R}_{>0}^n$ such that $A$ maximizes $\sum_i w_i v_i(x_i)$ over $\mathcal{F}_{\mathrm{bal}}$. Transportation LP duals $(p_g, \beta_i \ge 0, \gamma_i \ge 0)$ with $\alpha_i = \beta_i - \gamma_i$ give $w_i v_{i, g} \le p_g + \alpha_i$ (equality on $g \in A_i$) and $\max_{|A_i| = \ell} \alpha_i \le \min_{|A_i| = u} \alpha_i$ when $\ell < u$. Converse shifts $(p_g, \alpha_i) \mapsto (p_g + \tau, \alpha_i - \tau)$ so $\alpha_i |x_i| \le \alpha_i |A_i|$ termwise, showing $A$ maximizes $\sum_i w_i v_i(x_i)$ for $w > 0$.
- **(ii) Theorem 2 (Exact Replication):** $|M_K| = K N'$ ($\ell = u = K$, $|A_k| = K$), $x_{k, t} = |A_k \cap C_t| / K$ satisfies $\sum_t x_{k, t} = 1$ and $\sum_k x_{k, t} = S_t$. Any type-level Pareto improvement $y \in \mathcal{P}(N', T, S)$ lifts via $\tilde{y}_{k, c} = y_{k, t} / S_t \in [0, 1]$ (valid since $y_{k, t} \le 1 \le S_t$) to $\mathcal{F}_{\mathrm{bal}}$ with $v_k(\tilde{y}_k) = K u_k(y_k)$, contradicting balanced fPO; hence a positive dual $(w, p, \alpha)$ exists. EF1 gives $v_k(A_k) \ge v_k(A_{k'}) - V$, dividing by $K$ gives $(V/K)$-EF.
- **(iii) Corollary 1 ($3v + 1$ shift):** When $n \mid m$ ($k = m / n$), $\tilde{v}_i(x_i) = 3 v_i(x_i) + k$ is a strictly increasing affine map preserving balanced fPO identically; EF1 for $\tilde{v}$ gives $3(v_i(A_i) - v_i(A_j \setminus \{g^*\})) \ge -1$, forcing $v_i(A_i) \ge v_i(A_j \setminus \{g^*\})$ by integrality.

**Scoring:**
- **2 pts:** Accurately states the model, Definition 1, and conditional disproof (with BKV/$n=2$ contrast), and proves balanced fPO duality (both directions), Theorem 2 (including $\tilde{y}_{k,c} \in [0, 1]$), and Corollary 1 cleanly.
- **1 pt:** Gets most components right, but omits or blurs one major proof (e.g., the converse of balanced fPO duality, why $\tilde{y}_{k,c} \le 1$, or the integrality step in Corollary 1).
- **0 pts:** Misstates the verdict/model or fails to prove replication and duality.

---

## Question 2 — Gold–Trash–Interpolation Construction & Lemma 1 (2 pts)

**Required elements:**
- **Construction $\mathcal{M}'$:** Trivial $U_0 = 0$ case solved by $(I_n, 0)$; for $U_0 \ge 1$ ($U = U_0 + 1 \ge 2$), $u_{i, g} = u^0_{i, g} + 1 \in \{1, \dots, U\}$ shifts $u_i(y)$ by $+1$ identically on $\Delta(G)$, preserving $\varepsilon$-HZ. Explicit integer parameters: $Q = 192 n^3 U E^2$, $L = 768 n Q U E^2$, $K = 5376 n Q U L E^2$, $M_{\mathrm{interp}} = (n - 1)(L - 1)$, $R_0 = M_{\mathrm{interp}}$, $R = Q R_0$, $R' = (Q + 2) R_0$, $S_{\mathrm{top}} = R_0 n$, $S_{\mathrm{bot}} = R_0 n + M_{\mathrm{interp}}$, $N' = R' n + M_{\mathrm{interp}}$ ($\eta = 1/Q \le 1/100$, $\delta = 2 U / K \le U / 100$). Good-types $T = G \cup \{g_{\mathrm{top}}, g_{\mathrm{bot}}\}$; $R'$ clones per $i \in [n]$; star of $(n - 1)(L - 1)$ interpolating agents $a_{i, \ell}$ with $u^{(i,\ell)}_g = (1 - \ell/L)u_{1, g} + (\ell/L)u_{i, g}$, gold $2 U$, trash $0$; scaled by $L$ into $\{0, \dots, 2 L U\}$; exact balance $N' = (Q + 2)R_0 n + M_{\mathrm{interp}} = Q R_0 n + R_0 n + (R_0 n + M_{\mathrm{interp}}) = \sum_t S_t$.
- **Polynomial-time LP recovery:** Feasibility of $w_k \ge 1$, $p_t + \alpha_k \ge w_k u_{k, t}$ (equality on $x_{k, t} > 0$) has $2 N' + n + 2$ variables, $O(N' n)$ constraints, and bounded integer coefficients, so any exact rational feasible dual $(w, p, \alpha)$ is found in $\mathrm{poly}(N', n, \log(L U))$ time.
- **Lemma 1 proof:** Shift by $p_{\mathrm{bot}}$ to set $p_{\mathrm{bot}} = 0$. Since $S_{\mathrm{bot}} \ge 1$, some $r$ has $x_{r, g_{\mathrm{bot}}} > 0 \implies \alpha_r = 0 \implies p_t \ge w_r u_{r, t} \ge 0$ for all $t$, and dual feasibility on $g_{\mathrm{bot}}$ gives $\alpha_k \ge 0$ for all $k$. Average gold share $S_{\mathrm{top}} / N' < 1/Q = \eta \le 1/100$ gives $j_0$ with $x_{j_0, g_{\mathrm{top}}} \le \eta$, so $u_{j_0}(x_{j_0}) \le U(1 + \eta)$; $\delta$-EF of $j_0$ toward any $k$ gives $2 U x_{k, g_{\mathrm{top}}} \le U(1 + \eta) + \delta \le \frac{102}{100} U \implies x_{k, g_{\mathrm{top}}} \le \frac{51}{100} \implies 1 - x_{k, g_{\mathrm{top}}} \ge \frac{49}{100} > 0$. Combining $u_k(g_{\mathrm{top}}) - u_k(x_k) \ge U(1 - x_{k, g_{\mathrm{top}}})$ with $p(x_k) \ge p_{\mathrm{top}} x_{k, g_{\mathrm{top}}}$ in $w_k(u_k(g_{\mathrm{top}}) - u_k(x_k)) \le p_{\mathrm{top}} - p(x_k)$ and dividing by $1 - x_{k, g_{\mathrm{top}}} > 0$ gives $0 < w_k U \le p_{\mathrm{top}}$, forcing $p_{\mathrm{top}} > 0$; rescaling by $1/p_{\mathrm{top}}$ gives $p_{\mathrm{top}} = 1$ and $W_{\max} \le 1 / U$.

**Scoring:**
- **2 pts:** Correctly specifies $\mathcal{M}'$, all parameters, exact balance, and polynomial-time LP recovery, and proves Lemma 1 completely including the $x_{k, g_{\mathrm{top}}} \le 51/100$ ceiling and division by $1 - x_{k, g_{\mathrm{top}}} > 0$.
- **1 pt:** Gets the construction and nonnegativity right, but omits or errs in the $x_{k, g_{\mathrm{top}}} \le 51/100$ bound, the $p(x_k) \ge p_{\mathrm{top}} x_{k, g_{\mathrm{top}}}$ step, or exact parameters/balance.
- **0 pts:** Fails to construct $\mathcal{M}'$ accurately or fails to prove $W_{\max} \le 1/U$.

---

## Question 3 — Lemma 2 (Spending Equalization via Star Interpolation) (2 pts)

**Required elements:**
- **(i) Approximate monotonicity:** On ray $a_0 = 1^{(1)}, a_1, \dots, a_L = i^{(r)}$ with $\phi(y) = u_i(y) - u_1(y) \in [-U, U]$, $u^{(\ell+1)} - u^{(\ell)} = \frac{1}{L}\phi$, and $\Delta_\ell = \phi(x_{a_{\ell+1}}) - \phi(x_{a_\ell})$, adding $\delta$-EF of $a_\ell$ toward $a_{\ell+1}$ and of $a_{\ell+1}$ toward $a_\ell$ gives $\frac{1}{L}\Delta_\ell \ge -2\delta \implies \Delta_\ell \ge -2 L \delta$.
- **(ii) Symmetric two-way step bounds:**
  - *Upward:* $p(x_{a_{\ell+1}}) - p(x_{a_\ell}) \le w_{a_{\ell+1}}(u^{(\ell+1)}(x_{a_{\ell+1}}) - u^{(\ell+1)}(x_{a_\ell})) = w_{a_{\ell+1}}(u^{(\ell)}(x_{a_{\ell+1}}) - u^{(\ell)}(x_{a_\ell}) + \frac{1}{L}\Delta_\ell) \le W_{\max}(\delta + \frac{1}{L}\Delta_\ell^+)$.
  - *Downward:* $p(x_{a_\ell}) - p(x_{a_{\ell+1}}) \le w_{a_\ell}(u^{(\ell)}(x_{a_\ell}) - u^{(\ell)}(x_{a_{\ell+1}})) = w_{a_\ell}(u^{(\ell+1)}(x_{a_\ell}) - u^{(\ell+1)}(x_{a_{\ell+1}}) + \frac{1}{L}\Delta_\ell) \le W_{\max}(\delta + \frac{1}{L}\Delta_\ell^+)$, explicitly noting that $u^{(\ell)} = u^{(\ell+1)} - \frac{1}{L}\phi$ produces $-\frac{1}{L}\phi(x_{a_\ell}) + \frac{1}{L}\phi(x_{a_{\ell+1}}) = +\frac{1}{L}\Delta_\ell$.
- **(iii) Telescoping & two-ray bound:** $\Delta_\ell^- \le 2 L \delta$ gives $\sum_{\ell=a}^{b-1} \Delta_\ell^+ = (\phi(x_{a_b}) - \phi(x_{a_a})) + \sum_{\ell=a}^{b-1} \Delta_\ell^- \le 2 U + 2 L^2 \delta$, so summing $|p(x_{a_{\ell+1}}) - p(x_{a_\ell})|$ gives $|p(x_{a_b}) - p(x_{a_a})| \le W_{\max}(\frac{2 U}{L} + 3 L \delta)$. Hub clones $1^{(r)}$ satisfy $|p(x_{1^{(r)}}) - p(x_{1^{(1)}})| \le W_{\max}\delta$. Triangle inequality across two rays through $1^{(1)}$ with $W_{\max} \le 1/U$ and $\delta = 2 U / K$ gives $|p(x_{k_1}) - p(x_{k_2})| \le \frac{4}{L} + \frac{12 L}{K} \le \Delta_p := \frac{6}{L} + \frac{42 L}{K}$, and averaging gives $|p(x_k) - B| \le \Delta_p$.

**Scoring:**
- **2 pts:** Cleanly derives $\Delta_\ell \ge -2 L \delta$, proves both upward and downward step bounds with the exact $+\frac{1}{L}\Delta_\ell$ sign, handles hub clones, and deduces $\frac{4}{L} + \frac{12 L}{K} \le \Delta_p$ and $|p(x_k) - B| \le \Delta_p$.
- **1 pt:** Gets the overall telescoping structure right, but makes a sign error or omission in the downward step, omits hub clones $1^{(r)}$, or drops a factor of $2$ in the two-ray bound.
- **0 pts:** Fails to derive the spending-oscillation bound.

---

## Question 4 — Lemma 3 and Doubly Stochastic Rank-1 Repair (2 pts)

**Required elements:**
- **Lemma 3:**
  1. $N' B = \sum_t S_t p_t \ge S_{\mathrm{top}} \cdot 1 = R_0 n$ and $N' = (Q + 2) R_0 n + R_0 \le (Q + 3) R_0 n \le 2 Q R_0 n \implies B \ge \frac{1}{2 Q} > 0$. Also $\frac{6}{L} \le \frac{1}{8 Q}$ and $\frac{42 L}{K} \le \frac{1}{8 Q} \implies \Delta_p \le \frac{1}{4 Q} \le \frac{B}{2}$.
  2. $R p_g \le N' B \le 2 Q R_0 n B = 2 R n B \implies \frac{p_g}{B} \le 2 n$ for all $g \in G$.
  3. $p(x_k) \ge B - \Delta_p \ge B / 2$, $\alpha_k \ge 0$, and $u_k(x_k) \le 1.51 U \le 2 U$ give $2 U w_k \ge w_k u_k(x_k) = p(x_k) + \alpha_k \ge B / 2 \implies \frac{w_k}{B} \ge \frac{1}{4 U}$.
- **Clone averaging & rank-1 repair:** $\bar{x}_{i, g} = \frac{1}{R'}\sum_r x_{i^{(r)}, g}$, $r_i = \sum_g \bar{x}_{i, g}$, $c_g = \sum_i \bar{x}_{i, g}$, $\gamma = \frac{2 n + 1}{Q}$. Deficits: $1 - r_i \le \frac{S_{\mathrm{top}} + S_{\mathrm{bot}}}{R'} = \frac{2 n + 1}{Q + 2} < \gamma$; interpolating agents take $\le R_0$ of $g$, so $c_g \le \frac{Q}{Q + 2} < 1$ and $0 < \frac{2}{Q+2} \le 1 - c_g \le \frac{3}{Q + 2} < \gamma$; gold loss $\le \frac{2 U S_{\mathrm{top}}}{R'} = \frac{2 U n}{Q + 2} < U \gamma$. With $D = \sum_i (1 - r_i) = \sum_g (1 - c_g) > 0$, $\hat{x}_{i, g} = \bar{x}_{i, g} + \frac{(1 - r_i)(1 - c_g)}{D} \ge \bar{x}_{i, g} \ge 0$ satisfies $\sum_g \hat{x}_{i, g} = 1$ and $\sum_i \hat{x}_{i, g} = 1$ (Conditions 1–2), $u_i(\hat{x}_i) \ge \frac{1}{R'}\sum_r u_i(x_{i^{(r)}}) - U \gamma$, and $\hat{p}(\hat{x}_i) \le 1 + \frac{\Delta_p}{B} + 2 n \gamma = 1 + \varepsilon'$, with $\varepsilon' \le 2 Q \Delta_p + 2 n \gamma \le \frac{1}{64 n U E^2} + \frac{1}{64 n U E^2} + \frac{1}{32 n U E^2} = \frac{1}{16 n U E^2} = \theta \varepsilon$.

**Scoring:**
- **2 pts:** Proves all three parts of Lemma 3 cleanly, derives the row/column deficits and gold loss, verifies exact doubly stochasticity of $\hat{x}$, and proves $\hat{p}(\hat{x}_i) \le 1 + \varepsilon'$ with $\varepsilon' \le \theta \varepsilon$.
- **1 pt:** Gets Lemma 3 and the repair formula right, but omits or slips on one of the quantitative bounds (e.g., why $D > 0$, the $2 n \gamma$ price-cap term, or $\varepsilon' \le \theta \varepsilon$).
- **0 pts:** Fails to establish Lemma 3 or the doubly stochastic repair bounds.

---

## Question 5 — Two-Case HZ Price Normalization & End-to-End Polynomial Bounds (2 pts)

**Required elements:**
- **Case A ($\hat{p}_{\min} \le 1 - \theta$):** $p^{\mathrm{HZ}}_g = \frac{\hat{p}_g - \hat{p}_{\min}}{1 - \hat{p}_{\min}} \ge 0$. Condition 3: $\min_g p^{\mathrm{HZ}}_g = 0$. Condition 4: $p^{\mathrm{HZ}}(\hat{x}_i) = \frac{\hat{p}(\hat{x}_i) - \hat{p}_{\min}}{1 - \hat{p}_{\min}} \le 1 + \frac{\varepsilon'}{1 - \hat{p}_{\min}} \le 1 + \frac{\varepsilon'}{\theta} \le 1 + \varepsilon$. Condition 5: $p^{\mathrm{HZ}}(y) \le 1 \iff \hat{p}(y) \le 1 \iff p(y) \le B$ on $\Delta(G)$; clone dual optimality gives $u_i(x_{i^{(r)}}) - u_i(y) \ge \frac{p(x_{i^{(r)}}) - p(y)}{w_{i^{(r)}}} \ge -\frac{\Delta_p / B}{w_{i^{(r)}} / B} \ge -4 U \frac{\Delta_p}{B}$; averaging and subtracting gold loss $U \gamma$ gives $u_i(\hat{x}_i) - u_i(y) \ge -4 U \frac{\Delta_p}{B} - U \gamma \ge -4 U \varepsilon' \ge -\frac{\varepsilon^2}{4 n} \ge -\varepsilon$.
- **Case B ($\hat{p}_{\min} > 1 - \theta$):** $p^{\mathrm{HZ}} \equiv 0$, so Conditions 3–4 hold identically. Using doubly stochasticity of $\hat{x}$, $\sum_{h \in G} \hat{p}_h = \sum_{i=1}^n \hat{p}(\hat{x}_i) \le n(1 + \varepsilon')$, so every $g \in G$ satisfies $\hat{p}_g \le n(1 + \varepsilon') - (n - 1)(1 - \theta) \le 1 + n\varepsilon' + n\theta$. Hence every $y \in \Delta(G)$ has $p(y) \le B(1 + n\varepsilon' + n\theta)$, giving $u_i(x_{i^{(r)}}) - u_i(y) \ge -4 U(\frac{\Delta_p}{B} + n\varepsilon' + n\theta)$ and $u_i(\hat{x}_i) - u_i(y) \ge -4 U(\frac{\Delta_p}{B} + n\varepsilon' + n\theta) - U \gamma \ge -(\frac{\varepsilon}{8} + \frac{\varepsilon}{4} + \frac{\varepsilon}{4} + \frac{\varepsilon}{8}) = -\frac{3}{4}\varepsilon > -\varepsilon$.
- **Polynomial bounds & PPAD-hardness:** Chaining Theorem 3 with Theorem 2 ($V = 2 L U$) yields $Q = O(n^3 U E^2)$, $L = O(n^4 U^2 E^4)$, $K = O(n^8 U^4 E^8)$, $R_0 = O(n^5 U^2 E^4)$, $R' = O(n^8 U^3 E^6)$, $N' = O(n^9 U^3 E^6)$, $m = K N' = O(n^{17} U^7 E^{14})$ ($N' \mid m$), and $v_{\max} = 2 L U = O(n^4 U^3 E^4)$. Because Chen, Chen, Peng, and Yannakakis (SODA 2022, Theorem 1) proved PPAD-hardness of inverse-polynomial $\varepsilon$-HZ on 4-valued utilities ($U = O(1)$ or $\mathrm{poly}(n)$, $E = \mathrm{poly}(n)$), any $\mathrm{poly}(n, m, v_{\max})$-time algorithm for FE-210 would solve $\varepsilon$-HZ in $\mathrm{poly}(n)$ time, implying $\mathrm{PPAD} \subseteq \mathrm{P}$.

**Scoring:**
- **2 pts:** Verifies all conditions in both Case A and Case B accurately, derives the exact polynomial exponents for $(N', m, v_{\max})$, and clearly states the PPAD-hardness conclusion via CCPY (SODA 2022).
- **1 pt:** Gets Case A and the polynomial bounds right, but omits or blurs Case B's $\hat{p}_g \le 1 + n\varepsilon' + n\theta$ doubly-stochastic bound or an exponent in $(N', m, v_{\max})$.
- **0 pts:** Fails to verify Case A/B or fails to complete the polynomial-size reduction.

---

## Question 6 — Required Counterfactual: Omitting the Star of Linearly Interpolating Agents (2 pts)

**Required elements (uniquely determined by [one-pager.md](../one-pager.md)):**
- **(a) What survives unchanged:**
  - Exact market balance $N' = n(Q + 2) = n Q + n + n = \sum_t S_t$.
  - **Theorem 2** (Exact Replication, with $V = 2 U$, $\delta = 2 U / K$) and **Corollary 1** ($3v + 1$ shift).
  - **Step 1 LP recovery and Lemma 1** verbatim: $S_{\mathrm{bot}} = n \ge 1$ gives $p_{\mathrm{bot}} = 0, p_t \ge 0, \alpha_k \ge 0$; average gold share is $S_{\mathrm{top}} / N' = \frac{1}{Q + 2} < \frac{1}{Q} = \eta \le \frac{1}{100}$, so $x_{k, g_{\mathrm{top}}} \le \frac{51}{100}$, $p_{\mathrm{top}} = 1$, and $W_{\max} \le \frac{1}{U}$ still hold verbatim.
  - **Same-type clone spending equalization:** For clones $i^{(r)}, i^{(r')}$ of the same original agent $i$, identical utilities + $\delta$-EF + dual optimality still give $|p(x_{i^{(r)}}) - p(x_{i^{(r')}})| \le W_{\max}\delta \le \frac{2}{K}$.
  - **Lemma 3(1) budget lower bound & Lemma 3(2) real-good price cap:** $N' B \ge S_{\mathrm{top}} = n \implies B \ge \frac{1}{Q + 2} \ge \frac{1}{2 Q}$, and $Q p_g \le N' B = n(Q + 2) B \le 2 Q n B \implies \frac{p_g}{B} \le 2 n$.
  - **Step 4's exact doubly stochastic repair $\hat{x}$:** $1 - r_i \le \frac{2 n}{Q + 2} < \gamma$, $1 - c_g = \frac{2}{Q + 2} < \gamma$, $D > 0$, gold loss $\le \frac{2 U n}{Q + 2} < U \gamma$, and $\hat{x}_{i, g} = \bar{x}_{i, g} + (1 - r_i)(1 - c_g)/D$ still satisfies Conditions 1–2 identically.
- **(b) Concrete $n = 2$, $u^0 = I_2$ ($U = 2$, $Q \ge 8$) breakdown:**
  - *Exact feasibility & $0$-EF:* Row sums $\frac{Q}{Q+2} + \frac{2}{Q+2} = 1$; column sums $(Q+2)\frac{Q}{Q+2} = Q$ for $g_1, g_2$ and $(Q+2)\frac{2}{Q+2} = 2$ for $g_{\mathrm{top}}, g_{\mathrm{bot}}$. Utilities: $u_1(x_{1^{(r)}}) = \frac{2 Q + 8}{Q + 2} > \frac{Q}{Q + 2} = u_1(x_{2^{(r)}})$ and $u_2(x_{2^{(r)}}) = \frac{2 Q}{Q + 2} \ge \frac{Q + 8}{Q + 2} = u_2(x_{1^{(r)}})$ for all $Q \ge 8$ (and identical clones get identical bundles), so $x$ is exact $0$-EF (hence $\delta$-EF).
  - *Valid Lemma 1-normalized dual for $w_{1^{(r)}} = \frac{1}{3}$ and any $w_{2^{(r)}} = w_2 \in (0, \frac{1}{4}]$:*
    $$p = \Bigl(\frac{1}{3},\; 2 w_2,\; 1,\; 0\Bigr), \qquad \alpha_{1^{(r)}} = \frac{1}{3}, \qquad \alpha_{2^{(r)}} = 0.$$
    Verification: Agent $1^{(r)}$ achieves equality on $g_1$ ($\frac{2}{3} = \frac{1}{3} + \frac{1}{3}$) and $g_{\mathrm{top}}$ ($\frac{4}{3} = 1 + \frac{1}{3}$), and strict feasibility on $g_2$ ($\frac{1}{3} < 2 w_2 + \frac{1}{3}$) and $g_{\mathrm{bot}}$ ($0 < \frac{1}{3}$). Agent $2^{(r)}$ achieves equality on $g_2$ ($2 w_2 = 2 w_2 + 0$) and $g_{\mathrm{bot}}$ ($0 = 0 + 0$), and feasibility on $g_1$ ($w_2 \le \frac{1}{4} < \frac{1}{3}$) and $g_{\mathrm{top}}$ ($4 w_2 \le 1$). Also $p_{\mathrm{bot}} = 0$, $p_{\mathrm{top}} = 1$, $p_t \ge 0$, $\alpha_k \ge 0$, and $W_{\max} = \frac{1}{3} \le \frac{1}{2} = \frac{1}{U}$.
  - *Exact failure formulas and $w_2 \to 0^+$ limits:*
    - $p(x_{1^{(r)}}) = \frac{Q + 6}{3(Q + 2)}$, $p(x_{2^{(r)}}) = \frac{2 w_2 Q}{Q + 2}$, and $B = \frac{Q + 6 + 6 w_2 Q}{6(Q + 2)}$.
    - **(i) Spending spread (Lemma 2 & Lemma 3(1)'s $\Delta_p \le B/2$ fail):**
      $$|p(x_{1^{(r)}}) - p(x_{2^{(r)}})| = \frac{Q + 6 - 6 w_2 Q}{3(Q + 2)} \;\xrightarrow{w_2 \to 0^+}\; \frac{Q + 6}{3(Q + 2)} > \frac{1}{3},$$
      and $|p(x_k) - B| = \frac{Q + 6 - 6 w_2 Q}{6(Q + 2)} \xrightarrow{w_2 \to 0^+} \frac{Q + 6}{6(Q + 2)} = B > \frac{B}{2}$ (failing cross-type spending equalization by an $\Omega(1)$ constant).
    - **(ii) Weight floor (Lemma 3(3) fails):**
      $$\frac{w_2}{B} = \frac{6(Q + 2) w_2}{Q + 6 + 6 w_2 Q} \;\xrightarrow{w_2 \to 0^+}\; 0 \;<\; \frac{1}{8} = \frac{1}{4 U}.$$
    - **(iii) Case A budget violation (Condition 4 fails):** $\hat{p}_{g_1} = \frac{2(Q+2)}{Q + 6 + 6 w_2 Q} \to \frac{2(Q+2)}{Q+6}$ and $\hat{p}_{g_2} = \frac{12(Q+2) w_2}{Q + 6 + 6 w_2 Q} \to 0 \le 1 - \theta$ (Case A), giving $p^{\mathrm{HZ}}_{g_2} = 0$ and $p^{\mathrm{HZ}}_{g_1} = \frac{\hat{p}_{g_1} - \hat{p}_{g_2}}{1 - \hat{p}_{g_2}} \to \frac{2(Q+2)}{Q+6}$. Since $1 - r_1 = 1 - r_2 = 1 - c_{g_1} = 1 - c_{g_2} = \frac{2}{Q+2}$ and $D = \frac{4}{Q+2}$, the rank-1 repair gives $\hat{x}_{1, g_1} = \frac{Q+1}{Q+2}$ and $\hat{x}_{1, g_2} = \frac{1}{Q+2}$, so
      $$p^{\mathrm{HZ}}(\hat{x}_1) \;\xrightarrow{w_2 \to 0^+}\; \frac{2(Q + 1)}{Q + 6} \;\xrightarrow{Q \to \infty}\; 2 \;>\; 1 + \varepsilon.$$
- **(c) Conclusion on FE-210 complexity:** **Nothing** can be concluded about the existence or non-existence of a pseudopolynomial-time algorithm for FE-210 from this broken no-interpolation reduction attempt alone—the failure only shows why the star of linearly interpolating agents is structurally necessary to force cross-type spending equalization (Lemma 2), the weight floor (Lemma 3(3)), and Step 4's approximate budget bound.

**Scoring:**
- **2 pts:** Accurately identifies all surviving components (including Lemma 1, same-type clone equalization, $B \ge \frac{1}{2Q}$, $p_g/B \le 2n$, and $\hat{x}$ repair), verifies feasibility and $0$-EF of $x$, constructs and checks the valid dual $p = (\frac{1}{3}, 2w_2, 1, 0), \alpha = (\frac{1}{3}, 0)$, computes the exact limits for $|p(x_{1^{(r)}}) - p(x_{2^{(r)}})| \to \frac{Q+6}{3(Q+2)}$, $|p(x_k) - B| \to B$, $w_2 / B \to 0$, and $p^{\mathrm{HZ}}(\hat{x}_1) \to \frac{2(Q+1)}{Q+6} \to 2$, and concludes that nothing about FE-210's tractability follows from this broken attempt alone.
- **1 pt:** Correctly identifies that Lemma 1 survives and Lemma 2 / Lemma 3(3) / Case A budget fail with the right dual structure, but makes minor arithmetic slips in the limits or omits part (a) details or the careful conclusion in part (c).
- **0 pts:** Claims Lemma 1 breaks, fails to exhibit a valid dual showing $\Omega(1)$ spending spread and $w_2/B \to 0$, claims the no-interpolation reduction still works, or claims the breakdown proves a pseudopolynomial-time algorithm exists.

---

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [decision.md](decision.md) · [scope.md](scope.md) · [prior.md](prior.md)
