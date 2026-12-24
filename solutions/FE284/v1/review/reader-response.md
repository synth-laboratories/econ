# Blind Reader Response — FE284

## 1. Problem definition, negative resolution, and consistency with PTASes

- **Inputs:** $N$ independent boxes, each specified by an explicitly listed finite-support distribution over nonnegative rational prizes $X_i$ and a rational inspection cost $c_i \ge 0$, all encoded in binary with total bit length $L$ (plus a rational accuracy parameter $\varepsilon \in (0, 1)$ for approximation schemes).
- **Feasible adaptive actions:** A non-anticipative adaptive policy proceeds in steps: at each history, it either (i) inspects an unopened box $i$ (paying $c_i$ to observe the realized value of $X_i$) or (ii) stops and selects at most one box—either an already opened box or a still-unopened box (or selects none, receiving $0$). The single-box selection bound holds on every realization. For an executable-policy FPTAS, the returned policy must be feasible and perform $\mathrm{poly}(L, 1/\varepsilon)$ online work per history.
- **Objective:** Maximize the expected net payoff over all feasible adaptive policies:
  $$\mathrm{OPT} = \max_{\pi} \mathbb{E}\!\left[\text{realized value of selected box (or } 0\text{)} - \sum \text{incurred inspection costs}\right].$$
- **Negative resolution of FE-284:** Exact optimization of PBNI is **strongly NP-hard**, ruling out an FPTAS (any $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm), resolving the open question of Fu, Li, and Liu (STOC 2023, §5, p. 14):
  - **Randomized executable-policy FPTAS:** No (deterministic or randomized) $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm can output a (possibly randomized) feasible executable policy with $\mathrm{poly}(L, 1/\varepsilon)$ online work per history attaining expected payoff $\ge (1-\varepsilon)\mathrm{OPT}$, unless **$\mathrm{NP} = \mathrm{RP}$** (which implies $\mathrm{NP} \subseteq \mathrm{BPP}$ and collapses the polynomial hierarchy to $\Sigma_2^p$).
  - **Deterministic-policy or value-approximation FPTAS:** No deterministic $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm can output either a deterministic feasible policy attaining $\ge (1-\varepsilon)\mathrm{OPT}$ or a rational estimate within $(1\pm\varepsilon)\mathrm{OPT}$, unless **$\mathrm{P} = \mathrm{NP}$**.
- **Consistency with existing PTAS algorithms:** The hard instances $\mathcal{I}(G, k)$ have a relative optimum gap between YES and NO instances that decays polynomially as $\varepsilon = \Theta(1/\mathrm{poly}(N))$ (specifically $1/\varepsilon = O(M^9 n^6) = O(n_0^{39})$). An FPTAS runs in $\mathrm{poly}(L, 1/\varepsilon) = \mathrm{poly}(n_0)$ time at this $\varepsilon$, which would decide CLIQUE in polynomial time. By contrast, existing PTASes (Fu–Li–Liu 2023; Beyhaghi–Cai 2023) run in $N^{\mathrm{poly}(1/\varepsilon)}$ or $2^{\mathrm{poly}(1/\varepsilon)}\mathrm{poly}(N)$ time, which becomes exponential in $N$ when $\varepsilon = \Theta(1/\mathrm{poly}(N))$. Hence strong NP-hardness (no FPTAS) is fully consistent with the existence of PTASes.

---

## 2. Evaluating two-phase policies and order invariance

Let $R_0 \subseteq [n]$ (with $S = |R_0|$) be the unopened vertex subset on the all-zeros path, let $A_{\mathrm{ord}} = (j_1, \dots, j_\ell)$ be any ordering of $[n] \setminus R_0$, and define $S_t := \{j_{t+1}, \dots, j_\ell\} \cup R_0 \cup \{b^*\}$ for $t = 0, \dots, \ell$ (so $S_0 = [n+1]$, $S_{t-1} = S_t \cup \{j_t\}$, and $S_\ell = R_0 \cup \{b^*\}$). The two-phase policy $\pi^*(A_{\mathrm{ord}})$ inspects $j_1, \dots, j_\ell$ while observing $0$, switches to Weitzman's obligatory rule upon seeing the first nonzero prize $X_{j_t} \ge m_1$, and stops to select $b^*$ unopened if all $\ell$ inspections return $0$.

1. **Role of Lemmas 1, 2, and 9 (switch to Weitzman on nonzero prizes):**
   - Lemma 1 gives the obligatory-inspection optimum $W(S, y) = \mathbb{E}[\max(y, M_S)]$ (where $M_S := \max_{i \in S}\kappa_i$, $\kappa_i := \min(X_i, \sigma_i)$), attained by inspecting in decreasing order of $\sigma_i$ while $\sigma_i > Y_{t-1}$.
   - Lemma 2 establishes $V(S, y) = \max(V(S, 0), W(S, y))$ by induction on $|S|$: once the best opened prize is large enough, optimal play switches permanently to Weitzman's rule.
   - Using Lemma 2 inductively, Lemma 9 proves $V(S, x) = W(S, x)$ for every nonempty $S \subseteq [n+1]$ and every $x \ge m_1$. Because every nonzero vertex prize satisfies $X_j \ge m_1$, switching to Weitzman's rule after any nonzero observation achieves the exact optimal continuation value $V(S_t, X_{j_t}) = W(S_t, X_{j_t})$.

2. **Base case via Abel summation ($t = \ell$):**
   Let $u_t$ be the continuation value of $\pi^*(A_{\mathrm{ord}})$ after $j_1, \dots, j_t$ all return $0$. At $t = \ell$, $\pi^*(A_{\mathrm{ord}})$ selects $b^*$ unopened, earning $u_\ell = \mu_{b^*}$. Since $\kappa_j \in \{0, m_1, \dots, m_{2M+1}, \sigma\}$ for $j \in R_0$ and $\kappa_{b^*} \in \{0, \sigma_{b^*}\}$ with $\sigma_{b^*} > m_1$, the function $z \mapsto W(R' \cup \{b^*\}, z) = \mathbb{E}[\max(z, M_{R'\cup\{b^*\}})]$ is affine on $[0, m_1]$ with slope $\Pr[M_{R'\cup\{b^*\}} = 0] = q F_{R'}(0)$ (where $F_{R'}(0) := \prod_{j \in R'} F_j(0) = d_0^{|R'|}$):
   $$W(R' \cup \{b^*\}, z) = W(R' \cup \{b^*\}, 0) + q F_{R'}(0) \cdot z \qquad \forall z \in [0, m_1].$$
   By Abel summation of $W(R_0 \cup \{b^*\}, z)$ over the unit-spaced thresholds $m_1, \dots, m_{2M+1}, \sigma$ and $\sigma_{b^*} = H - T$ (using $\sigma - T = A + \lambda$ and $q = 1 - q = \frac{1}{2}$), there is a unique terminal threshold $\theta_\ell = \theta_{\mathrm{term}}(R_0) \in (T - 1, T] \subset (0, m_1)$ such that
   $$u_\ell = \mu_{b^*} = W(R_0 \cup \{b^*\}, \theta_{\mathrm{term}}(R_0)), \qquad \theta_{\mathrm{term}}(R_0) = m_1 - \frac{\lambda}{d_0^S} + \Phi(R_0).$$

3. **Backward induction via Lemma 3 ($t = \ell, \dots, 1$):**
   Inductively assume $u_t = W(S_t, \theta_t)$ with $\theta_t \in (0, m_1) \subset [0, \sigma]$. At step $t$, inspecting $j_t$ yields continuation $u_t = W(S_t, \theta_t) = W(S_t, \max(\theta_t, 0))$ if $X_{j_t} = 0$, and Weitzman continuation $W(S_t, X_{j_t}) = W(S_t, \max(\theta_t, X_{j_t}))$ if $X_{j_t} \ge m_1 > \theta_t$. Applying Lemma 3 (with $S' = S_t$, $j = j_t$, $\theta = \theta_t \in [0, \sigma]$):
   $$u_{t-1} = -c_{j_t} + \mathbb{E}\big[W(S_t, \max(\theta_t, X_{j_t}))\big] = W(S_{t-1}, \theta_t) - \mathbb{E}\big[(\min(X_{j_t}, M_{S_t}) - \sigma)^+\big].$$
   Every vertex box $i \in S_t \setminus \{b^*\}$ has $\kappa_i \le \sigma$, while $b^*$ has $\kappa_{b^*} = \sigma_{b^*} = H - T > B > \sigma$ with probability $1 - q$ (and $0$ otherwise). For $j_t$, $X_{j_t} > \sigma$ only when $X_{j_t} = B$ (probability $p_B$). By independence,
   $$\mathbb{E}\big[(\min(X_{j_t}, M_{S_t}) - \sigma)^+\big] = (1 - q)\,p_B(B - \sigma) = (1 - q)c_{j_t}.$$
   Because $W(S_{t-1}, \cdot)$ is linear on $[0, m_1]$ with slope $q F_{S_{t-1}\setminus\{b^*\}}(0)$, absorbing $-(1-q)c_{j_t}$ into the threshold gives $u_{t-1} = W(S_{t-1}, \theta_t) - (1-q)c_{j_t} = W(S_{t-1}, \theta_{t-1})$, where $q = 1 - q = \frac{1}{2}$, $c_{j_t} = \lambda(1 - d_0)$, and $F_{S_{t-1}\setminus\{b^*\}}(0) = d_0 F_{S_t\setminus\{b^*\}}(0)$ give
   $$\theta_t - \theta_{t-1} = \frac{(1 - q)c_{j_t}}{q F_{S_{t-1}\setminus\{b^*\}}(0)} = \frac{\lambda(1 - d_0)}{F_{S_{t-1}\setminus\{b^*\}}(0)} = \lambda\!\left(\frac{1}{F_{S_{t-1}\setminus\{b^*\}}(0)} - \frac{1}{F_{S_t\setminus\{b^*\}}(0)}\right).$$
   All $\theta_t$ remain in $(3M + 3, T] \subset (0, m_1)$, so the induction completes at $t = 0$ with
   $$\mathrm{Val}(\pi^*(A_{\mathrm{ord}})) = u_0 = W([n+1], \theta_0(R_0)) = W([n+1], 0) + q D_{\mathrm{all}}\!\left(m_1 - \frac{\lambda}{D_{\mathrm{all}}} + \Phi(R_0)\right).$$

4. **Why the payoff is completely invariant to $A_{\mathrm{ord}}$:**
   First, the terminal threshold $\theta_\ell = \theta_{\mathrm{term}}(R_0)$ depends only on the remaining unopened set $R_0$. Second, every vertex box shares identical $F_j(0) = d_0$, $\sigma_j = \sigma < B < \sigma_{b^*}$, and $c_j = \lambda(1 - d_0)$, while $q = \frac{1}{2}$ cancels $(1-q)/q = 1$. Hence the step-$t$ decrements $\theta_t - \theta_{t-1} = \lambda\big(F_{S_{t-1}\setminus\{b^*\}}(0)^{-1} - F_{S_t\setminus\{b^*\}}(0)^{-1}\big)$ **telescope identically** over $t = 1, \dots, \ell$ to $\lambda\big(D_{\mathrm{all}}^{-1} - F_{R_0}(0)^{-1}\big)$, which depends only on $n$ and $|R_0|$ and is completely independent of the permutation $A_{\mathrm{ord}}$.

---

## 3. $d$-regularization of CLIQUE and parameterization of $\mathcal{I}(G, k)$

### Lemma 4: $d$-regularization without spurious $k$-cliques ($k \ge 3$)

Given an arbitrary CLIQUE instance $(G_0, k)$ on $n_0$ vertices:
- **Trivial cases** ($k \le 2$, $k > n_0$, $n_0 \le 3$, or $\Delta(G_0) < k - 1$): decided directly in $O(n_0^2)$ time and mapped to $(K_4, 3)$ on YES or $(C_4, 3)$ on NO.
- **Nontrivial regime** ($n_0 \ge 4$, $k \ge 3$, $\Delta := \Delta(G_0) \ge k - 1$): set $k' = k$. If $G_0$ is already regular, keep $G = G_0$. Otherwise, let $N_0 := \sum_v (\Delta - \deg_{G_0}(v))$ and $N := \max(N_0, \Delta) < n_0^2$, and construct $G$:
  1. Take two disjoint copies $V^{(L)}, V^{(R)}$ of $G_0$ and two auxiliary vertex sets $U_L, U_R$ of size $N$.
  2. Connect each $v \in V^{(L)}$ (resp. $V^{(R)}$) to $\Delta - \deg_{G_0}(v)$ distinct vertices among the first $N_0$ elements of $U_L$ (resp. $U_R$), so each of those $N_0$ auxiliary vertices gets degree $1$ into $V^{(L)}$ (resp. $V^{(R)}$).
  3. Add the $(\Delta - 1)$-regular bipartite circulant edges $\{u_i^L, u_{(i+t)\bmod N}^R\}$ for $1 \le t \le \Delta - 1$.
  4. Add the matching edges $\{u_i^L, u_i^R\}$ for $i \ge N_0$.

Every vertex in $V^{(L)}, V^{(R)}, U_L, U_R$ has exact degree $d = \Delta$ (with $n = |V| \le \max(4, 2n_0^2 + 2n_0)$, $n \ge 4$, $d \ge 1$, $M = nd/2 \ge 2$, and $k' \in [3, n]$), and $G$ is simple because $N \ge \Delta$ keeps the circulant offsets $1 \le t \le \Delta - 1$ distinct from $0 \pmod N$.
- **No spurious $k$-cliques for $k \ge 3$:** Any auxiliary vertex $u \in U_L$ has at most one neighbor in $V^{(L)}$ and its remaining neighbors in $U_R$; because $U_R$ is an independent set and there are no edges between $V^{(L)}$ and $U_R$, the neighborhood of $u$ is an **independent set** (symmetrically for $U_R$). Therefore, no auxiliary vertex belongs to any triangle ($K_3$), hence none can belong to any $k$-clique for $k \ge 3$. Since $V^{(L)}$ and $V^{(R)}$ have no edges between them, every $k$-clique in $G$ lies entirely inside $V^{(L)}$ or $V^{(R)}$ and projects directly to a $k$-clique in $G_0$ in $O(k)$ time.

### Lemma 5: Box parameterization, exact reservation values, and polynomial bounds

Enumerate $E = \{e_1, \dots, e_M\}$ and form $2M$ mirrored rows $e(r) := e_r$ ($1 \le r \le M$) and $e(r) := e_{2M + 1 - r}$ ($M + 1 \le r \le 2M$). Set $w_{j,r} := 2r + \mathbf{1}_{j \in e(r)}$, $w_{\mathrm{top}} := 4M + 2$, $y := 6M + 4$, $\lambda := y - w_{\mathrm{top}} = 2M + 2$, $D_\delta := (2M + 1)y^3 n^3$, $\delta := 1/D_\delta$, $A := \frac{L_{\mathrm{pos}} + \delta Q_{\mathrm{pos}}(k - \frac{1}{2})}{y + \delta y^2(k - \frac{1}{2})} \in (0, M)$, $m_1 := 4M + 6$, $m_r := m_1 + r - 1$ ($1 \le r \le 2M + 1$), $\sigma := 6M + 7 = m_{2M+1} + 1$, $B := 12M + 11$ (so $B - \sigma = y$), $H := 20M + 20$, $q := \frac{1}{2}$, and $T := m_1 - A - 1 \in (3M + 5, 4M + 5)$. Construct $N = n + 1$ boxes:
- **$n$ vertex boxes ($j \in [n]$):** Support $\{0, m_1, \dots, m_{2M+1}, B\}$ (size $2M + 3$), exact CDF $F_j(0) = d_0 := (1 + \delta y)^{-1}$, $F_j(m_r) = \frac{1 + \delta w_{j,r}}{1 + \delta y}$ ($1 \le r \le 2M$), $F_j(m_{2M+1}) = \frac{1 + \delta w_{\mathrm{top}}}{1 + \delta y}$, and $p_B := \Pr[X_j = B] = \frac{\delta\lambda}{1 + \delta y}$ (strictly increasing weights $0 < w_{j,1} < \dots < w_{j,2M} < w_{\mathrm{top}} < y$ give strictly positive probabilities summing to $1$). Inspection cost $c_j := p_B(B - \sigma) = \lambda(1 - d_0)$.
- **Backup box $b^*$:** Support $\{0, H\}$ with probabilities $(q, 1-q) = (\frac{1}{2}, \frac{1}{2})$, mean $\mu_{b^*} = 10M + 10$, and inspection cost $c_{b^*} := qT = \frac{1}{2}T$.

**(a) Exact Weitzman reservation values:**
- For each vertex box $j \in [n]$, $B$ is the unique support point exceeding $\sigma$ (since $m_{2M+1} = \sigma - 1 < \sigma < B$). Hence $\mathbb{E}[(X_j - \sigma)^+] = p_B(B - \sigma) = c_j$, so **$\sigma_j = \sigma$** exactly.
- For $b^*$, since $0 < H - T < H$ and $\Pr[X_{b^*} = H] = 1 - q = \frac{1}{2} = q$, we have $\mathbb{E}[(X_{b^*} - (H - T))^+] = (1 - q)T = \frac{1}{2}T = c_{b^*}$, so **$\sigma_{b^*} = H - T$** exactly. Moreover, $T < 4M + 5$ implies $\sigma_{b^*} = H - T > (20M + 20) - (4M + 5) = 16M + 15 > 12M + 11 = B > 6M + 7 = \sigma$.

**(b) Polynomial boundedness in $n_0$:**
- From Lemma 4, $n = O(n_0^2)$, $d \le \max(3, n_0) = O(n_0)$, and $M = nd/2 = O(n_0^3)$.
- Every prize is an integer $\le 20M + 20 = O(n_0^3)$; there are $N = n + 1 = O(n_0^2)$ boxes with $2M + 3 = O(n_0^3)$ support points per vertex box.
- Because $D_\delta = (2M + 1)y^3 n^3 = O(M^4 n^3)$ and $L_{\mathrm{pos}} = O(M^2)$, $Q_{\mathrm{pos}} = O(M^3)$, every probability and cost (including $A$ and $c_{b^*}$) has rational numerator and denominator bounded by $O(M^6 n^3) = \mathrm{poly}(n) = \mathrm{poly}(n_0)$ (strong NP-hardness).
- Total binary encoding length is $L(\mathcal{I}) = O(nM\log(nM)) = O(n_0^5\log n_0)$.
- With $\varepsilon := \frac{3\delta^2}{64(10M + 11)}$, we have $1/\varepsilon = O(M D_\delta^2) = O(M^9 n^6) = O(n_0^{39}) = \mathrm{poly}(n_0)$, so any $\mathrm{poly}(L, 1/\varepsilon)$-time FPTAS runs in $\mathrm{poly}(n_0)$ time on $(\mathcal{I}(G, k), \varepsilon)$.

---

## 4. Roles of each ingredient in Lemma 8's $\delta$-expansion of $\Phi(R_0)$

Expanding $\Phi(R_0) := -A(1 + \delta y)^S + \sum_{r=1}^{2M}\prod_{j \in R_0}(1 + \delta w_{j,r}) + (1 + \delta w_{\mathrm{top}})^S$ (with $S = |R_0|$) in powers of $\delta$:

- **(i) $d$-regularity (eliminating vertex dependence at $O(\delta)$, and aiding $O(\delta^2)$):**
  The $\delta^1$ coefficient is $-AyS + \sum_{j \in R_0}\!\left(\sum_{r=1}^{2M} w_{j,r} + w_{\mathrm{top}}\right)$. For each vertex $j$, since every edge incident to $j$ appears twice across the $2M$ mirrored rows,
  $$\sum_{r=1}^{2M} w_{j,r} + w_{\mathrm{top}} = 2\sum_{r=1}^{2M} r + 2\deg_G(j) + w_{\mathrm{top}} = 4M^2 + 6M + 2d + 2 = L_{\mathrm{pos}},$$
  which is **independent of $j$** because $\deg_G(j) = d$. Thus the $O(\delta)$ term depends solely on $S$: $\delta(L_{\mathrm{pos}} - Ay)S$. (Regularity is also needed in the $O(\delta^2)$ cross-term below so $\deg_G(i) = d$ is vertex-independent.)

- **(ii) The $2M$ mirrored edge rows (eliminating edge-index dependence at $O(\delta^2)$ and isolating $2\delta^2 e(R_0)$):**
  The $\delta^2$ coefficient is $-Ay^2\binom{S}{2} + \sum_{\{i,j\}\subseteq R_0}\!\left(\sum_{r=1}^{2M} w_{i,r}w_{j,r} + w_{\mathrm{top}}^2\right)$. For distinct $i \neq j$,
  $$\sum_{r=1}^{2M} w_{i,r}w_{j,r} + w_{\mathrm{top}}^2 = \underbrace{4\sum_{r=1}^{2M} r^2}_{C_1} + 2\sum_{r=1}^{2M} r(\mathbf{1}_{i\in e(r)} + \mathbf{1}_{j\in e(r)}) + \sum_{r=1}^{2M}\mathbf{1}_{i\in e(r)}\mathbf{1}_{j\in e(r)} + w_{\mathrm{top}}^2.$$
  Because each edge $e_t$ appears at the mirrored row pair $t$ and $2M + 1 - t$ (whose indices always sum to $2M + 1$), we have $\sum_{r=1}^{2M} r\,\mathbf{1}_{i\in e(r)} = (2M + 1)\deg_G(i) = d(2M + 1)$, **independent of both $i$ and the edge enumeration**. Hence the middle cross-term equals the constant $C_2 = 4d(2M+1)$, while $\sum_{r=1}^{2M}\mathbf{1}_{i\in e(r)}\mathbf{1}_{j\in e(r)} = 2\,\mathbf{1}_{\{i,j\}\in E}$ counts each induced edge twice. With $Q_{\mathrm{pos}} = C_1 + C_2 + w_{\mathrm{top}}^2$ and $\alpha_2 := Ay^2 - Q_{\mathrm{pos}}$, the entire $O(\delta^2)$ term simplifies cleanly to
  $$-\delta^2 \alpha_2 \binom{S}{2} + 2\delta^2 e(R_0).$$

- **(iii) Tuning parameter $A$ (completing the square at $S = k$ and penalizing $S \neq k$):**
  Choosing $A = \frac{L_{\mathrm{pos}} + \delta Q_{\mathrm{pos}}(k - \frac{1}{2})}{y + \delta y^2(k - \frac{1}{2})}$ forces $L_{\mathrm{pos}} - Ay = \delta(Ay^2 - Q_{\mathrm{pos}})(k - \frac{1}{2}) = \delta\alpha_2(k - \frac{1}{2})$. Combining the degree-1 and degree-2 $S$-terms completes the square centered at $S = k$:
  $$\delta^2\alpha_2\!\left(k - \tfrac{1}{2}\right)S - \tfrac{1}{2}\delta^2\alpha_2 S(S - 1) = \tfrac{1}{2}\delta^2\alpha_2 k^2 - \tfrac{1}{2}\delta^2\alpha_2(S - k)^2.$$
  Writing $C_0 := -A + 2M + 1 + \frac{1}{2}\delta^2\alpha_2 k^2$, this gives
  $$\Phi(R_0) = C_0 - \tfrac{1}{2}\delta^2\alpha_2(S - k)^2 + 2\delta^2 e(R_0) + E_3(R_0),$$
  with $\alpha_2 > 8M^3$.

- **(iv) Scaling $D_\delta = (2M + 1)y^3 n^3$ (controlling the degree-$\ge 3$ remainder $E_3(R_0)$):**
  With $\delta = 1/D_\delta$, we have $\delta y n \le \frac{1}{20480} < \frac{1}{2}$ and $(2M + 1)\delta y^3 n^3 = 1$. Since all weights are $\le y$ and $0 < A < 2M + 1$, the degree-$\ge 3$ tail of $\Phi(R_0)$ is bounded by
  $$|E_3(R_0)| \le \frac{2M + 1}{4}(\delta y n)^3 = \frac{1}{4}\delta^2.$$

### Resulting wrong-size penalty, $\frac{3}{2}\delta^2$ gap in $\Phi$, and $\pm 4\varepsilon\,\mathrm{OPT}$ gap around $\tau_{\mathrm{mid}}$

- **Wrong-size penalty ($S \neq k$):** Any subset $R_0$ with $|R_0| \neq k$ has $(S - k)^2 \ge 1$ and $e(R_0) \le M$, whereas any $k$-subset $R_k$ has $(|R_k| - k)^2 = 0$ and $e(R_k) \ge 0$, with $|E_3(R_0) - E_3(R_k)| \le \frac{1}{2}\delta^2$. Using $\alpha_2 > 8M^3$ and $M \ge 2$:
  $$\Phi(R_k) - \Phi(R_0) > \left(\tfrac{1}{2}\alpha_2 - 2M - \tfrac{1}{2}\right)\delta^2 > \left(4M^3 - 2M - \tfrac{1}{2}\right)\delta^2 \ge 27.5\delta^2 > 27\delta^2.$$
- **$\frac{3}{2}\delta^2$ YES/NO separation in $\Phi$:** Among $k$-subsets, every $k$-clique ($e(R_0) = \binom{k}{2}$) achieves $\Phi(R_0) \ge C_0 + 2\delta^2\binom{k}{2} - \frac{1}{4}\delta^2$, while every non-clique $k$-subset ($e(R_0) \le \binom{k}{2} - 1$) satisfies $\Phi(R_0) \le C_0 + 2\delta^2\binom{k}{2} - \frac{7}{4}\delta^2$ (and wrong-size subsets are lower by $> 27\delta^2$). The YES/NO gap in $\Phi$ is $(-\frac{1}{4}) - (-\frac{7}{4}) = \frac{3}{2}\delta^2$.
- **$\pm 4\varepsilon\,\mathrm{OPT}$ separation around $\tau_{\mathrm{mid}}$:** Define the polynomial-time computable midpoint
  $$\tau_{\mathrm{mid}} := W([n+1], 0) + q D_{\mathrm{all}}\!\left(m_1 - \frac{\lambda}{D_{\mathrm{all}}} + C_0 + 2\delta^2\binom{k}{2} - \delta^2\right).$$
  By Lemmas 7 and 10, $\mathrm{OPT} = W([n+1], 0) + q D_{\mathrm{all}}(m_1 - \frac{\lambda}{D_{\mathrm{all}}} + \max_{R_0}\Phi(R_0))$. Since $q = \frac{1}{2}$ and $D_{\mathrm{all}} > \frac{1}{2}$ (Lemma 6), $q D_{\mathrm{all}} > \frac{1}{4}$, so $\mathrm{OPT}$ lies above $\tau_{\mathrm{mid}}$ by at least $q D_{\mathrm{all}} \cdot \frac{3}{4}\delta^2 > \frac{3}{16}\delta^2$ on YES instances and below $\tau_{\mathrm{mid}}$ by $> \frac{3}{16}\delta^2$ on NO instances (total $\mathrm{OPT}$ gap $> q D_{\mathrm{all}}\cdot\frac{3}{2}\delta^2 > \frac{3}{8}\delta^2$). Because $\mathrm{OPT} < 10M + 11$ (Lemma 6) and $\varepsilon = \frac{3\delta^2}{64(10M + 11)}$, we have $4\varepsilon\,\mathrm{OPT} < \frac{3}{16}\delta^2$, giving:
  $$\text{YES: } \mathrm{OPT} \ge \tau_{\mathrm{mid}} + 4\varepsilon\,\mathrm{OPT}, \qquad \text{NO: } \mathrm{OPT} \le \tau_{\mathrm{mid}} - 4\varepsilon\,\mathrm{OPT}.$$

---

## 5. Universal policy bound (Lemma 10) and one-sided-error ($\mathrm{RP}$) clique extraction

### Why no near-optimal policy avoids selecting $b^*$ unopened on $\mathbf{0}$

Let $\pi$ be any deterministic feasible policy and trace its execution on the all-zeros realization $\mathbf{0}$ (which occurs with probability $\ge D_{\mathrm{all}} > \frac{1}{2}$), recalling $\sum_{j=1}^n \mu_j < \frac{1}{400} < 1$ (Lemma 6).
- **Case (a):** $\pi$ terminates on $\mathbf{0}$ by selecting $b^*$ unopened, leaving vertex set $R_0(\pi)$ unopened. Replacing $\pi$'s continuation after any nonzero vertex prize ($x \ge m_1$) by Weitzman's rule is weakly improving by Lemma 9, giving $\mathrm{Val}(\pi) \le W([n+1], \theta_0(R_0(\pi)))$ (Lemma 7). On a YES instance, if $R_0(\pi)$ is not a $k$-clique, $\pi$ loses $> q D_{\mathrm{all}}\cdot\frac{3}{2}\delta^2 > \frac{3}{8}\delta^2$ relative to $\mathrm{OPT}$.
- **Case (b):** $\pi$ does *not* terminate on $\mathbf{0}$ by selecting $b^*$ unopened:
  - **Subcase (b1) ($\pi$ stops on $\mathbf{0}$ without ever inspecting $b^*$):** It selects nothing ($0$), an opened vertex box ($0$), or an unopened vertex box $j$ (expected value $\mu_j < 1$), instead of taking $b^*$ unopened (expected value $\mu_{b^*} = 10M + 10 \ge 30$). Conditioned on reaching this stopping node along $\mathbf{0}$ (probability $\ge D_{\mathrm{all}} > \frac{1}{2}$), it forfeits $> \mu_{b^*} - 1$, losing overall
    $$> D_{\mathrm{all}}(\mu_{b^*} - 1) > \tfrac{1}{2}(\mu_{b^*} - 1) \ge \tfrac{29}{2} > \tfrac{3}{2}.$$
  - **Subcase (b2) ($\pi$ inspects $b^*$ at some step $t^*$ along $\mathbf{0}$):** Instead of taking $b^*$ unopened for $\mu_{b^*} = (1-q)H$, inspecting $b^*$ pays $c_{b^*} = qT$ and gets $H$ w.p. $1 - q$ and continuation value at most $V(S_{t^*}, 0) \le \sum_{j=1}^n \mu_j < 1$ w.p. $q$, forfeiting the unopened backup advantage $q(T - V(S_{t^*}, 0)) > q(T - 1)$. Since this node is reached along $\mathbf{0}$ with probability $\ge D_{\mathrm{all}} > \frac{1}{2}$ and $T > 3M + 5$ ($M \ge 2$), $\pi$ loses overall
    $$> D_{\mathrm{all}}\,q(T - 1) > \tfrac{1}{4}(3M + 4) \ge \tfrac{10}{4} > \tfrac{3}{2}.$$

Since $\frac{3}{2} \gg \frac{3}{8}\delta^2$, on any YES instance **every** deterministic policy $\pi$ that fails to stop on $\mathbf{0}$ by selecting $b^*$ unopened with $R_0(\pi)$ a $k$-clique incurs suboptimality $\mathrm{OPT} - \mathrm{Val}(\pi) > \frac{3}{8}\delta^2$.

### Random-tape conditioning, Markov's inequality, and $\mathrm{RP}$ extraction

Let $\hat{\pi}$ be any (possibly randomized) feasible executable policy attaining $\mathrm{Val}(\hat{\pi}) \ge (1 - \varepsilon)\mathrm{OPT}$.
1. **Conditioning on the execution random tape $\omega$:** Viewing $\hat{\pi}$ as a distribution over deterministic policies $\pi_\omega$, linearity of expectation gives $\mathrm{Val}(\hat{\pi}) = \mathbb{E}_\omega[\mathrm{Val}(\pi_\omega)]$. Hence the nonnegative regret $\mathrm{OPT} - \mathrm{Val}(\pi_\omega) \ge 0$ satisfies
   $$\mathbb{E}_\omega\big[\mathrm{OPT} - \mathrm{Val}(\pi_\omega)\big] = \mathrm{OPT} - \mathrm{Val}(\hat{\pi}) \le \varepsilon\,\mathrm{OPT} < \frac{3\delta^2}{64(10M + 11)} \cdot (10M + 11) = \frac{3}{64}\delta^2.$$
2. **Markov's inequality:** On a YES instance, let $E_{\mathrm{bad}}$ be the set of random tapes $\omega$ for which $\pi_\omega$ fails to terminate on $\mathbf{0}$ selecting $b^*$ unopened with $R_0(\pi_\omega)$ a $k$-clique. Every $\omega \in E_{\mathrm{bad}}$ has $\mathrm{OPT} - \mathrm{Val}(\pi_\omega) > \frac{3}{8}\delta^2$, so Markov's inequality gives
   $$\mathbb{P}(E_{\mathrm{bad}}) < \frac{\frac{3}{64}\delta^2}{\frac{3}{8}\delta^2} = \frac{1}{8}.$$
3. **Single online simulation on $\mathbf{0}$:** Simulate $\hat{\pi}$ **once online** on the all-zeros realization $\mathbf{0}$ (answering $0$ to every inspection query; at most $n + 1$ queries, polynomial total time). Accept iff $\hat{\pi}$ terminates selecting $b^*$ unopened and the unopened vertex set $R_0$ has size $k$ and is a $k$-clique in $G$ (which projects to a $k$-clique in $G_0$ in $O(k)$ time in the nontrivial regime).
   - **NO instance:** No $k$-clique exists in $G$, so the deterministic clique check never passes; acceptance probability is **$0$**.
   - **YES instance:** Given a $(1-\varepsilon)$-optimal policy $\hat{\pi}$, acceptance probability is $1 - \mathbb{P}(E_{\mathrm{bad}}) > \frac{7}{8}$ (and equals $1$ if $\hat{\pi}$ is deterministic, since $\mathbb{P}(E_{\mathrm{bad}}) < \frac{1}{8}$ forces $\mathbb{P}(E_{\mathrm{bad}}) = 0$). If a randomized FPTAS algorithm itself produces a $(1-\varepsilon)$-optimal policy with probability $\ge \frac{2}{3}$, the overall acceptance probability is strictly greater than $\frac{2}{3} \cdot \frac{7}{8} = \frac{7}{12} > \frac{1}{2}$.
   This yields a polynomial-time one-sided-error ($\mathrm{RP}$) decider for CLIQUE (and a $\mathrm{P}$ decider for deterministic policies).

---

## 6. Required counterfactual: Unmirrored $M$-row construction

Now keep the $d$-regular graph $G$ from Lemma 4, but use only the $M$ unmirrored rows $e_1, \dots, e_M$ with $w_{j,r} = 2r + \mathbf{1}_{j \in e_r}$ ($1 \le r \le M$), $w_{\mathrm{top}} = 2M + 2$, $y = 3M + 4$ (so $\lambda = y - w_{\mathrm{top}} = M + 2$), $D_\delta = (M + 1)y^3 n^3$, and rescaled valid support/cost parameters maintaining $\sigma_j = \sigma$ and $\sigma_{b^*} = H - T > B > \sigma$.

### What survives

1. **PBNI reduction mechanics (all of Lemmas 1–7, 9, and 10):**
   - **Lemmas 1–3** (general PBNI decomposition) and **Lemma 4** ($d$-regularization) are unchanged.
   - **Lemma 5 & Lemma 6:** Since $0 < w_{j,1} < \dots < w_{j,M} < w_{\mathrm{top}} < y$, all vertex box probabilities are strictly positive and sum to $1$, every vertex box still shares identical $F_j(0) = d_0$, $c_j = \lambda(1 - d_0)$, and $\sigma_j = \sigma < B < \sigma_{b^*} = H - T$, all numbers/bit length remain polynomial in $n_0$, $D_{\mathrm{all}} > \frac{1}{2}$, and $\sum_j \mu_j < 1$.
   - **Lemma 7 (exact order-invariant evaluation of two-phase policies):** Order invariance relies only on common $F_j(0) = d_0$, common $c_j = \lambda(1 - d_0)$, common $\sigma_j = \sigma < B < \sigma_{b^*}$, $q = \frac{1}{2}$, and unit spacing of $m_1, \dots, m_{M+1}, \sigma$ (with $\sigma - T = (m_1 + M + 1) - (m_1 - A - 1) = \lambda + A$). None of these uses row mirroring, so Lemma 7 survives intact:
     $$\mathrm{Val}(\pi^*(A_{\mathrm{ord}})) = W([n+1], \theta_0(R_0)) = W([n+1], 0) + q D_{\mathrm{all}}\!\left(m_1 - \frac{\lambda}{D_{\mathrm{all}}} + \Phi_{\mathrm{unmir}}(R_0)\right),$$
     with $\Phi_{\mathrm{unmir}}(R_0) := -A(1 + \delta y)^S + \sum_{r=1}^M \prod_{j \in R_0}(1 + \delta w_{j,r}) + (1 + \delta w_{\mathrm{top}})^S$.
   - **Lemmas 9 and 10:** Switching to Weitzman on any nonzero vertex prize ($x \ge m_1$) remains optimal, and Case (b1)/(b2) policies that fail to select $b^*$ unopened on $\mathbf{0}$ still incur an $\Omega(1)$ loss, so $\mathrm{OPT}$ is still achieved by maximizing $\Phi_{\mathrm{unmir}}(R_0)$ over $R_0 \subseteq [n]$.

2. **Vertex-independent terms and tail bound in the $\delta$-expansion of $\Phi_{\mathrm{unmir}}(R_0)$:**
   - **Degree 0 ($O(1)$):** $-A + M + 1$ remains constant.
   - **Degree 1 ($O(\delta)$):** For every vertex $j$,
     $$\sum_{r=1}^M w_{j,r} + w_{\mathrm{top}} = 2\sum_{r=1}^M r + \deg_G(j) + w_{\mathrm{top}} = M(M+1) + d + 2M + 2 = M^2 + 3M + d + 2 =: L_{\mathrm{pos}}^{\mathrm{unmir}}$$
     remains **vertex-independent** solely by $d$-regularity, so the $O(\delta)$ term is still $\delta(L_{\mathrm{pos}}^{\mathrm{unmir}} - Ay)S$.
   - **Pure-index and top-weight $O(\delta^2)$ pieces & edge indicator product:** Inside the $O(\delta^2)$ coefficient, $-Ay^2\binom{S}{2}$ and, for each pair $\{i, j\}$, both $C_1^{\mathrm{unmir}} := 4\sum_{r=1}^M r^2 = \frac{2}{3}M(M+1)(2M+1)$ and $w_{\mathrm{top}}^2$ remain vertex-independent; and $\sum_{\{i,j\}\subseteq R_0}\sum_{r=1}^M \mathbf{1}_{i\in e_r}\mathbf{1}_{j\in e_r} = e(R_0)$ still yields the induced edge signal (now $\delta^2 e(R_0)$ instead of $2\delta^2 e(R_0)$).
   - **Degree-$\ge 3$ tail ($E_3(R_0)$):** With $D_\delta = (M + 1)y^3 n^3$, $|E_3(R_0)| \le \frac{M + 1}{4}(\delta y n)^3 = \frac{1}{4}\delta^2$ still holds (still strictly smaller than half the unit edge step $\delta^2$).

### Exactly which term breaks and by what order of magnitude

In the $O(\delta^2)$ expansion of $\sum_{r=1}^M w_{i,r} w_{j,r}$ for distinct $i \neq j$, the **middle cross-term**
$$2\sum_{r=1}^M r\big(\mathbf{1}_{i \in e_r} + \mathbf{1}_{j \in e_r}\big) = 2\big(I(i) + I(j)\big), \qquad I(j) := \sum_{r=1}^M r\,\mathbf{1}_{j \in e_r},$$
**breaks.** Without mirroring, $I(j)$ (the sum of the row indices of the $d$ edges incident to $j$) is no longer constant across vertices—it depends heavily on both the vertex $j$ and the arbitrary edge enumeration $e_1, \dots, e_M$. Summing over all $\binom{S}{2}$ pairs $\{i, j\} \subseteq R_0$ (each $j \in R_0$ appears in $S - 1$ pairs), this injects the spurious subset-dependent term
$$2\delta^2(S - 1)\sum_{j \in R_0} I(j)$$
directly at order $\delta^2$—the exact same power of $\delta$ as the edge signal $\delta^2 e(R_0)$:
- **Order of magnitude relative to $\delta^2 e(R_0)$:** Since $G$ is $d$-regular with $M = nd/2 \ge 2d$, a vertex whose $d$ incident edges appear early in the enumeration has $I(j) = \Theta(d^2)$, whereas one whose incident edges appear late has $I(j) = \Theta(dM)$ (a variation of $\Theta(d(M - d)) = \Theta(dM)$ per vertex).
  - Across $k$-subsets $R_0$, the broken cross-term $2\delta^2(k-1)\sum_{j \in R_0} I(j)$ has magnitude—and worst-case variation between different $k$-subsets—up to **$\Theta(\delta^2 k^2 d M)$**.
  - Compared to the **entire** induced edge signal $\delta^2 e(R_0) \le \delta^2\binom{k}{2} = O(\delta^2 k^2)$, the spurious cross-term is larger by a factor of up to **$\Theta(dM)$** (equivalently $\Theta(n d^2)$).
  - Compared to the **single-edge YES/NO clique gap** of $\delta^2$ (between $e(R_0) = \binom{k}{2}$ and $e(R_0) \le \binom{k}{2} - 1$), swapping even a single vertex shifts the cross-term by up to $\Theta(\delta^2 k d M)$ (factor **$\Theta(k d M)$**, and across $k$-subsets up to **$\Theta(k^2 d M)$**; even a unit difference $\Delta I = 1$ already shifts $\Phi_{\mathrm{unmir}}$ by $2(k-1)\delta^2 \ge 4\delta^2$, overwhelming the $1\cdot\delta^2$ edge gap).

Because this spurious linear vertex bias swamps $\delta^2 e(R_0)$, maximizing $\Phi_{\mathrm{unmir}}(R_0)$ over $k$-subsets favors vertices incident to high-indexed edges rather than cliques, destroying the YES/NO value gap around $\tau_{\mathrm{mid}}$ and breaking zero-path clique extraction.

### Conclusion about the existence of an FPTAS from the unmirrored construction alone

From the unmirrored construction **alone**, **nothing** can be concluded about whether an FPTAS for PBNI exists:
- Because the $O(\delta^2)$ cross-term swamps the edge signal, the unmirrored construction fails to reduce CLIQUE to PBNI (neither the $\pm 4\varepsilon\,\mathrm{OPT}$ value separation nor $\mathrm{RP}$ clique extraction holds), so it **cannot rule out** an FPTAS.
- Conversely, the failure of a particular reduction gadget never implies that an FPTAS **does** exist—it only shows that unmirrored row encoding is inadequate to establish hardness.
