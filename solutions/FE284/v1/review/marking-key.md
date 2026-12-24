# FE284 · Marking Key (12 points total)

Grading rubric for a blind reader answering [exercise.md](../exercise.md) from [one-pager.md](../one-pager.md) alone (without access to `manuscript.md` or [Solution.lean](../lean/Solution.lean)). Award **2**, **1**, or **0** points per question (12 points maximum).

---

## Question 1 — Model, Verdict, and PTAS Consistency (2 pts)

**Required elements:**
- **Model:** $N$ independent boxes with explicitly listed finite-support nonnegative rational prizes $X_i$ and rational inspection costs $c_i \ge 0$ encoded in binary (total length $L$). Adaptive policies may inspect unopened boxes (paying $c_i$) or stop and select at most one box—opened or still unopened—or none (gross reward $0$), with the single-box selection bound holding on every realization, maximizing expected net payoff $\mathrm{OPT}$. Executable policies must use $\mathrm{poly}(L, 1/\varepsilon)$ online work per history.
- **Exact negative resolution & complexity separation:** Disproof (strong NP-hardness; no FPTAS). A (deterministic or randomized) $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm outputting a (possibly randomized) feasible executable policy attaining $(1-\varepsilon)\mathrm{OPT}$ implies **$\mathrm{NP} = \mathrm{RP}$** (hence $\mathrm{NP} \subseteq \mathrm{BPP}$ and PH collapse to $\Sigma_2^p$). A deterministic $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm outputting a deterministic feasible policy or a $(1\pm\varepsilon)\mathrm{OPT}$ value estimate implies **$\mathrm{P} = \mathrm{NP}$**.
- **PTAS consistency:** The reduction's relative optimum gap decays polynomially as $\Theta(1/\mathrm{poly}(N))$ (specifically $\varepsilon = 1/\mathrm{poly}(N)$), so known PTASes (Fu–Li–Liu 2023; Beyhaghi–Cai 2023) with runtimes $N^{\mathrm{poly}(1/\varepsilon)}$ or $2^{\mathrm{poly}(1/\varepsilon)}\mathrm{poly}(N)$ require exponential time at this $\varepsilon$, avoiding any contradiction.

**Scoring:**
- **2 pts:** Accurately states the model (including unopened selection and binary-rational explicit support), cleanly distinguishes $\mathrm{NP} = \mathrm{RP}$ (randomized executable policy) from $\mathrm{P} = \mathrm{NP}$ (deterministic policy / value estimate), mentions strong NP-hardness, and explains PTAS consistency via the $\Theta(1/\mathrm{poly}(N))$ relative gap.
- **1 pt:** Gets the disproof and model mostly right, but conflates $\mathrm{P} = \mathrm{NP}$ with $\mathrm{NP} = \mathrm{RP}$ or omits the explanation of why PTASes are not contradicted.
- **0 pts:** Misstates the verdict, model, or complexity implications.

---

## Question 2 — PBNI Structural Lemmas and Order Invariance (2 pts)

**Required elements:**
- **Lemmas 1–3 & 9:** Lemma 1 gives obligatory value $W(S, y) = \mathbb{E}[\max(y, M_S)]$ with capped prizes $\kappa_i = \min(X_i, \sigma_i)$; Lemma 2 proves $V(S, y) = \max(V(S, 0), W(S, y))$; Lemma 9 uses Lemma 2 to prove $V(S, x) = W(S, x)$ for all nonempty $S$ and $x \ge m_1$, showing that once any vertex box reveals a nonzero prize (every nonzero prize is $\ge m_1 > \theta_t$), Weitzman's obligatory rule is optimal.
- **Two-phase evaluation:** Along the all-zeros path $j_1, \dots, j_\ell$ of $[n] \setminus R_0$, starting from terminal leaf $u_\ell = \mu_{b^*} = W(R_0 \cup \{b^*\}, \theta_{\mathrm{term}}(R_0))$, each backward step satisfies $u_{t-1} = -c_{j_t} + \mathbb{E}[W(S_t, \max(\theta_t, X_{j_t}))]$. Applying Lemma 3 (with $\theta_t < m_1 < \sigma$) yields $W(S_{t-1}, \theta_t) - (1-q)c_{j_t} = W(S_{t-1}, \theta_{t-1})$, evaluating at $t = 0$ to $W([n+1], \theta_0(R_0)) = W([n+1], 0) + q D_{\mathrm{all}}\theta_0(R_0)$.
- **Why order-invariant:** Because every vertex box shares identical $d_0 = (1+\delta y)^{-1}$ and cost $c_j = \lambda(1 - d_0)$ (with $q = 1/2$), each backward step subtracts $\lambda\big(\frac{1}{F_{S_{t-1}\setminus\{b^*\}}(0)} - \frac{1}{F_{S_t\setminus\{b^*\}}(0)}\big)$, which telescopes from $t = \ell$ to $t = 0$ to $\lambda\big(\frac{1}{D_{\mathrm{all}}} - \frac{1}{F_{R_0}(0)}\big)$—depending only on the terminal unopened set $R_0$, not on the inspection ordering $A_{\mathrm{ord}}$.

**Scoring:**
- **2 pts:** Clearly links Lemmas 1, 2, 3, and 9 to the backward-induction formula $W([n+1], \theta_0(R_0))$ AND explicitly explains the telescoping cancellation via $c_j = \lambda(1 - d_0)$ (and equal $d_0$) that causes order invariance.
- **1 pt:** Correctly describes the two-phase policy and value formula, but only vaguely explains either how Lemma 3/9 enters or why the sum telescopes independently of order.
- **0 pts:** Fails to connect the lemmas or misunderstands order invariance.

---

## Question 3 — $d$-Regularization and Polynomially Bounded Construction (2 pts)

**Required elements:**
- **Lemma 4 ($d$-regularization):** Handles trivial cases ($k \le 2$, $k > n_0$, $n_0 \le 3$, $\Delta(G_0) < k-1$) directly in $O(n_0^2)$ time via $(K_4, 3)$ / $(C_4, 3)$. For nontrivial non-regular $G_0$, creates two disjoint copies $V^{(L)}, V^{(R)}$ of $G_0$ and bipartite auxiliary sets $U_L, U_R$ of size $N = \max(N_0, \Delta) < n_0^2$, adds deficit edges from $V^{(L)} \to U_L$ and $V^{(R)} \to U_R$, a $(\Delta-1)$-regular bipartite circulant between $U_L$ and $U_R$, and a residual matching on $i \ge N_0$. Every vertex has exact degree $\Delta$, and every $u \in U_L \cup U_R$ has an independent neighborhood, so no auxiliary vertex lies in any triangle; hence for $k \ge 3$ every $k$-clique stays inside $V^{(L)}$ or $V^{(R)}$ and projects directly to $G_0$.
- **Exact Weitzman values:** Each vertex box has support $\{0, m_1, \dots, m_{2M+1}, B\}$ with $B$ the sole point above $\sigma = 6M+7 = m_{2M+1} + 1$, so setting $c_j = p_B(B - \sigma) = \lambda(1 - d_0)$ forces $\mathbb{E}[(X_j - \sigma)^+] = c_j$, hence $\sigma_j = \sigma$ exactly. Backup box $b^*$ on $\{0, H\}$ with probabilities $(1/2, 1/2)$ and $c_{b^*} = \frac{1}{2}T$ ($T = m_1 - A - 1$) satisfies $\frac{1}{2}(H - (H-T)) = c_{b^*}$, giving $\sigma_{b^*} = H - T > B > \sigma$.
- **Polynomial bounds / strong NP-hardness:** $N = n + 1 = O(n_0^2)$ boxes, $2M + 3 = O(n_0^3)$ support points per vertex box, integer prizes $\le 20M + 20$, all probability/cost numerators and denominators $O(M^6 n^3) = \mathrm{poly}(n_0)$ (since $D_\delta = (2M+1)y^3 n^3$), binary length $L(\mathcal{I}) = O(nM\log(nM)) = O(n_0^5 \log n_0)$, and $1/\varepsilon = O(M^9 n^6) = O(n_0^{39}) = \mathrm{poly}(n_0)$.

**Scoring:**
- **2 pts:** Explains why no auxiliary vertex enters any triangle in Lemma 4, derives both exact reservation values $\sigma_j = \sigma$ and $\sigma_{b^*} = H - T$, and states the polynomial bounds on numerators/denominators, $L(\mathcal{I})$, and $1/\varepsilon$.
- **1 pt:** Covers two of the three components accurately (or omits the triangle-free/independent-neighborhood mechanism in Lemma 4).
- **0 pts:** Misses both the regularization soundness and the box/polynomial-size structure.

---

## Question 4 — Quadratic Expansion of $\Phi(R_0)$ and Clique Gap (2 pts)

**Required elements (all four mechanisms in Lemma 8):**
1. **$d$-regularity:** Makes the linear $O(\delta)$ vertex sum $\sum_{r=1}^{2M} w_{j,r} + w_{\mathrm{top}} = 2\sum_r r + 2\deg_G(j) + w_{\mathrm{top}} = L_{\mathrm{pos}}$ independent of $j$, so the linear term depends only on $S = |R_0|$.
2. **$2M$ mirrored edge rows:** Pairing each edge $e_t$ at rows $t$ and $2M + 1 - t$ (index sum $2M + 1$) makes the quadratic cross-sum $2\sum_{r=1}^{2M} r(\mathbf{1}_{i\in e(r)} + \mathbf{1}_{j\in e(r)}) = 4d(2M + 1) = C_2$ independent of $i, j$ and the edge numbering, leaving $2\mathbf{1}_{\{i,j\}\in E}$ to sum cleanly to $2\delta^2 e(R_0)$.
3. **Tuning parameter $A$:** Chosen so $L_{\mathrm{pos}} - A y = \delta \alpha_2(k - \frac{1}{2})$ (with $\alpha_2 = A y^2 - Q_{\mathrm{pos}} > 8M^3$), completing the square to $C_0 - \frac{1}{2}\delta^2 \alpha_2 (S - k)^2$.
4. **Scaling $D_\delta = (2M + 1)y^3 n^3$:** Forces the degree-$\ge 3$ remainder $|E_3(R_0)| \le \frac{2M+1}{4}(\delta y n)^3 = \frac{1}{4}\delta^2$.
- **Consequent gaps:** Any $S \neq k$ incurs penalty $\ge \frac{1}{2}\delta^2\alpha_2 - 2M\delta^2 - \frac{1}{2}\delta^2 > 27\delta^2$; among $k$-subsets, $k$-cliques reach $\ge C_0 + 2\delta^2\binom{k}{2} - \frac{1}{4}\delta^2$ while non-cliques are $\le C_0 + 2\delta^2\binom{k}{2} - \frac{7}{4}\delta^2$ ($\frac{3}{2}\delta^2$ gap in $\Phi$, yielding $> q D_{\mathrm{all}}\cdot\frac{3}{2}\delta^2 > \frac{3}{8}\delta^2$ gap in $\mathrm{OPT}$ and $\pm 4\varepsilon\,\mathrm{OPT}$ separation around $\tau_{\mathrm{mid}}$).

**Scoring:**
- **2 pts:** Correctly explains all four roles (regularity, mirroring, $A$, $D_\delta$) and derives the wrong-size penalty and YES/NO separation.
- **1 pt:** Explains 2–3 of the four mechanisms accurately, or gives the qualitative idea without identifying how mirroring cancels the quadratic cross-term or how $A$ completes the square.
- **0 pts:** Fails to explain the $\delta$-expansion or clique isolation.

---

## Question 5 — Universal Policy Bound and All-Zeros Witness Extraction (2 pts)

**Required elements:**
- **Lemma 10 Case (b) subcases:** The all-zeros path is reached with probability $\ge D_{\mathrm{all}} > \frac{1}{2}$.
  - *Subcase (b1)* ($b^*$ never inspected on $\mathbf{0}$, policy stops selecting nothing, $0$, or a vertex box): switching at that leaf to selecting $b^*$ unopened improves payoff by $> \frac{1}{2}(\mu_{b^*} - 1) \ge \frac{29}{2} > \frac{3}{2}$ (since $\mu_{b^*} = 10M + 10$ and $\max_j \mu_j < 1$).
  - *Subcase (b2)* (policy inspects $b^*$ along $\mathbf{0}$): paying $c_{b^*} = qT$ only helps when $X_{b^*} = 0$, where remaining vertex boxes yield $V(S_{t^*}, 0) \le \sum_j \mu_j < 1 < T$, so selecting $b^*$ unopened instead improves payoff by $> D_{\mathrm{all}} q (T - 1) > \frac{1}{4}(3M + 4) \ge \frac{10}{4} > \frac{3}{2}$.
- **Markov extraction on $\mathbf{0}$:** Decompose a randomized executable policy $\hat{\pi}$ over its execution random tape $\omega$ as $\mathrm{Val}(\hat{\pi}) = \mathbb{E}_\omega[\mathrm{Val}(\pi_\omega)]$. Every bad tape $\omega \in E_{\mathrm{bad}}$ (either Case (b), losing $> 3/2$, or Case (a) with non-clique $R_0$, losing $> \frac{3}{8}\delta^2$) has $\mathrm{OPT} - \mathrm{Val}(\pi_\omega) > \frac{3}{8}\delta^2$. Since $\mathrm{OPT} - \mathrm{Val}(\hat{\pi}) \le \varepsilon\,\mathrm{OPT} < \frac{3}{64}\delta^2$, Markov's inequality gives $\mathbb{P}(E_{\mathrm{bad}}) < \frac{3/64}{3/8} = \frac{1}{8}$.
- **One-sided $\mathrm{RP}$ guarantee:** Running $\hat{\pi}$ once online on $\mathbf{0}$ and checking that $b^*$ is selected unopened and $R_0$ is a $k$-clique accepts w.p. $> 7/8$ on YES (prob $1$ if deterministic; prob $> \frac{2}{3}\cdot\frac{7}{8} = \frac{7}{12} > \frac{1}{2}$ if a randomized FPTAS algorithm succeeds w.p. $\ge 2/3$) and w.p. **$0$** on NO (no $k$-clique exists in $G$).

**Scoring:**
- **2 pts:** Clearly distinguishes both Subcases (b1) and (b2) with their loss mechanisms, derives $\mathbb{P}(E_{\mathrm{bad}}) < 1/8$ via random-tape decomposition + Markov's inequality, and explains why NO instances have $0$ false positives (including the $> 7/12$ randomized-algorithm bound or deterministic prob $1$).
- **1 pt:** Gets either Lemma 10's two subcases or the Markov extraction step right, but omits one subcase or leaves out the random-tape / one-sided error argument.
- **0 pts:** Fails to explain why $b^*$ must remain unopened on $\mathbf{0}$ or how clique extraction works.

---

## Question 6 — Required Counterfactual: Dropping Row Mirroring (2 pts)

**Required elements (uniquely determined by [one-pager.md](../one-pager.md)):**
1. **What survives:**
   - All PBNI structural lemmas (Lemmas 1–3, 9), $d$-regularization (Lemma 4), valid box distributions/costs with exact $\sigma_j = \sigma$ and $\sigma_{b^*} = H - T > B > \sigma$, and the entire zero-path reduction $\mathrm{OPT} = W([n+1], 0) + q D_{\mathrm{all}}(m_1 - \lambda/D_{\mathrm{all}} + \max_{R_0} \Phi(R_0))$ with Phase-1 order invariance and Lemma 10's $> 3/2$ Case (b) penalty all survive.
   - With $D_\delta = (M + 1)y^3 n^3$, the cubic-and-higher tail bound $|E_3(R_0)| \le \frac{1}{4}\delta^2$ also survives.
   - **Crucially, the linear $O(\delta)$ term in $\Phi(R_0)$ still remains vertex-independent**, because $\sum_{r=1}^M w_{j,r} + w_{\mathrm{top}} = 2\sum_{r=1}^M r + \deg_G(j) + w_{\mathrm{top}} = M(M + 1) + d + (2M + 2)$ depends on $j$ only through $\deg_G(j) = d$ ($d$-regularity alone suffices for the linear term).
2. **What breaks and by what magnitude:**
   - **The quadratic $O(\delta^2)$ cross-term breaks vertex-independence.** For distinct $i \neq j$, the middle sum becomes $2\sum_{r=1}^M r(\mathbf{1}_{i \in e_r} + \mathbf{1}_{j \in e_r}) = 2(s_i + s_j)$, where $s_i := \sum_{r=1}^M r\,\mathbf{1}_{i \in e_r}$ is the sum of indices of edges incident to $i$. Without mirroring ($t + (2M + 1 - t) = 2M + 1$), $s_i$ depends on the vertex $i$ and the arbitrary edge enumeration $e_1, \dots, e_M$.
   - Summing over unordered pairs $\{i, j\} \subseteq R_0$ adds a vertex-dependent quadratic bias $2(S - 1)\delta^2 \sum_{i \in R_0} s_i$. Even a minimal unit discrepancy $\Delta s_i = 1$ shifts this term by $2(k - 1)\delta^2 \ge 4\delta^2$ (for $k \ge 3$), and across vertices $s_i$ can vary by $\Omega(d M)$, producing an $\Omega(k d M)\delta^2$ (or $\Omega(M)\delta^2$) distortion that **completely overwhelms** the $1 \cdot \delta^2 e(R_0)$ edge-count signal (which changes by $1 \cdot \delta^2$ per missing edge).
   - Consequently, Lemma 8's clique separation fails: maximizing $\Phi(R_0)$ favors vertices incident to high-indexed edges rather than $k$-cliques, invalidating both the graph-independent $\tau_{\mathrm{mid}}$ threshold gap and zero-path clique extraction.
3. **What can be concluded about an FPTAS:**
   - **Nothing** can be concluded about the existence or non-existence of an FPTAS (nor strong NP-hardness) from this unmirrored construction alone: the reduction from CLIQUE fails to separate YES from NO instances, showing why row mirroring is structurally indispensable alongside $d$-regularity.

**Scoring:**
- **2 pts:** Explicitly notes that the PBNI mechanics AND the **linear $O(\delta)$ term** survive (thanks to $d$-regularity), pinpoints the **quadratic $O(\delta^2)$ cross-term** $2\sum_{r=1}^M r(\mathbf{1}_{i\in e_r} + \mathbf{1}_{j\in e_r})$ as the exact failure point, quantifies how its vertex/ordering-dependent distortion ($\ge 2(k-1)\delta^2$ / up to $\Omega(kdM)\delta^2$) swamps the $\delta^2 e(R_0)$ edge signal, and concludes that nothing about FPTAS existence follows from the unmirrored attempt alone.
- **1 pt:** Correctly identifies that mirroring is needed to cancel the quadratic index cross-term and that the reduction fails, but misses either that the linear term + PBNI zero-path mechanics still survive, the order-of-magnitude comparison against $\delta^2 e(R_0)$, or the careful conclusion that nothing about FPTAS existence is proved by the broken attempt alone.
- **0 pts:** Incorrectly claims the linear term breaks, claims the reduction still works, or claims the failure proves an FPTAS exists.

---

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [decision.md](decision.md) · [scope.md](scope.md) · [prior.md](prior.md)
