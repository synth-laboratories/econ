# Non-existence of an FPTAS for Pandora's Box with optional inspection

**Question.** Given $N$ independent boxes with explicitly listed finite-support nonnegative rational prizes $X_i$ and rational inspection costs $c_i \ge 0$ encoded in binary (total bit length $L$), a searcher adaptively inspects unopened boxes (paying $c_i$ to observe $X_i$) or stops and selects at most one box—opened or still unopened—receiving its realized value (or $0$ if none is selected), minus all incurred inspection costs. The single-box selection bound holds on every realization; let $\mathrm{OPT}$ be the maximum expected net payoff over all adaptive policies. For rational $\varepsilon \in (0, 1)$, does a $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm exist that outputs a feasible executable policy (with $\mathrm{poly}(L, 1/\varepsilon)$ online work per history) attaining at least $(1-\varepsilon)\mathrm{OPT}$?

**Answer: No (disproof).** Exact optimization of Pandora's Box with Optional (Nonobligatory) Inspection (PBNI) is **strongly NP-hard**, ruling out a fully polynomial-time approximation scheme (FPTAS):
- **Randomized executable-policy FPTAS:** No (deterministic or randomized) $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm can return a (possibly randomized) feasible executable policy with polynomial online work per history attaining $\ge (1-\varepsilon)\mathrm{OPT}$, unless **$\mathrm{NP} = \mathrm{RP}$** (which implies $\mathrm{NP} \subseteq \mathrm{BPP}$ and collapses the polynomial hierarchy to $\Sigma_2^p$).
- **Deterministic-policy or value FPTAS:** No deterministic $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm can output a $(1-\varepsilon)$-optimal deterministic feasible policy or a rational estimate within $(1\pm\varepsilon)\mathrm{OPT}$, unless **$\mathrm{P} = \mathrm{NP}$**.

This resolves the open FPTAS question of Fu, Li, and Liu (STOC 2023, §5, p. 14). It is completely consistent with existing PTAS algorithms (Fu–Li–Liu 2023; Beyhaghi–Cai 2023): our relative optimum gap decays polynomially as $\Theta(1/\mathrm{poly}(N))$, where a PTAS running in $N^{\mathrm{poly}(1/\varepsilon)}$ or $2^{\mathrm{poly}(1/\varepsilon)}\mathrm{poly}(N)$ time requires exponential time.

## Proof architecture

**1. Structural decomposition (Lemmas 1–3).** Let $V(S, y)$ be the optimal continuation value given unopened set $S$ and best opened prize $y \ge 0$, and let $W(S, y)$ be the obligatory-inspection optimum (no unopened selection). Define Weitzman's reservation value $\sigma_i$ by $\mathbb{E}[(X_i - \sigma_i)^+] = c_i$ (or $\max\mathrm{supp}(X_i)$ if $c_i = 0$), capped prize $\kappa_i := \min(X_i, \sigma_i)$, and $M_S := \max_{i \in S}\kappa_i$.
- *Lemma 1 (Weitzman / Kleinberg–Waggoner–Weyl):* $W(S, y) = \mathbb{E}[\max(y, M_S)]$, attained by inspecting boxes in decreasing order of $\sigma_i$ while $\sigma_i > Y_{t-1}$.
- *Lemma 2 (Exact value decomposition):* $V(S, y) = \max(V(S, 0), W(S, y))$, proved by induction on $|S|$ (streamlining Doval 2018; Beyhaghi–Cai 2023; Fu–Li–Liu 2023). Once an opened prize is high enough, optimal play switches permanently to Weitzman's obligatory rule.
- *Lemma 3 (Single-step algebraic identity):* For $j \notin S'$ and $\theta \in [0, \sigma_j]$, $-c_j + \mathbb{E}[W(S', \max(\theta, X_j))] = W(S' \cup \{j\}, \theta) - \mathbb{E}[(\min(X_j, M_{S'}) - \sigma_j)^+]$.

**2. Self-contained $d$-regularization of CLIQUE (Lemma 4).** Any CLIQUE instance $(G_0, k)$ on $n_0$ vertices reduces in polynomial time to a $d$-regular simple graph $G = (V, E)$ with $n = |V| \le \max(4, 2n_0^2 + 2n_0)$ ($n \ge 4$, $d \ge 1$, $M := |E| = nd/2 \ge 2$) and $k' \in [3, n]$. Trivial cases ($k \le 2$, $k > n_0$, $n_0 \le 3$, or $\Delta(G_0) < k - 1$) are decided directly in $O(n_0^2)$ time and mapped to $(K_4, 3)$ on YES or $(C_4, 3)$ on NO. In the nontrivial regime ($n_0 \ge 4$, $k \ge 3$, $\Delta := \Delta(G_0) \ge k - 1$), we set $k' = k$: if $G_0$ is not regular, let $N_0 := \sum_v (\Delta - \deg_{G_0}(v))$ and $N := \max(N_0, \Delta) < n_0^2$, place two disjoint copies $V^{(L)}, V^{(R)}$ of $G_0$, add bipartite auxiliary sets $U_L, U_R$ of size $N$, connect each $v \in V^{(L)}$ (and $V^{(R)}$) to $\Delta - \deg_{G_0}(v)$ distinct vertices in the first $N_0$ elements of $U_L$ (resp. $U_R$), add the $(\Delta - 1)$-regular bipartite circulant $\{u_i^L, u_{(i+t)\bmod N}^R\}$ ($1 \le t \le \Delta - 1$), and match $\{u_i^L, u_i^R\}$ for $i \ge N_0$. Every vertex has degree $\Delta$, and every auxiliary vertex's neighborhood is an independent set, so no auxiliary vertex lies in any triangle; for $k \ge 3$, every $k$-clique in $G$ lies inside $V^{(L)}$ or $V^{(R)}$ and projects directly to a $k$-clique of $G_0$ in $O(k)$ time.

**3. Explicit polynomially bounded rational instance $\mathcal{I}(G, k)$ (Lemma 5).** Enumerate $E = \{e_1, \dots, e_M\}$ and form **$2M$ mirrored edge rows**: $e(r) := e_r$ for $1 \le r \le M$ and $e(r) := e_{2M + 1 - r}$ for $M + 1 \le r \le 2M$. Define integer weights $w_{j,r} := 2r + \mathbf{1}_{j \in e(r)}$ ($1 \le r \le 2M$), $w_{\mathrm{top}} := 4M + 2$, $y := 6M + 4$, and $\lambda := y - w_{\mathrm{top}} = 2M + 2$. Set positive integers
$$L_{\mathrm{pos}} := 4M^2 + 6M + 2d + 2,\quad C_1 := \tfrac{4}{3}M(2M+1)(4M+1),\quad C_2 := 4d(2M+1),\quad Q_{\mathrm{pos}} := C_1 + C_2 + w_{\mathrm{top}}^2,$$
scaling parameter $D_\delta := (2M + 1)y^3 n^3$ and $\delta := 1/D_\delta$ (so $\delta y n \le \frac{1}{20480} < \frac{1}{2}$), and rational tuning parameter
$$A := \frac{L_{\mathrm{pos}} + \delta Q_{\mathrm{pos}}(k - \frac{1}{2})}{y + \delta y^2(k - \frac{1}{2})}, \qquad \alpha_2 := A y^2 - Q_{\mathrm{pos}} > 8M^3, \qquad 0 < \frac{Q_{\mathrm{pos}}}{y^2} < A < \frac{L_{\mathrm{pos}}}{y} \le M < 2M + 1.$$
Set $m_1 := 4M + 6$, $m_r := m_1 + r - 1$ ($1 \le r \le 2M + 1$), $\sigma := 6M + 7 = m_{2M+1} + 1$, $B := 12M + 11$ ($B - \sigma = y$), $H := 20M + 20$, $q := \frac{1}{2}$, and $T := m_1 - A - 1 \in (3M + 5, 4M + 5)$. Build $N = n + 1$ boxes:
- **$n$ vertex boxes ($j \in [n]$):** Support $\{0, m_1, \dots, m_{2M+1}, B\}$ (size $2M + 3$) with strictly positive probabilities telescoping to $1$ and exact CDF $F_j(0) = d_0 := (1 + \delta y)^{-1}$, $F_j(m_r) = (1 + \delta w_{j,r})/(1 + \delta y)$ ($1 \le r \le 2M$), $F_j(m_{2M+1}) = (1 + \delta w_{\mathrm{top}})/(1 + \delta y)$, and $p_B := \Pr[X_j = B] = \delta\lambda/(1 + \delta y)$. Cost $c_j := p_B(B - \sigma) = \lambda(1 - d_0)$ makes **$\sigma_j = \sigma$** exactly.
- **One backup box $b^*$:** Support $\{0, H\}$ with probabilities $(q, 1 - q) = (\frac{1}{2}, \frac{1}{2})$ and cost $c_{b^*} := qT = \frac{1}{2}T$, giving mean $\mu_{b^*} = 10M + 10$ and **$\sigma_{b^*} = H - T > B > \sigma$**.

Every prize is an integer $\le 20M + 20$; there are $N = n + 1 = O(n_0^2)$ boxes with $2M + 3 = O(n_0^3)$ support points per vertex box, every probability/cost numerator and denominator is $O(M^6 n^3) = \mathrm{poly}(n)$, and total binary bit length is $L(\mathcal{I}) = O(nM\log(nM)) = O(n_0^5 \log n_0)$ (strong NP-hardness).

**4. Exact two-phase value & quadratic clique separation (Lemmas 6–8).** Let $D_{\mathrm{all}} := d_0^n = (1 + \delta y)^{-n} > 1 - \delta y n > \frac{1}{2}$; then $\sum_{j=1}^n \mu_j < \frac{1}{400} < 1$ and $\mathrm{OPT} < 10M + 11$ (Lemma 6). For any $R_0 \subseteq [n]$ of size $S = |R_0|$ and *any* ordering $A_{\mathrm{ord}} = (j_1, \dots, j_\ell)$ of $[n] \setminus R_0$, consider the two-phase policy $\pi^*(A_{\mathrm{ord}})$ that inspects $j_1, \dots, j_\ell$ while seeing $0$, switches to Weitzman upon the first nonzero prize $X_{j_t} \ge m_1$, and selects $b^*$ unopened on all zeros. By Abel summation on $W(R' \cup \{b^*\}, z)$, the terminal threshold $\theta_\ell = \theta_{\mathrm{term}}(R_0) \in (T - 1, T] \subset (0, m_1)$ satisfies the base case $u_\ell = \mu_{b^*} = W(R_0 \cup \{b^*\}, \theta_{\mathrm{term}}(R_0))$; backward induction via Lemma 3 then gives $u_{t-1} = W(S_{t-1}, \theta_t) - (1-q)c_{j_t} = W(S_{t-1}, \theta_{t-1})$, where $q = \frac{1}{2}$ and $c_j = \lambda(1 - d_0)$ make the per-step threshold decrements $\lambda(\frac{1}{F_{S_{t-1}\setminus\{b^*\}}(0)} - \frac{1}{F_{S_t\setminus\{b^*\}}(0)})$ telescope identically regardless of order. Lemma 7 therefore yields the exact **order-invariant** payoff
$$\mathrm{Val}(\pi^*(A_{\mathrm{ord}})) = W([n+1], \theta_0(R_0)) = W([n+1], 0) + q D_{\mathrm{all}}\Big(m_1 - \tfrac{\lambda}{D_{\mathrm{all}}} + \Phi(R_0)\Big),$$
where $\Phi(R_0) := -A(1 + \delta y)^S + \sum_{r=1}^{2M}\prod_{j \in R_0}(1 + \delta w_{j,r}) + (1 + \delta w_{\mathrm{top}})^S$ and $3M + 3 < \theta_0(R_0) \le \theta_{\mathrm{term}}(R_0) \le T < m_1$. Expanding each product in powers of $\delta$ (Lemma 8):
- **Linear ($O(\delta)$):** $d$-regularity makes $\sum_{r=1}^{2M} w_{j,r} + w_{\mathrm{top}} = 2\sum_{r=1}^{2M} r + 2\deg_G(j) + w_{\mathrm{top}} = L_{\mathrm{pos}}$ independent of $j$.
- **Quadratic ($O(\delta^2)$):** For distinct $i \neq j$, $\sum_{r=1}^{2M} w_{i,r} w_{j,r} + w_{\mathrm{top}}^2 = 4\sum_{r=1}^{2M} r^2 + 2\sum_{r=1}^{2M} r(\mathbf{1}_{i \in e(r)} + \mathbf{1}_{j \in e(r)}) + \sum_{r=1}^{2M} \mathbf{1}_{i \in e(r)}\mathbf{1}_{j \in e(r)} + w_{\mathrm{top}}^2$. Because each edge $e_t$ appears at mirrored rows $t$ and $2M + 1 - t$ (whose indices sum to $2M + 1$), $\sum_{r=1}^{2M} r\,\mathbf{1}_{i \in e(r)} = d(2M + 1)$ is **also independent of $i$ and of the edge ordering**, making the middle cross-term equal $C_2$ while $\sum_r \mathbf{1}_{i\in e(r)}\mathbf{1}_{j\in e(r)} = 2\mathbf{1}_{\{i,j\}\in E}$ counts each induced edge twice.
- **Square completion & tail bound:** Because $A$ satisfies $L_{\mathrm{pos}} - Ay = \delta\alpha_2(k - \frac{1}{2})$, linear and quadratic $S$-terms complete the square, while $D_\delta = (2M + 1)y^3 n^3$ bounds the degree-$\ge 3$ remainder by $\frac{2M+1}{4}(\delta y n)^3 = \frac{1}{4}\delta^2$:
$$\Phi(R_0) = C_0 - \tfrac{1}{2}\delta^2 \alpha_2 (S - k)^2 + 2\delta^2 e(R_0) + E_3(R_0), \qquad |E_3(R_0)| \le \tfrac{1}{4}\delta^2.$$
Thus any wrong-size subset ($S \neq k$) loses to every $k$-subset by $> (\frac{1}{2}\alpha_2 - 2M - \frac{1}{2})\delta^2 > 27\delta^2$; among $k$-subsets, $k$-cliques achieve $\ge C_0 + 2\delta^2\binom{k}{2} - \frac{1}{4}\delta^2$ while non-cliques stay $\le C_0 + 2\delta^2\binom{k}{2} - \frac{7}{4}\delta^2$ (a $\frac{3}{2}\delta^2$ gap in $\Phi$, hence $> q D_{\mathrm{all}}\cdot\frac{3}{2}\delta^2 > \frac{3}{8}\delta^2$ in $\mathrm{OPT}$).

**5. Universal policy bound & zero-path clique extraction (Lemmas 9–10).** By induction on $|S|$ using Lemma 2, Lemma 9 proves $V(S, x) = W(S, x)$ for every nonempty $S \subseteq [n+1]$ and $x \ge m_1$: once any nonzero vertex prize is observed, Weitzman is optimal. Lemma 10 then bounds *any* deterministic feasible policy $\pi$ by tracing its path on the all-zeros realization $\mathbf{0}$ (reached with probability $\ge D_{\mathrm{all}} > \frac{1}{2}$):
- *Case (a)* ($\pi$ stops on $\mathbf{0}$ selecting $b^*$ unopened, leaving vertex set $R_0(\pi)$): replacing continuations after any nonzero prize by Weitzman gives $\mathrm{Val}(\pi) \le W([n+1], \theta_0(R_0(\pi)))$.
- *Case (b)* ($\pi$ does not stop on $\mathbf{0}$ selecting $b^*$ unopened): either it stops without opening $b^*$ taking nothing, $0$, or a vertex box (Subcase b1, losing $> \frac{1}{2}(\mu_{b^*} - 1) \ge \frac{29}{2} > \frac{3}{2}$), or it inspects $b^*$ along $\mathbf{0}$ (Subcase b2, forfeiting the unopened backup advantage $q(T - V(S_{t^*}, 0)) > q(T - 1)$, losing $> D_{\mathrm{all}} q(T - 1) > \frac{1}{4}(3M + 4) \ge \frac{10}{4} > \frac{3}{2}$).

Setting $\varepsilon := \frac{3\delta^2}{64(10M+11)}$ ($1/\varepsilon = O(M^9 n^6) = O(n_0^{39})$) and poly-time computable $\tau_{\mathrm{mid}} := W([n+1], 0) + q D_{\mathrm{all}}(m_1 - \frac{\lambda}{D_{\mathrm{all}}} + C_0 + 2\delta^2\binom{k}{2} - \delta^2)$ gives $\mathrm{OPT} \ge \tau_{\mathrm{mid}} + 4\varepsilon\,\mathrm{OPT}$ on YES and $\mathrm{OPT} \le \tau_{\mathrm{mid}} - 4\varepsilon\,\mathrm{OPT}$ on NO, ruling out value FPTASes unless $\mathrm{P} = \mathrm{NP}$. For any (possibly randomized) feasible executable policy $\hat{\pi}$ attaining $\ge (1-\varepsilon)\mathrm{OPT}$, conditioning on its execution random tape $\omega$ gives $\mathrm{Val}(\hat{\pi}) = \mathbb{E}_\omega[\mathrm{Val}(\pi_\omega)]$. Every bad tape $\omega \in E_{\mathrm{bad}}$ (not ending on $\mathbf{0}$ by selecting $b^*$ unopened with $R_0(\pi_\omega)$ a $k$-clique) loses $> \frac{3}{8}\delta^2$, whereas $\mathrm{OPT} - \mathrm{Val}(\hat{\pi}) \le \varepsilon\,\mathrm{OPT} < \frac{3}{64}\delta^2$, so Markov's inequality yields $\mathbb{P}(E_{\mathrm{bad}}) < \frac{1}{8}$. Running $\hat{\pi}$ **once online on $\mathbf{0}$** and verifying that $b^*$ is selected unopened and $R_0$ is a $k$-clique accepts with probability $> \frac{7}{8}$ ($1$ if $\hat{\pi}$ is deterministic; $> \frac{2}{3}\cdot\frac{7}{8} = \frac{7}{12} > \frac{1}{2}$ if a randomized FPTAS algorithm itself succeeds w.p. $\ge \frac{2}{3}$) on YES and probability **$0$** on NO—placing CLIQUE in $\mathrm{RP}$ (or $\mathrm{P}$ for deterministic policies).

## Lean 4 formalization

Formalized in 5,920 lines of Lean `4.36.0` (standard axioms `[propext, Classical.choice, Quot.sound]` only, double `leanchecker` replay passed, independent scope review `ACCEPT`). Adaptive policies are modeled as unrestricted non-anticipative decision trees `DetPolicy` over `Finset (Fin N)`, with zero-path predicate `extractsClique`:
```lean
def extractsClique (π : DetPolicy (Finset.univ : Finset (Fin (cfg.n + 1)))) : Prop :=
  π.zeroTrace.2 = .box (Fin.last cfg.n) ∧
  Fin.last cfg.n ∈ π.zeroTrace.1 ∧
  (cfg.unopenedVerts π.zeroTrace.1).card = cfg.k ∧
  cfg.G.IsClique (cfg.unopenedVerts π.zeroTrace.1)
```
Headline theorem `FE284.fe284_disproof` (over arbitrary `G0 : Graph n0`, `k : ℕ`, with `cfg := regularize G0 k`) proves all four parts jointly: (1) polynomial size, strong NP-hardness bound `maxRatBound (90000 * cfg.n ^ 15)`, binary length `bitLen ≤ 1000 * cfg.n ^ 3 * (Nat.log 2 cfg.n + 2)`, `0 < cfg.eps < 1`, and `1 / cfg.eps ≤ 10^9 * cfg.n^24`; (2) exact `OPT` optimality over deterministic and finite-rational randomized policies; (3) the value gap `G0.HasClique k → tauMid + 4 * eps * OPT ≤ OPT` and `¬ G0.HasClique k → OPT ≤ tauMid - 4 * eps * OPT`; and (4) zero-path clique extraction (prob `0` on NO, `1` deterministic and `> 7/8` randomized on YES, plus fixed vertex projection back to `G0` in the nontrivial regime). This yields the three formalized complexity corollaries:
```lean
theorem fe284_value_fptas_decides_clique
    (valAlg : ∀ {N : ℕ}, Instance N → (ε : ℚ) → 0 < ε → ε < 1 → ℚ)
    (hAlg : ∀ {N : ℕ} (inst : Instance N) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1),
      (1 - ε) * OPT inst ≤ valAlg inst ε h0 h1 ∧
      valAlg inst ε h0 h1 ≤ (1 + ε) * OPT inst)
    {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
    let cfg := regularize G0 k
    (cfg.tauMid ≤ valAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one) ↔ G0.HasClique k

theorem fe284_det_policy_fptas_decides_clique
    (polAlg : ∀ {N : ℕ}, Instance N → (ε : ℚ) → 0 < ε → ε < 1 →
      DetPolicy (Finset.univ : Finset (Fin N)))
    (hAlg : ∀ {N : ℕ} (inst : Instance N) (ε : ℚ) (h0 : 0 < ε) (h1 : ε < 1),
      (1 - ε) * OPT inst ≤ evalDet inst (polAlg inst ε h0 h1))
    {n0 : ℕ} (G0 : Graph n0) (k : ℕ) :
    let cfg := regularize G0 k
    cfg.extractsClique (polAlg cfg.inst cfg.eps cfg.eps_pos cfg.eps_lt_one) ↔ G0.HasClique k

theorem fe284_rand_policy_fptas_rp_decides_clique
    {n0 : ℕ} (G0 : Graph n0) (k : ℕ)
    {Ω_alg Ω_pol : Type} [Fintype Ω_alg] [Fintype Ω_pol]
    (w_alg : Ω_alg → ℚ) (hwa0 : ∀ a, 0 ≤ w_alg a) (hwa1 : ∑ a, w_alg a = 1)
    (w_pol : Ω_alg → Ω_pol → ℚ)
    (hwp0 : ∀ a b, 0 ≤ w_pol a b) (hwp1 : ∀ a, ∑ b, w_pol a b = 1)
    (π : Ω_alg → Ω_pol →
      DetPolicy (Finset.univ : Finset (Fin ((regularize G0 k).n + 1))))
    (hsucc :
      2 / 3 ≤ ∑ a ∈ Finset.univ.filter (fun a =>
        (1 - (regularize G0 k).eps) * OPT (regularize G0 k).inst ≤
          ∑ b, w_pol a b * evalDet (regularize G0 k).inst (π a b)), w_alg a) :
    let cfg := regularize G0 k
    let acceptProb : ℚ :=
      ∑ a : Ω_alg, w_alg a *
        ∑ b ∈ Finset.univ.filter (fun b => cfg.extractsClique (π a b)), w_pol a b
    (G0.HasClique k → 7 / 12 < acceptProb) ∧
    (¬ G0.HasClique k → acceptProb = 0)
```

[Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md) · Human review pending
