# FE-281: Does optimizing incremental learning twice change its cost?

## Verdict

**`disproof`**

For every finite state space $\Theta$ with $|\Theta| \ge 2$, there exist a direct cost $C : R \to [0, \infty]$ vanishing on $T$ and a finitely supported (two-point) belief distribution $\pi \in R$ such that
$$I(I(C))(\pi) \neq I(C)(\pi).$$
Specifically:

1. **Universal one-sided bound (Theorem 1):** For every $\Theta$, every $C : R \to [0, \infty]$ zero on $T$, and every $\pi \in R$, we always have $\Psi(I(C)) = I(C) = \Phi(I(C))$, $B(I(C)) \subseteq B(\Phi(C)) = B(C)$, and
   $$I(I(C))(\pi) \ge I(C)(\pi).$$
   Thus idempotence can fail only strictly upward ($I(I(C))(\pi) > I(C)(\pi)$).
2. **Primary disproof for every $|\Theta| \ge 2$ (Theorem 2):** An explicit direct cost $C$ and two-point law $\pi \in R$ satisfy
   $$I(C)(\pi) = \frac{1}{18} < +\infty = I(I(C))(\pi).$$
   The mechanism is shrinkage of the feasible-prior set: $B(I(C)) \subsetneq B(C)$ omits the separating hyperplane $\{p \in P : p(\theta_1) = 1/2\}$, so every open cover of $B(C)$ must bridge that hyperplane whereas $B(I(C))$ admits the disconnecting open cover $\{\{p_1 < 1/2\}, \{p_1 > 1/2\}\}$.
3. **Strengthening to weakly lower semicontinuous costs (Theorem 3):** Weak lower semicontinuity of $C$ on $R$ does not restore idempotence; for every $|\Theta| \ge 2$, an explicit weakly lower semicontinuous $C_{\mathrm{lsc}} : R \to [0, \infty]$ and the same two-point $\pi$ satisfy
   $$0 < I(C_{\mathrm{lsc}})(\pi) < 4 < +\infty = I(I(C_{\mathrm{lsc}}))(\pi).$$
4. **Strengthening to strictly finite separation for $|\Theta| \ge 3$ (Theorem 4):** The discrepancy need not send $I(I(C))(\pi)$ to $+\infty$; for every $|\Theta| \ge 3$, an explicit $C$ with a partial hyperplane obstacle and a two-point $\pi$ satisfy
   $$0 < I(C)(\pi) = \frac{5}{576} < \frac{1}{48} \le I(I(C))(\pi) \le 24 < +\infty.$$

All algebraic identities, polynomial inequalities, random-walk absorption bounds, mean-preserving spread dominations, and exact rational step costs are independently verified in exact rational arithmetic by verify.py (exit code `0`). Together, Theorems 1–4 resolve in the negative the open idempotence question for the incremental-learning operator $I$ left open in Bloedel and Zhong (2025, *"The Cost of Optimally Acquired Information"*, `arXiv:2511.05466v1`, §6.2, Table 5 and fn. 67).

## Statement

Let $\Theta$ be a finite state set with $|\Theta| \ge 2$. Write:

- $P := \Delta(\Theta) = \bigl\{p \in [0, 1]^\Theta : \sum_{\theta \in \Theta} p(\theta) = 1\bigr\}$ with the relative Euclidean topology induced from $\mathbb{R}^\Theta$;
- $R := \Delta(P)$ for the space of Borel probability measures on $P$ with the weak topology;
- $T := \{\delta_p : p \in P\} \subseteq R$ for the set of point masses;
- $b(\pi) := \int_P p \, d\pi(p) \in P$ for the mean belief (barycenter) of $\pi \in R$;
- $\mathrm{supp}(\mu)$ for the closed topological support of a Borel probability measure $\mu$.

A measure $\beta \in R$ is a *mean-preserving spread* of $\pi \in R$, written $\beta \succeq_{\mathrm{MPS}} \pi$, if $b(\beta) = b(\pi)$ and $\int_P f \, d\beta \ge \int_P f \, d\pi$ for every continuous convex function $f : P \to \mathbb{R}$.

Let $\mathcal{D}$ be the set of all functions $D : R \to [0, \infty]$ (possibly discontinuous or non-measurable) satisfying $D(\rho) = 0$ for all $\rho \in T$. For $D \in \mathcal{D}$ and $\pi \in R$:

1. Define $\Psi(D)(\pi) \in [0, \infty]$ as the infimum of
   $$D(\alpha) + \int_R D(\rho) \, d\Lambda(\rho)$$
   over all Borel probability measures $\Lambda$ on $R$ such that $\mathrm{supp}(\Lambda) \setminus T$ is finite, where $\alpha := b_\# \Lambda \in R$ is the pushforward of $\Lambda$ under $b : R \to P$ and the mixture $\beta := \int_R \rho \, d\Lambda(\rho) \in R$ satisfies $\beta \succeq_{\mathrm{MPS}} \pi$.
2. Define $\Phi(D)(\pi) := \lim_{n \to \infty} \Psi^n(D)(\pi)$ pointwise in $[0, \infty]$.
3. Define the feasible-prior set
   $$B(D) := \{b(\pi) : \pi \in R \setminus T,\ D(\pi) < \infty\} \subseteq P.$$
4. For any family $\mathcal{U}$ of relatively open subsets of $P$ with $B(D) \subseteq \bigcup \mathcal{U}$, define $D_{\mathcal{U}} \in \mathcal{D}$ by
   $$D_{\mathcal{U}}(\pi) := \begin{cases} D(\pi) & \text{if } \pi \in T \text{ or } \exists U \in \mathcal{U} \text{ with } \mathrm{supp}(\pi) \subseteq U, \\ +\infty & \text{otherwise.} \end{cases}$$
5. Define the incremental cost operator $I : \mathcal{D} \to \mathcal{D}$ by
   $$I(D)(\pi) := \sup_{\mathcal{U}} \Phi(D_{\mathcal{U}})(\pi),$$
   where the supremum ranges over all relatively open covers $\mathcal{U}$ of $B(D)$ in $P$.

**Question (FE-281):** Does $I(I(C))(\pi) = I(C)(\pi)$ hold for every finite $\Theta$ with $|\Theta| \ge 2$, every $C \in \mathcal{D}$, and every $\pi \in R$, where the outer application forms the feasible-prior set $B(I(C))$ and covers from $I(C)$?

**Answer:** **No.** For every finite $\Theta$ with $|\Theta| \ge 2$, there exist $C \in \mathcal{D}$ (even weakly lower semicontinuous) and a two-point $\pi \in R$ such that $I(C)(\pi) < I(I(C))(\pi)$.

## Argument

### 1. Foundational properties and Theorem 1 ($I(I(C)) \ge I(C)$)

We first establish the basic structural properties of $\Psi$, $\Phi$, $B(\cdot)$, and $I$.

**Lemma 1 (Atomic decomposition of admissible $\Lambda$ and continuity of $\Psi$ along decreasing sequences).**
*Let $\Lambda$ be a Borel probability measure on $R$ with $F := \mathrm{supp}(\Lambda) \setminus T$ finite.*
1. *$\Lambda(T \cup F) = 1$, and $\Lambda(\{\rho\}) > 0$ for every $\rho \in F$. Consequently, for every $D \in \mathcal{D}$, the integral $\int_R D(\rho) \, d\Lambda(\rho) = \sum_{\rho \in F} \Lambda(\{\rho\}) D(\rho) \in [0, \infty]$ is unambiguously well-defined (even if $D$ is arbitrary and non-measurable).*
2. *The mixture $\beta = \int_R \rho \, d\Lambda(\rho) \in R$ satisfies $\int_P f \, d\beta = \int_R \left(\int_P f \, d\rho\right) d\Lambda(\rho)$ for all $f \in C(P)$, and in particular $b(\beta) = b(b_\# \Lambda) = b(\alpha)$.*
3. *For every $D \in \mathcal{D}$: $\Psi(D) \in \mathcal{D}$, $\Psi(D) \le D$, $\Psi$ is pointwise monotone ($D_1 \le D_2 \implies \Psi(D_1) \le \Psi(D_2)$), and $\beta \succeq_{\mathrm{MPS}} \pi \implies \Psi(D)(\pi) \le D(\beta)$. Hence $D \ge \Psi(D) \ge \Psi^2(D) \ge \dots$, so $\Phi(D) = \inf_{n \ge 0} \Psi^n(D)$ exists pointwise in $[0, \infty]$, belongs to $\mathcal{D}$, and is monotone in $D$.*
4. *If $(D_n)_{n \ge 0}$ is a pointwise nonincreasing sequence in $\mathcal{D}$ with pointwise limit $D_\infty \in \mathcal{D}$, then $\Psi(D_\infty) = \inf_{n \ge 0} \Psi(D_n)$. In particular, $\Psi(\Phi(D)) = \Phi(D)$ and $\Phi(\Phi(D)) = \Phi(D)$ for every $D \in \mathcal{D}$.*

*Proof.*
(1) Since $P$ is compact metrizable, $R$ with the weak topology is compact metrizable and hence second-countable. Thus $R \setminus \mathrm{supp}(\Lambda)$, being a union of open sets of $\Lambda$-measure $0$, is a countable union of such sets and has $\Lambda$-measure $0$; hence $\Lambda(\mathrm{supp}(\Lambda)) = 1$. Since $p \mapsto \delta_p$ is continuous from compact $P$ into Hausdorff $R$, $T$ is compact and hence closed in $R$. Because $\mathrm{supp}(\Lambda) \subseteq T \cup F$, we have $\Lambda(T \cup F) = 1$. For each $\rho \in F$, the set $T \cup (F \setminus \{\rho\})$ is closed (union of closed $T$ and a finite set) and misses $\rho$, so $V_\rho := R \setminus (T \cup (F \setminus \{\rho\}))$ is an open neighborhood of $\rho \in \mathrm{supp}(\Lambda)$. By definition of topological support, $\Lambda(V_\rho) > 0$, and $V_\rho \cap (T \cup F) = \{\rho\}$ yields $\Lambda(\{\rho\}) = \Lambda(V_\rho) > 0$. Since $D = 0$ on $T$ and $\Lambda(R \setminus (T \cup F)) = 0$, $D$ equals $\sum_{\rho \in F} D(\rho)\mathbf{1}_{\{\rho\}}$ $\Lambda$-almost everywhere, giving $\int_R D \, d\Lambda = \sum_{\rho \in F} \Lambda(\{\rho\}) D(\rho) \in [0, \infty]$.

(2) For each $f \in C(P)$, the map $\rho \mapsto \int_P f \, d\rho$ is continuous and bounded on $R$, so $f \mapsto \int_R (\int_P f \, d\rho) \, d\Lambda(\rho)$ is a positive normalized linear functional on $C(P)$, uniquely represented by $\beta \in R$. Applying this to each coordinate projection $p \mapsto p(\theta)$ gives
$$b(\beta)(\theta) = \int_R b(\rho)(\theta) \, d\Lambda(\rho) = \int_P p(\theta) \, d(b_\# \Lambda)(p) = b(\alpha)(\theta).$$

(3) If $\pi = \delta_p \in T$, taking $\Lambda = \delta_{\delta_p}$ yields $\alpha = \beta = \delta_p$ and cost $0$, so $\Psi(D)(\delta_p) = 0$. For any $\pi \in R$ and any $\beta \succeq_{\mathrm{MPS}} \pi$, let $\Lambda := (\delta_\cdot)_\# \beta$ be the pushforward of $\beta$ under $p \mapsto \delta_p$. Then $\mathrm{supp}(\Lambda) \subseteq T$, so $\mathrm{supp}(\Lambda) \setminus T = \emptyset$ is finite, $\alpha = \beta$, the mixture is $\beta \succeq_{\mathrm{MPS}} \pi$, and $\int_R D \, d\Lambda = 0$, giving $\Psi(D)(\pi) \le D(\beta)$. Taking $\beta = \pi$ gives $\Psi(D) \le D$. Monotonicity of $\Psi$ is immediate from the definition, so $(\Psi^n(D))_{n \ge 0}$ is pointwise nonincreasing and converges pointwise to $\Phi(D) = \inf_{n \ge 0} \Psi^n(D) \in \mathcal{D}$, which is monotone in $D$.

(4) Fix $\pi \in R$ and an admissible $\Lambda$ for $\pi$ with $F = \mathrm{supp}(\Lambda) \setminus T$ finite and $w_\rho := \Lambda(\{\rho\}) > 0$ for $\rho \in F$. Because $F$ is finite and $D_n \searrow D_\infty$ pointwise,
$$\inf_{n \ge 0}\left(D_n(\alpha) + \sum_{\rho \in F} w_\rho D_n(\rho)\right) = D_\infty(\alpha) + \sum_{\rho \in F} w_\rho D_\infty(\rho)$$
in $[0, \infty]$: indeed, if any term on the right is $+\infty$, the corresponding sequence is identically $+\infty$ so both sides equal $+\infty$; otherwise all finitely many terms are eventually finite and decrease to their limits, so the infimum of the finite sum equals the sum of the infima. Taking the infimum over all admissible $\Lambda$ and exchanging $\inf_\Lambda \inf_n = \inf_n \inf_\Lambda$ yields $\Psi(D_\infty)(\pi) = \inf_{n \ge 0} \Psi(D_n)(\pi)$. Setting $D_n := \Psi^n(D)$ gives $\Psi(\Phi(D)) = \inf_{n \ge 0} \Psi^{n+1}(D) = \Phi(D)$, and iterating yields $\Phi(\Phi(D)) = \Phi(D)$. $\blacksquare$

**Theorem 1 (Universal one-sided inequality and feasible-prior preservation).**
*For every finite $\Theta$ with $|\Theta| \ge 2$ and every $D, C \in \mathcal{D}$:*
1. *$B(\Psi(D)) = B(\Phi(D)) = B(D)$.*
2. *For every open cover $\mathcal{U}$ of $B(C)$, $B(I(C)) \subseteq B(\Phi(C_{\mathcal{U}})) = B(C_{\mathcal{U}}) \subseteq B(C)$.*
3. *$\Psi(I(C)) = I(C)$ and $\Phi(I(C)) = I(C)$.*
4. *$I(I(C))(\pi) \ge I(C)(\pi)$ for every $\pi \in R$.*

*Proof.*
(1) Since $\Phi(D) \le \Psi(D) \le D$, we immediately have $B(D) \subseteq B(\Psi(D)) \subseteq B(\Phi(D))$. For the reverse inclusion, suppose $q \notin B(D)$ and $\sigma \in R \setminus T$ satisfies $b(\sigma) = q$. We claim $\Psi(D)(\sigma) = +\infty$. Suppose for contradiction that $\Psi(D)(\sigma) < \infty$; then there exists an admissible $\Lambda$ for $\sigma$ with $\alpha = b_\# \Lambda$, $\beta = \int_R \rho \, d\Lambda(\rho) \succeq_{\mathrm{MPS}} \sigma$, and $D(\alpha) + \sum_{\rho \in F} \Lambda(\{\rho\}) D(\rho) < \infty$, where $F = \mathrm{supp}(\Lambda) \setminus T$. By Lemma 1(2), $b(\alpha) = b(\beta) = b(\sigma) = q \notin B(D)$. Since $D(\alpha) < \infty$, we cannot have $\alpha \notin T$, so $\alpha = \delta_q$. Because $b : R \to P$ is continuous, the fiber $S_q := b^{-1}(\{q\})$ is closed in $R$ and satisfies $\Lambda(S_q) = \alpha(\{q\}) = 1$, whence $\mathrm{supp}(\Lambda) \subseteq S_q$. If $F \neq \emptyset$, pick $\rho \in F$: then $\rho \notin T$, $b(\rho) = q \notin B(D)$ so $D(\rho) = +\infty$, and $\Lambda(\{\rho\}) > 0$ by Lemma 1(1), contradicting finiteness of the sum. Thus $F = \emptyset$, so $\mathrm{supp}(\Lambda) \subseteq T \cap S_q = \{\delta_q\}$, giving $\Lambda = \delta_{\delta_q}$ and $\beta = \delta_q$. Applying $\delta_q \succeq_{\mathrm{MPS}} \sigma$ to the continuous convex function $p \mapsto \|p - q\|_2^2$ gives
$$0 = \int_P \|p - q\|_2^2 \, d\delta_q(p) \ge \int_P \|p - q\|_2^2 \, d\sigma(p) \ge 0.$$
Since $\|p - q\|_2^2 > 0$ for $p \neq q$, this forces $\sigma(\{q\}) = 1$, i.e. $\sigma = \delta_q \in T$, a contradiction. Therefore $B(\Psi(D)) = B(D)$. By induction, $B(\Psi^n(D)) = B(D)$ for all $n \ge 0$: if $q \notin B(D)$ and $\sigma \notin T$ has $b(\sigma) = q$, then $\Psi^n(D)(\sigma) = +\infty$ for every $n$, so $\Phi(D)(\sigma) = \lim_{n \to \infty} \Psi^n(D)(\sigma) = +\infty$. Thus $B(\Phi(D)) = B(D)$.

(2) For any open cover $\mathcal{U}$ of $B(C)$, we have $C \le C_{\mathcal{U}}$ and $\Phi(C_{\mathcal{U}}) \le I(C)$, which together with (1) gives $B(I(C)) \subseteq B(\Phi(C_{\mathcal{U}})) = B(C_{\mathcal{U}}) \subseteq B(C)$.

(3) For every open cover $\mathcal{U}$ of $B(C)$, $\Phi(C_{\mathcal{U}}) \le I(C)$, so by Lemma 1(3)–(4),
$$\Phi(C_{\mathcal{U}}) = \Psi(\Phi(C_{\mathcal{U}})) \le \Psi(I(C)).$$
Taking the supremum over all open covers $\mathcal{U}$ of $B(C)$ gives $I(C) \le \Psi(I(C))$. Together with $\Psi(I(C)) \le I(C)$ from Lemma 1(3), this yields $\Psi(I(C)) = I(C)$ and hence $\Phi(I(C)) = I(C)$.

(4) The singleton family $\mathcal{V}_0 := \{P\}$ is a relatively open cover of $B(I(C))$ satisfying $I(C)_{\mathcal{V}_0} = I(C)$. By definition of $I$ and part (3),
$$I(I(C)) \ge \Phi(I(C)_{\mathcal{V}_0}) = \Phi(I(C)) = I(C). \qquad \blacksquare$$

### 2. Convex-potential lower bounds and finite-time random-walk upper bounds

Two elementary lemmas drive all three disproofs below.

**Lemma 2 (Convex-potential functionals $J_g$ and the infinite-cost barrier corollary).**
*For any continuous convex function $g : P \to \mathbb{R}$, define $J_g(\rho) := \int_P g \, d\rho - g(b(\rho))$.*
1. *$J_g \in \mathcal{D}$, $\Psi(J_g) = J_g$, and $\Phi(J_g) = J_g$.*
2. *(Finite lower bound) If $D \in \mathcal{D}$ satisfies $D \ge J_g$ pointwise on $R$, then $\Phi(D) \ge J_g$ pointwise on $R$.*
3. *(Infinite-cost barrier) If $D \in \mathcal{D}$ satisfies the implication $D(\rho) < \infty \implies J_g(\rho) = 0$ for all $\rho \in R$, then $\Phi(D)(\pi) = +\infty$ for every $\pi \in R$ with $J_g(\pi) > 0$.*

*Proof.*
(1) By Jensen's inequality, $J_g(\rho) \in [0, \infty)$ and $J_g = 0$ on $T$. Fix $\pi \in R$ and any admissible $\Lambda$ for $\pi$ with $\alpha = b_\# \Lambda$ and $\beta = \int_R \rho \, d\Lambda(\rho) \succeq_{\mathrm{MPS}} \pi$. Since $g \in C(P)$, $\rho \mapsto \int_P g \, d\rho$ and $\rho \mapsto g(b(\rho))$ are continuous and bounded on $R$, so by Lemma 1(2),
$$\begin{aligned}
J_g(\alpha) + \int_R J_g(\rho) \, d\Lambda(\rho)
&= \left(\int_R g(b(\rho)) \, d\Lambda(\rho) - g(b(\alpha))\right) + \int_R \left(\int_P g \, d\rho - g(b(\rho))\right) d\Lambda(\rho) \\
&= \int_P g \, d\beta - g(b(\beta)) = J_g(\beta).
\end{aligned}$$
Since $\beta \succeq_{\mathrm{MPS}} \pi$ and $g$ is continuous and convex, $b(\beta) = b(\pi)$ and $\int_P g \, d\beta \ge \int_P g \, d\pi$, so $J_g(\beta) \ge J_g(\pi)$. Taking the infimum over admissible $\Lambda$ yields $\Psi(J_g) \ge J_g$. Together with $\Psi(J_g) \le J_g$, this gives $\Psi(J_g) = J_g$ and $\Phi(J_g) = J_g$.

(2) Immediate from (1) and monotonicity of $\Phi$ (Lemma 1(3)).

(3) Under the hypothesis, for every real scalar $M > 0$ and every $\rho \in R$: if $D(\rho) < \infty$ then $J_g(\rho) = 0$ so $J_{M g}(\rho) = M J_g(\rho) = 0 \le D(\rho)$; if $D(\rho) = +\infty$ then $J_{M g}(\rho) \le +\infty = D(\rho)$. Applying (2) to the continuous convex function $M g$ gives $\Phi(D)(\pi) \ge M J_g(\pi)$ for every $M > 0$. Whenever $J_g(\pi) > 0$, letting $M \to \infty$ forces $\Phi(D)(\pi) = +\infty$. $\blacksquare$

**Lemma 3 (Elementary absorbing random walk: explicit finite-time absorption, $\Psi$-cost bound, and MPS domination).**
*Let $q_0, q_1, \dots, q_N \in P$ be equally spaced collinear points $q_j = q_0 + j v$ ($v \in \mathbb{R}^\Theta \setminus \{0\}$, $N \ge 2$), and fix an interior starting index $j_0 \in \{1, \dots, N - 1\}$. Define recursively the distributions $\beta_n = \sum_{j=0}^N p_n(j) \delta_{q_j} \in R$ by $p_0(j) = \mathbf{1}_{j = j_0}$ and, for every $n \ge 0$,*
$$\beta_{n+1} := \sum_{j=0}^N p_n(j) K(q_j), \qquad K(q_j) := \begin{cases} \delta_{q_j} & \text{if } j \in \{0, N\}, \\ \rho_j := \tfrac{1}{2}\delta_{q_{j-1}} + \tfrac{1}{2}\delta_{q_{j+1}} & \text{if } 1 \le j \le N - 1. \end{cases}$$
*Then:*
1. *(Exact conservation and absorption rate) For all $n \ge 0$, $\sum_{j=0}^N p_n(j) = 1$, $\sum_{j=0}^N j p_n(j) = j_0$ (so $b(\beta_n) = q_{j_0}$), and the interior mass $r_n := \sum_{j=1}^{N-1} p_n(j)$ is nonincreasing and satisfies, for every $K \ge 1$,*
   $$r_K < \frac{N^2}{K}, \qquad p_K(N) > \frac{j_0}{N} - \frac{N^2}{K}, \qquad p_K(0) > \frac{N - j_0}{N} - \frac{N^2}{K}.$$
   *Moreover, if $N = 2 j_0$ then $p_K(0) = p_K(N) = \frac{1 - r_K}{2} > \frac{1}{2} - \frac{N^2}{2K}$.*
2. *(Cost bound under $\Psi^n$) Let $D \in \mathcal{D}$ and let $G : P \to \mathbb{R}$ be continuous and convex. If $D(\rho_j) \le J_G(\rho_j)$ for all $1 \le j \le N - 1$, then for every $n \ge 0$,*
   $$\Psi^n(D)(\beta_n) \le J_G(\beta_n) \le J_G\!\left(\frac{N - j_0}{N}\delta_{q_0} + \frac{j_0}{N}\delta_{q_N}\right).$$
3. *(Exact MPS domination of a two-point target) Let $\pi = (1 - \lambda)\delta_{q_A} + \lambda \delta_{q_B}$ where $q_A = q_0 + t_A v$, $q_B = q_0 + t_B v$, $0 \le t_A < j_0 < t_B \le N$, and $(1 - \lambda) t_A + \lambda t_B = j_0$ with $\lambda \in (0, 1)$. If $p_K(N) \ge \lambda$, then $\beta_K \succeq_{\mathrm{MPS}} \pi$, and hence $\Phi(D)(\pi) \le \Psi^{K+1}(D)(\pi) \le \Psi^K(D)(\beta_K)$.*

*Proof.*
(1) By definition of $\beta_{n+1}$, for every function $\phi : \{0, \dots, N\} \to \mathbb{R}$,
$$\sum_{j=0}^N \phi(j) p_{n+1}(j) = \phi(0) p_n(0) + \phi(N) p_n(N) + \sum_{j=1}^{N-1} \frac{\phi(j-1) + \phi(j+1)}{2} p_n(j).$$
Taking $\phi(j) \equiv 1$ and $\phi(j) = j$ proves by induction that $\sum_j p_n(j) = 1$ and $\sum_j j p_n(j) = j_0$, so $b(\beta_n) = q_0 + j_0 v = q_{j_0}$. Since $p_{n+1}(0) = p_n(0) + \frac{1}{2} p_n(1) \ge p_n(0)$ and $p_{n+1}(N) = p_n(N) + \frac{1}{2} p_n(N-1) \ge p_n(N)$, the interior mass $r_n = 1 - p_n(0) - p_n(N)$ is nonincreasing in $n$. Taking $\phi(j) = j^2$ gives $\frac{(j-1)^2 + (j+1)^2}{2} - j^2 = 1$ for $1 \le j \le N-1$, hence
$$\sum_{j=0}^N j^2 p_{n+1}(j) - \sum_{j=0}^N j^2 p_n(j) = r_n.$$
Summing from $n = 0$ to $K - 1$ and using monotonicity of $r_n$ yields
$$K r_K \le \sum_{n=0}^{K-1} r_n = \sum_{j=0}^N j^2 p_K(j) - j_0^2 \le N^2 - j_0^2 < N^2 \implies r_K < \frac{N^2}{K}.$$
Therefore
$$j_0 = \sum_{j=0}^N j p_K(j) = N p_K(N) + \sum_{j=1}^{N-1} j p_K(j) \le N p_K(N) + N r_K \implies p_K(N) \ge \frac{j_0}{N} - r_K > \frac{j_0}{N} - \frac{N^2}{K}.$$
Reversing indices $j \mapsto N - j$ yields $p_K(0) > \frac{N - j_0}{N} - \frac{N^2}{K}$. When $N = 2 j_0$, symmetry gives $p_K(0) = p_K(N) = \frac{1 - r_K}{2} > \frac{1}{2} - \frac{N^2}{2K}$.

(2) We prove $\Psi^n(D)(\beta_n) \le J_G(\beta_n)$ by induction on $n \ge 0$. For $n = 0$, $\beta_0 = \delta_{q_{j_0}} \in T$, so $\Psi^0(D)(\beta_0) = D(\beta_0) = 0 = J_G(\beta_0)$. For the inductive step, form the finitely supported law $\Lambda_n := \sum_{j=0}^N p_n(j) \delta_{K(q_j)}$ on $R$. Its support is finite, its first-round law is $b_\# \Lambda_n = \sum_{j=0}^N p_n(j) \delta_{q_j} = \beta_n$, and its terminal mixture is $\int_R \rho \, d\Lambda_n(\rho) = \beta_{n+1} \succeq_{\mathrm{MPS}} \beta_{n+1}$. Since $\Psi^n(D) \le D$ and $D(\delta_{q_0}) = D(\delta_{q_N}) = 0 = J_G(\delta_{q_0}) = J_G(\delta_{q_N})$, the induction hypothesis, the step bound $D(\rho_j) \le J_G(\rho_j)$, and exact additivity of $J_G$ (Lemma 2(1)) give
$$\begin{aligned}
\Psi^{n+1}(D)(\beta_{n+1})
&\le \Psi^n(D)(\beta_n) + \sum_{j=0}^N p_n(j) \Psi^n(D)(K(q_j)) \\
&\le J_G(\beta_n) + \sum_{j=1}^{N-1} p_n(j) D(\rho_j) \\
&\le J_G(\beta_n) + \sum_{j=0}^N p_n(j) J_G(K(q_j)) = J_G(\beta_{n+1}).
\end{aligned}$$
For the final inequality, each $q_j = \frac{N - j}{N} q_0 + \frac{j}{N} q_N$ satisfies $G(q_j) \le \frac{N - j}{N} G(q_0) + \frac{j}{N} G(q_N)$ by convexity of $G$; summing against $p_n(j)$ and using $\sum_j j p_n(j) = j_0$ yields $\int_P G \, d\beta_n \le \frac{N - j_0}{N} G(q_0) + \frac{j_0}{N} G(q_N)$, and subtracting $G(q_{j_0})$ gives the bound.

(3) Suppose $p_K(N) \ge \lambda$. Then $\beta_K$ decomposes as the convex combination
$$\beta_K = \lambda \delta_{q_N} + (1 - \lambda)\nu, \qquad \nu := \frac{1}{1 - \lambda}\left(\beta_K - \lambda \delta_{q_N}\right) \in R.$$
Writing $b(\nu) = q_0 + s v$ (since $\mathrm{supp}(\nu) \subseteq [q_0, q_N]$), mean preservation gives $\lambda N + (1 - \lambda) s = j_0 = \lambda t_B + (1 - \lambda) t_A$, so
$$s = t_A - \frac{\lambda}{1 - \lambda}(N - t_B) \le t_A < t_B \le N.$$
Now let $f : P \to \mathbb{R}$ be any continuous convex function, set $\tilde{f}(t) := f(q_0 + t v)$ on $[0, N]$ (continuous and convex), and let $L(t) := \tilde{f}(t_A) + \frac{\tilde{f}(t_B) - \tilde{f}(t_A)}{t_B - t_A}(t - t_A)$ be the affine secant through $(t_A, \tilde{f}(t_A))$ and $(t_B, \tilde{f}(t_B))$. By convexity of $\tilde{f}$, $\tilde{f}(t) \ge L(t)$ for every $t \in [0, t_A] \cup [t_B, N]$ (writing $t_A$ as a convex combination of $t$ and $t_B$ when $t \le t_A$, and $t_B$ as a convex combination of $t_A$ and $t$ when $t \ge t_B$). Applying Jensen's inequality to $\nu$ and then $\tilde{f}(s) \ge L(s)$ and $\tilde{f}(N) \ge L(N)$ yields
$$\begin{aligned}
\int_P f \, d\beta_K
&= \lambda \tilde{f}(N) + (1 - \lambda)\int_P f \, d\nu \\
&\ge \lambda \tilde{f}(N) + (1 - \lambda)\tilde{f}(s) \\
&\ge \lambda L(N) + (1 - \lambda) L(s) = L(j_0) = \lambda L(t_B) + (1 - \lambda) L(t_A) = \int_P f \, d\pi.
\end{aligned}$$
Since also $b(\beta_K) = q_{j_0} = b(\pi)$, we have $\beta_K \succeq_{\mathrm{MPS}} \pi$. Finally, Lemma 1(3) gives $\Phi(D)(\pi) \le \Psi^{K+1}(D)(\pi) \le \Psi^K(D)(\beta_K)$. $\blacksquare$

### 3. Theorem 2: Primary disproof for every $|\Theta| \ge 2$

Fix any finite $\Theta$ with $|\Theta| \ge 2$, and choose two distinct states $\theta_1, \theta_2 \in \Theta$. Write $e_\theta := \delta_\theta \in P$ for each vertex of $P$, $e_1 := e_{\theta_1}$, $e_2 := e_{\theta_2}$, $p_1 := p(\theta_1)$ for $p \in P$, and $b_1(\rho) := b(\rho)(\theta_1)$ for $\rho \in R$. Define the first-coordinate variance
$$\mathrm{Var}_1(\rho) := \int_P \bigl(p_1 - b_1(\rho)\bigr)^2 \, d\rho(p) = J_{p_1^2}(\rho).$$
For every $q \in P$ with $q_1 = \frac{1}{2}$, define $\tilde{q} := 2 q - e_1$; then $\tilde{q}(\theta_1) = 0$ and $\tilde{q}(\theta) = 2 q(\theta) \ge 0$ for $\theta \neq \theta_1$ with $\sum_{\theta \in \Theta} \tilde{q}(\theta) = 2(1 - \frac{1}{2}) = 1$, so $\tilde{q} \in P \setminus \{e_1\}$, and the two-point law
$$\rho^*_q := \frac{1}{2}\delta_{e_1} + \frac{1}{2}\delta_{\tilde{q}} \in R \setminus T$$
satisfies $b(\rho^*_q) = q$ and $e_1 \in \mathrm{supp}(\rho^*_q)$. Let $S^* := \{\rho^*_q : q \in P,\ q_1 = \frac{1}{2}\}$.

Define $C \in \mathcal{D}$ by
$$C(\rho) := \begin{cases}
0 & \text{if } \rho \in T, \\
\mathrm{Var}_1(\rho) & \text{if } \rho \notin T \text{ and } b_1(\rho) \neq \tfrac{1}{2}, \\
1 & \text{if } \rho \in S^*, \\
+\infty & \text{if } \rho \notin T \cup S^* \text{ and } b_1(\rho) = \tfrac{1}{2}.
\end{cases}$$
Embed $[0, 1]$ into the edge $[e_2, e_1] \subseteq P$ via $q(t) := t e_1 + (1 - t) e_2$, and set
$$\pi := \frac{2}{3}\delta_{q(1/4)} + \frac{1}{3}\delta_{q(3/4)} \in R \setminus T.$$

**Theorem 2 (Primary disproof).**
*For the cost $C$ and two-point law $\pi$ above,*
$$I(C)(\pi) = \frac{1}{18}, \qquad I(I(C))(\pi) = +\infty.$$

*Proof.*
**Step 1: Identify $B(C)$.**
No vertex $e_\theta$ belongs to $B(C)$: if $\rho \in R$ has $b(\rho) = e_\theta$, then $\int_P (1 - p(\theta)) \, d\rho(p) = 0$ with $1 - p(\theta) \ge 0$, forcing $\rho = \delta_{e_\theta} \in T$. Conversely, let $q \in P \setminus \{e_\theta : \theta \in \Theta\}$. If $q_1 = \frac{1}{2}$, then $\rho^*_q \notin T$ has $b(\rho^*_q) = q$ and $C(\rho^*_q) = 1 < \infty$. If $q_1 \neq \frac{1}{2}$, since $q$ is not a vertex it is a nontrivial convex combination of vertices, so $\rho := \sum_{\theta \in \Theta} q(\theta)\delta_{e_\theta} \notin T$ has $b(\rho) = q$ and $C(\rho) = \mathrm{Var}_1(\rho) \le \frac{1}{4} < \infty$. Therefore
$$B(C) = P \setminus \{e_\theta : \theta \in \Theta\}.$$

**Step 2: Exclude the hyperplane $\{p_1 = \frac{1}{2}\}$ from $B(I(C))$ and prove $I(C)(\pi) \ge \frac{1}{18}$.**
Consider the single-set relatively open cover $\mathcal{U}_0 := \{P \setminus \{e_1\}\}$ of $B(C)$ (valid since $e_1 \notin B(C)$). For every $q \in P$ with $q_1 = \frac{1}{2}$, $e_1 \in \mathrm{supp}(\rho^*_q)$, so $\mathrm{supp}(\rho^*_q) \not\subseteq P \setminus \{e_1\}$ and hence $C_{\mathcal{U}_0}(\rho^*_q) = +\infty$. Thus $C_{\mathcal{U}_0}(\rho) = +\infty$ for every $\rho \notin T$ with $b_1(\rho) = \frac{1}{2}$. By Theorem 1(2),
$$B(I(C)) \subseteq B(C_{\mathcal{U}_0}) \subseteq \left\{p \in P : p_1 \neq \tfrac{1}{2}\right\}.$$
Moreover, $C_{\mathcal{U}_0}(\rho) \ge \mathrm{Var}_1(\rho) = J_{p_1^2}(\rho)$ for every $\rho \in R$ (checking $\rho \in T$, $b_1(\rho) \neq \frac{1}{2}$, and $b_1(\rho) = \frac{1}{2}$ separately). By Lemma 2(2),
$$I(C)(\pi) \ge \Phi(C_{\mathcal{U}_0})(\pi) \ge J_{p_1^2}(\pi) = \mathrm{Var}_1(\pi) = \frac{2}{3}\cdot\frac{1}{3}\cdot\left(\frac{3}{4} - \frac{1}{4}\right)^2 = \frac{1}{18}.$$

**Step 3: Prove $I(I(C))(\pi) = +\infty$.**
Let $E := I(C)$. By Step 2, the two relatively open sets
$$V_1 := \left\{p \in P : p_1 < \tfrac{1}{2}\right\}, \qquad V_2 := \left\{p \in P : p_1 > \tfrac{1}{2}\right\}$$
form an open cover $\mathcal{V} := \{V_1, V_2\}$ of $B(E)$. Consider the continuous convex function $g(p) := \max(p_1 - \frac{1}{2}, 0)$ on $P$. For any $\rho \in R$ with $E_{\mathcal{V}}(\rho) < \infty$:
- if $\rho \in T$, then $J_g(\rho) = 0$;
- if $\mathrm{supp}(\rho) \subseteq V_1$, then $g \equiv 0$ on $\mathrm{supp}(\rho)$ and $b_1(\rho) < \frac{1}{2}$, so $J_g(\rho) = 0$;
- if $\mathrm{supp}(\rho) \subseteq V_2$, then $g(p) = p_1 - \frac{1}{2}$ is affine on $\mathrm{supp}(\rho)$ and $b_1(\rho) > \frac{1}{2}$, so $J_g(\rho) = 0$.

Meanwhile, $b_1(\pi) = \frac{2}{3}\cdot\frac{1}{4} + \frac{1}{3}\cdot\frac{3}{4} = \frac{5}{12} < \frac{1}{2}$, so $g(b(\pi)) = 0$, whereas
$$J_g(\pi) = \frac{2}{3} g(q(1/4)) + \frac{1}{3} g(q(3/4)) - 0 = \frac{1}{3}\left(\frac{3}{4} - \frac{1}{2}\right) = \frac{1}{12} > 0.$$
By Lemma 2(3) applied to $D = E_{\mathcal{V}}$, we conclude that $\Phi(E_{\mathcal{V}})(\pi) = +\infty$, and therefore
$$I(I(C))(\pi) = I(E)(\pi) \ge \Phi(E_{\mathcal{V}})(\pi) = +\infty.$$

**Step 4: Prove $I(C)(\pi) \le \frac{1}{18}$.**
Let $\mathcal{U}$ be any relatively open cover of $B(C) = P \setminus \{e_\theta : \theta \in \Theta\}$. The compact line segment
$$S := \left\{q(t) : t \in \left[\tfrac{7}{36}, \tfrac{29}{36}\right]\right\}$$
lies inside $B(C) \subseteq \bigcup \mathcal{U}$ because $0 < t < 1$ implies $q(t)$ is not a vertex. By the Lebesgue number lemma on the compact metric space $S$ (under the Euclidean metric on $P$), there exists $\delta > 0$ such that every subset of $S$ of Euclidean diameter at most $\delta$ is contained in a single member of $\mathcal{U}$.

For any integer $M \ge 1$ sufficiently large that
$$h := \frac{1}{6(2M + 1)} \le \frac{\delta}{2\sqrt{2}},$$
set $L := 2M + 2$, $R_0 := 4M + 3$, $N := L + R_0 = 6M + 5$, and define the equally spaced grid points $q_j := q(x_j)$ for $j = 0, 1, \dots, N$, where
$$x_j := \frac{5}{12} + (j - L) h = \left(\frac{1}{4} - h\right) + j h.$$
Check the exact grid properties:
- $x_0 = \frac{1}{4} - h \ge \frac{1}{4} - \frac{1}{18} = \frac{7}{36}$ and $x_N = \frac{3}{4} + h \le \frac{3}{4} + \frac{1}{18} = \frac{29}{36}$, so every $q_j \in S$;
- $x_L = \frac{5}{12}$ (so $q_L = q(5/12) = b(\pi)$);
- $x_j = \frac{1}{2} \iff (j - L) h = \frac{1}{12} = (M + \frac{1}{2}) h \iff j = L + M + \frac{1}{2} \notin \mathbb{Z}$, so **no** grid point has $x_j = \frac{1}{2}$ (indeed $x_{L+M} = \frac{1}{2} - \frac{h}{2}$ and $x_{L+M+1} = \frac{1}{2} + \frac{h}{2}$);
- for every $1 \le j \le N - 1$, the symmetric step $\rho_j = \frac{1}{2}\delta_{q_{j-1}} + \frac{1}{2}\delta_{q_{j+1}}$ has $b_1(\rho_j) = x_j \neq \frac{1}{2}$ and $\mathrm{diam}_2(\mathrm{supp}(\rho_j)) = \|q_{j+1} - q_{j-1}\|_2 = 2\sqrt{2} h \le \delta$, so $\mathrm{supp}(\rho_j) \subseteq U$ for some $U \in \mathcal{U}$, whence $C_{\mathcal{U}}(\rho_j) = C(\rho_j) = \mathrm{Var}_1(\rho_j) = J_{p_1^2}(\rho_j)$.

Run the absorbing walk of Lemma 3 starting at $j_0 = L$ for $K := 3 N^3$ steps. By Lemma 3(1),
$$p_K(N) > \frac{L}{N} - \frac{N^2}{K} = \frac{2M + 2}{6M + 5} - \frac{1}{3(6M + 5)} = \frac{6M + 6 - 1}{3(6M + 5)} = \frac{1}{3}.$$
Since $q(1/4) = q_1$ ($t_A = 1$) and $q(3/4) = q_{N-1}$ ($t_B = N - 1$) satisfy $\frac{2}{3} t_A + \frac{1}{3} t_B = \frac{2 + 6M + 4}{3} = 2M + 2 = L$, Lemma 3(2)–(3) with $G(p) = p_1^2$ yields
$$\begin{aligned}
\Phi(C_{\mathcal{U}})(\pi)
&\le \Psi^{K+1}(C_{\mathcal{U}})(\pi) \le \Psi^K(C_{\mathcal{U}})(\beta_K) \\
&\le \mathrm{Var}_1\!\left(\frac{R_0}{N}\delta_{q(1/4 - h)} + \frac{L}{N}\delta_{q(3/4 + h)}\right) \\
&= \left(\frac{5}{12} - \left(\frac{1}{4} - h\right)\right)\left(\left(\frac{3}{4} + h\right) - \frac{5}{12}\right) = \left(\frac{1}{6} + h\right)\left(\frac{1}{3} + h\right) = \frac{1}{18} + \frac{h}{2} + h^2.
\end{aligned}$$
Since $M$ can be taken arbitrarily large (sending $h \to 0^+$) for fixed $\mathcal{U}$, we obtain $\Phi(C_{\mathcal{U}})(\pi) \le \frac{1}{18}$ for every open cover $\mathcal{U}$ of $B(C)$, so $I(C)(\pi) \le \frac{1}{18}$. Combining with Step 2 yields $I(C)(\pi) = \frac{1}{18}$. $\blacksquare$

### 4. Theorem 3: Weakly lower semicontinuous costs still fail idempotence

The cost $C$ in Theorem 2 is discontinuous at $\{b_1(\rho) = \frac{1}{2}\} \setminus (T \cup S^*)$. One might ask whether requiring weak lower semicontinuity of $C$ on $R$ restores $I(I(C)) = I(C)$. It does not.

For any finite $\Theta$ with $|\Theta| \ge 2$, let $\mathrm{Var}(\rho) := \int_P \|p - b(\rho)\|_2^2 \, d\rho(p)$ be the full Euclidean variance on $P \subset \mathbb{R}^\Theta$. Notice that $\mathrm{Var}(\rho) > 0$ for every $\rho \in R \setminus T$, and $\mathrm{Var} : R \to [0, 2]$ is weakly continuous. With $S^* = \{\rho^*_q : q \in P,\ q_1 = \frac{1}{2}\}$ as in Theorem 2, define $C_{\mathrm{lsc}} \in \mathcal{D}$ by
$$C_{\mathrm{lsc}}(\rho) := \begin{cases}
0 & \text{if } \rho \in T, \\
\dfrac{\mathrm{Var}(\rho)}{\sqrt{|b_1(\rho) - \tfrac{1}{2}|}} & \text{if } \rho \notin T \text{ and } b_1(\rho) \neq \tfrac{1}{2}, \\
1 & \text{if } \rho \in S^*, \\
+\infty & \text{if } \rho \notin T \cup S^* \text{ and } b_1(\rho) = \tfrac{1}{2}.
\end{cases}$$

**Theorem 3 (Weakly lower semicontinuous disproof).**
*$C_{\mathrm{lsc}} : R \to [0, \infty]$ is weakly lower semicontinuous on $R$, and for $\pi = \frac{2}{3}\delta_{q(1/4)} + \frac{1}{3}\delta_{q(3/4)}$,*
$$0 < I(C_{\mathrm{lsc}})(\pi) < 4, \qquad I(I(C_{\mathrm{lsc}}))(\pi) = +\infty.$$

*Proof.*
**Step 1: Weak lower semicontinuity.**
Since $R$ is metrizable, it suffices to verify $C_{\mathrm{lsc}}(\rho) \le \liminf_{n \to \infty} C_{\mathrm{lsc}}(\rho_n)$ whenever $\rho_n \to \rho$ weakly in $R$. First note that $q \mapsto \rho^*_q = \frac{1}{2}\delta_{e_1} + \frac{1}{2}\delta_{2q - e_1}$ is continuous on the compact set $\{q \in P : q_1 = \frac{1}{2}\}$, so $S^*$ is compact and hence closed in $R$.
- If $\rho \in T$: $C_{\mathrm{lsc}}(\rho) = 0 \le \liminf C_{\mathrm{lsc}}(\rho_n)$.
- If $\rho \notin T$ and $b_1(\rho) \neq \frac{1}{2}$: since $T$ is closed and $b_1$ is continuous, for all large $n$ we have $\rho_n \notin T$ and $b_1(\rho_n) \neq \frac{1}{2}$, so continuity of $\mathrm{Var}$ and $b_1$ gives $C_{\mathrm{lsc}}(\rho_n) \to C_{\mathrm{lsc}}(\rho)$.
- If $\rho \in S^*$: then $b_1(\rho) = \frac{1}{2}$ and $\mathrm{Var}(\rho) = \frac{1}{4}\|e_1 - \tilde{q}\|_2^2 \ge \frac{1}{4}(1 - 0)^2 = \frac{1}{4}$. For all large $n$, $\rho_n \notin T$, $\mathrm{Var}(\rho_n) \ge \frac{1}{8}$, and $|b_1(\rho_n) - \frac{1}{2}| \le \frac{1}{64}$; hence if $b_1(\rho_n) \neq \frac{1}{2}$ then $C_{\mathrm{lsc}}(\rho_n) \ge \frac{1/8}{1/8} = 1$, while if $b_1(\rho_n) = \frac{1}{2}$ then $C_{\mathrm{lsc}}(\rho_n) \in \{1, +\infty\}$. Thus $\liminf C_{\mathrm{lsc}}(\rho_n) \ge 1 = C_{\mathrm{lsc}}(\rho)$.
- If $\rho \notin T \cup S^*$ and $b_1(\rho) = \frac{1}{2}$: since $T \cup S^*$ is closed and $\mathrm{Var}(\rho) > 0$, for all large $n$ we have $\rho_n \notin T \cup S^*$ and $\mathrm{Var}(\rho_n) \ge \frac{1}{2}\mathrm{Var}(\rho) > 0$, while $|b_1(\rho_n) - \frac{1}{2}| \to 0$. Thus $C_{\mathrm{lsc}}(\rho_n) = +\infty$ when $b_1(\rho_n) = \frac{1}{2}$, and $C_{\mathrm{lsc}}(\rho_n) \ge \frac{\mathrm{Var}(\rho)/2}{\sqrt{|b_1(\rho_n) - 1/2|}} \to +\infty$ otherwise, so $\lim C_{\mathrm{lsc}}(\rho_n) = +\infty = C_{\mathrm{lsc}}(\rho)$.

**Step 2: $B(C_{\mathrm{lsc}})$, lower bound, and $I(I(C_{\mathrm{lsc}}))(\pi) = +\infty$.**
Exactly as in Steps 1–3 of Theorem 2, $B(C_{\mathrm{lsc}}) = P \setminus \{e_\theta : \theta \in \Theta\}$, the cover $\mathcal{U}_0 = \{P \setminus \{e_1\}\}$ gives $B(I(C_{\mathrm{lsc}})) \subseteq \{p_1 \neq \frac{1}{2}\}$, and the cover $\mathcal{V} = \{\{p_1 < \frac{1}{2}\}, \{p_1 > \frac{1}{2}\}\}$ with $g(p) = \max(p_1 - \frac{1}{2}, 0)$ yields $I(I(C_{\mathrm{lsc}}))(\pi) = +\infty$. Also, since $|b_1(\rho) - \frac{1}{2}| \le \frac{1}{2} < 1$, we have $(C_{\mathrm{lsc}})_{\mathcal{U}_0} \ge \mathrm{Var}$, so $I(C_{\mathrm{lsc}})(\pi) \ge \mathrm{Var}(\pi) = \frac{1}{9} > 0$.

**Step 3: Upper bound $I(C_{\mathrm{lsc}})(\pi) < 4$.**
Consider the continuous convex potential $G(p) := \frac{32}{3}|p_1 - \frac{1}{2}|^{3/2}$ on $P$. For any open cover $\mathcal{U}$ of $B(C_{\mathrm{lsc}})$, take the exact same grid $q_j = q(x_j)$ with step $h = \frac{1}{6(2M+1)} \le \frac{\delta}{2\sqrt{2}}$ as in Step 4 of Theorem 2. For every interior index $1 \le j \le N - 1$, $\mathrm{Var}(\rho_j) = 2 h^2$ (since $\|q(x_j + h) - q(x_j)\|_2^2 = 2 h^2$), so
$$(C_{\mathrm{lsc}})_{\mathcal{U}}(\rho_j) = C_{\mathrm{lsc}}(\rho_j) = \frac{2 h^2}{\sqrt{|x_j - \frac{1}{2}|}}.$$
We verify $C_{\mathrm{lsc}}(\rho_j) \le J_G(\rho_j)$ for all $1 \le j \le N - 1$ in two cases:
- **Adjacent points ($|x_j - \frac{1}{2}| = \frac{h}{2}$, i.e., $j \in \{L + M, L + M + 1\}$):** The neighbors lie at distances $\frac{h}{2}$ and $\frac{3h}{2}$ from $\frac{1}{2}$; using $(1/2)^{3/2} = \frac{\sqrt{2}}{4}$,
  $$J_G(\rho_j) = \frac{32}{3}\left(\frac{(h/2)^{3/2} + (3h/2)^{3/2}}{2} - (h/2)^{3/2}\right) = \frac{16}{3}\left(\frac{h}{2}\right)^{3/2}(3\sqrt{3} - 1) = \frac{4(3\sqrt{3} - 1)}{3}\sqrt{2} h^{3/2}.$$
  Since $(3\sqrt{3})^2 = 27 > 16 = 4^2$ (equivalently $(6\sqrt{3})^2 = 108 > 64 = 8^2$), we have $\frac{2(3\sqrt{3} - 1)}{3} > 2$, so $\frac{4(3\sqrt{3} - 1)}{3} > 4 > 2$ and hence $J_G(\rho_j) > 4\sqrt{2} h^{3/2} > 2\sqrt{2} h^{3/2} = \frac{2h^2}{\sqrt{h/2}} = C_{\mathrm{lsc}}(\rho_j)$.
- **Remaining interior points ($d := |x_j - \frac{1}{2}| \ge \frac{3}{2} h$):** Setting $u := \frac{h}{d} \in (0, \frac{2}{3}]$ and $t := u^2 \in (0, \frac{4}{9}]$, we claim $(1 + u)^{3/2} + (1 - u)^{3/2} \ge 2 + \frac{3}{4} u^2$. Squaring both sides yields the equivalent inequality
  $$2(1 - t)^{3/2} \ge 2 - 3t + \frac{9}{16} t^2.$$
  Since $2 - 3t + \frac{9}{16} t^2 \ge 2 - \frac{4}{3} + \frac{1}{9} = \frac{7}{9} > 0$ on $(0, \frac{4}{9}]$, squaring once more yields the exact polynomial identity
  $$4(1 - t)^3 - \left(2 - 3t + \frac{9}{16} t^2\right)^2 = \frac{t^2}{256}\bigl(192 - 160 t - 81 t^2\bigr).$$
  Because $192 - 160 t - 81 t^2$ is strictly decreasing on $[0, \frac{4}{9}]$ with minimum value $192 - \frac{640}{9} - 16 = \frac{944}{9} > 0$ at $t = \frac{4}{9}$, the inequality holds strictly. Multiplying by $\frac{16}{3} d^{3/2}$ gives
  $$J_G(\rho_j) = \frac{16}{3} d^{3/2}\bigl((1 + u)^{3/2} + (1 - u)^{3/2} - 2\bigr) > \frac{16}{3} d^{3/2} \cdot \frac{3}{4} \frac{h^2}{d^2} = \frac{4 h^2}{\sqrt{d}} > \frac{2 h^2}{\sqrt{d}} = C_{\mathrm{lsc}}(\rho_j).$$

Therefore Lemma 3(1)–(3) applies with $K = 3 N^3$ and yields
$$\Phi\bigl((C_{\mathrm{lsc}})_{\mathcal{U}}\bigr)(\pi) \le J_G(\beta_K) \le \max_{p \in P} G(p) = \frac{32}{3}\left(\frac{1}{2}\right)^{3/2} = \frac{8\sqrt{2}}{3} < 4$$
(noting $\bigl(\frac{8\sqrt{2}}{3}\bigr)^2 = \frac{128}{9} < 16$). Since this bound is independent of $\mathcal{U}$, taking $\sup_{\mathcal{U}}$ yields $I(C_{\mathrm{lsc}})(\pi) \le \frac{8\sqrt{2}}{3} < 4$. $\blacksquare$

### 5. Theorem 4: Finite-vs-finite failure for every $|\Theta| \ge 3$

When $|\Theta| \ge 3$, $B(I(C))$ can lose a *partial* codimension-1 wall rather than a separating hyperplane, allowing the outer problem $I(I(C))$ to detour around the wall at strictly higher, yet still finite, cost.

Fix three distinct states $\theta_1, \theta_2, \theta_3 \in \Theta$, write $x(p) := p(\theta_1)$, $y(p) := p(\theta_2)$, and identify the 2-face $\Delta_{123} := \{p \in P : p(\theta) = 0 \text{ for } \theta \notin \{\theta_1, \theta_2, \theta_3\}\}$ via $(x, y) \leftrightarrow x e_1 + y e_2 + (1 - x - y) e_3$. Define the closed partial wall
$$W := \left\{p \in P : x(p) = \tfrac{1}{4},\ y(p) \le \tfrac{3}{8}\right\},$$
the continuous convex functions
$$f_1(p) := \max\!\left(0,\ y(p) - \tfrac{5}{16}\right), \qquad f_2(p) := \max\!\left(0,\ x(p) - \tfrac{1}{4} + 16\bigl(y(p) - \tfrac{5}{16}\bigr)\right),$$
$$F(p) := x(p)^2 + y(p)^2 + 16 f_1(p) + f_2(p),$$
and for every $q \in W$ the big jump $\rho^*_q := \frac{1}{4}\delta_{e_1} + \frac{3}{4}\delta_{\hat{q}} \in R \setminus T$, where $\hat{q} := \frac{4}{3}(q - \frac{1}{4} e_1) \in P$ satisfies $\hat{q}(\theta_1) = 0$ and $b(\rho^*_q) = q$. Define $C \in \mathcal{D}$ by
$$C(\rho) := \begin{cases}
0 & \text{if } \rho \in T, \\
J_F(\rho) & \text{if } \rho \notin T \text{ and } b(\rho) \notin W, \\
1 & \text{if } \rho = \rho^*_q \text{ for some } q \in W, \\
+\infty & \text{if } \rho \notin T,\ b(\rho) \in W,\ \rho \neq \rho^*_{b(\rho)}.
\end{cases}$$
Let $P_1 := (\frac{1}{8}, \frac{1}{4})$ and $P_2 := (\frac{3}{8}, \frac{1}{4})$ in $\Delta_{123}$, and set
$$\pi := \frac{5}{6}\delta_{P_1} + \frac{1}{6}\delta_{P_2} \in R \setminus T, \qquad b(\pi) = \left(\tfrac{1}{6}, \tfrac{1}{4}\right).$$

**Theorem 4 (Finite-vs-finite disproof for $|\Theta| \ge 3$).**
*For the cost $C$ and two-point law $\pi$ above,*
$$0 < I(C)(\pi) = \frac{5}{576} < \frac{1}{48} \le I(I(C))(\pi) \le 24 < +\infty.$$

*Proof.*
**Step 1: $B(C)$, $B(I(C))$, and $I(C) \ge J_F$.**
As in Theorem 2, $B(C) = P \setminus \{e_\theta : \theta \in \Theta\}$ (every $q \in W$ has $x(q) = \frac{1}{4} \notin \{0, 1\}$, so $q$ is not a vertex and $C(\rho^*_q) = 1$). Taking the open cover $\mathcal{U}_0 = \{P \setminus \{e_1\}\}$ of $B(C)$ kills every $\rho^*_q$ (since $e_1 \in \mathrm{supp}(\rho^*_q)$), so $C_{\mathcal{U}_0}(\rho) = +\infty$ for all $\rho \notin T$ with $b(\rho) \in W$. By Theorem 1(2), $W \cap B(I(C)) = \emptyset$. Furthermore $C_{\mathcal{U}_0} \ge J_F$ everywhere on $R$, so Lemma 2(2) yields $I(C) \ge \Phi(C_{\mathcal{U}_0}) \ge J_F$ pointwise on $R$.

**Step 2: Exact value $I(C)(\pi) = \frac{5}{576}$.**
Along the line $y = \frac{1}{4}$, we have $f_1(x, \frac{1}{4}) = 0$ and $f_2(x, \frac{1}{4}) = \max(0, x - \frac{5}{4}) = 0$, so $F(x, \frac{1}{4}) = x^2 + \frac{1}{16}$. By Step 1, $I(C)(\pi) \ge J_F(\pi) = \frac{5}{6}\cdot\frac{1}{6}\cdot(\frac{3}{8} - \frac{1}{8})^2 = \frac{5}{576}$. For the reverse inequality, let $\mathcal{U}$ be any open cover of $B(C)$ and let $\delta > 0$ be a Lebesgue number of $\mathcal{U}$ on the compact segment $\{(x, \frac{1}{4}) : x \in [\frac{1}{16}, \frac{7}{16}]\} \subset B(C)$. For any integer $m \ge 1$, set $M := 4m + 1$, $h := \frac{1}{6(2M + 1)} = \frac{1}{6(8m + 3)}$, $L := 2m + 1$, $R_0 := 10m + 4$, $N := L + R_0 = 12m + 5$, and grid $q_j := (\frac{1}{6} + (j - L)h, \frac{1}{4})$ for $0 \le j \le N$. Check:
- $x(q_0) = \frac{1}{8} - \frac{h}{4} \ge \frac{1}{16}$ and $x(q_N) = \frac{3}{8} + \frac{h}{4} \le \frac{7}{16}$;
- $x(q_L) = \frac{1}{6}$;
- $x(q_j) = \frac{1}{4} \iff (j - L) h = \frac{1}{12} = (M + \frac{1}{2}) h$, impossible for $j \in \mathbb{Z}$, so **no** grid point lies in $W$;
- for large $m$ with $2\sqrt{2} h \le \delta$, every step $\rho_j$ lies in some $U \in \mathcal{U}$ and has $C_{\mathcal{U}}(\rho_j) = J_F(\rho_j) = h^2$.

Running Lemma 3 for $K := 6 N^3$ steps gives
$$p_K(N) > \frac{L}{N} - \frac{N^2}{K} = \frac{2m + 1}{12m + 5} - \frac{1}{6(12m + 5)} = \frac{12m + 6 - 1}{6(12m + 5)} = \frac{1}{6}.$$
By Lemma 3(2)–(3) with $\lambda = \frac{1}{6}$, $t_A = \frac{1}{4}$, $t_B = N - \frac{1}{4}$ (checking $\frac{5}{6}t_A + \frac{1}{6}t_B = \frac{5/4 + 12m + 19/4}{6} = 2m + 1 = L$), we get
$$\Phi(C_{\mathcal{U}})(\pi) \le \left(\frac{1}{6} - x(q_0)\right)\left(x(q_N) - \frac{1}{6}\right) = \left(\frac{1}{24} + \frac{h}{4}\right)\left(\frac{5}{24} + \frac{h}{4}\right) \xrightarrow{m \to \infty} \frac{5}{576}.$$
Taking $\sup_{\mathcal{U}}$ gives $I(C)(\pi) = \frac{5}{576}$.

**Step 3: Strict lower bound $I(I(C))(\pi) \ge \frac{1}{48}$.**
Let $E := I(C)$. Since $W \cap B(E) = \emptyset$, the three relatively open sets
$$V_1 := \left\{p \in P : x(p) < \tfrac{1}{4}\right\}, \quad V_2 := \left\{p \in P : x(p) > \tfrac{1}{4}\right\}, \quad V_3 := \left\{p \in P : y(p) > \tfrac{3}{8}\right\}$$
satisfy $V_1 \cup V_2 \cup V_3 = P \setminus W \supseteq B(E)$, so $\mathcal{V} := \{V_1, V_2, V_3\}$ is an open cover of $B(E)$. Define the continuous convex function on $P$:
$$g(p) := \max\!\left(0,\ x(p) - \tfrac{1}{4},\ x(p) - \tfrac{1}{4} + 16\bigl(y(p) - \tfrac{5}{16}\bigr)\right).$$
We verify $J_g(\rho) \le E_{\mathcal{V}}(\rho)$ for every $\rho \in R$. If $\rho \in T$ both sides are $0$; if $\mathrm{supp}(\rho)$ is not contained in any $V_i$ then $E_{\mathcal{V}}(\rho) = +\infty$. Otherwise, recalling $E \ge J_F$ from Step 1:
- On $V_1 = \{x < \frac{1}{4}\}$: $x - \frac{1}{4} < 0$, so $g(p) = f_2(p)$. Because $F - f_2 = x^2 + y^2 + 16 f_1$ is convex on $P$, $J_g(\rho) = J_{f_2}(\rho) \le J_F(\rho) \le E(\rho)$.
- On $V_2 = \{x > \frac{1}{4}\}$: $x - \frac{1}{4} > 0$, so $g(p) = (x(p) - \frac{1}{4}) + 16 f_1(p)$. Since $x(p) - \frac{1}{4}$ is affine and $F - 16 f_1 = x^2 + y^2 + f_2$ is convex on $P$, $J_g(\rho) = 16 J_{f_1}(\rho) \le J_F(\rho) \le E(\rho)$.
- On $V_3 = \{y > \frac{3}{8}\}$: $16(y - \frac{5}{16}) > 1$, so $x - \frac{1}{4} + 16(y - \frac{5}{16}) > x + \frac{3}{4} > 0$ and $> x - \frac{1}{4}$. Thus $g(p) = x(p) - \frac{1}{4} + 16(y(p) - \frac{5}{16})$ is affine on $V_3$, giving $J_g(\rho) = 0 \le E(\rho)$.

Hence $E_{\mathcal{V}} \ge J_g$ everywhere on $R$. By Lemma 2(2),
$$I(I(C))(\pi) \ge \Phi(E_{\mathcal{V}})(\pi) \ge J_g(\pi) = \frac{5}{6} g(P_1) + \frac{1}{6} g(P_2) - g\!\left(\tfrac{1}{6}, \tfrac{1}{4}\right) = 0 + \frac{1}{6}\cdot\frac{1}{8} - 0 = \frac{1}{48}.$$

**Step 4: Symmetric-step cost bound inside $U_{\mathrm{good}}$.**
Set $U_{\mathrm{good}} := \{(x, y) \in \Delta_{123} : x > 0,\ y > 0,\ x + y < 1\} \setminus W$. We claim that for every $v \neq 0$ and symmetric binary split $\rho = \frac{1}{2}\delta_{p - v} + \frac{1}{2}\delta_{p + v}$ whose closed segment $[p - v, p + v]$ lies in $U_{\mathrm{good}}$, we have $I(C)(\rho) \le J_F(\rho)$ (and hence $p \in B(I(C))$).

Indeed, since $[p - v, p + v]$ is compact and $U_{\mathrm{good}}$ is open in $\Delta_{123}$, there exists $\varepsilon_0 > 0$ such that $S_\varepsilon := [p - (1 + \varepsilon)v, p + (1 + \varepsilon)v] \subset U_{\mathrm{good}} \subseteq B(C) \setminus W$ for all $\varepsilon \in (0, \varepsilon_0]$. Fix any open cover $\mathcal{U}$ of $B(C)$, let $\delta > 0$ be a Lebesgue number of $\mathcal{U}$ on $S_{\varepsilon_0}$, and take any rational $\varepsilon = \frac{1}{r} \le \varepsilon_0$ ($r \in \mathbb{N}$). Choose $s \in \mathbb{N}$ with $\frac{2\|v\|_2}{r s} \le \delta$, and divide $S_\varepsilon$ into $2 N'$ equal steps of vector $\Delta = \frac{v}{r s}$ where $N' := (r + 1) s$ (midpoint $p$ at index $N'$). Every step stays inside $S_\varepsilon \subset B(C) \setminus W$ with diameter $\le \delta$, so $C_{\mathcal{U}}(\rho_j) = J_F(\rho_j)$. Run Lemma 3 for $K' := \lceil \frac{(2 + \varepsilon)(2 N')^2}{\varepsilon} \rceil$ steps; by symmetry (Lemma 3(1)), each endpoint $p \pm (1 + \varepsilon)v$ receives mass $e > \frac{1}{2} - \frac{(2N')^2}{2 K'} \ge \frac{1}{2} - \frac{\varepsilon}{2(2 + \varepsilon)} = \frac{1}{2 + \varepsilon}$.

We verify $\beta_{K'} \succeq_{\mathrm{MPS}} \rho$: for any continuous convex $f : P \to \mathbb{R}$, set $\tilde{f}(t) := f(p + t v)$ on $[-(1 + \varepsilon), 1 + \varepsilon]$, subtract the affine secant $L(t)$ through $(-1, \tilde{f}(-1))$ and $(1, \tilde{f}(1))$, and write $\hat{f} := \tilde{f} - L$ (convex, $\hat{f}(-1) = \hat{f}(1) = 0$). Writing $1 = \frac{\varepsilon}{2+\varepsilon}(-1) + \frac{2}{2+\varepsilon}(1+\varepsilon)$ gives $\hat{f}(1+\varepsilon) \ge 0$ (similarly $\hat{f}(-(1+\varepsilon)) \ge 0$, and $\hat{f}(t) \ge 0$ for $|t| \in (1, 1+\varepsilon)$). For $t \in [0, 1]$, writing $1 = \frac{\varepsilon}{1+\varepsilon-t} t + \frac{1-t}{1+\varepsilon-t}(1+\varepsilon)$ gives $\hat{f}(t) \ge -\frac{1-t}{\varepsilon}\hat{f}(1+\varepsilon) \ge -\frac{1}{\varepsilon}\hat{f}(1+\varepsilon)$ (similarly on $[-1, 0]$). Hence for every $t \in (-(1+\varepsilon), 1+\varepsilon)$, $\hat{f}(t) \ge -\frac{1}{\varepsilon}\bigl(\hat{f}(1+\varepsilon) + \hat{f}(-(1+\varepsilon))\bigr)$. Integrating against $\beta_{K'}$ (endpoint mass $e$ at $\pm(1+\varepsilon)$, interior mass $1 - 2e$) yields
$$\int_P \hat{f} \, d\beta_{K'} \ge \left(e - \frac{1 - 2e}{\varepsilon}\right)\bigl(\hat{f}(1+\varepsilon) + \hat{f}(-(1+\varepsilon))\bigr) = \frac{(2+\varepsilon)e - 1}{\varepsilon}\bigl(\hat{f}(1+\varepsilon) + \hat{f}(-(1+\varepsilon))\bigr) \ge 0,$$
so $\int_P f \, d\beta_{K'} \ge \int_P f \, d\rho$. By Lemma 3(2), $\Phi(C_{\mathcal{U}})(\rho) \le \Psi^{K'+1}(C_{\mathcal{U}})(\rho) \le J_F\bigl(\frac{1}{2}\delta_{p-(1+\varepsilon)v} + \frac{1}{2}\delta_{p+(1+\varepsilon)v}\bigr)$. Letting $\varepsilon = \frac{1}{r} \to 0^+$ (by continuity of $F$) and taking $\sup_{\mathcal{U}}$ yields $I(C)(\rho) \le J_F(\rho)$ and $U_{\mathrm{good}} \subseteq B(I(C))$.

**Step 5: Finite upper bound $I(I(C))(\pi) \le 24$.**
Define the six points in $U_{\mathrm{good}} \subseteq B(I(C))$:
$$A := \left(\tfrac{1}{6}, \tfrac{3}{32}\right), \quad B := \left(\tfrac{1}{6}, \tfrac{13}{32}\right), \quad A_L := \left(\tfrac{1}{16}, \tfrac{3}{32}\right), \quad Q_1 := \left(\tfrac{3}{16}, \tfrac{3}{32}\right), \quad B_L := \left(\tfrac{1}{16}, \tfrac{13}{32}\right), \quad Q_2 := \left(\tfrac{9}{16}, \tfrac{13}{32}\right).$$
Notice that the three closed segments $[A, B]$ (vertical at $x = \frac{1}{6} < \frac{1}{4}$), $[A_L, Q_1]$ (horizontal at $y = \frac{3}{32}$ inside $x < \frac{1}{4}$), and $[B_L, Q_2]$ (horizontal at $y = \frac{13}{32} > \frac{3}{8}$, right endpoint sum $\frac{9}{16} + \frac{13}{32} = \frac{31}{32} < 1$) all lie in the compact set $K_{\mathrm{det}} := [A, B] \cup [A_L, Q_1] \cup [B_L, Q_2] \subset U_{\mathrm{good}} \subseteq B(E)$. Moreover, $\frac{1}{2} Q_1 + \frac{1}{2} Q_2 = (\frac{3}{8}, \frac{1}{4}) = P_2$.

Fix any relatively open cover $\mathcal{V}'$ of $B(E)$, and let $\delta' > 0$ be a Lebesgue number of $\mathcal{V}'$ on $K_{\mathrm{det}}$. Choose $m \ge 0$ so that $h := \frac{1}{96 \cdot 2^m}$ satisfies $2\sqrt{2} h \le \delta'$; all six points above have coordinates that are integer multiples of $\frac{1}{96}$ ($\frac{1}{16}=\frac{6}{96}$, $\frac{1}{6}=\frac{16}{96}$, $\frac{3}{16}=\frac{18}{96}$, $\frac{9}{16}=\frac{54}{96}$, $\frac{3}{32}=\frac{9}{96}$, $\frac{1}{4}=\frac{24}{96}$, $\frac{13}{32}=\frac{39}{96}$). By Step 4, every symmetric step $\rho$ of half-width $h$ along any of the three segments satisfies $\mathrm{supp}(\rho) \subseteq V$ for some $V \in \mathcal{V}'$ and $E_{\mathcal{V}'}(\rho) = E(\rho) \le J_F(\rho)$.

- *Stage 1 (vertical walk on $[A, B]$):* Starting at $(\frac{1}{6}, \frac{1}{4})$ (midpoint of $N_{\mathrm{vert}} := 30 \cdot 2^m$ intervals), run Lemma 3 for $K_1 := 10 N_{\mathrm{vert}}^2$ steps to obtain $\beta^{(1)}$. By Lemma 3(1)–(2), $\Psi^{K_1}(E_{\mathcal{V}'})(\beta^{(1)}) \le J_F(\beta^{(1)})$ and $\beta^{(1)}(\{A\}) = \beta^{(1)}(\{B\}) > \frac{1}{2} - \frac{1}{20} = \frac{9}{20}$.
- *Stage 2 (simultaneous horizontal walks on $[A_L, Q_1]$ and $[B_L, Q_2]$):* Starting from $\gamma_0 := \beta^{(1)}$, apply at each step $t = 0, \dots, K_2 - 1$ the kernel $K_{\mathrm{horiz}}$ that performs the symmetric horizontal split $\frac{1}{2}\delta_{p - (h, 0)} + \frac{1}{2}\delta_{p + (h, 0)}$ on the strictly interior grid points of $[A_L, Q_1]$ (which includes $A$) and $[B_L, Q_2]$ (which includes $B$), and equals $\delta_p \in T$ on all other grid points (including $A_L, Q_1, B_L, Q_2$ and the strictly interior points of $[A, B]$). The exact same induction as Lemma 3(2) yields $\Psi^{K_1 + K_2}(E_{\mathcal{V}'})(\gamma_{K_2}) \le J_F(\gamma_{K_2})$. Here $[A_L, Q_1]$ has $N_{\mathrm{bot}} = 12 \cdot 2^m$ intervals with $A$ at index $10 \cdot 2^m$ (ratio $\frac{5}{6}$), and $[B_L, Q_2]$ has $N_{\mathrm{top}} = 48 \cdot 2^m$ intervals with $B$ at index $10 \cdot 2^m$ (ratio $\frac{5}{24}$). Taking $K_2 := 50 N_{\mathrm{top}}^2$ gives, by Lemma 3(1),
  $$\gamma_{K_2}(\{Q_1\}) > \frac{9}{20}\left(\frac{5}{6} - \frac{1}{50 \cdot 16}\right) > \frac{1}{12}, \qquad \gamma_{K_2}(\{Q_2\}) > \frac{9}{20}\left(\frac{5}{24} - \frac{1}{50}\right) = \frac{2034}{24000} > \frac{1}{12}.$$
- *Exact MPS domination of $\pi$:* Decompose $\gamma_{K_2} = \frac{1}{12}\delta_{Q_1} + \frac{1}{12}\delta_{Q_2} + \frac{5}{6}\nu$ where $\nu \in R$. Since $b(\gamma_{K_2}) = (\frac{1}{6}, \frac{1}{4}) = \frac{1}{6} P_2 + \frac{5}{6} P_1$ and $\frac{1}{2} Q_1 + \frac{1}{2} Q_2 = P_2$, we obtain $b(\nu) = P_1$. For every continuous convex $f : P \to \mathbb{R}$, Jensen's inequality gives
  $$\int_P f \, d\gamma_{K_2} = \frac{1}{6}\left(\frac{1}{2} f(Q_1) + \frac{1}{2} f(Q_2)\right) + \frac{5}{6}\int_P f \, d\nu \ge \frac{1}{6} f(P_2) + \frac{5}{6} f(P_1) = \int_P f \, d\pi,$$
  so $\gamma_{K_2} \succeq_{\mathrm{MPS}} \pi$.

Finally, since $x(p) \ge 0$, $y(p) \ge 0$, and $x(p) + y(p) \le 1$ on $P$, we have $x(p)^2 + y(p)^2 \le (x(p) + y(p))^2 \le 1$, $16 f_1(p) \le 16(1 - \frac{5}{16}) = 11$, and $f_2(p) = \max(0, x(p) + 16 y(p) - \frac{21}{4}) \le 16 - \frac{21}{4} = \frac{43}{4}$, so $0 \le F(p) \le 1 + 11 + \frac{43}{4} = \frac{91}{4} < 24$ everywhere on $P$, whence $J_F(\gamma_{K_2}) \le \max_P F - F(b(\gamma_{K_2})) \le 24$. Therefore
$$\Phi(E_{\mathcal{V}'})(\pi) \le \Psi^{K_1 + K_2 + 1}(E_{\mathcal{V}'})(\pi) \le \Psi^{K_1 + K_2}(E_{\mathcal{V}'})(\gamma_{K_2}) \le J_F(\gamma_{K_2}) \le 24.$$
Since $24$ is independent of $\mathcal{V}'$, taking $\sup_{\mathcal{V}'}$ yields $I(I(C))(\pi) \le 24 < +\infty$. $\blacksquare$

## Adversarial checks

1. **Can $I(I(C))(\pi) < I(C)(\pi)$ ever happen?**
   No. Theorem 1 proves $I(I(C))(\pi) \ge I(C)(\pi)$ unconditionally for every $\Theta$, $C \in \mathcal{D}$, and $\pi \in R$. The key ingredient is Lemma 1(4): because $\mathrm{supp}(\Lambda) \setminus T$ is finite, $\Psi$ commutes with pointwise decreasing limits, so $\Phi(D)$ is always an exact $\Psi$-fixed point, and $I(C)$ (as a pointwise supremum of $\Psi$-fixed points) is itself a $\Psi$-fixed point.
2. **Measurability of arbitrary discontinuous $C : R \to [0, \infty]$:**
   We never assume Borel measurability of $C$ or $I(C)$. Lemma 1(1) uses second-countability of compact metrizable $R$ and closedness of $T$ to show that for every admissible $\Lambda$, $\Lambda$ puts measure $1$ on $T \cup F$ with $F = \mathrm{supp}(\Lambda) \setminus T$ finite and $\Lambda(\{\rho\}) > 0$ for each $\rho \in F$; since every $D \in \mathcal{D}$ vanishes on $T$, $\int_R D \, d\Lambda = \sum_{\rho \in F} \Lambda(\{\rho\}) D(\rho)$ is a finite sum with positive weights.
3. **Does our counterexample rely on infinite support of $\pi$, or on pathological boundary priors, or on $|\Theta| = 2$ only?**
   No to all three:
   - $\pi$ has two-point support strictly inside the relative interior of an edge of $P$;
   - Theorems 2 and 3 work uniformly for *every* finite $\Theta$ with $|\Theta| \ge 2$ (and Theorem 4 works for every $|\Theta| \ge 3$);
   - no measure in the proof ever requires hitting boundary vertices of $P$ (except the intentionally killed big jumps $\rho^*_q$ at $b_1 = \frac{1}{2}$).
4. **Can a finite-depth tree of small steps ever achieve $\beta = \pi$ exactly (without using MPS relaxation)?**
   No — for $\pi = \frac{2}{3}\delta_{q(1/4)} + \frac{1}{3}\delta_{q(3/4)}$, any finite-depth tree of steps of diameter $< \frac{1}{2}\sqrt{2}$ cannot empty the open interval $(q(1/4), q(3/4))$ completely in finitely many steps (its last non-degenerate leaf split would have to straddle the entire gap). That is precisely why our upper bound carefully widens the absorbing interval to $[q(\frac{1}{4} - h), q(\frac{3}{4} + h)]$ and uses the strict MPS dominance $\beta_K \succeq_{\mathrm{MPS}} \pi$ (Lemma 3(3)), verified both analytically via the secant-line argument and computationally via call-option potentials $\mathbb{E}[(p - t)_+]$ in verify.py.
5. **Does weak lower semicontinuity of $C$ eliminate the phenomenon?**
   No. Theorem 3 constructs an explicit weakly lower semicontinuous $C_{\mathrm{lsc}} : R \to [0, \infty]$ whose cost blows up like $|b_1 - \frac{1}{2}|^{-1/2}$ near the hyperplane $\{p_1 = \frac{1}{2}\}$ while keeping $S^*$ at cost $1$ (preserving $B(C_{\mathrm{lsc}}) = P \setminus \{\text{vertices}\}$). Because $|x - \frac{1}{2}|^{-1/2}$ is integrable across $\frac{1}{2}$ (witnessed by the convex potential $G(p) = \frac{32}{3}|p_1 - \frac{1}{2}|^{3/2}$, for which $J_G(\rho_j) / C_{\mathrm{lsc}}(\rho_j) = \frac{2(3\sqrt{3}-1)}{3} > 2 > 1$ at the two grid points adjacent to $\frac{1}{2}$ and $> 2$ at all other interior points, so even $\frac{1}{2} G$ already suffices with upper bound $\frac{4\sqrt{2}}{3} < 2$), we obtain $I(C_{\mathrm{lsc}})(\pi) < 4$, while $I(I(C_{\mathrm{lsc}}))(\pi) = +\infty$.
6. **Is the discrepancy purely an artifact of $+\infty$ values?**
   No. Theorem 4 proves that for every $|\Theta| \ge 3$, $0 < I(C)(\pi) = \frac{5}{576} < \frac{1}{48} \le I(I(C))(\pi) \le 24 < +\infty$, verified in exact rational arithmetic in verify.py (where the explicit 2-stage detour achieves $J_F(\gamma_{K_2}) \approx 1.377 < 24$).
7. **Exact-arithmetic verification summary:**
   Running `PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/next-5-b/work/FE281/verify.py` exits with status `0` and verifies:
   - exact two-round $J_g$ additivity and algebraic absorption-gap formulas for $M = 1, \dots, 19$;
   - Theorem 2 random walks for $M \in \{1, 2, 3\}$ ($N = 11, 17, 23$), confirming exact variance increment at every step, absorption $\ge \frac{1}{3}$ at $n = 71, 197, 391 \le 3 N^3$, exact secant-line decomposition $\beta_n = \frac{1}{3}\delta_c + \frac{2}{3}\nu$ with $b(\nu) < \frac{1}{4}$, and exact call-option domination at every grid breakpoint;
   - Theorem 3 polynomial double-squaring identity $4(1 - t)^3 - (2 - 3t + \frac{9}{16}t^2)^2 = \frac{t^2}{256}(192 - 160t - 81t^2) > 0$, adjacent-point ratio $\frac{2(3\sqrt{3}-1)}{3} > 2 > 1$ ($27 > 16$, $108 > 64$), and potential bound $\frac{128}{9} < 16$;
   - Theorem 4 exact values $J_F(\pi) = \frac{5}{576} < \frac{1}{48} = J_g(\pi)$, exact identities for $g$ on $V_1, V_2, V_3$, horizontal walks ($m = 1, 2$), symmetric-step MPS lemma ($\varepsilon = \frac{1}{4}$), and full exact 2-stage detour simulation ($k_1 = 51, k_2 = 323$) reaching $\gamma_{K_2}(Q_1) \approx 0.37698 \ge \frac{1}{12}$, $\gamma_{K_2}(Q_2) \approx 0.08338 \ge \frac{1}{12}$, and exact cost $J_F(\gamma_{K_2}) \approx 1.377112 < 24$.

## Lean plan

To formalize the disproof of FE-281 in Lean 4 / Mathlib with minimal overhead, formalize Theorem 1 (optional context) and Theorem 2 for $|\Theta| = 2$ (identifying $P \cong [0, 1]$, or directly on `stdSimplex ℝ (Fin 2)` / `stdSimplex ℝ Θ` for any `[Fintype Θ]` with `2 ≤ Fintype.card Θ`). Every step of Theorem 2 is completely elementary and avoids Strassen's theorem, Markov chain ergodicity, and Riesz representation for non-atomic measures:

1. **Core definitions (`FE281/Defs.lean`):**
   - `Simplex Θ := {p : Θ → ℝ // (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1}` with subspace topology (`CompactSpace`, `MetricSpace`).
   - `Law Θ := ProbabilityMeasure (Simplex Θ)` with weak topology (`CompactSpace`, `SecondCountableTopology`); `PointMasses Θ := Set.range (ProbabilityMeasure.dirac)`.
   - `barycenter (π : Law Θ) : Simplex Θ` via Bochner integral; prove `Continuous barycenter`.
   - `MPS (β π : Law Θ) : Prop := barycenter β = barycenter π ∧ ∀ f : C(Simplex Θ, ℝ), ConvexOn ℝ Set.univ f → ∫ p, f p ∂π ≤ ∫ p, f p ∂β`.
   - Define `Admissible Λ π` (with `(supp Λ \ T).Finite`), `Psi D π`, `Phi D π := ⨅ n, Psi^[n] D π` (or `Filter.lim`), `B D`, `restrictCover D U`, and `I D π := ⨆ U, Phi (restrictCover D U) π`.
2. **Structural lemmas (`FE281/Basic.lean`):**
   - `psi_le_self`, `psi_mono`, `psi_mps_le`: direct from pushforward of `β` into `T`.
   - `b_psi_subset`: prove `b ∉ B D → ∀ σ ∉ T, barycenter σ = b → Psi D σ = ⊤` using `supp Λ ⊆ barycenter ⁻¹' {b}` and strictly convex `p ↦ ‖p - b‖²`; deduce `B (Phi D) = B D` and `B (I C) ⊆ B (restrictCover C U)`.
   - `phi_ge_Jg` and `barrier_infinite`: prove `Psi (J g) = J g` for continuous convex `g`, then `Phi D ≥ J g` whenever `D ≥ J g`, and `Phi D π = ⊤` whenever `(∀ ρ, D ρ < ⊤ → J g ρ = 0) ∧ 0 < J g π` (applying `phi_ge_Jg` to `M • g` for all `M : ℝ≥0`).
3. **Finite-time absorbing random walk (`FE281/RandomWalk.lean`):**
   - Pure finite-sum recursion `walkProb (N j0 : ℕ) : ℕ → Fin (N + 1) → ℝ` (using `Finset.sum` over `Fin (N + 1)`).
   - Prove `walk_sum_one`, `walk_mean`, `walk_second_moment_diff` (`∑ j², p_{n+1} j - ∑ j², p_n j = r_n`), `walk_interior_antitone`, and `walk_absorption_bound` (`p_K N > j0 / N - N^2 / K`) purely by `ring` / `linarith` / `Finset.sum_range_sub`.
   - Embed `walkLaw` as a finite `Finset.sum` of Dirac measures in `Law Θ`, prove `psi_iter_walk_le` by induction on `n` using finitely supported `Λ_n`, and prove `walk_mps_two_point` using the 4-line secant-line + Jensen argument (`ConvexOn.map_sum_le`).
4. **Main disproof theorem (`FE281/Disproof.lean`):**
   - Define `C_counter` and `π_counter` for any `[Fintype Θ]` with distinct `θ₁ θ₂ : Θ`.
   - Prove `B_C_counter : B C_counter = {p | ∀ θ, p ≠ vertex θ}`.
   - Apply `b_psi_subset` to `U₀ = {P \ {vertex θ₁}}` to get `B (I C_counter) ⊆ {p | p θ₁ ≠ 1/2}`.
   - Apply `barrier_infinite` to `V = {{p | p θ₁ < 1/2}, {p | p θ₁ > 1/2}}` and `g p = max (p θ₁ - 1/2) 0` to prove `I (I C_counter) π_counter = ⊤`.
   - Apply Mathlib's `lebesgue_number_lemma_of_metric` on the compact segment `S = q '' [7/36, 29/36] ⊆ B C_counter`, instantiate `RandomWalk` at `h = 1 / (6 * (2 * M + 1))` and `K = 3 * (6 * M + 5)^3`, and conclude `I C_counter π_counter ≤ 1/18` (and `= 1/18` via `phi_ge_Jg` on `p ↦ (p θ₁)^2`).
   - Combine into `theorem fe281_disproof : ¬ (∀ (Θ : Type) [Fintype Θ] (_ : 2 ≤ Fintype.card Θ) (C : Cost Θ) (π : Law Θ), I (I C) π = I C π)` (and even the stronger universal quantifier: `∀ Θ [Fintype Θ], 2 ≤ Fintype.card Θ → ∃ C π, I (I C) π ≠ I C π`).
