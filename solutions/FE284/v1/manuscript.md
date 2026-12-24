# FE-284 · Non-Existence of an FPTAS for Pandora's Box with Optional Inspection

## Verdict

**disproof**

No fully polynomial-time approximation scheme (FPTAS) exists for Pandora's Box with Optional (Nonobligatory) Inspection (PBNI):

1. **Executable-policy FPTAS (randomized policies permitted):** No algorithm running in time polynomial in the binary input length $L$ and $1/\varepsilon$ can return a (possibly randomized) feasible executable policy with polynomial online work on each history attaining expected payoff at least $(1-\varepsilon)\mathrm{OPT}$, unless $\mathrm{NP} = \mathrm{RP}$ (which implies $\mathrm{NP} \subseteq \mathrm{BPP}$ and collapses the polynomial hierarchy to $\Sigma_2^p$).
2. **Deterministic-policy FPTAS or value-approximation FPTAS:** No deterministic algorithm with bit complexity $\mathrm{poly}(L, 1/\varepsilon)$ can return a deterministic feasible policy with polynomial online work attaining at least $(1-\varepsilon)\mathrm{OPT}$, nor compute a rational estimate within $(1\pm\varepsilon)\mathrm{OPT}$, unless $\mathrm{P} = \mathrm{NP}$.
3. **Strong NP-hardness:** Every prize, probability, and inspection cost in our reduction is a nonnegative rational whose numerator and denominator are polynomially bounded in the number of boxes, proving that exact optimization of PBNI is **strongly NP-hard** and separating the known PTAS regime from the FPTAS regime.

## Statement

### Problem Definition (PBNI)

An instance $\mathcal{I} = \big((X_1, c_1), \dots, (X_N, c_N)\big)$ consists of $N$ boxes with mutually independent nonnegative random prizes $X_i \ge 0$, each specified by an explicit finite support $\{(v_{i,j}, p_{i,j})\}_{j=1}^{m_i}$ with $v_{i,j} \in \mathbb{Q}_{\ge 0}$, $p_{i,j} \in \mathbb{Q}_{>0}$, $\sum_{j=1}^{m_i} p_{i,j} = 1$, and nonnegative inspection cost $c_i \in \mathbb{Q}_{\ge 0}$, all encoded in binary. Let $L(\mathcal{I})$ denote the full binary bit length of $\mathcal{I}$.

At each step of an adaptive policy $\pi$, given the set $S \subseteq [N]$ of unopened boxes and the realized prizes of already-opened boxes $[N] \setminus S$, the policy may either:
- **Inspect** an unopened box $i \in S$, paying $c_i$ and observing $X_i$; or
- **Stop** and select at most one box $i \in [N]$ (which may be either opened or still unopened), receiving $X_i$, or select no box, receiving gross reward $0$.

The selection bound (at most one box selected) holds on every realization. The value $\mathrm{Val}(\pi)$ is the expectation, over $(X_1, \dots, X_N)$ and any internal policy randomness, of the realized value of the selected box (or $0$ if none is selected) minus the sum of inspection costs of all inspected boxes. Let $\mathrm{OPT}(\mathcal{I}) := \sup_{\pi} \mathrm{Val}(\pi)$ over all feasible adaptive policies.

### Main Theorem

**Theorem (Strong NP-Hardness and No FPTAS for PBNI).**
There is a deterministic polynomial-time reduction mapping any CLIQUE instance $(G_0, k)$ with $n_0 = |V(G_0)|$ to a PBNI instance $\mathcal{I} = \mathcal{I}(G_0, k)$ with $N = O(n_0^2)$ boxes, $O(n_0^3)$ support points per box, binary input length $L(\mathcal{I}) = O(n_0^5 \log n_0)$ (with all rational numerators and denominators bounded by $\mathrm{poly}(n_0)$), and an explicit rational accuracy parameter $\varepsilon = \varepsilon(G_0, k) \in (0, 1)$ satisfying $1/\varepsilon = \mathrm{poly}(n_0)$, together with a polynomial-time computable threshold $\tau_{\mathrm{mid}} \in \mathbb{Q}$, such that:

1. **Value Gap:**
   - If $G_0$ contains a $k$-clique, then $\mathrm{OPT}(\mathcal{I}) \ge \tau_{\mathrm{mid}} + 4\varepsilon\,\mathrm{OPT}(\mathcal{I})$.
   - If $G_0$ contains no $k$-clique, then $\mathrm{OPT}(\mathcal{I}) \le \tau_{\mathrm{mid}} - 4\varepsilon\,\mathrm{OPT}(\mathcal{I})$.
2. **Direct Witness Extraction on the All-Zeros Realization:**
   Every box in $\mathcal{I}$ has $0$ in its support with strictly positive probability, and one designated box $b^*$ is the backup box. If $G_0$ has a $k$-clique and $\hat{\pi}$ is any (possibly randomized) feasible policy with $\mathrm{Val}(\hat{\pi}) \ge (1-\varepsilon)\mathrm{OPT}(\mathcal{I})$, then simulating $\hat{\pi}$ online on the single realization where every inspected box reveals $0$ terminates by selecting $b^*$ unopened and leaves unopened a set $R_0$ of vertex boxes forming a $k'$-clique in the regularized graph $G$ with probability at least $7/8$ (and probability $1$ if $\hat{\pi}$ is deterministic). In the nontrivial regime ($n_0 \ge 4$, $k \ge 3$, and maximum degree $\Delta(G_0) \ge k - 1$) we have $k' = k$ and $R_0$ projects directly to a $k$-clique in $G_0$ in $O(k)$ time; trivial YES instances ($k \le 2$ or $n_0 \le 3$) are witnessed directly during the $O(n_0^2)$ preprocessing. If $G_0$ has no $k$-clique, then $G$ has no $k'$-clique and no realization can yield one.

Consequently:
- No (deterministic or randomized) algorithm with bit complexity $\mathrm{poly}(L, 1/\varepsilon)$ can output a (possibly randomized) feasible executable policy with polynomial online work per history attaining $\ge (1-\varepsilon)\mathrm{OPT}$, unless $\mathrm{NP} = \mathrm{RP}$.
- No deterministic algorithm with bit complexity $\mathrm{poly}(L, 1/\varepsilon)$ can output a deterministic feasible executable policy with polynomial online work attaining $\ge (1-\varepsilon)\mathrm{OPT}$, nor approximate $\mathrm{OPT}$ to within a factor $(1-\varepsilon)$, unless $\mathrm{P} = \mathrm{NP}$.

## Argument

The proof proceeds in five self-contained steps: (1) an exact dynamic-programming decomposition for PBNI and an algebraic single-step identity; (2) a self-contained polynomial-time reduction from CLIQUE to $d$-regular CLIQUE; (3) the explicit rational PBNI construction $\mathcal{I}(G, k)$ from a $d$-regular graph $G$; (4) exact closed-form evaluation of all policies and proof of the $\Omega(1/\mathrm{poly}(n))$ value gap; and (5) witness extraction on the all-zeros realization for arbitrary (including randomized) near-optimal policies.

---

### Step 1: Exact Value Decomposition and Single-Step Identity for PBNI

Because boxes are independent and prizes are nonnegative, at any observation history only the set $S \subseteq [N]$ of unopened boxes and the maximum realized prize $y \ge 0$ among already-opened boxes (with $y = 0$ if none have been opened) affect optimal future play. Let $\mu_i := \mathbb{E}[X_i]$. The optimal continuation value $V(S, y)$ satisfies the finite-horizon Bellman equation:
$$
V(S, y) = \max\left\{ y,\; \max_{i \in S} \mu_i,\; \max_{i \in S} \Big(-c_i + \mathbb{E}\big[V(S \setminus \{i\}, \max(y, X_i))\big]\Big) \right\},
$$
with $V(\emptyset, y) = y$ and $\mathrm{OPT}(\mathcal{I}) = V([N], 0)$. (By backward induction over the finite horizon, no randomized adaptive policy can exceed $V([N], 0)$.)

For each box $i \in [N]$, define its Weitzman reservation value $\sigma_i \in \mathbb{R}$ as the unique solution to $\mathbb{E}[(X_i - \sigma_i)^+] = c_i$ when $c_i > 0$ (which exists and is unique because $\sigma \mapsto \mathbb{E}[(X_i - \sigma)^+]$ is continuous, strictly decreasing on $(-\infty, \max\mathrm{supp}(X_i)]$, takes value $0$ at $\max\mathrm{supp}(X_i)$, and equals $\mu_i - \sigma \to +\infty$ for $\sigma \le 0$), and set $\sigma_i := \max\mathrm{supp}(X_i)$ when $c_i = 0$. Define the capped prize $\kappa_i := \min(X_i, \sigma_i)$ and $M_S := \max_{i \in S} \kappa_i$ (with $M_\emptyset := -\infty$).

Let $W(S, y)$ be the optimal expected payoff on $(S, y)$ over **obligatory-inspection** policies (policies forbidden from selecting an unopened box, so stopping yields $y$).

**Lemma 1 (Weitzman / Kleinberg–Waggoner–Weyl Identity).**
For every $S \subseteq [N]$ and $y \ge 0$,
$$
W(S, y) = \mathbb{E}\big[\max(y, M_S)\big].
$$

*Proof.* For any obligatory-inspection policy on $(S, y)$, let $I_i \in \{0,1\}$ indicate whether $i \in S$ is inspected, $A_i \in \{0,1\}$ whether $i$ is selected ($A_i \le I_i$), and $A_0 \in \{0,1\}$ whether the outside value $y$ is selected ($A_0 + \sum_{i \in S} A_i \le 1$). Because $I_i$ depends only on prizes realized before inspecting $i$ (and policy randomness independent of $X_i$), $I_i$ is independent of $X_i$, so $\mathbb{E}[I_i c_i] = \mathbb{E}[I_i (X_i - \sigma_i)^+]$. Pointwise, using $X_i - (X_i - \sigma_i)^+ = \kappa_i$, $A_i \le I_i$, and $y \ge 0$:
$$
A_0 y + \sum_{i \in S} \big(A_i X_i - I_i (X_i - \sigma_i)^+\big)
= A_0 y + \sum_{i \in S} \big(A_i \kappa_i - (I_i - A_i)(X_i - \sigma_i)^+\big)
\le A_0 y + \sum_{i \in S} A_i \kappa_i \le \max(y, M_S).
$$
Taking expectations gives $W(S, y) \le \mathbb{E}[\max(y, M_S)]$. Equality is achieved by Weitzman's index rule: sort $S$ as $i_1, \dots, i_r$ with $\sigma_{i_1} \ge \dots \ge \sigma_{i_r}$, maintain $Y_0 = y$, and for $t = 1, \dots, r$ inspect $i_t$ iff $\sigma_{i_t} > Y_{t-1}$ (updating $Y_t = \max(Y_{t-1}, X_{i_t})$), stopping with $Y_{t-1}$ once $\sigma_{i_t} \le Y_{t-1}$. Whenever $i_t$ is inspected and $X_{i_t} > \sigma_{i_t}$, we immediately get $Y_t \ge X_{i_t} > \sigma_{i_t} \ge \sigma_{i_s}$ for all $s > t$, so the rule stops and selects $i_t$ (making $(I_{i_t} - A_{i_t})(X_{i_t} - \sigma_{i_t})^+ = 0$). Furthermore, if $M := \max(y, M_S) > y$ and $t^*$ is the first index with $\kappa_{i_{t^*}} = M$, then every $t < t^*$ has $\kappa_{i_t} < M \le \sigma_{i_{t^*}} \le \sigma_{i_t}$, hence $X_{i_t} = \kappa_{i_t} < \sigma_{i_{t^*}}$, so $i_{t^*}$ is necessarily inspected and produces a selected prize with capped value $M$; if $M = y$, no opened box ever exceeds $y$ and $y$ is selected. Thus both inequalities hold with pointwise equality. $\square$

**Lemma 2 (Exact Value Decomposition for PBNI).**
For every $S \subseteq [N]$ and every $y \ge 0$,
$$
V(S, y) = \max\big(V(S, 0),\; W(S, y)\big).
$$
*(This post-threshold obligatory-inspection decomposition parallels and streamlines known structural characterizations of optimal PBNI policies in Doval 2018, Beyhaghi–Cai 2023, and Fu–Li–Liu 2023.)*

*Proof.* We proceed by induction on $|S|$. For $S = \emptyset$, $V(\emptyset, y) = y = \max(0, y) = \max(V(\emptyset, 0), W(\emptyset, y))$. Assume the identity holds for all proper subsets $S' \subsetneq S$ and all $z \ge 0$. Clearly $V(S, y) \ge V(S, 0)$ (since $V(S, \cdot)$ is nondecreasing) and $V(S, y) \ge W(S, y)$ (every obligatory-inspection policy is feasible in PBNI), giving $V(S, y) \ge \max(V(S, 0), W(S, y))$.

For the reverse inequality, examine each action in the Bellman equation for $V(S, y)$:
1. Stopping with opened value $y$: $y \le W(S, y) \le \max(V(S, 0), W(S, y))$.
2. Stopping with an unopened box $i \in S$: $\mu_i \le V(S, 0) \le \max(V(S, 0), W(S, y))$.
3. Inspecting $i \in S$: let $S' := S \setminus \{i\}$. By the induction hypothesis, $V(S', \max(y, x)) = \max(V(S', 0), W(S', \max(y, x)))$ for every $x \ge 0$.
   - *Case 3a: $W(S', y) \ge V(S', 0)$.* Since $W(S', \cdot)$ is nondecreasing, $W(S', \max(y, x)) \ge W(S', y) \ge V(S', 0)$ for all $x \ge 0$, so $V(S', \max(y, x)) = W(S', \max(y, x))$. Inspecting $i$ followed by the optimal obligatory policy on $(S', \max(y, X_i))$ is a feasible obligatory policy on $(S, y)$, so
     $$
     -c_i + \mathbb{E}[V(S', \max(y, X_i))] = -c_i + \mathbb{E}[W(S', \max(y, X_i))] \le W(S, y).
     $$
   - *Case 3b: $W(S', y) < V(S', 0)$.* For every $x \le y$, we have $\max(y, x) = y$ and $W(S', x) \le W(S', y) < V(S', 0)$, so $V(S', \max(y, x)) = V(S', 0) = V(S', x) = V(S', \max(0, x))$. For every $x > y$, $\max(y, x) = x = \max(0, x)$, so again $V(S', \max(y, x)) = V(S', \max(0, x))$. Taking expectations gives
     $$
     -c_i + \mathbb{E}[V(S', \max(y, X_i))] = -c_i + \mathbb{E}[V(S', \max(0, X_i))] \le V(S, 0).
     $$

In every case the Bellman right-hand side is bounded by $\max(V(S, 0), W(S, y))$, completing the induction. $\square$

**Lemma 3 (Exact Single-Step Algebraic Identity).**
For any $S' \subseteq [N]$, any box $j \notin S'$, and any $\theta \in [0, \sigma_j]$,
$$
-c_j + \mathbb{E}\big[W(S', \max(\theta, X_j))\big] = W(S' \cup \{j\}, \theta) - \mathbb{E}\big[(\min(X_j, M_{S'}) - \sigma_j)^+\big].
$$

*Proof.* First verify the pointwise identity for all $x, z, s \in \mathbb{R}$:
$$
\max(x, z) - (x - s)^+ = \max(\min(x, s), z) - (\min(x, z) - s)^+.
$$
Indeed:
- If $x \le s$: $(x - s)^+ = 0$, $\min(x, s) = x$, and $\min(x, z) \le x \le s$, so both sides equal $\max(x, z)$.
- If $z \le s < x$: LHS $= x - (x - s) = s$; RHS $= \max(s, z) - 0 = s$.
- If $s < z \le x$: LHS $= x - (x - s) = s$; RHS $= z - (z - s) = s$.
- If $s < x < z$: LHS $= z - (x - s)$; RHS $= z - (x - s)$.

Now substitute $x = X_j$, $s = \sigma_j$, and $z = \max(\theta, M_{S'})$ (which is independent of $X_j$). Since $\theta \le \sigma_j$, we have $(\min(X_j, \max(\theta, M_{S'})) - \sigma_j)^+ = (\min(X_j, M_{S'}) - \sigma_j)^+$ pointwise (if $M_{S'} \le \sigma_j$ both sides are $0$; if $M_{S'} > \sigma_j$ then $\max(\theta, M_{S'}) = M_{S'}$). Taking expectations and applying Lemma 1 together with $\mathbb{E}[(X_j - \sigma_j)^+] = c_j$ yields the claim. $\square$

---

### Step 2: Self-Contained Regularization of CLIQUE

**Lemma 4 (CLIQUE $\le_p$ $d$-Regular CLIQUE).**
There is a deterministic polynomial-time reduction mapping any CLIQUE instance $(G_0, k)$ with $n_0 = |V(G_0)|$ to a $d$-regular simple graph $G = (V, E)$ and integer $k' \in [3, |V|]$ with $|V| \le \max(4, 2n_0^2 + 2n_0)$, $|V| \ge 4$, $d \ge 1$, and $M = |E| = |V|d/2 \ge 2$, such that $G_0$ has a $k$-clique if and only if $G$ has a $k'$-clique. Moreover, in the nontrivial regime ($n_0 \ge 4$, $k \ge 3$, $\Delta := \max_{v \in V(G_0)} \deg_{G_0}(v) \ge k - 1$) we have $k' = k$ and any $k$-clique in $G$ directly yields a $k$-clique in $G_0$ in $O(k)$ time by vertex projection, while trivial YES instances ($k \le 2$ or $n_0 \le 3$) are directly witnessed during the $O(n_0^2)$ preprocessing.

*Proof.* If $k \le 2$, $k > n_0$, $n_0 \le 3$, or $\Delta := \max_{v \in V(G_0)} \deg_{G_0}(v) < k - 1$, decide $(G_0, k)$ directly in $O(n_0^2)$ time and output $(K_4, 3)$ on YES or $(C_4, 3)$ on NO. Otherwise, $n_0 \ge 4$, $k \ge 3$, and $\Delta \ge k - 1 \ge 2$. Let $N_0 := \sum_{v \in V(G_0)} (\Delta - \deg_{G_0}(v))$. If $N_0 = 0$, $G_0$ is already $\Delta$-regular with $M = n_0 \Delta / 2 \ge 4$, so output $(G_0, k)$.

If $N_0 > 0$, set $N := \max(N_0, \Delta) \le n_0 \Delta < n_0^2$, and construct $G$ on vertex set $V^{(L)} \sqcup V^{(R)} \sqcup U_L \sqcup U_R$ with $|V^{(L)}| = |V^{(R)}| = n_0$ and $|U_L| = |U_R| = N$:
1. Place disjoint copies of $G_0$ on $V^{(L)}$ and $V^{(R)}$.
2. Index $U_L = \{u_0^L, \dots, u_{N-1}^L\}$ and $U_R = \{u_0^R, \dots, u_{N-1}^R\}$. Connect each $v \in V^{(L)}$ to $\Delta - \deg_{G_0}(v)$ distinct vertices in $\{u_0^L, \dots, u_{N_0 - 1}^L\}$ (disjointly across $v$, covering all $N_0$ vertices once), and analogously connect $V^{(R)}$ to $\{u_0^R, \dots, u_{N_0 - 1}^R\}$.
3. Add the $(\Delta - 1)$-regular bipartite circulant edges $\{u_i^L, u_{(i+t) \bmod N}^R\}$ for all $i \in \{0, \dots, N-1\}$ and $t \in \{1, \dots, \Delta - 1\}$. Because $N \ge \Delta$, these edges are simple and disjoint from all pairs $\{u_i^L, u_i^R\}$.
4. Add the matching $\{u_i^L, u_i^R\}$ for all $i \in \{N_0, \dots, N-1\}$.

Every vertex in $G$ has degree exactly $\Delta$: each $v \in V^{(L)}$ has degree $\deg_{G_0}(v) + (\Delta - \deg_{G_0}(v)) = \Delta$; each $u_i^L$ has degree $1$ (to $V^{(L)}$ if $i < N_0$, or to $u_i^R$ if $i \ge N_0$) plus $\Delta - 1$ (circulant edges to $U_R$), and symmetrically for $V^{(R)}$ and $U_R$. Also $|V(G)| = 2n_0 + 2N \le 2n_0^2 + 2n_0$ and $M = |V(G)|\Delta/2 \ge 4$.

For any $u \in U_L$, its neighborhood is contained in $\{v\} \cup U_R$ for at most one $v \in V^{(L)}$. Because $G$ has no edges inside $U_R$ and no edges between $V^{(L)}$ and $U_R$, $N_G(u)$ is an independent set, so $u$ lies in no triangle. Symmetrically, no vertex of $U_R$ lies in any triangle. Since $k \ge 3$ and there are no edges between $V^{(L)}$ and $V^{(R)}$, every $k$-clique in $G$ lies entirely in $V^{(L)}$ or entirely in $V^{(R)}$, giving a bijection with $k$-cliques of $G_0$. $\square$

---

### Step 3: Explicit Rational Construction of the PBNI Instance $\mathcal{I}(G, k)$

Fix a $d$-regular simple graph $G = (V, E)$ with $V = \{1, \dots, n\}$, $n \ge 4$, $d \ge 1$, $M := |E| = nd/2 \ge 2$, and target clique size $k \in \{3, \dots, n\}$. Enumerate $E = \{e_1, \dots, e_M\}$ and form the $2M$ mirrored edge rows:
$$
e(r) := \begin{cases} e_r & \text{if } 1 \le r \le M, \\ e_{2M + 1 - r} & \text{if } M + 1 \le r \le 2M. \end{cases}
$$
For each vertex $j \in \{1, \dots, n\}$ and row $r \in \{1, \dots, 2M\}$, define the integer weight
$$
w_{j, r} := 2r + \mathbf{1}_{j \in e(r)},
$$
and set $w_{\mathrm{top}} := 4M + 2$ and $y := 6M + 4$. Observe that $w_{j, 1} \in \{2, 3\}$, $w_{j, r} - w_{j, r-1} \in \{1, 2, 3\}$ for $2 \le r \le 2M$, $w_{\mathrm{top}} - w_{j, 2M} \in \{1, 2\}$, and $y - w_{\mathrm{top}} = 2M + 2 > 0$.

Define the exact positive integer constants:
$$
L_{\mathrm{pos}} := 4M^2 + 6M + 2d + 2, \qquad C_1 := \frac{4}{3} M(2M+1)(4M+1), \qquad C_2 := 4d(2M+1),
$$
$$
Q_{\mathrm{pos}} := C_1 + C_2 + w_{\mathrm{top}}^2 = \frac{32}{3}M^3 + 24M^2 + \left(\frac{52}{3} + 8d\right)M + 4d + 4.
$$
(Note that $M(2M+1)(4M+1) \equiv 0 \pmod 3$ for all $M \in \mathbb{Z}$, so $C_1, Q_{\mathrm{pos}} \in \mathbb{Z}_{>0}$.)

Set the scaling integer and exact rational $\delta$:
$$
D_\delta := (2M + 1)\, y^3 n^3, \qquad \delta := \frac{1}{D_\delta}.
$$
Set the rational tuning parameter
$$
A := \frac{L_{\mathrm{pos}} + \delta Q_{\mathrm{pos}}\!\left(k - \frac{1}{2}\right)}{y + \delta y^2\!\left(k - \frac{1}{2}\right)} = \frac{2 D_\delta L_{\mathrm{pos}} + Q_{\mathrm{pos}}(2k - 1)}{2 D_\delta y + y^2(2k - 1)}, \qquad \alpha_2 := A y^2 - Q_{\mathrm{pos}}.
$$

**Lemma 5 (Parameter Inequalities).**
For all $n \ge 4$, $d \ge 1$, $M = nd/2 \ge 2$, and $3 \le k \le n$:
1. $y L_{\mathrm{pos}} - Q_{\mathrm{pos}} = \frac{40}{3}M^3 + 28M^2 + \left(\frac{56}{3} + 4d\right)M + 4d + 4 > 13 M^3$;
2. $\delta y n = \frac{1}{(2M+1)y^2 n^2} \le \frac{1}{20480} < \frac{1}{2}$;
3. $0 < \frac{Q_{\mathrm{pos}}}{y^2} < A < \frac{L_{\mathrm{pos}}}{y} \le M < 2M + 1$;
4. $\alpha_2 = \frac{y L_{\mathrm{pos}} - Q_{\mathrm{pos}}}{1 + \delta y(k - \frac{1}{2})} > 8 M^3$.

*Proof.* (1) Direct expansion: $y L_{\mathrm{pos}} = (6M+4)(4M^2 + 6M + 2d + 2) = 24M^3 + 52M^2 + (36 + 12d)M + 8d + 8$; subtracting $Q_{\mathrm{pos}}$ gives $\frac{40}{3}M^3 + 28M^2 + (\frac{56}{3} + 4d)M + 4d + 4 > 13 M^3$.
(2) Since $M \ge 2$, $y = 6M + 4 \ge 16$, and $n \ge 4$, $(2M+1)y^2 n^2 \ge 5 \cdot 256 \cdot 16 = 20480$.
(3) By (1), $\frac{Q_{\mathrm{pos}}}{y^2} < \frac{L_{\mathrm{pos}}}{y}$; as $A$ is a strictly positive mediant of these two fractions, $\frac{Q_{\mathrm{pos}}}{y^2} < A < \frac{L_{\mathrm{pos}}}{y}$. Because $n \ge 4$ implies $2d = 4M/n \le M$, we have $L_{\mathrm{pos}} \le 4M^2 + 7M + 2$, and $M y - L_{\mathrm{pos}} \ge 2M^2 - 3M - 2 = (2M+1)(M-2) \ge 0$ for $M \ge 2$, so $\frac{L_{\mathrm{pos}}}{y} \le M$.
(4) Direct algebra gives $\alpha_2 = A y^2 - Q_{\mathrm{pos}} = \frac{y L_{\mathrm{pos}} - Q_{\mathrm{pos}}}{1 + \delta y(k - 1/2)} > \frac{13 M^3}{1 + \delta y n} > \frac{13 M^3}{3/2} = \frac{26}{3} M^3 > 8 M^3$. $\square$

Now define the remaining integer/rational parameters:
$$
\lambda := 2M + 2, \quad m_1 := 4M + 6, \quad m_r := m_1 + r - 1 \;\;(1 \le r \le 2M + 1), \quad \sigma := 6M + 7,
$$
$$
B := 12M + 11, \quad H := 20M + 20, \quad q := \frac{1}{2}, \quad T := m_1 - A - 1.
$$
By Lemma 5(3) ($0 < A < M$), we have $3M + 5 < T < 4M + 5 < m_1 = 4M + 6$, $m_{2M+1} = 6M + 6 = \sigma - 1$, $B - \sigma = 6M + 4 = y$, and $H - T > 16M + 15 > B > \sigma$.

**Definition of the $N = n + 1$ Boxes of $\mathcal{I}(G, k)$:**
- **Vertex boxes $j \in \{1, \dots, n\}$:**
  Box $j$ has support $\{0, m_1, m_2, \dots, m_{2M}, m_{2M+1}, B\}$ (size $2M + 3$) with common denominator $1 + \delta y = \frac{D_\delta + y}{D_\delta}$ and strictly positive probabilities:
  $$
  d_j := \Pr[X_j = 0] = \frac{1}{1 + \delta y}, \qquad
  \Pr[X_j = m_1] = \frac{\delta w_{j,1}}{1 + \delta y},
  $$
  $$
  \Pr[X_j = m_r] = \frac{\delta(w_{j,r} - w_{j,r-1})}{1 + \delta y} \;\;(2 \le r \le 2M), \qquad
  \Pr[X_j = m_{2M+1}] = \frac{\delta(w_{\mathrm{top}} - w_{j,2M})}{1 + \delta y},
  $$
  $$
  p_B := \Pr[X_j = B] = \frac{\delta(y - w_{\mathrm{top}})}{1 + \delta y} = \frac{\delta(2M+2)}{1 + \delta y}.
  $$
  These probabilities telescope to $\frac{1 + \delta y}{1 + \delta y} = 1$, and yield the exact CDF values
  $$
  F_j(0) = d_j = \frac{1}{1 + \delta y}, \qquad
  F_j(m_r) = \frac{1 + \delta w_{j,r}}{1 + \delta y} \;\;(1 \le r \le 2M), \qquad
  F_j(m_{2M+1}) = \frac{1 + \delta w_{\mathrm{top}}}{1 + \delta y}.
  $$
  Set the inspection cost of box $j$ to
  $$
  c_j := p_B (B - \sigma) = \frac{\delta(2M+2)y}{1 + \delta y} = \lambda (1 - d_j) > 0.
  $$
  Since $B$ is the unique point in $\mathrm{supp}(X_j)$ strictly above $\sigma$, $\mathbb{E}[(X_j - \sigma)^+] = p_B(B - \sigma) = c_j$, so **$\sigma_j = \sigma$ exactly** for every $j \in \{1, \dots, n\}$.
- **Backup box $b^*$ (box $n + 1$):**
  Box $b^*$ has support $\{0, H\}$ with probabilities $(q, 1-q) = (\frac{1}{2}, \frac{1}{2})$ and inspection cost $c_{b^*} := q T = \frac{1}{2} T > 0$. Its mean is $\mu_{b^*} = (1-q)H = 10M + 10$, and since $\frac{1}{2}(H - (H - T)) = \frac{1}{2} T = c_{b^*}$, its Weitzman reservation value is **$\sigma_{b^*} = H - T > B > \sigma$**.

**Bit-Length and Polynomial Size Check.**
All prizes are nonnegative integers $\le 20M + 20$. Every vertex-box probability and cost has denominator dividing $D_\delta + y = O(M^4 n^3)$ and numerator at most $D_\delta = O(M^4 n^3)$ (specifically, $\Pr[X_j = 0] = \frac{D_\delta}{D_\delta + y} = \frac{(2M+1)y^2 n^3}{(2M+1)y^2 n^3 + 1}$ has reduced numerator $O(M^3 n^3)$, all nonzero-prize probabilities have numerators at most $2M + 2 = O(M)$, and $c_j$ has numerator $(2M + 2)y = O(M^2)$). The cost $c_{b^*} = \frac{1}{2}(m_1 - 1 - A)$ has numerator and denominator bounded by $O(M^6 n^3)$. All numerators and denominators are therefore polynomially bounded in $n$ (bit length $O(\log(n M))$), and the total number of support points across all $n + 1$ boxes is $n(2M + 3) + 2 = O(n M)$. Hence the full binary input length is $L(\mathcal{I}) = O(n M \log(n M))$, and the instance is constructed in deterministic $\mathrm{poly}(n)$ time.

---

### Step 4: Exact Value Formula and Polynomial Relative Gap

Let $d_0 := \frac{1}{1 + \delta y}$ and $D_{\mathrm{all}} := \prod_{j=1}^n d_j = (1 + \delta y)^{-n}$. For any subset $R_0 \subseteq [n]$, write $F_{R_0}(u) := \prod_{j \in R_0} F_j(u)$ (with empty product $1$) and $M_{R_0} := \max_{j \in R_0} \kappa_j$.

**Lemma 6 (Auxiliary Bounds on Means and Survival Probability).**
1. $\sum_{j=1}^n \mu_j < \frac{1}{400} < 1$.
2. $D_{\mathrm{all}} > 1 - \delta y n > \frac{1}{2}$ and $\frac{1}{D_{\mathrm{all}}} - 1 < 2 \delta y n$.
3. $\mathrm{OPT}(\mathcal{I}) < 10M + 11$.

*Proof.* (1) For each $j \in [n]$, $\mu_j \le (1 - d_0) B < \delta y B = \frac{12M+11}{(2M+1)(6M+4)^2 n^3} < \frac{3}{(2M+1)(6M+4) n^3}$ (since $12M + 11 < 3(6M + 4)$). Summing over $n$ boxes gives $\sum_{j=1}^n \mu_j < \frac{3}{(2M+1)(6M+4) n^2} \le \frac{3}{5 \cdot 16 \cdot 16} < \frac{1}{400}$.
(2) Because $\frac{1}{1+\delta y} = 1 - \frac{\delta y}{1+\delta y} > 1 - \delta y > 0$, Bernoulli's inequality yields $D_{\mathrm{all}} = (1 + \delta y)^{-n} > (1 - \delta y)^n \ge 1 - \delta y n > 1 - \frac{1}{20480} > \frac{1}{2}$, and $\frac{1}{D_{\mathrm{all}}} - 1 = \frac{1 - D_{\mathrm{all}}}{D_{\mathrm{all}}} < \frac{\delta y n}{1 - \delta y n} < 2 \delta y n$.
(3) Every feasible policy has gross reward at most $\mathbb{E}[\max(X_{b^*}, \max_{j \in [n]} X_j)] \le \mu_{b^*} + \sum_{j=1}^n \mu_j < 10M + 11$, and costs are nonnegative. $\square$

For each subset $R_0 \subseteq [n]$ of size $S = |R_0|$, define the rational numbers
$$
\Phi(R_0) := -A(1 + \delta y)^S + \sum_{r=1}^{2M} \prod_{j \in R_0} (1 + \delta w_{j,r}) + (1 + \delta w_{\mathrm{top}})^S,
$$
$$
\theta_{\mathrm{term}}(R_0) := m_1 - (\sigma - T)(1 + \delta y)^S + \sum_{r=1}^{2M} \prod_{j \in R_0}(1 + \delta w_{j,r}) + (1 + \delta w_{\mathrm{top}})^S,
$$
$$
\theta_0(R_0) := m_1 - \frac{\lambda}{D_{\mathrm{all}}} + \Phi(R_0).
$$
Notice that since $\sigma - T = (m_1 + 2M + 1) - (m_1 - A - 1) = A + 2M + 2 = A + \lambda$,
$$
\theta_{\mathrm{term}}(R_0) - \theta_0(R_0) = \lambda \left(\frac{1}{D_{\mathrm{all}}} - (1 + \delta y)^S\right) = \lambda \left(\frac{1}{D_{\mathrm{all}}} - \frac{1}{F_{R_0}(0)}\right).
$$

**Lemma 7 (Exact Evaluation of $\theta_{\mathrm{term}}$, $\theta_0$, and $W([n+1], \theta_0)$).**
For every $R_0 \subseteq [n]$ (setting $\ell := n - |R_0|$):
1. $3M + 3 < \theta_0(R_0) \le \theta_{\mathrm{term}}(R_0) \le T < m_1$.
2. $W(R_0 \cup \{b^*\}, \theta_{\mathrm{term}}(R_0)) = \mu_{b^*}$.
3. For any ordering $A_{\mathrm{ord}} = (j_1, \dots, j_\ell)$ of $[n] \setminus R_0$, the two-phase policy $\pi^*(A_{\mathrm{ord}})$ that inspects $j_1, \dots, j_\ell$ in order while observing $0$, switches to Weitzman's obligatory policy on the remaining unopened boxes $S_t = [n+1] \setminus \{j_1, \dots, j_t\}$ with outside option $X_{j_t}$ at the first $t \in \{1, \dots, \ell\}$ with $X_{j_t} > 0$, and selects $b^*$ unopened if $X_{j_1} = \dots = X_{j_\ell} = 0$, has exact expected payoff
   $$
   \mathrm{Val}\big(\pi^*(A_{\mathrm{ord}})\big) = W\big([n+1],\; \theta_0(R_0)\big) = W([n+1], 0) + q D_{\mathrm{all}}\, \theta_0(R_0).
   $$

*Proof.* First compute $W(R' \cup \{b^*\}, z)$ for any $R' \subseteq [n]$ and $z \in [0, m_1]$. Because $\sigma_{b^*} > B > \sigma \ge \kappa_j$ for all $j \in R'$, Lemma 1 gives
$$
W(R' \cup \{b^*\}, z) = (1 - q)\sigma_{b^*} + q\,\mathbb{E}\big[\max(z, M_{R'})\big].
$$
Since $\max(z, M_{R'})$ takes values in $\{z, m_1, \dots, m_{2M+1}, \sigma\}$ with CDF $F_{R'}(0)$ at $z$ and $F_{R'}(m_r)$ at $m_r$, Abel summation (with $m_{r+1} - m_r = 1$ for $1 \le r \le 2M$ and $\sigma - m_{2M+1} = 1$) gives
$$
\mathbb{E}\big[\max(z, M_{R'})\big] = \sigma - (m_1 - z) F_{R'}(0) - \sum_{r=1}^{2M+1} F_{R'}(m_r). \tag{$\star$}
$$
Setting $R' = R_0$ and solving $\mathbb{E}[\max(z, M_{R_0})] = T$ for $z$ yields
$$
z = m_1 - \frac{\sigma - T}{F_{R_0}(0)} + \sum_{r=1}^{2M+1} \frac{F_{R_0}(m_r)}{F_{R_0}(0)} = \theta_{\mathrm{term}}(R_0),
$$
using $\frac{1}{F_{R_0}(0)} = (1+\delta y)^S$ and $\frac{F_{R_0}(m_r)}{F_{R_0}(0)} = \prod_{j \in R_0}(1+\delta w_{j,r})$ ($r \le 2M$) and $(1+\delta w_{\mathrm{top}})^S$ ($r = 2M+1$). Because $\mathbb{E}[\max(0, M_{R_0})] \le \sum_{j=1}^n \mu_j < 1 < T$ (Lemma 6(1)), the unique solution $z$ satisfies $T - 1 < T - \mathbb{E}[\max(0, M_{R_0})] \le z \le T < m_1$ (since $z \le \mathbb{E}[\max(z, M_{R_0})] \le z + \mathbb{E}[\max(0, M_{R_0})]$ for all $z \ge 0$, including $R_0 = \emptyset$ where $\max(0, M_\emptyset) = 0$). Thus $z = \theta_{\mathrm{term}}(R_0) \in (T - 1, T] \subset (0, m_1)$, and since $\mu_{b^*} = (1-q)H = (1-q)\sigma_{b^*} + q T$, we obtain $W(R_0 \cup \{b^*\}, \theta_{\mathrm{term}}(R_0)) = \mu_{b^*}$, proving (2).

Next, by Lemma 6(2),
$$
0 \le \theta_{\mathrm{term}}(R_0) - \theta_0(R_0) \le \lambda \left(\frac{1}{D_{\mathrm{all}}} - 1\right) < (2M + 2) \cdot 2 \delta y n = \frac{4(M + 1)}{(2M + 1) y^2 n^2} < 1,
$$
so $\theta_0(R_0) > \theta_{\mathrm{term}}(R_0) - 1 > T - 2 > 3M + 3 > 0$, proving (1).

For (3), let $S_\ell := R_0 \cup \{b^*\}$ and $S_{t-1} := S_t \cup \{j_t\}$ for $t = \ell, \ell-1, \dots, 1$, so $S_0 = [n+1]$. Define recursively $\theta_t$ for $t = \ell, \dots, 0$ by $\theta_\ell := \theta_{\mathrm{term}}(R_0)$ and
$$
\theta_{t-1} := \theta_t - \frac{(1-q) c_{j_t}}{q F_{S_{t-1} \setminus \{b^*\}}(0)}.
$$
Because $q = \frac{1}{2}$ and $c_j = \lambda(1 - d_0)$, each step subtracts
$$
\frac{\lambda(1 - d_0)}{F_{S_{t-1} \setminus \{b^*\}}(0)} = \lambda \left(\frac{1}{F_{S_{t-1} \setminus \{b^*\}}(0)} - \frac{1}{F_{S_t \setminus \{b^*\}}(0)}\right),
$$
which telescopes from $t = \ell$ down to $t = 0$ to $\theta_\ell - \lambda\big(\frac{1}{D_{\mathrm{all}}} - \frac{1}{F_{R_0}(0)}\big) = \theta_0(R_0)$, with $0 < \theta_0 \le \theta_1 \le \dots \le \theta_\ell < m_1$.

Let $u_t$ be the conditional expected payoff of $\pi^*(A_{\mathrm{ord}})$ starting at $(S_t, 0)$ along the all-zeros path. At $t = \ell$, $u_\ell = \mu_{b^*} = W(S_\ell, \theta_\ell)$. Inductively assuming $u_t = W(S_t, \theta_t)$, because $\theta_t < m_1$ and every nonzero prize $x \in \mathrm{supp}(X_{j_t})$ satisfies $x \ge m_1 > \theta_t$, we have $\max(\theta_t, X_{j_t}) = \theta_t$ when $X_{j_t} = 0$ and $\max(\theta_t, X_{j_t}) = X_{j_t}$ when $X_{j_t} > 0$. Therefore
$$
u_{t-1} = -c_{j_t} + \Pr[X_{j_t} = 0]\, W(S_t, \theta_t) + \mathbb{E}\big[\mathbf{1}_{X_{j_t} > 0}\, W(S_t, X_{j_t})\big]
= -c_{j_t} + \mathbb{E}\big[W(S_t, \max(\theta_t, X_{j_t}))\big].
$$
Apply Lemma 3 (valid since $\theta_t < m_1 < \sigma = \sigma_{j_t}$):
$$
u_{t-1} = W(S_{t-1}, \theta_t) - \mathbb{E}\big[(\min(X_{j_t}, M_{S_t}) - \sigma)^+\big].
$$
Since $b^* \in S_t$ and every $i \in S_t \setminus \{b^*\}$ has $\kappa_i \le \sigma < B < \sigma_{b^*}$: when $\kappa_{b^*} = 0$ (prob $q$), $M_{S_t} \le \sigma$ so $(\min(X_{j_t}, M_{S_t}) - \sigma)^+ = 0$; when $\kappa_{b^*} = \sigma_{b^*}$ (prob $1-q$), $M_{S_t} = \sigma_{b^*} > B \ge X_{j_t}$ so $(\min(X_{j_t}, M_{S_t}) - \sigma)^+ = (X_{j_t} - \sigma)^+$. By independence, $\mathbb{E}[(\min(X_{j_t}, M_{S_t}) - \sigma)^+] = (1-q)\mathbb{E}[(X_{j_t} - \sigma)^+] = (1-q) c_{j_t}$. Finally, by $(\star)$, for any $a, b \in [0, m_1]$ we have $W(S_{t-1}, b) - W(S_{t-1}, a) = q F_{S_{t-1} \setminus \{b^*\}}(0)(b - a)$, so
$$
u_{t-1} = W(S_{t-1}, \theta_t) - (1-q) c_{j_t} = W(S_{t-1}, \theta_{t-1}).
$$
At $t = 0$, $\mathrm{Val}(\pi^*(A_{\mathrm{ord}})) = u_0 = W([n+1], \theta_0(R_0)) = W([n+1], 0) + q D_{\mathrm{all}}\,\theta_0(R_0)$, where the last equality follows again from $(\star)$ on $[0, m_1]$. $\square$

**Lemma 8 (Exact Quadratic Expansion of $\Phi(R_0)$ and Clique Separation).**
For every $R_0 \subseteq [n]$ of size $S = |R_0|$ with $e(R_0) := |\{e \in E : e \subseteq R_0\}|$ induced edges,
$$
\Phi(R_0) = C_0 - \frac{1}{2}\delta^2 \alpha_2 (S - k)^2 + 2\delta^2 e(R_0) + E_3(R_0), \qquad |E_3(R_0)| \le \frac{1}{4}\delta^2,
$$
where $C_0 := 2M + 1 - A + \frac{1}{2}\delta^2 \alpha_2 k^2$ is independent of $R_0$. Consequently:
1. Every $R_0$ with $|R_0| \neq k$ satisfies $\Phi(R_0) < \Phi(R_0') - 27\delta^2$ for every $R_0'$ with $|R_0'| = k$.
2. If $G$ has a $k$-clique, then $\max_{R_0} \Phi(R_0) \ge C_0 + 2\delta^2 \binom{k}{2} - \frac{1}{4}\delta^2$.
3. If $G$ has no $k$-clique, then $\max_{R_0} \Phi(R_0) \le C_0 + 2\delta^2 \binom{k}{2} - \frac{7}{4}\delta^2$.

*Proof.* For any $a_1, \dots, a_S \in [0, y]$ with $0 \le S \le n$, expand
$$
\prod_{j=1}^S (1 + \delta a_j) = 1 + \delta \sum_{j=1}^S a_j + \delta^2 \sum_{1 \le i < j \le S} a_i a_j + R_3(a_1, \dots, a_S),
$$
where $0 \le R_3(a_1, \dots, a_S) = \sum_{t=3}^S \delta^t \sum_{i_1 < \dots < i_t} a_{i_1} \cdots a_{i_t} \le \sum_{t=3}^S \binom{S}{t}(\delta y)^t$. Using $\binom{S}{t} \le n^t / t!$, $t! \ge 6 \cdot 2^{t-3}$ for $t \ge 3$, and $\delta y n \le \frac{1}{2}$ (Lemma 5(2)),
$$
0 \le R_3(a_1, \dots, a_S) \le \frac{(\delta y n)^3}{6} \sum_{t=0}^\infty \left(\frac{\delta y n}{2}\right)^t \le \frac{(\delta y n)^3}{6} \cdot \frac{4}{3} = \frac{2}{9}(\delta y n)^3 < \frac{1}{4}(\delta y n)^3.
$$
Now sum the constant, linear, and quadratic terms across $\Phi(R_0)$:
- **Constant term:** $-A + 2M + 1$.
- **Linear term (coefficient of $\delta$):** For every vertex $j \in [n]$, because $G$ is $d$-regular and every edge appears twice in the $2M$ mirrored rows,
  $$
  \sum_{r=1}^{2M} w_{j,r} + w_{\mathrm{top}} = 2 \sum_{r=1}^{2M} r + 2\deg_G(j) + (4M + 2) = 2M(2M+1) + 2d + 4M + 2 = L_{\mathrm{pos}},
  $$
  so the linear term is $\delta(-A y + L_{\mathrm{pos}}) S$.
- **Quadratic term (coefficient of $\delta^2$):** For any two distinct vertices $i \neq j$:
  $$
  \sum_{r=1}^{2M} w_{i,r} w_{j,r} + w_{\mathrm{top}}^2
  = 4\sum_{r=1}^{2M} r^2 + 2\sum_{r=1}^{2M} r(\mathbf{1}_{i \in e(r)} + \mathbf{1}_{j \in e(r)}) + \sum_{r=1}^{2M} \mathbf{1}_{i \in e(r)}\mathbf{1}_{j \in e(r)} + w_{\mathrm{top}}^2.
  $$
  Here $4\sum_{r=1}^{2M} r^2 = \frac{4}{3}M(2M+1)(4M+1) = C_1$. Each edge $e_t$ occurs at mirrored rows $t$ and $2M+1-t$ whose indices sum to $2M+1$, so $\sum_{r=1}^{2M} r\,\mathbf{1}_{i \in e(r)} = d(2M+1)$, making the second term $4d(2M+1) = C_2$. Because $i \neq j$, $\mathbf{1}_{i \in e(r)}\mathbf{1}_{j \in e(r)} = 1$ iff $e(r) = \{i, j\}$, which occurs at exactly $2$ mirrored rows if $\{i, j\} \in E$ and $0$ rows otherwise. Thus $\sum_{r=1}^{2M} w_{i,r} w_{j,r} + w_{\mathrm{top}}^2 = Q_{\mathrm{pos}} + 2\mathbf{1}_{\{i, j\} \in E}$. Summing over all $\binom{S}{2}$ unordered pairs $\{i, j\} \subseteq R_0$ gives
  $$
  \delta^2(-A y^2 + Q_{\mathrm{pos}})\frac{S(S-1)}{2} + 2\delta^2 e(R_0) = -\delta^2 \alpha_2 \frac{S(S-1)}{2} + 2\delta^2 e(R_0).
  $$
- **Exact square completion:** By definition of $A$, $-A y + L_{\mathrm{pos}} = \delta (A y^2 - Q_{\mathrm{pos}})(k - \frac{1}{2}) = \delta \alpha_2 (k - \frac{1}{2})$. Combining the linear and quadratic $S$-terms:
  $$
  \delta^2 \alpha_2 \left[\left(k - \frac{1}{2}\right) S - \frac{S(S-1)}{2}\right] = \delta^2 \alpha_2 \left(k S - \frac{S^2}{2}\right) = \frac{1}{2}\delta^2 \alpha_2 k^2 - \frac{1}{2}\delta^2 \alpha_2 (S - k)^2.
  $$
- **Remainder bound:** The negative term $-A(1+\delta y)^S$ contributes a remainder in $[-\frac{A}{4}(\delta y n)^3, 0]$, and the $2M+1$ positive products (each with $a_j \le w_{\mathrm{top}} < y$) contribute a remainder in $[0, \frac{2M+1}{4}(\delta y n)^3]$. Since $0 < A < 2M + 1$ (Lemma 5(3)) and $\delta = \frac{1}{(2M+1)y^3 n^3}$,
  $$
  |E_3(R_0)| \le \frac{2M + 1}{4} (\delta y n)^3 = \frac{2M + 1}{4} \delta^2 (\delta y^3 n^3) = \frac{1}{4}\delta^2.
  $$

For (1), if $|R_0| = S \neq k$ and $|R_0'| = k$, then $(S-k)^2 \ge 1$, $\alpha_2 > 8 M^3$ (Lemma 5(4)), $e(R_0) \le M$, and $e(R_0') \ge 0$, so
$$
\Phi(R_0') - \Phi(R_0) \ge \frac{1}{2}\delta^2 \alpha_2 - 2\delta^2 M - \frac{1}{2}\delta^2 > \left(4M^3 - 2M - \frac{1}{2}\right)\delta^2 \ge \frac{55}{2}\delta^2 > 27\delta^2.
$$
Claims (2) and (3) follow immediately from (1) and the fact that every $k$-subset $R_0$ has $e(R_0) = \binom{k}{2}$ iff $R_0$ is a $k$-clique and $e(R_0) \le \binom{k}{2} - 1$ otherwise. $\square$

---

### Step 5: Exact Bounds on Arbitrary Policies and Witness Extraction on $\mathbf{0}$

We now bound **every** deterministic feasible policy $\pi$ on $\mathcal{I}(G, k)$ in terms of its trajectory on the all-zeros realization $\mathbf{0} = (0, \dots, 0)$ (where every box returns $0$).

**Lemma 9 (All-Subsets Post-Threshold Weitzman Property).**
For every nonempty subset $S \subseteq [n+1]$ and every $x \ge m_1$, $V(S, x) = W(S, x)$.

*Proof.* By Lemma 2, $V(S, x) = \max(V(S, 0), W(S, x))$, so it suffices to show $V(S, 0) \le W(S, m_1)$. We prove $V(S, 0) \le W(S, m_1)$ by induction on $|S|$. For $|S| = 0$, $V(\emptyset, 0) = 0 \le m_1 = W(\emptyset, m_1)$. For $|S| \ge 1$, examine each action in the Bellman equation for $V(S, 0)$:
- Stopping with $0$: $0 \le m_1 \le W(S, m_1)$.
- Stopping with an unopened box $i \in S$:
  - If $i \in [n]$, then $\mu_i < 1 < m_1 \le W(S, m_1)$ (Lemma 6(1)).
  - If $i = b^*$, then $W(S, m_1) \ge W(\{b^*\}, m_1) = (1-q)\sigma_{b^*} + q m_1 > (1-q)\sigma_{b^*} + q T = \mu_{b^*}$ because $m_1 > T$.
- Inspecting $i \in S$: let $S' := S \setminus \{i\}$. By the induction hypothesis, $V(S', 0) \le W(S', m_1)$, so by Lemma 2, $V(S', x) = \max(V(S', 0), W(S', x)) \le W(S', \max(m_1, x))$ for all $x \ge 0$. Hence
  $$
  -c_i + \mathbb{E}[V(S', X_i)] \le -c_i + \mathbb{E}[W(S', \max(m_1, X_i))] \le W(S, m_1),
  $$
  since inspecting $i$ then running the optimal obligatory policy on $(S', \max(m_1, X_i))$ is a feasible obligatory policy on $(S, m_1)$. $\square$

**Lemma 10 (Universal Bound on Any Deterministic Policy via Its Zero-Path).**
Let $\pi$ be any deterministic feasible policy on $\mathcal{I}(G, k)$. Run $\pi$ on the all-zeros realization $\mathbf{0}$, letting $(j_1, \dots, j_\ell)$ ($\ell \in \{0, \dots, n+1\}$) be the sequence of boxes inspected by $\pi$ on $\mathbf{0}$ and $S_\ell := [n+1] \setminus \{j_1, \dots, j_\ell\}$ the remaining unopened boxes when $\pi$ stops on $\mathbf{0}$.
1. **Case (a) ($\pi$ stops on $\mathbf{0}$ by selecting $b^*$ unopened):** Then $b^* \in S_\ell$, $R_0(\pi) := S_\ell \setminus \{b^*\} \subseteq [n]$, and
   $$
   \mathrm{Val}(\pi) \le W\big([n+1],\; \theta_0(R_0(\pi))\big) = W([n+1], 0) + q D_{\mathrm{all}}\,\theta_0(R_0(\pi)).
   $$
2. **Case (b) ($\pi$ does not stop on $\mathbf{0}$ by selecting $b^*$ unopened):** Then
   $$
   \mathrm{Val}(\pi) < \mathrm{OPT}(\mathcal{I}) - \frac{3}{2}.
   $$

*Proof.*
- **Case (a):** Modify $\pi$ to $\pi^*$ by keeping $\pi$'s exact inspections $(j_1, \dots, j_\ell)$ and terminal action (selecting $b^*$ unopened) along the all-zeros path, and replacing $\pi$'s continuation at the first step $t \in \{1, \dots, \ell\}$ where $X_{j_t} > 0$ with the optimal continuation policy on $(S_t, X_{j_t})$. Clearly $\mathrm{Val}(\pi) \le \mathrm{Val}(\pi^*)$. Every nonzero realization $x \in \mathrm{supp}(X_{j_t})$ satisfies $x \ge m_1$, so by Lemma 9, $V(S_t, x) = W(S_t, x)$. Thus $\pi^*$ is precisely the two-phase policy $\pi^*(j_1, \dots, j_\ell)$ of Lemma 7(3), whence $\mathrm{Val}(\pi) \le \mathrm{Val}(\pi^*) = W([n+1], \theta_0(R_0(\pi)))$.

- **Subcase (b1) ($b^* \in S_\ell$, but at the all-zeros leaf $(S_\ell, 0)$ policy $\pi$ selects nothing, an opened box of value $0$, or an unopened vertex box $\tilde{b} \in S_\ell \setminus \{b^*\}$):** At this leaf, $\pi$ receives gross expected continuation reward at most $\max_{j \in [n]} \mu_j < 1$ (Lemma 6(1)). Form a feasible policy $\pi'$ identical to $\pi$ everywhere except that at the all-zeros leaf $(S_\ell, 0)$ it selects $b^*$ unopened (receiving $\mu_{b^*} = 10M + 10$). Because the all-zeros leaf is reached with probability $\prod_{t=1}^\ell d_{j_t} \ge D_{\mathrm{all}} > \frac{1}{2}$ (Lemma 6(2)),
  $$
  \mathrm{OPT}(\mathcal{I}) - \mathrm{Val}(\pi) \ge \mathrm{Val}(\pi') - \mathrm{Val}(\pi) > \frac{1}{2}(10M + 10 - 1) \ge \frac{29}{2} > \frac{3}{2}.
  $$

- **Subcase (b2) ($b^* \notin S_\ell$, so $\pi$ inspects $b^*$ at some step $t^* \in \{1, \dots, \ell\}$ along $\mathbf{0}$):** Here $j_1, \dots, j_{t^*-1} \in [n]$ and $j_{t^*} = b^*$. Modify $\pi$ to $\pi^*$ by following $\pi$ on $\mathbf{0}$ up to inspecting $b^*$ at step $t^*$, and playing optimally from every branch thereafter (i.e., after any $X_{j_t} > 0$ for $t < t^*$, and after observing $X_{b^*}$ at step $t^*$). Then $\mathrm{Val}(\pi) \le \mathrm{Val}(\pi^*)$. Because $H > B \ge \max_{j \in [n]} \max\mathrm{supp}(X_j)$ and all inspection costs are nonnegative, stopping immediately with $H$ dominates any further action once $X_{b^*} = H$, so $V(S_{t^*}, H) = H$. Hence at the node $(S_{t^*-1}, 0)$ just before inspecting $b^*$, $\pi^*$ achieves conditional expected continuation value
  $$
  u_{t^*-1} = -c_{b^*} + (1-q)H + q\,V(S_{t^*}, 0) = (1-q)\sigma_{b^*} + q\,V(S_{t^*}, 0).
  $$
  Since $S_{t^*} \subseteq [n]$, $V(S_{t^*}, 0) \le \mathbb{E}[\max_{j \in [n]} X_j] \le \sum_{j=1}^n \mu_j < 1$ (Lemma 6(1)). Now form a feasible policy $\pi'$ identical to $\pi^*$ except that at the node $(S_{t^*-1}, 0)$ (reached with probability $\prod_{t=1}^{t^*-1} d_{j_t} \ge D_{\mathrm{all}} > \frac{1}{2}$) it stops and selects $b^*$ unopened, receiving $\mu_{b^*} = (1-q)\sigma_{b^*} + q T$. Then
  $$
  \mathrm{OPT}(\mathcal{I}) - \mathrm{Val}(\pi) \ge \mathrm{Val}(\pi') - \mathrm{Val}(\pi^*) > D_{\mathrm{all}}\, q(T - 1) > \frac{1}{4}(3M + 4) \ge \frac{10}{4} > \frac{3}{2}. \quad \square
  $$

**Proof of the Main Theorem.**
Combining Lemma 7(3) and Lemma 10, the exact optimal value of $\mathcal{I}(G, k)$ is
$$
\mathrm{OPT}(\mathcal{I}) = W([n+1], 0) + q D_{\mathrm{all}} \max_{R_0 \subseteq [n]} \theta_0(R_0)
= W([n+1], 0) + q D_{\mathrm{all}} \left(m_1 - \frac{\lambda}{D_{\mathrm{all}}} + \max_{R_0 \subseteq [n]} \Phi(R_0)\right),
$$
which is attained by the deterministic policy $\pi^*(A_{\mathrm{ord}})$ for any ordering $A_{\mathrm{ord}}$ of $[n] \setminus R_0^*$ where $R_0^* \in \arg\max_{R_0} \Phi(R_0)$.

Define the polynomial-time computable rational midpoint threshold and accuracy parameter:
$$
\tau_{\mathrm{mid}} := W([n+1], 0) + q D_{\mathrm{all}}\!\left(m_1 - \frac{\lambda}{D_{\mathrm{all}}} + C_0 + 2\delta^2\binom{k}{2} - \delta^2\right),
\qquad
\varepsilon := \frac{3\delta^2}{64(10M + 11)} = \frac{3}{64(10M+11) D_\delta^2}.
$$
(Note that $W([n+1], 0)$ is computed in exact polynomial time via $(\star)$ at $z = 0$ since each $F_{[n]}(m_r) = \prod_{j=1}^n F_j(m_r)$ is a product of $n$ rationals of $O(\log(nM))$ bits; and $1/\varepsilon = \frac{64}{3}(10M+11)(2M+1)^2(6M+4)^6 n^6 = O(M^9 n^6) = \mathrm{poly}(n)$.)

By Lemma 8 and $q D_{\mathrm{all}} > \frac{1}{4}$ (Lemma 6(2)):
- **YES case ($G$ has a $k$-clique):** $\max_{R_0} \Phi(R_0) \ge C_0 + 2\delta^2\binom{k}{2} - \frac{1}{4}\delta^2$, so
  $$
  \mathrm{OPT}(\mathcal{I}) - \tau_{\mathrm{mid}} \ge q D_{\mathrm{all}} \cdot \frac{3}{4}\delta^2 > \frac{3}{16}\delta^2 = 4\varepsilon(10M + 11) > 4\varepsilon\,\mathrm{OPT}(\mathcal{I})
  $$
  by Lemma 6(3).
- **NO case ($G$ has no $k$-clique):** $\max_{R_0} \Phi(R_0) \le C_0 + 2\delta^2\binom{k}{2} - \frac{7}{4}\delta^2$, so
  $$
  \tau_{\mathrm{mid}} - \mathrm{OPT}(\mathcal{I}) \ge q D_{\mathrm{all}} \cdot \frac{3}{4}\delta^2 > \frac{3}{16}\delta^2 > 4\varepsilon\,\mathrm{OPT}(\mathcal{I}).
  $$
This proves Claim 1 of the Main Theorem: any deterministic algorithm returning a rational estimate within $(1\pm\varepsilon)\mathrm{OPT}(\mathcal{I})$ in $\mathrm{poly}(L, 1/\varepsilon)$ time decides CLIQUE in polynomial time by comparing the estimate to $\tau_{\mathrm{mid}}$, implying $\mathrm{P} = \mathrm{NP}$.

Now suppose an algorithm with bit complexity $\mathrm{poly}(L, 1/\varepsilon)$ returns a (possibly randomized) feasible executable policy $\hat{\pi}$ with polynomial online work per history satisfying $\mathrm{Val}(\hat{\pi}) \ge (1-\varepsilon)\mathrm{OPT}(\mathcal{I})$. Let $(\Omega, \mathcal{F}, \mathbb{P})$ denote the probability space of $\hat{\pi}$'s execution random tape (which directly encompasses arbitrary stateful randomized executable policies). Fixing any random tape $\omega \in \Omega$ yields a deterministic feasible policy $\pi_\omega$, and because the prize space $\prod_i \mathrm{supp}(X_i)$ is finite, $\mathrm{Val}(\hat{\pi}) = \mathbb{E}_\omega[\mathrm{Val}(\pi_\omega)]$.

Consider the algorithm that runs $\hat{\pi}$ online once on the single realization $\mathbf{0}$ (feeding $0$ whenever $\hat{\pi}$ inspects a box), which halts in $\mathrm{poly}(L, 1/\varepsilon) = \mathrm{poly}(n_0)$ time by the online-work guarantee. Accept if and only if $\hat{\pi}$ stops by selecting $b^*$ unopened and the set $R_0$ of unopened vertex boxes is a $k$-clique in $G$ (checked in $O(k^2)$ time).
- If $G$ has no $k$-clique, the test accepts with probability **$0$**.
- If $G$ has a $k$-clique, let $E_{\mathrm{bad}} \subseteq \Omega$ be the event that $\pi_\omega$ does *not* stop on $\mathbf{0}$ by selecting $b^*$ unopened with $R_0(\pi_\omega)$ a $k$-clique. For every $\omega \in E_{\mathrm{bad}}$:
  - in Case (a) of Lemma 10, $R_0(\pi_\omega)$ is not a $k$-clique, so by Lemma 8, $\Phi(R_0(\pi_\omega)) \le C_0 + 2\delta^2\binom{k}{2} - \frac{7}{4}\delta^2$, giving $\mathrm{OPT}(\mathcal{I}) - \mathrm{Val}(\pi_\omega) \ge q D_{\mathrm{all}} \cdot \frac{3}{2}\delta^2 > \frac{3}{8}\delta^2$;
  - in Case (b) of Lemma 10, $\mathrm{OPT}(\mathcal{I}) - \mathrm{Val}(\pi_\omega) > \frac{3}{2} > \frac{3}{8}\delta^2$.

  Since $\mathrm{OPT}(\mathcal{I}) - \mathrm{Val}(\pi_\omega) \ge 0$ for all $\omega \in \Omega$, Markov's inequality yields
  $$
  \mathbb{P}(E_{\mathrm{bad}}) \cdot \frac{3}{8}\delta^2 \le \mathbb{E}_\omega\big[\mathrm{OPT}(\mathcal{I}) - \mathrm{Val}(\pi_\omega)\big]
  = \mathrm{OPT}(\mathcal{I}) - \mathrm{Val}(\hat{\pi}) \le \varepsilon\,\mathrm{OPT}(\mathcal{I}) < \frac{3}{64}\delta^2,
  $$
  whence $\mathbb{P}(E_{\mathrm{bad}}) < \frac{1}{8}$, and the extraction procedure accepts with probability $> \frac{7}{8}$ (and probability $1$ if $\hat{\pi}$ is deterministic, since $\mathbb{P}(E_{\mathrm{bad}}) \in \{0, 1\}$). Likewise, if the FPTAS algorithm itself is randomized and succeeds with probability at least $2/3$ in outputting a policy $\hat{\pi}$ attaining $\mathrm{Val}(\hat{\pi}) \ge (1-\varepsilon)\mathrm{OPT}(\mathcal{I})$, then the combined acceptance probability is at least $\frac{2}{3} \cdot \frac{7}{8} = \frac{7}{12} > \frac{1}{2}$ on YES instances and remains $0$ on NO instances.

Thus a (deterministic or randomized) FPTAS outputting a (possibly randomized) executable policy places CLIQUE in $\mathrm{RP}$ (so $\mathrm{NP} = \mathrm{RP}$), and a deterministic FPTAS outputting a deterministic policy places CLIQUE in $\mathrm{P}$ (so $\mathrm{P} = \mathrm{NP}$). Together with Lemma 4, this completes the proof. $\square$

## Adversarial checks

Every potential loophole in the reduction and proof was subjected to both analytical stress-testing and exact rational verification in `verify.py` (pure Python stdlib `fractions.Fraction`, exit code `0`):

1. **Consistency with the known PTAS (Beyhaghi–Cai 2023; Fu–Li–Liu 2023):**
   Our relative gap is $\frac{\mathrm{OPT}_{\mathrm{yes}} - \mathrm{OPT}_{\mathrm{no}}}{\mathrm{OPT}_{\mathrm{yes}}} = \Theta(\delta^2 / M) = \Theta(1 / (M^9 n^6))$, which decays polynomially rather than remaining $\Omega(1)$. Consequently, a PTAS with runtime $n^{\mathrm{poly}(1/\varepsilon)}$ or $2^{\mathrm{poly}(1/\varepsilon)}\mathrm{poly}(n)$ requires exponential time at $\varepsilon = 1/\mathrm{poly}(n)$, so our hardness result is completely consistent with existing PTAS algorithms and resolves the PTAS-vs-FPTAS boundary sharply.

2. **Check of alternative backup boxes, pure Weitzman, and immediate stopping:**
   - Pure Weitzman achieves $W([n+1], 0) = \mathrm{OPT} - q D_{\mathrm{all}}\theta_0^* < \mathrm{OPT} - \frac{3M+3}{4} < \mathrm{OPT} - 2$.
   - Leaving all boxes unopened ($R_0 = [n]$) yields $\mu_{b^*}$, which corresponds to $S = n \neq k$ (for $k < n$) and loses to every $k$-subset by $> \frac{27}{4}\delta^2$. In the boundary case $k = n$, $R_0 = [n]$ is the unique $n$-subset (inspecting zero boxes on $\mathbf{0}$), yielding $e([n]) = \binom{n}{2}$ on YES ($G = K_n$) and $e([n]) \le \binom{n}{2} - 1$ on NO, while every proper subset $S < n$ still loses by $> 27\delta^2$ under Lemma 8.
   - Using any vertex box $\tilde{b} \in [n]$ as the backup box (either without opening $b^*$, Subcase (b1), or after opening $b^*$, Subcase (b2)) loses at least $\frac{3}{2}$ in expected payoff.
   - In `verify.py` (`test_adversarial_suboptimal_policies`), all four classes of deviating policies (Pure Weitzman, Case (a) non-clique, Subcase (b1) with none/vertex box, and Subcase (b2) inspecting $b^*$ at depth $0$ and depth $2$) were evaluated in exact rational arithmetic on $K_3 \sqcup K_3$ and confirmed to satisfy every proved margin ($W_0$ gap $= 12.175$, Case (a) gap $= 2.000\,\delta^2$, Subcase (b1) gap $= 70.000$, Subcase (b2) gap $> 1.5$, minimum clique-extraction probability $p_{\min} = 0.9769 \ge 7/8$).

3. **Check of unrestricted adaptive policies (no structural assumptions):**
   In `test_exact_dp_on_regular_pairs`, an unrestricted exact-`Fraction` Bellman DP over all $2^{n+1}$ subsets and all reachable values $y$ (using zero structural lemmas) was executed on three matched YES/NO regular-graph pairs:
   - $K_3 \sqcup K_3$ vs $C_6$ ($n=6, d=2, k=3$): exact `Fraction` equality $\mathrm{OPT}_{\mathrm{DP}} = \mathrm{OPT}_{\mathrm{formula}}$, $\mathrm{gap}_{\theta_0}/\delta^2 = 2.000001 \ge 1.5$, $\mathrm{gap}_{\mathrm{OPT}}/\delta^2 = 0.999999 \ge 0.375$, $\mathrm{rel\_gap} = 4.423 \times 10^{-19} > 8\varepsilon$.
   - Prism $K_3 \square K_2$ vs $K_{3,3}$ ($n=6, d=3, k=3$): exact `Fraction` equality, $\mathrm{gap}_{\theta_0}/\delta^2 = 2.000000$, $\mathrm{gap}_{\mathrm{OPT}}/\delta^2 = 1.000000$, $\mathrm{rel\_gap} = 1.560 \times 10^{-20} > 8\varepsilon$.
   - $K_4 \sqcup K_4$ vs Cube $Q_3$ ($n=8, d=3, k=4$): exact `Fraction` equality, $\mathrm{gap}_{\theta_0}/\delta^2 = 4.000001$ (2-edge difference), $\mathrm{gap}_{\mathrm{OPT}}/\delta^2 = 2.000000$, $\mathrm{rel\_gap} = 4.873 \times 10^{-22} > 8\varepsilon$.
   In every instance, tracing the unrestricted optimal DP policy on $\mathbf{0}$ extracted a maximum-edge $k$-subset $R_0$ and terminated by selecting $b^*$ unopened. Phase-1 order invariance across permutations of $[n] \setminus R_0$ was also verified to exact `Fraction` equality.

4. **Check of Theorem 1 and edge cases ($c_i = 0$, $c_i > \mu_i$):**
   `test_theorem1_and_pointwise_identity` verified the pointwise single-step identity across all $6^3 = 216$ rational triples and verified Lemma 2 ($V(S, y) = \max(V(S, 0), W(S, y))$) on 20 diverse exact-rational 4-box instances (explicitly including $c_i = 0$ and $c_i > \mu_i$ where $\sigma_i < 0$) across all 16 subsets and 4 outside options.

5. **Check of the regularization corner cases and end-to-end pipeline:**
   `test_regularization` verified 8 edge-case graphs (pendant edges, isolated vertices, already-regular graphs, $n_0 = 3$, $\Delta = 1$, $k = 3$ and $k = 4$) for exact regularity, simple undirectedness, absence of triangles through $U_L \cup U_R$, and exact $k$-clique equivalence. `test_end_to_end_nonregular` verified the full composition `CLIQUE -> Regular -> PBNI` on $K_3$ with a pendant edge ($n_{\mathrm{reg}} = 16$, $M = 24$, 17 boxes, 40,862 total bits).

6. **Subtlety check on randomized vs deterministic policies:**
   Notice we did *not* claim $\mathrm{P} = \mathrm{NP}$ from a black-box *randomized* executable policy $\hat{\pi}$: because $\hat{\pi}$ is allowed internal randomness that is sampled online, simulating $\hat{\pi}$ on $\mathbf{0}$ yields a one-sided-error polynomial-time algorithm ($\mathrm{NP} = \mathrm{RP}$). When either the returned policy is deterministic or the algorithm outputs an approximate value, we obtain $\mathrm{P} = \mathrm{NP}$ directly.

## Lean plan

Every step of the proof uses pure finite rational algebra (zero calculus, zero measure theory, zero transcendental functions), making it unusually clean to formalize in Lean 4 + Mathlib.

### Module Architecture

1. **`PBNI/Model.lean` — Finite Rational PBNI & Policies:**
   - Define `Box := { supp : Finset (ℚ × ℚ) // (∀ p ∈ supp, 0 ≤ p.1 ∧ 0 < p.2) ∧ (∑ p ∈ supp, p.2) = 1 } × { c : ℚ // 0 ≤ c }`.
   - Define `Policy (S : Finset (Fin N))` inductively as a finite decision tree: `stopNone`, `stopOpened`, `stopUnopened (i ∈ S)`, or `inspect (i ∈ S) (next : ℚ → Policy (S.erase i))`.
   - Define exact rational evaluation `evalPolicy : Policy S → ℚ → ℚ`, Bellman optimum `V : Finset (Fin N) → ℚ → ℚ`, and obligatory optimum `W : Finset (Fin N) → ℚ → ℚ` (restricting out `stopUnopened`).

2. **`PBNI/Structure.lean` — Lemmas 1, 2, 3:**
   - Define `sigma (b : Box) : ℚ` via finite piecewise-linear inversion over sorted support, proving `E[(X - σ)+] = c`.
   - Prove `lemma_weitzman_KWW` (Lemma 1) by induction on `|S|` using sorted index order and pointwise inequalities.
   - Prove `lemma_value_decomp` (Lemma 2): `V S y = max (V S 0) (W S y)` by `Finset.strongInduction` on `S.card` — directly mirroring the 8-line proof in Step 1.
   - Prove `lemma_pointwise_step` and `lemma_single_step` (Lemma 3): the 4-case linear-arithmetic identity (`linarith` / `omega` / `split_ifs`) lifted to finite sums over product `Finset`s.

3. **`PBNI/Regularize.lean` — Lemma 4:**
   - Represent simple graphs with Mathlib's `SimpleGraph (Fin n)`.
   - Implement `regularizeGraph` for `n0 ≥ 4, k ≥ 3, Δ ≥ k - 1`, prove `IsRegularOfDegree G' Δ`, prove `∀ u ∈ aux, ∀ v w, G'.Adj u v → G'.Adj u w → ¬ G'.Adj v w`, and deduce `hasClique G' k ↔ hasClique G0 k`.

4. **`PBNI/Reduction.lean` — Construction & Lemmas 5–10:**
   - Define `buildInstance (G : SimpleGraph (Fin n)) (hreg : G.IsRegularOfDegree d) (k : ℕ)` in exact `ℚ` arithmetic.
   - Prove Lemma 5 (`ring`, `nlinarith`, `positivity`) and verify `∑ p = 1`, `σ_j = σ`, `σ_{b*} = H - T`, `c_j = λ * (1 - d_0)`.
   - Prove Lemma 6 using Mathlib's Bernoulli inequality `one_sub_mul_le_pow` (zero analysis needed).
   - Prove Lemma 7 (Abel summation `Finset.sum_range_sub` + telescoping along `order_A` via Lemma 3).
   - Prove Lemma 8 by expanding `Finset.prod_one_add` (`∏ j ∈ R0, (1 + δ * a j) = ∑ T ∈ R0.powerset, δ^T.card * ∏ j ∈ T, a j`), splitting `T.card ∈ {0, 1, 2}` vs `T.card ≥ 3`, bounding the tail geometrically, and verifying the mirrored-row identities by `Finset.sum_add_distrib` and `ring`.
   - Prove Lemmas 9 and 10 directly by structural recursion on `Policy`, giving the exact value gap theorem and the Markov extraction theorem over `PMF (Policy (Finset.univ))`.

5. **`PBNI/MainTheorem.lean` — Complexity Conclusion:**
   - Package the verified rational bounds into the formal gap statement: `G.hasClique k → OPT ≥ τ_mid + 4 * ε * OPT`, `¬G.hasClique k → OPT ≤ τ_mid - 4 * ε * OPT`, and the zero-path extraction bound `μ {ω | extractsClique (π ω)} ≥ 7/8` for any `PMF`-randomized policy attaining `(1 - ε) * OPT`.
   - Connect to an explicit complexity-theoretic specification of deterministic/randomized FPTAS algorithms (polynomial bit-size bounds proved via `Nat.log 2` bounds on numerators and denominators) to conclude `¬ ExistsValueFPTAS` / `¬ ExistsDetPolicyFPTAS` assuming `P ≠ NP` and `¬ ExistsRandPolicyFPTAS` assuming `NP ≠ RP`.
