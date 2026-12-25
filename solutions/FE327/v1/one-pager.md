# Computational complexity of sender-optimal cheap talk

**Question.** Fix a constant integer $k \ge 3$. An instance of the finite single-sender, single-receiver cheap-talk problem consists of a state space $\Omega = \{1, \dots, n\}$, a receiver action set $A = \{1, \dots, k\}$, an explicit rational full-support prior $\mu \in \Delta(\Omega) \cap \mathbb{Q}_{>0}^n$, and binary-encoded rational utility tables $u_S, u_R : \Omega \times A \to \mathbb{Q}$ (total binary bit-length $L$). A *cheap-talk equilibrium* $(M, \sigma, \rho, \beta)$ pairs a finite message space $M$, sender rule $\sigma : \Omega \to \Delta(M)$, receiver rule $\rho : M \to \Delta(A)$, and posteriors $\beta : M \to \Delta(\Omega)$ obeying Bayes' rule on every on-path message $m \in M_+ := \{m : \sum_\omega \mu(\omega)\sigma(m \mid \omega) > 0\}$, such that:
1. *(Receiver optimality)* For every $m \in M$, every $a \in \operatorname{supp}(\rho(\cdot \mid m))$ maximizes $\sum_\omega \beta(\omega \mid m)\,u_R(\omega, a')$ over $a' \in A$.
2. *(Sender IC)* For every $\omega \in \Omega$, every $m \in \operatorname{supp}(\sigma(\cdot \mid \omega))$ maximizes $\sum_a \rho(a \mid m')\,u_S(\omega, a)$ over $m' \in M$.

Let $V^*_{\mathrm{CT}}(\Omega, A, \mu, u_S, u_R) := \sup_{(M,\sigma,\rho,\beta)} \sum_{\omega, m, a} \mu(\omega)\sigma(m \mid \omega)\rho(a \mid m) u_S(\omega, a)$. For fixed constant $k \ge 3$ (in particular $k = 3$), is computing $V^*_{\mathrm{CT}}$ (equivalently, deciding $V^*_{\mathrm{CT}} \ge \tau$ for $\tau \in \mathbb{Q}$) in deterministic $\operatorname{poly}(n, L)$ time, or $\mathrm{NP}$-hard already for some fixed $k \ge 3$?

**Answer: Complete dichotomy (proof).** Resolving the open problem of Yakov Babichenko, Inbal Talgam-Cohen, Haifeng Xu, and Konstantin Zabarnyi (*Algorithmic Cheap Talk*, ACM EC 2024, `arXiv:2311.09011`) across every fixed $k \ge 3$, we establish a **sharp phase transition in both computational complexity and optimal message complexity between $k = 3$ and $k = 4$**:

| Receiver actions $k = \|A\|$ | Optimal message complexity $\|M\|$ | Complexity of computing $V^*_{\mathrm{CT}}$ | Reference / Theorem |
| :---: | :---: | :---: | :--- |
| $k = 1$ | $1$ | $O(n)$ (trivial) | Folklore |
| $k = 2$ | $\le 2$ | $\mathrm{P}$ (linear time) | Babichenko et al. (EC 2024) |
| **$k = 3$** | **$\le 3$ (tight; Theorem 1)** | **$\mathrm{P}$ ($O(n^3)$ LPs; Theorem 2)** | **This work** |
| **$k = 4$** | **$\ge (n+1)/2$ (Proposition 4)** | **$\mathrm{NP}$-hard (Theorem 3)** | **This work** |
| **$k \ge 5$** | **$\ge (n+1)/2$** | **$\mathrm{NP}$-hard (Corollary 5)** | **This work** |

**Geometric origin of the phase transition.** In any equilibrium, the convex hull $P = \operatorname{conv}\{\rho(\cdot \mid m)\} \subseteq \Delta_{k-1}$ governs sender IC via its normal fan, while receiver obedience depends only on each vertex's support $\operatorname{supp}(x_m) \subseteq A$. For $k = 3$, $\Delta_2$ is a 2D triangle whose three facets are **1D edges**; fixing outward edge normals yields a support-function LP whose boundary constraints across all three edges have rank $\le 3$, collapsing any optimal polygon to $\le 3$ vertices. For $k = 4$, $\Delta_3$ is a 3D tetrahedron whose facets are **2D triangles**; a single facet $F_2 = \{x_2 = 0\}$ accommodates an arbitrary convex $m$-gon $D$ along a parabola while satisfying only one linear equation, and guard states pinned to the opposite apex $e_2$ restrict every equilibrium lottery to the 3D pyramid $\operatorname{conv}(e_2, D)$, coupling $m$ binary item activations through a single receiver-obedience budget state $\rho_0$.

---

## Proof architecture

### 1. Exact cheap-talk model, obedience cones, and extreme-point reduction (Lemma 1)

In Lean (`Solution.lean`), a finite cheap-talk game is `CheapTalkGame n k` with $\mu : \mathrm{Fin}\,n \to \mathbb{R}$ ($\mu_\omega \ge 0, \sum_\omega \mu_\omega = 1$) and $u_S, u_R : \mathrm{Fin}\,n \to \mathrm{Fin}\,k \to \mathbb{R}$. A finite-message equilibrium `IsCheapTalkEq G σ x` over $\mathrm{Fin}\,M$ consists of stochastic $\sigma : \mathrm{Fin}\,n \to \Delta(\mathrm{Fin}\,M)$ and $x : \mathrm{Fin}\,M \to \Delta(\mathrm{Fin}\,k)$ obeying Sender IC ($\sigma(\omega, m) > 0 \implies \sum_a u_S(\omega, a) x(m', a) \le \sum_a u_S(\omega, a) x(m, a)$) and Unnormalized Receiver Obedience ($x(m, a) > 0 \implies \sum_\omega \mu(\omega)\sigma(\omega, m) u_R(\omega, a') \le \sum_\omega \mu(\omega)\sigma(\omega, m) u_R(\omega, a)$), with payoff $\operatorname{senderPayoff}(G, \sigma, x) := \sum_{\omega, m} \mu(\omega)\sigma(\omega, m)\sum_a u_S(\omega, a) x(m, a)$.

*Equivalence with explicit-posterior $(M, \sigma, \rho, \beta)$:* Multiplying explicit receiver optimality by $P(m) = \sum_\omega \mu(\omega)\sigma(m \mid \omega) \ge 0$ yields `IsCheapTalkEq`. Conversely, on any full-support game ($\mu(\omega) > 0$) with $M \ge 1$, pick any on-path message $m_0$ ($\sum_\omega \mu(\omega) = 1$) and overwrite every off-path message ($P(m) = 0$) with $x''(m) := x(m_0)$ and $\beta(m) := \beta(m_0)$; this preserves $\sigma$, on-path lotteries, active-lottery cardinality, and `senderPayoff`, enforces receiver optimality under $\beta(m) \in \Delta(\Omega)$ everywhere, and only shrinks sender deviations $\{x(m')\}$.

For every nonempty $S \subseteq A$, define the closed convex polyhedral **receiver-obedience cone**
$$C_S := \left\{ q \in \mathbb{R}_{\ge 0}^n : \sum_{\omega \in \Omega} q(\omega)\bigl(u_R(\omega, a) - u_R(\omega, a')\bigr) \ge 0 \;\;\forall a \in S, \forall a' \in A \right\}, \qquad S' \subseteq S \implies C_S \subseteq C_{S'}. \tag{1}$$

**Lemma 1 (On-Path Extreme-Point Reduction).** *Any cheap-talk equilibrium $(M, \sigma, \rho, \beta)$ with payoff $V$ reduces to an unnormalized-posterior equilibrium $\{(q_m, x_m)\}_{m=1}^r$ ($q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$, distinct $x_m \in \Delta(A)$) satisfying: (1) $\sum_{m=1}^r q_m = \mu$; (2) $q_m \in C_{\operatorname{supp}(x_m)}$; (3) $q_m(\omega) > 0 \implies u_S(\omega)^\top x_m = \max_{m'} u_S(\omega)^\top x_{m'}$; (4) $\{x_1, \dots, x_r\} = V(P)$ for $P := \operatorname{conv}\{x_1, \dots, x_r\}$; and (5) exact payoff $\sum_{m, \omega} q_m(\omega)\,u_S(\omega)^\top x_m = V$. Conversely, any $\{(q_m, x_m)\}_{m=1}^r$ with $q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ satisfying (1)–(3) defines a valid equilibrium via $\sigma(m \mid \omega) = q_m(\omega)/\mu(\omega)$, $\rho(\cdot \mid m) = x_m$, $\beta(\omega \mid m) = q_m(\omega)/\sum_{\omega'} q_m(\omega')$.*

*Proof.* Deleting off-path messages $M \setminus M_+$ leaves $\sigma(\cdot \mid \omega)$ supported on $M_+$ (as $\mu(\omega) > 0$), preserves Bayes' rule, receiver optimality, and $V$, and shrinks sender deviations. Set $q_m(\omega) := \mu(\omega)\sigma(m \mid \omega)$, $x_m := \rho(\cdot \mid m)$. Merge duplicates $x_{m_1} = x_{m_2} = x$ via convexity $q_{m_1} + q_{m_2} \in C_{\operatorname{supp}(x)}$. For any non-extreme $x_{m_0} = \sum_{x \in V(P)} \lambda_x x$ ($\lambda_x \ge 0, \sum \lambda_x = 1$), pick $x^* \in V(P)$ with $\lambda_{x^*} > 0$. Then $a \in \operatorname{supp}(x^*) \implies x_{m_0, a} \ge \lambda_{x^*} x^*_a > 0$, so $\operatorname{supp}(x^*) \subseteq \operatorname{supp}(x_{m_0})$ and by cone monotonicity (1), $q_{m_0} \in C_{\operatorname{supp}(x_{m_0})} \subseteq C_{\operatorname{supp}(x^*)}$. For any $\omega$ with $q_{m_0}(\omega) > 0$, IC gives $v(\omega) := \max_{x \in P} u_S(\omega)^\top x = u_S(\omega)^\top x_{m_0} = \sum_{x \in V(P)} \lambda_x (u_S(\omega)^\top x)$, forcing $u_S(\omega)^\top x^* = v(\omega)$. Merging $q_{m_0}$ into $q_{x^*}$ and deleting $m_0$ preserves $P = \operatorname{conv}(V(P))$, (1)–(3), and $V$. Iterating yields (4)–(5); the converse is immediate. $\blacksquare$

---

### 2. Theorem 1: 3-message optimality, attainment, and tightness for $k = 3$

**Theorem 1.** *For every $3$-action cheap-talk game, $V^*_{\mathrm{CT}}$ is attained by an exact equilibrium with $|M^*| \le 3$ extreme-point lotteries (`FE327.three_message_reduction_k3`). This bound is tight: a $4$-state uniform-prior integer-payoff game satisfies $V^*_{\mathrm{babble}} = \frac{5}{2} < V^*_{\mathrm{pure}} = V^*_{|M| \le 2} = 5 < V^*_{|M| = 3} = V^*_{\mathrm{CT}} = \frac{55}{6}$ (`FE327.tightness_k3_four_states`).*

Identify $\Delta(\{1,2,3\})$ affinely with $T := \{(y_1, y_2) \ge 0 : y_1 + y_2 \le 1\}$ via $x(y) := (y_1, y_2, 1 - y_1 - y_2)$, so $u_S(\omega)^\top x(y) = d_\omega + c_\omega^\top y$ with $d_\omega := u_S(\omega, 3)$ and $c_\omega := (u_S(\omega, 1) - u_S(\omega, 3),\; u_S(\omega, 2) - u_S(\omega, 3)) \in \mathbb{Q}^2$. Given an extreme-point equilibrium $\{(q_m, y_m)\}_{m=1}^r$ with $r \ge 4$ vertices ordered strictly counterclockwise around $P = \operatorname{conv}(y_1, \dots, y_r) \subseteq T$ (indices mod $r$) and supports $S_m := \operatorname{supp}(x(y_m))$, define unit tangents $v_e := (y_{e+1} - y_e)/\|y_{e+1} - y_e\|_2$ and outward normals $u_e := (v_{e, 2}, -v_{e, 1}) \in S^1$, which are strictly distinct counterclockwise with $\det[u_{m-1}; u_m] := u_{m-1,1} u_{m,2} - u_{m-1,2} u_{m,1} > 0$. For $h \in \mathbb{R}^r$, define $P(h) := \{y \in \mathbb{R}^2 : u_e^\top y \le h_e \;\forall e\}$, the unique linear vertex map $y_m(h)$ solving
$$u_{m-1}^\top y_m(h) = h_{m-1}, \qquad u_m^\top y_m(h) = h_m, \tag{2}$$
and signed edge lengths $\ell_e(h) := v_e^\top(y_{e+1}(h) - y_e(h))$. Original $P = P(h^{(0)})$ has $h^{(0)}_e = u_e^\top y_e$, $\ell_e(h^{(0)}) > 0$.

**Lemma 2 (Fixed-Normal Feasibility & Normal-Cone Preservation).** *If $\ell_e(h) \ge 0$ for all $e$, then (1) $y_m(h) \in P(h)$ for all $m$ and $P(h) = \operatorname{conv}\{y_1(h), \dots, y_r(h)\}$; (2) for every $m$ and $c \in N_P(y_m) := \mathbb{R}_{\ge 0} u_{m-1} + \mathbb{R}_{\ge 0} u_m$, $y_m(h) \in \arg\max_{y \in P(h)} c^\top y$.*

*Proof.* By (2), $y_{e+1}(h) - y_e(h) = \ell_e(h) v_e$. Fix $e'$ and partition $\{1, \dots, r\} \setminus \{e'\}$ into contiguous cyclic blocks $J_+ := \{j : \det[u_{e'}; u_j] > 0\}$ (following $e'$), $J_- := \{j : \det[u_{e'}; u_j] < 0\}$ (preceding $e'$), and at most one antipodal $j_{\mathrm{opp}}$ ($u_{j_{\mathrm{opp}}} = -u_{e'}$). Using $v_j = (-u_{j,2}, u_{j,1})$ gives $u_{e'}^\top v_j = -\det[u_{e'}; u_j]$. Hence $u_{e'}^\top(y_{j+1}(h) - y_j(h)) = -\ell_j(h)\det[u_{e'}; u_j] \le 0$ for $j \in J_+$ (stepping forward from $u_{e'}^\top y_{e'+1}(h) = h_{e'}$) and $u_{e'}^\top(y_j(h) - y_{j+1}(h)) = \ell_j(h)\det[u_{e'}; u_j] \le 0$ for $j \in J_-$ (stepping backward from $u_{e'}^\top y_{e'}(h) = h_{e'}$), exhausting all vertices (including both endpoints of $j_{\mathrm{opp}}$). Thus $y_m(h) \in P(h)$ for all $m$. For $c = \alpha u_{m-1} + \beta u_m \in N_P(y_m)$ ($\alpha, \beta \ge 0$) and $y \in P(h)$, $c^\top y \le \alpha h_{m-1} + \beta h_m = c^\top y_m(h)$. Compactness of $P$ implies $0 \in \operatorname{int}(\operatorname{conv}\{u_e\})$, so $P(h)$ is compact and $\bigcup_m N_P(y_m) = \mathbb{R}^2$, giving $P(h) = \operatorname{conv}\{y_m(h)\}$. $\blacksquare$

Define the **support-function polytope** $\mathcal{H} := \{h \in \mathbb{R}^r : \ell_e(h) \ge 0 \;\forall e,\; x(y_m(h)) \in \Delta(S_m) \;\forall m\}$ (linear inequalities $x_a \ge 0$ for $a \in S_m$, equalities $x_a = 0$ for $a \notin S_m$). Since $h^{(0)} \in \mathcal{H}$ and $y_e(h) \in T \implies |h_e| = |u_e^\top y_e(h)| \le 1$, $\mathcal{H}$ is nonempty and compact. Maximize the affine objective $F(h) := \sum_{m, \omega} q_m(\omega)(d_\omega + c_\omega^\top y_m(h))$ over $\mathcal{H}$ at an **extreme point** $h^*$, so $F(h^*) \ge V$.

**Lemma 3 (Rank-3 Boundary Constraint Bound).** *At every extreme point $h^*$ of $\mathcal{H}$, $P^* := P(h^*)$ has at most $3$ distinct vertices.*

*Proof.* Let $E^* := \{e : \ell_e(h^*) > 0\}$ and $r^* := |E^*|$. Since $\sum_{e \in E^*} \ell_e(h^*) v_e = 0$, $r^* \neq 1$; $r^* \in \{0, 2, 3\}$ gives $v^* \in \{1, 2, 3\}$ vertices. Assume for contradiction $r^* \ge 4$. Because $\sum_{e \in E^*} \ell_e(h^*) v_e = 0$ with $\ell_e(h^*) > 0$ and $r^* \ge 4$ distinct unit vectors, $\{v_e : e \in E^*\}$ cannot lie in any closed half-plane, so consecutive counterclockwise angular gaps lie strictly in $(0, \pi)$. Thus $P^*$ is a non-degenerate convex $r^*$-gon with distinct vertices $z_1, \dots, z_{r^*}$ corresponding to contiguous cyclic blocks $B_1, \dots, B_{r^*}$ of contracted zero-length edges ($y_m(h^*) = z_j$ for $m \in B_j$), incident to surviving edges $e_-(j), e_+(j) \in E^*$ with $\det[u_{e_-(j)}; u_{e_+(j)}] > 0$.

For any $\delta \in \mathbb{R}^{E^*}$, define $z_j(\delta) \in \mathbb{R}^2$ (affine in $\delta$) by $u_{e_\pm(j)}^\top z_j(\delta) = h^*_{e_\pm(j)} + \delta_{e_\pm(j)}$, and set $h_e(\delta) := h^*_e + \delta_e$ ($e \in E^*$) and $h_e(\delta) := u_e^\top z_j(\delta)$ ($e \notin E^*$ between $e_-(j)$ and $e_+(j)$). Then $h(0) = h^*$, $\delta \neq 0 \implies h(\delta) \neq h^*$, and for all $m \in B_j$ uniqueness in (2) gives $y_m(h(\delta)) = z_j(\delta)$, so $\ell_e(h(\delta)) \equiv 0$ on $e \notin E^*$ and $\ell_e(h(\delta)) > 0$ on $e \in E^*$ for small $\|\delta\|_2$. Let $S_j^* := \operatorname{supp}(x(z_j)) \subseteq \bigcap_{m \in B_j} S_m$. By continuity on $S_j^*$, $h(\pm\varepsilon\delta) \in \mathcal{H}$ for small $\varepsilon > 0$ whenever $\delta$ solves the homogeneous linear system
$$x_a(z_j(\delta)) - x_a(z_j) = 0 \qquad \forall j \in \{1, \dots, r^*\},\; \forall a \in \{1, 2, 3\} \setminus S_j^*. \tag{3}$$
For each of the three **1D edges** $E_a := \{y \in T : x_a(y) = 0\}$ ($a \in \{1, 2, 3\}$), let $J_a := \{j : x_a(z_j) = 0\}$. Because $z_1, \dots, z_{r^*}$ are strict extreme points of $P^* \subseteq T$, the exposed face $P^* \cap E_a$ is: (i) empty ($0$ equations); (ii) a single vertex ($1$ equation); or (iii) a single surviving edge $e^* = e_+(j) = e_-(j+1) \in E^*$ lying on $\{x_a(y) = 0\}$, where $u_{e^*}$ is a positive multiple of the outward normal to $\{x_a = 0\}$, so **both** equations $x_a(z_j(\delta)) = 0$ and $x_a(z_{j+1}(\delta)) = 0$ reduce to the **single** equation $\delta_{e^*} = 0$. No third vertex can lie in $J_a$. Summing over $a \in \{1, 2, 3\}$, system (3) has rank $\le 1 + 1 + 1 = 3 < r^* = \dim(\mathbb{R}^{E^*})$. Hence a nonzero $\delta$ solves (3), yielding $h(\pm\varepsilon\delta) \in \mathcal{H}$ and contradicting extremality of $h^*$. $\blacksquare$

**Completion & attainment.** Merging each block $B_j$ ($j = 1, \dots, v^* \le 3$) into $Q_j := \sum_{m \in B_j} q_m$ at $x(z_j)$ preserves receiver obedience because $h^* \in \mathcal{H} \implies x(z_j) \in \Delta(S_m)$ for all $m \in B_j \implies \operatorname{supp}(x(z_j)) \subseteq \bigcap_{m \in B_j} S_m \implies q_m \in C_{S_m} \subseteq C_{\operatorname{supp}(x(z_j))}$ by (1), so $Q_j \in C_{\operatorname{supp}(x(z_j))}$; original IC gives $c_\omega \in N_P(y_m)$, so Lemma 2(2) preserves IC at $z_j$ with payoff $F(h^*) \ge V$. Taking a maximizing sequence of $\le 3$-message equilibria (padded to $3$ with $q_m^{(t)} = 0, x_m^{(t)} = x_1^{(t)}$) and passing to a convergent subsequence with constant supports $(S_1, S_2, S_3)$ in the compact set $\{\sum_{m=1}^3 q_m = \mu\} \times \Delta_2^3$ yields exact attainment of $V^*_{\mathrm{CT}}$ by closedness of $C_{S_m}$ and $\Delta(S_m)$.

**Tightness witness ($4$ states, uniform prior, integer payoffs).** Take $\Omega = \{1,2,3,4\}$, $\mu = (\frac{1}{4},\frac{1}{4},\frac{1}{4},\frac{1}{4})$, and
$$u_S = \begin{pmatrix} 10 & 0 & 0 \\ 0 & 10 & 12 \\ 0 & 0 & 10 \\ 0 & 0 & 10 \end{pmatrix}, \qquad u_R = \begin{pmatrix} 10 & 0 & 0 \\ 0 & 10 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}.$$
- *Babbling ($|M|=1$):* $\mu^\top u_R = \frac{1}{4}(11, 10, 1) \implies a_1$ uniquely optimal, $V^*_{\mathrm{babble}} = \frac{5}{2}$.
- *Pure & $|M| \le 2$:* Pure $\{1, 2\}$ (state $1 \to a_1$; states $2,3,4 \to a_2$, receiver payoff $\frac{1}{4}(1,10,1) \in C_{\{2\}}$) achieves $5$. For any $2$-message equilibrium $(m_0, m_1)$, if $x_{m_1, 3} > 0$, receiver obedience for $a_3$ requires $10\sigma(1, m_1) + \sigma(3, m_1) \le \sigma(4, m_1)$ and $10\sigma(2, m_1) \le \sigma(4, m_1)$. We cannot also have $x_{m_0, 3} > 0$ (summing gives $11 \le 1$), so $x_{m_0, 3} = 0$. Since $\sigma(4, m_1) \le 1$, $\sigma(1, m_1), \sigma(2, m_1) \le \frac{1}{10}$, forcing $\sigma(1, m_0), \sigma(2, m_0) > 0$. IC at $m_0$ for states $1, 2$ gives $x_{m_0, 1} \ge x_{m_1, 1}$ and $10 x_{m_0, 2} \ge 10 x_{m_1, 2} + 12 x_{m_1, 3}$; adding $10 x_{m_0, 1} \ge 10 x_{m_1, 1}$ gives $10 = 10(x_{m_0,1} + x_{m_0,2}) \ge 10(x_{m_1,1} + x_{m_1,2}) + 12 x_{m_1,3} = 10 + 2 x_{m_1,3} > 10$, contradiction. Thus $x_{m, 3} = 0$ for all $m$, capping $V^*_{\mathrm{pure}} = V^*_{|M| \le 2} = 5$.
- *$3$ messages:* $x_1 = (1,0,0), x_2 = (0,1,0), x_3 = (\frac{1}{6}, 0, \frac{5}{6})$ with $q_1 = (\frac{1}{4},0,0,0) \in C_{\{1\}}$, $q_2 = (0,\frac{1}{4},0,0) \in C_{\{2\}}$, $q_3 = (0,0,\frac{1}{4},\frac{1}{4})$ ($q_3^\top u_R = (\frac{1}{4}, 0, \frac{1}{4}) \in C_{\{1,3\}}$) makes state $2$ indifferent ($10 = \frac{5}{6}\cdot 12$), obeys IC everywhere, and attains $V^*_{\mathrm{CT}} = \frac{1}{4}(10 + 10 + \frac{25}{3} + \frac{25}{3}) = \frac{55}{6}$. $\blacksquare$

---

### 3. Theorem 2: Deterministic $O(n^3)$ decoupled `(LP1, LP2)` algorithm for $k = 3$

**Theorem 2.** *For $k = 3$, a deterministic $\operatorname{poly}(n, L)$ algorithm computes exact rational $V^*_{\mathrm{CT}} \in \mathbb{Q}$ and an optimal $\le 3$-message equilibrium via $O(n^3)$ decoupled rational LPs (`FE327.k3Subproblems_card_le`, `FE327.lp_decoupling_iff_k3`).*

Partition $\Omega = \Omega_0 \sqcup \Omega_+$ ($\Omega_0 := \{c_\omega = (0,0)\}$) and group $\Omega_+$ by positive ray equivalence ($c_\omega = \lambda c_{\omega'}$, $\lambda > 0$) into $D \le n$ rays $R_0, \dots, R_{D-1}$, sorted counterclockwise via exact rational upper-half-plane classification ($\mathrm{upper}(u) \iff u_2 > 0 \lor (u_2 = 0 \land u_1 > 0)$) and cross products $u_1 v_2 - u_2 v_1 > 0$ (zero trigonometry). For $r \in \{1, 2, 3\}$ (or uniformly $r = 3$ via zero-mass padding), allowed-message assignment $\mathcal{A} : \Omega \to 2^{\{1,\dots,r\}} \setminus \{\emptyset\}$, and nonempty support tuple $\mathbf{S} = (S_1, \dots, S_r)$, define two **completely decoupled rational LPs** (zero bilinear products):
1. **`LP1(G, A, S)` (in $q \ge 0$, $\le 3n$ vars, $\le n + 6$ constraints, bit-length $O(L)$):** $\sum_{m=1}^r q_m(\omega) = \mu(\omega)$, $q_m(\omega) = 0$ for $m \notin \mathcal{A}(\omega)$, and $q_m \in C_{S_m}$.
2. **`LP2(G, A, S)` (in $x$, $\le 9$ vars, $\le 2n + 9$ constraints, bit-length $O(L)$):** Fix representative $m_0(\omega) \in \mathcal{A}(\omega)$ and maximize $\Phi(x) := \sum_\omega \mu(\omega)\,u_S(\omega)^\top x_{m_0(\omega)}$ over $x_m \in \Delta(S_m)$ subject to:
   $$u_S(\omega)^\top x_m = u_S(\omega)^\top x_{m_0(\omega)} \;\;(\forall m \in \mathcal{A}(\omega)), \tag{IC-eq}$$
   $$u_S(\omega)^\top x_{m'} \le u_S(\omega)^\top x_{m_0(\omega)} \;\;(\forall m' \notin \mathcal{A}(\omega)). \tag{IC-ineq}$$

**Exact cyclic-slot enumeration of $\mathcal{A}$.** If $D = 0$, enumerate $\{\{1\}, \{1,2\}, \{1,2,3\}\}$. If $D \ge 1$, map $S^1$ to $2D$ cyclic slots $\{0, \dots, 2D-1\}$ (even slot $2d = R_d$; odd slot $2d + 1 =$ open arc between $R_d$ and $R_{d+1 \bmod D}$) and set $\mathcal{A}(\omega) = \{1, \dots, r\}$ on $\Omega_0$. For $\omega \in R_d$ (slot $s = 2d$):
- **$r = 1$ ($P_1$):** $\mathcal{A}(\omega) = \{1\}$.
- **$r = 2$ ($P_2$):** Either enumerate all ordered cyclic-slot pairs $0 \le b_0 \le b_1 < 2D$ (as in `Solution.lean`, setting $\{1,2\}$ at $s \in \{b_0, b_1\}$, $\{2\}$ for $b_0 < s < b_1$, $\{1\}$ otherwise); or sweep directions over the $m_u \le 2D$ deduplicated rays $\{\pm c_d\}$ (testing normals to each ray and L1 bisectors for $m_u \ge 4$, and **explicitly including $d \in \{\pm e_0, (-e_{0,2}, e_{0,1})\}$ in the collinear/antipodal case $m_u = 2$**, where the L1 bisector of $\{e_0, -e_0\}$ vanishes identically).
- **$r = 3$ ($P_3$):** Enumerate all ordered triples $0 \le b_0 \le b_1 \le b_2 < 2D$ (representing cyclically relabeled triangle normals $\nu_0, \nu_1, \nu_2$), setting $\mathcal{A}(\omega) = \{1,2\}$ if $s = b_0$, $\{2,3\}$ if $s = b_1$, $\{3,1\}$ if $s = b_2$, $\{2\}$ if $b_0 < s < b_1$, $\{3\}$ if $b_1 < s < b_2$, and $\{1\}$ otherwise (coincident odd slots capture empty interior cones).

With $7^3 = 343$ ordered nonempty support triples, total subproblems are at most $(1 + (2n + 1)^2 + (2n + 1)^3) \cdot 343 = O(n^3)$. Solve `LP1` and (when feasible) `LP2` for each $(\mathcal{A}, \mathbf{S})$ and return the maximum of $\Phi(x^*)$.

*Proof.* **Soundness:** $x^*_m \in \Delta(S_m) \implies \operatorname{supp}(x^*_m) \subseteq S_m \implies q_m \in C_{S_m} \subseteq C_{\operatorname{supp}(x^*_m)}$ by (1); (IC-eq)+(IC-ineq) enforce IC for every $q_m(\omega) > 0$; and the payoff decouples identically from $q$:
$$\sum_{m, \omega} q_m(\omega)\, u_S(\omega)^\top x^*_m = \sum_\omega \left(\sum_{m \in \mathcal{A}(\omega)} q_m(\omega)\right) u_S(\omega)^\top x^*_{m_0(\omega)} = \sum_\omega \mu(\omega)\, u_S(\omega)^\top x^*_{m_0(\omega)} = \Phi(x^*).$$
**Completeness:** By Theorem 1, an extreme-point $\le 3$-message equilibrium attains $V^*_{\mathrm{CT}}$; any nonzero $c_\omega$ maximizes on a 2D polygon at one vertex or one edge (never all three vertices), so $\arg\max_m u_S(\omega)^\top x_m^*$ matches an enumerated $\mathcal{A}$ (after cyclic relabeling) and $\mathbf{S} = (\operatorname{supp}(x_m^*))$, yielding $\Phi(x^*) = V^*_{\mathrm{CT}}$. **Runtime:** Ray sorting uses $O(n \log n)$ exact rational ops, and solving $O(n^3)$ rational LPs via Khachiyan's ellipsoid method (or interior-point with exact rounding) takes deterministic $\operatorname{poly}(n, L)$ time. $\blacksquare$

---

### 4. Theorem 3, Proposition 4, and Corollary 5: `Subset Sum` reduction and $\Omega(n)$ message bound for $k \ge 4$

**Theorem 3 ($\mathrm{NP}$-hardness for $k = 4$).** *A deterministic polynomial-time Karp reduction maps any positive integer `Subset Sum` instance $(a_1, \dots, a_m; T)$ ($m \ge 3, a_i \ge 1, A := \sum_{i=1}^m a_i, 0 < T < A$) to a $(2m + 1)$-state, $4$-action game with uniform prior $\tilde{\mu}(\omega) = \frac{1}{2m+1}$, exact integer utilities $\tilde{u}_S, \tilde{u}_R \in \mathbb{Z}^{(2m+1) \times 4}$, and threshold $\tau_{\mathrm{unif}} := \frac{3T - A}{2m + 1}$ (equivalently weighted prior $\mu(\omega) = w_\omega / Z$, $Z := m + T + A$, $\tau := \frac{3T - A}{Z}$) such that YES instances attain $V^*_{\mathrm{CT}} = \tau_{\mathrm{unif}}$ with $|S^*| + 1$ messages, while NO instances satisfy $V^*_{\mathrm{CT}} \le \tau_{\mathrm{unif}} - \frac{1}{2m + 1}$ (resp. $\tau - \frac{1}{Z}$).*

**Construction.** Set $N := 4 m^2$, $M := 101(A + T) + 1$, $Z := m + T + A$, and $\Omega := \{\gamma_1, \dots, \gamma_m, \rho_0, \beta_1, \dots, \beta_m\}$ ($n = 2m + 1$). On the interior of the 2D facet $F_2 := \{x \in \Delta_3 : x_2 = 0\}$, place $m$ points along a **strictly convex parabola**:
$$v_i := \left(\frac{i}{N},\; 0,\; \frac{i^2}{N},\; 1 - \frac{i + i^2}{N}\right) \in \operatorname{relint}(F_2) \qquad (i = 1, \dots, m).$$
Since $1 \le i \le m$, $v_{i,1}, v_{i,3} > 0$ and $v_{i,1} + v_{i,3} \le \frac{m + m^2}{4m^2} \le \frac{1}{2} \implies v_{i,4} \ge \frac{1}{2} > 0$, so every $v_i$ has exact support $\{1, 3, 4\}$. Set $D := \operatorname{conv}(v_1, \dots, v_m) \subset \operatorname{relint}(F_2)$, apex $e_2 := (0, 1, 0, 0)$, and the 3D pyramid $B := \operatorname{conv}(e_2, v_1, \dots, v_m) \subset \Delta_3$. Define weights $w_\omega$ and base integer utilities $u_S, u_R$:

| State $\omega$ | Weight $w_\omega$ | Base sender utility $u_S(\omega, 1..4)$ | Base receiver utility $u_R(\omega, 1..4)$ |
| :--- | :---: | :--- | :--- |
| $\gamma_k$ ($1 \le k \le m-1$) | $1$ | $\bigl(2((2k+1)N - k(k+1)),\; 0,\; 2(-N - k(k+1)),\; 2(-k(k+1))\bigr)$ | $(0,\; M,\; 0,\; 0)$ |
| $\gamma_m$ | $1$ | $\bigl(2(-(m+1)N + m),\; 0,\; 2(N + m),\; 2m\bigr)$ | $(0,\; M,\; 0,\; 0)$ |
| $\rho_0$ | $T$ | $(2,\; 0,\; 2,\; 2)$ | $(1,\; -100,\; 0,\; 0)$ |
| $\beta_i$ ($1 \le i \le m$) | $a_i$ | $\bigl(2(2i N - i^2),\; -1,\; 2(-N - i^2),\; 2(-i^2)\bigr)$ | $(0,\; -100,\; 1,\; 1)$ |

*Uniform-prior integer scaling:* Setting $\tilde{\mu}(\omega) := \frac{1}{2m + 1}$, $\tilde{u}_S(\omega) := w_\omega u_S(\omega)$, $\tilde{u}_R(\omega) := w_\omega u_R(\omega)$ leaves sender IC and receiver obedience identically invariant, keeps every utility an exact integer of magnitude $O(A m^2)$ (**binary bit-length** $O(\log m + \log A)$), and scales every payoff by $\frac{Z}{2m+1}$ ($\tau \mapsto \tau_{\mathrm{unif}}$, gap $\frac{1}{Z} \mapsto \frac{1}{2m+1}$).

**Parabolic identities.** Writing $s := 1 - x_2$, $X := N x_1$, $Y := N x_3$: $u_S(\gamma_k)^\top x = 2((2k+1)X - Y - k(k+1)s)$ ($1 \le k \le m-1$), $u_S(\gamma_m)^\top x = 2(Y - (m+1)X + ms)$, $u_S(\rho_0)^\top x = 2(1 - x_2)$, $u_S(\beta_i)^\top x = -x_2 + 2(2iX - Y - i^2 s)$ ($u_S(\gamma_k)^\top e_2 = 0$, $u_S(\beta_i)^\top e_2 = -1$). At $x = v_j$ ($s = 1, X = j, Y = j^2$):
$$u_S(\gamma_k)^\top v_j = -2(j - k)(j - k - 1) \le 0, \qquad u_S(\gamma_m)^\top v_j = 2(j - 1)(j - m) \le 0,$$
$$u_S(\beta_i)^\top v_j = -2(j - i)^2 \le 0 \qquad (= 0 \text{ iff } j = i, \text{ and } \le -2 < -1 \text{ for } j \neq i). \tag{4}$$

**Completeness (YES $\implies V^*_{\mathrm{CT}} = \tau$).** Given $\sum_{i \in S^*} a_i = T$, use $(|S^*| + 1)$ lotteries $\{e_2\} \cup \{v_i : i \in S^*\}$: $q_0$ takes all $\gamma_k$ (weight $m$) and inactive $\beta_i$ ($i \notin S^*$, weight $A - T$); each $q_i$ ($i \in S^*$) takes all $\beta_i$ (weight $a_i$) and fraction $\frac{a_i}{T}$ of $\rho_0$ (weight $a_i$). Then $\sum_{i \in S^*} \frac{a_i}{T} = 1$; $Z q_0^\top u_R = (0, mM - 100(A-T), A-T, A-T) \in C_{\{2\}}$ (since $m \ge 3$ and $M = 101(A+T)+1$); $Z q_i^\top u_R = a_i(1, -200, 1, 1) \in C_{\{1,3,4\}}$; by (4), every $\gamma_k$ maximizes at $e_2$ ($0$), $\rho_0$ maximizes across $\{v_i\}$ ($2 > 0$), active $\beta_i$ maximizes at $v_i$ ($0 > -1 > -2$), and inactive $\beta_i$ maximizes at $e_2$ ($-1 > -2$); and $V = \frac{2T - (A - T)}{Z} = \frac{3T - A}{Z} = \tau$ (resp. $\tau_{\mathrm{unif}} = \frac{3T - A}{2m + 1}$).

**Soundness (Claims 1–4 for EVERY equilibrium).** Take any on-path equilibrium $\{(q_m, x_m)\}_{m \in M}$ and set $M_{\neq 2} := \{m : x_m \neq e_2\}$:
- **Claim 1 (Guard pinning to $e_2$):** Every $\gamma_k$ puts positive mass on $e_2$ (hence $e_2 \in \{x_m\}$). *Proof:* Else $\sum_{M_{\neq 2}} q_m(\gamma_k) = \frac{1}{Z}$. Each $m \in M_{\neq 2}$ supports some $a_m \in \{1,3,4\}$, giving $q_m^\top(u_R(\cdot, a_m) - u_R(\cdot, 2)) \ge 0$; since $u_R(\cdot, a) - u_R(\cdot, 2)$ is $-M$ on $\gamma_j$ and $\le 101$ on $\rho_0, \beta_i$, summing over $M_{\neq 2}$ yields $0 \le \frac{101(A + T) - M}{Z} = -\frac{1}{Z} < 0$, contradiction.
- **Claim 2 (Exact guard-pyramid containment):** Every $x_m \in B$. *Proof:* By Claim 1 and guard IC, $u_S(\gamma_k)^\top x_m \le 0$. If $x_{m,2} < 1$, projecting $y := \frac{1}{1 - x_{m,2}}(x_{m,1}, 0, x_{m,3}, x_{m,4}) \in F_2$ ($X = N y_1, Y = N y_3$) yields $L(X) := \max_{1 \le k \le m-1}((2k+1)X - k(k+1)) \le Y \le (m+1)X - m$. Because $m \ge 3$, $3 < m + 1 < 2m - 1$, so the upper chord meets the convex parabolic envelope $L(X)$ at $(1,1)$ and $(m, m^2)$ and cuts off $X < 1$ and $X > m$; thus $y \in D$ and $x_m \in B$.
- **Claim 3 (Universal obedience equality off $e_2$):** Every $m \in M_{\neq 2}$ (even interior lotteries with $0 < x_{m,2} < 1$) satisfies $\{1, 3, 4\} \subseteq \operatorname{supp}(x_m)$, hence $q_m^\top(u_R(\cdot, 3) - u_R(\cdot, 1)) = 0$. *Proof:* $x_m = x_{m,2} e_2 + (1 - x_{m,2}) y$ with $1 - x_{m,2} > 0$ and $y \in D \subset \operatorname{relint}(F_2)$ forces $x_{m,1}, x_{m,3}, x_{m,4} > 0$.
- **Claim 4 (Integrality & sharp NO gap):** Let $B_i := \max_m u_S(\beta_i)^\top x_m \in [-1, 0]$ and $S := \{i : B_i > -1\}$. Every $i \in S$ places $100\%$ of its mass on $M_{\neq 2}$ (since $B_i > -1 = u_S(\beta_i)^\top e_2$). As $u_R(\cdot, 3) - u_R(\cdot, 1)$ equals $0$ on $\gamma_k$, $+1$ on $\beta_i$, and $-1$ on $\rho_0$, summing Claim 3 over $M_{\neq 2}$ yields
  $$0 = \sum_{m \in M_{\neq 2}} q_m^\top\bigl(u_R(\cdot, 3) - u_R(\cdot, 1)\bigr) = \sum_{i=1}^m \sum_{M_{\neq 2}} q_m(\beta_i) - \sum_{M_{\neq 2}} q_m(\rho_0) \ge \sum_{i \in S} \frac{a_i}{Z} - \frac{T}{Z} \implies \sum_{i \in S} a_i \le T.$$
  Bounding state payoffs ($0$ on $\gamma_k$, $\le 2$ on $\rho_0$, $-1$ on $i \notin S$, $\le 0$ on $i \in S$) gives $V \le \frac{2T - (A - \sum_{i \in S} a_i)}{Z} = \tau - \frac{T - \sum_{i \in S} a_i}{Z}$. On a NO instance, integrality forces $\sum_{i \in S} a_i \le T - 1$, proving $V^*_{\mathrm{CT}} \le \tau - \frac{1}{Z}$ (resp. $\tau_{\mathrm{unif}} - \frac{1}{2m + 1}$). *(This gap is sharp: on $([2,4,6]; 5)$, placing $x_* = \frac{1}{2} v_1 + \frac{1}{2} v_2$ attains $V = \tau - \frac{1}{Z} = \frac{1}{10}$ via fractional item and guard splitting.)* $\blacksquare$

**Proposition 4 ($\Omega(n)$ message bound at $k = 4$).** *Setting $a_1 = \dots = a_m = 1, T = m$ ($m \ge 3, n = 2m + 1$) yields a $4$-action uniform-prior integer-payoff game (entries $O(m^3)$, polynomial even in unary) with $V^*_{\mathrm{CT}} = \frac{2m}{2m + 1}$ (or $\frac{2}{3}$ weighted), attained by $\{e_2, v_1, \dots, v_m\}$, in which **every** optimal equilibrium uses $\ge m + 1 = \frac{n + 1}{2}$ distinct active lotteries.*

*Proof.* Claims 1–4 and completeness hold verbatim for $T = A = m$, so attaining $\frac{2m}{2m + 1}$ forces $B_i = 0$ for every $i = 1, \dots, m$. For any $x = x_2 e_2 + (1 - x_2)\sum_{j=1}^m \lambda_j v_j \in B$, equation (4) gives $u_S(\beta_i)^\top x = -x_2 - 2(1 - x_2)\sum_{j \neq i} \lambda_j(j - i)^2 \le 0$, with equality **iff** $x_2 = 0$ and $\lambda_i = 1$ ($x = v_i$). With $e_2 \in \{x_m\}$ (Claim 1), all $m + 1$ distinct lotteries $\{e_2, v_1, \dots, v_m\}$ must appear on path. $\blacksquare$

**Corollary 5 (All fixed $k \ge 4$).** *For any $k \ge 5$, padding the uniform-prior game of Theorem 3 with actions $a \in \{5, \dots, k\}$ paying $\tilde{u}_S(\omega, a) = 0$ and $\tilde{u}_R(\omega, a) = -101 w_\omega < 0 \le \tilde{u}_R(\omega, 1)$ makes every $a \ge 5$ strictly dominated for the receiver, forcing $\rho(a \mid m) = 0$ in every equilibrium and leaving $V^*_{\mathrm{CT}}$ unchanged.* $\blacksquare$

*Open boundary:* Because `Subset Sum` is weakly $\mathrm{NP}$-complete ($O(mT)$ dynamic programming) and Theorem 3 uses integers of magnitude $\Theta(A m^2)$ (polynomial in binary bit-length, not unary), strong $\mathrm{NP}$-hardness vs. pseudo-polynomial time / FPTAS at $k = 4$ under unary encoding remains open.

---

## Lean 4 formalization

Formalized in `6,216` lines of Lean `4.36.0` (axioms `[propext, Classical.choice, Quot.sound]` only, double `leanchecker` replay passed, independent scope review `ACCEPT`, zero escape hatches) inside [Solution.lean](lean/Solution.lean). Headline theorems:

```lean
theorem three_message_reduction_k3 {n M : ℕ} (hM : 1 ≤ M) (G : CheapTalkGame n 3)
    (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ) (heq : IsCheapTalkEq G σ x) :
    ∃ (σ' : Fin n → Fin 3 → ℝ) (x' : Fin 3 → Fin 3 → ℝ),
      IsCheapTalkEq G σ' x' ∧ senderPayoff G σ x ≤ senderPayoff G σ' x'

theorem tightness_k3_four_states :
    (∃ (σ : Fin 4 → Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      IsCheapTalkEq tightnessGameK3 σ x ∧ senderPayoff tightnessGameK3 σ x = 55 / 6) ∧
    (∀ (M : ℕ) (_ : M ≤ 2) (σ : Fin 4 → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ),
      IsCheapTalkEq tightnessGameK3 σ x → senderPayoff tightnessGameK3 σ x ≤ 5)

theorem k3Subproblems_card_le {n : ℕ} (G : CheapTalkGame n 3) :
    (k3Partitions G).card * nonemptySupportTriples3.card ≤
      (1 + (2 * n + 1) ^ 2 + (2 * n + 1) ^ 3) * 343

theorem lp_decoupling_iff_k3 {n : ℕ} (G : CheapTalkGame n 3) (V : ℝ) :
    (∃ (M : ℕ) (_ : 1 ≤ M) (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ),
      IsCheapTalkEq G σ x ∧ V ≤ senderPayoff G σ x) ↔
    (∃ A ∈ k3Partitions G, ∃ S ∈ nonemptySupportTriples3,
      ∃ (q : Fin 3 → Fin n → ℝ) (x : Fin 3 → Fin 3 → ℝ),
        LP1Feasible G A S q ∧ LP2Feasible G A S x ∧ V ≤ lp2Obj G A x)

theorem fe327_k_ge_4_reduction (inst : SubsetSumInstance) (k : ℕ) (hk : 4 ≤ k) :
    HasSubsetSum inst ↔
      ∃ (M : ℕ) (_ : 1 ≤ M) (σ : Fin (2 * inst.m + 1) → Fin M → ℝ) (x : Fin M → Fin k → ℝ),
        IsCheapTalkEq (subsetSumGamePad inst k hk) σ x ∧
        (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ)) / (2 * inst.m + 1 : ℕ) ≤
          senderPayoff (subsetSumGamePad inst k hk) σ x

theorem message_lower_bound_k4 (m : ℕ) (hm : 3 ≤ m) :
    (∃ (σ : Fin (2 * m + 1) → Fin (m + 1) → ℝ) (x : Fin (m + 1) → Fin 4 → ℝ),
      IsCheapTalkEq (msgBoundGameK4 m) σ x ∧
      senderPayoff (msgBoundGameK4 m) σ x = (2 * (m : ℝ)) / (2 * m + 1 : ℕ)) ∧
    (∀ (M : ℕ) (_ : 1 ≤ M) (σ : Fin (2 * m + 1) → Fin M → ℝ) (x : Fin M → Fin 4 → ℝ),
      IsCheapTalkEq (msgBoundGameK4 m) σ x →
      (2 * (m : ℝ)) / (2 * m + 1 : ℕ) ≤ senderPayoff (msgBoundGameK4 m) σ x →
      m + 1 ≤ ((Finset.univ.filter (fun msg : Fin M => ∃ ω, 0 < σ ω msg)).image x).card ∧
      m + 1 ≤ M)
```

[Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md) · Human review pending
