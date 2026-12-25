# FE-327 · Computational Complexity of Sender-Optimal Cheap Talk with a Constant Number of Receiver Actions

## 1. Problem Statement

We study the exact computational complexity of computing the sender-optimal cheap-talk equilibrium value $V^*_{\mathrm{CT}}$ when the number of receiver actions $|A| = k \ge 3$ is a fixed constant (Crawford & Sobel, 1982; Lipnowski & Ravid, 2020; Babichenko, Talgam-Cohen, Xu, & Zabarnyi, ACM EC 2024, `arXiv:2311.09011`), matching specs/327.md verbatim:

- **Input instance.** Fix a constant integer $k \ge 3$. An instance $(\Omega, A, \mu, u_S, u_R)$ consists of a finite state space $\Omega = \{1, \dots, n\}$, a receiver action set $A = \{1, \dots, k\}$, an explicit rational full-support prior $\mu \in \Delta(\Omega) \cap \mathbb{Q}_{>0}^n$, and explicit rational utility tables $u_S, u_R : \Omega \times A \to \mathbb{Q}$ encoded in binary. Let $L$ denote the total binary encoding length of $(\mu, u_S, u_R)$.
- **Cheap-talk equilibrium.** A *cheap-talk equilibrium* $(M, \sigma, \rho, \beta)$ consists of a finite message space $M$, a sender signaling rule $\sigma : \Omega \to \Delta(M)$, a receiver action rule $\rho : M \to \Delta(A)$, and posterior beliefs $\beta : M \to \Delta(\Omega)$ obeying Bayes' rule on every on-path message $m \in M_+$ (where $\sum_{\omega \in \Omega} \mu(\omega)\sigma(m \mid \omega) > 0$), such that:
  1. *(Receiver optimality)* For every $m \in M$, every action $a \in \mathrm{supp}(\rho(\cdot \mid m))$ maximizes $\sum_{\omega \in \Omega} \beta(\omega \mid m)\, u_R(\omega, a')$ over $a' \in A$.
  2. *(Sender incentive compatibility)* For every $\omega \in \Omega$, every message $m \in \mathrm{supp}(\sigma(\cdot \mid \omega))$ maximizes $\sum_{a \in A} \rho(a \mid m')\, u_S(\omega, a)$ over all $m' \in M$.
- **Objective.** Let
  $$V^*_{\mathrm{CT}}(\Omega, A, \mu, u_S, u_R) := \sup_{(M, \sigma, \rho, \beta)} \sum_{\omega \in \Omega} \sum_{m \in M} \sum_{a \in A} \mu(\omega)\, \sigma(m \mid \omega)\, \rho(a \mid m)\, u_S(\omega, a)$$
  be the supremum expected sender payoff over all cheap-talk equilibria. For fixed constant $k \ge 3$ (and in particular for $k = 3$), determine whether $V^*_{\mathrm{CT}}$ (equivalently, the threshold decision problem $V^*_{\mathrm{CT}} \ge \tau$ for $\tau \in \mathbb{Q}$) can be computed in deterministic $\mathrm{poly}(n, L)$ time, or whether the problem is $\mathrm{NP}$-hard already for some fixed constant $k \ge 3$.

---

## 2. Verdict

**Verdict: `complete_dichotomy` — Sharp Phase Transition at $k = 3$ vs. $k = 4$.**

We completely resolve the open question of Babichenko, Talgam-Cohen, Xu, & Zabarnyi (EC 2024) for every fixed constant $k \ge 3$ by proving a **sharp complexity and message-complexity phase transition right between $k = 3$ and $k = 4$**:

1. **For $k = 3$: in $\mathrm{P}$ (exact deterministic polynomial time).** Every finite cheap-talk game with $|A| = 3$ **attains** its supremum $V^*_{\mathrm{CT}}$ at an exact cheap-talk equilibrium using **at most $3$ messages**, and this bound is tight even when mixed receiver strategies strictly outperform all pure-action and $\le 2$-message equilibria (Theorem 1). Exploiting the 2D cyclic normal-fan geometry of $\Delta(\{1,2,3\})$, $V^*_{\mathrm{CT}}$ and an exact rational optimal equilibrium are computed in deterministic time $\mathrm{poly}(n, L)$ via $O(n^3)$ decoupled linear programs (Theorem 2).
2. **For $k = 4$ (and every fixed constant $k \ge 4$): $\mathrm{NP}$-hard.** Deciding whether $V^*_{\mathrm{CT}} \ge \tau$ is $\mathrm{NP}$-hard already for **$k = 4$** receiver actions, even when restricted to a **uniform prior** $\mu(\omega) = 1/n$ and **integer utility matrices** $u_S, u_R \in \mathbb{Z}^{n \times 4}$, with an explicit positive decision gap between YES and NO instances (Theorem 3, Corollary 5). Simultaneously, optimal message complexity jumps discontinuously from $\le 3$ at $k = 3$ to **$\Omega(n)$** (specifically $\ge (n+1)/2$) already at $k = 4$ (Proposition 4).

| Receiver actions $k = \|A\|$ | Optimal message complexity $\|M\|$ | Complexity of computing $V^*_{\mathrm{CT}}$ | Source / Reference |
| :---: | :---: | :---: | :--- |
| $k = 1$ | $1$ | $O(n)$ (trivial) | Folklore |
| $k = 2$ | $\le 2$ | $\mathrm{P}$ (linear time) | Babichenko et al. (EC 2024) |
| **$k = 3$** | **$\le 3$ (tight; Theorem 1)** | **$\mathrm{P}$ ($O(n^3)$ LPs; Theorem 2)** | **This work** |
| **$k = 4$** | **$\ge (n+1)/2$ (Proposition 4)** | **$\mathrm{NP}$-hard (Theorem 3)** | **This work** |
| **$k \ge 5$** | **$\ge (n+1)/2$** | **$\mathrm{NP}$-hard (Corollary 5)** | **This work** |

**Geometric source of the phase transition.** In any cheap-talk equilibrium, the convex hull $P = \mathrm{conv}\{\rho(\cdot \mid m)\} \subseteq \Delta_{k-1}$ governs sender incentive compatibility through its normal fan, while receiver obedience depends only on the support face $\mathrm{supp}(x_m) \subseteq A$ of each vertex. For $k = 3$, $\Delta_2$ is a 2D triangle whose three facets are **1D edges**; fixing the outward edge normals of $P \subseteq \Delta_2$ yields a support-function LP whose boundary constraints across all three edges of $\Delta_2$ have rank at most $3$, collapsing any optimal polygon to at most $3$ vertices. For $k = 4$, $\Delta_3$ is a 3D tetrahedron whose facets are **2D triangles**; a single 2D facet $F_2 \subset \Delta_3$ accommodates an arbitrary convex $m$-gon $D$, and guard states pinned to the opposite apex $e_2$ restrict every equilibrium polytope to the 3D pyramid $\mathrm{conv}(e_2, D)$, enabling $m$ independent binary item activations coupled through a single receiver-obedience budget state $\rho_0$.

---

## 3. Main Theorems

**Theorem 1 (3-Message Optimality and Attainment for $k = 3$).**
*For every finite cheap-talk instance $(\Omega, A, \mu, u_S, u_R)$ with $|A| = 3$, the supremum $V^*_{\mathrm{CT}}$ is attained by an exact cheap-talk equilibrium $(M^*, \sigma^*, \rho^*, \beta^*)$ with $|M^*| \le 3$ messages, whose induced receiver lotteries $\{\rho^*(\cdot \mid m) : m \in M^*\} \subseteq \Delta(\{1,2,3\})$ are in convex position (a point, a line segment, or a non-degenerate triangle). Moreover, the bound $|M^*| \le 3$ is tight: there exists a $4$-state uniform-prior integer-payoff instance with $|A| = 3$ satisfying*
$$V^*_{\mathrm{babble}} = \frac{5}{2} < V^*_{\mathrm{pure}} = V^*_{|M| \le 2} = 5 < V^*_{|M| = 3} = V^*_{\mathrm{CT}} = \frac{55}{6}.$$

**Theorem 2 (Deterministic Polynomial-Time Algorithm for $k = 3$).**
*For $k = 3$, there exists a deterministic algorithm running in time polynomial in $n = |\Omega|$ and the binary encoding length $L$ of $(\mu, u_S, u_R)$ that computes the exact rational value $V^*_{\mathrm{CT}} \in \mathbb{Q}$ and outputs an exact rational optimal cheap-talk equilibrium with at most $3$ messages. Specifically, the algorithm solves at most $O(n^3)$ decoupled linear programs, each with at most $3n$ variables and $O(n)$ constraints (or $9$ variables and $O(n)$ constraints).*

**Theorem 3 ($\mathrm{NP}$-Hardness for $k = 4$).**
*There is a deterministic polynomial-time Karp reduction mapping any positive integer `Subset Sum` instance $(a_1, \dots, a_m; T)$ ($m \ge 3$, $a_i \in \mathbb{Z}_{\ge 1}$, $A := \sum_{i=1}^m a_i$, $0 < T < A$) to a $4$-action cheap-talk instance $(\Omega, \{1,2,3,4\}, \mu, u_S, u_R)$ with $n = 2m + 1$ states, strictly positive rational prior $\mu$, integer utility matrices $u_S, u_R \in \mathbb{Z}^{n \times 4}$, and rational threshold $\tau \in \mathbb{Q}$ such that (with $Z := m + T + A$):*
- *If there exists $S^* \subseteq \{1, \dots, m\}$ with $\sum_{i \in S^*} a_i = T$, then $V^*_{\mathrm{CT}} = \tau := \frac{3T - A}{Z}$ (attained by an exact equilibrium with $|S^*| + 1$ messages);*
- *If no subset sums to $T$, then $V^*_{\mathrm{CT}} \le \tau - \frac{1}{Z}$.*

*The same reduction holds under the **uniform prior** $\mu(\omega) = \frac{1}{2m+1}$ with integer utility matrices $u_S, u_R \in \mathbb{Z}^{n \times 4}$, threshold $\tau_{\mathrm{unif}} = \frac{3T - A}{2m+1}$, and gap $\frac{1}{2m+1}$. Consequently, computing $V^*_{\mathrm{CT}}$ (and deciding $V^*_{\mathrm{CT}} \ge \tau$) is $\mathrm{NP}$-hard for $k = 4$.*

**Proposition 4 (Linear Message-Complexity Lower Bound for $k = 4$).**
*For every integer $m \ge 3$, setting $a_1 = \dots = a_m = 1$ and $T = m$ in the construction of Theorem 3 yields a $4$-action cheap-talk instance with $n = 2m + 1$ states, uniform (or weighted) prior, and integer payoffs in which **every** sender-optimal cheap-talk equilibrium uses at least $m + 1 = \frac{n + 1}{2}$ distinct messages.*

**Corollary 5 ($\mathrm{NP}$-Hardness for Every Fixed Constant $k \ge 4$).**
*For every fixed constant integer $k \ge 4$, computing $V^*_{\mathrm{CT}}$ (equivalently, deciding $V^*_{\mathrm{CT}} \ge \tau$) is $\mathrm{NP}$-hard, even under a uniform prior and integer payoffs.*

---

## 4. Complete Proofs

### 4.1. Unnormalized-Posterior Formulation and Extreme-Point Reduction (General $k \ge 1$)

For any finite cheap-talk game $(\Omega, A, \mu, u_S, u_R)$ with $|\Omega| = n$, $|A| = k$, and $\mu \in \mathbb{Q}_{>0}^n$, and for each nonempty action subset $S \subseteq A$, define the closed convex polyhedral *receiver-obedience cone*
$$C_S := \left\{ q \in \mathbb{R}_{\ge 0}^n : \sum_{\omega \in \Omega} q(\omega)\bigl(u_R(\omega, a) - u_R(\omega, a')\bigr) \ge 0 \quad \forall a \in S, \; \forall a' \in A \right\}.$$
Note the fundamental **cone-monotonicity** property: for any nonempty $S' \subseteq S \subseteq A$,
$$C_S \subseteq C_{S'}. \tag{1}$$

**Lemma 1 (On-Path Extreme-Point Reduction).**
*Let $(M, \sigma, \rho, \beta)$ be any cheap-talk equilibrium with expected sender payoff $V$. Then there exists a cheap-talk equilibrium $\{(q_m, x_m)\}_{m=1}^r$ with $q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ and distinct lotteries $x_m \in \Delta(A)$ such that:*
1. *$\sum_{m=1}^r q_m = \mu$;*
2. *$q_m \in C_{\mathrm{supp}(x_m)}$ for all $m \in \{1, \dots, r\}$;*
3. *for every $\omega \in \Omega$ and $m \in \{1, \dots, r\}$, $q_m(\omega) > 0 \implies u_S(\omega)^\top x_m = \max_{m' \in \{1, \dots, r\}} u_S(\omega)^\top x_{m'}$;*
4. *$\{x_1, \dots, x_r\} = V(P)$ is the set of extreme points of the polytope $P := \mathrm{conv}\{x_1, \dots, x_r\} \subseteq \Delta(A)$;*
5. *its expected sender payoff $\sum_{m=1}^r \sum_{\omega \in \Omega} q_m(\omega)\, u_S(\omega)^\top x_m$ equals $V$.*

*Conversely, any finite collection $\{(q_m, x_m)\}_{m=1}^r$ satisfying (1)–(3) defines a valid cheap-talk equilibrium via $M = \{1, \dots, r\}$, $\sigma(m \mid \omega) = q_m(\omega)/\mu(\omega)$, $\rho(\cdot \mid m) = x_m$, and $\beta(\omega \mid m) = q_m(\omega)/\sum_{\omega'} q_m(\omega')$.*

*Proof.*
First let $M_+ := \{m \in M : \sum_\omega \mu(\omega)\sigma(m \mid \omega) > 0\}$. Because $\mu(\omega) > 0$ for all $\omega \in \Omega$, every $\sigma(\cdot \mid \omega)$ is supported on $M_+$. Deleting off-path messages $M \setminus M_+$ leaves Bayes' rule, receiver optimality on $M_+$, and the expected sender payoff unchanged, and only shrinks the deviation set in sender IC from $M$ to $M_+$. Setting $q_m(\omega) := \mu(\omega)\sigma(m \mid \omega)$ and $x_m := \rho(\cdot \mid m)$ gives (1)–(3) since $\sum_\omega \beta(\omega \mid m)(u_R(\omega, a) - u_R(\omega, a')) \ge 0$ is equivalent (upon multiplying by $\sum_{\omega'} q_m(\omega') > 0$) to $q_m \in C_{\mathrm{supp}(x_m)}$.

Next, if two messages $m_1 \neq m_2$ share the same lottery $x_{m_1} = x_{m_2} =: x$, replacing them by a single message with mass $q_{m_1} + q_{m_2} \in C_{\mathrm{supp}(x)}$ (as $C_{\mathrm{supp}(x)}$ is a convex cone) preserves (1)–(3) and payoff $V$. Thus we may assume all $x_m$ are distinct.

Finally, let $P := \mathrm{conv}\{x_m : m \in M_+\}$ and let $V(P) \subseteq \{x_m : m \in M_+\}$ be its set of extreme points. Suppose some message $m_0$ has $x_{m_0} \notin V(P)$. Write $x_{m_0} = \sum_{x \in V(P)} \lambda_x x$ with $\lambda_x \ge 0$, $\sum_{x \in V(P)} \lambda_x = 1$, and fix any $x^* \in V(P)$ with $\lambda_{x^*} > 0$.
- *Support containment:* For every $a \in \mathrm{supp}(x^*)$, we have $x^*_a > 0$, hence $x_{m_0, a} \ge \lambda_{x^*} x^*_a > 0$, so $a \in \mathrm{supp}(x_{m_0})$. Thus $\mathrm{supp}(x^*) \subseteq \mathrm{supp}(x_{m_0})$, and by (1), $q_{m_0} \in C_{\mathrm{supp}(x_{m_0})} \subseteq C_{\mathrm{supp}(x^*)}$.
- *Sender IC preservation:* For any $\omega \in \Omega$ with $q_{m_0}(\omega) > 0$, sender IC gives $u_S(\omega)^\top x_{m_0} = \max_{x \in P} u_S(\omega)^\top x =: v(\omega)$. Since $v(\omega) = \sum_{x \in V(P)} \lambda_x (u_S(\omega)^\top x)$ and every term satisfies $u_S(\omega)^\top x \le v(\omega)$ with $\lambda_{x^*} > 0$, we must have $u_S(\omega)^\top x^* = v(\omega)$.

Merging $q_{m_0}$ into $q_{x^*}$ (so $q'_{x^*} := q_{x^*} + q_{m_0} \in C_{\mathrm{supp}(x^*)}$) and deleting $m_0$ leaves $P = \mathrm{conv}(V(P))$ unchanged (so $\max_{x \in P} u_S(\omega)^\top x$ is unchanged for every $\omega$), preserves (1)–(3), and preserves the exact sender payoff $V$. Iterating over all non-extreme points yields (4) and (5). The converse is immediate from the definitions. $\square$

---

### 4.2. Proof of Theorem 1: 3-Message Optimality and Attainment for $k = 3$

Fix $k = 3$ and identify $\Delta(\{1,2,3\})$ affinely with the 2D triangle
$$T := \{(y_1, y_2) \in \mathbb{R}_{\ge 0}^2 : y_1 + y_2 \le 1\}, \qquad x(y) := (y_1, y_2, 1 - y_1 - y_2).$$
For each state $\omega \in \Omega$, write
$$u_S(\omega)^\top x(y) = d_\omega + c_\omega^\top y, \qquad d_\omega := u_S(\omega, 3), \quad c_\omega := \bigl(u_S(\omega, 1) - u_S(\omega, 3),\; u_S(\omega, 2) - u_S(\omega, 3)\bigr) \in \mathbb{Q}^2.$$

Let $\{(q_m, y_m)\}_{m=1}^r$ be any cheap-talk equilibrium in extreme-point form (Lemma 1), with $P := \mathrm{conv}(y_1, \dots, y_r) \subseteq T$ and supports $S_m := \mathrm{supp}(x(y_m)) \subseteq \{1,2,3\}$. We prove that there exists a cheap-talk equilibrium with at most $3$ messages achieving expected sender payoff at least as large.

If $r \le 3$, there is nothing to prove. Assume henceforth that $r \ge 4$, so $P \subseteq T$ is a non-degenerate 2D convex $r$-gon with vertices $y_1, \dots, y_r$ ordered strictly counterclockwise around $\partial P$ (indices modulo $r$). For each edge $e \in \{1, \dots, r\}$ from $y_e$ to $y_{e+1}$, let
$$v_e := \frac{y_{e+1} - y_e}{\|y_{e+1} - y_e\|_2} \in S^1, \qquad u_e := (v_{e, 2},\; -v_{e, 1}) \in S^1$$
be the unit counterclockwise tangent and unit outward normal of edge $e$. Because $P$ is a non-degenerate convex $r$-gon, the outward normals $u_1, \dots, u_r$ are strictly distinct in counterclockwise order around $S^1$, and for each vertex $m \in \{1, \dots, r\}$ the counterclockwise angle from $u_{m-1}$ to $u_m$ lies strictly in $(0, \pi)$, so $\det[u_{m-1}; u_m] := u_{m-1,1} u_{m,2} - u_{m-1,2} u_{m,1} > 0$.

For any vector of edge support distances $h = (h_1, \dots, h_r) \in \mathbb{R}^r$, define:
- the intersection polytope $P(h) := \{y \in \mathbb{R}^2 : u_e^\top y \le h_e \;\; \forall e = 1, \dots, r\}$;
- for each $m \in \{1, \dots, r\}$, the unique linear map $y_m(h) \in \mathbb{R}^2$ solving the nonsingular $2 \times 2$ system
  $$u_{m-1}^\top y_m(h) = h_{m-1}, \qquad u_m^\top y_m(h) = h_m; \tag{2}$$
- for each $e \in \{1, \dots, r\}$, the signed edge length $\ell_e(h) := v_e^\top (y_{e+1}(h) - y_e(h))$, which is linear in $h$.

Note that the original polygon satisfies $P = P(h^{(0)})$ where $h^{(0)}_e := u_e^\top y_e$, with $y_m(h^{(0)}) = y_m$ and $\ell_e(h^{(0)}) = \|y_{e+1} - y_e\|_2 > 0$.

**Lemma 2 (Fixed-Normal Support-Function Feasibility and Normal-Cone Preservation).**
*If $h \in \mathbb{R}^r$ satisfies $\ell_e(h) \ge 0$ for all $e \in \{1, \dots, r\}$, then:*
1. *$y_m(h) \in P(h)$ for all $m \in \{1, \dots, r\}$, and $P(h) = \mathrm{conv}\{y_1(h), \dots, y_r(h)\}$;*
2. *for every $m \in \{1, \dots, r\}$ and every $c \in N_P(y_m) := \mathbb{R}_{\ge 0} u_{m-1} + \mathbb{R}_{\ge 0} u_m$,*
   $$y_m(h) \in \arg\max_{y \in P(h)} c^\top y.$$

*Proof.*
By (2), $u_e^\top y_e(h) = h_e = u_e^\top y_{e+1}(h)$, so $y_{e+1}(h) - y_e(h)$ is orthogonal to $u_e$ and therefore equals $\ell_e(h)\, v_e$. Fix any $e' \in \{1, \dots, r\}$. Partition $\{1, \dots, r\} \setminus \{e'\}$ into
$$J_+ := \{j : \det[u_{e'}; u_j] > 0\}, \qquad J_- := \{j : \det[u_{e'}; u_j] < 0\},$$
and at most one index $j_{\mathrm{opp}}$ with $u_{j_{\mathrm{opp}}} = -u_{e'}$. Since $u_1, \dots, u_r$ are in strict counterclockwise order around $S^1$, $J_+$ is a contiguous cyclic block immediately following $e'$ counterclockwise, and $J_-$ is a contiguous cyclic block immediately preceding $e'$ clockwise. Moreover, using $v_j = (-u_{j,2}, u_{j,1})$, we have the exact identity
$$u_{e'}^\top v_j = u_{e', 1}(-u_{j, 2}) + u_{e', 2} u_{j, 1} = -\det[u_{e'}; u_j].$$
Hence:
- For every $j \in J_+$, $u_{e'}^\top(y_{j+1}(h) - y_j(h)) = -\ell_j(h)\det[u_{e'}; u_j] \le 0$. Starting from $u_{e'}^\top y_{e'+1}(h) = h_{e'}$ and stepping forward through $J_+$, we obtain $u_{e'}^\top y_m(h) \le h_{e'}$ for every vertex $m$ reached along $J_+$.
- For every $j \in J_-$, $u_{e'}^\top(y_j(h) - y_{j+1}(h)) = \ell_j(h)\det[u_{e'}; u_j] \le 0$. Starting from $u_{e'}^\top y_{e'}(h) = h_{e'}$ and stepping backward through $J_-$, we obtain $u_{e'}^\top y_m(h) \le h_{e'}$ for every vertex $m$ reached along $J_-$.

Since $e', e'+1$, and the vertices reached by $J_+$ and $J_-$ exhaust $\{1, \dots, r\}$ (including both endpoints of $j_{\mathrm{opp}}$ if present), $u_{e'}^\top y_m(h) \le h_{e'}$ holds for all $e', m \in \{1, \dots, r\}$. Thus $y_m(h) \in P(h)$ for every $m$.

Now let $c = \alpha u_{m-1} + \beta u_m \in N_P(y_m)$ with $\alpha, \beta \ge 0$. For every $y \in P(h)$,
$$c^\top y = \alpha u_{m-1}^\top y + \beta u_m^\top y \le \alpha h_{m-1} + \beta h_m = \alpha u_{m-1}^\top y_m(h) + \beta u_m^\top y_m(h) = c^\top y_m(h).$$
Because $y_m(h) \in P(h)$, this proves part (2). Since $\bigcup_{m=1}^r N_P(y_m) = \mathbb{R}^2$, every linear functional attains its maximum over the compact convex set $P(h)$ at some $y_m(h)$, which by the separating hyperplane theorem implies $P(h) = \mathrm{conv}\{y_1(h), \dots, y_r(h)\}$. $\square$

Now define the **support-function polytope** $\mathcal{H} \subset \mathbb{R}^r$ by
$$\mathcal{H} := \Bigl\{ h \in \mathbb{R}^r : \ell_e(h) \ge 0 \;\; \forall e \in \{1, \dots, r\}, \quad x(y_m(h)) \in \Delta(S_m) \;\; \forall m \in \{1, \dots, r\} \Bigr\}, \tag{3}$$
where $x(y_m(h)) \in \Delta(S_m)$ denotes the linear inequalities $x_a(y_m(h)) \ge 0$ for $a \in S_m$ and linear equalities $x_a(y_m(h)) = 0$ for $a \notin S_m$. Clearly $h^{(0)} \in \mathcal{H}$, so $\mathcal{H}$ is nonempty and closed. For every $h \in \mathcal{H}$ and every $e$, $y_e(h) \in T$ implies $\|y_e(h)\|_2 \le 1$, hence $|h_e| = |u_e^\top y_e(h)| \le 1$; thus $\mathcal{H}$ is a nonempty compact polytope in $\mathbb{R}^r$.

Consider the affine objective on $\mathcal{H}$:
$$F(h) := \sum_{m=1}^r \sum_{\omega \in \Omega} q_m(\omega) \bigl(d_\omega + c_\omega^\top y_m(h)\bigr).$$
Because $\mathcal{H}$ is a compact polytope, $F$ attains its maximum over $\mathcal{H}$ at an **extreme point (vertex)** $h^*$ of $\mathcal{H}$, with $F(h^*) \ge F(h^{(0)}) = V$.

**Lemma 3 (Rank-3 Boundary Constraint Bound).**
*At every extreme point $h^*$ of $\mathcal{H}$, the polytope $P^* := P(h^*)$ has at most $3$ distinct vertices.*

*Proof.*
Let $E^* := \{e \in \{1, \dots, r\} : \ell_e(h^*) > 0\}$ be the set of surviving (positive-length) edges, and set $r^* := |E^*|$. Since $\sum_{e \in E^*} \ell_e(h^*) v_e = \sum_{e=1}^r (y_{e+1}(h^*) - y_e(h^*)) = 0$, we cannot have $r^* = 1$. If $r^* = 0$, all $y_m(h^*)$ coincide ($1$ vertex); if $r^* = 2$, the two surviving edges have opposite tangents $v_{e_1} = -v_{e_2}$ and $P^*$ is a line segment ($2$ vertices); if $r^* = 3$, $P^*$ has $3$ vertices.

Assume for contradiction that $r^* \ge 4$. Because $\sum_{e \in E^*} \ell_e(h^*) v_e = 0$ with $\ell_e(h^*) > 0$ and $r^* \ge 4$ strictly distinct unit vectors $v_e$, the set $\{v_e : e \in E^*\}$ cannot lie in any closed half-plane, so every consecutive counterclockwise angular gap between surviving tangents (and hence between surviving outward normals $u_e$) is strictly less than $\pi$. Consequently, $P^*$ is a non-degenerate convex $r^*$-gon whose $r^*$ distinct extreme points $z_1, \dots, z_{r^*}$ (ordered strictly counterclockwise) correspond to the $r^*$ connected components (contiguous cyclic blocks) $B_1, \dots, B_{r^*}$ of $\{1, \dots, r\}$ formed by contracting all zero-length edges $e \notin E^*$: for every $m \in B_j$, $y_m(h^*) = z_j$. Let $e_-(j), e_+(j) \in E^*$ be the two surviving edges incident to $z_j$ (immediately preceding and following $B_j$ counterclockwise). Since the counterclockwise angle from $u_{e_-(j)}$ to $u_{e_+(j)}$ lies strictly in $(0, \pi)$, we have $\det[u_{e_-(j)}; u_{e_+(j)}] > 0$.

For any perturbation $\delta = (\delta_e)_{e \in E^*} \in \mathbb{R}^{E^*}$, define a perturbed point $z_j(\delta) \in \mathbb{R}^2$ (affine in $\delta$) as the unique solution of
$$u_{e_-(j)}^\top z_j(\delta) = h^*_{e_-(j)} + \delta_{e_-(j)}, \qquad u_{e_+(j)}^\top z_j(\delta) = h^*_{e_+(j)} + \delta_{e_+(j)},$$
and define $h(\delta) \in \mathbb{R}^r$ by
$$h_e(\delta) := \begin{cases} h^*_e + \delta_e & \text{if } e \in E^*, \\ u_e^\top z_j(\delta) & \text{if } e \notin E^* \text{ lies strictly between } e_-(j) \text{ and } e_+(j). \end{cases}$$
Notice that $h(0) = h^*$, $h(\delta)$ is affine in $\delta$, and $\delta \neq 0 \implies h(\delta) \neq h^*$ (from coordinates $e \in E^*$). For every $j \in \{1, \dots, r^*\}$ and every original vertex $m \in B_j$, both incident edges $m - 1$ and $m$ satisfy $u_{m-1}^\top z_j(\delta) = h_{m-1}(\delta)$ and $u_m^\top z_j(\delta) = h_m(\delta)$; since $\det[u_{m-1}; u_m] > 0$, the unique solution of (2) is
$$y_m(h(\delta)) = z_j(\delta) \qquad \forall j \in \{1, \dots, r^*\}, \; \forall m \in B_j.$$
Consequently, $\ell_e(h(\delta)) = 0$ identically for all collapsed edges $e \notin E^*$, and by continuity $\ell_e(h(\delta)) > 0$ for all surviving edges $e \in E^*$ whenever $\|\delta\|_2$ is sufficiently small.

Let $S_j^* := \mathrm{supp}(x(z_j)) \subseteq \{1, 2, 3\}$. Since $y_m(h^*) = z_j$ and $h^* \in \mathcal{H}$, we have $x(z_j) \in \Delta(S_m)$ for every $m \in B_j$, hence $S_j^* \subseteq \bigcap_{m \in B_j} S_m$. By continuity, $x_a(z_j(\delta)) > 0$ for all $a \in S_j^*$ whenever $\|\delta\|_2$ is small. Therefore, $h(\delta) \in \mathcal{H}$ holds for all sufficiently small scalar multiples $\pm \varepsilon \delta$ provided $\delta \in \mathbb{R}^{E^*}$ satisfies the homogeneous linear system
$$x_a(z_j(\delta)) - x_a(z_j) = 0 \qquad \forall j \in \{1, \dots, r^*\}, \; \forall a \in \{1, 2, 3\} \setminus S_j^*. \tag{4}$$

We bound the rank of (4) by examining each of the three edges $E_a := \{y \in T : x_a(y) = 0\}$ ($a \in \{1, 2, 3\}$) of the triangle $T$. Fix $a \in \{1, 2, 3\}$ and let $J_a := \{j \in \{1, \dots, r^*\} : x_a(z_j) = 0\}$. Since $P^* \subseteq T$ is a non-degenerate convex $r^*$-gon with strict extreme points $z_1, \dots, z_{r^*}$, and $E_a$ lies on a supporting line of $P^*$, the exposed face $P^* \cap E_a$ is one of three types:
- **Empty ($|J_a| = 0$):** contributes $0$ linear equations to (4).
- **A single vertex ($J_a = \{j\}$):** contributes $1$ linear equation $x_a(z_j(\delta)) - x_a(z_j) = 0$ to (4).
- **A single surviving edge ($J_a = \{j, j+1\}$):** since $z_j \neq z_{j+1}$ both lie on $E_a$, the surviving edge $e^* := e_+(j) = e_-(j+1) \in E^*$ lies on the line $\{x_a(y) = 0\}$. Hence its outward normal $u_{e^*}$ is a positive scalar multiple of the outward normal to $\{x_a(y) = 0\}$, which means $x_a(y) = 0 \iff u_{e^*}^\top y = h^*_{e^*}$. By definition of $z_j(\delta)$ and $z_{j+1}(\delta)$, both satisfy $u_{e^*}^\top z_j(\delta) = h^*_{e^*} + \delta_{e^*}$ and $u_{e^*}^\top z_{j+1}(\delta) = h^*_{e^*} + \delta_{e^*}$. Therefore **both** equations $x_a(z_j(\delta)) = 0$ and $x_a(z_{j+1}(\delta)) = 0$ are equivalent to the **single** linear equation $\delta_{e^*} = 0$.

No third vertex can belong to $J_a$ because $z_1, \dots, z_{r^*}$ are strict extreme points of $P^*$. Summing over $a \in \{1, 2, 3\}$, the homogeneous linear system (4) has rank at most $1 + 1 + 1 = 3 < r^* = \dim(\mathbb{R}^{E^*})$. Hence there exists a nonzero $\delta \in \mathbb{R}^{E^*}$ solving (4), so for small $\varepsilon > 0$ both $h(\varepsilon \delta)$ and $h(-\varepsilon \delta)$ lie in $\mathcal{H}$ with $h(\varepsilon \delta) \neq h^*$ and $h^* = \frac{1}{2}(h(\varepsilon \delta) + h(-\varepsilon \delta))$, contradicting that $h^*$ is an extreme point of $\mathcal{H}$. Therefore $r^* \le 3$. $\square$

*Proof of Theorem 1 (completion).*
At the extreme point $h^*$, let $v^* := |V(P^*)| \in \{1, 2, 3\}$ be the number of distinct vertices $z_1, \dots, z_{v^*}$ of $P^*$ (corresponding to $r^* = |E^*| \in \{0, 2, 3\}$ surviving edges, respectively), and merge each vertex block $B_j := \{m \in \{1, \dots, r\} : y_m(h^*) = z_j\}$ into $Q_j := \sum_{m \in B_j} q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ with lottery $x(z_j)$. For every $m \in B_j$, we have $x(z_j) \in \Delta(S_m)$, so $\mathrm{supp}(x(z_j)) \subseteq S_m$, hence by (1) $q_m \in C_{S_m} \subseteq C_{\mathrm{supp}(x(z_j))}$; summing over $m \in B_j$ gives $Q_j \in C_{\mathrm{supp}(x(z_j))}$. For every $\omega \in \Omega$ with $q_m(\omega) > 0$ ($m \in B_j$), sender IC in the original equilibrium implies $c_\omega \in N_P(y_m)$, so Lemma 2(2) gives $c_\omega^\top z_j = c_\omega^\top y_m(h^*) = \max_{y \in P^*} c_\omega^\top y$. Thus $\{(Q_j, x(z_j))\}_{j=1}^{v^*}$ is a valid cheap-talk equilibrium with $v^* \le 3$ messages and payoff $F(h^*) \ge V$.

To prove **attainment** of the supremum $V^*_{\mathrm{CT}}$, take a sequence of cheap-talk equilibria whose payoffs converge to $V^*_{\mathrm{CT}}$. By the reduction just proved, each may be replaced by an equilibrium with at most $3$ messages (padded to length $3$ with $q_m^{(t)} = 0$ and $x_m^{(t)} = x_1^{(t)}$ if fewer than $3$ messages). Since there are finitely many support triples $(S_1, S_2, S_3) \in (2^{\{1,2,3\}} \setminus \{\emptyset\})^3$ and the space $\{(q_1, q_2, q_3) \in \mathbb{R}_{\ge 0}^{3n} : \sum_m q_m = \mu\} \times \Delta_2^3$ is compact, pass to a subsequence with constant supports $(S_1, S_2, S_3)$ converging to $(q_1^*, q_2^*, q_3^*, x_1^*, x_2^*, x_3^*)$. By closedness of each $C_{S_m}$ and $\Delta(S_m)$, we have $q_m^* \in C_{S_m} \subseteq C_{\mathrm{supp}(x_m^*)}$ (since $\mathrm{supp}(x_m^*) \subseteq S_m$). If $q_m^*(\omega) > 0$, then $q_m^{(t)}(\omega) > 0$ for large $t$, so $u_S(\omega)^\top x_m^{(t)} \ge u_S(\omega)^\top x_{m'}^{(t)}$ passes to the limit $u_S(\omega)^\top x_m^* \ge u_S(\omega)^\top x_{m'}^*$. Dropping any $m$ with $q_m^* = 0$ and merging duplicates (Lemma 1) yields an exact cheap-talk equilibrium with $\le 3$ messages attaining $V^*_{\mathrm{CT}}$.

**Tightness example ($4$ states, uniform prior, integer payoffs).** Consider $\Omega = \{1, 2, 3, 4\}$, $\mu = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$, and
$$u_S = \begin{pmatrix} 10 & 0 & 0 \\ 0 & 10 & 12 \\ 0 & 0 & 10 \\ 0 & 0 & 10 \end{pmatrix}, \qquad u_R = \begin{pmatrix} 10 & 0 & 0 \\ 0 & 10 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}.$$
- *Babbling ($r = 1$):* At $\mu$, receiver payoffs are $(\frac{11}{4}, \frac{10}{4}, \frac{1}{4})$, so action $1$ is uniquely optimal and $V^*_{\mathrm{babble}} = \frac{1}{4}(10 + 0 + 0 + 0) = \frac{5}{2}$.
- *Pure actions:* The subset $\{1, 2\}$ is implementable by sending state $1$ to $a_1$ and states $2, 3, 4$ to $a_2$ (note that states $3$ and $4$ are indifferent between $a_1$ and $a_2$ with sender payoff $0$, and pooling states $2, 3, 4$ yields aggregate receiver payoff $\frac{1}{4}(1, 10, 1) \in C_{\{2\}}$), giving payoff $\frac{1}{4}(10 + 10 + 0 + 0) = 5$. Any pure subset containing $a_3$ fails because states $2, 3, 4$ all strictly prefer $a_3$ over $a_1, a_2$ (with $u_S(2) = (0, 10, 12)$), forcing all of states $2, 3, 4$ onto $a_3$, where receiver payoffs are $\frac{1}{4}(1, 10, 1) \notin C_{\{3\}}$. Thus $V^*_{\mathrm{pure}} = 5$.
- *At most $2$ messages ($r \le 2$):* Exhaustive exact verification in verify.py (Suite 2A) confirms $V^*_{|M| \le 2} = 5$.
- *$3$ messages ($r = 3$):* Setting $x_1 = (1, 0, 0)$, $x_2 = (0, 1, 0)$, $x_3 = (\frac{1}{6}, 0, \frac{5}{6})$ with $q_1 = (\frac{1}{4}, 0, 0, 0)$, $q_2 = (0, \frac{1}{4}, 0, 0)$, $q_3 = (0, 0, \frac{1}{4}, \frac{1}{4})$ satisfies $q_1 \in C_{\{1\}}$, $q_2 \in C_{\{2\}}$, and $q_3^\top u_R = (\frac{1}{4}, 0, \frac{1}{4}) \in C_{\{1,3\}}$; for state $2$, $u_S(2)^\top x_2 = 10 = \frac{5}{6} \cdot 12 = u_S(2)^\top x_3$, so sender IC holds for all states, achieving $V^*_{\mathrm{CT}} = \frac{1}{4}(10 + 10 + \frac{25}{3} + \frac{25}{3}) = \frac{55}{6}$. $\square$

---

### 4.3. Proof of Theorem 2: Deterministic Polynomial-Time Algorithm for $k = 3$

By Theorem 1, $V^*_{\mathrm{CT}}$ is attained by an exact equilibrium with $r \in \{1, 2, 3\}$ distinct extreme-point lotteries $x_1, \dots, x_r \in \Delta(\{1,2,3\})$. Partition $\Omega$ into
$$\Omega_0 := \{\omega \in \Omega : c_\omega = (0, 0)\}, \qquad \Omega_+ := \Omega \setminus \Omega_0.$$
Group $\Omega_+$ by positive ray equivalence ($c_\omega \sim c_{\omega'} \iff \exists \lambda > 0, c_\omega = \lambda c_{\omega'}$) into $D \le n$ distinct rays $R_0, R_1, \dots, R_{D-1}$, sorted in exact counterclockwise order using only rational half-plane and cross-product comparisons ($x_1 y_2 - y_1 x_2 \gtrless 0$; zero transcendental functions).

For any candidate message count $r \in \{1, 2, 3\}$, any *allowed-message assignment* $\mathcal{A} : \Omega \to 2^{\{1, \dots, r\}} \setminus \{\emptyset\}$ (where $\mathcal{A}(\omega)$ lists which messages state $\omega$ is permitted to send), and any tuple of nonempty supports $\mathbf{S} = (S_1, \dots, S_r) \in (2^{\{1,2,3\}} \setminus \{\emptyset\})^r$, define two **decoupled rational linear programs**:

1. **LP1 (Receiver-Obedience Feasibility in $q$):** Find $q_1, \dots, q_r \in \mathbb{R}_{\ge 0}^n$ such that:
   $$\sum_{m=1}^r q_m(\omega) = \mu(\omega) \quad (\forall \omega \in \Omega), \qquad q_m(\omega) = 0 \quad (\forall \omega \in \Omega, \; m \notin \mathcal{A}(\omega)), \qquad q_m \in C_{S_m} \quad (\forall m \in \{1, \dots, r\}).$$
2. **LP2 (Sender-IC Optimization in $x$):** Choose a fixed representative $m_0(\omega) \in \mathcal{A}(\omega)$ for each $\omega \in \Omega$, and maximize
   $$\Phi(x_1, \dots, x_r) := \sum_{\omega \in \Omega} \mu(\omega)\, u_S(\omega)^\top x_{m_0(\omega)}$$
   over $(x_1, \dots, x_r) \in \Delta(S_1) \times \dots \times \Delta(S_r)$ subject to
   $$u_S(\omega)^\top x_m = u_S(\omega)^\top x_{m_0(\omega)} \quad (\forall \omega \in \Omega, \; \forall m \in \mathcal{A}(\omega)), \tag{IC-eq}$$
   $$u_S(\omega)^\top x_{m'} \le u_S(\omega)^\top x_{m_0(\omega)} \quad (\forall \omega \in \Omega, \; \forall m' \notin \mathcal{A}(\omega)). \tag{IC-ineq}$$

**Enumeration of allowed-message assignments $\mathcal{A}$:**
- **$r = 1$:** The unique assignment $\mathcal{A}(\omega) = \{1\}$ for all $\omega \in \Omega$ ($1 \times 7 = 7$ subproblems).
- **$r = 2$:** If $D = 0$, $\mathcal{A}(\omega) = \{1, 2\}$ for all $\omega$. If $D \ge 1$, for any line segment $P = [y_1, y_2]$ ($y_1 \neq y_2$) with direction $d := y_2 - y_1 \neq 0$, a state $\omega \in \Omega_+$ has $\mathcal{A}(\omega) = \{1\}$ if $c_\omega^\top d < 0$, $\{2\}$ if $c_\omega^\top d > 0$, and $\{1, 2\}$ if $c_\omega^\top d = 0$ (while $\mathcal{A}(\omega) = \{1, 2\}$ for $\omega \in \Omega_0$). Deduplicate and cyclically sort the $m_u \le 2D$ rays $\{\pm c_d\}$: if $m_u = 2$ (all nonzero $c_\omega$ lie on a single line spanned by $e_0$), test $d \in \{\pm e_0, (-e_{0,2}, e_{0,1})\}$; if $m_u \ge 4$ (so every adjacent angular gap is strictly less than $\pi$), test directions $d$ perpendicular to each ray and to the nonzero exact rational L1-normalized bisector of each adjacent pair. This generates every possible sign partition in exact arithmetic (at most $4D \le 4n$ assignments, hence $\le 49 \cdot 4n = O(n)$ subproblems).
- **$r = 3$:** If $D = 0$, $\mathcal{A}(\omega) = \{1, 2, 3\}$ for all $\omega$. If $D \ge 1$, for any non-degenerate triangle $P = \mathrm{conv}(y_1, y_2, y_3)$ in counterclockwise order with strictly distinct outward edge normals $\nu_0, \nu_1, \nu_2 \in S^1$, identify the circle $S^1$ with $2D$ cyclic slots $\{0, 1, \dots, 2D-1\}$, where even slot $2d$ is ray $R_d$ and odd slot $2d + 1$ is the open counterclockwise arc strictly between $R_d$ and $R_{d+1 \bmod D}$. After a cyclic relabeling of $\{1, 2, 3\}$, the slot indices $(b_0, b_1, b_2)$ of $(\nu_0, \nu_1, \nu_2)$ satisfy $0 \le b_0 \le b_1 \le b_2 \le 2D - 1$ with no two breakpoints sharing an even slot (since $\nu_0, \nu_1, \nu_2$ are distinct!). For each such triple $(b_0, b_1, b_2)$, define $\mathcal{A}(\omega) = \{1, 2, 3\}$ for $\omega \in \Omega_0$, and for $\omega \in R_d$ (slot $s = 2d$):
  $$\mathcal{A}(\omega) := \begin{cases} \{1, 2\} & \text{if } s = b_0, \\ \{2, 3\} & \text{if } s = b_1, \\ \{3, 1\} & \text{if } s = b_2, \\ \{2\} & \text{if } b_0 < s < b_1, \\ \{3\} & \text{if } b_1 < s < b_2, \\ \{1\} & \text{otherwise.} \end{cases}$$
  Since an open arc strictly between two breakpoints in the same odd slot contains no rays, this covers every possible normal fan of a non-degenerate triangle $P \subseteq T$, including triangles with empty interior arcs ($I_m = \emptyset$). There are at most $\binom{2D + 2}{3} = O(n^3)$ triples and $7^3 = 343$ support triples $\mathbf{S}$, giving $O(n^3)$ subproblems.

**Algorithm output:** Solve LP1 and (when LP1 is feasible) LP2 for every enumerated $(\mathcal{A}, \mathbf{S})$, and return the maximum optimal value of LP2 over all feasible pairs (together with the corresponding $(q, x)$ cleaned by dropping any $q_m = 0$ and merging identical $x_m$).

*Proof of correctness and polynomial runtime.*
- **Soundness:** Suppose LP1 returns a feasible $(q_1, \dots, q_r)$ and LP2 returns an optimal $(x_1^*, \dots, x_r^*)$.
  1. For each $m$, $x_m^* \in \Delta(S_m) \implies \mathrm{supp}(x_m^*) \subseteq S_m \implies q_m \in C_{S_m} \subseteq C_{\mathrm{supp}(x_m^*)}$ by (1).
  2. By (IC-eq) and (IC-ineq), every $\omega$ with $q_m(\omega) > 0$ has $m \in \mathcal{A}(\omega)$ and therefore $u_S(\omega)^\top x_m^* = u_S(\omega)^\top x_{m_0(\omega)}^* = \max_{m'} u_S(\omega)^\top x_{m'}^*$.
  3. Moreover, the exact expected payoff of $(q, x^*)$ equals the LP2 objective $\Phi(x^*)$:
     $$\sum_{m=1}^r \sum_{\omega \in \Omega} q_m(\omega)\, u_S(\omega)^\top x_m^* = \sum_{\omega \in \Omega} \left(\sum_{m \in \mathcal{A}(\omega)} q_m(\omega)\right) u_S(\omega)^\top x_{m_0(\omega)}^* = \sum_{\omega \in \Omega} \mu(\omega)\, u_S(\omega)^\top x_{m_0(\omega)}^* = \Phi(x^*),$$
     because $q_m(\omega) = 0$ for $m \notin \mathcal{A}(\omega)$ and $u_S(\omega)^\top x_m^* = u_S(\omega)^\top x_{m_0(\omega)}^*$ for every $m \in \mathcal{A}(\omega)$ by (IC-eq).
  4. Dropping any message with $q_m = 0$ only relaxes sender IC and leaves the payoff unchanged; merging identical $x_m^*$ preserves receiver obedience and sender IC (Lemma 1). Thus every feasible pair yields a valid cheap-talk equilibrium with exact payoff $\Phi(x^*) \le V^*_{\mathrm{CT}}$.
- **Completeness:** By Theorem 1, some exact equilibrium $\{(q_m^*, x_m^*)\}_{m=1}^{r^*}$ with $r^* \in \{1, 2, 3\}$ extreme-point lotteries attains $V^*_{\mathrm{CT}}$. For $r^* \in \{1, 2, 3\}$, because every nonzero $c_\omega \in \mathbb{R}^2 \setminus \{0\}$ maximizes over a 2D convex polygon at either a single vertex or a single edge (never three distinct vertices), its exact maximizer set $\arg\max_m u_S(\omega)^\top x_m^*$ coincides with $\mathcal{A}(\omega)$ for some enumerated assignment $\mathcal{A}$ (after cyclic relabeling when $r^* = 3$), and with $\mathbf{S} = (\mathrm{supp}(x_1^*), \dots, \mathrm{supp}(x_{r^*}^*))$. Clearly $(q_1^*, \dots, q_{r^*}^*)$ is feasible for LP1 and $(x_1^*, \dots, x_{r^*}^*)$ is feasible for LP2 with $\Phi(x^*) = V^*_{\mathrm{CT}}$. Hence the algorithm outputs $V^*_{\mathrm{CT}}$ exactly.
- **Deterministic polynomial time:** Ray grouping and exact cyclic sorting take $O(n \log n)$ rational operations. There are at most $7 + 196n + 343 \binom{2n+2}{3} = O(n^3)$ subproblems. Each LP1 has at most $3n$ variables and $n + 6$ constraints with rational entries directly from $(\mu, u_R)$ (bit-length $O(L)$); each LP2 has at most $9$ variables and $2n + 9$ constraints with rational coefficients of bit-length $\mathrm{poly}(n, L)$. Solving each rational LP via Khachiyan's ellipsoid method (or interior-point with exact rational rounding) runs in deterministic $\mathrm{poly}(n, L)$ time and returns an exact rational optimal value and basic solution. Total runtime is deterministic $\mathrm{poly}(n, L)$. $\square$

---

### 4.4. Proof of Theorem 3, Proposition 4, and Corollary 5 ($\mathrm{NP}$-Hardness and Message Lower Bound for $k \ge 4$)

Let $(a_1, \dots, a_m; T)$ be an instance of `Subset Sum` with $m \ge 3$, $a_i \in \mathbb{Z}_{\ge 1}$, $A := \sum_{i=1}^m a_i$, and $0 < T < A$ (note that instances with $m \le 2$ or $T \notin \{1, \dots, A-1\}$ are trivial and decidable in $O(1)$ time). Define the integers
$$N := 4 m^2, \qquad M := 101(A + T) + 1, \qquad Z := m + T + A.$$

#### Construction of the $4$-Action Game $G(a_1, \dots, a_m; T)$

Set $A_{\mathrm{act}} = \{1, 2, 3, 4\}$ and $\Omega := \{\gamma_1, \dots, \gamma_m, \rho_0, \beta_1, \dots, \beta_m\}$ ($n = 2m + 1$ states). Define the $m$ rational points $v_1, \dots, v_m$ on the interior of the 2D face $F_2 := \{x \in \Delta_3 : x_2 = 0\} = \Delta(\{1, 3, 4\})$:
$$v_i := \left(\frac{i}{N},\; 0,\; \frac{i^2}{N},\; 1 - \frac{i + i^2}{N}\right) \qquad (i = 1, \dots, m).$$
Since $1 \le i \le m$, we have $v_{i, 1} = \frac{i}{4m^2} > 0$, $v_{i, 3} = \frac{i^2}{4m^2} > 0$, and $v_{i, 1} + v_{i, 3} = \frac{i + i^2}{4m^2} \le \frac{m + m^2}{4m^2} \le \frac{1}{2} < 1$, so $v_{i, 4} \ge \frac{1}{2} > 0$; thus every $v_i \in \mathrm{relint}(F_2)$ has exact support $\{1, 3, 4\}$. Let $D := \mathrm{conv}(v_1, \dots, v_m) \subset \mathrm{relint}(F_2)$, let $e_2 := (0, 1, 0, 0)$, and define the 3D pyramid
$$B := \mathrm{conv}(e_2, v_1, \dots, v_m) \subset \Delta_3.$$

Assign strictly positive rational prior probabilities $\mu(\omega) := w_\omega / Z$ and exact integer utility rows $u_S(\omega), u_R(\omega) \in \mathbb{Z}^4$ as follows:

| State $\omega$ | Weight $w_\omega$ | Sender utility $u_S(\omega, 1..4)$ | Receiver utility $u_R(\omega, 1..4)$ |
| :--- | :---: | :--- | :--- |
| $\gamma_k$ ($1 \le k \le m-1$) | $1$ | $\bigl(2((2k+1)N - k(k+1)),\; 0,\; 2(-N - k(k+1)),\; 2(-k(k+1))\bigr)$ | $(0,\; M,\; 0,\; 0)$ |
| $\gamma_m$ | $1$ | $\bigl(2(-(m+1)N + m),\; 0,\; 2(N + m),\; 2m\bigr)$ | $(0,\; M,\; 0,\; 0)$ |
| $\rho_0$ | $T$ | $(2,\; 0,\; 2,\; 2)$ | $(1,\; -100,\; 0,\; 0)$ |
| $\beta_i$ ($1 \le i \le m$) | $a_i$ | $\bigl(2(2i N - i^2),\; -1,\; 2(-N - i^2),\; 2(-i^2)\bigr)$ | $(0,\; -100,\; 1,\; 1)$ |

*(Uniform-prior variant: setting $\tilde{\mu}(\omega) := \frac{1}{2m+1}$ and scaling both utility rows by $w_\omega$, i.e., $\tilde{u}_S(\omega) := w_\omega u_S(\omega)$ and $\tilde{u}_R(\omega) := w_\omega u_R(\omega)$, keeps every utility an exact integer, leaves both sender IC and receiver obedience invariant, and scales every equilibrium's expected sender payoff by the positive constant $\frac{Z}{2m+1}$.)*

Clearly $n = 2m + 1$ and every integer in $(\mu, u_S, u_R)$ has bit-length $O(\log m + \log A)$, so the instance is constructed in deterministic polynomial time. Set the decision threshold
$$\tau := \frac{3T - A}{Z} \qquad \left(\text{resp. } \tau_{\mathrm{unif}} := \frac{3T - A}{2m+1}\right).$$

#### Exact Algebraic Evaluations on $B$

For any $y = (y_1, 0, y_3, y_4) \in F_2$ (so $y_1 + y_3 + y_4 = 1$), writing $X := N y_1$ and $Y := N y_3$, direct substitution yields:
- $u_S(\gamma_k)^\top y = 2\bigl((2k+1)X - Y - k(k+1)\bigr)$ for $1 \le k \le m - 1$, and $u_S(\gamma_k)^\top e_2 = 0$;
- $u_S(\gamma_m)^\top y = 2\bigl(Y - (m+1)X + m\bigr)$, and $u_S(\gamma_m)^\top e_2 = 0$;
- $u_S(\rho_0)^\top x = 2(1 - x_2)$ for every $x \in \Delta_3$;
- $u_S(\beta_i)^\top y = 2(2 i X - Y - i^2)$ and $u_S(\beta_i)^\top e_2 = -1$. In particular, at $y = v_j$ (where $X = j, Y = j^2$):
  $$u_S(\gamma_k)^\top v_j = -2(j - k)(j - k - 1) \le 0 \;\; (1 \le k \le m - 1), \qquad u_S(\gamma_m)^\top v_j = 2(j - 1)(j - m) \le 0,$$
  $$u_S(\beta_i)^\top v_j = -2(j - i)^2 \le 0 \qquad (\text{with equality } 0 \text{ iff } j = i). \tag{5}$$

#### Proof of Completeness (YES Instance $\implies V^*_{\mathrm{CT}} \ge \tau$)

Suppose there exists $S^* \subseteq \{1, \dots, m\}$ with $\sum_{i \in S^*} a_i = T$ (note $S^* \neq \emptyset$ since $T > 0$). Define a $(|S^*| + 1)$-message equilibrium with lotteries $x_0 = e_2$ and $x_i = v_i$ ($i \in S^*$) and unnormalized posteriors:
- $q_0$ receives $100\%$ of every guard $\gamma_1, \dots, \gamma_m$ (total weight $m$) and $100\%$ of every inactive item $\beta_i$ ($i \notin S^*$, total weight $A - T$);
- for each $i \in S^*$, $q_i$ receives $100\%$ of $\beta_i$ (weight $a_i$) and fraction $\frac{a_i}{T}$ of $\rho_0$ (weight $a_i$).

Check all equilibrium conditions:
1. *Mass conservation:* $\sum_{i \in S^*} \frac{a_i}{T} = \frac{T}{T} = 1$, so all state masses sum to $\mu$.
2. *Receiver optimality:*
   - At $x_0 = e_2$ (support $\{2\}$): $Z\, q_0^\top u_R = (0,\; m M - 100(A - T),\; A - T,\; A - T)$. Since $m \ge 3$ and $M = 101(A + T) + 1$, $m M - 100(A - T) > A - T > 0$, so $q_0 \in C_{\{2\}}$.
   - At $x_i = v_i$ ($i \in S^*$, support $\{1, 3, 4\}$): $Z\, q_i^\top u_R = a_i(1, -100, 0, 0) + a_i(0, -100, 1, 1) = a_i(1, -200, 1, 1) \in C_{\{1, 3, 4\}}$.
3. *Sender IC:*
   - Each $\gamma_k$: $u_S(\gamma_k)^\top e_2 = 0 \ge u_S(\gamma_k)^\top v_j$ for all $j \in S^*$ by (5).
   - $\rho_0$: $u_S(\rho_0)^\top v_i = 2 > 0 = u_S(\rho_0)^\top e_2$ for all $i \in S^*$, so $\rho_0$ is indifferent among all $v_i$ ($i \in S^*$).
   - Each $\beta_i$ with $i \in S^*$: $u_S(\beta_i)^\top v_i = 0 > -1 = u_S(\beta_i)^\top e_2$, and $u_S(\beta_i)^\top v_j = -2(j - i)^2 \le -2 < 0$ for all $j \neq i$.
   - Each $\beta_i$ with $i \notin S^*$: $u_S(\beta_i)^\top e_2 = -1 > -2 \ge -2(j - i)^2 = u_S(\beta_i)^\top v_j$ for all $j \in S^*$.
4. *Exact payoff:*
   $$V = \frac{1}{Z}\left(\sum_{k=1}^m 1 \cdot 0 + T \cdot 2 + \sum_{i \in S^*} a_i \cdot 0 + \sum_{i \notin S^*} a_i \cdot (-1)\right) = \frac{2T - (A - T)}{Z} = \frac{3T - A}{Z} = \tau.$$

#### Proof of Soundness (Upper Bound on *Every* Equilibrium)

Let $(M, \sigma, \rho, \beta)$ be **any** cheap-talk equilibrium of $G(a_1, \dots, a_m; T)$; by Lemma 1, restrict without loss of generality to on-path messages $\{(q_m, x_m)\}_{m \in M}$. Let $M_{\neq 2} := \{m \in M : x_m \neq e_2\}$.

- **Claim 1 (Guard pinning to $e_2$).** *For every $k \in \{1, \dots, m\}$, there exists $m_k \in M$ with $q_{m_k}(\gamma_k) > 0$ and $x_{m_k} = e_2$ (in particular, $e_2 \in \{x_m : m \in M\}$).*
  *Proof.* Suppose for contradiction that $q_m(\gamma_k) = 0$ for every $m$ with $x_m = e_2$; then $\sum_{m \in M_{\neq 2}} q_m(\gamma_k) = \mu(\gamma_k) = \frac{1}{Z}$. For every $m \in M_{\neq 2}$, there exists some $a_m \in \{1, 3, 4\} \cap \mathrm{supp}(x_m)$, so receiver optimality gives $q_m^\top (u_R(\cdot, a_m) - u_R(\cdot, 2)) \ge 0$. For every $a \in \{1, 3, 4\}$:
  $$u_R(\gamma_j, a) - u_R(\gamma_j, 2) = -M \;\; (\forall j), \qquad u_R(\rho_0, a) - u_R(\rho_0, 2) \le 101, \qquad u_R(\beta_i, a) - u_R(\beta_i, 2) \le 101.$$
  Summing over all $m \in M_{\neq 2}$ yields
  $$0 \le \sum_{m \in M_{\neq 2}} q_m^\top \bigl(u_R(\cdot, a_m) - u_R(\cdot, 2)\bigr) \le -M \sum_{m \in M_{\neq 2}} q_m(\gamma_k) + 101 \cdot \frac{T + A}{Z} = \frac{101(A + T) - M}{Z} = -\frac{1}{Z} < 0,$$
  a contradiction. $\square$

- **Claim 2 (Exact guard-polytope containment).** *Every equilibrium lottery satisfies $x_m \in B = \mathrm{conv}(e_2, v_1, \dots, v_m)$.*
  *Proof.* By Claim 1 and sender IC for each guard $\gamma_k$, every $x_m$ satisfies $u_S(\gamma_k)^\top x_m \le u_S(\gamma_k)^\top e_2 = 0$ for all $k \in \{1, \dots, m\}$. If $x_{m, 2} = 1$, then $x_m = e_2 \in B$. Otherwise $s := 1 - x_{m, 2} > 0$; set $y := \frac{1}{s}(x_{m, 1}, 0, x_{m, 3}, x_{m, 4}) \in F_2$. Because $u_S(\gamma_k, 2) = 0$, we have $u_S(\gamma_k)^\top y = \frac{1}{s} u_S(\gamma_k)^\top x_m \le 0$ for all $k = 1, \dots, m$. Writing $X := N y_1$ and $Y := N y_3$, these $m$ inequalities read
  $$L(X) := \max_{1 \le k \le m-1} \bigl((2k+1)X - k(k+1)\bigr) \le Y \le (m+1)X - m.$$
  Notice that $L(X)$ is the piecewise-linear convex lower envelope interpolating the parabola $(k, k^2)$ at $k = 1, \dots, m$, with slope $3$ for $X \le 2$ and slope $2m - 1$ for $X \ge m - 1$. Because $m \ge 3$, we have $3 < m + 1 < 2m - 1$: the upper chord $Y = (m+1)X - m$ meets $Y = 3X - 2$ at $(X, Y) = (1, 1)$ and meets $Y = (2m-1)X - m(m-1)$ at $(X, Y) = (m, m^2)$, and lies strictly below $L(X)$ for $X < 1$ and $X > m$. Hence $\{(X, Y) : L(X) \le Y \le (m+1)X - m\} = \mathrm{conv}\{(1, 1), (2, 4), \dots, (m, m^2)\}$, which implies $y \in \mathrm{conv}(v_1, \dots, v_m) = D$, and thus $x_m = x_{m, 2} e_2 + (1 - x_{m, 2}) y \in B$. $\square$

- **Claim 3 (Universal obedience equality off $e_2$).** *For every $m \in M_{\neq 2}$, we have $\{1, 3, 4\} \subseteq \mathrm{supp}(x_m)$ and therefore $q_m^\top (u_R(\cdot, 3) - u_R(\cdot, 1)) = 0$.*
  *Proof.* By Claim 2, $x_m = x_{m, 2} e_2 + (1 - x_{m, 2}) y$ with $1 - x_{m, 2} > 0$ and $y \in D$. Since every $v_j$ has $v_{j, 1}, v_{j, 3}, v_{j, 4} > 0$, every convex combination $y \in D$ satisfies $y_1, y_3, y_4 > 0$, hence $x_{m, 1}, x_{m, 3}, x_{m, 4} > 0$. By receiver optimality at message $m$, both actions $1$ and $3$ maximize $q_m^\top u_R(\cdot, a)$, so $q_m^\top (u_R(\cdot, 3) - u_R(\cdot, 1)) = 0$. $\square$

- **Claim 4 (Integrality and exact payoff gap).** *Let $B_i := \max_{m \in M} u_S(\beta_i)^\top x_m$ and define the active item set $S := \{i \in \{1, \dots, m\} : B_i > -1\}$. Then $\sum_{i \in S} a_i \le T$, and the equilibrium payoff satisfies*
  $$V \le \frac{2T - A + \sum_{i \in S} a_i}{Z} = \tau - \frac{T - \sum_{i \in S} a_i}{Z}.$$
  *Proof.* By Claims 1 and 2, for every $m \in M$ (writing $x_m = x_{m,2} e_2 + (1 - x_{m,2}) y$ with $y \in D$):
  - $\max_{m'} u_S(\gamma_k)^\top x_{m'} = 0$ for all $k$;
  - $u_S(\rho_0)^\top x_m = 2(1 - x_{m, 2}) \le 2$;
  - by (5), $u_S(\beta_i)^\top y \le 0$ for all $y \in D$, so $u_S(\beta_i)^\top x_m = -x_{m,2} + (1 - x_{m,2}) u_S(\beta_i)^\top y \le 0$, while $e_2 \in \{x_m\}$ gives $B_i \ge -1$.

  For every $i \in S$, we have $B_i > -1 = u_S(\beta_i)^\top e_2$, so by sender IC, $q_m(\beta_i) = 0$ whenever $x_m = e_2$, i.e., $\sum_{m \in M_{\neq 2}} q_m(\beta_i) = \mu(\beta_i) = \frac{a_i}{Z}$. Now inspect the column difference $u_R(\omega, 3) - u_R(\omega, 1)$ across all states:
  $$u_R(\gamma_k, 3) - u_R(\gamma_k, 1) = 0, \qquad u_R(\beta_i, 3) - u_R(\beta_i, 1) = +1, \qquad u_R(\rho_0, 3) - u_R(\rho_0, 1) = -1.$$
  Summing Claim 3 over all $m \in M_{\neq 2}$ gives
  $$0 = \sum_{m \in M_{\neq 2}} q_m^\top \bigl(u_R(\cdot, 3) - u_R(\cdot, 1)\bigr) = \sum_{i=1}^m \sum_{m \in M_{\neq 2}} q_m(\beta_i) - \sum_{m \in M_{\neq 2}} q_m(\rho_0) \ge \sum_{i \in S} \frac{a_i}{Z} - \frac{T}{Z},$$
  hence $\sum_{i \in S} a_i \le T$. Finally, bounding each state's equilibrium payoff yields
  $$V = \frac{T}{Z} \max_{m \in M} u_S(\rho_0)^\top x_m + \sum_{i \notin S} \frac{a_i}{Z}(-1) + \sum_{i \in S} \frac{a_i}{Z} B_i \le \frac{2T - (A - \sum_{i \in S} a_i)}{Z} = \tau - \frac{T - \sum_{i \in S} a_i}{Z}. \quad \square$$

If $(a_1, \dots, a_m; T)$ is a **NO** instance of `Subset Sum`, then since $\sum_{i \in S} a_i \in \mathbb{Z}$ and $\sum_{i \in S} a_i \le T$, we have $\sum_{i \in S} a_i \le T - 1$ for *every* equilibrium, hence $V^*_{\mathrm{CT}} \le \tau - \frac{1}{Z}$. Together with completeness ($V^*_{\mathrm{CT}} = \tau$ on YES instances), this proves Theorem 3. $\square$

*Proof of Proposition 4 ($\Omega(n)$ message lower bound at $k = 4$).*
Set $a_1 = \dots = a_m = 1$ and $T = m$ ($A = m$, $n = 2m + 1$, $Z = 3m$). Every claim of Theorem 3 holds verbatim with $S^* = \{1, \dots, m\}$, so $V^*_{\mathrm{CT}} = \frac{2m}{3m} = \frac{2}{3}$, attained by the $(m+1)$-message equilibrium $\{e_2, v_1, \dots, v_m\}$. Now let $(M, \sigma, \rho, \beta)$ be *any* on-path equilibrium attaining $V = \frac{2}{3}$. By Claims 1 and 2, $e_2 \in \{x_m\}$ and $x_m \in B$ for all $m \in M$, so $\max_m u_S(\gamma_k)^\top x_m = 0$, $\max_m u_S(\rho_0)^\top x_m \le 2$, and $B_i = \max_m u_S(\beta_i)^\top x_m \le 0$ for every $i = 1, \dots, m$. Attaining $V = \frac{2m}{Z}$ therefore forces $B_i = 0$ for **every** $i \in \{1, \dots, m\}$. By (5), for any $x = x_2 e_2 + (1 - x_2)\sum_{j=1}^m \lambda_j v_j \in B$,
$$u_S(\beta_i)^\top x = -x_2 - 2(1 - x_2)\sum_{j \neq i} \lambda_j (j - i)^2 \le 0,$$
with equality **if and only if** $x_2 = 0$ and $\lambda_i = 1$, i.e., $x = v_i$. Thus $\{e_2, v_1, \dots, v_m\} \subseteq \{x_m : m \in M\}$, proving $|M| \ge m + 1 = \frac{n + 1}{2}$. $\square$

*Proof of Corollary 5 ($\mathrm{NP}$-hardness for all constant $k \ge 4$).*
Given any $k \ge 5$, take the $4$-action instance $G$ of Theorem 3 (weighted or uniform prior) and append $k - 4$ actions $a \in \{5, \dots, k\}$ with $u_R(\omega, a) := \min_{\omega', a' \le 4} u_R(\omega', a') - 1$ and $u_S(\omega, a) := \min_{\omega', a' \le 4} u_S(\omega', a') - 1$ for all $\omega \in \Omega$. Because every added action $a \ge 5$ is strictly dominated for the receiver by action $2$ in every state $\omega \in \Omega$, no belief $\beta \in \Delta(\Omega)$ can ever place $a \ge 5$ in the receiver's best-response set. Hence $\rho(a \mid m) = 0$ for all $m \in M$ and all $a \ge 5$ in every cheap-talk equilibrium, so the set of cheap-talk equilibria and the optimal value $V^*_{\mathrm{CT}}$ are identical to those of the $4$-action game $G$. $\square$

---

## 5. Exact Computational Verification Receipts

All theorems, algorithms, bounds, and examples were independently verified in exact rational arithmetic (`fractions.Fraction`) by verify.py (deterministic execution, exit code `0`, runtime ~56 s):

- **Suite 1 (Theorem 1 — exact support-function LP reduction):** Across 26 exact rational convex polygons $P \subset \Delta_2$ with $r \ge 5$ vertices (mixing interior, edge, and corner vertices), solved the exact rational LP $\mathcal{H}$ with exact primal-dual zero-duality-gap certificates; every basic optimal polygon satisfied $r^* \le 3$, exact support containment $\mathrm{supp}(z_j) \subseteq \bigcap_{m \in B_j} S_m$, exact normal-cone sender IC, and $F(h^*) \ge F(h^{(0)})$.
- **Suite 2 (Theorem 2 — exact $k = 3$ polynomial-time algorithm):**
  - *Suite 2A (4-state tightness example):* Exact rational certification confirmed $V^*_{\mathrm{babble}} = \frac{5}{2}$, $V^*_{\mathrm{pure}} = 5$, $V^*_{|M| \le 2} = 5$, and $V^*_{|M| = 3} = V^*_{\mathrm{CT}} = \frac{55}{6}$.
  - *Suite 2B (degenerate $\Omega_0 \neq \emptyset$ + collinear rays):* Certified exact equilibrium with $V^*_{\mathrm{CT}} = 4$ and $|M| = 3$.
  - *Suite 2C (stress test):* 6 random exact rational $k = 3$ games certified by `verify_equilibrium_exact` and tested against 1,500 random 5-message equilibria with $0$ violations.
- **Suite 3 (Theorem 3 — exact $k = 4$ `Subset Sum` reduction):** Verified 5 YES instances (up to $m = 6$ and binary weights $[101, 203, 407, 811, 1621]$, $T = 1115$) and 4 NO instances under **both** weighted and uniform priors with exact integer utilities; verified exact vertex-enumeration identity $\{x \in \Delta_3 : u_S(\gamma_k)^\top x \le 0\} = \mathrm{conv}(e_2, v_1, \dots, v_m)$ in `Fraction` arithmetic, exact equilibrium attainment $V = \tau$ on all YES instances, and exact upper bound $\le \tau - \mathrm{gap}$ on all NO instances.
- **Suite 4 (Proposition 4 & Corollary 5):** Verified exact $(n+1)/2$-message optimal equilibria and strict unique maximizers for $m \in \{3, 5, 10, 15\}$, and exact strictly-dominated action padding for $k \in \{5, 6, 7\}$.

---

## 6. Open Follow-Up Questions

While `specs/327.md` is completely resolved across every constant $k \ge 3$ under standard binary encoding of $(\mu, u_S, u_R)$, two refined follow-up questions remain open beyond the scope of the specification:

1. **Strong $\mathrm{NP}$-hardness vs. pseudo-polynomial time for $k = 4$:** Theorem 3 reduces from `Subset Sum` (weakly $\mathrm{NP}$-complete under binary encoding). It remains open whether sender-optimal cheap talk with $k = 4$ (or some fixed constant $k \ge 4$) is **strongly $\mathrm{NP}$-hard** (i.e., $\mathrm{NP}$-hard even when all rational utilities and prior probabilities are encoded in unary / polynomially bounded integers), or whether $k = 4$ admits a pseudo-polynomial-time algorithm or FPTAS.
2. **Tighter polynomial exponent for $k = 3$:** Theorem 2 gives a deterministic polynomial-time algorithm solving $O(n^3)$ LPs. Exploiting incremental 2D ray-sweep updates of the receiver-obedience projections $\Psi_R(q_m) \in \mathbb{R}^2$ may substantially reduce the polynomial exponent below $O(n^3)$ LP solves.
