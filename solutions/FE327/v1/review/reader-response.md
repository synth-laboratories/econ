# FE-327 Comprehension Test Response

---

## 1. Model, Equivalence with Lean Formulation, Complexity Dichotomy, and Lemma 1

### 1.1 The FE-327 Cheap-Talk Model

Fix a constant integer $k \ge 3$. An instance of the finite single-sender, single-receiver cheap-talk problem is a tuple $(\Omega, A, \mu, u_S, u_R)$ where:
- $\Omega = \{1, \dots, n\}$ is a finite state space;
- $A = \{1, \dots, k\}$ is a finite receiver action set of fixed constant size $k \ge 3$;
- $\mu \in \Delta(\Omega) \cap \mathbb{Q}_{>0}^n$ is an explicit rational full-support prior ($\mu(\omega) > 0$ for all $\omega \in \Omega$, $\sum_{\omega=1}^n \mu(\omega) = 1$);
- $u_S, u_R : \Omega \times A \to \mathbb{Q}$ are binary-encoded rational utility tables for the sender and receiver, with total binary encoding bit-length $L$.

A **cheap-talk equilibrium** is a tuple $(M, \sigma, \rho, \beta)$ consisting of a finite message space $M$, a sender strategy $\sigma : \Omega \to \Delta(M)$, a receiver strategy $\rho : M \to \Delta(A)$, and receiver posteriors $\beta : M \to \Delta(\Omega)$ obeying Bayes' rule on every on-path message $m \in M_+ := \bigl\{m \in M : P(m) := \sum_{\omega \in \Omega} \mu(\omega)\sigma(m \mid \omega) > 0\bigr\}$, i.e., $\beta(\omega \mid m) = \mu(\omega)\sigma(m \mid \omega)/P(m)$ for all $m \in M_+$, such that:
1. *(Receiver optimality)* For every $m \in M$ and every $a \in \operatorname{supp}(\rho(\cdot \mid m))$,
   $$a \in \arg\max_{a' \in A} \sum_{\omega \in \Omega} \beta(\omega \mid m)\, u_R(\omega, a').$$
2. *(Sender IC)* For every $\omega \in \Omega$ and every $m \in \operatorname{supp}(\sigma(\cdot \mid \omega))$,
   $$m \in \arg\max_{m' \in M} \sum_{a \in A} \rho(a \mid m')\, u_S(\omega, a).$$

The **sender-optimal cheap-talk value** is
$$V^*_{\mathrm{CT}}(\Omega, A, \mu, u_S, u_R) := \sup_{(M, \sigma, \rho, \beta)} \sum_{\omega \in \Omega} \sum_{m \in M} \sum_{a \in A} \mu(\omega)\sigma(m \mid \omega)\rho(a \mid m)\, u_S(\omega, a).$$
The computational problem is to compute $V^*_{\mathrm{CT}}$ (equivalently, to decide $V^*_{\mathrm{CT}} \ge \tau$ for $\tau \in \mathbb{Q}$) in deterministic $\operatorname{poly}(n, L)$ time, or prove $\mathrm{NP}$-hardness.

### 1.2 Exact-Payoff Equivalence with the Lean Unnormalized-Obedience Formulation

In `Solution.lean`, a finite cheap-talk game is represented by `CheapTalkGame n k`, consisting of $\mu : \mathrm{Fin}\,n \to \mathbb{R}$ ($\mu_\omega \ge 0$, $\sum_\omega \mu_\omega = 1$) and $u_S, u_R : \mathrm{Fin}\,n \to \mathrm{Fin}\,k \to \mathbb{R}$. A finite-message equilibrium `IsCheapTalkEq G σ x` over $\mathrm{Fin}\,M$ consists of stochastic maps $\sigma : \mathrm{Fin}\,n \to \Delta(\mathrm{Fin}\,M)$ and $x : \mathrm{Fin}\,M \to \Delta(\mathrm{Fin}\,k)$ obeying:
- *(Sender IC)* $\sigma(\omega, m) > 0 \implies \sum_a u_S(\omega, a)\, x(m', a) \le \sum_a u_S(\omega, a)\, x(m, a)$ for all $m' \in \mathrm{Fin}\,M$;
- *(Unnormalized Receiver Obedience)* $x(m, a) > 0 \implies \sum_\omega \mu(\omega)\sigma(\omega, m)\, u_R(\omega, a') \le \sum_\omega \mu(\omega)\sigma(\omega, m)\, u_R(\omega, a)$ for all $a' \in \mathrm{Fin}\,k$;

with objective $\operatorname{senderPayoff}(G, \sigma, x) := \sum_{\omega, m} \mu(\omega)\sigma(\omega, m)\sum_a u_S(\omega, a)\, x(m, a)$.

**Equivalence proof:**
- *(Explicit-posterior $\implies$ `IsCheapTalkEq`)* Given $(M, \sigma, \rho, \beta)$, set $x(m, a) := \rho(a \mid m)$. Sender IC and the sender payoff formula are identical. For receiver obedience, multiply explicit receiver optimality $\sum_\omega \beta(\omega \mid m)\, u_R(\omega, a') \le \sum_\omega \beta(\omega \mid m)\, u_R(\omega, a)$ (for $a \in \operatorname{supp}(x(m))$) by $P(m) = \sum_\omega \mu(\omega)\sigma(m \mid \omega) \ge 0$. For $m \in M_+$, Bayes' rule gives $P(m)\beta(\omega \mid m) = \mu(\omega)\sigma(m \mid \omega)$, recovering unnormalized obedience. For $m \notin M_+$, $P(m) = 0$ implies $\mu(\omega)\sigma(m \mid \omega) = 0$ for all $\omega$, so unnormalized obedience holds trivially ($0 \le 0$).
- *(`IsCheapTalkEq` $\implies$ explicit-posterior on any full-support game $\mu(\omega) > 0$ with $M \ge 1$)* Since $\sum_{m} P(m) = \sum_\omega \mu(\omega)\sum_m \sigma(\omega, m) = \sum_\omega \mu(\omega) = 1 > 0$, there exists at least one on-path message $m_0 \in M_+$. For every on-path $m \in M_+$, set $\rho(\cdot \mid m) := x(m)$ and $\beta(\omega \mid m) := \mu(\omega)\sigma(\omega, m)/P(m) \in \Delta(\Omega)$; dividing unnormalized obedience by $P(m) > 0$ yields explicit receiver optimality and Bayes' rule holds by construction. For every off-path message $m \notin M_+$ (where $P(m) = 0$, hence $\sigma(\omega, m) = 0$ for all $\omega$ because $\mu(\omega) > 0$), overwrite $x''(m) := x(m_0)$ and $\beta(m) := \beta(m_0)$. This leaves $\sigma$, every on-path lottery, the active-lottery cardinality, and `senderPayoff` completely unchanged; enforces receiver optimality under $\beta(m) \in \Delta(\Omega)$ at every $m \in M$ (including off-path messages); and only shrinks the set of sender deviations $\{x''(m')\} \subseteq \{x(m')\}$ while retaining all on-path lotteries, so Sender IC continues to hold for every $\omega \in \Omega$.

### 1.3 Complete Complexity and Message-Complexity Dichotomy

FE-327 resolves the open problem of Babichenko, Talgam-Cohen, Xu, and Zabarnyi (ACM EC 2024) across every fixed $k \ge 3$, establishing a sharp phase transition between $k = 3$ and $k = 4$:

| Receiver actions $k = \|A\|$ | Optimal message complexity $\|M\|$ | Complexity of computing $V^*_{\mathrm{CT}}$ | Reference / Theorem |
| :---: | :---: | :---: | :--- |
| $k = 1$ | $1$ | $O(n)$ (trivial) | Folklore |
| $k = 2$ | $\le 2$ | $\mathrm{P}$ (linear time) | Babichenko et al. (EC 2024) |
| **$k = 3$** | **$\le 3$ (tight; Theorem 1)** | **$\mathrm{P}$ ($O(n^3)$ LPs; Theorem 2)** | **FE-327 (Theorems 1–2)** |
| **$k = 4$** | **$\ge (n+1)/2$ (Proposition 4)** | **$\mathrm{NP}$-hard (Theorem 3)** | **FE-327 (Theorem 3, Prop. 4)** |
| **$k \ge 5$** | **$\ge (n+1)/2$** | **$\mathrm{NP}$-hard (Corollary 5)** | **FE-327 (Corollary 5)** |

### 1.4 Receiver-Obedience Cones and Proof of Lemma 1

For every nonempty subset $S \subseteq A$, define the closed convex polyhedral **receiver-obedience cone**:
$$C_S := \left\{ q \in \mathbb{R}_{\ge 0}^n : \sum_{\omega \in \Omega} q(\omega)\bigl(u_R(\omega, a) - u_R(\omega, a')\bigr) \ge 0 \;\;\forall a \in S,\; \forall a' \in A \right\}. \tag{1}$$
Because $C_S$ is a finite intersection of homogeneous closed half-spaces and $\mathbb{R}_{\ge 0}^n$, it is closed and closed under nonnegative linear combinations (in particular, $q_1, q_2 \in C_S \implies q_1 + q_2 \in C_S$). Moreover, $C_S$ satisfies **cone monotonicity**:
$$\emptyset \neq S' \subseteq S \subseteq A \implies C_S \subseteq C_{S'},$$
because every constraint indexed by $a \in S'$ is already enforced among the constraints indexed by $a \in S$.

**Lemma 1 (On-Path Extreme-Point Reduction).** *Any cheap-talk equilibrium $(M, \sigma, \rho, \beta)$ with payoff $V$ reduces to an unnormalized-posterior equilibrium $\{(q_m, x_m)\}_{m=1}^r$ ($q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$, distinct $x_m \in \Delta(A)$) satisfying:*
1. *$\sum_{m=1}^r q_m = \mu$;*
2. *$q_m \in C_{\operatorname{supp}(x_m)}$ for all $m$;*
3. *$q_m(\omega) > 0 \implies u_S(\omega)^\top x_m = \max_{m'} u_S(\omega)^\top x_{m'}$;*
4. *$\{x_1, \dots, x_r\} = V(P)$ for $P := \operatorname{conv}\{x_1, \dots, x_r\}$;*
5. *exact payoff $\sum_{m=1}^r \sum_{\omega \in \Omega} q_m(\omega)\, u_S(\omega)^\top x_m = V$.*

*Conversely, any $\{(q_m, x_m)\}_{m=1}^r$ with $q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ satisfying (1)–(3) defines a valid cheap-talk equilibrium via $\sigma(m \mid \omega) = q_m(\omega)/\mu(\omega)$, $\rho(\cdot \mid m) = x_m$, and $\beta(\omega \mid m) = q_m(\omega)/\sum_{\omega'} q_m(\omega')$.*

**Proof.**
1. *Deleting off-path messages:* Restrict $M$ to $M_+ = \{m \in M : P(m) > 0\}$. For any $m \notin M_+$, $P(m) = \sum_\omega \mu(\omega)\sigma(m \mid \omega) = 0$ and $\mu(\omega) > 0$ imply $\sigma(m \mid \omega) = 0$ for every $\omega \in \Omega$. Thus $\sigma(\cdot \mid \omega)$ remains a valid distribution on $M_+$, Bayes' rule and receiver optimality hold on $M_+$, the sender payoff $V$ is unchanged, and deleting $M \setminus M_+$ only shrinks sender deviation options, preserving IC. Set $q_m(\omega) := \mu(\omega)\sigma(m \mid \omega)$ and $x_m := \rho(\cdot \mid m)$ for $m \in M_+$. Then $q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ (as $\sum_\omega q_m(\omega) = P(m) > 0$), and conditions (1), (2), (3), and (5) hold.
2. *Merging duplicate lotteries:* If two distinct messages $m_1 \neq m_2$ share the same lottery $x_{m_1} = x_{m_2} = x$, merge them into a single message with mass vector $q := q_{m_1} + q_{m_2} \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ and lottery $x$. Because $C_{\operatorname{supp}(x)}$ is a convex cone, $q_{m_1}, q_{m_2} \in C_{\operatorname{supp}(x)} \implies q \in C_{\operatorname{supp}(x)}$. Mass conservation (1), the available lottery set $\{x_m\}$ (hence IC (3)), and the exact payoff (5) are preserved. Iterating produces distinct lotteries $\{x_1, \dots, x_r\}$.
3. *Collapsing non-extreme points:* Let $P := \operatorname{conv}\{x_1, \dots, x_r\}$ and let $V(P) \subseteq \{x_1, \dots, x_r\}$ be its set of extreme points. Suppose some $x_{m_0} \notin V(P)$. By Minkowski/Carathéodory representation of a polytope as the convex hull of its extreme points, write $x_{m_0} = \sum_{x \in V(P)} \lambda_x x$ with $\lambda_x \ge 0$ and $\sum_{x \in V(P)} \lambda_x = 1$. Pick any $x^* \in V(P)$ with $\lambda_{x^*} > 0$; since lotteries are distinct, $x^* = x_{m^*}$ for a unique $m^* \neq m_0$.
   - *Support inclusion and receiver obedience:* For any $a \in \operatorname{supp}(x^*)$, we have $x^*_a > 0$, and because every term $\lambda_x x_a \ge 0$,
     $$x_{m_0, a} = \sum_{x \in V(P)} \lambda_x x_a \ge \lambda_{x^*} x^*_a > 0,$$
     so $a \in \operatorname{supp}(x_{m_0})$. Thus $\operatorname{supp}(x^*) \subseteq \operatorname{supp}(x_{m_0})$. By cone monotonicity (1), $q_{m_0} \in C_{\operatorname{supp}(x_{m_0})} \subseteq C_{\operatorname{supp}(x^*)}$. Since $q_{m^*} \in C_{\operatorname{supp}(x^*)}$ and $C_{\operatorname{supp}(x^*)}$ is convex, $q_{m^*} + q_{m_0} \in C_{\operatorname{supp}(x^*)}$.
   - *Sender IC and exact payoff:* For every $\omega \in \Omega$ with $q_{m_0}(\omega) > 0$, original IC implies that $x_{m_0}$ attains $v(\omega) := \max_{x \in P} u_S(\omega)^\top x = \max_{m'} u_S(\omega)^\top x_{m'}$. Substituting the convex combination gives
     $$v(\omega) = u_S(\omega)^\top x_{m_0} = \sum_{x \in V(P)} \lambda_x \bigl(u_S(\omega)^\top x\bigr) \le \sum_{x \in V(P)} \lambda_x v(\omega) = v(\omega).$$
     Since $u_S(\omega)^\top x \le v(\omega)$ for every $x \in V(P)$ and $\lambda_{x^*} > 0$, equality forces $u_S(\omega)^\top x^* = v(\omega) = u_S(\omega)^\top x_{m_0}$.
   - Merging $q_{m_0}$ into $q_{m^*}$ ($q_{m^*} \leftarrow q_{m^*} + q_{m_0}$) and deleting $m_0$ leaves $V(P)$—and hence $P = \operatorname{conv}(V(P))$—unchanged, preserves $\sum_m q_m = \mu$, preserves $q_m \in C_{\operatorname{supp}(x_m)}$, preserves IC (as $x^*$ achieves $v(\omega)$ for all $\omega$ with $q_{m_0}(\omega) > 0$ and deleting $m_0$ does not alter $\max_{x \in P} u_S(\omega)^\top x$), and preserves the exact payoff because $q_{m_0}(\omega) u_S(\omega)^\top x_{m_0} = q_{m_0}(\omega) u_S(\omega)^\top x^*$. Iterating until no non-extreme points remain yields (1)–(5).
4. *Converse:* Given $\{(q_m, x_m)\}_{m=1}^r$ with $q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ satisfying (1)–(3), define $\sigma(m \mid \omega) := q_m(\omega)/\mu(\omega)$ (well-defined because $\mu(\omega) > 0$, nonnegative, and $\sum_m \sigma(m \mid \omega) = 1$ by (1)), $\rho(\cdot \mid m) := x_m$, and $\beta(\omega \mid m) := q_m(\omega)/\sum_{\omega'} q_m(\omega')$ (well-defined since $q_m \neq 0$, lies in $\Delta(\Omega)$, and obeys Bayes' rule because $\mu(\omega)\sigma(m \mid \omega) = q_m(\omega)$). Dividing (2) by $\sum_{\omega'} q_m(\omega') > 0$ gives receiver optimality, (3) gives sender IC, and the equilibrium payoff is $\sum_{m, \omega} q_m(\omega) u_S(\omega)^\top x_m$. $\blacksquare$

---

## 2. Theorem 1: 3-Message Optimality, Attainment, and Tightness for $k = 3$

### 2.1 Geometric Setup and Support-Function Polytope $\mathcal{H}$

Identify $\Delta(\{1, 2, 3\})$ affinely with the 2D triangle $T := \{(y_1, y_2) \in \mathbb{R}^2 : y_1 \ge 0,\; y_2 \ge 0,\; y_1 + y_2 \le 1\}$ via $x(y) := (y_1, y_2, 1 - y_1 - y_2)$. For each $\omega \in \Omega$, the sender payoff is affine in $y$:
$$u_S(\omega)^\top x(y) = u_S(\omega, 1) y_1 + u_S(\omega, 2) y_2 + u_S(\omega, 3)(1 - y_1 - y_2) = d_\omega + c_\omega^\top y,$$
where $d_\omega := u_S(\omega, 3)$ and $c_\omega := \bigl(u_S(\omega, 1) - u_S(\omega, 3),\; u_S(\omega, 2) - u_S(\omega, 3)\bigr) \in \mathbb{Q}^2$.

Suppose $\{(q_m, y_m)\}_{m=1}^r$ is an extreme-point equilibrium (by Lemma 1) with $r \ge 4$ distinct vertices ordered strictly counterclockwise around $P := \operatorname{conv}(y_1, \dots, y_r) \subseteq T$ (indices taken modulo $r$), and let $S_m := \operatorname{supp}(x(y_m)) \subseteq \{1, 2, 3\}$. For each edge $e \in \{1, \dots, r\}$ from $y_e$ to $y_{e+1}$, define:
- the unit tangent vector $v_e := (y_{e+1} - y_e)/\|y_{e+1} - y_e\|_2 \in S^1$;
- the unit outward normal $u_e := (v_{e, 2}, -v_{e, 1}) \in S^1$ (so $v_e = (-u_{e, 2}, u_{e, 1})$).

Strict convexity and counterclockwise ordering ensure that $u_1, \dots, u_r$ are pairwise distinct in counterclockwise order on $S^1$ with consecutive determinants strictly positive:
$$\det[u_{m-1}; u_m] := u_{m-1, 1} u_{m, 2} - u_{m-1, 2} u_{m, 1} > 0 \qquad (\forall m).$$

For any $h \in \mathbb{R}^r$, define the fixed-normal half-space intersection $P(h) := \{y \in \mathbb{R}^2 : u_e^\top y \le h_e \;\forall e\}$, the unique linear vertex map $y_m(h) \in \mathbb{R}^2$ solving the invertible $2 \times 2$ linear system
$$u_{m-1}^\top y_m(h) = h_{m-1}, \qquad u_m^\top y_m(h) = h_m, \tag{2}$$
and the linear signed edge lengths $\ell_e(h) := v_e^\top(y_{e+1}(h) - y_e(h))$. The original polygon $P = P(h^{(0)})$ corresponds to $h^{(0)}_e := u_e^\top y_e$, with $\ell_e(h^{(0)}) = \|y_{e+1} - y_e\|_2 > 0$.

Define the **support-function polytope**:
$$\mathcal{H} := \bigl\{ h \in \mathbb{R}^r : \ell_e(h) \ge 0 \;\forall e,\;\; x(y_m(h)) \in \Delta(S_m) \;\forall m \bigr\}.$$
The condition $x(y_m(h)) \in \Delta(S_m)$ consists purely of linear constraints: $x_a(y_m(h)) \ge 0$ for $a \in S_m$ and $x_a(y_m(h)) = 0$ for $a \in \{1, 2, 3\} \setminus S_m$ (the components automatically sum to $1$). Since $h^{(0)} \in \mathcal{H}$, $\mathcal{H}$ is nonempty; it is closed as a finite intersection of closed half-spaces and hyperplanes; and it is bounded because $x(y_e(h)) \in \Delta(S_e) \implies y_e(h) \in T \implies \|y_e(h)\|_2 \le y_{e, 1}(h) + y_{e, 2}(h) \le 1 \implies |h_e| = |u_e^\top y_e(h)| \le \|u_e\|_2 \|y_e(h)\|_2 \le 1$. Thus $\mathcal{H}$ is a nonempty compact polytope.

### 2.2 Proof of Lemma 2 (Fixed-Normal Feasibility and Normal-Cone Preservation)

**Lemma 2.** *If $\ell_e(h) \ge 0$ for all $e \in \{1, \dots, r\}$, then:*
1. *$y_m(h) \in P(h)$ for all $m$, and $P(h) = \operatorname{conv}\{y_1(h), \dots, y_r(h)\}$;*
2. *for every $m$ and every $c \in N_P(y_m) := \mathbb{R}_{\ge 0} u_{m-1} + \mathbb{R}_{\ge 0} u_m$, $y_m(h) \in \arg\max_{y \in P(h)} c^\top y$.*

**Proof.**
By (2), both $y_e(h)$ and $y_{e+1}(h)$ satisfy $u_e^\top y = h_e$, so $u_e^\top(y_{e+1}(h) - y_e(h)) = 0$. Since $\{v_e, u_e\}$ is an orthonormal basis of $\mathbb{R}^2$,
$$y_{e+1}(h) - y_e(h) = \ell_e(h)\, v_e \qquad (\forall e).$$
Fix an arbitrary edge $e' \in \{1, \dots, r\}$. Partition $\{1, \dots, r\} \setminus \{e'\}$ into:
- $J_+ := \{j : \det[u_{e'}; u_j] > 0\}$ (a contiguous cyclic block immediately following $e'$),
- $J_- := \{j : \det[u_{e'}; u_j] < 0\}$ (a contiguous cyclic block immediately preceding $e'$),
- and at most one antipodal index $j_{\mathrm{opp}}$ with $u_{j_{\mathrm{opp}}} = -u_{e'}$ (where $\det[u_{e'}; u_j] = 0$).

Using $v_j = (-u_{j, 2}, u_{j, 1})$, compute the inner product:
$$u_{e'}^\top v_j = -u_{e', 1} u_{j, 2} + u_{e', 2} u_{j, 1} = -\det[u_{e'}; u_j].$$
- Starting from $u_{e'}^\top y_{e'+1}(h) = h_{e'}$ and stepping forward through $j \in J_+$, each step satisfies
  $$u_{e'}^\top\bigl(y_{j+1}(h) - y_j(h)\bigr) = \ell_j(h)\, u_{e'}^\top v_j = -\ell_j(h)\det[u_{e'}; u_j] \le 0,$$
  so inductively $u_{e'}^\top y_{j+1}(h) \le h_{e'}$ for all $j \in J_+$.
- Starting from $u_{e'}^\top y_{e'}(h) = h_{e'}$ and stepping backward through $j \in J_-$, each step satisfies
  $$u_{e'}^\top\bigl(y_j(h) - y_{j+1}(h)\bigr) = -\ell_j(h)\, u_{e'}^\top v_j = \ell_j(h)\det[u_{e'}; u_j] \le 0,$$
  so inductively $u_{e'}^\top y_j(h) \le h_{e'}$ for all $j \in J_-$.

The forward chain covers $y_{e'+1}(h)$ through the endpoint after the last edge of $J_+$ (which is $y_{j_{\mathrm{opp}}}(h)$ if $j_{\mathrm{opp}}$ exists), and the backward chain covers $y_{e'}(h)$ through the start point of the first edge of $J_-$ (which is $y_{j_{\mathrm{opp}}+1}(h)$ if $j_{\mathrm{opp}}$ exists). Thus all $r$ vertices satisfy $u_{e'}^\top y_m(h) \le h_{e'}$. Since $e'$ was arbitrary, $y_m(h) \in P(h)$ for all $m$, hence $\operatorname{conv}\{y_1(h), \dots, y_r(h)\} \subseteq P(h)$.

For (2), take any $c = \alpha u_{m-1} + \beta u_m \in N_P(y_m)$ with $\alpha, \beta \ge 0$. For every $y \in P(h)$, $u_{m-1}^\top y \le h_{m-1}$ and $u_m^\top y \le h_m$, whence
$$c^\top y = \alpha (u_{m-1}^\top y) + \beta (u_m^\top y) \le \alpha h_{m-1} + \beta h_m = \alpha (u_{m-1}^\top y_m(h)) + \beta (u_m^\top y_m(h)) = c^\top y_m(h).$$
Since $y_m(h) \in P(h)$, this proves $y_m(h) \in \arg\max_{y \in P(h)} c^\top y$.

Finally, because $P = P(h^{(0)})$ is compact and nonempty, $0 \in \operatorname{int}(\operatorname{conv}\{u_1, \dots, u_r\})$, so $P(h)$ is compact and $\bigcup_{m=1}^r N_P(y_m) = \mathbb{R}^2$. Therefore, for every $c \in \mathbb{R}^2$, picking $m$ with $c \in N_P(y_m)$ gives $\max_{y \in P(h)} c^\top y = c^\top y_m(h) \le \max_{y \in \operatorname{conv}\{y_1(h), \dots, y_r(h)\}} c^\top y$, which by the supporting hyperplane theorem implies $P(h) = \operatorname{conv}\{y_1(h), \dots, y_r(h)\}$. $\blacksquare$

### 2.3 Proof of Lemma 3 (Rank-3 Boundary Constraint Bound)

Maximize the affine payoff functional $F(h) := \sum_{m, \omega} q_m(\omega)(d_\omega + c_\omega^\top y_m(h))$ over the nonempty compact polytope $\mathcal{H}$. Its maximum is attained at an **extreme point** $h^* \in \mathcal{H}$, satisfying $F(h^*) \ge F(h^{(0)}) = V$.

**Lemma 3.** *At every extreme point $h^*$ of $\mathcal{H}$, $P^* := P(h^*)$ has at most $3$ distinct vertices.*

**Proof.**
Let $E^* := \{e \in \{1, \dots, r\} : \ell_e(h^*) > 0\}$ and $r^* := |E^*|$. By telescoping,
$$\sum_{e \in E^*} \ell_e(h^*)\, v_e = \sum_{e=1}^r \bigl(y_{e+1}(h^*) - y_e(h^*)\bigr) = 0.$$
Because each $v_e$ is a unit vector and $\ell_e(h^*) > 0$ on $E^*$, we cannot have $r^* = 1$. If $r^* \in \{0, 2, 3\}$, contracting all zero-length edges ($e \notin E^* \implies y_{e+1}(h^*) = y_e(h^*)$) leaves $v^* \in \{1, 2, 3\}$ distinct vertices in $P^* = \operatorname{conv}\{y_m(h^*)\}$.

Assume for contradiction that $r^* \ge 4$. Because $\sum_{e \in E^*} \ell_e(h^*) v_e = 0$ with $\ell_e(h^*) > 0$ and $r^* \ge 4$ distinct unit vectors, $\{v_e : e \in E^*\}$ cannot lie in any closed half-plane (any $w \neq 0$ with $w^\top v_e \ge 0$ for all $e \in E^*$ would force $w^\top v_e = 0$ for all $e \in E^*$, admitting at most two unit vectors $\pm w^\perp$, contradicting $r^* \ge 4$). Hence consecutive counterclockwise angular gaps in $\{v_e : e \in E^*\}$—and equivalently $\{u_e : e \in E^*\}$—lie strictly in $(0, \pi)$. Thus $P^*$ is a non-degenerate convex $r^*$-gon with $r^*$ distinct extreme points $z_1, \dots, z_{r^*}$, corresponding to contiguous cyclic blocks $B_1, \dots, B_{r^*}$ of contracted edges ($y_m(h^*) = z_j$ for all $m \in B_j$), where block $B_j$ is incident to consecutive surviving edges $e_-(j), e_+(j) \in E^*$ satisfying $\det[u_{e_-(j)}; u_{e_+(j)}] > 0$.

For any $\delta \in \mathbb{R}^{E^*}$, define $z_j(\delta) \in \mathbb{R}^2$ (affine in $\delta$) as the unique solution to
$$u_{e_-(j)}^\top z_j(\delta) = h^*_{e_-(j)} + \delta_{e_-(j)}, \qquad u_{e_+(j)}^\top z_j(\delta) = h^*_{e_+(j)} + \delta_{e_+(j)},$$
and define $h(\delta) \in \mathbb{R}^r$ by setting $h_e(\delta) := h^*_e + \delta_e$ for $e \in E^*$, and $h_e(\delta) := u_e^\top z_j(\delta)$ for every contracted edge $e \notin E^*$ between $e_-(j)$ and $e_+(j)$. Then $h(\delta)$ is affine in $\delta$, $h(0) = h^*$, and $\delta \neq 0 \implies h(\delta) \neq h^*$ (directly on coordinates $e \in E^*$). For every $m \in B_j$, both adjacent edges $m-1, m$ satisfy $u_{m-1}^\top z_j(\delta) = h_{m-1}(\delta)$ and $u_m^\top z_j(\delta) = h_m(\delta)$, so uniqueness in (2) forces $y_m(h(\delta)) = z_j(\delta)$ for all $m \in B_j$. Consequently, $\ell_e(h(\delta)) \equiv 0$ for all $e \notin E^*$, and by continuity $\ell_e(h(\pm\varepsilon\delta)) > 0$ for all $e \in E^*$ whenever $\varepsilon > 0$ is sufficiently small.

Let $S_j^* := \operatorname{supp}(x(z_j))$. Since $h^* \in \mathcal{H}$, $x(z_j) = x(y_m(h^*)) \in \Delta(S_m)$ for all $m \in B_j$, so $S_j^* \subseteq \bigcap_{m \in B_j} S_m$. By continuity on $S_j^*$ (where $x_a(z_j) > 0$), $h(\pm\varepsilon\delta) \in \mathcal{H}$ for small $\varepsilon > 0$ whenever $\delta$ solves the homogeneous linear boundary-preservation system
$$x_a(z_j(\delta)) - x_a(z_j) = 0 \qquad \forall j \in \{1, \dots, r^*\},\;\; \forall a \in \{1, 2, 3\} \setminus S_j^*. \tag{3}$$
For each of the three **1D boundary edges** $E_a := \{y \in T : x_a(y) = 0\}$ ($a \in \{1, 2, 3\}$), let $J_a := \{j \in \{1, \dots, r^*\} : x_a(z_j) = 0\}$. Because $P^* \subseteq T$ and $z_1, \dots, z_{r^*}$ are strict extreme points of $P^*$, the exposed face $P^* \cap E_a$ lies on a 1D line and falls into exactly one of three cases:
1. $P^* \cap E_a = \emptyset$ ($|J_a| = 0$): contributes $0$ equations (rank $0$).
2. $P^* \cap E_a = \{z_j\}$ is a single vertex ($|J_a| = 1$): contributes $1$ linear equation (rank $\le 1$).
3. $P^* \cap E_a$ is a single surviving edge $e^* = e_+(j) = e_-(j+1) \in E^*$ ($|J_a| = 2$): because $P^* \subseteq \{x_a(y) \ge 0\}$ and edge $e^*$ lies on $\{x_a(y) = 0\}$, the outward unit normal $u_{e^*}$ of $P^*$ at $e^*$ is a positive multiple of the outward normal $-\nabla x_a$, so $x_a(y) = -\lambda_a(u_{e^*}^\top y - h^*_{e^*})$ for some $\lambda_a > 0$. Since $u_{e^*}^\top z_j(\delta) = u_{e^*}^\top z_{j+1}(\delta) = h^*_{e^*} + \delta_{e^*}$, **both** equations $x_a(z_j(\delta)) - x_a(z_j) = 0$ and $x_a(z_{j+1}(\delta)) - x_a(z_{j+1}) = 0$ collapse to the **single** equation $\delta_{e^*} = 0$ (rank $1$).

No third extreme point of $P^*$ can lie on the 1D line $E_a$. Summing over $a \in \{1, 2, 3\}$, the linear system (3) has total rank at most $1 + 1 + 1 = 3 < r^* = \dim(\mathbb{R}^{E^*})$. Hence there exists a nonzero $\delta \in \mathbb{R}^{E^*}$ solving (3). For sufficiently small $\varepsilon > 0$, both $h(+\varepsilon\delta)$ and $h(-\varepsilon\delta)$ lie in $\mathcal{H}$, and $h^* = \frac{1}{2} h(+\varepsilon\delta) + \frac{1}{2} h(-\varepsilon\delta)$ with $h(+\varepsilon\delta) \neq h(-\varepsilon\delta)$, contradicting extremality of $h^*$. $\blacksquare$

### 2.4 Survival of Receiver Obedience, IC, and Compactness Attainment of $V^*_{\mathrm{CT}}$

- *Block merging and obedience:* Merge each contracted block $B_j$ ($j = 1, \dots, v^* \le 3$) into $Q_j := \sum_{m \in B_j} q_m$ at lottery $x(z_j)$. Because $h^* \in \mathcal{H}$, $x(z_j) = x(y_m(h^*)) \in \Delta(S_m)$ for every $m \in B_j$, so $\operatorname{supp}(x(z_j)) \subseteq \bigcap_{m \in B_j} S_m$. By cone monotonicity (1), for each $m \in B_j$, $q_m \in C_{S_m} \subseteq C_{\operatorname{supp}(x(z_j))}$, and convexity of $C_{\operatorname{supp}(x(z_j))}$ gives $Q_j = \sum_{m \in B_j} q_m \in C_{\operatorname{supp}(x(z_j))}$.
- *Sender IC and payoff:* If $Q_j(\omega) > 0$, then $q_m(\omega) > 0$ for some $m \in B_j$. Original IC on $P$ implies $c_\omega \in N_P(y_m)$, so Lemma 2(2) ensures $z_j = y_m(h^*) \in \arg\max_{y \in P^*} c_\omega^\top y$, preserving IC at $z_j$ with total payoff $F(h^*) \ge V$. (This establishes `FE327.three_message_reduction_k3`.)
- *Exact attainment of $V^*_{\mathrm{CT}}$:* Take a maximizing sequence of $\le 3$-message equilibria with payoffs $V^{(t)} \to V^*_{\mathrm{CT}}$, padded to $3$ messages by appending $q_m^{(t)} = 0$ and $x_m^{(t)} = x_1^{(t)}$ (which preserves unnormalized obedience, IC, and payoff). Since there are only $7^3 = 343$ nonempty support triples $(S_1, S_2, S_3)$, pass to a subsequence with constant supports $(S_1, S_2, S_3)$ satisfying $q_m^{(t)} \in C_{S_m}$ and $x_m^{(t)} \in \Delta(S_m)$. Because $\bigl\{(q_1, q_2, q_3) \in (\mathbb{R}_{\ge 0}^n)^3 : \sum_{m=1}^3 q_m = \mu\bigr\} \times \Delta_2^3$ is compact, extract a convergent subsequence $(q^{(t)}, x^{(t)}) \to (q^*, x^*)$. Closedness of $C_{S_m}$ and $\Delta(S_m)$ gives $q_m^* \in C_{S_m}$ and $\operatorname{supp}(x_m^*) \subseteq S_m$, whence $q_m^* \in C_{\operatorname{supp}(x_m^*)}$ by (1). Continuity preserves $\sum_{m=1}^3 q_m^* = \mu$, sender IC (if $q_m^*(\omega) > 0$, then $q_m^{(t)}(\omega) > 0$ for all sufficiently large $t$, so IC holds along the tail and passes to the limit), and exact payoff $V^*_{\mathrm{CT}}$. Applying Lemma 1 deletes any zero-mass or duplicate messages, producing an exact extreme-point equilibrium with $|M^*| \le 3$ attaining $V^*_{\mathrm{CT}}$.

### 2.5 Tightness Witness (`FE327.tightness_k3_four_states`)

Take $\Omega = \{1, 2, 3, 4\}$, uniform prior $\mu = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$, and integer payoff tables:
$$u_S = \begin{pmatrix} 10 & 0 & 0 \\ 0 & 10 & 12 \\ 0 & 0 & 10 \\ 0 & 0 & 10 \end{pmatrix}, \qquad u_R = \begin{pmatrix} 10 & 0 & 0 \\ 0 & 10 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}.$$

1. **Babbling ($|M| = 1$):** $\mu^\top u_R = \frac{1}{4}(11, 10, 1)$, so $a_1$ is uniquely optimal for the receiver, giving $V^*_{\mathrm{babble}} = \frac{1}{4}(10 + 0 + 0 + 0) = \frac{5}{2}$.
2. **Pure equilibria and $|M| \le 2$:**
   - *Achieving $5$:* Using $2$ pure messages $\{a_1, a_2\}$, send state $1 \to a_1$ and states $2, 3, 4 \to a_2$. Then $q_1^\top u_R = \frac{1}{4}(10, 0, 0) \in C_{\{1\}}$ and $q_2^\top u_R = \frac{1}{4}(1, 10, 1) \in C_{\{2\}}$; Sender IC holds (state $1$ gets $10 \ge 0$, state $2$ gets $10 \ge 0$, states $3, 4$ get $0 \ge 0$); payoff is $\frac{1}{4}(10 + 10 + 0 + 0) = 5$.
   - *Upper bound $V^*_{\mathrm{pure}} \le 5$:* In any pure equilibrium, if $e_3$ were offered on path, state $2$ strictly prefers $a_3$ ($12 > 10 > 0$) and thus sends $a_3$ with probability $1$, violating receiver obedience $10\sigma(2, m_3) \le \sigma(4, m_3) \le 1$. Hence $a_3$ is never played, capping $V^*_{\mathrm{pure}} \le \frac{1}{4}(10 + 10) = 5$.
   - *Upper bound $V^*_{|M| \le 2} \le 5$:* Take any $2$-message equilibrium with messages $(m_0, m_1)$. Suppose for contradiction that $a_3$ is played with positive probability, WLOG $x_{m_1, 3} > 0$. Unnormalized receiver obedience for $a_3$ against $a_1$ and $a_2$ at $m_1$ (multiplied by $4$) requires
     $$10\sigma(1, m_1) + \sigma(3, m_1) \le \sigma(4, m_1), \qquad 10\sigma(2, m_1) \le \sigma(4, m_1).$$
     We cannot also have $x_{m_0, 3} > 0$: summing $10\sigma(1, m) + \sigma(3, m) \le \sigma(4, m)$ over $m \in \{m_0, m_1\}$ would yield $11 \le 1$, impossible. Thus $x_{m_0, 3} = 0$ and $x_{m_0, 1} + x_{m_0, 2} = 1$. Since $\sigma(4, m_1) \le 1$, the inequalities above give $\sigma(1, m_1) \le \frac{1}{10}$ and $\sigma(2, m_1) \le \frac{1}{10}$, forcing $\sigma(1, m_0) \ge \frac{9}{10} > 0$ and $\sigma(2, m_0) \ge \frac{9}{10} > 0$. Sender IC at $m_0$ for states $1$ and $2$ yields $10 x_{m_0, 1} \ge 10 x_{m_1, 1}$ and $10 x_{m_0, 2} \ge 10 x_{m_1, 2} + 12 x_{m_1, 3}$. Adding these inequalities gives
     $$10 = 10(x_{m_0, 1} + x_{m_0, 2}) \ge 10(x_{m_1, 1} + x_{m_1, 2}) + 12 x_{m_1, 3} = 10 + 2 x_{m_1, 3} > 10,$$
     a contradiction. Therefore $x_{m, 3} = 0$ for all $m$, so states $3, 4$ get $0$ and states $1, 2$ get at most $10$, yielding $V^*_{\mathrm{pure}} = V^*_{|M| \le 2} = 5$.
3. **3-message optimum ($V^*_{|M|=3} = V^*_{\mathrm{CT}} = \frac{55}{6}$):**
   - *Attainment:* Set $x_1 = (1, 0, 0)$, $x_2 = (0, 1, 0)$, $x_3 = (\frac{1}{6}, 0, \frac{5}{6})$, with $q_1 = (\frac{1}{4}, 0, 0, 0)$, $q_2 = (0, \frac{1}{4}, 0, 0)$, $q_3 = (0, 0, \frac{1}{4}, \frac{1}{4})$. Receiver obedience holds: $q_1^\top u_R = (\frac{10}{4}, 0, 0) \in C_{\{1\}}$, $q_2^\top u_R = (0, \frac{10}{4}, 0) \in C_{\{2\}}$, $q_3^\top u_R = (\frac{1}{4}, 0, \frac{1}{4}) \in C_{\{1, 3\}}$. Sender IC holds: state $1$ gets $(10, 0, \frac{5}{3})$ (max at $x_1$); state $2$ gets $(0, 10, 10)$ (max at $x_2$, indifferent with $x_3$); states $3, 4$ get $(0, 0, \frac{25}{3})$ (max at $x_3$). Payoff: $V = \frac{1}{4}\bigl(10 + 10 + \frac{25}{3} + \frac{25}{3}\bigr) = \frac{55}{6}$.
   - *Global optimality:* In any equilibrium, if state $2$'s equilibrium payoff satisfied $v_2 > 10$, every message $m$ with $\sigma(2, m) > 0$ would require $x_{m, 3} > 0$, so summing $10\sigma(2, m) \le \sigma(4, m)$ over all such $m$ would yield $10 \le 1$, contradiction. Thus $v_2 \le 10$, which by state-$2$ IC forces $12 x_{m, 3} \le u_S(2)^\top x_m \le 10 \implies x_{m, 3} \le \frac{5}{6}$ on every message $m$. Hence states $1, 2$ earn at most $10$ and states $3, 4$ earn at most $\frac{25}{3}$, giving $V^*_{\mathrm{CT}} = \frac{55}{6}$.

---

## 3. Theorem 2: Deterministic $\operatorname{poly}(n, L)$ Algorithm for $k = 3$

### 3.1 Algebraic Ray Partition and Cyclic Sorting

Partition $\Omega = \Omega_0 \sqcup \Omega_+$, where $\Omega_0 := \{\omega \in \Omega : c_\omega = (0, 0)\}$ (states whose sender payoff $d_\omega$ is constant over $\Delta_2$) and $\Omega_+ := \{\omega \in \Omega : c_\omega \neq (0, 0)\}$. Group $\Omega_+$ by positive ray equivalence: $\omega \sim \omega' \iff \exists \lambda > 0,\; c_\omega = \lambda c_{\omega'}$ (tested algebraically by $c_{\omega, 1} c_{\omega', 2} - c_{\omega, 2} c_{\omega', 1} = 0$ and $c_\omega^\top c_{\omega'} > 0$). This yields $D \le n$ distinct positive rays $R_0, \dots, R_{D-1}$.

Sort $R_0, \dots, R_{D-1}$ strictly counterclockwise using purely exact rational comparisons (zero trigonometry): define the upper-half-plane predicate
$$\mathrm{upper}(u) \iff (u_2 > 0) \lor (u_2 = 0 \land u_1 > 0),$$
and order $u \prec v$ iff either $\mathrm{upper}(u) \land \neg\mathrm{upper}(v)$, or $\bigl(\mathrm{upper}(u) \leftrightarrow \mathrm{upper}(v)\bigr) \land (u_1 v_2 - u_2 v_1 > 0)$. Sorting takes $O(n \log n)$ exact rational arithmetic operations.

### 3.2 Completely Decoupled Rational Linear Programs `LP1` and `LP2`

For $r \in \{1, 2, 3\}$ (or uniformly $r = 3$ with zero-mass padding, matching `FE327.lp_decoupling_iff_k3`), an allowed-message assignment $\mathcal{A} : \Omega \to 2^{\{1, \dots, r\}} \setminus \{\emptyset\}$, and an ordered nonempty support tuple $\mathbf{S} = (S_1, \dots, S_r) \in \bigl(2^{\{1,2,3\}} \setminus \{\emptyset\}\bigr)^r$, define two **completely decoupled rational LPs** (with zero bilinear products between $q$ and $x$):

1. **`LP1(G, A, S)` (feasibility LP in $q \ge 0$, $\le 3n$ variables, $\le n + 6$ constraints, bit-length $O(L)$):**
   $$\sum_{m=1}^r q_m(\omega) = \mu(\omega) \;\;(\forall \omega \in \Omega), \qquad q_m(\omega) = 0 \;\;(\forall m \notin \mathcal{A}(\omega)), \qquad q_m \in C_{S_m} \;\;(\forall m \in \{1, \dots, r\}).$$
   (For each message $m$, fixing $a_m \in S_m$, the cone membership $q_m \in C_{S_m}$ is enforced by $2$ linear constraints comparing $a_m$ against the other two actions—equalities for $a' \in S_m \setminus \{a_m\}$ and $\ge$ inequalities for $a' \notin S_m$—giving at most $6$ obedience constraints plus $n$ mass-conservation equalities.)

2. **`LP2(G, A, S)` (optimization LP in $x$, $\le 9$ variables, $\le 2n + 9$ constraints, bit-length $O(L)$):** Fix a representative $m_0(\omega) \in \mathcal{A}(\omega)$ for each $\omega \in \Omega$ and maximize the linear objective
   $$\Phi(x) := \sum_{\omega \in \Omega} \mu(\omega)\, u_S(\omega)^\top x_{m_0(\omega)}$$
   over $x_m \in \Delta(S_m)$ ($\sum_{a=1}^3 x_{m, a} = 1$, $x_{m, a} \ge 0$ for $a \in S_m$, $x_{m, a} = 0$ for $a \notin S_m$) subject to:
   $$u_S(\omega)^\top x_m = u_S(\omega)^\top x_{m_0(\omega)} \qquad \bigl(\forall \omega \in \Omega,\; \forall m \in \mathcal{A}(\omega)\bigr), \tag{IC-eq}$$
   $$u_S(\omega)^\top x_{m'} \le u_S(\omega)^\top x_{m_0(\omega)} \qquad \bigl(\forall \omega \in \Omega,\; \forall m' \notin \mathcal{A}(\omega)\bigr). \tag{IC-ineq}$$

### 3.3 Exact Cyclic-Slot Enumeration of $\mathcal{A}$

- **Case $D = 0$ ($\Omega = \Omega_0$):** Enumerate the constant assignments $\mathcal{A}(\omega) \equiv \{1\}$ ($r=1$), $\{1, 2\}$ ($r=2$), and $\{1, 2, 3\}$ ($r=3$).
- **Case $D \ge 1$:** Map the circle $S^1$ to $2D$ cyclic slots $\{0, 1, \dots, 2D - 1\}$, where even slot $2d$ represents ray $R_d$ ($0 \le d \le D - 1$) and odd slot $2d + 1$ represents the open counterclockwise arc between $R_d$ and $R_{(d+1) \bmod D}$. On $\Omega_0$, always set $\mathcal{A}(\omega) := \{1, \dots, r\}$. For $\omega \in R_d$, let $s = 2d$:
  - **$r = 1$ ($P_1$):** Set $\mathcal{A}(\omega) = \{1\}$.
  - **$r = 2$ ($P_2$):** Either:
    - *Cyclic-slot enumeration (as in `Solution.lean`):* Enumerate all ordered pairs $0 \le b_0 \le b_1 < 2D$ (representing the two boundary rays orthogonal to $y_2 - y_1$), setting $\mathcal{A}(\omega) = \{1, 2\}$ if $s \in \{b_0, b_1\}$, $\{2\}$ if $b_0 < s < b_1$, and $\{1\}$ otherwise. (Coincident odd slots $b_0 = b_1$ capture the case where all rays lie strictly on one side.)
    - *Direction-sweep enumeration:* Sweep over the $m_u \le 2D$ deduplicated rays $\{\pm c_d\}$, testing normals to each ray and $L_1$ bisectors between adjacent rays when $m_u \ge 4$; in the **collinear/antipodal case $m_u = 2$** ($\{\pm c_d\} = \{e_0, -e_0\}$), the $L_1$ bisector $e_0 + (-e_0) = (0, 0)$ vanishes identically, so one **explicitly includes** $d \in \{\pm e_0, (-e_{0, 2}, e_{0, 1})\}$ to capture both strict orientations and the orthogonal tie direction.
  - **$r = 3$ ($P_3$):** Enumerate all ordered triples $0 \le b_0 \le b_1 \le b_2 < 2D$ (representing cyclically relabeled outward triangle normals $\nu_0, \nu_1, \nu_2$), setting:
    $$\mathcal{A}(\omega) := \begin{cases} \{1, 2\} & s = b_0, \\ \{2, 3\} & s = b_1, \\ \{3, 1\} & s = b_2, \\ \{2\} & b_0 < s < b_1, \\ \{3\} & b_1 < s < b_2, \\ \{1\} & \text{otherwise } (s < b_0 \text{ or } s > b_2). \end{cases}$$
    Coincident odd slots ($b_0 = b_1$ or $b_1 = b_2$ odd) capture empty interior normal cones (when two outward normals lie in the same open arc between consecutive rays $R_d, R_{d+1}$).

For every enumerated $(\mathcal{A}, \mathbf{S})$, test feasibility of `LP1(G, A, S)`; when feasible, solve `LP2(G, A, S)` and return the maximum of $\Phi(x^*)$ across all feasible pairs.

### 3.4 Soundness, Completeness, Subproblem Count, and Runtime

- **Soundness:** Suppose $q$ is feasible for `LP1(G, A, S)` and $x^*$ is feasible for `LP2(G, A, S)`. Then:
  1. $x^*_m \in \Delta(S_m) \implies \operatorname{supp}(x^*_m) \subseteq S_m$, so cone monotonicity (1) gives $q_m \in C_{S_m} \subseteq C_{\operatorname{supp}(x^*_m)}$.
  2. $\sum_{m=1}^r q_m(\omega) = \mu(\omega)$ holds directly by `LP1`.
  3. If $q_m(\omega) > 0$, then `LP1` forces $m \in \mathcal{A}(\omega)$; (IC-eq) gives $u_S(\omega)^\top x^*_m = u_S(\omega)^\top x^*_{m_0(\omega)}$, and (IC-eq)+(IC-ineq) give $u_S(\omega)^\top x^*_{m'} \le u_S(\omega)^\top x^*_{m_0(\omega)}$ for all $m'$, enforcing Sender IC.
  4. **Exact payoff decoupling identity:** Because $q_m(\omega) = 0$ for $m \notin \mathcal{A}(\omega)$, (IC-eq) makes $u_S(\omega)^\top x^*_m$ constant across $m \in \mathcal{A}(\omega)$, so the equilibrium payoff decouples identically from $q$:
     $$\sum_{m=1}^r \sum_{\omega \in \Omega} q_m(\omega)\, u_S(\omega)^\top x^*_m = \sum_{\omega \in \Omega} \sum_{m \in \mathcal{A}(\omega)} q_m(\omega)\, u_S(\omega)^\top x^*_{m_0(\omega)} = \sum_{\omega \in \Omega} \left(\sum_{m=1}^r q_m(\omega)\right) u_S(\omega)^\top x^*_{m_0(\omega)} = \sum_{\omega \in \Omega} \mu(\omega)\, u_S(\omega)^\top x^*_{m_0(\omega)} = \Phi(x^*).$$
  Deleting any zero-mass messages via Lemma 1 yields a valid cheap-talk equilibrium with exact payoff $\Phi(x^*)$.
- **Completeness:** By Theorem 1, $V^*_{\mathrm{CT}}$ is attained by an extreme-point equilibrium $\{(q_m^*, x_m^*)\}_{m=1}^r$ with $r \in \{1, 2, 3\}$. Set $\mathcal{A}^*(\omega) := \arg\max_m u_S(\omega)^\top x_m^*$ and $S_m^* := \operatorname{supp}(x_m^*)$. On $\Omega_0$, $\mathcal{A}^*(\omega) = \{1, \dots, r\}$. For $\omega \in \Omega_+$, $c_\omega \neq 0$ maximizes over a non-degenerate 2D polygon at either one vertex or one edge—never at all three vertices of a triangle—so after cyclic relabeling of the vertices, $\mathcal{A}^*$ is realized by one of the enumerated cyclic-slot assignments ($P_1$, $P_2$, or $P_3$). By equilibrium IC and obedience, $q^*$ is feasible for `LP1(G, A*, S*)` and $x^*$ is feasible for `LP2(G, A*, S*)` with $\Phi(x^*) = V^*_{\mathrm{CT}}$.
- **$O(n^3)$ subproblem bound (`FE327.k3Subproblems_card_le`):** With $D \le n$, the number of enumerated partitions is at most $1 + (2n + 1)^2 + (2n + 1)^3$, and there are $7^3 = 343$ ordered nonempty support triples $\mathbf{S}$, giving at most
  $$\bigl(1 + (2n + 1)^2 + (2n + 1)^3\bigr) \cdot 343 = O(n^3)$$
  subproblems.
- **Deterministic $\operatorname{poly}(n, L)$ runtime:** Ray grouping and exact rational sorting take $O(n \log n)$ arithmetic operations. Each `LP1` and `LP2` is a rational LP of size $O(n)$ with binary bit-length $O(L)$, solvable in deterministic $\operatorname{poly}(n, L)$ time via Khachiyan's ellipsoid method (or interior-point methods with exact rational rounding), returning exact rational $V^*_{\mathrm{CT}} \in \mathbb{Q}$ and an optimal $\le 3$-message equilibrium. $\blacksquare$

---

## 4. Theorem 3 (Part I): Construction and Completeness at $k = 4$

### 4.1 Reduction Parameters, Parabolic Geometry, and Utility Tables

Let $(a_1, \dots, a_m; T)$ be a positive integer `Subset Sum` instance with $m \ge 3$, $a_i \ge 1$ for $i = 1, \dots, m$, $A := \sum_{i=1}^m a_i$, and $0 < T < A$. Define parameters:
$$N := 4 m^2, \qquad M := 101(A + T) + 1, \qquad Z := m + T + A,$$
and the state space $\Omega := \{\gamma_1, \dots, \gamma_m, \rho_0, \beta_1, \dots, \beta_m\}$ of size $n = 2m + 1$.

On the 2D facet $F_2 := \{x \in \Delta_3 : x_2 = 0\} \subset \Delta_3$, place $m$ vertices along a strictly convex parabola:
$$v_i := \left(\frac{i}{N},\; 0,\; \frac{i^2}{N},\; 1 - \frac{i + i^2}{N}\right) \qquad (i = 1, \dots, m).$$
For every $1 \le i \le m$, $v_{i, 1} = \frac{i}{4m^2} > 0$, $v_{i, 2} = 0$, $v_{i, 3} = \frac{i^2}{4m^2} > 0$, and $v_{i, 1} + v_{i, 3} = \frac{i + i^2}{4m^2} \le \frac{m + m^2}{4m^2} \le \frac{1}{2}$, so $v_{i, 4} \ge \frac{1}{2} > 0$. Hence every $v_i \in \operatorname{relint}(F_2)$ has exact support $\{1, 3, 4\}$. Define the base $m$-gon $D := \operatorname{conv}(v_1, \dots, v_m) \subset \operatorname{relint}(F_2)$, apex $e_2 := (0, 1, 0, 0)$, and 3D pyramid $B := \operatorname{conv}(e_2, v_1, \dots, v_m) \subset \Delta_3$.

Assign state weights $w_\omega$ and base integer utilities $u_S, u_R \in \mathbb{Z}^{(2m+1) \times 4}$:

| State $\omega$ | Weight $w_\omega$ | Base sender utility $u_S(\omega, 1..4)$ | Base receiver utility $u_R(\omega, 1..4)$ |
| :--- | :---: | :--- | :--- |
| $\gamma_k$ ($1 \le k \le m-1$) | $1$ | $\bigl(2((2k+1)N - k(k+1)),\; 0,\; 2(-N - k(k+1)),\; 2(-k(k+1))\bigr)$ | $(0,\; M,\; 0,\; 0)$ |
| $\gamma_m$ | $1$ | $\bigl(2(-(m+1)N + m),\; 0,\; 2(N + m),\; 2m\bigr)$ | $(0,\; M,\; 0,\; 0)$ |
| $\rho_0$ | $T$ | $(2,\; 0,\; 2,\; 2)$ | $(1,\; -100,\; 0,\; 0)$ |
| $\beta_i$ ($1 \le i \le m$) | $a_i$ | $\bigl(2(2iN - i^2),\; -1,\; 2(-N - i^2),\; 2(-i^2)\bigr)$ | $(0,\; -100,\; 1,\; 1)$ |

### 4.2 Uniform-Prior Integer Scaling and Polynomial Binary Bit-Length

The weighted-prior game uses $\mu(\omega) := w_\omega / Z$ (summing to $(m + T + A)/Z = 1$, full support) with threshold $\tau := \frac{3T - A}{Z}$. To obtain an equivalent **uniform-prior** integer-payoff game, define:
$$\tilde{\mu}(\omega) := \frac{1}{2m + 1}, \qquad \tilde{u}_S(\omega, a) := w_\omega\, u_S(\omega, a), \qquad \tilde{u}_R(\omega, a) := w_\omega\, u_R(\omega, a), \qquad \tau_{\mathrm{unif}} := \frac{3T - A}{2m + 1}.$$
- *Exact equilibrium invariance:* Because $w_\omega > 0$ for every $\omega$, multiplying row $\omega$ of $u_S$ by $w_\omega$ leaves every state's Sender IC inequalities unchanged. For receiver obedience,
  $$\sum_{\omega \in \Omega} \tilde{\mu}(\omega)\sigma(\omega, m)\tilde{u}_R(\omega, a) = \frac{1}{2m+1}\sum_{\omega \in \Omega} w_\omega \sigma(\omega, m) u_R(\omega, a) = \frac{Z}{2m+1}\sum_{\omega \in \Omega} \mu(\omega)\sigma(\omega, m) u_R(\omega, a),$$
  so every obedience inequality is multiplied by the uniform positive constant $\frac{Z}{2m+1} > 0$, leaving the equilibrium set identically invariant.
- *Payoff scaling:* Similarly, $\operatorname{senderPayoff}(\tilde{G}, \sigma, x) = \frac{Z}{2m+1}\operatorname{senderPayoff}(G, \sigma, x)$, mapping $\tau = \frac{3T - A}{Z} \mapsto \tau_{\mathrm{unif}} = \frac{3T - A}{2m + 1}$ and gap $\frac{1}{Z} \mapsto \frac{1}{2m + 1}$.
- *Integrality and binary bit-length:* All $w_\omega, u_S, u_R$ are integers, so $\tilde{u}_S, \tilde{u}_R \in \mathbb{Z}^{(2m+1) \times 4}$. Checking magnitudes: $|\tilde{u}_R| \le \max(M, 100 T, 100 a_i) = O(A)$, $|\tilde{u}_S(\gamma_k)| = O(m^3)$, $|\tilde{u}_S(\rho_0)| \le 2T = O(A)$, and $|\tilde{u}_S(\beta_i)| \le 2 a_i (2m N + m^2) = O(A m^3)$ (every entry is polynomial in $A$ and $m$, with binary bit-length $O(\log m + \log A)$ per entry and total encoding bit-length $O(m(\log m + \log A))$, strictly polynomial in the binary bit-length of `Subset Sum`).

### 4.3 Derivation of the Parabolic Payoff Identities (4)

For any $x = (x_1, x_2, x_3, x_4) \in \Delta_3$, set $s := 1 - x_2 = x_1 + x_3 + x_4$, $X := N x_1$, and $Y := N x_3$. Direct expansion gives:
1. For $\gamma_k$ ($1 \le k \le m - 1$):
   $$u_S(\gamma_k)^\top x = 2\bigl((2k+1)N - k(k+1)\bigr)x_1 + 2\bigl(-N - k(k+1)\bigr)x_3 + 2\bigl(-k(k+1)\bigr)x_4 = 2\bigl((2k+1)X - Y - k(k+1)s\bigr).$$
   Hence $u_S(\gamma_k)^\top e_2 = 0$, and at $x = v_j$ ($s = 1, X = j, Y = j^2$),
   $$u_S(\gamma_k)^\top v_j = 2\bigl((2k+1)j - j^2 - k(k+1)\bigr) = -2(j - k)(j - k - 1) \le 0,$$
   because $j - k$ and $j - k - 1$ are consecutive integers so their product is always $\ge 0$ (equality iff $j \in \{k, k+1\}$).
2. For $\gamma_m$:
   $$u_S(\gamma_m)^\top x = 2\bigl(-(m+1)N + m\bigr)x_1 + 2(N + m)x_3 + 2m x_4 = 2\bigl(Y - (m+1)X + m s\bigr).$$
   Hence $u_S(\gamma_m)^\top e_2 = 0$, and at $x = v_j$ ($1 \le j \le m$),
   $$u_S(\gamma_m)^\top v_j = 2\bigl(j^2 - (m+1)j + m\bigr) = 2(j - 1)(j - m) \le 0 \qquad (\text{equality iff } j \in \{1, m\}).$$
3. For $\rho_0$:
   $$u_S(\rho_0)^\top x = 2(x_1 + x_3 + x_4) = 2(1 - x_2) = 2s,$$
   giving $0$ at $e_2$ and $2$ at every $v_j$.
4. For $\beta_i$ ($1 \le i \le m$):
   $$u_S(\beta_i)^\top x = 2(2iN - i^2)x_1 - x_2 + 2(-N - i^2)x_3 + 2(-i^2)x_4 = -x_2 + 2\bigl(2i X - Y - i^2 s\bigr).$$
   Hence $u_S(\beta_i)^\top e_2 = -1$, and at $x = v_j$ ($x_2 = 0, s = 1, X = j, Y = j^2$),
   $$u_S(\beta_i)^\top v_j = 2(2ij - j^2 - i^2) = -2(j - i)^2 \le 0, \tag{4}$$
   which equals $0$ if and only if $j = i$, and satisfies $-2(j - i)^2 \le -2 < -1 = u_S(\beta_i)^\top e_2$ for all $j \neq i$.

### 4.4 Completeness Proof (YES $\implies V^*_{\mathrm{CT}} = \tau$, resp. $\tau_{\mathrm{unif}}$)

Suppose $S^* \subseteq \{1, \dots, m\}$ satisfies $\sum_{i \in S^*} a_i = T$. Construct an unnormalized-posterior equilibrium with $|S^*| + 1$ messages using lotteries $\{e_2\} \cup \{v_i : i \in S^*\}$:
- At message $0$ ($x_0 = e_2$, support $\{2\}$): put all mass of every $\gamma_k$ ($1 \le k \le m$, total weight $m$) and all mass of every inactive $\beta_i$ ($i \notin S^*$, total weight $\sum_{i \notin S^*} a_i = A - T$), and $0$ mass of $\rho_0$ and active $\beta_i$ ($i \in S^*$).
- At each message $i \in S^*$ ($x_i = v_i$, support $\{1, 3, 4\}$): put all mass of $\beta_i$ ($q_i(\beta_i) = a_i / Z$) and fraction $\frac{a_i}{T}$ of $\rho_0$ ($q_i(\rho_0) = \frac{T}{Z} \cdot \frac{a_i}{T} = a_i / Z$), and $0$ mass of all other states.

Verify conditions (1)–(3) of Lemma 1:
1. *Mass conservation:* Each $\gamma_k$ is fully in $q_0$; each $\beta_i$ is fully in $q_i$ ($i \in S^*$) or $q_0$ ($i \notin S^*$); $\rho_0$ has total mass $\sum_{i \in S^*} \frac{a_i}{Z} = \frac{T}{Z} = \mu(\rho_0)$. Every $q_0, q_i$ is nonzero.
2. *Receiver obedience:*
   - At $q_0$: $Z q_0^\top u_R = \bigl(0,\; mM - 100(A - T),\; A - T,\; A - T\bigr)$. Because $m \ge 3$ and $M = 101(A + T) + 1$, we have $mM - 100(A - T) \ge 303(A+T) + 3 - 100(A - T) > A - T \ge 0$, so $q_0 \in C_{\{2\}} = C_{\operatorname{supp}(e_2)}$.
   - At $q_i$ ($i \in S^*$): $Z q_i^\top u_R = a_i(1, -100, 0, 0) + a_i(0, -100, 1, 1) = a_i(1, -200, 1, 1)$. Since $a_i > 0$, actions $1, 3, 4$ tie for the maximum $a_i > -200 a_i$, so $q_i \in C_{\{1, 3, 4\}} = C_{\operatorname{supp}(v_i)}$.
3. *Sender IC:* By (4), every $\gamma_k$ gets $0$ at $e_2$ and $\le 0$ at every $v_j$ ($j \in S^*$); $\rho_0$ gets $2$ at every $v_j$ ($j \in S^*$) and $0$ at $e_2$; each active $\beta_i$ ($i \in S^*$) gets $0$ at $v_i$, $-1$ at $e_2$, and $\le -2$ at $v_j$ ($j \in S^* \setminus \{i\}$); and each inactive $\beta_i$ ($i \notin S^*$) gets $-1$ at $e_2$ and $\le -2$ at every $v_j$ ($j \in S^*$, since $j \neq i$).
4. *Exact payoff:* Guards earn $0$, $\rho_0$ earns $2$ (weight $T$), active $\beta_i$ earn $0$, and inactive $\beta_i$ earn $-1$ (total weight $A - T$), giving
   $$V = \frac{2T - (A - T)}{Z} = \frac{3T - A}{Z} = \tau,$$
   and $\tilde{V} = \frac{Z}{2m+1}\tau = \frac{3T - A}{2m + 1} = \tau_{\mathrm{unif}}$ in the uniform-prior game. Combined with Soundness Claim 4 below ($V \le \tau$ universally), YES instances attain $V^*_{\mathrm{CT}} = \tau$ (resp. $\tau_{\mathrm{unif}}$). $\blacksquare$

---

## 5. Theorem 3 (Part II: Soundness), Proposition 4, and Corollary 5

### 5.1 Theorem 3 Soundness: Claims 1–4

Take any on-path equilibrium $\{(q_m, x_m)\}_{m \in M}$ of the weighted game (identical equilibria to the uniform-prior game) and let $M_{\neq 2} := \{m \in M : x_m \neq e_2\}$.

- **Claim 1 (Guard pinning to $e_2$):** *Every guard $\gamma_k$ ($1 \le k \le m$) places strictly positive mass on messages with $x_m = e_2$ (in particular, $e_2 \in \{x_m : m \in M\}$).*
  *Proof.* Suppose for contradiction that some $\gamma_k$ puts zero mass on $\{m : x_m = e_2\}$, so $\sum_{m \in M_{\neq 2}} q_m(\gamma_k) = \frac{1}{Z}$. Every $m \in M_{\neq 2}$ has $x_m \neq e_2$, hence supports some action $a_m \in \{1, 3, 4\} \cap \operatorname{supp}(x_m)$. Receiver obedience at $m$ yields $q_m^\top\bigl(u_R(\cdot, a_m) - u_R(\cdot, 2)\bigr) \ge 0$. For any $a \in \{1, 3, 4\}$, the difference $u_R(\omega, a) - u_R(\omega, 2)$ equals $-M$ on every $\gamma_j$, and is at most $101$ on $\rho_0$ ($101$ for $a=1$, $100$ for $a \in \{3, 4\}$) and on every $\beta_i$ ($100$ for $a=1$, $101$ for $a \in \{3, 4\}$). Summing over $m \in M_{\neq 2}$ and using $q_m \ge 0$ gives
  $$0 \le \sum_{m \in M_{\neq 2}} q_m^\top\bigl(u_R(\cdot, a_m) - u_R(\cdot, 2)\bigr) \le \frac{101(A + T) - M}{Z} = \frac{101(A + T) - (101(A + T) + 1)}{Z} = -\frac{1}{Z} < 0,$$
  a contradiction. $\blacksquare$

- **Claim 2 (Exact guard-pyramid containment):** *Every $x_m \in B = \operatorname{conv}(e_2, v_1, \dots, v_m)$.*
  *Proof.* If $x_m = e_2$, $x_m \in B$ trivially. Suppose $x_{m, 2} < 1$. By Claim 1 and guard IC, $u_S(\gamma_k)^\top x_m \le u_S(\gamma_k)^\top e_2 = 0$ for all $k = 1, \dots, m$. Project $x_m$ from $e_2$ onto $F_2$:
  $$y := \frac{1}{1 - x_{m, 2}}(x_{m, 1},\; 0,\; x_{m, 3},\; x_{m, 4}) \in F_2, \qquad x_m = x_{m, 2} e_2 + (1 - x_{m, 2}) y.$$
  Since $u_S(\gamma_k)^\top e_2 = 0$ and $1 - x_{m, 2} > 0$, we have $u_S(\gamma_k)^\top y \le 0$ for all $k = 1, \dots, m$. Setting $X := N y_1$ and $Y := N y_3$, the parabolic identities give:
  $$L(X) := \max_{1 \le k \le m - 1}\bigl((2k+1)X - k(k+1)\bigr) \le Y \le (m+1)X - m.$$
  **Role of $m \ge 3$:** The lower piecewise-linear convex envelope $L(X)$ has slopes $3, 5, \dots, 2m - 1$ (connecting $(k, k^2)$ to $(k+1, (k+1)^2)$ for $k = 1, \dots, m-1$), while the upper chord $Y = (m+1)X - m$ passes through $(1, 1)$ and $(m, m^2)$ with slope $m + 1$. Because $m \ge 3$, we have the strict slope inequalities $3 < m + 1 < 2m - 1$:
  - Comparing $k = 1$ with the upper chord gives $3X - 2 \le (m+1)X - m \iff (m - 2)X \ge m - 2 \iff X \ge 1$ (using $m - 2 > 0$).
  - Comparing $k = m - 1$ with the upper chord gives $(2m - 1)X - m(m-1) \le (m+1)X - m \iff (m - 2)X \le m(m - 2) \iff X \le m$ (again using $m - 2 > 0$).
  *(If $m = 2$, $3 = m + 1 = 2m - 1$ and the inequalities collapse to the unbounded line $Y = 3X - 2$, failing to bound $X \in [1, 2]$.)*
  On $X \in [1, m]$, the region $L(X) \le Y \le (m+1)X - m$ is precisely the convex polygon $\operatorname{conv}\{(1, 1), (2, 4), \dots, (m, m^2)\}$. By the affine correspondence $(X, Y) \mapsto (\frac{X}{N}, 0, \frac{Y}{N}, 1 - \frac{X+Y}{N})$ mapping $(j, j^2) \mapsto v_j$, it follows that $y \in \operatorname{conv}(v_1, \dots, v_m) = D$, hence $x_m \in \operatorname{conv}(e_2, D) = B$. $\blacksquare$

- **Claim 3 (Universal obedience equality off $e_2$):** *Every $m \in M_{\neq 2}$ (including interior lotteries with $0 < x_{m, 2} < 1$) satisfies $\{1, 3, 4\} \subseteq \operatorname{supp}(x_m)$, hence $q_m^\top\bigl(u_R(\cdot, 3) - u_R(\cdot, 1)\bigr) = 0$.*
  *Proof.* Take $m \in M_{\neq 2}$. By Claim 2, $x_m = x_{m, 2} e_2 + (1 - x_{m, 2}) y$ with $1 - x_{m, 2} > 0$ and $y \in D = \operatorname{conv}(v_1, \dots, v_m) \subset \operatorname{relint}(F_2)$. Because every $v_j$ satisfies $v_{j, 1}, v_{j, 3}, v_{j, 4} > 0$, any convex combination $y \in D$ satisfies $y_1, y_3, y_4 > 0$, so $x_{m, a} = (1 - x_{m, 2}) y_a > 0$ for $a \in \{1, 3, 4\}$ (even when $0 < x_{m, 2} < 1$). Thus $\{1, 3, 4\} \subseteq \operatorname{supp}(x_m)$. In particular, both actions $1$ and $3$ are in $\operatorname{supp}(x_m)$, so receiver obedience $q_m \in C_{\operatorname{supp}(x_m)}$ requires both $q_m^\top(u_R(\cdot, 3) - u_R(\cdot, 1)) \ge 0$ and $q_m^\top(u_R(\cdot, 1) - u_R(\cdot, 3)) \ge 0$, forcing $q_m^\top(u_R(\cdot, 3) - u_R(\cdot, 1)) = 0$. $\blacksquare$

- **Claim 4 (Integrality and sharp NO gap):** *For every equilibrium, let $B_i := \max_{m \in M} u_S(\beta_i)^\top x_m \in [-1, 0]$ and $S := \{i : B_i > -1\}$. Then $\sum_{i \in S} a_i \le T$, and $V \le \tau - \frac{T - \sum_{i \in S} a_i}{Z}$. On a NO instance, $V^*_{\mathrm{CT}} \le \tau - \frac{1}{Z}$ (resp. $\tau_{\mathrm{unif}} - \frac{1}{2m + 1}$).*
  *Proof.* By Claim 1 ($e_2 \in \{x_m\}$), $B_i \ge u_S(\beta_i)^\top e_2 = -1$. By Claim 2 ($x_m \in B$) and (4) ($u_S(\beta_i)^\top e_2 = -1 \le 0$, $u_S(\beta_i)^\top v_j = -2(j-i)^2 \le 0$), $B_i \le 0$. For every $i \in S$, $B_i > -1 = u_S(\beta_i)^\top e_2$, so Sender IC forces $\beta_i$ to place $100\%$ of its mass on $M_{\neq 2}$: $\sum_{m \in M_{\neq 2}} q_m(\beta_i) = \frac{a_i}{Z}$. Since $u_R(\cdot, 3) - u_R(\cdot, 1)$ equals $0$ on $\gamma_k$, $+1$ on $\beta_i$, and $-1$ on $\rho_0$, summing Claim 3 over $m \in M_{\neq 2}$ yields
  $$0 = \sum_{m \in M_{\neq 2}} q_m^\top\bigl(u_R(\cdot, 3) - u_R(\cdot, 1)\bigr) = \sum_{i=1}^m \sum_{m \in M_{\neq 2}} q_m(\beta_i) - \sum_{m \in M_{\neq 2}} q_m(\rho_0) \ge \sum_{i \in S} \frac{a_i}{Z} - \frac{T}{Z} \implies \sum_{i \in S} a_i \le T.$$
  Bounding each state's equilibrium payoff ($0$ on $\gamma_k$, $\le 2$ on $\rho_0$, $\le 0$ on $i \in S$, and $-1$ on $i \notin S$) gives
  $$V \le \frac{2T - \left(A - \sum_{i \in S} a_i\right)}{Z} = \frac{3T - A}{Z} - \frac{T - \sum_{i \in S} a_i}{Z} = \tau - \frac{T - \sum_{i \in S} a_i}{Z}.$$
  On a NO instance, no subset sums to $T$; since $a_i, T \in \mathbb{Z}$ and $\sum_{i \in S} a_i \le T$, integrality forces $\sum_{i \in S} a_i \le T - 1$, proving
  $$V^*_{\mathrm{CT}} \le \tau - \frac{1}{Z} \qquad \left(\text{and in the uniform-prior game, } \tilde{V}^*_{\mathrm{CT}} \le \tau_{\mathrm{unif}} - \frac{1}{2m + 1}\right).$$
  *(This gap is sharp: e.g., on $([2, 4, 6]; 5)$, placing $x_* = \frac{1}{2} v_1 + \frac{1}{2} v_2$ attains $V = \tau - \frac{1}{Z} = \frac{1}{10}$ via fractional item and guard splitting.)* $\blacksquare$

### 5.2 Proof of Proposition 4 ($\Omega(n)$ Message Lower Bound at $k = 4$)

**Proposition 4 (`FE327.message_lower_bound_k4`).** *Setting $a_1 = \dots = a_m = 1$ and $T = m$ ($m \ge 3$, $n = 2m + 1$) yields a $4$-action uniform-prior integer-payoff game (entries of magnitude $O(m^3)$, polynomial even in unary) with $V^*_{\mathrm{CT}} = \frac{2m}{2m + 1}$ (weighted: $\frac{2}{3}$), attained by $\{e_2, v_1, \dots, v_m\}$, in which **every** optimal equilibrium uses at least $m + 1 = \frac{n + 1}{2}$ distinct active lotteries.*

**Proof.**
Both completeness (with $S^* = \{1, \dots, m\}$, where $A - T = 0$ and $Z q_0^\top u_R = (0, mM, 0, 0) \in C_{\{2\}}$) and Claims 1–4 hold verbatim for $T = A = m$, giving $V^*_{\mathrm{CT}} = \frac{3m - m}{2m + 1} = \frac{2m}{2m + 1}$ (weighted: $\frac{2m}{3m} = \frac{2}{3}$).

Consider any on-path equilibrium $\{(q_m, x_m)\}_{m \in M}$ attaining $V^*_{\mathrm{CT}}$. In the payoff bound of Claim 4, every $\gamma_k$ earns $0$, $\rho_0$ earns at most $2$, and each $\beta_i$ earns $B_i \le 0$, so
$$V \le \frac{2m + \sum_{i=1}^m B_i}{Z} \le \frac{2m}{Z} = \frac{2}{3}.$$
Attaining equality forces $B_i = 0$ for every $i \in \{1, \dots, m\}$. Thus, for each $i \in \{1, \dots, m\}$, there exists an on-path lottery $x^{(i)} \in \{x_m : m \in M\}$ with $u_S(\beta_i)^\top x^{(i)} = 0$. By Claim 2, $x^{(i)} \in B = \operatorname{conv}(e_2, v_1, \dots, v_m)$, so write
$$x^{(i)} = x_2 e_2 + (1 - x_2)\sum_{j=1}^m \lambda_j v_j \qquad \left(x_2 \in [0, 1],\; \lambda_j \ge 0,\; \sum_{j=1}^m \lambda_j = 1\right).$$
Applying (4) yields
$$0 = u_S(\beta_i)^\top x^{(i)} = -x_2 - 2(1 - x_2)\sum_{j \neq i} \lambda_j (j - i)^2 \le 0.$$
Since $-x_2 \le 0$ and $-2(1 - x_2)\lambda_j(j - i)^2 \le 0$ with $(j - i)^2 \ge 1$ for all $j \neq i$, equality holds **if and only if** $x_2 = 0$ and $\lambda_j = 0$ for every $j \neq i$ (i.e., $\lambda_i = 1$, hence $x^{(i)} = v_i$). By Claim 1, $e_2 \in \{x_m : m \in M\}$ also appears on path. Because $e_2, v_1, \dots, v_m$ are pairwise distinct ($e_{2, 2} = 1 \neq 0 = v_{j, 2}$, and $v_{j, 1} = j/N$ are distinct), every optimal equilibrium must realize at least $m + 1 = \frac{n + 1}{2}$ distinct active lotteries (and hence use $|M| \ge m + 1 = \frac{n + 1}{2}$ messages). $\blacksquare$

### 5.3 Proof of Corollary 5 (All Fixed $k \ge 5$)

**Corollary 5 (`FE327.fe327_k_ge_4_reduction`).** *For every constant $k \ge 5$, computing $V^*_{\mathrm{CT}}$ is $\mathrm{NP}$-hard (and optimal message complexity is $\ge (n + 1)/2$).*

**Proof.**
Pad the uniform-prior integer-payoff $4$-action game of Theorem 3 (or Proposition 4) with extra actions $a \in \{5, \dots, k\}$ having utilities
$$\tilde{u}_S(\omega, a) := 0, \qquad \tilde{u}_R(\omega, a) := -101 w_\omega \qquad (\forall \omega \in \Omega,\; \forall a \in \{5, \dots, k\}).$$
In every state $\omega \in \Omega$, $\tilde{u}_R(\omega, 1) = w_\omega u_R(\omega, 1) \ge 0 > -101 w_\omega = \tilde{u}_R(\omega, a)$ (since $u_R(\gamma_k, 1) = 0$, $u_R(\rho_0, 1) = 1$, $u_R(\beta_i, 1) = 0$, and $w_\omega \ge 1$). Therefore, every action $a \ge 5$ is **strictly dominated** by action $1$ for the receiver: for any posterior $\beta(\cdot \mid m) \in \Delta(\Omega)$ (equivalently any nonzero $q_m \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$),
$$\sum_{\omega \in \Omega} q_m(\omega)\bigl(\tilde{u}_R(\omega, 1) - \tilde{u}_R(\omega, a)\bigr) \ge 101 \sum_{\omega \in \Omega} q_m(\omega) w_\omega > 0.$$
Consequently, $\rho(a \mid m) = 0$ for all $a \ge 5$ and all $m$ in every equilibrium of the padded game. Conversely, any equilibrium of the $4$-action game embeds into the $k$-action game with $\rho(a \mid m) = 0$ ($a \ge 5$) without violating receiver obedience or Sender IC. Thus $V^*_{\mathrm{CT}}$ and the set of active equilibrium lotteries are identically preserved, establishing $\mathrm{NP}$-hardness (and the $\ge (n+1)/2$ message lower bound) for every fixed $k \ge 5$. $\blacksquare$

---

## 6. Counterfactual Analysis

### 6(a) Extending the $k = 3$ Rank Bound from $\Delta_2$ to $\Delta_3$ ($k = 4$)

- **Why Lemma 3's boundary-rank bound fails in $\Delta_3$:**
  1. *Facet dimension jump ($1\mathrm{D}$ edges vs. $2\mathrm{D}$ triangles):* In $\Delta_2$ ($k = 3$), each of the $3$ facets $E_a = \{x_a = 0\}$ is a **1D line segment**. A convex polygon $P^* \subseteq \Delta_2$ can have at most $2$ extreme points on any 1D line $E_a$ (either $0$, $1$, or $2$ vertices forming a single edge $e^* \in E^*$, whose two vertex-preservation equations collapse to the single normal-shift equation $\delta_{e^*} = 0$). Furthermore, every vertex of a non-degenerate 2D convex polygon is simple (degree $2$, uniquely determined by its $2$ incident edges), so the perturbation space $\mathbb{R}^{E^*}$ has full dimension $r^*$ with no vertex-incidence constraints, while the three 1D boundary facets contribute total rank at most $1 + 1 + 1 = 3 < r^*$ whenever $r^* \ge 4$.
  2. *Arbitrarily many vertices on a single 2D facet $F_2 \subset \Delta_3$:* In $\Delta_3$ ($k = 4$), the simplex is a **3D tetrahedron** whose $4$ facets $F_a = \{x_a = 0\}$ are **2D triangles**. A single facet $F_2 = \{x_2 = 0\}$ can therefore accommodate an arbitrary convex $m$-gon $D = \operatorname{conv}(v_1, \dots, v_m) \subset \operatorname{relint}(F_2)$ (e.g., $m$ points along a strictly convex parabola) whose $m$ vertices all satisfy only the **single** linear boundary equation $x_2 = 0$ (while lying strictly inside $x_1, x_3, x_4 > 0$, imposing no equations on $F_1, F_3, F_4$).
  3. *Collapse of fixed-normal degrees of freedom in 3D:* In the resulting 3D pyramid $B = \operatorname{conv}(e_2, v_1, \dots, v_m) \subset \Delta_3$, the $m$ lateral triangular facets all meet at the single apex $e_2 \in F_1 \cap F_3 \cap F_4$ (a non-simple vertex of degree $m$, rather than degree $3$). Pinning the apex $e_2$ via the $3$ boundary equations $x_1 = x_3 = x_4 = 0$ forces **all $m$** lateral facet planes passing through $e_2$ to satisfy $u_f^\top e_2 = h_f^* + \delta_f = h_f^*$, which enforces $\delta_f = 0$ for all $m$ lateral facets simultaneously; together with $\delta_{F_2} = 0$ for the base facet $F_2$, the boundary/incidence constraints achieve full rank $m + 1$, leaving zero nontrivial fixed-normal perturbations ($\delta = 0$) even for arbitrarily large $m$. Thus no constant rank bound analogous to Lemma 3 can exist in $\Delta_3$.
- **Why Proposition 4 rules out *any* constant message bound at $k = 4$:**
  Proposition 4 constructs, for every $m \ge 3$ ($n = 2m + 1$), an explicit $4$-action game in which **every** optimal equilibrium attaining $V^*_{\mathrm{CT}} = \frac{2m}{2m + 1}$ must realize all $m + 1 = \frac{n + 1}{2}$ distinct active lotteries $\{e_2, v_1, \dots, v_m\}$. Since $\frac{n + 1}{2}$ grows unboundedly with $n$, for any candidate constant bound $C$, choosing $m \ge C$ produces a $4$-action game where no $\le C$-message equilibrium is optimal. Hence no constant upper bound on optimal message complexity can survive at $k = 4$ (by any proof technique).

### 6(b) Collinear vs. Strictly Convex Placement of $v_1, \dots, v_m$ in Theorem 3

Suppose $m \ge 3$ distinct points $v_1, \dots, v_m$ are placed **collinearly** in order along a single line segment $[v_1, v_m] \subset \operatorname{relint}(F_2)$, so each interior point $v_i$ ($2 \le i \le m - 1$) satisfies $v_i = (1 - \lambda_i) v_1 + \lambda_i v_m$ for some $\lambda_i \in (0, 1)$, and let $B := \operatorname{conv}(e_2, v_1, \dots, v_m)$.

- **(i) No linear sender utility $u_S(\beta_i)^\top x$ can achieve a unique strict maximum at an interior $v_i$ ($2 \le i \le m - 1$) over $B$:**
  *Proof.* Fix $2 \le i \le m - 1$ and write $f(x) := u_S(\beta_i)^\top x$. By linearity of $f$ and $v_i = (1 - \lambda_i) v_1 + \lambda_i v_m$ ($\lambda_i \in (0, 1)$),
  $$f(v_i) = (1 - \lambda_i) f(v_1) + \lambda_i f(v_m) \le \max\{f(v_1), f(v_m)\}.$$
  Since $v_1, v_m \in B$ are distinct from $v_i$, either $\max\{f(v_1), f(v_m)\} > f(v_i)$ (so $v_i$ does not maximize $f$ over $B$), or $f(v_1) = f(v_m) = f(v_i)$ (so $v_1, v_m$ also attain the maximum and $v_i$ is not a *unique strict* maximizer). Equivalently, a linear functional on a polytope can have a unique strict maximum only at an extreme point, whereas $v_i \notin V(B) = \{e_2, v_1, v_m\}$. $\blacksquare$

- **(ii) Implications of Lemma 1 for extreme points and message count of equilibria supported in $B$:**
  Because $v_2, \dots, v_{m-1} \in [v_1, v_m]$, the set $B = \operatorname{conv}(e_2, v_1, \dots, v_m)$ degenerates from a 3D $(m+1)$-vertex pyramid to the **2D triangle** $\operatorname{conv}(e_2, v_1, v_m)$, which has only $3$ extreme points $V(B) = \{e_2, v_1, v_m\}$.
  - For any equilibrium whose lotteries $\{x_1, \dots, x_r\}$ lie in $\{e_2, v_1, \dots, v_m\}$ (or anywhere in $\{e_2\} \cup [v_1, v_m]$), its convex hull $P = \operatorname{conv}\{x_1, \dots, x_r\}$ has extreme points $V(P)$ consisting of at most $e_2$ and the two extremal endpoints $v_{i_{\min}}, v_{i_{\max}}$ along the segment $[v_1, v_m]$, so $|V(P)| \le 3$. By **Lemma 1**, every interior lottery $x_{m_0} \in (v_{i_{\min}}, v_{i_{\max}})$ collapses directly into $v_{i_{\min}}$ or $v_{i_{\max}}$ (all points of $[v_1, v_m]$ share identical support $\{1, 3, 4\}$, so cone monotonicity preserves obedience trivially), reducing the equilibrium to **at most $3$ extreme-point messages** with exact payoff preserved.
  - Even for an equilibrium using arbitrary lotteries anywhere in the 2D triangle $B = \operatorname{conv}(e_2, v_1, v_m)$, Lemma 1 first reduces to $V(P)$, and because $B$ is a 2D triangle with only $3$ one-dimensional edges (and $x_a = 0$ occurs only along the single 1D edge $[v_1, v_m]$ and the apex $e_2$), the 2D fixed-normal support-function rank-3 bound of Theorem 1 (Lemmas 2–3) applies inside $B$ and collapses every equilibrium supported in $B$ to **at most $3$ extreme points** with no loss in payoff.

- **(iii) Why this breaks both Theorem 3's binary item activation and Proposition 4's $\Omega(n)$ message lower bound:**
  - *Breaking independent binary item activation in Theorem 3:* Completeness in Theorem 3 requires that for any target subset $S^* \subseteq \{1, \dots, m\}$, every active item $i \in S^*$ strictly prefers $v_i$ over $e_2$ (and weakly prefers $v_i$ over all $v_j$, $j \in S^*$), while every inactive item $i \notin S^*$ prefers $e_2$ over every active lottery $v_j$ ($j \in S^*$). Under collinear placement, for any interior item $i \in \{2, \dots, m - 1\}$, linearity gives $u_S(\beta_i)^\top v_i = (1 - \lambda_i) u_S(\beta_i)^\top v_1 + \lambda_i u_S(\beta_i)^\top v_m$. Thus:
    - If $u_S(\beta_i)^\top v_i > u_S(\beta_i)^\top e_2$ (required to activate $i$ when $i \in S^*$), then $\max\{u_S(\beta_i)^\top v_1, u_S(\beta_i)^\top v_m\} \ge u_S(\beta_i)^\top v_i > u_S(\beta_i)^\top e_2$, making it **impossible** to keep $\beta_i$ inactive at $e_2$ whenever both $1, m \in S^*$.
    - Conversely, if $u_S(\beta_i)^\top v_1 \le u_S(\beta_i)^\top e_2$ and $u_S(\beta_i)^\top v_m \le u_S(\beta_i)^\top e_2$ (required to keep $i$ inactive when $1, m \in S^*$), then convexity forces $u_S(\beta_i)^\top v_i \le u_S(\beta_i)^\top e_2$, making it **impossible** to strictly activate $i$ over $e_2$ when $i \in S^*$.
    Hence interior items $2, \dots, m-1$ cannot be independently switched on/off across arbitrary subsets $S^* \subseteq \{1, \dots, m\}$, breaking the `Subset Sum` encoding.
  - *Breaking Proposition 4's $\Omega(n)$ message lower bound:* Proposition 4 forced all $m + 1$ lotteries $\{e_2, v_1, \dots, v_m\}$ to appear on path because each $\beta_i$ attained its unique strict maximum $0$ over $B$ at the distinct extreme point $v_i$. Under collinear placement, part (i) shows no interior $v_i$ ($2 \le i \le m-1$) can be a unique strict maximizer over $B$, and part (ii) shows that every equilibrium supported in $B$ collapses to at most $3$ messages (a constant independent of $n$), completely destroying the $\Omega(n)$ message lower bound.

### 6(c) Unary vs. Binary Encoding

- **Why Theorem 3 does NOT establish $\mathrm{NP}$-hardness under unary encoding:**
  1. *Weak $\mathrm{NP}$-completeness of `Subset Sum`:* `Subset Sum` $(a_1, \dots, a_m; T)$ is only weakly $\mathrm{NP}$-complete; when $a_1, \dots, a_m, T$ are given in unary (input size $\Omega(m + A)$), it is solvable in polynomial time $O(mT)$ via dynamic programming. A reduction from `Subset Sum` proves $\mathrm{NP}$-hardness only when the reduced game's size is polynomial in the **binary** encoding length of `Subset Sum`.
  2. *Exponential magnitude of $M$, $Z$, and scaled utilities relative to binary `Subset Sum` input:* In Theorem 3, $M = 101(A + T) + 1 = \Theta(A)$, the weighted-prior denominator is $Z = m + T + A = \Theta(A)$, and the uniform-prior integer utilities $\tilde{u}_S(\omega, a) = w_\omega u_S(\omega, a)$, $\tilde{u}_R(\omega, a) = w_\omega u_R(\omega, a)$ have magnitudes up to $\Theta(A m^3)$ (specifically $|\tilde{u}_R(\gamma_k, 2)| = M = \Theta(A)$ and $|\tilde{u}_S(\beta_i, 1)| = 2 a_i (8 i m^2 - i^2) = \Theta(a_i m^3)$). On hard binary-encoded `Subset Sum` instances where $A$ and $T$ are exponential in $m$ ($2^{\Theta(m)}$), encoding these integer utilities in **unary** requires $\Omega(A) = 2^{\Omega(m)}$ bits—an exponential blow-up. Conversely, constraining the reduced game's utilities to $\operatorname{poly}(n) = \operatorname{poly}(m)$ forces $A = \operatorname{poly}(m)$, restricting `Subset Sum` to its polynomial-time solvable unary subcase. Therefore Theorem 3 does not prove strong $\mathrm{NP}$-hardness (i.e., $\mathrm{NP}$-hardness under unary encoding).

- **Status of Theorem 2 and Proposition 4 under unary-bounded integer payoffs:**
  - **Theorem 2 ($k = 3 \in \mathrm{P}$): Still holds.** Unary encoding only increases the input length ($L_{\mathrm{unary}} \ge L_{\mathrm{binary}}$). Since Theorem 2 already runs in deterministic $\operatorname{poly}(n, L_{\mathrm{binary}})$ time, it runs a fortiori in deterministic $\operatorname{poly}(n, L_{\mathrm{unary}})$ time (and in $\operatorname{poly}(n)$ time when all integer entries are bounded by $\operatorname{poly}(n)$).
  - **Proposition 4 ($|M| \ge (n + 1)/2$ at $k = 4$): Still holds.** Proposition 4 sets $a_1 = \dots = a_m = 1$ and $T = m$ ($n = 2m + 1$, $A = m$), so $w_{\gamma_k} = w_{\beta_i} = 1$, $w_{\rho_0} = m$, $N = 4m^2$, $M = 202m + 1 = O(m)$, the uniform prior $\tilde{\mu}(\omega) = \frac{1}{2m+1}$ has denominator $n$, and every integer utility entry in $\tilde{u}_S, \tilde{u}_R$ has magnitude $O(m^3) = O(n^3) = \operatorname{poly}(n)$. Thus Proposition 4's $\ge (n + 1)/2$ message lower bound holds even under unary encoding.

- **Exact complexity question remaining open at $k = 4$ under unary encoding:**
  Whether computing $V^*_{\mathrm{CT}}$ at $k = 4$ (and fixed $k \ge 4$) under **unary encoding** is **strongly $\mathrm{NP}$-hard** versus admitting a **pseudo-polynomial-time algorithm** or an **FPTAS** remains open.
