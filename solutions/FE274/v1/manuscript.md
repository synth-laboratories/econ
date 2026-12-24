# FE-274 · Optimal local tolls and load balancing on identical machines

## Verdict

**`proof`** — Yes: $P_d = Q_d$ holds for every integer $d \ge 2$ (and in fact for every integer $d \ge 1$). Moreover, the infimum $P_d$ is attained by an explicit local toll rule $T^*$ that is linear in the latency polynomial, assigns nonnegative tolls, and induces nondecreasing effective costs; its exact value equals
$$P_d = Q_d = \max_{1 \le j \le d} L_j^*,$$
where $L_j^*$ is the supremum of exact-step-1 load-balancing ratios for the pure monomial $\ell_j(x) = x^j$.

## Statement

Fix an integer $d \ge 2$. Let $\mathcal{L}_d$ denote the set of polynomials of degree at most $d$ with nonnegative real coefficients:
$$\ell(x) = \sum_{j=0}^d a_j x^j, \qquad a_0, \dots, a_d \in \mathbb{R}_{\ge 0},$$
including the zero polynomial ($a_0 = \dots = a_d = 0$). Writing $\ell_0(x) \equiv 1$ and $\ell_j(x) = x^j$ for $1 \le j \le d$, we have
$$k \ell_j(k) = k^{j+1} \quad \text{and} \quad k \ell(k) = \sum_{j=0}^d a_j k^{j+1} \qquad \text{for every } k \in \mathbb{Z}_{\ge 0},$$
with no $0^0$ ambiguity because $j + 1 \ge 1$. Moreover, each $\ell \in \mathcal{L}_d$ uniquely determines its coefficient tuple $(a_0, \dots, a_d)$ even when regarded purely as a function on $\mathbb{Z}_{\ge 1}$: if two polynomials of degree at most $d$ agree on $\{1, \dots, d + 1\}$, their difference has degree at most $d$ and at least $d + 1$ distinct roots, hence vanishes identically.

An *instance* (atomic unit-weight congestion game of degree at most $d$) is a tuple $G = (N, E, (\mathcal{S}_i)_{i \in N}, (\ell_e)_{e \in E})$ where:
- $N$ is a finite nonempty set of players ($|N| \ge 1$) and $E$ is a finite set of resources;
- for each $i \in N$, $\mathcal{S}_i$ is a nonempty family of nonempty subsets of $E$;
- for each $e \in E$, $\ell_e \in \mathcal{L}_d$;
- for a strategy profile $s = (s_i)_{i \in N} \in \prod_{i \in N} \mathcal{S}_i$, the load on resource $e$ is $x_e(s) := |\{i \in N : e \in s_i\}|$, and the social cost is $C(s) := \sum_{e \in E} x_e(s) \ell_e(x_e(s))$;
- the instance has strictly positive minimum social cost: $\mathrm{OPT}(G) := \min_{s' \in \prod_i \mathcal{S}_i} C(s') > 0$.

A *local rule* is an arbitrary map $T : \mathcal{L}_d \to (\mathbb{Z}_{\ge 1} \to \mathbb{R})$, assigning each latency polynomial $\ell \in \mathcal{L}_d$ a real toll $T(\ell)(k) \in \mathbb{R}$ for every positive integer load $k \in \mathbb{Z}_{\ge 1}$. Given $T$, define the effective cost $f_T(\ell, k) := \ell(k) + T(\ell)(k)$. A profile $s$ is a *pure Nash equilibrium* (PNE) of $(G, T)$ if no player $i \in N$ has a strategy $s'_i \in \mathcal{S}_i$ that strictly reduces player $i$'s effective cost under the resulting loads:
$$\sum_{e \in s_i} f_T(\ell_e, x_e(s)) \le \sum_{e \in s'_i \cap s_i} f_T(\ell_e, x_e(s)) + \sum_{e \in s'_i \setminus s_i} f_T(\ell_e, x_e(s) + 1).$$
Its *ratio* is $C(s) / \mathrm{OPT}(G)$ (excluding tolls from both numerator and denominator). Notice that for any $G$ and any $T$, $(G, T)$ is a finite exact potential game with Rosenthal potential $\Phi(s) = \sum_{e \in E} \sum_{k=1}^{x_e(s)} f_T(\ell_e, k)$, so $(G, T)$ always admits at least one PNE.

Define:
- $P_d := \inf_{T} \sup_{G, \, s \in \mathrm{PNE}(G, T)} \frac{C(s)}{\mathrm{OPT}(G)}$, where the infimum runs over all local rules $T$ and the supremum runs over all instances $G$ and all PNEs $s$ of $(G, T)$.
- $Q_d := \sup_{G \in \mathcal{M}_d, \, s \in \mathrm{PNE}(G, 0)} \frac{C(s)}{\mathrm{OPT}(G)}$, where $\mathcal{M}_d$ is the subclass of instances in which every strategy of every player is a singleton ($\mathcal{S}_i = \{\{e\} : e \in E_i\}$ for a nonempty eligible machine set $E_i \subseteq E$) and all machines share a single latency polynomial $\ell \in \mathcal{L}_d$ (which may vary across instances, and necessarily $\ell \not\equiv 0$ since $\mathrm{OPT}(G) > 0$), and $T \equiv 0$ denotes the untolled rule.

**Theorem.** For every integer $d \ge 2$ (and in fact every $d \ge 1$), $P_d = Q_d$. Furthermore, the infimum $P_d$ is attained by a local rule $T^*$ that is linear in $\ell$, satisfies $T^*(\ell)(k) \ge 0$ for all $\ell \in \mathcal{L}_d$ and $k \in \mathbb{Z}_{\ge 1}$, and induces a nondecreasing effective cost $k \mapsto \ell(k) + T^*(\ell)(k)$.

## Argument

The proof is completely elementary and self-contained: it uses neither linear programming duality nor compactness, relying instead on (i) an explicit family of *exact-step-1* restricted identical-machine load-balancing games whose equilibria are invariant under **every** local rule $T$, (ii) a direct greedy dual recurrence defined at the supremum $L_j^*$ of those exact-step-1 ratios, and (iii) a convexity-based **Monotonization Lemma** that converts any unconstrained dual sequence into a nondecreasing one without worsening the bound.

### 1. Exact-step-1 ratios and finiteness

Fix an integer $j \in \{1, \dots, d\}$. For every integer $m \ge 1$ and every $m$-tuple of positive integers $\mathbf{y} = (y_0, y_1, \dots, y_{m-1}) \in \mathbb{Z}_{\ge 1}^m$, define positive rational weights $p_0(\mathbf{y}), \dots, p_m(\mathbf{y}) \in \mathbb{Q}_{>0}$ recursively by
$$p_0(\mathbf{y}) := 1, \qquad p_{k+1}(\mathbf{y}) := \frac{y_k}{k + 1} p_k(\mathbf{y}) \qquad (0 \le k \le m - 1).$$
Equivalently, $p_k(\mathbf{y}) = \frac{1}{k!} \prod_{r=0}^{k-1} y_r > 0$. Define the positive rational number
$$R_j(\mathbf{y}) := \frac{\sum_{k=0}^{m} k^{j+1} p_k(\mathbf{y})}{\sum_{k=0}^{m-1} y_k^{j+1} p_k(\mathbf{y})},$$
and set
$$L_j^* := \sup \big\{ R_j(\mathbf{y}) : m \ge 1, \, \mathbf{y} \in \mathbb{Z}_{\ge 1}^m \big\}, \qquad L^*_{\le d} := \max_{1 \le j \le d} L_j^*.$$

**Lemma 1 (Bounds and finiteness).** *For every integer $j \ge 1$, $1 \le L_j^* \le 2^{(j+1)^2}$.*

*Proof.* Taking $m = 1$ and $\mathbf{y} = (1)$ gives $p_0 = p_1 = 1$ and $R_j((1)) = (0^{j+1} + 1^{j+1}) / 1^{j+1} = 1$, so $L_j^* \ge 1$.

For the upper bound, define $b(k) := 2 k^j$ for $k \in \mathbb{Z}_{\ge 0}$ (so $b(0) = 0$). We claim that for all $k \in \mathbb{Z}_{\ge 0}$ and all $y \in \mathbb{Z}_{\ge 1}$,
$$k^{j+1} + y b(k+1) - k b(k) \le 2^{(j+1)^2} y^{j+1}. \tag{1}$$
Indeed, the left-hand side equals $2 y (k+1)^j - k^{j+1}$:
- If $k = 0$, it equals $2 y \le 2 y^{j+1} \le 2^{(j+1)^2} y^{j+1}$ since $y \ge 1$ and $(j+1)^2 \ge 4 > 1$.
- If $k \ge 1$, then $k + 1 \le 2k$, so $(k+1)^j \le 2^j k^j$ and the left-hand side is at most $2^{j+1} y k^j - k^{j+1} = k^j (2^{j+1} y - k)$. When $k \ge 2^{j+1} y$, this is nonpositive; when $1 \le k < 2^{j+1} y$, it is strictly less than $(2^{j+1} y)^j \cdot (2^{j+1} y) = 2^{(j+1)^2} y^{j+1}$.

Now let $m \ge 1$ and $\mathbf{y} = (y_0, \dots, y_{m-1}) \in \mathbb{Z}_{\ge 1}^m$, and write $p_k := p_k(\mathbf{y})$. Multiply $(1)$ evaluated at $(k, y_k)$ by $p_k > 0$ and sum over $k = 0, \dots, m - 1$:
$$\sum_{k=0}^{m-1} k^{j+1} p_k + \sum_{k=0}^{m-1} p_k \big( y_k b(k+1) - k b(k) \big) \le 2^{(j+1)^2} \sum_{k=0}^{m-1} y_k^{j+1} p_k.$$
Because $y_k p_k = (k+1) p_{k+1}$ for each $0 \le k \le m - 1$ and $0 \cdot p_0 b(0) = 0$, the second sum telescopes to
$$\sum_{k=0}^{m-1} \big( (k+1) p_{k+1} b(k+1) - k p_k b(k) \big) = m p_m b(m) = 2 m^{j+1} p_m \ge m^{j+1} p_m.$$
Adding this to $\sum_{k=0}^{m-1} k^{j+1} p_k$ gives $\sum_{k=0}^{m} k^{j+1} p_k \le 2^{(j+1)^2} \sum_{k=0}^{m-1} y_k^{j+1} p_k$, hence $R_j(\mathbf{y}) \le 2^{(j+1)^2}$. Taking the supremum over all $m$ and $\mathbf{y}$ proves $L_j^* \le 2^{(j+1)^2}$. $\square$

### 2. Universal lower bound: $L^*_{\le d} \le \min(P_d, Q_d)$

The key observation for the lower bound is that whenever a player in a restricted identical-machine load-balancing game chooses between a machine of current load $k$ and a machine of current load **exactly** $k - 1$, unilaterally deviating changes the destination load to $(k - 1) + 1 = k$. Hence the pre-deviation and post-deviation effective costs are identically $f_T(\ell, k) = f_T(\ell, k)$, making the equilibrium immune to **every** real-valued local toll rule $T$ (even non-monotone or negative ones).

**Lemma 2 (Universal exact-step-1 lower bound).** *For every $j \in \{1, \dots, d\}$, every $m \ge 1$, and every $\mathbf{y} = (y_0, \dots, y_{m-1}) \in \mathbb{Z}_{\ge 1}^m$, there exists a restricted identical-machine load-balancing instance $G \in \mathcal{M}_d$ (with shared latency $\ell_j(x) = x^j$ and strictly positive minimum social cost) and a strategy profile $s$ of $G$ such that:*
1. *$s$ is a pure Nash equilibrium of $(G, T)$ under **every** local rule $T$ (including $T \equiv 0$);*
2. *$C(s) / \mathrm{OPT}(G) \ge R_j(\mathbf{y})$.*

*Consequently, $L^*_{\le d} \le \min(P_d, Q_d)$.*

*Proof.* Set $M_k := m! \, p_k(\mathbf{y}) = \frac{m!}{k!} \prod_{r=0}^{k-1} y_r \in \mathbb{Z}_{\ge 1}$ for each $0 \le k \le m$. By definition of $p_k(\mathbf{y})$,
$$k M_k = y_{k-1} M_{k-1} \qquad \text{for every } k \in \{1, \dots, m\}. \tag{2}$$
Construct $G \in \mathcal{M}_d$ as follows:
- **Machines:** For each level $k \in \{0, 1, \dots, m\}$, introduce $M_k$ distinct machines $e_{k, 0}, \dots, e_{k, M_k - 1}$. Let $E$ be the union of these $\sum_{k=0}^m M_k \ge 2$ machines, all sharing latency $\ell_j(x) = x^j \in \mathcal{L}_d$.
- **Players and eligible sets:** For each $k \in \{1, \dots, m\}$ and each index $r \in \{0, 1, \dots, k M_k - 1\}$, write $a := \lfloor r / k \rfloor \in \{0, \dots, M_k - 1\}$ and $a' := \lfloor r / y_{k-1} \rfloor \in \{0, \dots, M_{k-1} - 1\}$ (valid by $(2)$). Create one player $i = (k, r)$ with eligible machine set $E_i := \{e_{k, a}, \, e_{k-1, a'}\}$. Note that $e_{k, a} \neq e_{k-1, a'}$ because they lie on distinct levels $k \neq k - 1$. The total player count is $n = \sum_{k=1}^m k M_k \ge M_1 \ge 1$.
- **Profiles $s$ and $s^*$:** Define $s_i := \{e_{k, a}\}$ and $s^*_i := \{e_{k-1, a'}\}$ for each player $i = (k, r)$.
  - As $r$ ranges over $\{0, \dots, k M_k - 1\}$, each $a \in \{0, \dots, M_k - 1\}$ occurs exactly $k$ times. Thus $x_{e_{k, a}}(s) = k$ for every $1 \le k \le m$ and $0 \le a < M_k$, while $x_{e_{0, a}}(s) = 0$ for every $0 \le a < M_0$.
  - Likewise, as $r$ ranges over $\{0, \dots, y_{k-1} M_{k-1} - 1\}$, each $a' \in \{0, \dots, M_{k-1} - 1\}$ occurs exactly $y_{k-1}$ times. Thus $x_{e_{k, a'}}(s^*) = y_k$ for every $0 \le k \le m - 1$ and $0 \le a' < M_k$, while $x_{e_{m, a}}(s^*) = 0$ for every $0 \le a < M_m$.

Check every requirement:
- **Strictly positive $\mathrm{OPT}(G)$:** For any profile $s'$ of $G$, every integer $x \ge 0$ satisfies $x^{j+1} \ge x$, so $C(s') = \sum_{e \in E} x_e(s')^{j+1} \ge \sum_{e \in E} x_e(s') = n \ge 1 > 0$. Thus $\mathrm{OPT}(G) \ge n > 0$.
- **Universal PNE:** Fix any local rule $T$. In profile $s$, player $i = (k, r)$ uses $e_{k, a}$ (load $k$) at effective cost $f_T(\ell_j, k)$. Player $i$'s unique alternative is $e_{k-1, a'} \neq e_{k, a}$, which has load $k - 1$ in $s$; unilaterally deviating to $e_{k-1, a'}$ produces load $(k - 1) + 1 = k$ and identical effective cost $f_T(\ell_j, k)$. Hence no strictly profitable unilateral deviation exists, so $s \in \mathrm{PNE}(G, T)$.
- **Ratio:** Using $0 < \mathrm{OPT}(G) \le C(s^*)$,
  $$\frac{C(s)}{\mathrm{OPT}(G)} \ge \frac{C(s)}{C(s^*)} = \frac{\sum_{k=0}^{m} M_k k^{j+1}}{\sum_{k=0}^{m-1} M_k y_k^{j+1}} = \frac{m! \sum_{k=0}^{m} k^{j+1} p_k(\mathbf{y})}{m! \sum_{k=0}^{m-1} y_k^{j+1} p_k(\mathbf{y})} = R_j(\mathbf{y}).$$

Taking the supremum over all $m \ge 1$ and $\mathbf{y} \in \mathbb{Z}_{\ge 1}^m$, then maximizing over $j \in \{1, \dots, d\}$, yields $\sup_{G, s \in \mathrm{PNE}(G, T)} C(s)/\mathrm{OPT}(G) \ge L^*_{\le d}$ for every local rule $T$ (hence $P_d \ge L^*_{\le d}$ upon taking $\inf_T$), and $T \equiv 0$ immediately yields $Q_d \ge L^*_{\le d}$. $\square$

### 3. Greedy dual sequence at $\rho = L_j^*$

We now construct an exact smoothness dual for each monomial $\ell_j(x) = x^j$ ($1 \le j \le d$) directly at $\rho = L_j^*$, with zero appeal to LP duality or limiting arguments.

**Lemma 3 (Greedy dual function).** *Fix $j \in \{1, \dots, d\}$. Define $c_j : \mathbb{Z}_{\ge 0} \to \mathbb{R}$ recursively by $c_j(0) := 0$ and, for each $k \in \mathbb{Z}_{\ge 0}$,*
$$c_j(k + 1) := \inf_{y \in \mathbb{Z}_{\ge 1}} \frac{L_j^* y^{j+1} + k c_j(k) - k^{j+1}}{y}. \tag{3}$$
*Then:*
1. *For every $k \in \mathbb{Z}_{\ge 0}$, $c_j(k) \in \mathbb{R}$ is well-defined and the infimum in $(3)$ is attained at some $y_k \in \mathbb{Z}_{\ge 1}$.*
2. *For every $m \in \mathbb{Z}_{\ge 1}$, $c_j(m) \ge m^j$.*
3. *For every $k \in \mathbb{Z}_{\ge 0}$ and every $y \in \mathbb{Z}_{\ge 0}$,*
   $$k^{j+1} + y c_j(k + 1) - k c_j(k) \le L_j^* y^{j+1}. \tag{4}$$

*Proof.*
1. Proceed by induction on $k \ge 0$. For $k = 0$, $c_j(0) = 0 \in \mathbb{R}$. Given $c_j(k) \in \mathbb{R}$, set $g_k(y) := L_j^* y^j + \frac{k c_j(k) - k^{j+1}}{y}$ for $y \in \mathbb{Z}_{\ge 1}$. By Lemma 1, $L_j^* \ge 1$, and $j \ge 1$. Choose an integer $Y_k \ge 1$ with $Y_k > |g_k(1)| + |k c_j(k) - k^{j+1}|$. Then for every integer $y \ge Y_k$,
   $$g_k(y) \ge y - \frac{|k c_j(k) - k^{j+1}|}{y} \ge y - |k c_j(k) - k^{j+1}| > |g_k(1)| \ge g_k(1).$$
   Hence $\inf_{y \in \mathbb{Z}_{\ge 1}} g_k(y) = \min_{1 \le y \le Y_k} g_k(y)$ is finite and attained at some $y_k \in \{1, \dots, Y_k\}$.
2. Choose a minimizer $y_k \in \mathbb{Z}_{\ge 1}$ for each $k \ge 0$ from (1), so that
   $$k^{j+1} + y_k c_j(k + 1) - k c_j(k) = L_j^* y_k^{j+1} \qquad (\forall k \ge 0).$$
   Fix any integer $m \ge 1$, let $\mathbf{y} := (y_0, \dots, y_{m-1}) \in \mathbb{Z}_{\ge 1}^m$, and write $p_k := p_k(\mathbf{y}) > 0$ ($0 \le k \le m$). Multiplying the $k$-th equality by $p_k$ and summing over $k = 0, \dots, m - 1$ gives
   $$\sum_{k=0}^{m-1} k^{j+1} p_k + \sum_{k=0}^{m-1} p_k \big( y_k c_j(k + 1) - k c_j(k) \big) = L_j^* \sum_{k=0}^{m-1} y_k^{j+1} p_k.$$
   Since $y_k p_k = (k + 1) p_{k+1}$ and $0 \cdot p_0 c_j(0) = 0$, the second sum on the left telescopes to $m p_m c_j(m)$. On the other hand, by definition of $L_j^*$ as the supremum of $R_j$,
   $$L_j^* \sum_{k=0}^{m-1} y_k^{j+1} p_k \ge \sum_{k=0}^{m} k^{j+1} p_k = \sum_{k=0}^{m-1} k^{j+1} p_k + m^{j+1} p_m.$$
   Comparing the two relations yields $m p_m c_j(m) \ge m^{j+1} p_m$. Dividing by $m p_m > 0$ gives $c_j(m) \ge m^j$.
3. Fix $k, y \in \mathbb{Z}_{\ge 0}$.
   - If $y = 0$ and $k = 0$, both sides of $(4)$ vanish.
   - If $y = 0$ and $k \ge 1$, part (2) gives $k^{j+1} - k c_j(k) \le k^{j+1} - k \cdot k^j = 0 = L_j^* \cdot 0^{j+1}$.
   - If $y \ge 1$, $(3)$ gives $c_j(k + 1) \le (L_j^* y^{j+1} + k c_j(k) - k^{j+1}) / y$, and multiplying by $y > 0$ yields $(4)$. $\square$

### 4. Monotonization Lemma

To handle overlapping strategies $s_i \cap s^*_i \neq \emptyset$ in general congestion games—and to ensure untolled equilibria of identical-machine load balancing remain equilibria under $T^*$—we need a **nondecreasing** dual sequence $\tilde{c}_j$. Rather than analyzing whether the greedy sequence $c_j$ is already monotone, the following elementary convexity lemma turns *any* solution of $(4)$ into a nondecreasing solution with the **exact same** constant $\rho$.

**Lemma 4 (Monotonization Lemma).** *Fix an integer $j \ge 1$ and $\rho > 0$. Suppose $c : \mathbb{Z}_{\ge 0} \to \mathbb{R}$ satisfies $c(0) = 0$ and*
$$k^{j+1} + y c(k + 1) - k c(k) \le \rho y^{j+1} \qquad \forall k, y \in \mathbb{Z}_{\ge 0}. \tag{5}$$
*Then $\tilde{c}(k) := \min_{m \ge k} c(m)$ ($k \in \mathbb{Z}_{\ge 0}$) is well-defined, nondecreasing, satisfies $\tilde{c}(0) = 0$ and $\tilde{c}(k) \ge k^j$ for all $k \ge 1$, and also satisfies $(5)$ for all $k, y \in \mathbb{Z}_{\ge 0}$.*

*Proof.* Setting $y = 0$ in $(5)$ yields $k^{j+1} - k c(k) \le 0$, hence $c(k) \ge k^j$ for all $k \ge 1$. For any fixed $k \in \mathbb{Z}_{\ge 0}$, every integer $m > \max(k, c(k))$ satisfies $m \ge 1$ and $c(m) \ge m^j \ge m > c(k)$, so the infimum of $\{c(m) : m \ge k\}$ is attained on the finite set $\{m \in \mathbb{Z} : k \le m \le \max(k, \lfloor c(k) \rfloor) + 1\}$. Thus $\tilde{c}(k) = \min_{m \ge k} c(m)$ is well-defined.

Clearly:
- $\tilde{c}(0) = 0$, because $c(0) = 0$ and $c(m) \ge m^j \ge 1 > 0$ for all $m \ge 1$;
- $\tilde{c}(k) \ge k^j \ge 1$ for all $k \ge 1$, because $c(m) \ge m^j \ge k^j$ for all $m \ge k$;
- $\tilde{c}(k) \le \tilde{c}(k + 1)$ for all $k \ge 0$, because $\{m \in \mathbb{Z} : m \ge k + 1\} \subseteq \{m \in \mathbb{Z} : m \ge k\}$.

Now fix arbitrary $k, y \in \mathbb{Z}_{\ge 0}$. We verify $k^{j+1} + y \tilde{c}(k + 1) - k \tilde{c}(k) \le \rho y^{j+1}$ by splitting into two cases:

- **Case 1: $\tilde{c}(k) = c(k)$.** Since $\tilde{c}(k + 1) = \min_{m \ge k + 1} c(m) \le c(k + 1)$ and $y \ge 0$,
  $$k^{j+1} + y \tilde{c}(k + 1) - k \tilde{c}(k) \le k^{j+1} + y c(k + 1) - k c(k) \le \rho y^{j+1}.$$

- **Case 2: $\tilde{c}(k) < c(k)$.** Since $\tilde{c}(0) = c(0) = 0$, we must have $k \ge 1$. Let $m^* \ge k$ attain $\tilde{c}(k) = c(m^*)$. Because $c(m^*) = \tilde{c}(k) < c(k)$, we have $m^* \ge k + 1$. Consequently:
  1. $\tilde{c}(k + 1) = \min_{m \ge k + 1} c(m) = c(m^*) = \tilde{c}(k)$;
  2. $c(m^* + 1) \ge \min_{m \ge k} c(m) = \tilde{c}(k)$.

  Next, consider the finite set $S := \{r \in \{0, 1, \dots, k - 1\} : c(r) \le \tilde{c}(k)\}$. Since $k \ge 1$ and $c(0) = 0 < 1 \le k^j \le \tilde{c}(k)$, we have $0 \in S$, so $S$ is nonempty. Let $r^* := \max S \in \{0, 1, \dots, k - 1\}$. Then $c(r^*) \le \tilde{c}(k)$, and $c(r^* + 1) > \tilde{c}(k)$ (if $r^* + 1 \le k - 1$ this follows from maximality of $r^*$; if $r^* + 1 = k$ this is the Case 2 hypothesis $c(k) > \tilde{c}(k)$).

  Define $h : 0, \infty) \to \mathbb{R}$ by
  $$h(x) := x^{j+1} + (y - x) \tilde{c}(k).$$
  Because $j \ge 1$, $h''(x) = j(j + 1) x^{j - 1} \ge 0$ on $[0, \infty)$, so $h$ is convex on $[0, \infty)$. Since $0 \le r^* < k < m^*$, $k$ is a convex combination of $r^*$ and $m^*$, so $h(k) \le \max\{h(r^*), h(m^*)\}$. Evaluating both endpoints using $y \ge 0$, $r^* \ge 0$, and $(5)$:
  - At $x = r^*$, since $\tilde{c}(k) < c(r^* + 1)$ and $c(r^*) \le \tilde{c}(k)$,
    $$h(r^*) = (r^*)^{j+1} + y \tilde{c}(k) - r^* \tilde{c}(k) \le (r^*)^{j+1} + y c(r^* + 1) - r^* c(r^*) \le \rho y^{j+1}.$$
  - At $x = m^*$, since $\tilde{c}(k) \le c(m^* + 1)$ and $\tilde{c}(k) = c(m^*)$,
    $$h(m^*) = (m^*)^{j+1} + y \tilde{c}(k) - m^* \tilde{c}(k) \le (m^*)^{j+1} + y c(m^* + 1) - m^* c(m^*) \le \rho y^{j+1}.$$

  Because $\tilde{c}(k + 1) = \tilde{c}(k)$, we conclude
  $$k^{j+1} + y \tilde{c}(k + 1) - k \tilde{c}(k) = h(k) \le \max\{h(r^*), h(m^*)\} \le \rho y^{j+1}. \quad \square$$

### 5. Proof of the Main Theorem: $\max(P_d, Q_d) \le L^*_{\le d}$ and $P_d = Q_d$

For each $j \in \{1, \dots, d\}$, apply Lemma 4 to the greedy dual function $c_j$ from Lemma 3 (with $\rho = L_j^*$) to obtain a nondecreasing function $\tilde{c}_j : \mathbb{Z}_{\ge 0} \to \mathbb{R}_{\ge 0}$ with $\tilde{c}_j(0) = 0$, $\tilde{c}_j(k) \ge k^j$ for $k \ge 1$, and
$$k^{j+1} + y \tilde{c}_j(k + 1) - k \tilde{c}_j(k) \le L_j^* y^{j+1} \le L^*_{\le d} y^{j+1} \qquad \forall k, y \in \mathbb{Z}_{\ge 0}. \tag{6}$$
For $j = 0$, define $\tilde{c}_0(0) := 0$ and $\tilde{c}_0(k) := 1$ for $k \ge 1$. Then $\tilde{c}_0$ is nondecreasing, $\tilde{c}_0(k) = 1 = \ell_0(k)$ for $k \ge 1$, and for all $k, y \in \mathbb{Z}_{\ge 0}$,
$$k \ell_0(k) + y \tilde{c}_0(k + 1) - k \tilde{c}_0(k) = y \le L^*_{\le d} y = L^*_{\le d} \cdot y \ell_0(y) \tag{7}$$
(for $k = 0$, the left-hand side is $0 + y \cdot 1 - 0 = y$; for $k \ge 1$, it is $k + y - k = y$; and $L^*_{\le d} \ge 1$ by Lemma 1).

Now define the local rule $T^*$ on $\mathcal{L}_d$ as follows: for each $\ell(x) = \sum_{j=0}^d a_j \ell_j(x) \in \mathcal{L}_d$ (with uniquely determined $a_0, \dots, a_d \ge 0$), set
$$c^*(\ell)(k) := \sum_{j=0}^d a_j \tilde{c}_j(k) \quad (k \in \mathbb{Z}_{\ge 0}), \qquad T^*(\ell)(k) := c^*(\ell)(k) - \ell(k) \quad (k \in \mathbb{Z}_{\ge 1}).$$
Then $c^*(\ell)(0) = 0$, the effective cost under $T^*$ is $f_{T^*}(\ell, k) = \ell(k) + T^*(\ell)(k) = c^*(\ell)(k)$ for all $k \ge 1$, and:
- $T^*(\ell)(k) = \sum_{j=0}^d a_j (\tilde{c}_j(k) - \ell_j(k)) \ge 0$ for all $k \ge 1$ (nonnegative tolls; in particular $T^*(0)(k) = 0$);
- $k \mapsto c^*(\ell)(k)$ is nondecreasing on $\mathbb{Z}_{\ge 0}$ (as a nonnegative linear combination of nondecreasing functions);
- multiplying $(6)$ and $(7)$ by $a_j \ge 0$ and summing over $j = 0, \dots, d$ yields
  $$k \ell(k) + y c^*(\ell)(k + 1) - k c^*(\ell)(k) \le L^*_{\le d} \cdot y \ell(y) \qquad \forall \ell \in \mathcal{L}_d, \; \forall k, y \in \mathbb{Z}_{\ge 0}. \tag{8}$$

**Upper bound $P_d \le L^*_{\le d}$ (attained by $T^*$):** Let $G$ be any instance (with $\mathrm{OPT}(G) > 0$), let $s^*$ be a strategy profile minimizing social cost ($C(s^*) = \mathrm{OPT}(G) > 0$), and let $s \in \mathrm{PNE}(G, T^*)$. Write $x_e := x_e(s)$ and $y_e := x_e(s^*)$ for each $e \in E$. For every player $i \in N$, since unilaterally deviating from $s_i$ to $s^*_i$ is not strictly profitable,
$$\sum_{e \in s_i} c^*(\ell_e)(x_e) \le \sum_{e \in s^*_i \cap s_i} c^*(\ell_e)(x_e) + \sum_{e \in s^*_i \setminus s_i} c^*(\ell_e)(x_e + 1) \le \sum_{e \in s^*_i} c^*(\ell_e)(x_e + 1),$$
where the second inequality uses the monotonicity of $c^*(\ell_e)$ on $\mathbb{Z}_{\ge 1}$ (noting $x_e \ge 1$ whenever $e \in s^*_i \cap s_i$). Summing over all $i \in N$ and interchanging the order of summation (using $0 \cdot c^*(\ell_e)(0) = 0$) gives
$$\sum_{e \in E} x_e c^*(\ell_e)(x_e) \le \sum_{e \in E} y_e c^*(\ell_e)(x_e + 1), \qquad \text{i.e.,} \qquad \sum_{e \in E} \big( y_e c^*(\ell_e)(x_e + 1) - x_e c^*(\ell_e)(x_e) \big) \ge 0.$$
Adding this nonnegative quantity to $C(s)$ and applying $(8)$ resource-by-resource gives
$$C(s) = \sum_{e \in E} x_e \ell_e(x_e) \le \sum_{e \in E} \big( x_e \ell_e(x_e) + y_e c^*(\ell_e)(x_e + 1) - x_e c^*(\ell_e)(x_e) \big) \le L^*_{\le d} \sum_{e \in E} y_e \ell_e(y_e) = L^*_{\le d} \, \mathrm{OPT}(G).$$
Dividing by $\mathrm{OPT}(G) > 0$ yields $C(s)/\mathrm{OPT}(G) \le L^*_{\le d}$. Since $G$ and $s$ were arbitrary, $P_d \le \sup_{G, s \in \mathrm{PNE}(G, T^*)} C(s)/\mathrm{OPT}(G) \le L^*_{\le d}$.

**Upper bound $Q_d \le L^*_{\le d}$:** Let $G \in \mathcal{M}_d$ have shared latency $\ell \in \mathcal{L}_d$ and $\mathrm{OPT}(G) > 0$, and let $s \in \mathrm{PNE}(G, 0)$ be an untolled PNE.
- Since $\mathrm{OPT}(G) > 0$, $\ell \not\equiv 0$.
- If $\ell$ is a positive constant ($\ell(x) \equiv a_0 > 0$), then every profile has social cost $|N| a_0$, so $C(s)/\mathrm{OPT}(G) = 1 \le L^*_{\le d}$.
- If $\ell$ is non-constant, then at least one coefficient $a_j$ ($j \ge 1$) is strictly positive, so $\ell$ is strictly increasing on $\mathbb{Z}_{\ge 1}$. Hence for every player $i \in N$ with $s_i = \{e\}$ and every eligible machine $e' \in E_i \setminus \{e\}$, the untolled equilibrium condition $\ell(x_e(s)) \le \ell(x_{e'}(s) + 1)$ implies $x_e(s) \le x_{e'}(s) + 1$. Since $c^*(\ell)$ is nondecreasing on $\mathbb{Z}_{\ge 1}$, this implies $c^*(\ell)(x_e(s)) \le c^*(\ell)(x_{e'}(s) + 1)$. Thus $s \in \mathrm{PNE}(G, T^*)$, and by the upper bound just proved for $T^*$, $C(s)/\mathrm{OPT}(G) \le L^*_{\le d}$.

Taking the supremum over $G \in \mathcal{M}_d$ and $s \in \mathrm{PNE}(G, 0)$ gives $Q_d \le L^*_{\le d}$.

**Conclusion:** Combining Lemma 2 with the two upper bounds yields
$$L^*_{\le d} \le \min(P_d, Q_d) \le \max(P_d, Q_d) \le L^*_{\le d},$$
so $P_d = Q_d = L^*_{\le d}$, with the infimum $P_d$ attained by $T^*$. $\square$

## Adversarial checks

Every potential loophole and boundary condition was audited both analytically and computationally in exact rational arithmetic (`fractions.Fraction`) in [verify.py (exit code `0`):

1. **Arbitrary real / negative / non-monotone / discontinuous local rules $T$:** A natural concern is whether a non-monotone or negative local toll rule $T$ might break restricted identical-machine load-balancing equilibria and beat $Q_d$. Lemma 2 closes this completely: in every exact-step-1 instance, each player's unique alternative machine has load $k - 1$, so deviating yields load $k$ and identical effective cost $f_T(\ell_j, k) = f_T(\ell_j, k)$, regardless of $T$. In `verify.py` (Test 1), we explicitly instantiate every machine and every player for $d = 2$ ($m = 8$, $6{,}886$ machines, $7{,}050$ players, exact ratio $6803/1340 \approx 5.07686567 > B_3 = 5$) and $d = 3$ ($m = 7$, $6{,}855$ machines, $6{,}881$ players, exact ratio $15797/1039 \approx 15.20404235 > B_4 = 15$) and verify player-by-player that $s$ has zero strictly profitable unilateral deviations under five rules: untolled ($T \equiv 0$), marginal-like ($T = d k^d$), strongly negative ($T = -1000 k^5 - 7$), wildly oscillating ($T = (-1)^k 10^6 k!$), and strictly decreasing effective cost ($f(k) = 1/k^3$).
2. **Globally certified exact rational brackets for $d = 1, 2, 3, 4$:** In `verify.py` (Test 2), we certify exact `Fraction` lower bounds (via explicit exact-step-1 sequences of length $m = 25$) and exact **globally valid** `Fraction` upper bounds (running exact greedy steps up to $K_{\mathrm{splice}}$ via exact discrete convexity of $g_k(y) = \bar{\rho} y^d + B/y$, then splicing to $\bar{c}_d(k) = (d + 1) k^d$ for all $k \ge K_{\mathrm{splice}}$ and certifying the infinite tail for all $k \ge K_{\mathrm{splice}}, y \ge 0$ via AM-GM with $\gamma^{d(d+1)} = (1 + 1/K_{\mathrm{splice}})^{d(d+1)} \le \bar{\rho}$):
   - $d = 1$: $P_1 = Q_1 = L_1^* \in [2.0120669484,\; 2.0120669590]$ (gap $1.06 \times 10^{-8}$, $K_{\mathrm{splice}} = 22$, reproducing the known linear value $\approx 2.012067$);
   - $d = 2$: $P_2 = Q_2 = L_2^* \in [5.1009742287,\; 5.1009742400]$ (gap $1.13 \times 10^{-8}$, $K_{\mathrm{splice}} = 25$);
   - $d = 3$: $P_3 = Q_3 = L_3^* \in [15.5508523047,\; 15.5508523190]$ (gap $1.43 \times 10^{-8}$, $K_{\mathrm{splice}} = 27$);
   - $d = 4$: $P_4 = Q_4 = L_4^* \in [55.4517543345,\; 55.4517544010]$ (gap $6.65 \times 10^{-8}$, $K_{\mathrm{splice}} = 29$).
   Notice that the brackets are pairwise disjoint, rigorously proving $L_1^* < L_2^* < L_3^* < L_4^*$ (hence $P_d = Q_d = L_d^*$ for $d \le 4$), and strictly exceed the Poisson(1) Bell numbers $B_{d+1} = 2, 5, 15, 52$.
3. **Necessity and adversarial testing of the Monotonization Lemma:** Without monotonicity of $c^*(\ell_e)$, overlapping strategies $s_i \cap s^*_i \neq \emptyset$ could violate $c^*(\ell_e)(x_e) \le c^*(\ell_e)(x_e + 1)$ and untolled identical-machine PNEs might cease to be PNEs under $T^*$. Moreover, finite-horizon greedy duals do exhibit non-monotonicity near the cutoff. In `verify.py` (Test 4), we inject deliberate single-step and two-step valleys ($c(4) > c(5) > c(6)$ and $c(8) > c(9)$) into feasible dual sequences for $d = 1, 2, 3$, verify feasibility of the non-monotone sequences, apply $\tilde{c}(k) = \min_{m \ge k} c(m)$, and verify every Case 2 convexity endpoint $r^* < k < m^*$ and inequality $(5)$ in exact arithmetic.
4. **Zero latency, constant latency, mixed polynomials, and overlapping strategies:** Zero-latency resources ($\ell_e \equiv 0$) are assigned $T^*(0)(k) = 0$ and contribute $0$ to both sides of $(8)$; instances with $\mathrm{OPT}(G) = 0$ (including identical-machine games with shared $\ell \equiv 0$) are excluded by the problem statement. Constant latencies ($\ell(x) \equiv a_0 > 0$) receive $T^*(\ell)(k) = 0$ and always have ratio $1 \le L^*_{\le d}$. Mixed polynomials in $Q_d$ cannot exceed $\max_{1 \le j \le d} L_j^*$ because $(8)$ is additive in the nonnegative coefficients $a_j$. Test 5 of `verify.py` confirms all of these in exact arithmetic, including exhaustive PNE enumeration on an overlapping degree-$\le 3$ multi-resource game containing a zero-latency resource (2 PNEs, both overlapping with OPT, max ratio $7/4 \le \overline{\rho}_3$) and an asymmetric mixed-latency ($\ell(x) = 3 x^2 + 2 x + 5$) identical-machine load-balancing game (13 untolled PNEs, all remaining PNEs under $T^*$, max ratio $83/52 \approx 1.596154 \le \overline{\rho}_2$).
5. **Non-vacuity of PNEs:** Because every atomic congestion game with arbitrary real effective costs $f_T(\ell_e, k)$ is a finite exact potential game (Rosenthal potential), every instance has at least one PNE under every local rule $T$, so the supremum in $P_d$ is never vacuous.
6. **Non-dependence on monotonicity of $L_j^*$ in $j$:** Defining $L^*_{\le d} := \max_{1 \le j \le d} L_j^*$ completely avoids needing a general proof that $L_1^* \le L_2^* \le \dots \le L_d^*$ for all $d$, keeping the proof minimal and watertight.

## Lean plan

Because the proof eliminates LP duality, compactness, and diagonalization, every step translates cleanly to Lean 4 + Mathlib using only finite sets, `Nat`/`Rat`/`Real`, `ConvexOn`, and `sSup`/`csSup`:

1. **Core data structures (`CongestionGame`, `LocalRule`, `IsPNE`, `P_d`, `Q_d`):**
   - Represent $\mathcal{L}_d$ as `Fin (d + 1) → NNReal` (identifying a polynomial directly with its unique nonnegative coefficient vector; add a short auxiliary lemma `poly_coeffs_unique` showing evaluation on `ℕ+` is injective on `Polynomial ℝ` of degree $\le d$).
   - Define `CongestionGame d` with finite `Player` (`Nonempty`), finite `Resource`, nonempty strategy sets of nonempty `Finset Resource`, latency assignment `Resource → Poly d`, load `load s e : ℕ`, social cost `socialCost s : ℝ`, and `optCost_pos : 0 < optCost G`.
   - Define `RestrictedLoadBalancing d` as the subtype where every strategy has cardinality $1$ and all resources share one `ℓ : Poly d`.
   - Define `LocalRule d := Poly d → ℕ+ → ℝ`, `IsPNE G T s`, `P d := sInf ...`, and `Q d := sSup ...`.
2. **Lemma 1 (`exact_step1_ratio_bddAbove`):**
   - Define `pWeight (y : Fin m → ℕ+) : Fin (m + 1) → ℚ` recursively via `pWeight_zero` and `pWeight_succ`, plus `ratioR (j : ℕ+) (y : Fin m → ℕ+) : ℝ` and `L_star j := sSup ...`.
   - Prove `crude_bound : ∀ k y, k^(j+1) + y * (2 * (k+1)^j) - k * (2 * k^j) ≤ 2^((j+1)^2) * y^(j+1)` by `nlinarith`/`pow_le_pow_left` on the case split `k = 0`, `k ≥ 2^(j+1) * y`, `1 ≤ k < 2^(j+1) * y`.
   - Sum over `Fin m` using `Finset.sum_range_sub` (telescoping identity with `y k * p k = (k + 1) * p (k + 1)`) to prove `1 ≤ L_star j` and `BddAbove` with upper bound `2^((j+1)^2)`.
3. **Lemma 2 (`L_star_le_min_P_Q`):**
   - Given `y : Fin m → ℕ+`, set `M k : ℕ := m.factorial * ...` (proved directly in `ℕ` using `Nat.factorial_mul_...` and `(k + 1) * M (k + 1) = y k * M k`).
   - Construct the explicit game on `Sigma (fun k : Fin (m + 1) => Fin (M k))` machines and `Sigma (fun k : Fin m => Fin ((k.1 + 1) * M k.succ))` players with `div` indexing (`r / (k + 1)` and `r / y k`).
   - Verify load counts (`Finset.card_filter` on `div` fibers), `optCost ≥ card Player > 0`, universal PNE (`le_refl (f_T ℓ_j (k + 1))`), and ratio $\ge R_j(\mathbf{y})$, then apply `csSup_le` / `le_csInf`.
4. **Lemma 3 (`greedy_dual_exists`):**
   - Define `c_j : ℕ → ℝ` by `Nat.rec` using `sInf` on `Set.range (g_k)` and prove attainment via `Finset.exists_min_image` on `Finset.Icc 1 Y_k`.
   - Extract a minimizer sequence `y : ℕ → ℕ+` using `Classical.choose`, telescope the `Fin m` sum identically to Lemma 1, compare with `le_csSup` for `L_star j`, and cancel `m * p m > 0` to prove `m^j ≤ c_j m` and inequality `(4)`.
5. **Lemma 4 (`monotonize_dual`):**
   - Define `c_tilde k := sInf (c '' Set.Ici k)` and prove attainment on `Finset.Icc k (max k ⌈c k⌉₊ + 1)` using `m^j ≤ c m`.
   - Prove `Monotone c_tilde`, `c_tilde 0 = 0`, and split on `c_tilde k = c k` vs `c_tilde k < c k`.
   - In Case 2, obtain `m_star` from attainment and `r_star := Finset.max' ...` on `Finset.filter (fun r => c r ≤ c_tilde k) (Finset.range k)`.
   - Apply `convexOn_pow (j + 1)` (from `Mathlib.Analysis.Convex.SpecificFunctions.Pow`) plus linearity of `(y - x) * c_tilde k` to conclude `h k ≤ max (h r_star) (h m_star) ≤ ρ * y^(j+1)`.
6. **Main Theorem (`P_eq_Q`):**
   - Define `T_star` linearly from `c_tilde 0, ..., c_tilde d`.
   - Prove resource-level smoothness `(8)` by `Finset.sum_le_sum`, then sum the player PNE inequality using `Finset.sum_comm` and `Monotone (c_star ℓ_e)` to obtain `P d ≤ L_le_d`.
   - For `Q d ≤ L_le_d`, split on constant vs non-constant `ℓ`; in the non-constant case use `StrictMono` of `ℓ` on `ℕ+` to show `s ∈ PNE(G, 0) → s ∈ PNE(G, T_star)`.
   - Conclude `P d = Q d` by `le_antisymm` against Lemma 2.
