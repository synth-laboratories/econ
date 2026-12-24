# Blind Reader Comprehension Response — FE274

## 1. Games, local toll rules, equilibrium ratios, and permitted/excluded instances

Fix $d \ge 2$ (the result also holds for $d \ge 1$).

- **General games (for $P_d$):** Finite atomic unweighted congestion games. A finite set of unit-weight players each chooses a nonempty subset $s_i \subseteq E$ of resources. Each resource $e \in E$ has a latency polynomial $\ell_e(x) = \sum_{j=0}^d a_j x^j$ of degree at most $d$ that is nonnegative (allowing the zero polynomial). The one-pager uses nonnegative coefficients $a_j \ge 0$ (which underlies the nonnegativity of $T^*$, monotonicity of $c^*(\ell)$, and strict monotonicity of non-constant polynomials on $\mathbb{Z}_{\ge 1}$).
- **Restricted games (for $Q_d$):** Untolled identical-machine (eligible-machine) load-balancing games within the same class: each player picks a *single* eligible machine (a singleton subset), all machines share *one* common degree-$\le d$ latency polynomial $\ell$, and no tolls are applied (equivalently $T \equiv 0$).
- **Permitted vs. excluded instances:**
  - *Permitted:* Finite sets of unit-weight players, nonempty strategy subsets, degree-$\le d$ latency polynomials with nonnegative coefficients (including constant latencies and zero-latency resources), provided the game satisfies $\mathrm{OPT}(G) > 0$.
  - *Excluded:* Instances with $\mathrm{OPT}(G) = 0$ (for example, in $Q_d$, the constant zero latency polynomial shared by all machines). Outside the model are infinite populations, weighted players, empty strategy sets, negative-coefficient polynomials, and polynomials of degree $> d$.
- **Allowable local toll rules:** A local rule $T$ maps each latency polynomial $\ell$ in the class and each positive integer load $k \in \mathbb{Z}_{\ge 1}$ to a real number $T(\ell)(k) \in \mathbb{R}$, independent of the instance (game structure/other resources) and population. Arbitrary real values are allowed—including negative and non-monotone tolls.
- **Equilibrium behavior and ratios:** Under a rule $T$, each player minimizes total effective cost (latency plus toll) evaluated at the resulting loads, $\sum_{e \in s_i}(\ell_e(x_e(s)) + T(\ell_e)(x_e(s)))$. The equilibrium ratio of a pure Nash equilibrium $s$ is $C(s)/\mathrm{OPT}(G)$, where social cost $C(s) = \sum_e x_e(s)\ell_e(x_e(s))$ **excludes tolls**.
  - $P_d$ is the infimum over all allowable local real-valued rules $T$ of the worst-case equilibrium ratio across all permitted general games.
  - $Q_d$ is the worst-case untolled equilibrium ratio across all permitted restricted single-machine, shared-polynomial games.

## 2. Exact-step-1 lower bound construction

For any $1 \le j \le d$, $m \ge 1$, and $\mathbf{y} = (y_0, \dots, y_{m-1}) \in \mathbb{Z}_{\ge 1}^m$, define $p_0 = 1$ and $p_{k+1} = \frac{y_k}{k+1} p_k$, so $M_k = m!\,p_k = \frac{m!}{k!} \prod_{t=0}^{k-1} y_t \in \mathbb{Z}_{\ge 1}$ for $0 \le k \le m$ and $k M_k = y_{k-1} M_{k-1}$ for $1 \le k \le m$. Place $M_k$ machines at level $k$, all carrying the single latency $\ell_j(x) = x^j$. Pair players between consecutive levels so that in profile $s$ every machine at level $k$ has load $k$ (giving $k M_k$ players at level $k$ for $1 \le k \le m$, and load $0$ at level $0$), and each player's unique alternative is a machine at level $k-1$ whose load in $s$ is **exactly** $k-1$ (with $y_{k-1}$ players paired to each level-$(k-1)$ machine, matching $y_{k-1} M_{k-1} = k M_k$). In the comparison profile $s^*$, every player switches to its alternative, giving load $y_k$ on level $k$ ($0 \le k \le m-1$) and load $0$ on level $m$.

- **Why $s$ is a pure Nash equilibrium under every real-valued local rule $T$:** Every player in $s$ sits on a level-$k$ machine ($1 \le k \le m$) with load $k$ and effective cost $\ell_j(k) + T(\ell_j)(k)$. Its only possible deviation is to its unique alternative machine at level $k-1$, which currently has load exactly $k-1$. Moving there raises that machine's load to $(k-1) + 1 = k$. Because all machines share the same polynomial $\ell_j$ and $T$ is a local rule depending only on $(\ell_j, \text{load})$, the player's effective cost after deviating is again $\ell_j(k) + T(\ell_j)(k)$—identically equal to its current cost. The net gain from deviating is $0$ regardless of the values of $T$, so even negative or non-monotone rules cannot break $s$ as a pure Nash equilibrium.
- **Why $\mathrm{OPT}(G) > 0$:** Every player chooses one machine, and for any integer load $x \ge 0$ and $j \ge 1$, the latency cost contribution satisfies $x \ell_j(x) = x^{j+1} \ge x$. Summing over all machines shows every strategy profile has social cost at least the player count $n = \sum_{k=1}^m k M_k \ge 1$ (since $m \ge 1$ and $M_k \ge 1$). Hence $\mathrm{OPT}(G) \ge n \ge 1 > 0$.
- **Resulting inequality:** The construction uses single eligible machines and one shared latency $\ell_j$ (of degree $j \le d$), so it belongs to both the $P_d$ class (for every local rule $T$) and the $Q_d$ class (for the special case $T \equiv 0$). Since $C(s) = m! \sum_{k=0}^m k^{j+1} p_k$, $C(s^*) = m! \sum_{k=0}^{m-1} y_k^{j+1} p_k$, and $0 < \mathrm{OPT}(G) \le C(s^*)$,
  $$\frac{C(s)}{\mathrm{OPT}(G)} \ge \frac{C(s)}{C(s^*)} = R_j(\mathbf{y}).$$
  Taking the supremum over all $m \ge 1$ and $\mathbf{y} \in \mathbb{Z}_{\ge 1}^m$ gives $L_j^* \le P_d$ (uniformly over all $T$, hence also for the infimum) and $L_j^* \le Q_d$ for each $1 \le j \le d$. Taking the maximum over $1 \le j \le d$ yields
  $$L^*_{\le d} := \max_{1 \le j \le d} L_j^* \le \min(P_d, Q_d).$$

## 3. Greedy dual sequence $c_j$, attainment, telescoping, and smoothness

Fix $1 \le j \le d$. Note that $L_j^* \in [1, 2^{(j+1)^2}]$ is finite and at least $1$ (the upper bound comes from telescoping $2k^j$).

- **Definition directly at $L_j^*$:** Set $c_j(0) = 0$, and for each integer $k \ge 0$ define
  $$c_j(k+1) = \inf_{y \in \mathbb{Z}_{\ge 1}} \frac{L_j^* y^{j+1} + k c_j(k) - k^{j+1}}{y}.$$
- **Why the infimum is attained at every step:** For fixed $k \ge 0$ (with $c_j(k)$ finite by induction), write the objective as
  $$f_k(y) = L_j^* y^j + \frac{k c_j(k) - k^{j+1}}{y}.$$
  Because $L_j^* \ge 1 > 0$ and $j \ge 1$, we have $L_j^* y^j \to +\infty$ while $(k c_j(k) - k^{j+1})/y \to 0$ as $y \to \infty$, so $f_k(y) \to +\infty$. Thus for all sufficiently large $y$, $f_k(y) > f_k(1)$. The infimum over $\mathbb{Z}_{\ge 1}$ is therefore taken over a finite nonempty prefix $\{1, \dots, Y_k\}$, so a minimizer $y_k \in \mathbb{Z}_{\ge 1}$ exists at every step $k \ge 0$.
- **How telescoping yields $c_j(m) \ge m^j$:** For $m = 0$, $c_j(0) = 0 = 0^j$ (since $j \ge 1$). For any integer $m \ge 1$, take the minimizers $\mathbf{y} = (y_0, \dots, y_{m-1}) \in \mathbb{Z}_{\ge 1}^m$. Minimality at step $k \in \{0, \dots, m-1\}$ gives the equality
  $$k^{j+1} + y_k c_j(k+1) - k c_j(k) = L_j^* y_k^{j+1}.$$
  Multiplying by $p_k = p_k(\mathbf{y}) > 0$ and using $y_k p_k = (k+1) p_{k+1}$ gives
  $$k^{j+1} p_k + (k+1) p_{k+1} c_j(k+1) - k p_k c_j(k) = L_j^* y_k^{j+1} p_k.$$
  Summing over $k = 0, \dots, m-1$ telescopes the middle terms to $m p_m c_j(m) - 0 \cdot p_0 c_j(0) = m p_m c_j(m)$, yielding
  $$\sum_{k=0}^{m-1} k^{j+1} p_k + m p_m c_j(m) = L_j^* \sum_{k=0}^{m-1} y_k^{j+1} p_k.$$
  Meanwhile, $R_j(\mathbf{y}) \le L_j^*$ (with positive denominator $\sum_{k=0}^{m-1} y_k^{j+1} p_k > 0$) reads
  $$\sum_{k=0}^{m-1} k^{j+1} p_k + m^{j+1} p_m = \sum_{k=0}^m k^{j+1} p_k \le L_j^* \sum_{k=0}^{m-1} y_k^{j+1} p_k.$$
  Comparing the two cancels $\sum_{k=0}^{m-1} k^{j+1} p_k$ and gives $m p_m c_j(m) \ge m^{j+1} p_m$. Since $m \ge 1$ and $p_m > 0$, dividing by $m p_m$ forces $c_j(m) \ge m^j$.
- **Smoothness inequality for all integers $k, y \ge 0$:**
  $$k^{j+1} + y c_j(k+1) - k c_j(k) \le L_j^* y^{j+1}.$$
  - For $y \ge 1$: by definition of $c_j(k+1)$ as an infimum over $\mathbb{Z}_{\ge 1}$, $c_j(k+1) \le (L_j^* y^{j+1} + k c_j(k) - k^{j+1})/y$; multiplying by $y > 0$ and rearranging gives the inequality.
  - For $y = 0$: the inequality reduces to $k^{j+1} - k c_j(k) \le 0$, which holds trivially for $k = 0$ and follows directly from $c_j(k) \ge k^j$ for all $k \ge 1$.

## 4. Monotonization $\tilde{c}_j(k) = \min_{m \ge k} c_j(m)$ and convexity argument

- **Well-definedness:** Because $c_j(m) \ge m^j$ for all $m \ge 0$ and $j \ge 1$, we have $c_j(m) \ge m^j > c_j(k)$ for all sufficiently large $m$. Thus the infimum over integers $m \ge k$ reduces to a minimum over a finite nonempty set, so $\tilde{c}_j(k)$ is attained and finite for every $k \ge 0$. It also preserves $\tilde{c}_j(k) \le c_j(k)$, $\tilde{c}_j(k) \ge k^j$ (since $m \ge k \implies c_j(m) \ge m^j \ge k^j$), and $\tilde{c}_j(0) = 0$ (since $0 \le \tilde{c}_j(0) \le c_j(0) = 0$).
- **Monotonicity:** Since $\{m \in \mathbb{Z} : m \ge k+1\} \subseteq \{m \in \mathbb{Z} : m \ge k\}$, minimizing over a smaller set cannot decrease the value, so $\tilde{c}_j(k) \le \tilde{c}_j(k+1)$ for all $k \ge 0$.
- **Preserving the exact smoothness constant $L_j^*$:** We want $k^{j+1} + y \tilde{c}_j(k+1) - k \tilde{c}_j(k) \le L_j^* y^{j+1}$ for all integers $k, y \ge 0$.
  - If $\tilde{c}_j(k) = c_j(k)$, then since $\tilde{c}_j(k+1) \le c_j(k+1)$ and $y \ge 0$, the bound follows directly from smoothness of $c_j$.
  - If $\tilde{c}_j(k) < c_j(k)$ (which forces $k \ge 1$ because $\tilde{c}_j(0) = 0 = c_j(0)$), define two comparison points:
    1. **$m^*$:** A minimizer attaining $\tilde{c}_j(k) = c_j(m^*)$ with $m^* \ge k$. Because $c_j(m^*) = \tilde{c}_j(k) < c_j(k)$, we have $m^* > k$ (i.e., $m^* \ge k+1$). Therefore $\tilde{c}_j(k) \le \tilde{c}_j(k+1) \le c_j(m^*) = \tilde{c}_j(k)$, forcing $\tilde{c}_j(k+1) = \tilde{c}_j(k)$. Also, since $m^* + 1 > m^* \ge k$, minimality gives $c_j(m^* + 1) \ge \tilde{c}_j(k) = c_j(m^*)$.
    2. **$r^*$:** The largest integer with $0 \le r^* < k$ such that $c_j(r^*) \le \tilde{c}_j(k)$. This exists because $k \ge 1$ and $c_j(0) = 0 \le \tilde{c}_j(k)$, so the set is finite and nonempty. By maximality of $r^*$ (if $r^* + 1 < k$) and the assumption $c_j(k) > \tilde{c}_j(k)$ (if $r^* + 1 = k$), we have $c_j(r^* + 1) > \tilde{c}_j(k)$.
  - For any integer $y \ge 0$, consider $h(x) = x^{j+1} + (y - x)\tilde{c}_j(k)$ on $[0, \infty)$. Since $j \ge 1$, $x^{j+1}$ is convex on $[0, \infty)$ and $(y - x)\tilde{c}_j(k)$ is affine, so $h$ is convex on $[0, \infty)$. Because $0 \le r^* < k < m^*$, $k$ is a convex combination of $r^*$ and $m^*$, so
    $$h(k) \le \max\{h(r^*), h(m^*)\}.$$
  - Since $\tilde{c}_j(k+1) = \tilde{c}_j(k)$, $h(k) = k^{j+1} + y \tilde{c}_j(k+1) - k \tilde{c}_j(k)$ is the exact left-hand side to be bounded.
  - At $r^*$ (using $r^* \ge 0$, $c_j(r^*) \le \tilde{c}_j(k)$, $y \ge 0$, and $\tilde{c}_j(k) < c_j(r^* + 1)$):
    $$h(r^*) = (r^*)^{j+1} + y \tilde{c}_j(k) - r^* \tilde{c}_j(k) \le (r^*)^{j+1} + y c_j(r^* + 1) - r^* c_j(r^*) \le L_j^* y^{j+1}.$$
  - At $m^*$ (using $c_j(m^*) = \tilde{c}_j(k)$, $y \ge 0$, and $\tilde{c}_j(k) \le c_j(m^* + 1)$):
    $$h(m^*) = (m^*)^{j+1} + y \tilde{c}_j(k) - m^* \tilde{c}_j(k) \le (m^*)^{j+1} + y c_j(m^* + 1) - m^* c_j(m^*) \le L_j^* y^{j+1}.$$
  - Both endpoints satisfy the raw smoothness bound with the *exact* same constant $L_j^*$ (including when $y = 0$, where both bounds are $0$), so $h(k) \le L_j^* y^{j+1}$ with no loss in the constant.

## 5. Optimal rule $T^*$ and role of monotonicity in both upper bounds

- **Construction for degree-$\le d$ polynomials:** Set $\tilde{c}_0(k) = \mathbf{1}_{k \ge 1}$ (so $\tilde{c}_0(0) = 0$ and $\tilde{c}_0(k) = 1$ for $k \ge 1$; it is nondecreasing, satisfies $\tilde{c}_0(k) = k^0$ for $k \ge 1$, and obeys the smoothness inequality with constant $1 \le L^*_{\le d}$: $k \cdot 1 + y \tilde{c}_0(k+1) - k \tilde{c}_0(k) = y \le L^*_{\le d} y$ for all integers $k, y \ge 0$, with $0 \cdot 1 = 0$). For $\ell(x) = \sum_{j=0}^d a_j x^j$ ($a_j \ge 0$), define
  $$c^*(\ell)(k) = \sum_{j=0}^d a_j \tilde{c}_j(k) \quad (k \ge 0), \qquad T^*(\ell)(k) = c^*(\ell)(k) - \ell(k) \quad (k \ge 1).$$
  - For the zero polynomial $\ell \equiv 0$, $c^*(0)(k) = 0$ and $T^*(0)(k) = 0$.
  - For a constant latency $\ell(x) = a_0$, $c^*(\ell)(0) = 0$, $c^*(\ell)(k) = a_0$ for $k \ge 1$, and $T^*(\ell)(k) = a_0 - a_0 = 0$ for $k \ge 1$.
  - In general, $T^*$ is linear in $\ell$, nonnegative (since $\tilde{c}_j(k) \ge k^j$ for all $k \ge 1$ and $0 \le j \le d$, and $a_j \ge 0$), and yields a nondecreasing effective cost $c^*(\ell)$ (a nonnegative combination of nondecreasing sequences $\tilde{c}_j$).
  - Summing the component smoothness inequalities weighted by $a_j \ge 0$ and bounding $1, L_1^*, \dots, L_d^* \le L^*_{\le d}$ gives, for all integers $k, y \ge 0$ (with $0 \cdot \ell(0) = 0$),
    $$k \ell(k) + y c^*(\ell)(k+1) - k c^*(\ell)(k) \le L^*_{\le d}\, y \ell(y).$$
- **Where monotonicity of $c^*(\ell)$ is used in proving $P_d \le L^*_{\le d}$:** Let $s$ be a pure Nash equilibrium under $T^*$ and $s^*$ an optimal profile, with resource loads $x_e = x_e(s)$ and $y_e = x_e(s^*)$. For each player $i$, comparing $s_i$ against deviating to $s_i^*$ gives
  $$\sum_{e \in s_i} c^*(\ell_e)(x_e) \le \sum_{e \in s_i^* \setminus s_i} c^*(\ell_e)(x_e + 1) + \sum_{e \in s_i^* \cap s_i} c^*(\ell_e)(x_e).$$
  Monotonicity of $c^*(\ell_e)$ is used on the shared resources $e \in s_i^* \cap s_i$ to replace $c^*(\ell_e)(x_e)$ by $c^*(\ell_e)(x_e + 1)$, merging the right-hand side into $\sum_{e \in s_i^*} c^*(\ell_e)(x_e + 1)$. Summing over all players $i$ produces $\sum_e x_e c^*(\ell_e)(x_e) \le \sum_e y_e c^*(\ell_e)(x_e + 1)$. Applying the smoothness inequality resource-by-resource then yields
  $$C(s) = \sum_e x_e \ell_e(x_e) \le \sum_e \bigl(L^*_{\le d}\, y_e \ell_e(y_e) + x_e c^*(\ell_e)(x_e) - y_e c^*(\ell_e)(x_e + 1)\bigr) \le L^*_{\le d}\, \mathrm{OPT}(G),$$
  so dividing by $\mathrm{OPT}(G) > 0$ gives $P_d \le L^*_{\le d}$.
- **Where monotonicity of $c^*(\ell)$ is used in proving $Q_d \le L^*_{\le d}$:** Consider an untolled pure Nash equilibrium $s$ of an identical-machine game with common latency $\ell$ and $\mathrm{OPT}(G) > 0$. If $\ell$ is constant, $\mathrm{OPT}(G) > 0$ forces $\ell > 0$, and every profile has the same social cost, giving ratio $1 \le L^*_{\le d}$ without invoking $T^*$ or monotonicity. If $\ell$ is non-constant, $\ell$ is strictly increasing on $\mathbb{Z}_{\ge 1}$. For any player $i$ using machine $e$ and any eligible alternative $e'$, untolled equilibrium gives $\ell(x_e(s)) \le \ell(x_{e'}(s) + 1)$, and strict monotonicity of $\ell$ forces the load bound $x_e(s) \le x_{e'}(s) + 1$. **Monotonicity of $c^*(\ell)$ is then used** to deduce
  $$c^*(\ell)(x_e(s)) \le c^*(\ell)(x_{e'}(s) + 1),$$
  showing that $s$ remains a pure Nash equilibrium under $T^*$. Invoking the $P_d$ upper-bound proof under $T^*$ (which itself uses monotonicity of $c^*(\ell)$ on $s_i^* \cap s_i$) then gives $C(s)/\mathrm{OPT}(G) \le L^*_{\le d}$, hence $Q_d \le L^*_{\le d}$.

## 6. Counterfactual: omitting monotonization and using raw greedy duals $c_j$

Define $c(\ell)(k) = \sum_{j=0}^d a_j c_j(k)$ (with $c_0 := \tilde{c}_0$) and $T(\ell)(k) = c(\ell)(k) - \ell(k)$ for $k \ge 1$.

- **Properties that survive:**
  - $T$ is still an allowable real-valued local rule (independent of instance and population; the definition of $P_d$ does not require monotonicity).
  - Linearity in $\ell$, $c(\ell)(0) = 0$, $T(0) = 0$, and $T(a_0) = 0$ for constant latencies all survive.
  - **Nonnegativity** survives: telescoping already proved $c_j(m) \ge m^j$ for $1 \le j \le d$ and all $m \ge 0$ (and $c_0(k) = 1 = k^0$ for $k \ge 1$), so $T(\ell)(k) = \sum_{j=0}^d a_j(c_j(k) - k^j) \ge 0$ for all $k \ge 1$.
  - **The exact smoothness inequality** survives: for every $1 \le j \le d$, raw $c_j$ satisfies $k^{j+1} + y c_j(k+1) - k c_j(k) \le L_j^* y^{j+1}$ for all integers $k, y \ge 0$ (from the infimum for $y \ge 1$ and from $c_j(k) \ge k^j$ for $y = 0$), and $c_0$ satisfies it with constant $1 \le L^*_{\le d}$. Taking nonnegative linear combinations gives
    $$k \ell(k) + y c(\ell)(k+1) - k c(\ell)(k) \le L^*_{\le d}\, y \ell(y) \qquad \text{for all integers } k, y \ge 0.$$
  - In $Q_d$, the constant-positive-latency case still has ratio $1 \le L^*_{\le d}$ (since it does not use $T$).
  - What is lost as a property is the guarantee that $c_j$ and $c(\ell)$ are **nondecreasing**.
- **Exact steps of the two upper-bound proofs that lose their guarantee:**
  1. **In $P_d \le L^*_{\le d}$:** From the Nash condition under $T$, player $i$ still satisfies $\sum_{e \in s_i} c(\ell_e)(x_e) \le \sum_{e \in s_i^* \setminus s_i} c(\ell_e)(x_e + 1) + \sum_{e \in s_i^* \cap s_i} c(\ell_e)(x_e)$. The step that loses its guarantee is **replacing $c(\ell_e)(x_e)$ by $c(\ell_e)(x_e + 1)$ for $e \in s_i^* \cap s_i$** (equivalently, after cancelling shared resources, adding $o_e c(\ell_e)(x_e) \le o_e c(\ell_e)(x_e + 1)$ where $o_e = |\{i : e \in s_i^* \cap s_i\}|$). Without $c(\ell_e)(x_e) \le c(\ell_e)(x_e + 1)$, one cannot combine the two sums into $\sum_{e \in s_i^*} c(\ell_e)(x_e + 1)$ or deduce $\sum_e x_e c(\ell_e)(x_e) \le \sum_e y_e c(\ell_e)(x_e + 1)$ to cancel against the smoothness inequality.
  2. **In $Q_d \le L^*_{\le d}$:** For non-constant $\ell$, an untolled equilibrium $s$ still satisfies the load inequality $x_e(s) \le x_{e'}(s) + 1$ for every player $i$ on $e$ and eligible alternative $e'$. The primary step that loses its guarantee is **deducing $c(\ell)(x_e(s)) \le c(\ell)(x_{e'}(s) + 1)$ from $x_e(s) \le x_{e'}(s) + 1$** (specifically whenever $x_e(s) < x_{e'}(s) + 1$; equality still gives equality). Thus $s$ is no longer guaranteed to remain an equilibrium under $T$. Secondarily, even when $s$ happens to be an equilibrium under $T$, invoking the $P_d$ bound under $T$ also loses its guarantee at the same $e \in s_i^* \cap s_i$ step (when a player chooses the same machine in both $s$ and $s^*$).
- **What can be concluded about whether $P_d = Q_d = L^*_{\le d}$ still holds for all $d \ge 2$:**
  - **About the theorem itself:** Whether $P_d = Q_d = L^*_{\le d}$ holds does not depend on whether you omit monotonization in one candidate rule. The lower bound $L^*_{\le d} \le \min(P_d, Q_d)$ never uses $c_j$, $\tilde{c}_j$, or monotonicity and remains intact. Moreover, the Monotonization Lemma itself remains true, so replacing $c_j$ by $\tilde{c}_j$ still yields $T^*$ and proves $P_d = Q_d = L^*_{\le d}$ for all $d \ge 2$.
  - **About the proof using raw $T$ alone:** Omitting the Monotonization Lemma only leaves the upper-bound proofs for the raw rule $T$ **unproved** (not disproved): from `one-pager.md` alone, we are not told whether $c_j$ actually fails to be nondecreasing for any $j \ge 1$, nor are we given any counterexample game where raw $T$ yields ratio $> L^*_{\le d}$. Thus, restricted strictly to raw $T$ without monotonization, one can conclude only $L^*_{\le d} \le \min(P_d, Q_d)$ and cannot prove or refute whether raw $T$ attains $L^*_{\le d}$.
