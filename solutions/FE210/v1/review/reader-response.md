# Blind Reader Comprehension Response — FE210

---

## 1. Model, Equilibrium Definition, Verdict, and Foundational Reductions

### 1.1 Exact FE-210 model, Definition 1, and conditional disproof verdict

**FE-210 model.** An instance consists of $n \ge 1$ agents $N = \{1, \dots, n\}$, $m \ge 1$ indivisible goods $M = \{1, \dots, m\}$, and nonnegative integer additive valuations $v_{i, g} \in \mathbb{Z}_{\ge 0}$, with $v_{\max} := \max_{i \in N,\, g \in M} v_{i, g}$ and $v_i(S) := \sum_{g \in S} v_{i, g}$ for $S \subseteq M$. Define the balanced cardinality quotas
$$\ell := \lfloor m / n \rfloor, \qquad u := \lceil m / n \rceil.$$
(Note that either $\ell = u$ when $n \mid m$, or $u = \ell + 1$ when $n \nmid m$.) An integral allocation $A = (A_1, \dots, A_n)$ partitioning $M$ is:
- **balanced** if $\ell \le |A_i| \le u$ for every $i \in N$;
- **envy-free up to one good (EF1)** if for every $i, j \in N$ with $A_j \neq \emptyset$, there exists $g^* \in A_j$ such that $v_i(A_i) \ge v_i(A_j \setminus \{g^*\})$ (equivalently, $\exists S \subseteq A_j$ with $|A_j \setminus S| \le 1$ and $v_i(A_i) \ge v_i(S)$);
- **balanced fractionally Pareto optimal (balanced fPO)** if there is no fractional allocation $x$ in the balanced allocation polytope
  $$\mathcal{F}_{\mathrm{bal}} := \left\{ x \in [0, 1]^{n \times m} : \sum_{i \in N} x_{i, g} = 1 \;\; (\forall g \in M), \quad \ell \le \sum_{g \in M} x_{i, g} \le u \;\; (\forall i \in N) \right\}$$
  satisfying $v_i(x_i) := \sum_{g \in M} v_{i, g} x_{i, g} \ge v_i(A_i)$ for all $i \in N$, with strict inequality for at least one $i \in N$.

The algorithmic question asks whether a balanced EF1 and balanced fPO allocation (whose existence was proved by Cookson, Shah, and Verma, 2026) can be computed in **pseudopolynomial time** $\mathrm{poly}(n, m, v_{\max})$ for an arbitrary number of agents $n$.

**Definition 1 ($\varepsilon$-Approximate Hylland–Zeckhauser Equilibrium; Chen, Chen, Peng, and Yannakakis, SODA 2022).** Given $n$ agents $[n] = \{1, \dots, n\}$, $n$ goods $G = \{1, \dots, n\}$, integer utilities $u^0 \in \{0, \dots, U_0\}^{n \times n}$, and accuracy $\varepsilon > 0$, a pair $(\hat{x}, p^{\mathrm{HZ}}) \in \mathbb{R}_{\ge 0}^{n \times n} \times \mathbb{R}_{\ge 0}^n$ is an *$\varepsilon$-approximate HZ equilibrium* if:
1. *(Unit supply)* $\sum_{i=1}^n \hat{x}_{i, g} = 1$ for all $g \in G$;
2. *(Unit demand)* $\sum_{g=1}^n \hat{x}_{i, g} = 1$ for all $i \in [n]$;
3. *(Price normalization)* $\min_{g \in G} p^{\mathrm{HZ}}_g = 0$;
4. *(Approximate budget)* $\sum_{g \in G} p^{\mathrm{HZ}}_g \hat{x}_{i, g} \le 1 + \varepsilon$ for all $i \in [n]$;
5. *(Approximate utility optimality)* For every $i \in [n]$ and every $y \in \Delta(G) := \{y \in \mathbb{R}_{\ge 0}^n : \sum_{g \in G} y_g = 1\}$ with $\sum_{g \in G} p^{\mathrm{HZ}}_g y_g \le 1$, we have $\sum_{g \in G} u^0_{i, g} \hat{x}_{i, g} \ge \sum_{g \in G} u^0_{i, g} y_g - \varepsilon$.

**Conditional disproof verdict (Theorem 1) and complexity contrasts.** The answer to FE-210 is **No**, conditional on $\mathrm{PPAD} \not\subseteq \mathrm{P}$. Specifically, Theorem 1 gives a deterministic polynomial-time Turing reduction from $\varepsilon$-approximate HZ equilibrium ($n \ge 1$, $u^0 \in \{0, \dots, U_0\}^{n \times n}$, $\varepsilon = 1/E \in (0, 1]$, $E \in \mathbb{Z}_{\ge 1}$) to balanced EF1 + balanced fPO on an explicit divisible instance $\mathcal{I} = (N', M', v)$ (with $U := U_0 + 1$) satisfying
$$|N'| \le 56{,}623{,}104\, n^9 U^3 E^6, \qquad |M'| \le 8{,}618{,}200{,}836{,}926{,}865{,}408\, n^{17} U^7 E^{14} \;\; (|N'| \mid |M'|), \qquad v_{\max} \le 294{,}912\, n^4 U^3 E^4.$$
Since Chen, Chen, Peng, and Yannakakis (SODA 2022, Theorem 1) proved that computing an $\varepsilon$-approximate HZ equilibrium is PPAD-complete even for $\varepsilon = 1/\mathrm{poly}(n)$ and $4$-valued rational utilities in $[0, 1]$ (giving integer $u^0$ with $U_0 = O(1)$ or $\mathrm{poly}(n)$ after clearing a common denominator), any $\mathrm{poly}(n, m, v_{\max})$-time algorithm for FE-210 would solve inverse-polynomial $\varepsilon$-HZ in polynomial time, implying $\mathrm{PPAD} \subseteq \mathrm{P}$.

This establishes a sharp complexity contrast along two axes:
- **Unconstrained vs. balanced fair division:** Without cardinality constraints, Barman, Krishnamurthy, and Vaish (EC 2018) compute EF1 + fPO in pseudopolynomial time $\mathrm{poly}(n, m, v_{\max})$ via linear Fisher markets; imposing balancedness quotas replaces the fractional market counterpart by the Hylland–Zeckhauser pseudomarket, making pseudopolynomial computation PPAD-hard for arbitrary $n$.
- **Arbitrary $n$ vs. $n = 2$:** At the complementary positive boundary $n = 2$, a balanced EF1 and balanced fPO allocation is computable in strongly polynomial time $O(m^2 \log m)$ via binary search over the $O(m^2)$ weight breakpoints $w_1$ where ties in $w_1 v_{1, g} - v_{2, g}$ occur, followed by at most $m$ single-swap boundary moves.

---

### 1.2 (i) Primal–dual characterization of balanced fPO

**Claim.** A balanced integral allocation $A = (A_1, \dots, A_n)$ is balanced fPO if and only if there exist $w \in \mathbb{R}_{>0}^n$, $p \in \mathbb{R}^m$, and $\alpha \in \mathbb{R}^n$ such that:
1. $w_i v_{i, g} \le p_g + \alpha_i$ for all $i \in N, g \in M$, with equality whenever $g \in A_i$; and
2. whenever $\ell < u$, $\max_{i : |A_i| = \ell} \alpha_i \le \min_{i : |A_i| = u} \alpha_i$.

**Proof ($\Rightarrow$).** Let $\mathcal{U} := \{(v_1(x_1), \dots, v_n(x_n)) : x \in \mathcal{F}_{\mathrm{bal}}\} \subseteq \mathbb{R}^n$, and let $u^A := (v_1(A_1), \dots, v_n(A_n)) \in \mathcal{U}$. Because $\mathcal{F}_{\mathrm{bal}}$ is a compact polytope and $x \mapsto (v_1(x_1), \dots, v_n(x_n))$ is linear, $\mathcal{U}$ is a compact polytope with finitely many extreme points $u^{(1)}, \dots, u^{(q)}$. By convexity of $\mathcal{U}$, $A$ is balanced fPO iff no $u' \in \mathcal{U}$ satisfies $u' - u^A \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$, which holds iff $\mathrm{cone}(\mathcal{U} - u^A) \cap \mathbb{R}_{\ge 0}^n = \{0\}$.

Let $D \in \mathbb{R}^{n \times q}$ be the matrix with columns $u^{(s)} - u^A$, so $\mathrm{cone}(\mathcal{U} - u^A) = \{D \lambda : \lambda \ge 0\}$. The condition $\mathrm{cone}(\mathcal{U} - u^A) \cap \mathbb{R}_{\ge 0}^n = \{0\}$ means that for each coordinate $i \in N$, there is no $\lambda \ge 0$ with $D \lambda \ge 0$ and $e_i^T D \lambda > 0$. By Farkas' lemma (equivalently, Stiemke's theorem / strict Farkas lemma), for each $i \in N$ there exists $y^{(i)} \in \mathbb{R}_{\ge 0}^n$ such that $(y^{(i)} + e_i)^T D \le 0$. Summing over $i \in N$, the vector $w := \sum_{i=1}^n (y^{(i)} + e_i)$ satisfies $w \ge \mathbf{1} > 0$ (so $w \in \mathbb{R}_{>0}^n$) and $w^T D \le 0$. Since every point of $\mathcal{U} - u^A$ is a convex combination of columns of $D$, $A$ maximizes the weighted welfare $\sum_{i \in N} w_i v_i(x_i)$ over $x \in \mathcal{F}_{\mathrm{bal}}$.

Now write this optimization as the transportation LP:
$$\max_{x \ge 0} \sum_{i \in N} \sum_{g \in M} w_i v_{i, g} x_{i, g} \quad \text{s.t.} \quad \sum_{i \in N} x_{i, g} = 1 \; (\forall g \in M), \quad \sum_{g \in M} x_{i, g} \le u \; (\forall i \in N), \quad -\sum_{g \in M} x_{i, g} \le -\ell \; (\forall i \in N).$$
Note that the upper bounds $x_{i, g} \le 1$ are redundant given $x_{i, g} \ge 0$ and $\sum_{i \in N} x_{i, g} = 1$. Introducing dual variables $p_g \in \mathbb{R}$ for the supply equalities, $\beta_i \ge 0$ for the upper cardinality bounds, and $\gamma_i \ge 0$ for the lower cardinality bounds, the dual LP is
$$\min_{p \in \mathbb{R}^m,\; \beta, \gamma \in \mathbb{R}_{\ge 0}^n} \sum_{g \in M} p_g + \sum_{i \in N} (u \beta_i - \ell \gamma_i) \quad \text{s.t.} \quad p_g + \beta_i - \gamma_i \ge w_i v_{i, g} \;\; (\forall i \in N, g \in M).$$
Because the primal is feasible (at the indicator vector $x^A$ of $A$) and bounded, LP strong duality ensures an optimal dual $(p, \beta, \gamma)$. Set $\alpha_i := \beta_i - \gamma_i \in \mathbb{R}$.
- Dual feasibility yields $w_i v_{i, g} \le p_g + \alpha_i$ for all $i \in N, g \in M$.
- Complementary slackness at the primal optimum $x^A$ yields $w_i v_{i, g} = p_g + \alpha_i$ whenever $x^A_{i, g} = 1$ (i.e., $g \in A_i$), together with $\beta_i(u - |A_i|) = 0$ and $\gamma_i(|A_i| - \ell) = 0$ for all $i \in N$.
- When $\ell < u$: if $|A_i| = \ell$, then $u - |A_i| > 0$ forces $\beta_i = 0$ and hence $\alpha_i = -\gamma_i \le 0$; if $|A_i| = u$, then $|A_i| - \ell > 0$ forces $\gamma_i = 0$ and hence $\alpha_i = \beta_i \ge 0$. Thus $\max_{i : |A_i| = \ell} \alpha_i \le 0 \le \min_{i : |A_i| = u} \alpha_i$.

**Proof ($\Leftarrow$).** Given $(w, p, \alpha) \in \mathbb{R}_{>0}^n \times \mathbb{R}^m \times \mathbb{R}^n$ satisfying (1)–(2), choose a shift $\tau \in \mathbb{R}$ with $\tau = 0$ if $\ell = u$ and $\max_{i : |A_i| = \ell} \alpha_i \le \tau \le \min_{i : |A_i| = u} \alpha_i$ if $\ell < u$. Define $\tilde{p}_g := p_g + \tau$ and $\tilde{\alpha}_i := \alpha_i - \tau$. Because $\tilde{p}_g + \tilde{\alpha}_i = p_g + \alpha_i$, condition (1) continues to hold for $(\tilde{p}, \tilde{\alpha})$. Moreover, for every $x \in \mathcal{F}_{\mathrm{bal}}$, write $|x_i| := \sum_{g \in M} x_{i, g} \in [\ell, u]$. We claim $\tilde{\alpha}_i |x_i| \le \tilde{\alpha}_i |A_i|$ for every $i \in N$:
- if $\ell = u$, then $|x_i| = \ell = |A_i|$;
- if $\ell < u$ (so $u = \ell + 1$ and every $i$ has $|A_i| \in \{\ell, u\}$), then $|A_i| = \ell \implies \tilde{\alpha}_i \le 0$ and $|x_i| \ge |A_i|$, while $|A_i| = u \implies \tilde{\alpha}_i \ge 0$ and $|x_i| \le |A_i|$; in both cases $\tilde{\alpha}_i(|x_i| - |A_i|) \le 0$.

Therefore, for every $x \in \mathcal{F}_{\mathrm{bal}}$,
$$\sum_{i \in N} w_i v_i(x_i) = \sum_{i \in N} \sum_{g \in M} w_i v_{i, g} x_{i, g} \le \sum_{i \in N} \sum_{g \in M} (\tilde{p}_g + \tilde{\alpha}_i) x_{i, g} = \sum_{g \in M} \tilde{p}_g + \sum_{i \in N} \tilde{\alpha}_i |x_i| \le \sum_{g \in M} \tilde{p}_g + \sum_{i \in N} \tilde{\alpha}_i |A_i|.$$
By equality in (1) on $g \in A_i$ and the fact that $(A_i)_{i \in N}$ partitions $M$, the right-hand side equals $\sum_{i \in N} \sum_{g \in A_i} (\tilde{p}_g + \tilde{\alpha}_i) = \sum_{i \in N} w_i v_i(A_i)$. Hence $A$ maximizes $\sum_{i \in N} w_i v_i(x_i)$ over $\mathcal{F}_{\mathrm{bal}}$. Since $w_i > 0$ for all $i \in N$, no $x \in \mathcal{F}_{\mathrm{bal}}$ can weakly dominate $A$ with strict improvement for some agent, so $A$ is balanced fPO. $\blacksquare$

---

### 1.3 (ii) Theorem 2 (Exact Replication Reduction)

**Setup.** Let $\mathcal{M}' = (N', T, S, u)$ be a fractional one-sided matching market with $N'$ agents, good-types $T$ having positive integer supplies $S_t \in \mathbb{Z}_{\ge 1}$ with $\sum_{t \in T} S_t = N'$, and integer utilities $u_{k, t} \in \{0, \dots, V\}$. For any integer $K \ge 1$, construct the indivisible-goods instance $\mathcal{I}_K = (N', M_K, v)$ by creating disjoint sets $C_t$ of $|C_t| = K S_t$ identical copies of each type $t \in T$, so $|M_K| = \sum_{t \in T} K S_t = K N'$, $\ell = u = K$, $v_{k, c} = u_{k, t}$ for $c \in C_t$, and $v_{\max} \le V$. Given any integral balanced EF1 and balanced fPO allocation $A = (A_k)_{k \in N'}$ of $\mathcal{I}_K$, define the type-aggregated fractional allocation
$$x_{k, t} := \frac{|A_k \cap C_t|}{K} \qquad (k \in N',\; t \in T).$$
Note that $v_k(A_k) = \sum_{t \in T} u_{k, t} |A_k \cap C_t| = K \sum_{t \in T} u_{k, t} x_{k, t} = K u_k(x_k)$ for all $k \in N'$.

**Proof of the three properties:**
1. *Exact market clearing:* Clearly $x_{k, t} \ge 0$. Because $A$ is balanced with $\ell = u = K$, $|A_k| = K$, so $\sum_{t \in T} x_{k, t} = \frac{1}{K} \sum_{t \in T} |A_k \cap C_t| = \frac{|A_k|}{K} = 1$ for every $k \in N'$. Because $(A_k)_{k \in N'}$ partitions $M_K$, $\sum_{k \in N'} x_{k, t} = \frac{1}{K} \sum_{k \in N'} |A_k \cap C_t| = \frac{|C_t|}{K} = S_t$ for every $t \in T$. Thus $x \in \mathcal{P}(N', T, S) := \{y \in \mathbb{R}_{\ge 0}^{N' \times T} : \sum_{t \in T} y_{k, t} = 1 \; \forall k,\; \sum_{k \in N'} y_{k, t} = S_t \; \forall t\}$.
2. *Exact type-level fPO and positive dual existence:* Suppose for contradiction that some $y \in \mathcal{P}(N', T, S)$ Pareto-dominates $x$, i.e., $u_k(y_k) \ge u_k(x_k)$ for all $k \in N'$ with strict inequality for some $k$. Lift $y$ to copy-level allocations via $\tilde{y}_{k, c} := y_{k, t} / S_t$ for $c \in C_t$. Then:
   - $\tilde{y}_{k, c} \in [0, 1]$, since $y_{k, t} \ge 0$ and $y_{k, t} \le \sum_{t' \in T} y_{k, t'} = 1 \le S_t$ (as $S_t \in \mathbb{Z}_{\ge 1}$);
   - $\sum_{k \in N'} \tilde{y}_{k, c} = S_t^{-1} \sum_{k \in N'} y_{k, t} = S_t^{-1} S_t = 1$ for every $c \in C_t$;
   - $\sum_{c \in M_K} \tilde{y}_{k, c} = \sum_{t \in T} |C_t| \frac{y_{k, t}}{S_t} = \sum_{t \in T} (K S_t) \frac{y_{k, t}}{S_t} = K \sum_{t \in T} y_{k, t} = K$ for every $k \in N'$.
   Hence $\tilde{y} \in \mathcal{F}_{\mathrm{bal}}(\mathcal{I}_K)$, and for every $k \in N'$,
   $$v_k(\tilde{y}_k) = \sum_{t \in T} \sum_{c \in C_t} u_{k, t} \frac{y_{k, t}}{S_t} = K \sum_{t \in T} u_{k, t} y_{k, t} = K u_k(y_k).$$
   Since $v_k(A_k) = K u_k(x_k)$ and $K \ge 1$, $\tilde{y}$ Pareto-dominates $A$ in $\mathcal{F}_{\mathrm{bal}}(\mathcal{I}_K)$, contradicting balanced fPO of $A$. Thus $x$ is fPO on $\mathcal{P}(N', T, S)$.

   Applying Stiemke's theorem to the compact utility polytope $\{(u_k(y_k))_{k \in N'} : y \in \mathcal{P}(N', T, S)\}$ yields $w \in \mathbb{R}_{>0}^{N'}$ such that $x$ maximizes $\sum_{k \in N'} \sum_{t \in T} w_k u_{k, t} y_{k, t}$ over $\mathcal{P}(N', T, S)$. Taking dual variables $p_t \in \mathbb{R}$ for $\sum_{k \in N'} y_{k, t} = S_t$ and $\alpha_k \in \mathbb{R}$ for $\sum_{t \in T} y_{k, t} = 1$, LP strong duality and complementary slackness yield $(w, p, \alpha) \in \mathbb{R}_{>0}^{N'} \times \mathbb{R}^T \times \mathbb{R}^{N'}$ satisfying $w_k u_{k, t} \le p_t + \alpha_k$ for all $k \in N', t \in T$, with equality whenever $x_{k, t} > 0$.
3. *$(V/K)$-EF:* For every $k, k' \in N'$, we have $|A_{k'}| = K \ge 1$, so $A_{k'} \neq \emptyset$. By EF1 of $A$, there exists $g^* \in A_{k'}$ such that
   $$v_k(A_k) \ge v_k(A_{k'} \setminus \{g^*\}) = v_k(A_{k'}) - v_{k, g^*} \ge v_k(A_{k'}) - V.$$
   Substituting $v_k(A_k) = K u_k(x_k)$ and $v_k(A_{k'}) = K u_k(x_{k'})$ and dividing by $K > 0$ gives $u_k(x_k) \ge u_k(x_{k'}) - V / K$. $\blacksquare$

---

### 1.4 (iii) Corollary 1 ($3v + 1$ shift for strictly positive valuations)

Suppose $n \mid m$, and set $k := m / n = \ell = u \ge 1$. Define $\tilde{v}_{i, g} := 3 v_{i, g} + 1 \in \mathbb{Z}_{\ge 1}$ (so $1 \le \tilde{v}_{i, g} \le 3 v_{\max} + 1$).
- **Balanced fPO is preserved identically:** Every $x \in \mathcal{F}_{\mathrm{bal}}$ satisfies $\sum_{g \in M} x_{i, g} = k$ for every $i \in N$. Consequently,
  $$\tilde{v}_i(x_i) = \sum_{g \in M} (3 v_{i, g} + 1) x_{i, g} = 3 v_i(x_i) + k.$$
  Because $z \mapsto 3z + k$ is strictly increasing on $\mathbb{R}$, weak and strict Pareto comparisons over $\mathcal{F}_{\mathrm{bal}}$ are identical under $\tilde{v}$ and $v$. Thus $A$ is balanced fPO for $\tilde{v}$ iff it is balanced fPO for $v$.
- **EF1 transfers from $\tilde{v}$ to $v$:** Suppose a balanced allocation $A$ (with $|A_i| = k \ge 1$ for all $i$) is EF1 for $\tilde{v}$. Then for any $i, j \in N$, there exists $g^* \in A_j$ such that $\tilde{v}_i(A_i) \ge \tilde{v}_i(A_j \setminus \{g^*\})$. Since $|A_i| = k$ and $|A_j \setminus \{g^*\}| = k - 1$,
  $$3 v_i(A_i) + k \ge 3 v_i(A_j \setminus \{g^*\}) + (k - 1) \iff 3\bigl(v_i(A_i) - v_i(A_j \setminus \{g^*\})\bigr) \ge -1.$$
  Because all $v_{i, g}$ are integers, $v_i(A_i) - v_i(A_j \setminus \{g^*\}) \in \mathbb{Z}$. Any integer $d$ with $3 d \ge -1$ must satisfy $d \ge 0$ (since $d \le -1 \implies 3d \le -3 < -1$). Hence $v_i(A_i) \ge v_i(A_j \setminus \{g^*\})$, so $A$ is EF1 for $v$. Thus hardness persists for divisible instances with strictly positive integer valuations. $\blacksquare$

---

## 2. Gold–Trash–Interpolation Market $\mathcal{M}'$, Dual LP, and Lemma 1

### 2.1 Utility shift and trivial edge cases

Given an $n$-agent HZ instance $\mathcal{M} = ([n], G, u^0)$ with $u^0 \in \{0, \dots, U_0\}^{n \times n}$ and $\varepsilon = 1 / E \in (0, 1]$ ($E \in \mathbb{Z}_{\ge 1}$):
- **Edge cases ($n = 1$ or $U_0 = 0$):** Trivially solved by $(\hat{x}, p^{\mathrm{HZ}}) = (I_n, 0)$. Indeed, $I_n$ satisfies unit supply and unit demand, $p^{\mathrm{HZ}} = 0$ satisfies $\min_g p^{\mathrm{HZ}}_g = 0$ and budget $0 \le 1 + \varepsilon$; when $U_0 = 0$ all utilities vanish so Condition 5 holds trivially, and when $n = 1$ we have $\Delta(G) = \{(1)\} = \{\hat{x}_1\}$ so Condition 5 holds trivially.
- Assume henceforth $n \ge 2$ and $U_0 \ge 1$, so $U := U_0 + 1 \ge 2$ (noting that the algebraic bounds in the formalization also hold uniformly for $U \ge 1$).
- **Utility shift:** Set $u_{i, g} := u^0_{i, g} + 1 \in \{1, \dots, U\}$. For every $y \in \Delta(G)$, since $\sum_{g \in G} y_g = 1$,
  $$u_i(y) = \sum_{g \in G} (u^0_{i, g} + 1) y_g = u^0_i(y) + 1.$$
  Since Conditions 1–4 of Definition 1 do not depend on utilities and Condition 2 ensures $\hat{x}_i \in \Delta(G)$, we have $u_i(\hat{x}_i) - u_i(y) = u^0_i(\hat{x}_i) - u^0_i(y)$ for all $y \in \Delta(G)$. Therefore $(\hat{x}, p^{\mathrm{HZ}})$ is an $\varepsilon$-HZ equilibrium for $u$ if and only if it is one for $u^0$.

### 2.2 Explicit integer parameters and market $\mathcal{M}' = (N', T, S, \tilde{u})$

Set the explicit integer parameters:
$$Q := 192 n^3 U E^2, \qquad L := 768 n Q U E^2, \qquad K := 5376 n Q U L E^2,$$
$$M_{\mathrm{interp}} := (n - 1)(L - 1), \qquad R_0 := M_{\mathrm{interp}}, \qquad R := Q R_0, \qquad R' := (Q + 2) R_0,$$
$$S_{\mathrm{top}} := R_0 n, \qquad S_{\mathrm{bot}} := R_0 n + M_{\mathrm{interp}}, \qquad N' := R' n + M_{\mathrm{interp}},$$
and define $\eta := 1 / Q$ and $\delta := 2 U / K$. For $n \ge 2, U \ge 2, E \ge 1$, we have $Q \ge 192 \cdot 8 \cdot 2 = 3072 \ge 100$, $L \ge 768 \cdot 2 \cdot 3072 \cdot 2 > 10^6$, $K \ge 200$, $R_0 = M_{\mathrm{interp}} \ge 1$, $\eta = 1/Q \le 1/100$, and $\delta = 2U/K \le U/100$.

Construct the augmented type market $\mathcal{M}' = (N', T, S, \tilde{u})$:
- **Good-types $T = G \cup \{g_{\mathrm{top}}, g_{\mathrm{bot}}\}$ ($|T| = n + 2$):**
  - Each original good $g \in G$ has supply $S_g := R$.
  - The gold good $g_{\mathrm{top}}$ has supply $S_{\mathrm{top}} := R_0 n$.
  - The trash good $g_{\mathrm{bot}}$ has supply $S_{\mathrm{bot}} := R_0 n + M_{\mathrm{interp}}$.
- **Agents $N'$:**
  - *Clones:* For each $i \in [n]$, create $R'$ identical clones $i^{(1)}, \dots, i^{(R')}$ with unscaled utilities $u_{i, g} \in \{1, \dots, U\}$ on $g \in G$, $2 U$ on $g_{\mathrm{top}}$, and $0$ on $g_{\mathrm{bot}}$.
  - *Star of linearly interpolating agents:* For each $i \in \{2, \dots, n\}$ and $\ell \in \{1, \dots, L - 1\}$, create one interpolating agent $a_{i, \ell}$ with unscaled utilities
    $$u^{(i, \ell)}_g := \Bigl(1 - \frac{\ell}{L}\Bigr) u_{1, g} + \frac{\ell}{L} u_{i, g} \in [1, U] \;\; (g \in G), \qquad u^{(i, \ell)}_{g_{\mathrm{top}}} := 2 U, \qquad u^{(i, \ell)}_{g_{\mathrm{bot}}} := 0.$$
  Notice that there are $M_{\mathrm{interp}} = (n - 1)(L - 1)$ interpolating agents and $R' n$ clones, giving total agent count $N' = R' n + M_{\mathrm{interp}}$.
- **$L$-scaling into integers:** Define $\tilde{u}_{k, t} := L u_{k, t}$. For clones, $\tilde{u}_{i^{(r)}, g} = L u_{i, g} \in \{L, \dots, L U\}$; for interpolating agents, $\tilde{u}_{a_{i,\ell}, g} = (L - \ell) u_{1, g} + \ell u_{i, g} \in \mathbb{Z} \cap [L, L U]$; for all $k \in N'$, $\tilde{u}_{k, g_{\mathrm{top}}} = 2 L U$ and $\tilde{u}_{k, g_{\mathrm{bot}}} = 0$. Hence $\tilde{u}_{k, t} \in \{0, L, \dots, 2 L U\} \subseteq \mathbb{Z}_{\ge 0}$, so $V := 2 L U$. Dividing by $L > 0$, the $(V / K)$-EF guarantee of Theorem 2 for $\tilde{u}$ reads $L u_k(x_k) \ge L u_k(x_{k'}) - \frac{2 L U}{K}$, which is identically $\delta$-EF for the unscaled utilities $u$ with $\delta = 2 U / K$.
- **Exact balance:**
  $$\sum_{t \in T} S_t = n R + S_{\mathrm{top}} + S_{\mathrm{bot}} = Q R_0 n + R_0 n + (R_0 n + M_{\mathrm{interp}}) = (Q + 2) R_0 n + M_{\mathrm{interp}} = R' n + M_{\mathrm{interp}} = N'.$$

### 2.3 Polynomial-time LP recovery of a feasible raw dual

Given any exact fPO, $\delta$-EF allocation $x \in \mathcal{P}(N', T, S)$ (from Theorem 2), Theorem 2(2) guarantees the existence of $(w, p, \alpha) \in \mathbb{R}_{>0}^{N'} \times \mathbb{R}^T \times \mathbb{R}^{N'}$ satisfying $w_k u_{k, t} \le p_t + \alpha_k$ for all $k, t$, with equality whenever $x_{k, t} > 0$. By positive homogeneity of this system, dividing by $\min_{k \in N'} w_k > 0$ preserves feasibility and enforces $w_k \ge 1$ for all $k \in N'$. Scaling prices and potentials by $L$ gives the equivalent rational linear feasibility system:
$$w_k \ge 1 \;\; (\forall k \in N'), \qquad p_t + \alpha_k \ge w_k \tilde{u}_{k, t} \;\; (\forall k \in N',\, t \in T), \qquad p_t + \alpha_k = w_k \tilde{u}_{k, t} \;\; (\forall (k, t) \text{ with } x_{k, t} > 0).$$
This LP has $2 N' + n + 2$ variables, $O(N' n)$ constraints, and integer coefficients bounded by $2 L U$ (bit-length $O(\log(L U))$). Therefore a polynomial-time LP solver computes an exact rational feasible solution (and rescaling $p, \alpha$ by $1/L$ yields a feasible dual for unscaled $u$) in time $\mathrm{poly}(N', n, \log(L U))$. Crucially, the entire downstream extraction succeeds for **any** feasible raw dual returned by the solver.

### 2.4 Full proof of Lemma 1

**Lemma 1.** *From any feasible raw dual $(w, p, \alpha)$ with $w > 0$, there exists a shifted and rescaled feasible dual (still denoted $(w, p, \alpha)$) satisfying $p_{\mathrm{bot}} = 0$, $p_{\mathrm{top}} = 1$, $p_t \ge 0$ for all $t \in T$, $\alpha_k \ge 0$ for all $k \in N'$, and $W_{\max} := \max_{k \in N'} w_k \le 1 / U$.*

**Proof.**
1. *Nonnegativity of $p$ and $\alpha$:* Shift $(p_t, \alpha_k) \mapsto (p_t - p_{\mathrm{bot}}, \alpha_k + p_{\mathrm{bot}})$. Since $(p_t - p_{\mathrm{bot}}) + (\alpha_k + p_{\mathrm{bot}}) = p_t + \alpha_k$, all dual feasibility and complementary slackness conditions remain valid, and now $p_{\mathrm{bot}} = 0$.
   Because $\sum_{k \in N'} x_{k, g_{\mathrm{bot}}} = S_{\mathrm{bot}} = R_0 n + M_{\mathrm{interp}} \ge 1$, there exists some agent $r \in N'$ with $x_{r, g_{\mathrm{bot}}} > 0$. Complementary slackness for $(r, g_{\mathrm{bot}})$ gives
   $$p_{\mathrm{bot}} + \alpha_r = w_r u_{r, g_{\mathrm{bot}}} = w_r \cdot 0 = 0 \implies \alpha_r = 0.$$
   Applying dual feasibility of agent $r$ to every $t \in T$ yields $p_t = p_t + \alpha_r \ge w_r u_{r, t} \ge 0$ (since $w_r > 0$ and $u_{r, t} \ge 0$). Applying dual feasibility on $g_{\mathrm{bot}}$ for every $k \in N'$ yields $\alpha_k = p_{\mathrm{bot}} + \alpha_k \ge w_k u_{k, g_{\mathrm{bot}}} = 0$.

2. *Universal gold share upper bound $x_{k, g_{\mathrm{top}}} \le 51/100$:* The average gold share across all agents is
   $$\frac{1}{N'} \sum_{k \in N'} x_{k, g_{\mathrm{top}}} = \frac{S_{\mathrm{top}}}{N'} = \frac{R_0 n}{(Q + 2) R_0 n + M_{\mathrm{interp}}} < \frac{R_0 n}{Q R_0 n} = \frac{1}{Q} = \eta \le \frac{1}{100}.$$
   Hence there exists an agent $j_0 \in N'$ with $x_{j_0, g_{\mathrm{top}}} \le \eta$.
   Notice that for *every* agent $k \in N'$ and *every* $y \in \Delta(T)$, since $u_{k, g_{\mathrm{top}}} = 2 U$, $u_{k, g_{\mathrm{bot}}} = 0$, and $u_{k, g} \in [1, U]$ for $g \in G$,
   $$2 U y_{g_{\mathrm{top}}} \le u_k(y) = 2 U y_{g_{\mathrm{top}}} + \sum_{g \in G} u_{k, g} y_g \le 2 U y_{g_{\mathrm{top}}} + U(1 - y_{g_{\mathrm{top}}}) = U(1 + y_{g_{\mathrm{top}}}).$$
   In particular, $u_{j_0}(x_{j_0}) \le U(1 + x_{j_0, g_{\mathrm{top}}}) \le U(1 + \eta)$. Now for *every* agent $k \in N'$, $\delta$-EF of $j_0$ toward $k$ gives
   $$2 U x_{k, g_{\mathrm{top}}} \le u_{j_0}(x_k) \le u_{j_0}(x_{j_0}) + \delta \le U(1 + \eta) + \delta \le U\Bigl(1 + \frac{1}{100}\Bigr) + \frac{U}{100} = \frac{102}{100} U.$$
   Dividing by $2 U > 0$ yields $x_{k, g_{\mathrm{top}}} \le \frac{51}{100}$, and hence $1 - x_{k, g_{\mathrm{top}}} \ge \frac{49}{100} > 0$ for every $k \in N'$.

3. *Positivity of $p_{\mathrm{top}}$ and bound $W_{\max} \le 1/U$:* Fix any $k \in N'$. Since $u_k(g_{\mathrm{top}}) = 2 U$ and $u_k(x_k) \le U(1 + x_{k, g_{\mathrm{top}}})$,
   $$u_k(g_{\mathrm{top}}) - u_k(x_k) \ge 2 U - U(1 + x_{k, g_{\mathrm{top}}}) = U(1 - x_{k, g_{\mathrm{top}}}).$$
   Summing complementary slackness $w_k u_{k, t} = p_t + \alpha_k$ over $t$ with weights $x_{k, t}$ (which sum to $1$) gives exact dual optimality on $x_k$: $w_k u_k(x_k) = p(x_k) + \alpha_k$, where $p(y) := \sum_{t \in T} p_t y_t$. Subtracting this from dual feasibility on $g_{\mathrm{top}}$, $w_k u_k(g_{\mathrm{top}}) \le p_{\mathrm{top}} + \alpha_k$, eliminates $\alpha_k$:
   $$w_k\bigl(u_k(g_{\mathrm{top}}) - u_k(x_k)\bigr) \le p_{\mathrm{top}} - p(x_k).$$
   Since $p_t \ge 0$ and $x_{k, t} \ge 0$ for all $t \in T$, we have $p(x_k) \ge p_{\mathrm{top}} x_{k, g_{\mathrm{top}}}$, so $p_{\mathrm{top}} - p(x_k) \le p_{\mathrm{top}}(1 - x_{k, g_{\mathrm{top}}})$. Chaining these inequalities with $w_k > 0$:
   $$0 < w_k U(1 - x_{k, g_{\mathrm{top}}}) \le w_k\bigl(u_k(g_{\mathrm{top}}) - u_k(x_k)\bigr) \le p_{\mathrm{top}} - p(x_k) \le p_{\mathrm{top}}(1 - x_{k, g_{\mathrm{top}}}).$$
   Dividing by $1 - x_{k, g_{\mathrm{top}}} \ge \frac{49}{100} > 0$ yields $0 < w_k U \le p_{\mathrm{top}}$, forcing $p_{\mathrm{top}} > 0$.
   Finally, rescaling $(w, p, \alpha) \mapsto (w / p_{\mathrm{top}}, p / p_{\mathrm{top}}, \alpha / p_{\mathrm{top}})$ preserves all dual feasibility and complementary slackness relations, preserves $p_{\mathrm{bot}} = 0$, $p_t \ge 0$, $\alpha_k \ge 0$, sets $p_{\mathrm{top}} = 1$, and gives $w_k \le 1 / U$ for every $k \in N'$, i.e., $W_{\max} \le 1 / U$. $\blacksquare$

---

## 3. Proof of Lemma 2 (Spending Equalization via Star Interpolation)

Fix any $i \in \{2, \dots, n\}$ and any clone index $r \in \{1, \dots, R'\}$, and consider the ray of $L + 1$ agents
$$a_0 := 1^{(1)}, \quad a_1 := a_{i, 1}, \quad \dots, \quad a_{L-1} := a_{i, L-1}, \quad a_L := i^{(r)}.$$
Agent $a_\ell$ ($\ell = 0, \dots, L$) has utility vector $u^{(\ell)} = (1 - \frac{\ell}{L}) u_1 + \frac{\ell}{L} u_i$ on $T$ (this holds on $g_{\mathrm{top}}$ and $g_{\mathrm{bot}}$ as well, since $u_1$ and $u_i$ agree there). Define $\phi(y) := u_i(y) - u_1(y)$ for $y \in \Delta(T)$. Because $u_i$ and $u_1$ agree on $g_{\mathrm{top}}, g_{\mathrm{bot}}$ and lie in $[1, U]$ on $G$, we have $|u_{i, t} - u_{1, t}| \le U - 1 < U$ for all $t \in T$, so $\phi(y) \in [-U, U]$ for all $y \in \Delta(T)$. Moreover, $u^{(\ell+1)}(y) - u^{(\ell)}(y) = \frac{1}{L}\phi(y)$. Define
$$\Delta_\ell := \phi(x_{a_{\ell+1}}) - \phi(x_{a_\ell}) \qquad (\ell = 0, \dots, L - 1).$$

### (i) Approximate monotonicity lower bound $\Delta_\ell \ge -2 L \delta$

By $\delta$-EF of $a_\ell$ toward $a_{\ell+1}$ and $\delta$-EF of $a_{\ell+1}$ toward $a_\ell$:
$$u^{(\ell)}(x_{a_\ell}) - u^{(\ell)}(x_{a_{\ell+1}}) \ge -\delta, \qquad u^{(\ell+1)}(x_{a_{\ell+1}}) - u^{(\ell+1)}(x_{a_\ell}) \ge -\delta.$$
Adding these two inequalities yields
$$\frac{1}{L}\Delta_\ell = \frac{1}{L}\bigl(\phi(x_{a_{\ell+1}}) - \phi(x_{a_\ell})\bigr) = \bigl(u^{(\ell+1)} - u^{(\ell)}\bigr)(x_{a_{\ell+1}} - x_{a_\ell}) \ge -2\delta.$$
Multiplying by $L > 0$ gives $\Delta_\ell \ge -2 L \delta$.

### (ii) Symmetric two-way step bounds

First note that for *any* two agents $k, k' \in N'$, subtracting dual feasibility of $k$ on $x_{k'}$ ($w_k u_k(x_{k'}) \le p(x_{k'}) + \alpha_k$) from dual optimality of $k$ on $x_k$ ($w_k u_k(x_k) = p(x_k) + \alpha_k$) cancels $\alpha_k$ and yields
$$p(x_k) - p(x_{k'}) \le w_k\bigl(u_k(x_k) - u_k(x_{k'})\bigr). \tag{$\star$}$$
Let $\Delta_\ell^+ := \max(\Delta_\ell, 0) \ge 0$ and $\Delta_\ell^- := \max(-\Delta_\ell, 0) \ge 0$, so $\Delta_\ell = \Delta_\ell^+ - \Delta_\ell^-$.

- **Upward step bound:** Applying ($\star$) with $(k, k') = (a_{\ell+1}, a_\ell)$ and substituting $u^{(\ell+1)} = u^{(\ell)} + \frac{1}{L}\phi$:
  \begin{align*}
  p(x_{a_{\ell+1}}) - p(x_{a_\ell})
  &\le w_{a_{\ell+1}}\bigl(u^{(\ell+1)}(x_{a_{\ell+1}}) - u^{(\ell+1)}(x_{a_\ell})\bigr) \\
  &= w_{a_{\ell+1}}\Bigl(u^{(\ell)}(x_{a_{\ell+1}}) - u^{(\ell)}(x_{a_\ell}) + \frac{1}{L}\bigl(\phi(x_{a_{\ell+1}}) - \phi(x_{a_\ell})\bigr)\Bigr) \\
  &= w_{a_{\ell+1}}\Bigl(u^{(\ell)}(x_{a_{\ell+1}}) - u^{(\ell)}(x_{a_\ell}) + \frac{1}{L}\Delta_\ell\Bigr).
  \end{align*}
  By $\delta$-EF of $a_\ell$ toward $a_{\ell+1}$, $u^{(\ell)}(x_{a_{\ell+1}}) - u^{(\ell)}(x_{a_\ell}) \le \delta$. Using $\Delta_\ell \le \Delta_\ell^+$ and $0 < w_{a_{\ell+1}} \le W_{\max}$ (with $\delta + \frac{1}{L}\Delta_\ell^+ \ge 0$),
  $$p(x_{a_{\ell+1}}) - p(x_{a_\ell}) \le W_{\max}\Bigl(\delta + \frac{1}{L}\Delta_\ell^+\Bigr).$$

- **Downward step bound:** Applying ($\star$) with $(k, k') = (a_\ell, a_{\ell+1})$ and substituting $u^{(\ell)} = u^{(\ell+1)} - \frac{1}{L}\phi$:
  \begin{align*}
  p(x_{a_\ell}) - p(x_{a_{\ell+1}})
  &\le w_{a_\ell}\bigl(u^{(\ell)}(x_{a_\ell}) - u^{(\ell)}(x_{a_{\ell+1}})\bigr) \\
  &= w_{a_\ell}\Bigl(u^{(\ell+1)}(x_{a_\ell}) - u^{(\ell+1)}(x_{a_{\ell+1}}) - \frac{1}{L}\phi(x_{a_\ell}) + \frac{1}{L}\phi(x_{a_{\ell+1}})\Bigr) \\
  &= w_{a_\ell}\Bigl(u^{(\ell+1)}(x_{a_\ell}) - u^{(\ell+1)}(x_{a_{\ell+1}}) + \frac{1}{L}\Delta_\ell\Bigr).
  \end{align*}
  **Why $+\frac{1}{L}\Delta_\ell$ has a plus sign in both directions:** Moving from the upward step to the downward step simultaneously reverses two signs: replacing $u^{(\ell+1)} = u^{(\ell)} + \frac{1}{L}\phi$ by $u^{(\ell)} = u^{(\ell+1)} - \frac{1}{L}\phi$ negates the $\frac{1}{L}\phi$ term, *and* swapping the bundles $x_{a_{\ell+1}} - x_{a_\ell}$ to $x_{a_\ell} - x_{a_{\ell+1}}$ negates the argument of $\phi$. The two minus signs cancel: $(-\frac{1}{L}\phi)(x_{a_\ell} - x_{a_{\ell+1}}) = +\frac{1}{L}(\phi(x_{a_{\ell+1}}) - \phi(x_{a_\ell})) = +\frac{1}{L}\Delta_\ell$.

  By $\delta$-EF of $a_{\ell+1}$ toward $a_\ell$, $u^{(\ell+1)}(x_{a_\ell}) - u^{(\ell+1)}(x_{a_{\ell+1}}) \le \delta$. Using $\Delta_\ell \le \Delta_\ell^+$ and $0 < w_{a_\ell} \le W_{\max}$,
  $$p(x_{a_\ell}) - p(x_{a_{\ell+1}}) \le W_{\max}\Bigl(\delta + \frac{1}{L}\Delta_\ell^+\Bigr).$$

Combining both directions yields $|p(x_{a_{\ell+1}}) - p(x_{a_\ell})| \le W_{\max}(\delta + \frac{1}{L}\Delta_\ell^+)$ for all $\ell \in \{0, \dots, L - 1\}$.

### (iii) Telescoping, hub clones, and two-ray triangle inequality

From (i), $\Delta_\ell \ge -2 L \delta$ implies $\Delta_\ell^- = \max(-\Delta_\ell, 0) \le 2 L \delta$. Hence, for any $0 \le a \le b \le L$, since $\phi(x_{a_b}), \phi(x_{a_a}) \in [-U, U]$ implies $\phi(x_{a_b}) - \phi(x_{a_a}) \le 2 U$ and $b - a \le L$,
$$\sum_{\ell=a}^{b-1} \Delta_\ell^+ = \sum_{\ell=a}^{b-1} \Delta_\ell + \sum_{\ell=a}^{b-1} \Delta_\ell^- = \bigl(\phi(x_{a_b}) - \phi(x_{a_a})\bigr) + \sum_{\ell=a}^{b-1} \Delta_\ell^- \le 2 U + (b - a)(2 L \delta) \le 2 U + 2 L^2 \delta.$$
Summing the two-way step bound via the triangle inequality gives
$$|p(x_{a_b}) - p(x_{a_a})| \le \sum_{\ell=a}^{b-1} |p(x_{a_{\ell+1}}) - p(x_{a_\ell})| \le W_{\max}\Bigl((b - a)\delta + \frac{1}{L}\sum_{\ell=a}^{b-1} \Delta_\ell^+\Bigr) \le W_{\max}\Bigl(L\delta + \frac{2 U}{L} + 2 L \delta\Bigr) = W_{\max}\Bigl(\frac{2 U}{L} + 3 L \delta\Bigr).$$
In particular, taking $a = 0$ ($a_0 = 1^{(1)}$), every interpolating agent $a_{i, \ell}$ and every clone $i^{(r)}$ ($i \ge 2$) satisfies $|p(x_k) - p(x_{1^{(1)}})| \le W_{\max}(\frac{2 U}{L} + 3 L \delta)$.

For any hub clone $k = 1^{(r)}$ ($r \in \{1, \dots, R'\}$), $1^{(r)}$ and $1^{(1)}$ share the exact same utility vector $u_1$. Applying ($\star$) in both directions together with two-sided $\delta$-EF gives
$$|p(x_{1^{(r)}}) - p(x_{1^{(1)}})| \le W_{\max}\delta \le W_{\max}\Bigl(\frac{2 U}{L} + 3 L \delta\Bigr)$$
(as $L \ge 1$ and $2 U / L > 0$). Thus *every* agent $k \in N'$ satisfies $|p(x_k) - p(x_{1^{(1)}})| \le W_{\max}(\frac{2 U}{L} + 3 L \delta)$.

By the triangle inequality across two rays meeting at the hub $1^{(1)}$, together with $W_{\max} \le 1 / U$ (Lemma 1) and $\delta = 2 U / K$, for *every* pair $k_1, k_2 \in N'$:
$$|p(x_{k_1}) - p(x_{k_2})| \le |p(x_{k_1}) - p(x_{1^{(1)}})| + |p(x_{1^{(1)}}) - p(x_{k_2})| \le W_{\max}\Bigl(\frac{4 U}{L} + 6 L \delta\Bigr) \le \frac{1}{U}\Bigl(\frac{4 U}{L} + \frac{12 L U}{K}\Bigr) = \frac{4}{L} + \frac{12 L}{K} \le \frac{6}{L} + \frac{42 L}{K} =: \Delta_p.$$
Finally, letting $B := \frac{1}{N'} \sum_{k' \in N'} p(x_{k'})$ be the global average spending, averaging over $k' \in N'$ gives for every $k \in N'$:
$$|p(x_k) - B| = \left|\frac{1}{N'} \sum_{k' \in N'} \bigl(p(x_k) - p(x_{k'})\bigr)\right| \le \frac{1}{N'} \sum_{k' \in N'} |p(x_k) - p(x_{k'})| \le \Delta_p. \qquad \blacksquare$$

---

## 4. Proof of Lemma 3 and Doubly Stochastic Repair $\hat{x}$

### 4.1 Proof of Lemma 3

1. **Budget lower bound $B \ge \frac{1}{2 Q} > 0$ and $\Delta_p \le \frac{1}{4 Q} \le \frac{B}{2}$:**
   By exact market clearing ($\sum_{k \in N'} x_{k, t} = S_t$), nonnegativity $p_t \ge 0$, and $p_{\mathrm{top}} = 1$ (Lemma 1):
   $$N' B = \sum_{k \in N'} p(x_k) = \sum_{t \in T} S_t p_t \ge S_{\mathrm{top}} p_{\mathrm{top}} = R_0 n.$$
   Using $M_{\mathrm{interp}} = R_0 \le R_0 n$ and $Q \ge 100$ (so $Q + 3 \le 2 Q$),
   $$N' = (Q + 2) R_0 n + M_{\mathrm{interp}} = (Q + 2) R_0 n + R_0 \le (Q + 3) R_0 n \le 2 Q R_0 n.$$
   Hence
   $$B \ge \frac{R_0 n}{N'} \ge \frac{R_0 n}{2 Q R_0 n} = \frac{1}{2 Q} > 0.$$
   Next, substituting $L = 768 n Q U E^2$ and $K = 5376 n Q U L E^2$ (noting $768 / 6 = 128$ and $5376 / 42 = 128$):
   $$\frac{6}{L} = \frac{1}{128 n Q U E^2} \le \frac{1}{8 Q}, \qquad \frac{42 L}{K} = \frac{1}{128 n Q U E^2} \le \frac{1}{8 Q},$$
   so $\Delta_p = \frac{6}{L} + \frac{42 L}{K} \le \frac{1}{8 Q} + \frac{1}{8 Q} = \frac{1}{4 Q} \le \frac{B}{2}$.

2. **Real-good price cap $\frac{p_g}{B} \le 2 n$ for every $g \in G$:**
   Using $p_t \ge 0$, $S_g = R = Q R_0$, and $N' \le 2 Q R_0 n = 2 R n$:
   $$R p_g = S_g p_g \le \sum_{t \in T} S_t p_t = N' B \le 2 R n B.$$
   Dividing by $R B > 0$ gives $\frac{p_g}{B} \le 2 n$.

3. **Weight floor $\frac{w_k}{B} \ge \frac{1}{4 U}$ for every $k \in N'$:**
   For every $k \in N'$, Lemma 2 and Lemma 3(1) yield $p(x_k) \ge B - \Delta_p \ge B / 2$. By Lemma 1, $\alpha_k \ge 0$ and $x_{k, g_{\mathrm{top}}} \le \frac{51}{100}$, so $u_k(x_k) \le U(1 + x_{k, g_{\mathrm{top}}}) \le 1.51 U \le 2 U$. Dual optimality on $x_k$ (with $w_k > 0$) gives
   $$2 U w_k \ge w_k u_k(x_k) = p(x_k) + \alpha_k \ge p(x_k) \ge \frac{B}{2}.$$
   Dividing by $2 U B > 0$ yields $\frac{w_k}{B} \ge \frac{1}{4 U}$. $\blacksquare$

### 4.2 Clone-averaged matrix, deficit/gold-loss bounds, and rank-1 repair $\hat{x}$

Define the clone-averaged matrix on original goods $G$:
$$\bar{x}_{i, g} := \frac{1}{R'} \sum_{r=1}^{R'} x_{i^{(r)}, g} \ge 0 \qquad (i \in [n],\; g \in G),$$
with row sums $r_i := \sum_{g \in G} \bar{x}_{i, g}$, column sums $c_g := \sum_{i=1}^n \bar{x}_{i, g}$, and $\gamma := \frac{2 n + 1}{Q}$.

- **Row deficits:** Since $\sum_{t \in T} x_{i^{(r)}, t} = 1$,
  $$0 \le 1 - r_i = \frac{1}{R'} \sum_{r=1}^{R'} \bigl(x_{i^{(r)}, g_{\mathrm{top}}} + x_{i^{(r)}, g_{\mathrm{bot}}}\bigr) \le \frac{S_{\mathrm{top}} + S_{\mathrm{bot}}}{R'} = \frac{R_0 n + (R_0 n + R_0)}{(Q + 2) R_0} = \frac{2 n + 1}{Q + 2} < \frac{2 n + 1}{Q} = \gamma.$$
- **Column deficits:** Each good $g \in G$ has total supply $S_g = R = Q R_0$. The $M_{\mathrm{interp}} = R_0$ interpolating agents each have total bundle size $1$, so together they consume between $0$ and $R_0$ units of $g$. Thus the clones consume
  $$R - R_0 \le \sum_{i=1}^n \sum_{r=1}^{R'} x_{i^{(r)}, g} \le R.$$
  Dividing by $R' = (Q + 2) R_0$ gives $\frac{Q - 1}{Q + 2} \le c_g \le \frac{Q}{Q + 2} < 1$, and subtracting from $1$ yields
  $$0 < \frac{2}{Q + 2} \le 1 - c_g \le \frac{3}{Q + 2} < \frac{2 n + 1}{Q} = \gamma.$$
- **Gold utility loss:** Since $u_{i, g_{\mathrm{bot}}} = 0$ and $u_{i, g_{\mathrm{top}}} = 2 U$,
  $$\frac{1}{R'} \sum_{r=1}^{R'} u_i(x_{i^{(r)}}) - u_i(\bar{x}_i) = \frac{1}{R'} \sum_{r=1}^{R'} 2 U x_{i^{(r)}, g_{\mathrm{top}}} \le \frac{2 U S_{\mathrm{top}}}{R'} = \frac{2 U R_0 n}{(Q + 2) R_0} = \frac{2 U n}{Q + 2} < \frac{U(2 n + 1)}{Q} = U \gamma.$$

**Rank-1 doubly stochastic repair.** Define
$$D := \sum_{i=1}^n (1 - r_i) = n - \sum_{i=1}^n \sum_{g \in G} \bar{x}_{i, g} = \sum_{g \in G} (1 - c_g) \ge \frac{2 n}{Q + 2} > 0,$$
and set
$$\hat{x}_{i, g} := \bar{x}_{i, g} + \frac{(1 - r_i)(1 - c_g)}{D} \qquad (i \in [n],\; g \in G).$$
- **Nonnegativity and monotonicity:** Since $1 - r_i \ge 0$, $1 - c_g > 0$, and $D > 0$, we have $\hat{x}_{i, g} \ge \bar{x}_{i, g} \ge 0$.
- **Conditions 1–2 of Definition 1 hold identically:**
  $$\sum_{i=1}^n \hat{x}_{i, g} = c_g + \frac{1 - c_g}{D} \sum_{i=1}^n (1 - r_i) = c_g + (1 - c_g) = 1 \quad (\forall g \in G),$$
  $$\sum_{g \in G} \hat{x}_{i, g} = r_i + \frac{1 - r_i}{D} \sum_{g \in G} (1 - c_g) = r_i + (1 - r_i) = 1 \quad (\forall i \in [n]).$$
  In particular, $\sum_{g \in G} (\hat{x}_{i, g} - \bar{x}_{i, g}) = 1 - r_i < \gamma$.
- **Utility preservation:** Because $\hat{x}_{i, g} \ge \bar{x}_{i, g}$ and $u_{i, g} \ge 1 > 0$ for all $g \in G$,
  $$u_i(\hat{x}_i) \ge u_i(\bar{x}_i) \ge \frac{1}{R'} \sum_{r=1}^{R'} u_i(x_{i^{(r)}}) - U \gamma.$$
- **Normalized budget bound $\hat{p}(\hat{x}_i) \le 1 + \varepsilon'$:** Set $\hat{p}_g := p_g / B \ge 0$, $\theta := \frac{\varepsilon}{16 n U} = \frac{1}{16 n U E}$, and $\varepsilon' := \frac{\Delta_p}{B} + 2 n \gamma$. First bound $\varepsilon'$ using $B \ge \frac{1}{2 Q}$ (so $\frac{\Delta_p}{B} \le 2 Q \Delta_p = \frac{12 Q}{L} + \frac{84 Q L}{K}$) and $2 n + 1 \le 3 n$:
  $$\frac{12 Q}{L} = \frac{12}{768 n U E^2} = \frac{1}{64 n U E^2}, \qquad \frac{84 Q L}{K} = \frac{84}{5376 n U E^2} = \frac{1}{64 n U E^2},$$
  $$2 n \gamma = \frac{2 n (2 n + 1)}{Q} \le \frac{6 n^2}{192 n^3 U E^2} = \frac{1}{32 n U E^2}.$$
  Summing the three terms gives
  $$\varepsilon' = \frac{\Delta_p}{B} + 2 n \gamma \le \frac{1}{64 n U E^2} + \frac{1}{64 n U E^2} + \frac{1}{32 n U E^2} = \frac{1}{16 n U E^2} = \theta \varepsilon.$$
  Now, since $p_{\mathrm{top}}, p_{\mathrm{bot}} \ge 0$, we have $p(\bar{x}_i) = \frac{1}{R'} \sum_{r=1}^{R'} \sum_{g \in G} p_g x_{i^{(r)}, g} \le \frac{1}{R'} \sum_{r=1}^{R'} p(x_{i^{(r)}}) \le B + \Delta_p$ (Lemma 2). Using $\hat{x}_{i, g} - \bar{x}_{i, g} \ge 0$ and $\hat{p}_g = p_g / B \le 2 n$ (Lemma 3(2)):
  $$\hat{p}(\hat{x}_i) = \frac{p(\bar{x}_i)}{B} + \sum_{g \in G} \frac{p_g}{B}(\hat{x}_{i, g} - \bar{x}_{i, g}) \le \frac{B + \Delta_p}{B} + 2 n \sum_{g \in G} (\hat{x}_{i, g} - \bar{x}_{i, g}) = 1 + \frac{\Delta_p}{B} + 2 n (1 - r_i) < 1 + \frac{\Delta_p}{B} + 2 n \gamma = 1 + \varepsilon'.$$

---

## 5. Step 4 (Two-Case HZ Normalization) and Proof of Theorem 1

Let $\hat{p}_{\min} := \min_{g \in G} \hat{p}_g \ge 0$. Conditions 1 and 2 of Definition 1 are already established identically by Section 4. We split into two exhaustive cases relative to $1 - \theta$:

### Case A: $\hat{p}_{\min} \le 1 - \theta$

Since $1 - \hat{p}_{\min} \ge \theta > 0$, define
$$p^{\mathrm{HZ}}_g := \frac{\hat{p}_g - \hat{p}_{\min}}{1 - \hat{p}_{\min}} \qquad (g \in G).$$
- **Condition 3 (Price normalization):** Clearly $p^{\mathrm{HZ}}_g \ge 0$ for all $g \in G$, and attaining $\hat{p}_g = \hat{p}_{\min}$ gives $\min_{g \in G} p^{\mathrm{HZ}}_g = 0$.
- **Condition 4 (Approximate budget):** Since $\sum_{g \in G} \hat{x}_{i, g} = 1$, $\hat{p}(\hat{x}_i) \le 1 + \varepsilon'$, $1 - \hat{p}_{\min} \ge \theta$, and $\varepsilon' \le \theta \varepsilon$:
  $$p^{\mathrm{HZ}}(\hat{x}_i) = \frac{\hat{p}(\hat{x}_i) - \hat{p}_{\min}}{1 - \hat{p}_{\min}} \le \frac{(1 + \varepsilon') - \hat{p}_{\min}}{1 - \hat{p}_{\min}} = 1 + \frac{\varepsilon'}{1 - \hat{p}_{\min}} \le 1 + \frac{\varepsilon'}{\theta} \le 1 + \varepsilon.$$
- **Condition 5 (Approximate utility optimality):** Take any $y \in \Delta(G)$ with $p^{\mathrm{HZ}}(y) \le 1$. Since $\sum_{g \in G} y_g = 1$ and $1 - \hat{p}_{\min} > 0$,
  $$p^{\mathrm{HZ}}(y) = \frac{\hat{p}(y) - \hat{p}_{\min}}{1 - \hat{p}_{\min}} \le 1 \iff \hat{p}(y) \le 1 \iff p(y) \le B.$$
  Viewing $y$ in $\Delta(T)$ with zero mass on $g_{\mathrm{top}}, g_{\mathrm{bot}}$, dual optimality of clone $i^{(r)}$ on $x_{i^{(r)}}$ minus dual feasibility on $y$ cancels $\alpha_{i^{(r)}}$ and yields
  $$w_{i^{(r)}}\bigl(u_i(x_{i^{(r)}}) - u_i(y)\bigr) \ge p(x_{i^{(r)}}) - p(y) \ge (B - \Delta_p) - B = -\Delta_p.$$
  Dividing by $w_{i^{(r)}} > 0$ and applying Lemma 3(3) ($w_{i^{(r)}} / B \ge \frac{1}{4 U}$, so $1 / w_{i^{(r)}} \le 4 U / B$),
  $$u_i(x_{i^{(r)}}) - u_i(y) \ge -\frac{\Delta_p}{w_{i^{(r)}}} \ge -4 U \frac{\Delta_p}{B}.$$
  Averaging over $r = 1, \dots, R'$ and combining with $u_i(\hat{x}_i) \ge \frac{1}{R'} \sum_{r=1}^{R'} u_i(x_{i^{(r)}}) - U \gamma$:
  $$u_i(\hat{x}_i) - u_i(y) \ge -4 U \frac{\Delta_p}{B} - U \gamma \ge -4 U\Bigl(\frac{\Delta_p}{B} + 2 n \gamma\Bigr) = -4 U \varepsilon' \ge -4 U \cdot \frac{1}{16 n U E^2} = -\frac{\varepsilon^2}{4 n} \ge -\varepsilon.$$
  By utility-shift invariance on $\Delta(G)$, $u^0_i(\hat{x}_i) \ge u^0_i(y) - \varepsilon$.

### Case B: $\hat{p}_{\min} > 1 - \theta$

Define $p^{\mathrm{HZ}}_g := 0$ for all $g \in G$.
- **Conditions 3–4:** Nonnegativity $p^{\mathrm{HZ}}_g = 0 \ge 0$, normalization $\min_g p^{\mathrm{HZ}}_g = 0$, and budget $p^{\mathrm{HZ}}(\hat{x}_i) = 0 \le 1 + \varepsilon$ hold trivially.
- **Condition 5:** By doubly stochasticity of $\hat{x}$ ($\sum_{i=1}^n \hat{x}_{i, h} = 1$ for every $h \in G$) and $\hat{p}(\hat{x}_i) \le 1 + \varepsilon'$,
  $$\sum_{h \in G} \hat{p}_h = \sum_{h \in G} \hat{p}_h \sum_{i=1}^n \hat{x}_{i, h} = \sum_{i=1}^n \hat{p}(\hat{x}_i) \le n(1 + \varepsilon').$$
  For every $g \in G$, each of the other $n - 1$ goods $h \neq g$ satisfies $\hat{p}_h \ge \hat{p}_{\min} > 1 - \theta$, so
  $$\hat{p}_g = \sum_{h \in G} \hat{p}_h - \sum_{h \neq g} \hat{p}_h < n(1 + \varepsilon') - (n - 1)(1 - \theta) = 1 + n \varepsilon' + (n - 1)\theta \le 1 + n \varepsilon' + n \theta.$$
  Therefore, *every* $y \in \Delta(G)$ satisfies $p(y) = B \hat{p}(y) \le B(1 + n \varepsilon' + n \theta)$. For each clone $i^{(r)}$, dual optimality minus dual feasibility and Lemma 3(3) give
  $$u_i(x_{i^{(r)}}) - u_i(y) \ge \frac{p(x_{i^{(r)}}) - p(y)}{w_{i^{(r)}}} \ge \frac{(B - \Delta_p) - B(1 + n \varepsilon' + n \theta)}{w_{i^{(r)}}} \ge -4 U\Bigl(\frac{\Delta_p}{B} + n \varepsilon' + n \theta\Bigr).$$
  Averaging over $r = 1, \dots, R'$ and subtracting the gold utility loss $U \gamma$ yields
  $$u_i(\hat{x}_i) - u_i(y) \ge -4 U \frac{\Delta_p}{B} - 4 U n \varepsilon' - 4 U n \theta - U \gamma.$$
  Bounding each of the four error terms using $\frac{\Delta_p}{B} \le 2 Q \Delta_p = \frac{1}{32 n U E^2}$, $\varepsilon' \le \frac{1}{16 n U E^2}$, $\theta = \frac{\varepsilon}{16 n U}$, and $U \gamma = U \frac{2n+1}{Q} \le \frac{3 n U}{192 n^3 U E^2} = \frac{1}{64 n^2 E^2}$:
  $$4 U \frac{\Delta_p}{B} \le \frac{1}{8 n E^2} \le \frac{\varepsilon}{8}, \qquad 4 U n \varepsilon' \le \frac{1}{4 E^2} \le \frac{\varepsilon}{4}, \qquad 4 U n \theta = \frac{\varepsilon}{4}, \qquad U \gamma \le \frac{1}{64 n^2 E^2} \le \frac{\varepsilon}{8}.$$
  Hence
  $$u_i(\hat{x}_i) - u_i(y) \ge -\Bigl(\frac{\varepsilon}{8} + \frac{\varepsilon}{4} + \frac{\varepsilon}{4} + \frac{\varepsilon}{8}\Bigr) = -\frac{3}{4}\varepsilon > -\varepsilon,$$
  so $u^0_i(\hat{x}_i) \ge u^0_i(y) - \varepsilon$, establishing Condition 5.

### Chaining Theorem 3 with Theorem 2, polynomial bounds, and Theorem 1

Substituting the parameter definitions sequentially (with $V = 2 L U$ and $R_0 = (n - 1)(L - 1) \le n L$):
- $Q = 192 n^3 U E^2 = O(n^3 U E^2)$;
- $L = 768 n Q U E^2 = 147{,}456\, n^4 U^2 E^4 = O(n^4 U^2 E^4)$;
- $v_{\max} \le V = 2 L U = 294{,}912\, n^4 U^3 E^4 = O(n^4 U^3 E^4)$;
- $K = 5376 n Q U L E^2 = 152{,}202{,}895{,}360\, n^8 U^4 E^8 = O(n^8 U^4 E^8)$;
- $R_0 = (n - 1)(L - 1) \le n L = 147{,}456\, n^5 U^2 E^4 = O(n^5 U^2 E^4)$;
- $R' = (Q + 2) R_0 = O(n^8 U^3 E^6)$;
- $N' = (Q + 2) R_0 n + R_0 \le 2 Q R_0 n \le 2 (192 n^3 U E^2)(147{,}456 n^5 U^2 E^4) n = 56{,}623{,}104\, n^9 U^3 E^6 = O(n^9 U^3 E^6)$;
- $m = K N'$ satisfies $N' \mid m$ and
  $$m \le (152{,}202{,}895{,}360\, n^8 U^4 E^8)(56{,}623{,}104\, n^9 U^3 E^6) = 8{,}618{,}200{,}836{,}926{,}865{,}408\, n^{17} U^7 E^{14} = O(n^{17} U^7 E^{14}).$$

**Completing Theorem 1:** Given an $\varepsilon$-HZ instance with $\varepsilon = 1/E = 1/\mathrm{poly}(n)$ ($E = \mathrm{poly}(n)$) and $4$-valued rational utilities in $[0, 1]$ (giving integer $u^0 \in \{0, \dots, U_0\}^{n \times n}$ with $U = U_0 + 1 = O(1)$ or $\mathrm{poly}(n)$), the constructed divisible FE-210 instance $\mathcal{I}_K = (N', M_K, v)$ has size and maximum valuation polynomial in $(n, U, E) = \mathrm{poly}(n)$ and is constructed deterministically in $\mathrm{poly}(n, U, E)$ time. A hypothetical $\mathrm{poly}(|N'|, |M'|, v_{\max})$-time algorithm for FE-210 would return a balanced EF1 and balanced fPO allocation $A$ in $\mathrm{poly}(n)$ time; aggregating $x_{k, t} = |A_k \cap C_t| / K$ (Theorem 2), solving the dual feasibility LP in $\mathrm{poly}(N', n, \log(LU))$ time, normalizing via Lemma 1, repairing $\bar{x} \mapsto \hat{x}$, and outputting $p^{\mathrm{HZ}}$ via Case A or Case B then produces an $\varepsilon$-approximate HZ equilibrium in deterministic polynomial time. By Chen, Chen, Peng, and Yannakakis (SODA 2022, Theorem 1), inverse-polynomial $\varepsilon$-HZ is PPAD-complete, so this implies $\mathrm{PPAD} \subseteq \mathrm{P}$. $\blacksquare$

---

## 6. Required Counterfactual: Omitting the Interpolating Agents

We consider the modified market $\mathcal{M}'_{\mathrm{no\text{-}interp}}$ with $M_{\mathrm{interp}} = 0$, $R_0 = 1$, $R = Q$, $R' = Q + 2$, $S_g = Q$ ($g \in G$), $S_{\mathrm{top}} = n$, $S_{\mathrm{bot}} = n$, $N' = n(Q + 2)$, unscaled integer utilities $u_{i, g} = u^0_{i, g} + 1 \in \{1, \dots, U\}$, $u_{i, g_{\mathrm{top}}} = 2 U$, $u_{i, g_{\mathrm{bot}}} = 0$, replicated $K$ times ($V = 2 U$, $\delta = 2 U / K$).

### (a) Which components survive unchanged (and which fail)

1. **Theorem 2 (Exact Replication Reduction): Survives unchanged.** Exact balance holds because $\sum_{t \in T} S_t = n Q + n + n = n(Q + 2) = N'$. Since all utilities are already integers in $\{0, \dots, 2U\}$ (no $L$-scaling is needed) and $S_t \in \mathbb{Z}_{\ge 1}$, aggregating $x_{k, t} = |A_k \cap C_t| / K$ still produces an exact market-clearing, exact type-level fPO (via $\tilde{y}_{k, c} = y_{k, t} / S_t$), $\delta$-EF allocation with an LP-recoverable positive dual $(w, p, \alpha)$.
2. **Corollary 1 ($3v + 1$ shift): Survives unchanged.** The replicated instance $\mathcal{I}_K$ remains divisible ($|N'| \mid |M_K|$ with constant bundle size $K$), so $\tilde{v}_{i, g} = 3 v_{i, g} + 1$ still preserves balanced fPO identically and transfers EF1 from $\tilde{v}$ to $v$.
3. **Step 1 / Lemma 1 (Dual LP recovery, nonnegativity, gold cap, $p_{\mathrm{top}} = 1$, $W_{\max} \le 1/U$): Survives unchanged** (for $Q \ge 100$ and $\delta \le U/100$; in fact, positivity of $1 - x_{k, g_{\mathrm{top}}}$ holds whenever $\frac{1}{Q+2} + \frac{\delta}{U} < 1$). Shifting to $p_{\mathrm{bot}} = 0$ still uses $S_{\mathrm{bot}} = n \ge 1$ to obtain $p_t \ge 0$ and $\alpha_k \ge 0$. The average gold share is $S_{\mathrm{top}} / N' = \frac{n}{n(Q + 2)} = \frac{1}{Q + 2} < \frac{1}{Q} = \eta \le \frac{1}{100}$, so $\delta$-EF from an agent $j_0$ with $x_{j_0, g_{\mathrm{top}}} \le \eta$ still forces $x_{k, g_{\mathrm{top}}} \le \frac{51}{100}$ and $1 - x_{k, g_{\mathrm{top}}} \ge \frac{49}{100} > 0$ for all $k \in N'$, and the gold-gap inequality still yields $p_{\mathrm{top}} > 0$ and (after rescaling) $p_{\mathrm{top}} = 1$ and $W_{\max} \le 1/U$.
4. **Same-type clone spending equalization: Survives unchanged.** For any type $i \in [n]$ and any two clones $i^{(r)}, i^{(r')}$, they share identical utility $u_i$, so ($\star$) and two-sided $\delta$-EF still give $|p(x_{i^{(r)}}) - p(x_{i^{(r')}})| \le W_{\max} \delta \le 2 / K$. What **fails** is *cross-type* spending equalization (Lemma 2 across $i \neq j$), because without interpolating agents there is no chain of adjacent utility functions connecting distinct types.
5. **Lemma 3(1)–(2): Partially survives — the budget floor and real-good price cap survive unchanged, while the spending-deviation inequality $\Delta_p \le B/2$ (and Lemma 3(3)) fail.**
   - *Budget floor (first half of Lemma 3(1)):* Survives unchanged (in fact sharper): $N' B = \sum_{t \in T} S_t p_t \ge S_{\mathrm{top}} \cdot 1 = n$, so $B \ge \frac{n}{n(Q + 2)} = \frac{1}{Q + 2} \ge \frac{1}{2 Q} > 0$ (for $Q \ge 2$).
   - *Real-good price cap (Lemma 3(2)):* Survives unchanged (in fact sharper): $Q p_g = S_g p_g \le N' B = n(Q + 2) B$, so $\frac{p_g}{B} \le \frac{Q + 2}{Q} n \le 2 n$ (for $Q \ge 2$). Neither of these uses cross-type spending equalization.
   - *What fails:* The spending-spread bound $|p(x_k) - B| \le \Delta_p \le \frac{1}{4 Q} \le \frac{B}{2}$ in Lemma 3(1) **fails**, and therefore Lemma 3(3)'s weight floor $\frac{w_k}{B} \ge \frac{1}{4 U}$ (which relied on $p(x_k) \ge B - \Delta_p \ge B / 2$) also **fails**.
6. **Step 4's exact doubly stochastic repair $\hat{x}$: Survives unchanged** (and simplifies). With $\bar{x}_{i, g} = \frac{1}{R'} \sum_{r=1}^{R'} x_{i^{(r)}, g}$:
   - Row deficits satisfy $0 \le 1 - r_i \le \frac{S_{\mathrm{top}} + S_{\mathrm{bot}}}{R'} = \frac{2 n}{Q + 2} < \gamma$.
   - Because there are no interpolating agents, clones absorb *all* $Q$ units of every $g \in G$, so $c_g = \frac{Q}{Q + 2}$ and $1 - c_g = \frac{2}{Q + 2} \in (0, \gamma)$ identically, and $D = \sum_{g \in G}(1 - c_g) = \frac{2 n}{Q + 2} > 0$.
   - The rank-1 repair $\hat{x}_{i, g} = \bar{x}_{i, g} + \frac{(1 - r_i)(1 - c_g)}{D} = \bar{x}_{i, g} + \frac{1 - r_i}{n} \ge \bar{x}_{i, g} \ge 0$ satisfies Conditions 1–2 identically, $\sum_g (\hat{x}_{i, g} - \bar{x}_{i, g}) = 1 - r_i < \gamma$, and $u_i(\hat{x}_i) \ge \frac{1}{R'} \sum_r u_i(x_{i^{(r)}}) - U \gamma$ (as gold loss $\le \frac{2 U n}{Q + 2} < U \gamma$).
   - What **fails** in Step 4 is the normalized budget bound $\hat{p}(\hat{x}_i) \le 1 + \varepsilon'$ (which requires $p(\bar{x}_i) \le B + \Delta_p$) and the downstream verification of Conditions 4 and 5.

---

### (b) Explicit counterexample on $n = 2$, $u^0 = I_2$, $Q \ge 8$

Here $U_0 = 1$, $U = 2$, goods are ordered $(g_1, g_2, g_{\mathrm{top}}, g_{\mathrm{bot}})$ with supplies $S = (Q, Q, 2, 2)$, and there are $Q + 2$ clones of each of two types ($N' = 2(Q + 2)$) with unscaled utilities
$$u_1 = (2, 1, 4, 0), \qquad u_2 = (1, 2, 4, 0).$$
Consider the allocation
$$x_{1^{(r)}} = \Bigl(\frac{Q}{Q + 2},\; 0,\; \frac{2}{Q + 2},\; 0\Bigr), \qquad x_{2^{(r)}} = \Bigl(0,\; \frac{Q}{Q + 2},\; 0,\; \frac{2}{Q + 2}\Bigr) \qquad (r = 1, \dots, Q + 2).$$

#### 1. Exact feasibility and exact $0$-EF

- **Exact feasibility:** All entries are nonnegative. Each agent's row sums to $\frac{Q}{Q + 2} + \frac{2}{Q + 2} = 1$. Summing over the $Q + 2$ clones of each type gives column sums
  $$\sum_{k \in N'} x_{k, g_1} = (Q + 2)\frac{Q}{Q + 2} = Q = S_{g_1}, \qquad \sum_{k \in N'} x_{k, g_2} = Q = S_{g_2}, \qquad \sum_{k \in N'} x_{k, g_{\mathrm{top}}} = 2 = S_{\mathrm{top}}, \qquad \sum_{k \in N'} x_{k, g_{\mathrm{bot}}} = 2 = S_{\mathrm{bot}}.$$
  Thus $x \in \mathcal{P}(N', T, S)$ is exact feasible.
- **Exact $0$-EF:** Same-type clones receive identical bundles, so there is zero within-type envy. Across types:
  $$u_1(x_{1^{(r)}}) = \frac{2 Q + 8}{Q + 2} > \frac{Q}{Q + 2} = u_1(x_{2^{(r)}}),$$
  $$u_2(x_{2^{(r)}}) = \frac{2 Q}{Q + 2} \ge \frac{Q + 8}{Q + 2} = u_2(x_{1^{(r)}}) \quad \Longleftrightarrow \quad Q \ge 8.$$
  Hence $u_k(x_k) \ge u_k(x_{k'})$ for all $k, k' \in N'$, so $x$ is exact $0$-EF (hence $\delta$-EF for every $\delta \ge 0$).

#### 2. Exact dual certificate $(w, p, \alpha)$ for $w_{1^{(r)}} = \frac{1}{3}$ and arbitrary $w_{2^{(r)}} = w_2 \in (0, \frac{1}{4}]$

Define, for all $r \in \{1, \dots, Q + 2\}$:
$$w_{1^{(r)}} := \frac{1}{3}, \qquad w_{2^{(r)}} := w_2 \in \Bigl(0, \frac{1}{4}\Bigr], \qquad p := \Bigl(\frac{1}{3},\; 2 w_2,\; 1,\; 0\Bigr), \qquad \alpha_{1^{(r)}} := \frac{1}{3}, \qquad \alpha_{2^{(r)}} := 0.$$

**Verification of all Lemma 1 normalization conditions:**
- $p_{\mathrm{bot}} = 0$, $p_{\mathrm{top}} = 1$;
- $p_t \ge 0$ for all $t \in T$ (since $w_2 > 0$) and $\alpha_k \ge 0$ for all $k \in N'$;
- $w_k > 0$ for all $k \in N'$, and $W_{\max} = \max(\frac{1}{3}, w_2) = \frac{1}{3} \le \frac{1}{2} = \frac{1}{U}$.

**Verification of all dual feasibility ($p_t + \alpha_k \ge w_k u_{k, t}$) and complementary slackness conditions:**
- *Type 1 clones ($w_1 = \frac{1}{3}, \alpha_1 = \frac{1}{3}, u_1 = (2, 1, 4, 0)$, support $\{g_1, g_{\mathrm{top}}\}$):*
  - $g_1$ (support): $p_{g_1} + \alpha_1 = \frac{1}{3} + \frac{1}{3} = \frac{2}{3} = w_1 u_{1, g_1}$ (equality);
  - $g_2$: $p_{g_2} + \alpha_1 = 2 w_2 + \frac{1}{3} > \frac{1}{3} = w_1 u_{1, g_2}$ (since $w_2 > 0$);
  - $g_{\mathrm{top}}$ (support): $p_{\mathrm{top}} + \alpha_1 = 1 + \frac{1}{3} = \frac{4}{3} = w_1 u_{1, g_{\mathrm{top}}}$ (equality);
  - $g_{\mathrm{bot}}$: $p_{\mathrm{bot}} + \alpha_1 = \frac{1}{3} > 0 = w_1 u_{1, g_{\mathrm{bot}}}$.
- *Type 2 clones ($w_2 \in (0, \frac{1}{4}], \alpha_2 = 0, u_2 = (1, 2, 4, 0)$, support $\{g_2, g_{\mathrm{bot}}\}$):*
  - $g_1$: $p_{g_1} + \alpha_2 = \frac{1}{3} > \frac{1}{4} \ge w_2 = w_2 u_{2, g_1}$;
  - $g_2$ (support): $p_{g_2} + \alpha_2 = 2 w_2 = w_2 u_{2, g_2}$ (equality);
  - $g_{\mathrm{top}}$: $p_{\mathrm{top}} + \alpha_2 = 1 \ge 4 w_2 = w_2 u_{2, g_{\mathrm{top}}}$ (since $w_2 \le \frac{1}{4}$);
  - $g_{\mathrm{bot}}$ (support): $p_{\mathrm{bot}} + \alpha_2 = 0 = w_2 u_{2, g_{\mathrm{bot}}}$ (equality).

(In particular, this positive dual certificate also confirms that $x$ is exact type-level fPO.)

#### 3. Exact expressions and $w_2 \to 0^+$ limits

Compute individual spendings and the global average spending $B$:
$$p(x_{1^{(r)}}) = \frac{1}{3} \cdot \frac{Q}{Q + 2} + 1 \cdot \frac{2}{Q + 2} = \frac{Q + 6}{3(Q + 2)}, \qquad p(x_{2^{(r)}}) = 2 w_2 \cdot \frac{Q}{Q + 2} + 0 = \frac{2 w_2 Q}{Q + 2},$$
$$B = \frac{1}{2}\bigl(p(x_{1^{(r)}}) + p(x_{2^{(r)}})\bigr) = \frac{(1 + 6 w_2) Q + 6}{6(Q + 2)}.$$

**(i) Spending spread $|p(x_{1^{(r)}}) - p(x_{2^{(r)}})|$ and deviation $|p(x_k) - B|$:**
$$|p(x_{1^{(r)}}) - p(x_{2^{(r)}})| = \frac{|(1 - 6 w_2) Q + 6|}{3(Q + 2)}, \qquad |p(x_k) - B| = \frac{1}{2}|p(x_{1^{(r)}}) - p(x_{2^{(r)}})| = \frac{|(1 - 6 w_2) Q + 6|}{6(Q + 2)} \quad (\forall k \in N').$$
Taking $w_2 \to 0^+$:
$$\lim_{w_2 \to 0^+} B = \frac{Q + 6}{6(Q + 2)}, \qquad \lim_{w_2 \to 0^+} |p(x_{1^{(r)}}) - p(x_{2^{(r)}})| = \frac{Q + 6}{3(Q + 2)} = 2 \lim_{w_2 \to 0^+} B,$$
$$\lim_{w_2 \to 0^+} |p(x_k) - B| = \frac{Q + 6}{6(Q + 2)} = \lim_{w_2 \to 0^+} B, \qquad \lim_{w_2 \to 0^+} \frac{|p(x_k) - B|}{B} = 1 > \frac{1}{2}.$$
Even though $x$ is exact $0$-EF ($\delta = 0$), the cross-type spending spread stays bounded below by $\frac{Q+6}{3(Q+2)} > \frac{1}{3}$ (independent of $K$), breaking Lemma 2; and $|p(x_k) - B| / B \to 1 > \frac{1}{2}$ (specifically $|p(x_k) - B| > B / 2$ for all $w_2 < \frac{Q + 6}{18 Q}$), breaking Lemma 3(1)'s $\Delta_p \le B / 2$.

**(ii) Normalized weight $w_2 / B$:**
$$\frac{w_2}{B} = \frac{6(Q + 2) w_2}{(1 + 6 w_2) Q + 6}, \qquad \lim_{w_2 \to 0^+} \frac{w_2}{B} = 0.$$
Because Lemma 3(3) requires $\frac{w_k}{B} \ge \frac{1}{4 U} = \frac{1}{8}$ for all $k \in N'$, Lemma 3(3) fails for all sufficiently small $w_2 > 0$ (specifically $w_2 < \frac{Q + 6}{42 Q + 96}$), with $w_2 / B$ becoming arbitrarily close to $0$.

**(iii) Extracted Case A spending $p^{\mathrm{HZ}}(\hat{x}_1)$:**
First compute the clone-averaged matrix and rank-1 repair:
$$\bar{x} = \begin{pmatrix} \frac{Q}{Q + 2} & 0 \\ 0 & \frac{Q}{Q + 2} \end{pmatrix}, \qquad 1 - r_1 = 1 - r_2 = 1 - c_1 = 1 - c_2 = \frac{2}{Q + 2}, \qquad D = \frac{4}{Q + 2}.$$
Hence $\frac{(1 - r_i)(1 - c_g)}{D} = \frac{1}{Q + 2}$, giving
$$\hat{x}_{1, g_1} = \frac{Q + 1}{Q + 2}, \qquad \hat{x}_{1, g_2} = \frac{1}{Q + 2}, \qquad \hat{x}_{2, g_1} = \frac{1}{Q + 2}, \qquad \hat{x}_{2, g_2} = \frac{Q + 1}{Q + 2}.$$
The normalized prices are
$$\hat{p}_{g_1} = \frac{p_{g_1}}{B} = \frac{2(Q + 2)}{(1 + 6 w_2) Q + 6}, \qquad \hat{p}_{g_2} = \frac{p_{g_2}}{B} = \frac{12 w_2 (Q + 2)}{(1 + 6 w_2) Q + 6}.$$
For $0 < w_2 < \frac{1}{6}$, we have $\hat{p}_{g_2} < \hat{p}_{g_1}$, so $\hat{p}_{\min} = \hat{p}_{g_2}$; since $\hat{p}_{g_2} \to 0 < 1 - \theta$ as $w_2 \to 0^+$, Case A applies for all sufficiently small $w_2 > 0$. In Case A:
$$p^{\mathrm{HZ}}_{g_2} = 0, \qquad p^{\mathrm{HZ}}_{g_1} = \frac{\hat{p}_{g_1} - \hat{p}_{g_2}}{1 - \hat{p}_{g_2}} = \frac{p_{g_1} - p_{g_2}}{B - p_{g_2}} = \frac{\frac{1 - 6 w_2}{3}}{\frac{(1 - 6 w_2) Q + 6 - 24 w_2}{6(Q + 2)}} = \frac{2(1 - 6 w_2)(Q + 2)}{(1 - 6 w_2) Q + 6 - 24 w_2}.$$
Therefore, the extracted spending of agent $1$ is
$$p^{\mathrm{HZ}}(\hat{x}_1) = p^{\mathrm{HZ}}_{g_1} \hat{x}_{1, g_1} + 0 = \frac{2(1 - 6 w_2)(Q + 2)}{(1 - 6 w_2) Q + 6 - 24 w_2} \cdot \frac{Q + 1}{Q + 2} = \frac{2(1 - 6 w_2)(Q + 1)}{(1 - 6 w_2) Q + 6 - 24 w_2}.$$
Taking the limit as $w_2 \to 0^+$:
$$\lim_{w_2 \to 0^+} p^{\mathrm{HZ}}(\hat{x}_1) = \frac{2(Q + 1)}{Q + 6} = 2 - \frac{10}{Q + 6}.$$
Since $Q \ge 8$, this limit satisfies
$$\lim_{w_2 \to 0^+} p^{\mathrm{HZ}}(\hat{x}_1) \ge \frac{18}{14} = \frac{9}{7} = 1 + \frac{2}{7}, \qquad \text{and} \qquad \lim_{Q \to \infty} \lim_{w_2 \to 0^+} p^{\mathrm{HZ}}(\hat{x}_1) = 2.$$
Thus Condition 4 ($p^{\mathrm{HZ}}(\hat{x}_1) \le 1 + \varepsilon$) fails by an $\Omega(1)$ additive constant (at least $\frac{2}{7} - \varepsilon$ for all $Q \ge 8$, with spending approaching $2$ as $Q \to \infty$).

---

### (c) What can be concluded about FE-210 from this modified reduction attempt alone?

**Nothing can be concluded about either the existence or the non-existence of a pseudopolynomial-time algorithm for FE-210 from the modified no-interpolation reduction attempt alone.**

- **It does not establish PPAD-hardness (non-existence of an algorithm):** The reduction is unsound because, as part (b) proves, even an exact $0$-EF and exact fPO allocation $x$ of $\mathcal{M}'_{\mathrm{no\text{-}interp}}$ admits valid, Lemma-1-normalized raw LP duals whose extracted $(\hat{x}, p^{\mathrm{HZ}})$ violates Condition 4 of $\varepsilon$-HZ by an $\Omega(1)$ constant approaching $2$. A broken reduction from a PPAD-complete problem proves no hardness lower bound.
- **It does not imply tractability (existence of an algorithm):** The failure of one candidate hardness reduction never implies that the target problem is easy. All part (b) demonstrates is a structural obstruction to *this specific proof technique*—namely, that without cross-type interpolating agents (or another mechanism coupling welfare weights across distinct utility types), dual welfare weights $w_i$ can be arbitrarily skewed across types even under exact $0$-EF, causing cross-type spending equalization (Lemma 2), the weight floor (Lemma 3(3)), and Step 4's budget bound to fail.

In short, the modified reduction attempt alone leaves the complexity of FE-210 completely unresolved; the star of linearly interpolating agents is genuinely essential to force cross-type spending equalization and complete the PPAD-hardness proof of Theorem 1.
