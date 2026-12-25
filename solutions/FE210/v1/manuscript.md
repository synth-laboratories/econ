# FE-210 · Balanced Fair and Efficient Allocation

## 1. Problem Statement

We study the computational complexity of computing a **balanced**, **envy-free up to one good (EF1)**, and **constrained fractionally Pareto optimal (balanced fPO)** integral allocation of indivisible goods under nonnegative integer additive valuations (Cookson, Shah, and Verma 2026, §6 Open Question 6; matching 210.md):

- **Instance.** A set $N = \{1, \dots, n\}$ of $n \ge 1$ agents, a set $M = \{1, \dots, m\}$ of $m \ge 1$ indivisible goods, and nonnegative integer additive valuations $v_{i, g} \in \mathbb{Z}_{\ge 0}$ for all $i \in N, g \in M$. Let $v_{\max} := \max_{i \in N, g \in M} v_{i, g}$, and for any bundle $S \subseteq M$ write $v_i(S) := \sum_{g \in S} v_{i, g}$.
- **Balancedness (cardinality constraints).** Define $\ell := \lfloor m / n \rfloor$ and $u := \lceil m / n \rceil$. An integral allocation $A = (A_1, \dots, A_n)$ is a partition of $M$ into $n$ disjoint bundles satisfying
  $$\ell \;\le\; |A_i| \;\le\; u \qquad \forall i \in N.$$
  A *fractional balanced allocation* is a matrix $x \in [0, 1]^{n \times m}$ in the balanced allocation polytope
  $$\mathcal{F}_{\mathrm{bal}} := \left\{ x \in [0, 1]^{n \times m} : \sum_{i \in N} x_{i, g} = 1 \;\; \forall g \in M, \quad \ell \le \sum_{g \in M} x_{i, g} \le u \;\; \forall i \in N \right\},$$
  with induced agent utilities $v_i(x_i) := \sum_{g \in M} v_{i, g} x_{i, g}$.
- **EF1.** An integral allocation $A$ is *envy-free up to one good (EF1)* if for every pair of agents $i, j \in N$ with $A_j \neq \emptyset$, there exists a good $g^* \in A_j$ such that
  $$v_i(A_i) \;\ge\; v_i(A_j \setminus \{g^*\}).$$
- **Balanced fPO (constrained fractional Pareto optimality).** An integral balanced allocation $A$ is *balanced fPO* if there is no fractional balanced allocation $x \in \mathcal{F}_{\mathrm{bal}}$ such that $v_i(x_i) \ge v_i(A_i)$ for all $i \in N$, with strict inequality for at least one $i \in N$.
- **Algorithmic question (FE-210).** Cookson, Shah, and Verma (2026) proved via the Knaster–Kuratowski–Mazurkiewicz (KKM) lemma and a price-interlacing lemma that a balanced EF1 and balanced fPO allocation *always exists* for all additive valuations. FE-210 asks whether such an allocation can be computed in **pseudopolynomial time**—that is, time $\mathrm{poly}(n, m, v_{\max})$—for an arbitrary number of agents $n$.

---

## 2. Verdict

**Verdict: `disproof` (conditional on $\mathrm{PPAD} \not\subseteq \mathrm{P}$).**

No pseudopolynomial-time algorithm running in time $\mathrm{poly}(n, m, v_{\max})$ can compute a balanced EF1 and balanced fPO allocation for an arbitrary number of agents unless $\mathrm{PPAD} \subseteq \mathrm{P}$.

This reveals a sharp complexity-theoretic separation between unconstrained and cardinality-constrained fair division:
- In the **unconstrained** setting, Barman, Krishnamurthy, and Vaish (2018) showed that EF1 + fPO can be computed in pseudopolynomial time $\mathrm{poly}(n, m, v_{\max})$ via price-rise dynamics in linear Fisher markets (whose fractional counterpart, Eisenberg–Gale CEEI, is solvable in polynomial time by convex programming).
- Under **balancedness constraints**, the underlying fractional equilibrium concept is the **Hylland–Zeckhauser (HZ) pseudomarket** (one-sided cardinal-utility matching with unit-demand cardinality constraints $\sum_g x_{i,g} = 1$), whose $\varepsilon$-approximate computation was proved **PPAD-complete** for inverse-polynomial $\varepsilon$ and 4-valued utilities by Chen, Chen, Peng, and Yannakakis (SODA 2022).

We establish the impossibility of pseudopolynomial-time balanced EF1 + balanced fPO via a completely self-contained two-stage polynomial-time reduction from $\varepsilon$-approximate Hylland–Zeckhauser equilibrium (all five defining conditions of Chen, Chen, Peng, and Yannakakis 2022, including exact doubly stochasticity and exact $\min_g p_g = 0$):
1. **Gold–Trash–Interpolation Reduction (Theorem 3):** Given any $n \times n$ HZ instance with integer utilities in $\{0, \dots, U_0\}$ and accuracy $\varepsilon = 1/E$, we construct an augmented one-sided matching market $\mathcal{M}'$ with $N' = \mathrm{poly}(n, U_0, E)$ agents, $n + 2$ good types (original goods $G$ plus one high-value "gold" type and one zero-value "trash" type), and integer utilities bounded by $\mathrm{poly}(n, U_0, E)$. Every **exact fPO** and **$\delta$-EF** allocation of $\mathcal{M}'$ (for $\delta = 1/\mathrm{poly}(n, U_0, E)$) automatically yields a valid $\varepsilon$-HZ equilibrium $(\hat{x}, p^{\mathrm{HZ}})$ of $\mathcal{M}$ recoverable in polynomial time via a single dual linear program.
2. **Exact Replication Reduction (Theorem 2):** Replicating each good-type unit in $\mathcal{M}'$ into $K = \mathrm{poly}(n, U_0, E)$ identical indivisible copies produces an indivisible-goods instance $\mathcal{I}_K$ with $N'$ agents, $m = K N' = \mathrm{poly}(n, U_0, E)$ goods ($N' \mid m$), and $v_{\max} = \mathrm{poly}(n, U_0, E)$, such that *every* integral balanced EF1 + balanced fPO allocation of $\mathcal{I}_K$ induces an exact fPO and $\delta$-EF fractional allocation of $\mathcal{M}'$.

Because $N'$, $m$, and $v_{\max}$ are all strictly polynomial in $(n, U_0, 1/\varepsilon)$, any $\mathrm{poly}(N', m, v_{\max})$-time algorithm for FE-210 would solve inverse-polynomial $\varepsilon$-HZ in polynomial time, implying $\mathrm{PPAD} \subseteq \mathrm{P}$. The hardness persists even when $n \mid m$ and all valuations are **strictly positive** integers (Corollary 1).

Complementing the general-$n$ impossibility, we prove a sharp positive boundary for **$n = 2$ agents** (Theorem 4): balanced EF1 + balanced fPO can be computed in **strongly polynomial time** $O(m^2 \log m)$ for arbitrary $m$ and arbitrary nonnegative integer valuations. We also establish the exact primal–dual characterization of balanced fPO, introduce the shift-invariant **Dual-pEF1** certificate, and provide exact verified counterexamples explaining why integral balanced MNW, fractional balanced MNW, and naive BKV-style pEF1 all break under cardinality constraints (Theorem 5).

---

## 3. Main Theorems

We first state the standard $\varepsilon$-approximate Hylland–Zeckhauser problem proved PPAD-complete by Chen, Chen, Peng, and Yannakakis (SODA 2022, Theorem 1; arXiv:2107.05746).

**Definition 1 ($\varepsilon$-Approximate Hylland–Zeckhauser Equilibrium).**
*Given $n$ agents, $n$ goods $G = \{1, \dots, n\}$, nonnegative utilities $u^0 \in \mathbb{R}_{\ge 0}^{n \times n}$, and accuracy $\varepsilon > 0$, a pair $(\hat{x}, p^{\mathrm{HZ}}) \in \mathbb{R}_{\ge 0}^{n \times n} \times \mathbb{R}_{\ge 0}^n$ is an **$\varepsilon$-approximate HZ equilibrium** if:*
1. *(Unit supply)* $\sum_{i=1}^n \hat{x}_{i, g} = 1$ for all $g \in G$.
2. *(Unit demand)* $\sum_{g=1}^n \hat{x}_{i, g} = 1$ for all $i \in [n]$.
3. *(Price normalization)* $\min_{g \in G} p^{\mathrm{HZ}}_g = 0$.
4. *(Approximate budget)* $\sum_{g \in G} p^{\mathrm{HZ}}_g \hat{x}_{i, g} \le 1 + \varepsilon$ for all $i \in [n]$.
5. *(Approximate utility optimality)* For all $i \in [n]$,
   $$\sum_{g \in G} u^0_{i, g} \hat{x}_{i, g} \;\ge\; \mathrm{val}_{p^{\mathrm{HZ}}}(i) - \varepsilon, \qquad \mathrm{val}_{p}(i) := \max \left\{ \sum_{g \in G} u^0_{i, g} y_g : y \in \Delta(G), \; \sum_{g \in G} p_g y_g \le 1 \right\},$$
   *where $\Delta(G) := \{y \in \mathbb{R}_{\ge 0}^n : \sum_{g \in G} y_g = 1\}$.*

*(Note: Chen, Chen, Peng, and Yannakakis 2022 prove PPAD-hardness of computing an $\varepsilon$-approximate HZ equilibrium even when $\varepsilon = 1/\mathrm{poly}(n)$ and utilities take at most $4$ distinct rational values in $[0, 1]$, which after clearing a constant common denominator yields integer utilities $u^0_{i,g} \in \{0, 1, \dots, U_0\}$ with $U_0 = O(1)$ or $U_0 = \mathrm{poly}(n)$.)*

**Theorem 1 (PPAD-Hardness of Pseudopolynomial Balanced EF1 + Balanced fPO).**
*There is a deterministic polynomial-time Turing reduction from $\varepsilon$-approximate Hylland–Zeckhauser equilibrium (on $n \ge 2$ agents, integer utilities $u^0 \in \{0, \dots, U_0\}^{n \times n}$, and accuracy $\varepsilon = 1/E \in (0, 1]$) to computing a balanced EF1 and balanced fPO integral allocation on an instance $\mathcal{I} = (N', M', v)$ with:*
- *$|N'| = O\bigl(n^9 U^3 E^6\bigr)$ agents,*
- *$|M'| = O\bigl(n^{17} U^7 E^{14}\bigr)$ indivisible goods with $|N'| \mid |M'|$, and*
- *nonnegative integer valuations bounded by $v_{\max} = O\bigl(n^4 U^3 E^4\bigr)$, where $U := U_0 + 1$.*

*Consequently, if there exists an algorithm computing a balanced EF1 and balanced fPO allocation in pseudopolynomial time $\mathrm{poly}(n, m, v_{\max})$ for an arbitrary number of agents, then $\mathrm{PPAD} \subseteq \mathrm{P}$.*

**Corollary 1 (Strictly Positive Valuations and Divisible Instances).**
*Replacing each integer valuation $v_{i,g} \in \mathbb{Z}_{\ge 0}$ in the divisible instance $\mathcal{I}$ ($|N'| \mid |M'|$) by $\tilde{v}_{i,g} := 3 v_{i,g} + 1 \in \mathbb{Z}_{\ge 1}$ preserves both balanced fPO and EF1 identically while increasing $v_{\max}$ by at most $3\times + 1$. Thus pseudopolynomial-time balanced EF1 + balanced fPO remains PPAD-hard even when $n \mid m$ and all valuations are strictly positive integers.*

**Theorem 2 (Exact Replication Reduction).**
*Let $\mathcal{M}' = (N', T, S, u)$ be a fractional one-sided matching market with $|N'| = N'$ agents, good-types $T$ having positive integer supplies $S_t \in \mathbb{Z}_{\ge 1}$ satisfying $\sum_{t \in T} S_t = N'$, and integer utilities $u_{k, t} \in \{0, 1, \dots, V\}$. For any integer $K \ge 1$, form the indivisible-goods instance $\mathcal{I}_K = (N', M_K, v)$ by creating $K S_t$ identical indivisible copies of each good-type $t \in T$ (so $|M_K| = K N'$, $v_{k, c} = u_{k, t}$ for every copy $c$ of type $t$, and $v_{\max} \le V$). Then for **every** integral balanced EF1 and balanced fPO allocation $A = (A_k)_{k \in N'}$ of $\mathcal{I}_K$, the type-aggregated fractional allocation*
$$x_{k, t} := \frac{|A_k \cap C_t|}{K} \qquad (k \in N', \; t \in T)$$
*satisfies:*
1. *(Exact market clearing)* $x_{k, t} \ge 0$, $\sum_{t \in T} x_{k, t} = 1$ for all $k \in N'$, and $\sum_{k \in N'} x_{k, t} = S_t$ for all $t \in T$.
2. *(Exact type-level fPO)* $x$ is exactly fractionally Pareto optimal on the transportation polytope $\mathcal{P}(N', T, S) := \{y \in \mathbb{R}_{\ge 0}^{N' \times T} : \sum_t y_{k,t} = 1 \; \forall k, \; \sum_k y_{k,t} = S_t \; \forall t\}$. In particular, there exist strictly positive weights $w \in \mathbb{R}_{>0}^{N'}$, type prices $p \in \mathbb{R}^T$, and shifts $\alpha \in \mathbb{R}^{N'}$ such that $w_k u_{k, t} \le p_t + \alpha_k$ for all $k, t$, with equality whenever $x_{k, t} > 0$.
3. *(Approximate envy-freeness)* $u_k(x_k) \ge u_k(x_{k'}) - \frac{V}{K}$ for all $k, k' \in N'$.

**Theorem 3 (Gold–Trash–Interpolation Reduction from $\varepsilon$-HZ to $\delta$-EF + Exact fPO).**
*Given any $n$-agent HZ instance $\mathcal{M} = ([n], G, u^0)$ with $u^0 \in \{0, \dots, U_0\}^{n \times n}$ ($n \ge 2$, $U_0 \ge 1$, so $U := U_0 + 1 \ge 2$; if $U_0 = 0$, then $(\hat{x}, p^{\mathrm{HZ}}) = (I_n, 0)$ is trivially an exact HZ equilibrium) and rational accuracy $\varepsilon = 1/E \in (0, 1]$ ($E \in \mathbb{Z}_{\ge 1}$), define the explicit integer parameters:*
$$Q := 192 n^3 U E^2, \qquad L := 768 n Q U E^2, \qquad K := 5376 n Q U L E^2,$$
$$M_{\mathrm{interp}} := (n - 1)(L - 1), \qquad R_0 := M_{\mathrm{interp}}, \qquad R := Q R_0, \qquad R' := (Q + 2) R_0,$$
$$S_{\mathrm{top}} := R_0 n, \qquad S_{\mathrm{bot}} := R_0 n + M_{\mathrm{interp}}.$$
*Construct the augmented type market $\mathcal{M}' = (N', T, S, \tilde{u})$ with $T = G \cup \{g_{\mathrm{top}}, g_{\mathrm{bot}}\}$, supplies $S_g = R$ ($g \in G$), $S_{g_{\mathrm{top}}} = S_{\mathrm{top}}$, $S_{g_{\mathrm{bot}}} = S_{\mathrm{bot}}$, and $N' = R' n + M_{\mathrm{interp}}$ agents consisting of $R'$ clones of each shifted original utility $u_i = u^0_i + \mathbf{1}$ plus a star of $L - 1$ linearly interpolating agents between $u_1$ and $u_i$ for each $i \in \{2, \dots, n\}$, with gold valued at $2 U$, trash valued at $0$, and all utilities scaled by $L$ into $\{0, \dots, 2 L U\} \subseteq \mathbb{Z}_{\ge 0}$.*

*Then from **any** exact fPO allocation $x \in \mathcal{P}(N', T, S)$ of $\mathcal{M}'$ satisfying $(2 U L / K)$-EF (i.e., $\delta$-EF with $\delta := 2 U / K$ in unscaled units), a deterministic polynomial-time algorithm computes a dual certificate $(w, p, \alpha)$ via linear programming and extracts a pair $(\hat{x}, p^{\mathrm{HZ}})$ that is an **$\varepsilon$-approximate HZ equilibrium** of $\mathcal{M}$ satisfying all five conditions of Definition 1.*

**Theorem 4 (Sharp Tractability Boundary for $n = 2$ Agents).**
*For $n = 2$ agents, arbitrary $m \ge 1$ goods, and arbitrary nonnegative integer additive valuations $v_1, v_2 \in \mathbb{Z}_{\ge 0}^m$, a balanced EF1 and balanced fPO integral allocation (together with an exact positive rational weight certificate $(w_1^*, 1)$) can be computed in strongly polynomial time $O(m^2 \log m)$.*

**Theorem 5 (Primal–Dual Characterization, Dual-pEF1, and Structural Separations).**
1. *(Exact primal–dual characterization of balanced fPO)* An integral balanced allocation $A$ is balanced fPO if and only if there exist weights $w \in \mathbb{R}_{>0}^n$, item prices $p \in \mathbb{R}^m$, and agent potentials $\alpha \in \mathbb{R}^n$ such that $w_i v_{i, g} \le p_g + \alpha_i$ for all $i, g$ with equality for $g \in A_i$, and (whenever $\ell < u$) $\max_{i : |A_i| = \ell} \alpha_i \le \min_{i : |A_i| = u} \alpha_i$.
2. *(Shift-invariant Dual-pEF1 certificate)* Normalizing the cardinality threshold to $\tau = 0$ when $\ell < u$ (so $\alpha_i \le 0$ when $|A_i| = \ell < u$ and $\alpha_i \ge 0$ when $|A_i| = u > \ell$; when $\ell = u$, Dual-pEF1 is shift-invariant under $(p_g, \alpha_i) \mapsto (p_g + c, \alpha_i - c)$), define $L_i := p(A_i) + \alpha_i$ for all $i \in N$ and $R_j := p(A_j) - \max_{g \in A_j} p_g$ for all $j \in N$ with $A_j \neq \emptyset$. Then $L_i - R_i = w_i \max_{g \in A_i} v_{i, g} \ge 0$ for every $i \in N$ with $A_i \neq \emptyset$, and the single-scalar interval-intersection condition $\min_{i \in N} L_i \ge \max_{j \in N : A_j \neq \emptyset} R_j$ implies both EF1 and balanced fPO.
3. *(Structural separations)* Under balancedness constraints:
   - Integral balanced Maximum Nash Welfare (MNW) can fail EF1 (even for $n = 2, m = 6$).
   - Fractional balanced MNW can fail exact envy-freeness (even for $n = 2, m = 2$).
   - Naive non-negative-potential Strong Balanced-pEF1 ($\alpha_i \ge 0$ and $p(A_i) \ge p(A_j) - \max_{g \in A_j} p_g$ without the $+\alpha_i$ term) can fail to exist even when every agent has some strictly positive valuations ($n = 3, m = 6$), whereas Dual-pEF1 succeeds with an exact integer certificate.

---

## 4. Complete Proofs

### 4.1. Proof of Theorem 5(1)–(2): Balanced fPO Duality and Dual-pEF1

**Proof of Theorem 5(1).**
The polytope $\mathcal{F}_{\mathrm{bal}}$ is compact and polyhedral, so the achievable utility set $U := \{(v_1(x_1), \dots, v_n(x_n)) : x \in \mathcal{F}_{\mathrm{bal}}\} \subseteq \mathbb{R}^n$ is a compact polytope. Let $u^A := (v_1(A_1), \dots, v_n(A_n)) \in U$. By definition, $A$ is balanced fPO iff $(U - u^A) \cap (\mathbb{R}_{\ge 0}^n \setminus \{0\}) = \emptyset$. Because $U - u^A$ is a polytope containing $0$, the cone $C := \mathrm{cone}(U - u^A)$ is finitely generated (hence closed), and $C \cap \mathbb{R}_{\ge 0}^n = \{0\}$. By Stiemke's theorem (the strict form of Farkas' lemma for polyhedral cones), there exists a strictly positive normal vector $w \in \mathbb{R}_{>0}^n$ such that $w^\top d \le 0$ for all $d \in C$, i.e., $A$ maximizes $\sum_{i \in N} w_i v_i(x_i)$ over $x \in \mathcal{F}_{\mathrm{bal}}$.

Consider the transportation linear program
$$\max_{x \ge 0} \sum_{i \in N} \sum_{g \in M} w_i v_{i, g} x_{i, g} \quad \text{s.t.} \quad \sum_{i \in N} x_{i, g} = 1 \; (\forall g \in M), \quad \sum_{g \in M} x_{i, g} \le u, \quad -\sum_{g \in M} x_{i, g} \le -\ell \; (\forall i \in N).$$
Note $x_{i, g} \le 1$ is redundant given $x_{i, g} \ge 0$ and $\sum_i x_{i, g} = 1$. Introducing dual variables $p_g \in \mathbb{R}$ for the supply equalities, $\beta_i \ge 0$ for the upper bounds $\le u$, and $\gamma_i \ge 0$ for the lower bounds $\ge \ell$, and setting $\alpha_i := \beta_i - \gamma_i \in \mathbb{R}$, LP strong duality and complementary slackness state that $x^A$ is optimal iff there exist $(p, \beta, \gamma)$ with:
1. $p_g + \alpha_i \ge w_i v_{i, g}$ for all $i, g$, with equality whenever $g \in A_i$;
2. If $\ell < u$, then $|A_i| = \ell \implies \beta_i = 0 \implies \alpha_i = -\gamma_i \le 0$, and $|A_i| = u \implies \gamma_i = 0 \implies \alpha_i = \beta_i \ge 0$.

Conversely, given any $(w, p, \alpha)$ with $w > 0$ and $\max_{|A_i| = \ell} \alpha_i \le \tau \le \min_{|A_i| = u} \alpha_i$ (taking $\tau = 0$ if $\ell = u$), shifting $(p_g, \alpha_i) \mapsto (p_g + \tau, \alpha_i - \tau)$ yields $\alpha_i \le 0$ for $|A_i| = \ell < u$ and $\alpha_i \ge 0$ for $|A_i| = u > \ell$. Then for any $x \in \mathcal{F}_{\mathrm{bal}}$,
$$\sum_{i \in N} w_i v_i(x_i) \le \sum_{i, g} (p_g + \alpha_i) x_{i, g} = \sum_{g \in M} p_g + \sum_{i \in N} \alpha_i |x_i| \le \sum_{g \in M} p_g + \sum_{i \in N} \alpha_i |A_i| = \sum_{i \in N} w_i v_i(A_i),$$
where $\alpha_i |x_i| \le \alpha_i |A_i|$ holds termwise because $|x_i| \ge |A_i|$ whenever $\alpha_i < 0$ and $|x_i| \le |A_i|$ whenever $\alpha_i > 0$. Since $w_i > 0$ for all $i$, $A$ is balanced fPO. $\square$

**Proof of Theorem 5(2).**
Normalize $\tau = 0$ when $\ell < u$. For every $i \in N$ with $A_i \neq \emptyset$, let $g_i^* \in \arg\max_{g \in A_i} p_g$. Since $p_g + \alpha_i = w_i v_{i, g}$ for all $g \in A_i$, we have $L_i - R_i = p_{g_i^*} + \alpha_i = w_i \max_{g \in A_i} v_{i, g} \ge 0$. Moreover, for any $i, j \in N$ with $A_j \neq \emptyset$ and $g_j^* \in \arg\max_{g \in A_j} p_g$,
$$w_i \bigl(v_i(A_i) - v_i(A_j \setminus \{g_j^*\})\bigr) \ge \sum_{g \in A_i} (p_g + \alpha_i) - \sum_{g \in A_j \setminus \{g_j^*\}} (p_g + \alpha_i) = (L_i - R_j) + \alpha_i(|A_i| - |A_j|).$$
In all cases, $\alpha_i(|A_i| - |A_j|) \ge 0$ (if $\ell = u$ then $|A_i| = |A_j|$; if $\ell < u$ and $|A_i| = \ell$, then $\alpha_i \le 0$ and $|A_i| - |A_j| \le 0$; if $\ell < u$ and $|A_i| = u$, then $\alpha_i \ge 0$ and $|A_i| - |A_j| \ge 0$). Thus $L_i \ge R_j$ implies $v_i(A_i) \ge v_i(A_j \setminus \{g_j^*\})$. $\square$

---

### 4.2. Proof of Theorem 2 and Corollary 1: Exact Replication and Positive Shift

**Proof of Theorem 2.**
In $\mathcal{I}_K$, $|M_K| = K \sum_{t \in T} S_t = K N'$, so $\ell = u = K$ and every balanced integral allocation assigns exactly $|A_k| = K$ items to each agent $k \in N'$.

1. *(Market clearing)* Clearly $x_{k, t} = |A_k \cap C_t| / K \ge 0$. For each $k \in N'$, $\sum_{t \in T} x_{k, t} = |A_k| / K = 1$. For each $t \in T$, $\sum_{k \in N'} x_{k, t} = |C_t| / K = S_t$.
2. *(Exact type-level fPO)* Suppose for contradiction that some $y \in \mathcal{P}(N', T, S)$ satisfies $u_k(y_k) \ge u_k(x_k)$ for all $k \in N'$, with strict inequality for some $k_0$. Define a fractional allocation $\tilde{y}$ on the individual goods $M_K$ by assigning
   $$\tilde{y}_{k, c} := \frac{y_{k, t}}{S_t} \qquad \text{for every } k \in N', \; t \in T, \; c \in C_t.$$
   Since $0 \le y_{k, t} \le \sum_{t' \in T} y_{k, t'} = 1 \le S_t$, we have $\tilde{y}_{k, c} \in [0, 1]$. For every individual item $c \in C_t$, $\sum_{k \in N'} \tilde{y}_{k, c} = S_t^{-1} \sum_{k \in N'} y_{k, t} = 1$. For every agent $k \in N'$, $\sum_{c \in M_K} \tilde{y}_{k, c} = \sum_{t \in T} (K S_t) (y_{k, t} / S_t) = K \sum_{t \in T} y_{k, t} = K$. Hence $\tilde{y} \in \mathcal{F}_{\mathrm{bal}}(\mathcal{I}_K)$, and each agent $k$'s utility under $\tilde{y}$ is $\sum_{t \in T} (K S_t) u_{k, t} (y_{k, t} / S_t) = K u_k(y_k) \ge K u_k(x_k) = v_k(A_k)$, with strict inequality at $k_0$. This contradicts balanced fPO of $A$. By the same polyhedral separation and LP duality argument as in Theorem 5(1) applied to $\mathcal{P}(N', T, S)$ (where $y_{k, t} \le 1$ is automatically redundant since $\sum_t y_{k, t} = 1$ and $y_{k, t} \ge 0$), there exist $w \in \mathbb{R}_{>0}^{N'}$, $p \in \mathbb{R}^T$, and $\alpha \in \mathbb{R}^{N'}$ with $w_k u_{k, t} \le p_t + \alpha_k$ for all $k, t$, and equality whenever $x_{k, t} > 0$.
3. *(Approximate EF)* By EF1 of $A$, for every $k, k' \in N'$ there exists $g^* \in A_{k'}$ with $v_k(A_k) \ge v_k(A_{k'}) - v_{k, g^*} \ge v_k(A_{k'}) - V$. Dividing by $K$ gives $u_k(x_k) \ge u_k(x_{k'}) - V / K$. $\square$

**Proof of Corollary 1.**
Suppose $n \mid m$, so every $x \in \mathcal{F}_{\mathrm{bal}}$ has constant bundle size $\sum_{g \in M} x_{i, g} = k := m / n$. Set $\tilde{v}_{i, g} := 3 v_{i, g} + 1 \in \mathbb{Z}_{\ge 1}$. For every $x \in \mathcal{F}_{\mathrm{bal}}$, $\tilde{v}_i(x_i) = 3 v_i(x_i) + k$ is a strictly increasing affine transformation of $v_i(x_i)$, so $A$ is balanced fPO for $\tilde{v}$ iff $A$ is balanced fPO for $v$. For EF1, if $A$ is EF1 for $\tilde{v}$, then for every $i, j$ there exists $g^* \in A_j$ such that
$$3 v_i(A_i) + k = \tilde{v}_i(A_i) \ge \tilde{v}_i(A_j \setminus \{g^*\}) = 3 v_i(A_j \setminus \{g^*\}) + (k - 1),$$
which rearranges to $3\bigl(v_i(A_i) - v_i(A_j \setminus \{g^*\})\bigr) \ge -1$. Because $v_i(A_i) - v_i(A_j \setminus \{g^*\}) \in \mathbb{Z}$, this forces $v_i(A_i) \ge v_i(A_j \setminus \{g^*\})$. Thus every balanced EF1 + balanced fPO allocation for $\tilde{v}$ is also balanced EF1 + balanced fPO for $v$. $\square$

---

### 4.3. Proof of Theorem 3 and Theorem 1: The Gold–Trash–Interpolation Reduction

Let $\mathcal{M} = ([n], G, u^0)$ be an HZ instance with $n \ge 2$, $u^0 \in \{0, \dots, U_0\}^{n \times n}$, and target accuracy $\varepsilon = 1 / E \in (0, 1]$ ($E \in \mathbb{Z}_{\ge 1}$). If $U_0 = 0$ (all utilities identically zero), then $(\hat{x}, p^{\mathrm{HZ}}) = (I_n, 0)$ is trivially an exact HZ equilibrium; henceforth assume $U_0 \ge 1$, so $U := U_0 + 1 \ge 2$.

#### Step 0: Shifting Utilities and Constructing $\mathcal{M}'$

Define shifted utilities $u_{i, g} := u^0_{i, g} + 1 \in \{1, 2, \dots, U\}$ for all $i \in [n], g \in G$. Because $\sum_{g \in G} y_g = 1$ for every $y \in \Delta(G)$, we have $u_i(y) = u^0_i(y) + 1$ identically; hence $(\hat{x}, p^{\mathrm{HZ}})$ is an $\varepsilon$-HZ equilibrium for $u$ if and only if it is an $\varepsilon$-HZ equilibrium for $u^0$.

Using the explicit integer parameters from Theorem 3:
$$Q := 192 n^3 U E^2, \qquad L := 768 n Q U E^2, \qquad K := 5376 n Q U L E^2,$$
$$M_{\mathrm{interp}} := (n - 1)(L - 1), \qquad R_0 := M_{\mathrm{interp}}, \qquad R := Q R_0, \qquad R' := (Q + 2) R_0,$$
$$S_{\mathrm{top}} := R_0 n, \qquad S_{\mathrm{bot}} := R_0 n + M_{\mathrm{interp}},$$
define $\eta := 1 / Q$ and $\delta := 2 U / K$. Note the elementary checks (for $n \ge 2, U \ge 2, E \ge 1$):
$$Q \ge 3072 \ge 100, \qquad K \ge 200, \qquad \eta \le \frac{1}{100}, \qquad \delta \le \frac{U}{100}.$$

Construct the augmented type market $\mathcal{M}' = (N', T, S, \tilde{u})$ as follows:
- **Good-types $T = G \cup \{g_{\mathrm{top}}, g_{\mathrm{bot}}\}$:** Each original good $g \in G$ has supply $S_g = R$; the gold type $g_{\mathrm{top}}$ has supply $S_{\mathrm{top}}$; the trash type $g_{\mathrm{bot}}$ has supply $S_{\mathrm{bot}}$.
- **Agents $N'$:**
  - For each original agent $i \in [n]$, create $R'$ identical clones $i^{(1)}, \dots, i^{(R')}$ with unscaled utility vector $u_i$ on $G$, $2 U$ on $g_{\mathrm{top}}$, and $0$ on $g_{\mathrm{bot}}$.
  - For each $i \in \{2, \dots, n\}$ and each $\ell \in \{1, \dots, L - 1\}$, create one interpolating agent $a_{i, \ell}$ with unscaled utility vector
    $$u^{(i, \ell)}_g := \Bigl(1 - \frac{\ell}{L}\Bigr) u_{1, g} + \frac{\ell}{L} u_{i, g} \in [1, U] \quad (g \in G), \qquad u^{(i, \ell)}_{g_{\mathrm{top}}} := 2 U, \qquad u^{(i, \ell)}_{g_{\mathrm{bot}}} := 0.$$
- **Integer scaling:** Set $\tilde{u}_{k, t} := L u_{k, t} \in \{0, L, \dots, 2 L U\} \subseteq \mathbb{Z}_{\ge 0}$ for all $k \in N', t \in T$.
- **Exact balance of agents and supply:**
  $$N' = R' n + M_{\mathrm{interp}} = (Q + 2) R_0 n + M_{\mathrm{interp}} = Q R_0 n + R_0 n + (R_0 n + M_{\mathrm{interp}}) = \sum_{t \in T} S_t.$$

Let $x \in \mathcal{P}(N', T, S)$ be *any* exact fPO allocation of $\mathcal{M}'$ that is $(2 L U / K)$-EF for $\tilde{u}$—equivalently, **$\delta$-EF** for the unscaled utilities $u$ (with $\delta = 2 U / K$).

#### Step 1: Polynomial-Time Exact Dual Recovery, Nonnegativity, and Universal Weight Bound

Because $x$ is exact fPO on $\mathcal{P}(N', T, S)$, the homogeneous linear feasibility system
$$w_k \ge 1 \;\; (\forall k \in N'), \qquad p_t + \alpha_k = w_k u_{k, t} \;\; (\forall (k, t) \text{ with } x_{k, t} > 0), \qquad p_t + \alpha_k \ge w_k u_{k, t} \;\; (\forall k, t)$$
has a feasible solution $(w, p, \alpha) \in \mathbb{R}_{>0}^{N'} \times \mathbb{R}^T \times \mathbb{R}^{N'}$ (scaling any strictly positive weight certificate by $1 / \min_k w_k$). This LP has $2 N' + (n + 2)$ variables, $N' (n + 2) + N'$ constraints, and integer coefficients bounded by $2 L U$, so an exact rational feasible solution $(w, p, \alpha)$ is computed in polynomial time $\mathrm{poly}(N', n, \log(L U))$.

**Lemma 1 (Price Nonnegativity and Universal Upper Bound $W_{\max} \le 1 / U$).**
*Shifting $(p_t, \alpha_k) \mapsto (p_t - p_{\mathrm{bot}}, \alpha_k + p_{\mathrm{bot}})$ sets $p_{\mathrm{bot}} = 0$, yields $p_t \ge 0$ for all $t \in T$ and $\alpha_k \ge 0$ for all $k \in N'$, and forces $p_{\mathrm{top}} > 0$. Rescaling $(w, p, \alpha)$ by $1 / p_{\mathrm{top}}$ gives $p_{\mathrm{top}} = 1$, $p_{\mathrm{bot}} = 0$, $p_t \ge 0$, $\alpha_k \ge 0$, and*
$$W_{\max} := \max_{k \in N'} w_k \;\le\; \frac{1}{U}.$$

*Proof.*
Since $S_{\mathrm{bot}} \ge 1$, some agent $r \in N'$ holds $x_{r, g_{\mathrm{bot}}} > 0$. Because $u_{r, g_{\mathrm{bot}}} = 0$ and $p_{\mathrm{bot}} = 0$, complementary slackness gives $\alpha_r = w_r \cdot 0 - p_{\mathrm{bot}} = 0$. Dual feasibility for agent $r$ then yields $p_t = p_t + \alpha_r \ge w_r u_{r, t} \ge 0$ for every $t \in T$. Likewise, dual feasibility on $g_{\mathrm{bot}}$ for any agent $k \in N'$ yields $\alpha_k = p_{\mathrm{bot}} + \alpha_k \ge w_k u_{k, g_{\mathrm{bot}}} = 0$.

Next, the average gold share per agent is
$$\frac{S_{\mathrm{top}}}{N'} = \frac{R_0 n}{(Q + 2) R_0 n + M_{\mathrm{interp}}} < \frac{1}{Q} = \eta \le \frac{1}{100}.$$
Hence some agent $j_0 \in N'$ holds $x_{j_0, g_{\mathrm{top}}} \le \eta$. Because every good in $G$ has utility at most $U$,
$$u_{j_0}(x_{j_0}) \le 2 U \cdot x_{j_0, g_{\mathrm{top}}} + U \cdot (1 - x_{j_0, g_{\mathrm{top}}}) = U(1 + x_{j_0, g_{\mathrm{top}}}) \le U(1 + \eta).$$
For any agent $k \in N'$, $u_{j_0}(x_k) \ge 2 U \cdot x_{k, g_{\mathrm{top}}}$, so $\delta$-EF of $j_0$ toward $k$ yields
$$2 U \cdot x_{k, g_{\mathrm{top}}} \le u_{j_0}(x_{j_0}) + \delta \le U(1 + \eta) + \delta \le \frac{102}{100} U \implies x_{k, g_{\mathrm{top}}} \le \frac{51}{100},$$
and hence $1 - x_{k, g_{\mathrm{top}}} \ge \frac{49}{100} > 0$. Moreover, for *every* agent $k \in N'$, $u_k(x_k) \le 2 U \cdot x_{k, g_{\mathrm{top}}} + U(1 - x_{k, g_{\mathrm{top}}}) = U(1 + x_{k, g_{\mathrm{top}}})$, so
$$u_k(g_{\mathrm{top}}) - u_k(x_k) \ge 2 U - U(1 + x_{k, g_{\mathrm{top}}}) = U(1 - x_{k, g_{\mathrm{top}}}).$$
By dual optimality on $x_k$ and dual feasibility on $g_{\mathrm{top}}$, $w_k u_k(x_k) = p(x_k) + \alpha_k$ and $w_k u_k(g_{\mathrm{top}}) \le p_{\mathrm{top}} + \alpha_k$. Subtracting and using $p(x_k) \ge p_{\mathrm{top}} x_{k, g_{\mathrm{top}}}$ (since $p_t \ge 0$ for all $t \in T$) gives
$$w_k U(1 - x_{k, g_{\mathrm{top}}}) \le w_k\bigl(u_k(g_{\mathrm{top}}) - u_k(x_k)\bigr) \le p_{\mathrm{top}} - p(x_k) \le p_{\mathrm{top}}(1 - x_{k, g_{\mathrm{top}}}).$$
Dividing by $1 - x_{k, g_{\mathrm{top}}} \ge \frac{49}{100} > 0$ yields $0 < w_k U \le p_{\mathrm{top}}$. This forces $p_{\mathrm{top}} > 0$, and rescaling $(w, p, \alpha)$ by $1 / p_{\mathrm{top}}$ sets $p_{\mathrm{top}} = 1$ and yields $w_k \le 1 / U$ for every $k \in N'$. $\square$

#### Step 2: The Linear-Interpolation Spending Oscillation Bound

**Lemma 2 (Spending Equalization via Star Interpolation).**
*In the normalized dual of Lemma 1 ($p_{\mathrm{top}} = 1, p_{\mathrm{bot}} = 0$), let $p(x_k) := \sum_{t \in T} p_t x_{k, t}$ and let $B := \frac{1}{N'} \sum_{k \in N'} p(x_k)$ be the global average spending. Then for every pair of agents $k_1, k_2 \in N'$,*
$$|p(x_{k_1}) - p(x_{k_2})| \;\le\; \frac{4}{L} + \frac{12 L}{K} \;\le\; \Delta_p := \frac{6}{L} + \frac{42 L}{K}, \qquad \text{and hence} \qquad |p(x_k) - B| \;\le\; \Delta_p \quad \forall k \in N'.$$

*Proof.*
Fix any $i \in \{2, \dots, n\}$ and consider the ray of $L + 1$ agents $a_0, a_1, \dots, a_L$ where $a_0 := 1^{(1)}$, $a_\ell := a_{i, \ell}$ for $1 \le \ell \le L - 1$, and $a_L := i^{(r)}$ (any clone of agent $i$). Let $\phi(y) := u_i(y) - u_1(y)$ for $y \in \Delta(T)$. Because $u_{i, g_{\mathrm{top}}} = u_{1, g_{\mathrm{top}}} = 2 U$, $u_{i, g_{\mathrm{bot}}} = u_{1, g_{\mathrm{bot}}} = 0$, and $u_{i, g}, u_{1, g} \in [1, U]$ for $g \in G$, we have $\phi(y) \in [-U, U]$ for all $y \in \Delta(T)$ and
$$u^{(\ell + 1)}(y) - u^{(\ell)}(y) = \frac{1}{L} \phi(y) \qquad (0 \le \ell \le L - 1).$$
Define $\Delta_\ell := \phi(x_{a_{\ell+1}}) - \phi(x_{a_\ell})$.

First, by $\delta$-EF of $a_\ell$ toward $a_{\ell+1}$ and of $a_{\ell+1}$ toward $a_\ell$:
$$u^{(\ell)}(x_{a_\ell}) \ge u^{(\ell)}(x_{a_{\ell+1}}) - \delta, \qquad u^{(\ell+1)}(x_{a_{\ell+1}}) \ge u^{(\ell+1)}(x_{a_\ell}) - \delta.$$
Adding these two inequalities yields $\frac{1}{L} \Delta_\ell = \bigl(u^{(\ell+1)} - u^{(\ell)}\bigr)(x_{a_{\ell+1}} - x_{a_\ell}) \ge -2 \delta$, so $\Delta_\ell \ge -2 L \delta$.

Second, we bound the spending change symmetrically in both directions along step $\ell \leftrightarrow \ell + 1$:
- *Upward step ($p(x_{a_{\ell+1}}) - p(x_{a_\ell})$):* Dual optimality for $a_{\ell+1}$ on $x_{a_{\ell+1}}$ and dual feasibility on $x_{a_\ell}$ give
  $$p(x_{a_{\ell+1}}) - p(x_{a_\ell}) \le w_{a_{\ell+1}}\bigl(u^{(\ell+1)}(x_{a_{\ell+1}}) - u^{(\ell+1)}(x_{a_\ell})\bigr) = w_{a_{\ell+1}}\Bigl(u^{(\ell)}(x_{a_{\ell+1}}) - u^{(\ell)}(x_{a_\ell}) + \frac{1}{L} \Delta_\ell\Bigr) \le W_{\max}\Bigl(\delta + \frac{1}{L}\Delta_\ell^+\Bigr),$$
  where $\Delta_\ell^+ := \max(\Delta_\ell, 0)$ and we used $u^{(\ell)}(x_{a_{\ell+1}}) - u^{(\ell)}(x_{a_\ell}) \le \delta$ by $\delta$-EF of $a_\ell$.
- *Downward step ($p(x_{a_\ell}) - p(x_{a_{\ell+1}})$):* Dual optimality for $a_\ell$ on $x_{a_\ell}$ and dual feasibility on $x_{a_{\ell+1}}$ give
  $$p(x_{a_\ell}) - p(x_{a_{\ell+1}}) \le w_{a_\ell}\bigl(u^{(\ell)}(x_{a_\ell}) - u^{(\ell)}(x_{a_{\ell+1}})\bigr) = w_{a_\ell}\Bigl(u^{(\ell+1)}(x_{a_\ell}) - u^{(\ell+1)}(x_{a_{\ell+1}}) + \frac{1}{L}\Delta_\ell\Bigr) \le W_{\max}\Bigl(\delta + \frac{1}{L}\Delta_\ell^+\Bigr),$$
  where the identity uses $u^{(\ell)}(y) = u^{(\ell+1)}(y) - \frac{1}{L}\phi(y)$ (so $-\frac{1}{L}\phi(x_{a_\ell}) + \frac{1}{L}\phi(x_{a_{\ell+1}}) = +\frac{1}{L}\Delta_\ell$) and the inequality uses $u^{(\ell+1)}(x_{a_\ell}) - u^{(\ell+1)}(x_{a_{\ell+1}}) \le \delta$ by $\delta$-EF of $a_{\ell+1}$.

Write $\Delta_\ell = \Delta_\ell^+ - \Delta_\ell^-$ with $\Delta_\ell^- := \max(-\Delta_\ell, 0) \le 2 L \delta$. For any $0 \le a \le b \le L$,
$$\sum_{\ell = a}^{b - 1} \Delta_\ell^+ = \bigl(\phi(x_{a_b}) - \phi(x_{a_a})\bigr) + \sum_{\ell = a}^{b - 1} \Delta_\ell^- \le 2 U + 2 L^2 \delta.$$
Summing the symmetric step bound $|p(x_{a_{\ell+1}}) - p(x_{a_\ell})| \le W_{\max}(\delta + \frac{1}{L}\Delta_\ell^+)$ over any ray segment $0 \le a \le b \le L$ yields:
$$|p(x_{a_b}) - p(x_{a_a})| \le W_{\max}\Bigl(L \delta + \frac{2 U}{L} + 2 L \delta\Bigr) = W_{\max}\Bigl(\frac{2 U}{L} + 3 L \delta\Bigr).$$

Finally, any clone $1^{(r)}$ ($r \ge 2$) of agent $1$ shares the identical utility vector $u_1$ with $a_0 = 1^{(1)}$, so dual optimality and $\delta$-EF between $1^{(r)}$ and $1^{(1)}$ directly give $|p(x_{1^{(r)}}) - p(x_{1^{(1)}})| \le W_{\max} \delta \le W_{\max}(\frac{2 U}{L} + 3 L \delta)$. Since every other agent $k \in N'$ lies on a ray from $a_0 = 1^{(1)}$, every $k \in N'$ satisfies $|p(x_k) - p(x_{1^{(1)}})| \le W_{\max}(\frac{2 U}{L} + 3 L \delta)$. By the triangle inequality, for any two agents $k_1, k_2 \in N'$, combining this symmetric two-ray bound with $W_{\max} \le 1 / U$ (Lemma 1) and $\delta = 2 U / K$ gives
$$|p(x_{k_1}) - p(x_{k_2})| \le W_{\max}\Bigl(\frac{4 U}{L} + 6 L \delta\Bigr) \le \frac{1}{U}\Bigl(\frac{4 U}{L} + \frac{12 L U}{K}\Bigr) = \frac{4}{L} + \frac{12 L}{K} \le \frac{6}{L} + \frac{42 L}{K} = \Delta_p.$$
Since $B$ is the average of $p(x_k)$ over $k \in N'$, $|p(x_k) - B| \le \Delta_p$ for all $k \in N'$. $\square$

#### Step 3: Non-Circular Lower Bound on $B$, Price Cap on $G$, and Weight Floor

**Lemma 3 (Lower Bound on $B$, Real-Good Price Cap, and Weight Floor).**
*With the parameters of Theorem 3:*
1. $B \ge \frac{1}{2 Q} > 0$, and $\Delta_p \le \frac{1}{4 Q} \le \frac{B}{2}$.
2. $\frac{p_g}{B} \le 2 n$ *for every real good $g \in G$.*
3. $\frac{w_k}{B} \ge \frac{1}{4 U}$ *for every agent $k \in N'$.*

*Proof.*
1. By exact market clearing and $p_t \ge 0$ with $p_{\mathrm{top}} = 1$,
   $$N' B = \sum_{k \in N'} p(x_k) = \sum_{t \in T} S_t p_t \ge S_{\mathrm{top}} \cdot 1 = R_0 n.$$
   Since $R_0 = M_{\mathrm{interp}}$ and $Q \ge 100$, we have $N' = (Q + 2) R_0 n + R_0 \le (Q + 3) R_0 n \le 2 Q R_0 n$, giving $B \ge \frac{R_0 n}{2 Q R_0 n} = \frac{1}{2 Q}$. By our choices of $L$ and $K$,
   $$\frac{6}{L} = \frac{6}{768 n Q U E^2} \le \frac{1}{8 Q}, \qquad \frac{42 L}{K} = \frac{42}{5376 n Q U E^2} \le \frac{1}{8 Q},$$
   so $\Delta_p = \frac{6}{L} + \frac{42 L}{K} \le \frac{1}{4 Q} \le \frac{B}{2}$.
2. For any $g \in G$, $R p_g \le \sum_{t \in T} S_t p_t = N' B \le 2 Q R_0 n B = 2 R n B$, so $p_g / B \le 2 n$.
3. For every $k \in N'$, $p(x_k) \ge B - \Delta_p \ge B / 2$. Since $\alpha_k \ge 0$ and $u_k(x_k) \le 1.51 U \le 2 U$,
   $$2 U w_k \ge w_k u_k(x_k) = p(x_k) + \alpha_k \ge p(x_k) \ge \frac{B}{2} \implies \frac{w_k}{B} \ge \frac{1}{4 U}. \quad \square$$

#### Step 4: Extracting Exact Doubly Stochastic $\hat{x}$ and Normalized HZ Prices $p^{\mathrm{HZ}}$

For each original agent $i \in [n]$ and original good $g \in G$, define the clone-averaged matrix
$$\bar{x}_{i, g} := \frac{1}{R'} \sum_{r = 1}^{R'} x_{i^{(r)}, g} \ge 0.$$
Let $r_i := \sum_{g \in G} \bar{x}_{i, g}$ and $c_g := \sum_{i = 1}^n \bar{x}_{i, g}$, and define $\gamma := \frac{2 n + 1}{Q}$.
- *Row sums:* For each $i \in [n]$, $r_i \le 1$ and
  $$1 - r_i = \frac{1}{R'} \sum_{r = 1}^{R'} \bigl(x_{i^{(r)}, g_{\mathrm{top}}} + x_{i^{(r)}, g_{\mathrm{bot}}}\bigr) \le \frac{S_{\mathrm{top}} + S_{\mathrm{bot}}}{R'} = \frac{2 R_0 n + R_0}{(Q + 2) R_0} = \frac{2 n + 1}{Q + 2} < \gamma.$$
- *Column sums:* For each $g \in G$, at most $M_{\mathrm{interp}} = R_0$ units of good $g$ go to interpolating agents, so $R - R_0 \le \sum_{i = 1}^n \sum_{r = 1}^{R'} x_{i^{(r)}, g} \le R$. Dividing by $R' = (Q + 2) R_0$ gives $c_g \le \frac{Q}{Q + 2} < 1$ and
  $$1 - c_g \le 1 - \frac{Q - 1}{Q + 2} = \frac{3}{Q + 2} < \gamma \qquad (n \ge 1).$$
- *Gold utility loss:* For each $i \in [n]$,
  $$\frac{1}{R'} \sum_{r = 1}^{R'} 2 U x_{i^{(r)}, g_{\mathrm{top}}} \le \frac{2 U S_{\mathrm{top}}}{R'} = \frac{2 U n}{Q + 2} < U \gamma.$$

Let $D := \sum_{i = 1}^n (1 - r_i) = \sum_{g \in G} (1 - c_g) > 0$ (since $c_g < 1$), and define the repaired matrix
$$\hat{x}_{i, g} := \bar{x}_{i, g} + \frac{(1 - r_i)(1 - c_g)}{D} \qquad (i \in [n], \; g \in G).$$
Then $\hat{x}_{i, g} \ge \bar{x}_{i, g} \ge 0$, $\sum_{g \in G} \hat{x}_{i, g} = r_i + (1 - r_i) = 1$, and $\sum_{i = 1}^n \hat{x}_{i, g} = c_g + (1 - c_g) = 1$: **Conditions 1 and 2 of Definition 1 hold identically.** Moreover, $\sum_{g \in G} (\hat{x}_{i, g} - \bar{x}_{i, g}) = 1 - r_i < \gamma$, and because $\hat{x}_{i, g} \ge \bar{x}_{i, g}$ and $u_{i, g} \ge 0$,
$$u_i(\hat{x}_i) \ge u_i(\bar{x}_i) = \frac{1}{R'} \sum_{r = 1}^{R'} \bigl(u_i(x_{i^{(r)}}) - 2 U x_{i^{(r)}, g_{\mathrm{top}}}\bigr) \ge \frac{1}{R'} \sum_{r = 1}^{R'} u_i(x_{i^{(r)}}) - U \gamma.$$

Now define $\hat{p}_g := p_g / B \ge 0$ for $g \in G$, $\hat{p}_{\min} := \min_{g \in G} \hat{p}_g$, and $\theta := \frac{\varepsilon}{16 n U} = \frac{1}{16 n U E}$. Set
$$\varepsilon' := \frac{\Delta_p}{B} + 2 n \gamma.$$
Using $\frac{\Delta_p}{B} \le 2 Q \Delta_p = \frac{12 Q}{L} + \frac{84 Q L}{K}$ and $2 n \gamma = \frac{2 n (2 n + 1)}{Q} \le \frac{6 n^2}{Q}$, our parameter choices directly yield:
$$2 n \gamma \le \frac{6 n^2}{192 n^3 U E^2} = \frac{1}{32 n U E^2}, \qquad \frac{12 Q}{L} = \frac{1}{64 n U E^2}, \qquad \frac{84 Q L}{K} = \frac{1}{64 n U E^2},$$
and therefore
$$\varepsilon' = \frac{\Delta_p}{B} + 2 n \gamma \;\le\; \frac{1}{16 n U E^2} \;=\; \theta \varepsilon.$$

For every $i \in [n]$, using $p(\bar{x}_i) \le \frac{1}{R'} \sum_r p(x_{i^{(r)}}) \le B + \Delta_p$ and $p_g / B \le 2 n$,
$$\hat{p}(\hat{x}_i) = \frac{p(\bar{x}_i)}{B} + \sum_{g \in G} \frac{p_g}{B}(\hat{x}_{i, g} - \bar{x}_{i, g}) \;\le\; 1 + \frac{\Delta_p}{B} + 2 n \gamma \;=\; 1 + \varepsilon'.$$

We now define $p^{\mathrm{HZ}} \in \mathbb{R}_{\ge 0}^n$ by two exhaustive cases:

- **Case A: $\hat{p}_{\min} \le 1 - \theta$.** Define
  $$p^{\mathrm{HZ}}_g := \frac{\hat{p}_g - \hat{p}_{\min}}{1 - \hat{p}_{\min}} \ge 0 \qquad (g \in G).$$
  - *Condition 3:* $\min_{g \in G} p^{\mathrm{HZ}}_g = 0$ identically.
  - *Condition 4:* For every $i \in [n]$,
    $$p^{\mathrm{HZ}}(\hat{x}_i) = \frac{\hat{p}(\hat{x}_i) - \hat{p}_{\min}}{1 - \hat{p}_{\min}} \le \frac{(1 + \varepsilon') - \hat{p}_{\min}}{1 - \hat{p}_{\min}} = 1 + \frac{\varepsilon'}{1 - \hat{p}_{\min}} \le 1 + \frac{\varepsilon'}{\theta} \le 1 + \varepsilon.$$
  - *Condition 5:* For any $y \in \Delta(G)$, $p^{\mathrm{HZ}}(y) \le 1 \iff \hat{p}(y) \le 1 \iff p(y) \le B$. For every clone $i^{(r)}$, dual optimality gives
    $$u_i(x_{i^{(r)}}) - u_i(y) \ge \frac{p(x_{i^{(r)}}) - p(y)}{w_{i^{(r)}}} \ge \frac{(B - \Delta_p) - B}{w_{i^{(r)}}} = -\frac{\Delta_p / B}{w_{i^{(r)}} / B} \ge -4 U \frac{\Delta_p}{B}.$$
    Averaging over $r = 1, \dots, R'$ and subtracting the gold loss $U \gamma$ yields
    $$u_i(\hat{x}_i) - u_i(y) \ge -4 U \frac{\Delta_p}{B} - U \gamma \ge -4 U \varepsilon' \ge -\frac{\varepsilon^2}{4 n} \ge -\varepsilon.$$

- **Case B: $\hat{p}_{\min} > 1 - \theta$.** Define $p^{\mathrm{HZ}}_g := 0$ for all $g \in G$.
  - *Conditions 3 & 4:* $\min_{g \in G} p^{\mathrm{HZ}}_g = 0$ and $p^{\mathrm{HZ}}(\hat{x}_i) = 0 \le 1 + \varepsilon$ identically.
  - *Condition 5:* Because $\hat{x}$ is doubly stochastic, $\sum_{g \in G} \hat{p}_g = \sum_{i = 1}^n \hat{p}(\hat{x}_i) \le n(1 + \varepsilon')$. Since $\hat{p}_h > 1 - \theta$ for all $h \in G$, every $g \in G$ satisfies
    $$\hat{p}_g = \sum_{h \in G} \hat{p}_h - \sum_{h \neq g} \hat{p}_h \le n(1 + \varepsilon') - (n - 1)(1 - \theta) = 1 + n \varepsilon' + (n - 1)\theta \le 1 + n \varepsilon' + n \theta.$$
    Hence for *every* $y \in \Delta(G)$, $p(y) = B \hat{p}(y) \le B(1 + n \varepsilon' + n \theta)$. For every clone $i^{(r)}$,
    $$u_i(x_{i^{(r)}}) - u_i(y) \ge \frac{(B - \Delta_p) - B(1 + n \varepsilon' + n \theta)}{w_{i^{(r)}}} = -\frac{\Delta_p / B + n \varepsilon' + n \theta}{w_{i^{(r)}} / B} \ge -4 U \Bigl(\frac{\Delta_p}{B} + n \varepsilon' + n \theta\Bigr).$$
    Averaging over $r = 1, \dots, R'$ and subtracting $U \gamma$ gives
    $$u_i(\hat{x}_i) - u_i(y) \ge -4 U \Bigl(\frac{\Delta_p}{B} + n \varepsilon' + n \theta\Bigr) - U \gamma \ge -\Bigl(\frac{\varepsilon}{8} + \frac{\varepsilon}{4} + \frac{\varepsilon}{4} + \frac{\varepsilon}{8}\Bigr) = -\frac{3}{4} \varepsilon > -\varepsilon.$$

This proves Theorem 3. Chaining Theorem 3 with Theorem 2 (with $V = 2 L U$ and $K = 5376 n Q U L E^2$, noting $V / K = 2 L U / K$, i.e., $\delta = 2 U / K$ in unscaled units) produces an indivisible-goods instance $\mathcal{I}_K$ with:
- $Q = O(n^3 U E^2)$,
- $L = O(n^4 U^2 E^4)$,
- $K = O(n^8 U^4 E^8)$,
- $R_0 = M_{\mathrm{interp}} = O(n^5 U^2 E^4)$,
- $R' = (Q + 2) R_0 = O(n^8 U^3 E^6)$,
- $N' = R' n + M_{\mathrm{interp}} = O(n^9 U^3 E^6)$,
- $m = K N' = O(n^{17} U^7 E^{14})$, and
- $v_{\max} = 2 L U = O(n^4 U^3 E^4)$.

Every step of constructing $\mathcal{I}_K$, recovering the dual $(w, p, \alpha)$ via LP, and extracting $(\hat{x}, p^{\mathrm{HZ}})$ runs in time polynomial in $(n, U, E)$. Combining this with Chen, Chen, Peng, and Yannakakis (SODA 2022, Theorem 1) proves Theorem 1. $\square$

---

### 4.4. Proof of Theorem 4: Strongly Polynomial $O(m^2 \log m)$ Algorithm for $n = 2$ Agents

Let $n = 2$, $v_1, v_2 \in \mathbb{Z}_{\ge 0}^m$, $\ell = \lfloor m / 2 \rfloor$, and $u = \lceil m / 2 \rceil$. For any weight $w_1 > 0$ (fixing $w_2 = 1$), define the item scores $s_g(w_1) := w_1 v_{1, g} - v_{2, g}$. An integral balanced allocation $(A_1, A_2)$ maximizes $w_1 v_1(A_1) + v_2(A_2)$ over $\mathcal{F}_{\mathrm{bal}}$ iff there exists a threshold $c \in \mathbb{R}$ (with $c \ge 0$ if $\ell < u$ and $|A_1| = u$; $c \le 0$ if $\ell < u$ and $|A_1| = \ell$) such that $s_g(w_1) \ge c$ for all $g \in A_1$ and $s_g(w_1) \le c$ for all $g \in A_2$. Equivalently, writing $c' := -c$, we have $v_{2, x} - w_1 v_{1, x} \le c'$ for all $x \in A_1$ and $v_{2, y} - w_1 v_{1, y} \ge c'$ for all $y \in A_2$, with $c' \le 0$ when $|A_1| = u > \ell$ and $c' \ge 0$ when $|A_1| = \ell < u$.

**Lemma 4 (Single-Swap Intermediate Value Lemma for $n = 2$).**
*Let $(A_1, A_2)$ be optimal for weight $w_1 > 0$, and suppose Agent 1 strictly EF1-envies Agent 2: $v_1(A_1) < v_1(A_2 \setminus \{g\})$ for every $g \in A_2$. Suppose $(A'_1, A'_2)$ is obtained from $(A_1, A_2)$ by an optimal single boundary move at the same weight $w_1$:*
- *(Type I: equal-size swap)* $A'_1 = (A_1 \setminus \{h\}) \cup \{g\}$, $A'_2 = (A_2 \setminus \{g\}) \cup \{h\}$ with $h \in A_1, g \in A_2$ both having $s_g(w_1) = s_h(w_1) = c$; or
- *(Type II: odd-$m$ transfer)* $|A_1| = \ell, |A_2| = u = \ell + 1$, $A'_1 = A_1 \cup \{g\}$, $A'_2 = A_2 \setminus \{g\}$ with $g \in A_2$ having $s_g(w_1) = 0$.

*Then Agent 2 does **not** EF1-envy Agent 1 in $(A'_1, A'_2)$.*

*Proof.*
Let $c' := -c$. In both move types, remove good $g \in A'_1$ from $A'_1$.
- **Type I with $|A_1| = |A_2| = k$:** Then $|A_2 \setminus \{g\}| = k - 1 = |A_1 \setminus \{h\}|$, so summing $v_{2, y} - w_1 v_{1, y} \ge c'$ over $y \in A_2 \setminus \{g\}$ and $v_{2, x} - w_1 v_{1, x} \le c'$ over $x \in A_1 \setminus \{h\}$ cancels $(k - 1) c'$ identically:
  $$v_2(A'_2) - v_2(A'_1 \setminus \{g\}) = v_{2, h} + v_2(A_2 \setminus \{g\}) - v_2(A_1 \setminus \{h\}) \ge 0 + w_1\bigl(v_1(A_2 \setminus \{g\}) - v_1(A_1 \setminus \{h\})\bigr).$$
  Since $v_1(A_1 \setminus \{h\}) \le v_1(A_1) < v_1(A_2 \setminus \{g\})$ and $w_1 > 0$, we obtain $v_2(A'_2) > v_2(A'_1 \setminus \{g\})$.
- **Type I with $|A_1| = \ell + 1, |A_2| = \ell$:** Here $|A_2 \setminus \{g\}| = \ell - 1$ and $|A_1 \setminus \{h\}| = \ell$. Summing the dual bounds gives
  $$v_2(A_2 \setminus \{g\}) - v_2(A_1 \setminus \{h\}) \ge w_1\bigl(v_1(A_2 \setminus \{g\}) - v_1(A_1 \setminus \{h\})\bigr) - c'.$$
  Because $h$ lies on the tight boundary $s_h(w_1) = c = -c'$, we have $v_{2, h} = w_1 v_{1, h} + c'$. Adding $v_{2, h}$ cancels $-c'$ identically:
  $$v_2(A'_2) - v_2(A'_1 \setminus \{g\}) = v_{2, h} + v_2(A_2 \setminus \{g\}) - v_2(A_1 \setminus \{h\}) \ge w_1\bigl(v_1(A_2 \setminus \{g\}) - v_1(A_1 \setminus \{h\}) + v_{1, h}\bigr) = w_1\bigl(v_1(A_2 \setminus \{g\}) - v_1(A_1)\bigr) > 0.$$
- **Type I with $|A_1| = \ell, |A_2| = \ell + 1$:** Here $|A_2 \setminus \{g\}| = \ell = |A_1|$, so the $\ell c'$ terms cancel directly between $A_2 \setminus \{g\}$ and $A_1$:
  $$v_2(A'_2) - v_2(A'_1 \setminus \{g\}) = \bigl(v_2(A_2 \setminus \{g\}) + v_{2, h}\bigr) - \bigl(v_2(A_1) - v_{2, h}\bigr) = \bigl(v_2(A_2 \setminus \{g\}) - v_2(A_1)\bigr) + 2 v_{2, h} \ge w_1\bigl(v_1(A_2 \setminus \{g\}) - v_1(A_1)\bigr) + 0 > 0.$$
- **Type II ($|A_1| = \ell, |A_2| = \ell + 1$, $A'_1 = A_1 \cup \{g\}, A'_2 = A_2 \setminus \{g\}$):** Here $c = c' = 0$, and $|A_2 \setminus \{g\}| = \ell = |A_1|$, so
  $$v_2(A'_2) - v_2(A'_1 \setminus \{g\}) = v_2(A_2 \setminus \{g\}) - v_2(A_1) \ge w_1\bigl(v_1(A_2 \setminus \{g\}) - v_1(A_1)\bigr) > 0. \quad \square$$

**Proof of Theorem 4.**
Collect all critical positive breakpoints $0 < \beta_1 < \dots < \beta_T < \infty$ where $w_1 v_{1, g} - v_{2, g} = w_1 v_{1, h} - v_{2, h}$ for some $g \neq h$ (giving $w_1 = (v_{2, g} - v_{2, h}) / (v_{1, g} - v_{1, h}) > 0$) or, when $m$ is odd, $w_1 v_{1, g} - v_{2, g} = 0$ (giving $w_1 = v_{2, g} / v_{1, g} > 0$). There are at most $T \le \binom{m}{2} + m = O(m^2)$ breakpoints, which are deduplicated and sorted in $O(m^2 \log m)$ time. Define the $T + 1$ interior sample weights $w^{(0)} := 1$ if $T = 0$, and otherwise $w^{(0)} := \beta_1 / 2$, $w^{(t)} := (\beta_t + \beta_{t+1}) / 2$ ($1 \le t \le T - 1$), and $w^{(T)} := 2 \beta_T$. For any $w_1 > 0$, define the canonical optimal balanced allocation $(A_1(w_1), A_2(w_1))$ by sorting goods by $s_g(w_1)$ descending (breaking ties deterministically) and choosing $|A_1(w_1)| = u$ when $\ell < u$ if and only if the $(\ell + 1)$-st largest score $s_{(\ell+1)}(w_1)$ is strictly positive.

*Endpoints (including odd-$m$ zero valuations).* At $w_1 = w^{(0)}$ (which satisfies $w^{(0)} < \beta_1$ when $T \ge 1$), every pair $g, h$ with $v_{2, g} > v_{2, h}$ satisfies $s_g(w^{(0)}) < s_h(w^{(0)})$, and when $m$ is odd every good with $v_{2, g} > 0$ satisfies $s_g(w^{(0)}) < 0$. Hence Agent 2 receives either her $u$ highest-$v_2$ goods (when at least $u$ goods have $v_{2, g} > 0$) or all goods with $v_{2, g} > 0$ (even if $|A_2| = \ell$ due to zero valuations); in either case $v_2(A_2) \ge v_2(A_1)$ (exact EF, hence EF1). Symmetrically, at $w_1 = w^{(T)}$, Agent 1 receives either her $u$ highest-$v_1$ goods or all goods with $v_{1, g} > 0$, so $v_1(A_1) \ge v_1(A_2)$ (exact EF, hence EF1). In particular, when $T = 0$ ($w^{(0)} = w^{(T)} = 1$), $(A_1(1), A_2(1))$ is already balanced EF1 + balanced fPO.

*Monotonicity of Agent 1's EF1 predicate.* Let $\mathrm{ef}_1(w_1)$ denote the predicate that Agent 1 does not EF1-envy Agent 2 in $(A_1(w_1), A_2(w_1))$. We prove that $\mathrm{ef}_1(w_1)$ is nondecreasing in $w_1 > 0$. Take any $0 < w_1 < w'_1$ with canonical optimal allocations $(A_1, A_2)$ and $(A'_1, A'_2)$, and set $R_{\mathrm{in}} := A'_1 \setminus A_1$ and $R_{\mathrm{out}} := A_1 \setminus A'_1$. Since every $s_g(w_1)$ is nondecreasing in $w_1$ (as $v_{1, g} \ge 0$), $s_{(\ell+1)}(w_1)$ is nondecreasing in $w_1$, so $|A'_1| \ge |A_1|$ and $|R_{\mathrm{in}}| \ge |R_{\mathrm{out}}|$. For any $g \in R_{\mathrm{in}}$ and $h \in R_{\mathrm{out}}$, adding the optimality inequalities $w_1 v_{1, h} - v_{2, h} \ge w_1 v_{1, g} - v_{2, g}$ and $w'_1 v_{1, g} - v_{2, g} \ge w'_1 v_{1, h} - v_{2, h}$ yields $(w'_1 - w_1)(v_{1, g} - v_{1, h}) \ge 0$, hence $v_{1, g} \ge v_{1, h}$; combined with $|R_{\mathrm{in}}| \ge |R_{\mathrm{out}}|$ and $v_1 \ge 0$, this gives $v_1(A'_1) \ge v_1(A_1)$ and $v_1(A'_2) \le v_1(A_2)$. Suppose $\mathrm{ef}_1(w_1)$ holds; if $A'_2 = \emptyset$, $\mathrm{ef}_1(w'_1)$ holds vacuously, so assume $A'_2 \neq \emptyset$ (hence $A_2 \neq \emptyset$) and let $g^* \in \arg\max_{g \in A_2} v_{1, g}$, so $v_1(A_1) \ge v_1(A_2) - v_{1, g^*}$. If $g^* \in A'_2$, then $v_1(A'_2) - \max_{A'_2} v_1 \le v_1(A_2) - v_{1, g^*} \le v_1(A'_1)$. If $g^* \in R_{\mathrm{in}}$ and $R_{\mathrm{out}} = \emptyset$, then $v_1(A'_2) \le v_1(A_2) - v_{1, g^*} \le v_1(A'_1)$. If $g^* \in R_{\mathrm{in}}$ and $h_0 \in R_{\mathrm{out}} \subseteq A'_2$, then $|R_{\mathrm{in}} \setminus \{g^*\}| \ge |R_{\mathrm{out}} \setminus \{h_0\}|$ and $v_{1, g} \ge v_{1, h}$ imply $v_1(R_{\mathrm{in}} \setminus \{g^*\}) \ge v_1(R_{\mathrm{out}} \setminus \{h_0\})$, yielding
$$v_1(A'_2) - \max_{g \in A'_2} v_{1, g} \le v_1(A'_2) - v_{1, h_0} = v_1(A_2) - v_{1, g^*} - \bigl(v_1(R_{\mathrm{in}} \setminus \{g^*\}) - v_1(R_{\mathrm{out}} \setminus \{h_0\})\bigr) \le v_1(A_1) \le v_1(A'_1).$$
Hence $\mathrm{ef}_1(w'_1)$ holds.

*Binary search and breakpoint transition.* Evaluate $w^{(0)}$: if $\mathrm{ef}_1(w^{(0)})$ holds, both agents are EF1 and we return $(A_1(w^{(0)}), A_2(w^{(0)}), w^{(0)})$. Otherwise $T \ge 1$, $\mathrm{ef}_1(w^{(0)}) = \mathrm{false}$, and $\mathrm{ef}_1(w^{(T)}) = \mathrm{true}$. By monotonicity of $\mathrm{ef}_1$, binary search over $\{0, \dots, T\}$ uses $O(\log T) = O(\log m)$ evaluations of $(A_1(w^{(t)}), A_2(w^{(t)}))$ (each taking $O(m \log m)$ time) to find the unique index $t^*$ with $\mathrm{ef}_1(w^{(t^*)}) = \mathrm{false}$ and $\mathrm{ef}_1(w^{(t^* + 1)}) = \mathrm{true}$. If Agent 2 is EF1 at $w^{(t^* + 1)}$, return $(A_1(w^{(t^* + 1)}), A_2(w^{(t^* + 1)}), w^{(t^* + 1)})$. Otherwise let $\beta := \beta_{t^* + 1}$, $(A_1^-, A_2^-) := (A_1(w^{(t^*)}), A_2(w^{(t^*)}))$, and $(A_1^+, A_2^+) := (A_1(w^{(t^* + 1)}), A_2(w^{(t^* + 1)}))$. By continuity across the breakpoint-free intervals $(w^{(t^*)}, \beta)$ and $(\beta, w^{(t^* + 1)})$, both $A^-$ and $A^+$ are optimal at $w_1 = \beta$, and all items in $(A_1^+ \setminus A_1^-) \cup (A_1^- \setminus A_1^+)$ share a common boundary score $c$ at $w_1 = \beta$ (specifically $c = 0$ if $|A_1^+| = |A_1^-| + 1$). Executing paired Type I swaps from $A_1^- \setminus A_1^+$ into $A_1^+ \setminus A_1^-$ followed by at most one Type II transfer reaches $A^+$ in at most $m$ optimal moves at $w_1 = \beta$. At the first move where $\mathrm{ef}_1$ flips from $\mathrm{false}$ to $\mathrm{true}$, Lemma 4 guarantees that Agent 2 does not EF1-envy Agent 1 while exact optimality for $w_1^* = \beta > 0$ is preserved. Total runtime is $O(m^2 \log m)$ (sorting the breakpoints) plus $O(m \log^2 m)$ (binary search) plus $O(m^2)$ (at most $m$ boundary moves), i.e., strongly polynomial time $O(m^2 \log m)$. $\square$

---

### 4.5. Proof of Theorem 5(3): Verified Structural Counterexamples

1. **Balanced integral MNW fails EF1 ($n = 2, m = 6$):**
   Let $v_1 = (100, 100, 100, 1, 1, 1)$ and $v_2 = (10, 10, 10, 5, 5, 5)$. Every balanced allocation gives 3 goods to each agent. Let $t \in \{0, 1, 2, 3\}$ be the number of goods from $\{0, 1, 2\}$ assigned to Agent 1. The Nash welfare is
   $$N(t) = (100 t + (3 - t))(10(3 - t) + 5 t) = (99 t + 3)(30 - 5 t).$$
   Evaluating all four values: $N(0) = 90$, $N(1) = 2550$, $N(2) = 4020$, $N(3) = 4500$. Thus the *unique* balanced MNW allocation is $A_1 = \{0, 1, 2\}$, $A_2 = \{3, 4, 5\}$, where $v_2(A_2) = 15 < 20 = v_2(A_1 \setminus \{g\})$ for every $g \in A_1$, violating EF1.

2. **Fractional balanced MNW fails EF ($n = 2, m = 2$):**
   Let $u_1 = (10, 1)$ and $u_2 = (10, 9)$. Any doubly stochastic matrix has $x_1 = (t, 1 - t)$ and $x_2 = (1 - t, t)$ for $t \in [0, 1]$. Maximizing $u_1(x_1) u_2(x_2) = (9 t + 1)(10 - t) = -9 t^2 + 89 t + 10$ over $t \in [0, 1]$ has derivative $-18 t + 89 \ge 71 > 0$ on $[0, 1]$, so the unique maximizer is $t^* = 1$: $x_1 = (1, 0), x_2 = (0, 1)$. Here $u_2(x_2) = 9 < 10 = u_2(x_1)$, so Agent 2 envies Agent 1.

3. **Strong Balanced-pEF1 fails to exist while Dual-pEF1 succeeds ($n = 3, m = 6$):**
   Let $v_1 = (100, 100, 100, 0, 100, 100)$, $v_2 = (1, 0, 0, 0, 0, 100)$, $v_3 = (1, 0, 0, 1, 0, 0)$. Exhaustive enumeration of all $90$ balanced allocations and LP feasibility testing (verified in `verify.py`) confirms that *no* balanced allocation admits $(w, p, \alpha)$ with $w_i > 0, \alpha_i \ge 0$ and $p(A_i) \ge p(A_j) - \max_{g \in A_j} p_g$ for all $i, j$. (Conceptually, Agent 1 must receive two goods from $\{1, 2, 4\}$ valued at $0$ by Agents 2 and 3, forcing $p_1 = p_2 = p_4$, while Agent 2 must receive good $5$ and one zero-valued good, forcing $p_5 > p_4$, and Agent 3 receives $\{0, 3\}$ with $p_0, p_3 \ge p_4 + w_3 > p_4$; thus $p(A_1) = 2 p_4 < p_0 + p_3 - \max(p_0, p_3)$ unless $\alpha_1 > 0$ is credited in $L_1 = p(A_1) + \alpha_1$.) In contrast, the balanced allocation $A_1 = \{1, 2\}, A_2 = \{4, 5\}, A_3 = \{0, 3\}$ satisfies **Dual-pEF1** with the exact integer dual certificate $w = (1, 1, 1)$, $p = (1, 0, 0, 1, 0, 100)$, $\alpha = (100, 0, 0)$, giving $L = (100, 100, 2)$ and $R = (0, 0, 1)$, so $\min_i L_i = 2 \ge 1 = \max_j R_j$.

---

## 5. Verification Receipts

All claims, explicit constants, end-to-end extractions, positive $n = 2$ certificates, and structural counterexamples are independently verified by the self-contained script verify.py. Executing `python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/major-5/work/FE210/verify.py` exits with code `0` and produces:

```text
[1/5] Verifying exact reduction parameter inequalities (Fraction arithmetic)...
  PASS: All 6 parameter tuples verified in exact Fraction arithmetic.
[2/5] Running end-to-end concrete reduction + HZ extraction tests...
  PASS [3x3 4-valued market (Case A, Q=20, L=6) -> Case A]: delta_obs=4.44e-16, B=0.3495, budget_excess=0.1785, max_util_err=0.6162
  PASS [3x3 4-valued market (Case A, Q=200, L=20) -> Case A]: delta_obs=0.00e+00, B=0.3058, budget_excess=0.0268, max_util_err=0.0778
  PASS [2x2 uniform market (Case B, Q=200, L=20) -> Case B]: delta_obs=0.00e+00, B=0.4988, budget_excess=-1.0000, max_util_err=0.0000
  PASS [3x3 perturbed NON-HZ exact fPO + delta-EF -> Case A]: delta_obs=0.0023, spending_spread=0.00061 <= bound=0.1410, budget_excess=0.0268, max_util_err=0.0755
[3/5] Verifying Exact Replication Lemma and 3v+1 Strictly Positive Shift...
  PASS: Replication Lemma (exact rational dual) & 3v+1 positive shift verified.
[4/5] Verifying strongly polynomial n=2 algorithm on 250 instances...
  PASS: All 250 instances solved with exact rational EF1 + balanced-fPO certificates.
[5/5] Verifying structural counterexamples (Theorem 5)...
  PASS: All 3 structural counterexamples and exact Dual-pEF1 certificate verified.

ALL FE-210 VERIFICATION CHECKS PASSED (exit 0).
```

---

## 6. Scope, Caveats, and Open Directions

1. **Complexity assumption and source problem.** Theorem 1 is a conditional disproof under the standard separation $\mathrm{PPAD} \not\subseteq \mathrm{P}$, reducing from the PPAD-complete problem of computing an inverse-polynomial $\varepsilon$-approximate Hylland–Zeckhauser equilibrium (Chen, Chen, Peng, and Yannakakis, SODA 2022, Theorem 1). Every step of our reduction from $\varepsilon$-HZ to balanced EF1 + balanced fPO is completely self-contained and verified.
2. **Parameter regime.** Our reduction produces instances with $m / n = \mathrm{poly}(n)$ and $v_{\max} = \mathrm{poly}(n)$, which suffices to refute any pseudopolynomial-time algorithm running in time $\mathrm{poly}(n, m, v_{\max})$—directly answering FE-210 (`specs/210.md`). Two sharper regime questions remain open:
   - *Constant $v_{\max}$ or constant bundle size $k = m / n \ge 2$:* Our interpolation grid scales integer utilities by $L = \mathrm{poly}(n)$ and replicates goods by $K = \mathrm{poly}(n)$. Whether balanced EF1 + balanced fPO remains PPAD-hard when $v_{\max} = O(1)$ (e.g., 3- or 4-valued utilities) or when $k = m / n = O(1)$ (e.g., $k = 2$) is open.
   - *Constant number of agents $n \ge 3$:* Theorem 4 resolves $n = 2$ in $O(m^2 \log m)$ time; whether fixed $n \ge 3$ (e.g., $n = 3$) admits a polynomial or pseudopolynomial algorithm remains open.
3. **Relaxations of fairness or efficiency.** Our proof crucially uses *exact* balanced fPO (to extract an exact dual $(w, p, \alpha)$) and *exact* EF1 (to obtain $\delta$-EF with $\delta = 1/\mathrm{poly}(n)$). Computing balanced EF1 + integral balanced PO (rather than fPO), or balanced $(2 + \varepsilon)$-approximate EF1 + balanced fPO (analogous to Tröbst and Vazirani's Nash-bargaining approximation for fractional matching), remains an intriguing positive direction.

---

## References

- S. Barman, S. K. Krishnamurthy, and R. Vaish (2018). *Finding Fair and Efficient Allocations*. EC 2018.
- T. Chen, X. Chen, B. Peng, and M. Yannakakis (2022). *Computational Hardness of the Hylland–Zeckhauser Scheme*. SODA 2022 (arXiv:2107.05746).
- B. Cookson, N. Shah, and P. Verma (2026). *Fair and Efficient Balanced Allocations for Additive Valuations* (arXiv:2608.06325, §6 Open Question 6).
- A. Hylland and R. Zeckhauser (1979). *The Efficient Allocation of Individuals to Positions*. Journal of Political Economy 87(2), 293–314.
- T. Tröbst and V. V. Vazirani (2024). *Cardinal-Utility Matching Markets: The Quest for Envy-Freeness, Pareto-Optimality, and Efficient Computability* (arXiv:2402.08851).
- V. V. Vazirani and M. Yannakakis (2021). *Computational Complexity of the Hylland–Zeckhauser Scheme*. ITCS 2021 / SIAM Journal on Computing.
