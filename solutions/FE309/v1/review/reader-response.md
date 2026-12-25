# FE-309 Independent Blind Reader Response

---

## Question 1: Model, Headline Disproof Theorems, Auxiliary Axioms, and (Q1) vs. (Q2)

### 1.1 Combinatorial Auction Model

- **Agents and items.** There are $n \ge 2$ bidders indexed by $\{1, \dots, n\}$ and a finite set $M = \{1, \dots, m\}$ of $m \ge 3$ heterogeneous indivisible items.
- **Allocation spaces.**
  - The set of all **feasible allocations** (allowing unallocated items / free disposal) is
    $$A := \bigl\{ a = (a_1, \dots, a_n) \in (2^M)^n : a_i \cap a_j = \emptyset \;\; \forall i \neq j \bigr\}, \qquad |A| = (n + 1)^m.$$
  - The subset of **complete allocations** (every item must be allocated) is
    $$A_{\mathrm{full}} := \left\{ a \in A : \bigcup_{i=1}^n a_i = M \right\}, \qquad |A_{\mathrm{full}}| = n^m.$$
- **Valuation domains.** Each bidder $i \in \{1, \dots, n\}$ privately holds a normalized, monotone nondecreasing, no-externalities valuation $v_i : 2^M \to \mathbb{R}_{\ge 0}$ satisfying $v_i(\emptyset) = 0$ and $S \subseteq T \subseteq M \implies v_i(S) \le v_i(T)$.
  - $V_{\mathrm{mon}}$ denotes the full domain of all such valuations, and $V_{\mathrm{mon}}^n$ is the space of valuation profiles.
  - The **strictly monotone interior** is
    $$\mathrm{int}(V_{\mathrm{mon}}) := \bigl\{ v_i \in V_{\mathrm{mon}} : S \subsetneq T \subseteq M \implies v_i(S) < v_i(T) \bigr\}.$$
- **Deterministic direct mechanism.** A deterministic direct combinatorial auction $(f, p_1, \dots, p_n)$ consists of an allocation rule $f : V_{\mathrm{mon}}^n \to A$ (or $A_{\mathrm{full}}$) and payment rules $p_1, \dots, p_n : V_{\mathrm{mon}}^n \to \mathbb{R}$. Bidder $i$ has quasilinear utility $v_i(f_i(v)) - p_i(v)$.
- **Exact DSIC.** For every bidder $i \in \{1, \dots, n\}$, every $v_i, v'_i \in V_{\mathrm{mon}}$, and every $v_{-i} \in V_{\mathrm{mon}}^{n-1}$,
  $$v_i(f_i(v_i, v_{-i})) - p_i(v_i, v_{-i}) \;\ge\; v_i(f_i(v'_i, v_{-i})) - p_i(v'_i, v_{-i}).$$
- **Surjectivity (onto $A$).** For every $a \in A$, there exists $v \in V_{\mathrm{mon}}^n$ such that $f(v) = a$ (analogously onto $A_{\mathrm{full}}$ for complete-allocation rules).
- **Global affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$.** An allocation rule $f : V_{\mathrm{mon}}^n \to A$ is a *(global) affine maximizer* if there exist nonnegative bidder weights $w_1, \dots, w_n \ge 0$, not all zero, and outcome-dependent real constants $(c_a)_{a \in A} \in \mathbb{R}^A$ such that for every profile $v \in \mathrm{int}(V_{\mathrm{mon}})^n$,
  $$f(v) \;\in\; \arg\max_{a \in A} \left( \sum_{i=1}^n w_i v_i(a_i) + c_a \right).$$
  Note that this is a *weak* optimality requirement allowing arbitrary tie-breaking on ties.

### 1.2 Lean-Formalized Headline Disproof Theorems

Both headline theorems refute global affine maximization unconditionally:

1. **Theorem 1 (`FE309.fe309_disproof`, Mechanism $\Delta_n$ on $A$).** For every $n \ge 2$ and $m \ge 3$ (and indeed Parts 1–7 hold for all $n \ge 2$ and $m \ge 1$), there exist an allocation rule $f^\Delta : V_{\mathrm{mon}}^n \to A$, payment rules $p^\Delta$, and a $v_i$-independent menu price function $\mathrm{menu}$ (Mechanism $\Delta_n$) that simultaneously satisfy exact DSIC, ex-post IR, NPT, zero-empty-pay, surjectivity onto $A$, strong interior surjectivity onto $A$, exact Allocation Non-Bossiness (ANB), exact Monotone Weak-IIA, full Player Decisiveness, exact menu pricing ($p_i^\Delta(v) = \mathrm{menu}(v_{-i}, i, f_i^\Delta(v))$), menu utility maximization over all $S \subseteq M$, global continuity of menu prices $v_{-i} \mapsto \mathrm{menu}(v_{-i}, i, S)$ for every $(i, S)$, and **$\neg\,\mathrm{IsGlobalAffineMaximizer}$** on $\mathrm{int}(V_{\mathrm{mon}})^n$.
2. **Theorem 2 (`FE309.theorem2_gamma_disproof`, Mechanism $\Gamma_n$ on $A_{\mathrm{full}}$).** For every $n \ge 2$ and $m \ge 2$, there exist an allocation rule $f^\Gamma : V_{\mathrm{mon}}^n \to A_{\mathrm{full}}$, payment rules $p^\Gamma$, and a $v_i$-independent menu price function $\mathrm{menu}$ (Mechanism $\Gamma_n$) that simultaneously satisfy exact DSIC, ex-post IR, NPT, zero-empty-pay, surjectivity onto $A_{\mathrm{full}}$, strong interior surjectivity onto $A_{\mathrm{full}}$, exact ANB, exact Monotone Weak-IIA, exact menu pricing, menu utility maximization and global continuity of menu prices for $S \in \{\emptyset, M\}$ (while proper nonempty bundles $\emptyset \subsetneq S \subsetneq M$ transition from $+\infty$ on $\{k_{\mathrm{full}, -i} = 0\}$ to finite VCG prices on $\{k_{\mathrm{full}, -i} \ge 1\}$), and **$\neg\,\mathrm{IsGlobalAffineMaximizer}$** on $\mathrm{int}(V_{\mathrm{mon}})^n$.

### 1.3 Auxiliary Axioms Simultaneously Satisfied by Mechanism $\Delta_n$

Even though FE-309 imposes no auxiliary axioms beyond DSIC and onto $A$, Mechanism $\Delta_n$ violates global affine maximization while simultaneously satisfying all six standard auxiliary properties in the literature:

1. Exact **DSIC**, **ex-post individual rationality (IR)** ($v_i(f_i^\Delta(v)) - p_i^\Delta(v) \ge 0$), **no positive transfers (NPT)** ($p_i^\Delta(v) \ge 0$), and **zero payment for the empty bundle** ($f_i^\Delta(v) = \emptyset \implies p_i^\Delta(v) = 0$) everywhere on $V_{\mathrm{mon}}^n$;
2. **Strong interior surjectivity onto $A$**: every $a \in A$ is the constant outcome of $f^\Delta$ on a nonempty sup-norm open ball contained in $\mathrm{int}(V_{\mathrm{mon}})^n$;
3. Exact **Allocation Non-Bossiness (ANB)** everywhere on $V_{\mathrm{mon}}^n$: $f_i^\Delta(v_i, v_{-i}) = f_i^\Delta(v'_i, v_{-i}) \implies f^\Delta(v_i, v_{-i}) = f^\Delta(v'_i, v_{-i})$;
4. Exact **Monotone Weak-IIA** everywhere on $V_{\mathrm{mon}}^n$ (strictly stronger than both Value-Agreement IIA and Lavi–Mu'alem–Nisan's Difference-Agreement Weak-IIA): if $f^\Delta(v) = a$, $f^\Delta(v') = b$, and $v'_i(a_i) - v'_i(b_i) \ge v_i(a_i) - v_i(b_i)$ for all $i$, then $a = b$;
5. Full **Player Decisiveness** (consumer sovereignty): for every $i$, every $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and every $S \subseteq M$, there exists $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ such that $f_i^\Delta(v_i, v_{-i}) = S$;
6. **Globally continuous menu prices**: $v_{-i} \mapsto p_i^\Delta(v_{-i}; S)$ is continuous on all of $V_{\mathrm{mon}}^{n-1}$ for every bidder $i$ and every bundle $S \subseteq M$.

### 1.4 Sharp Conceptual Separation: (Q1) vs. (Q2)

Lavi, Mu'alem, and Nisan (FOCS 2003, §1 & §4–5) proved that under Weak-IIA and decisiveness, deterministic truthful combinatorial auctions on $V_{\mathrm{mon}}^n$ are *almost* affine maximizers—meaning they coincide with an affine maximizer whenever all marginal valuation increments exceed a finite threshold $K$—and explicitly conjectured that the *"almost"* qualifier was merely an artifact of their proof. This separates two distinct mathematical questions:

- **(Q1 — Removing *"almost"* from Lavi–Mu'alem–Nisan):** Must every onto deterministic DSIC rule on $V_{\mathrm{mon}}^n$ be a *global* affine maximizer on all of $\mathrm{int}(V_{\mathrm{mon}})^n$?
  **Unconditionally refuted** by Mechanism $\Delta_n$ (`FE309.fe309_disproof`) on $A$ and Mechanism $\Gamma_n$ (`FE309.theorem2_gamma_disproof`) on $A_{\mathrm{full}}$, even when Monotone Weak-IIA, ANB, Player Decisiveness (for $\Delta_n$), IR, NPT, strong interior surjectivity, and globally continuous menus are all simultaneously enforced. Thus the *"almost"* qualifier in Lavi–Mu'alem–Nisan (2003) is structurally indispensable, not a proof artifact.
- **(Q2 — Removing Weak-IIA / ANB from *almost* affine maximization):** Without Weak-IIA or ANB, must every onto deterministic DSIC rule on $V_{\mathrm{mon}}^n$ ($n \ge 2, m \ge 3$) still be an *almost* affine maximizer (equivalently, as shown in Question 6(a), a global linear welfare maximizer under positive scale invariance $f(\lambda v) = f(v)$)?
  Because both $\Delta_n$ and $\Gamma_n$ enter Region II whenever every marginal valuation increment exceeds $K > 11$ (since $v_i(\{1\}) > 11 \implies U_i(v_i) > 10$ and $v_i(M) > 10$ for all $i$, forcing $k(v) = k_{\mathrm{full}}(v) = n \ge 2$), both mechanisms coincide with pairwise-penalized VCG—an affine maximizer with $w_i \equiv 1$—on the asymptotic cone $V_K^n$. Hence $\Delta_n$ and $\Gamma_n$ *are* almost affine maximizers, and **(Q2) remains open.**

---

## Question 2: Definition of Mechanism $\Delta_n$ and Proof of Lemma 1 (Origin-Shielding Lemma)

### 2.1 Tie-Breaking Order $\prec$ and Score Transforms $g_i$

1. **Bitmask and lexicographic order $\prec$.** Define $\operatorname{bitmask}(S) := \sum_{t \in S} 2^{t-1}$ for $S \subseteq M = \{1, \dots, m\}$ (or $\sum_{t \in S} 2^t$ on `Fin m`), inducing a strict linear order $\prec$ on $2^M$ in which $\emptyset$ is strictly smallest ($\operatorname{bitmask}(\emptyset) = 0$). Extend $\prec$ lexicographically to allocations $a, b \in A$ (and $A_{\mathrm{full}}$): $a \prec b$ iff at the smallest bidder index $i \in \{1, \dots, n\}$ where $a_i \neq b_i$, we have $\operatorname{bitmask}(a_i) < \operatorname{bitmask}(b_i)$. Write $e_0 := (\emptyset, \dots, \emptyset)$ and $e^{(i)}(S)$ for the single-winner allocation giving $S \neq \emptyset$ to bidder $i$ and $\emptyset$ to all $j \neq i$. Two structural properties of $\prec$ are critical:
   - *Largest-index single-winner preference:* If $i < j$ and $S, T \neq \emptyset$, then $e^{(j)}(T)_r = e^{(i)}(S)_r = \emptyset$ for all $r < i$, while at index $i$ we have $e^{(j)}(T)_i = \emptyset \prec S = e^{(i)}(S)_i$. Thus $e^{(j)}(T) \prec e^{(i)}(S)$: $\prec$-first selection among single-winner allocations automatically favors the **largest** bidder index.
   - *Coordinate separability:* Whenever $a_i = b_i = S$, whether $a \prec b$ depends strictly on $(a_{-i}, b_{-i})$ and is unaffected by $S$.

2. **Piecewise-linear bijection $\phi_{\mathrm{PL}}$, inverse $\phi_{\mathrm{PL}}^{-1}$, and score transforms $g_i$.** Define $\phi_{\mathrm{PL}} : [0, 10] \to [0, 10]$ and its inverse $\phi_{\mathrm{PL}}^{-1} : [0, 10] \to [0, 10]$ by
   $$\phi_{\mathrm{PL}}(t) := \begin{cases} \tfrac{1}{2} t & 0 \le t \le 4, \\ 2 + \tfrac{4}{3}(t - 4) & 4 < t \le 10, \end{cases} \qquad \phi_{\mathrm{PL}}^{-1}(u) := \begin{cases} 2u & 0 \le u \le 2, \\ 4 + \tfrac{3}{4}(u - 2) & 2 < u \le 10. \end{cases}$$
   Key values: $\phi_{\mathrm{PL}}(0) = 0$, $\phi_{\mathrm{PL}}(2) = 1$, $\phi_{\mathrm{PL}}(4) = 2$, $\phi_{\mathrm{PL}}(7) = 6$, $\phi_{\mathrm{PL}}(10) = 10$. Extend $\phi_{\mathrm{PL}}$ continuously to a strictly increasing bijection $\tilde{\phi}_{\mathrm{PL}} : [0, \infty) \to [0, \infty)$ by setting $\tilde{\phi}_{\mathrm{PL}}(t) := t$ for all $t > 10$ (with $\tilde{\phi}_{\mathrm{PL}}^{-1}(u) := u$ for $u > 10$; $\tilde{\phi}_{\mathrm{PL}}$ is $\frac{4}{3}$-Lipschitz and $\tilde{\phi}_{\mathrm{PL}}^{-1}$ is $2$-Lipschitz). Define the bidder score transforms:
   $$g_1(t) := t, \qquad g_i(t) := \tilde{\phi}_{\mathrm{PL}}(t) \quad (i \in \{2, \dots, n\}),$$
   with inverses $g_1^{-1}(u) = u$ and $g_i^{-1}(u) = \tilde{\phi}_{\mathrm{PL}}^{-1}(u)$ ($i \ge 2$). Note that for every bidder $i$, $g_i(0) = 0$, $g_i(t) = t$ for all $t \ge 10$, and $g_i(t) < 10 \iff t < 10$.

### 2.2 Standalone Surplus, High-Surplus Count, Objective $\Phi$, and Definition 1

For each bidder $i \in \{1, \dots, n\}$ and $v_i \in V_{\mathrm{mon}}$, define:
- **Standalone net surplus at unit item prices:**
  $$U_i(v_i) := \max_{S \subseteq M} \bigl(v_i(S) - |S|\bigr) \;\ge\; v_i(\emptyset) - 0 = 0.$$
- **High-surplus count:**
  $$k(v) := \bigl|\{ i \in \{1, \dots, n\} : U_i(v_i) \ge 10 \}\bigr|.$$
- **Active bidder count and pairwise-penalized VCG objective:** For $a \in A$, let $\mathrm{act}(a) := |\{ i \in \{1, \dots, n\} : a_i \neq \emptyset \}|$ and
  $$\Phi(a; v) := \sum_{i=1}^n \bigl(v_i(a_i) - |a_i|\bigr) - 10\binom{\mathrm{act}(a)}{2} \;=\; \sum_{i=1}^n \bigl(v_i(a_i) - |a_i|\bigr) - 5\,\mathrm{act}(a)\bigl(\mathrm{act}(a) - 1\bigr).$$

**Definition 1 (Mechanism $\Delta_n = (f^\Delta, p_1^\Delta, \dots, p_n^\Delta)$ on $V_{\mathrm{mon}}^n$).**
- **Region I ($k(v) \le 1$):**
  - If $\max_{1 \le i \le n} U_i(v_i) = 0$, set $f^\Delta(v) := e_0 = (\emptyset, \dots, \emptyset)$ and $p_i^\Delta(v) := 0$ for all $i$.
  - Otherwise ($\max_{1 \le i \le n} U_i(v_i) > 0$), let
    $$i^* := \max \arg\max_{1 \le i \le n} g_i(U_i(v_i))$$
    (breaking ties by largest bidder index), and let $S^*$ be the $\prec$-first maximizer of $v_{i^*}(S) - |S|$ over $S \subseteq M$. Because $\max_i g_i(U_i(v_i)) > 0$, we have $U_{i^*}(v_{i^*}) > 0 = v_{i^*}(\emptyset) - 0$, so automatically $S^* \neq \emptyset$. Set $f^\Delta(v) := e^{(i^*)}(S^*)$ with payments
    $$p_{i^*}^\Delta(v) := |S^*| + g_{i^*}^{-1}\!\left(\max_{j \neq i^*} g_j(U_j(v_j))\right), \qquad p_j^\Delta(v) := 0 \quad (j \neq i^*).$$
- **Region II ($k(v) \ge 2$):**
  - Set $a = f^\Delta(v)$ to be the $\prec$-first maximizer of $\Phi(b; v)$ over $b \in A$, with Clarke–VCG payments
    $$p_i^\Delta(v) := H_i(v_{-i}) - \bigl(\Phi(a; v) - v_i(a_i)\bigr), \qquad H_i(v_{-i}) := \max_{b \in A : b_i = \emptyset} \Phi(b; v_{-i}).$$
    (When $b_i = \emptyset$, $v_i(\emptyset) = 0$ so $\Phi(b; v) = \Phi(b; v_{-i})$ is independent of $v_i$.)

### 2.3 Statement and Proof of Lemma 1 (Origin-Shielding Lemma for $\Phi$)

**Lemma 1 (Origin-Shielding Lemma for $\Phi$).** *Let $v \in V_{\mathrm{mon}}^n$ and $a \in A$.*
1. *If $\mathrm{act}(a) = r \ge 2$ and some active bidder $i$ ($a_i \neq \emptyset$) satisfies $v_i(a_i) - |a_i| < 10(r - 1)$, then the allocation $a^{(-i)} \in A$ obtained by replacing $a_i$ with $\emptyset$ (keeping $a_j$ unchanged for $j \neq i$) satisfies*
   $$\Phi(a^{(-i)}; v) - \Phi(a; v) \;=\; 10(r - 1) - \bigl(v_i(a_i) - |a_i|\bigr) \;>\; 0.$$
2. *Every maximizer $a \in \arg\max_{b \in A} \Phi(b; v)$ with $\mathrm{act}(a) = r \ge 2$ satisfies $v_i(a_i) - |a_i| \ge 10(r - 1) \ge 10$ (and hence $U_i(v_i) \ge 10$) for every active bidder $i$ of $a$.*
3. *Fix $i \in \{1, \dots, n\}$ and $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, set $k_{-i} := |\{j \neq i : U_j(v_j) \ge 10\}|$, and define the Region II VCG menu price $p_i^{\mathrm{II}}(v_{-i}; S) := H_i(v_{-i}) - \max_{b \in A : b_i = S}(\Phi(b; v) - v_i(S))$.*
   - *(a) If $k_{-i} = 1$ with unique $j_0 \neq i$ satisfying $U_{j_0}(v_{j_0}) \ge 10$, then $H_i(v_{-i}) = U_{j_0}(v_{j_0}) \ge 10$, and the maximizers of $\Phi(b; v_{-i})$ over $\{b \in A : b_i = \emptyset\}$ are precisely $\{e^{(j_0)}(T^*) : T^* \in \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)\}$.*
   - *(b) Whenever $k_{-i} \ge 1$ (in particular when $k_{-i} = 1$), $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$ for every nonempty bundle $S \subseteq M \setminus \{\emptyset\}$.*

*Proof.*
- **(1)** Since $a \in A$, replacing $a_i$ by $\emptyset$ preserves pairwise disjointness, so $a^{(-i)} \in A$. Because $a_i \neq \emptyset$, we have $\mathrm{act}(a^{(-i)}) = r - 1$. The pairwise penalty decreases by
  $$10\binom{r}{2} - 10\binom{r - 1}{2} = 5r(r - 1) - 5(r - 1)(r - 2) = 10(r - 1),$$
  while $\sum_{j=1}^n (v_j(a_j) - |a_j|)$ changes by $(v_i(\emptyset) - 0) - (v_i(a_i) - |a_i|) = -(v_i(a_i) - |a_i|)$. Thus
  $$\Phi(a^{(-i)}; v) - \Phi(a; v) = 10(r - 1) - \bigl(v_i(a_i) - |a_i|\bigr) > 0.$$
- **(2)** If $a \in \arg\max_{b \in A} \Phi(b; v)$ has $\mathrm{act}(a) = r \ge 2$ and $i$ is active in $a$, then $\Phi(a^{(-i)}; v) - \Phi(a; v) \le 0$. By Part (1), this forces $v_i(a_i) - |a_i| \ge 10(r - 1) \ge 10$. By definition of $U_i$, $U_i(v_i) = \max_{S \subseteq M}(v_i(S) - |S|) \ge v_i(a_i) - |a_i| \ge 10$.
- **(3a)** Suppose $k_{-i} = 1$ with unique $j_0 \neq i$ having $U_{j_0}(v_{j_0}) \ge 10$. Let $b \in A$ satisfy $b_i = \emptyset$.
  - If $\mathrm{act}(b) = r \ge 2$, then at least one active bidder $r' \neq j_0$ (also $r' \neq i$) is active in $b$. Since $r' \neq j_0$ and $k_{-i} = 1$, $v_{r'}(b_{r'}) - |b_{r'}| \le U_{r'}(v_{r'}) < 10 \le 10(r - 1)$. By Part (1), $b^{(-r')} \in A$ still has $b^{(-r')}_i = \emptyset$ and satisfies $\Phi(b^{(-r')}; v_{-i}) > \Phi(b; v_{-i})$. Thus no $b$ with $\mathrm{act}(b) \ge 2$ can maximize $\Phi(\cdot; v_{-i})$ over $\{b \in A : b_i = \emptyset\}$.
  - Among $b \in A$ with $b_i = \emptyset$ and $\mathrm{act}(b) \le 1$ (where the pairwise penalty is $0$): $e_0$ achieves $\Phi(e_0; v_{-i}) = 0 < 10$; every $e^{(r')}(T)$ ($r' \notin \{i, j_0\}, T \neq \emptyset$) achieves $v_{r'}(T) - |T| \le U_{r'}(v_{r'}) < 10$; and $e^{(j_0)}(T)$ ($T \neq \emptyset$) achieves $v_{j_0}(T) - |T| \le U_{j_0}(v_{j_0})$ with equality iff $T \in \arg\max_{T' \neq \emptyset}(v_{j_0}(T') - |T'|)$ (note $T = \emptyset$ gives $0 < 10 \le U_{j_0}(v_{j_0})$, so every maximizer of $v_{j_0}(T') - |T'|$ is nonempty).
  Hence $H_i(v_{-i}) = U_{j_0}(v_{j_0}) \ge 10$, and the maximizers on $\{b \in A : b_i = \emptyset\}$ are precisely $\{e^{(j_0)}(T^*) : T^* \in \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)\}$.
- **(3b)** Suppose $k_{-i} \ge 1$, fix $S \subseteq M \setminus \{\emptyset\}$, and let $b \in A$ be any allocation with $b_i = S$. Note that $\Phi(b; v) - v_i(S) = -|S| + \sum_{j \neq i}(v_j(b_j) - |b_j|) - 10\binom{\mathrm{act}(b)}{2}$ depends only on $(v_{-i}, b)$.
  - *Case $\mathrm{act}(b) = 1$, i.e. $b = e^{(i)}(S)$:* Here $\Phi(b; v) - v_i(S) = -|S|$. Since $k_{-i} \ge 1$, some $j_0 \neq i$ has $U_{j_0}(v_{j_0}) \ge 10$; choosing $T^* \neq \emptyset$ attaining $U_{j_0}(v_{j_0})$ gives $e^{(j_0)}(T^*) \in A$ with $e^{(j_0)}(T^*)_i = \emptyset$, so $H_i(v_{-i}) \ge \Phi(e^{(j_0)}(T^*); v_{-i}) = U_{j_0}(v_{j_0}) \ge 10$. Therefore
    $$H_i(v_{-i}) - \bigl(\Phi(b; v) - v_i(S)\bigr) \;\ge\; 10 - (-|S|) \;=\; |S| + 10.$$
  - *Case $\mathrm{act}(b) = s + 1 \ge 2$ (with $s := \mathrm{act}(b) - 1 \ge 1$ other active bidders):* Dropping bidder $i$ yields $b^{(-i)} \in A$ with $b^{(-i)}_i = \emptyset$ and $\mathrm{act}(b^{(-i)}) = s$. By definition of $H_i(v_{-i})$, $\Phi(b^{(-i)}; v_{-i}) \le H_i(v_{-i})$. Because $10\binom{s + 1}{2} - 10\binom{s}{2} = 10s$, we obtain
    $$\Phi(b; v) - v_i(S) \;=\; \Phi(b^{(-i)}; v_{-i}) - |S| - 10s \;\le\; H_i(v_{-i}) - |S| - 10,$$
    which rearranges to $H_i(v_{-i}) - (\Phi(b; v) - v_i(S)) \ge |S| + 10$.
  Taking the minimum over all $b \in A$ with $b_i = S$ (equivalently subtracting $\max_{b \in A : b_i = S}(\Phi(b; v) - v_i(S))$ from $H_i(v_{-i})$) establishes $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$. $\blacksquare$

---

## Question 3: Proof of Theorem 1, Parts 1, 2, 5, and 6 for Mechanism $\Delta_n$

### 3.1 Part 1 — Exact DSIC, IR, NPT, and Zero-Empty-Pay via the Taxation Principle

Fix bidder $i \in \{1, \dots, n\}$ and $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and define the $v_i$-independent menu price function:
$$p_i^\Delta(v_{-i}; S) := \begin{cases} 0 & \text{if } S = \emptyset, \\ |S| + g_i^{-1}\!\left(\max_{j \neq i} g_j(U_j(v_j))\right) & \text{if } S \neq \emptyset \text{ and } k_{-i} = 0, \\ p_i^{\mathrm{II}}(v_{-i}; S) & \text{if } S \neq \emptyset \text{ and } k_{-i} \ge 1. \end{cases}$$
First observe nonnegativity: $p_i^\Delta(v_{-i}; \emptyset) = 0$; when $S \neq \emptyset$ and $k_{-i} = 0$, $|S| \ge 1$ and $g_i^{-1}(\max_{j \neq i} g_j(U_j)) \ge 0$, so $p_i^\Delta(v_{-i}; S) \ge |S| > 0$; when $S \neq \emptyset$ and $k_{-i} \ge 1$, Lemma 1(3b) gives $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10 > 0$.

We verify for every $v_i \in V_{\mathrm{mon}}$ that (i) $p_i^\Delta(v_i, v_{-i}) = p_i^\Delta(v_{-i}; f_i^\Delta(v_i, v_{-i}))$, and (ii) $f_i^\Delta(v_i, v_{-i}) \in \arg\max_{S \subseteq M}(v_i(S) - p_i^\Delta(v_{-i}; S))$:

- **Case $k_{-i} = 0$:** Every $v_i \in V_{\mathrm{mon}}$ yields $k(v_i, v_{-i}) \le 1$ (Region I). Put $M_{-i} := \max_{j \neq i} g_j(U_j(v_j)) \in [0, 10)$ and $\tau_i := g_i^{-1}(M_{-i}) \in [0, 10)$. For any $S \neq \emptyset$,
  $$v_i(S) - p_i^\Delta(v_{-i}; S) = (v_i(S) - |S|) - \tau_i \le U_i(v_i) - \tau_i,$$
  with equality whenever $U_i(v_i) > 0$ and $S \in \arg\max_{T \neq \emptyset}(v_i(T) - |T|)$. Meanwhile $S = \emptyset$ yields utility $v_i(\emptyset) - 0 = 0$.
  - If $U_i(v_i) > \tau_i$, then $g_i(U_i(v_i)) > M_{-i} \ge 0$, so $\max_r U_r(v_r) > 0$ and $i$ strictly uniquely wins Region I with $S^* \in \arg\max_{T \neq \emptyset}(v_i(T) - |T|)$ at payment $p_i^\Delta(v) = |S^*| + \tau_i = p_i^\Delta(v_{-i}; S^*)$, attaining utility $U_i(v_i) - \tau_i > 0$, the unique maximum over the menu.
  - If $U_i(v_i) = \tau_i$, then every $S \subseteq M$ gives menu utility $\le 0$, attained by $\emptyset$ and (if $U_i(v_i) > 0$) by $S^*$. If $i$ wins via tie-breaking ($U_i > 0$), $i$ receives $(S^*, |S^*| + \tau_i)$ (utility $0$); otherwise $i$ receives $(\emptyset, 0)$ (utility $0$). In both subcases $p_i^\Delta(v) = p_i^\Delta(v_{-i}; f_i^\Delta(v))$ and utility $0$ maximizes the menu.
  - If $U_i(v_i) < \tau_i$, then $g_i(U_i(v_i)) < M_{-i}$, so $i$ cannot win in Region I and receives $(\emptyset, 0)$ (matching $p_i^\Delta(v_{-i}; \emptyset) = 0$), while every $S \neq \emptyset$ yields utility $\le U_i(v_i) - \tau_i < 0$.
- **Case $k_{-i} = 1$ (unique $j_0 \neq i$ with $U_{j_0}(v_{j_0}) \ge 10$):** By Lemma 1(3b), $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$ for all $S \neq \emptyset$ (and $p_i^{\mathrm{II}}(v_{-i}; \emptyset) = H_i(v_{-i}) - H_i(v_{-i}) = 0$).
  - If $U_i(v_i) < 10$: then $k(v_i, v_{-i}) = 1$ (Region I). Because $g_{j_0}(U_{j_0}(v_{j_0})) = U_{j_0}(v_{j_0}) \ge 10 > g_i(U_i(v_i))$, bidder $i$ strictly loses Region I and receives $(\emptyset, 0)$ (matching $p_i^\Delta(v_{-i}; \emptyset) = 0$). Meanwhile, for every $S \neq \emptyset$,
    $$v_i(S) - p_i^{\mathrm{II}}(v_{-i}; S) \;\le\; \bigl(v_i(S) - |S|\bigr) - 10 \;\le\; U_i(v_i) - 10 \;<\; 0 \;=\; v_i(\emptyset) - 0,$$
    so $(\emptyset, 0)$ is the strict menu maximizer.
  - If $U_i(v_i) \ge 10$: then $k(v_i, v_{-i}) = 2$ (Region II). Here $a = f^\Delta(v)$ maximizes $\Phi(b; v) = v_i(b_i) + (\Phi(b; v) - v_i(b_i))$ over $b \in A$. In particular, $a$ maximizes $\Phi(b; v) - v_i(a_i)$ over $\{b \in A : b_i = a_i\}$, so $p_i^\Delta(v) = H_i(v_{-i}) - (\Phi(a; v) - v_i(a_i)) = p_i^{\mathrm{II}}(v_{-i}; a_i)$ (which equals $0$ when $a_i = \emptyset$, matching $p_i^\Delta(v_{-i}; \emptyset) = 0$). Moreover, for every $S \subseteq M$,
    $$v_i(S) - p_i^\Delta(v_{-i}; S) \;=\; \max_{b \in A : b_i = S} \Phi(b; v) - H_i(v_{-i}) \;\le\; \Phi(a; v) - H_i(v_{-i}) \;=\; v_i(a_i) - p_i^\Delta(v).$$
- **Case $k_{-i} \ge 2$:** Every $v_i \in V_{\mathrm{mon}}$ yields $k(v_i, v_{-i}) \ge 2$ (Region II), and the exact same VCG derivation as in the $U_i \ge 10$ branch above shows $p_i^\Delta(v) = p_i^\Delta(v_{-i}; a_i)$ and $a_i \in \arg\max_{S \subseteq M}(v_i(S) - p_i^\Delta(v_{-i}; S))$.

By the Taxation Principle, for all $v_i, v'_i \in V_{\mathrm{mon}}$, setting $S' = f_i^\Delta(v'_i, v_{-i})$ yields
$$v_i(f_i^\Delta(v_i, v_{-i})) - p_i^\Delta(v_i, v_{-i}) \;\ge\; v_i(S') - p_i^\Delta(v_{-i}; S') \;=\; v_i(f_i^\Delta(v'_i, v_{-i})) - p_i^\Delta(v'_i, v_{-i})$$
(**exact DSIC**); taking $S = \emptyset$ gives $v_i(f_i^\Delta(v)) - p_i^\Delta(v) \ge v_i(\emptyset) - 0 = 0$ (**ex-post IR**); menu nonnegativity gives $p_i^\Delta(v) \ge 0$ (**NPT**); and $p_i^\Delta(v_{-i}; \emptyset) = 0$ gives **zero-empty-pay**. $\blacksquare$

### 3.2 Part 2 — Strongly Onto $A$ on $\mathrm{int}(V_{\mathrm{mon}})^n$

Fix any $a \in A$ with $r := \mathrm{act}(a)$. Recall that any additive valuation with strictly positive singleton values lies in $\mathrm{int}(V_{\mathrm{mon}})$, and stays inside $\mathrm{int}(V_{\mathrm{mon}})$ on any sup-norm ball of radius strictly smaller than half its minimum singleton value.

- **Case $r = 0$ ($a = e_0$):** Define the additive profile $v^{(0)} \in \mathrm{int}(V_{\mathrm{mon}})^n$ by $v_i^{(0)}(\{t\}) = \frac{1}{2}$ for all $i \in \{1, \dots, n\}$ and $t \in M$. For every $i$ and every $S \neq \emptyset$, $v_i^{(0)}(S) - |S| = -\frac{1}{2}|S| \le -\frac{1}{2} < 0$. On the open sup-norm ball $B_\infty(v^{(0)}, \frac{1}{4}) \subset \mathrm{int}(V_{\mathrm{mon}})^n$, every $S \neq \emptyset$ satisfies $v_i(S) - |S| < -\frac{1}{2} + \frac{1}{4} = -\frac{1}{4} < 0$, so $U_i(v_i) = 0$ for all $i$, $k(v) = 0$ (Region I), and $f^\Delta(v) = e_0$.
- **Case $r = 1$ ($a = e^{(i)}(a_i)$ with $a_i \neq \emptyset$):** Define the additive profile $v^{(0)} \in \mathrm{int}(V_{\mathrm{mon}})^n$ by
  $$v_i^{(0)}(\{t\}) = \begin{cases} 5 & t \in a_i, \\ \tfrac{1}{2} & t \notin a_i, \end{cases} \qquad v_{r'}^{(0)}(\{t\}) = \tfrac{1}{2} \quad (\forall r' \neq i,\; \forall t \in M).$$
  Then $v_i^{(0)}(S) - |S| = 4|S \cap a_i| - \frac{1}{2}|S \setminus a_i|$ is strictly uniquely maximized at $S = a_i$ (any $S \neq a_i$ loses at least $\frac{1}{2}$), giving $U_i(v_i^{(0)}) = 4|a_i| \ge 4 > 0$. Crucially, because $4 \nmid 10$, we have $|4|a_i| - 10| \ge 2 > 0$, strictly avoiding the threshold $U_i = 10$! For every $r' \neq i$ and $S \neq \emptyset$, $v_{r'}^{(0)}(S) - |S| = -\frac{1}{2}|S| \le -\frac{1}{2}$, so $U_{r'}(v_{r'}^{(0)}) = 0$. On a sufficiently small sup-norm open ball around $v^{(0)}$ (e.g., radius $< \frac{1}{4}$), $v \in \mathrm{int}(V_{\mathrm{mon}})^n$, $U_{r'}(v_{r'}) = 0$ for all $r' \neq i$ (hence $k(v) \le 1$, Region I, with $U_i(v_i)$ bounded away from $10$), $g_i(U_i(v_i)) > 0 = g_{r'}(0)$ so $i$ strictly uniquely wins Region I, and $a_i$ strictly uniquely maximizes $v_i(S) - |S|$. Thus $f^\Delta \equiv e^{(i)}(a_i)$ on this open ball.
- **Case $r \ge 2$:** Define the additive profile $v^{(0)} \in \mathrm{int}(V_{\mathrm{mon}})^n$ by:
  - for each active bidder $i$ ($a_i \neq \emptyset$): $v_i^{(0)}(\{t\}) = 100n$ for $t \in a_i$ and $\frac{1}{4}$ for $t \notin a_i$;
  - for each inactive bidder $i$ ($a_i = \emptyset$): $v_i^{(0)}(\{t\}) = \frac{1}{4}$ for all $t \in M$.
  Then $U_i(v_i^{(0)}) = (100n - 1)|a_i| \ge 99n > 10$ for all $r \ge 2$ active bidders and $U_i(v_i^{(0)}) = 0$ for inactive bidders, so $k(v^{(0)}) = r \ge 2$ (Region II). Compare $\Phi(a; v^{(0)})$ against any $b \in A \setminus \{a\}$ with $r' := \mathrm{act}(b)$:
  - Let $d := \sum_{i : a_i \neq \emptyset} |a_i \setminus b_i|$ be the number of active items of $a$ displaced in $b$. If $d \ge 1$, each displaced item loses at least $100n - 1$ in $\sum_j(v_j^{(0)}(b_j) - |b_j|)$ (losing $100n - 1$ if unallocated in $b$, or $(100n - 1) - (\frac{1}{4} - 1) = 100n - \frac{1}{4}$ if reassigned to another bidder $j \neq i$). Meanwhile, every bidder active in $a$ and inactive in $b$ loses at least $1$ item, so $d \ge \max(1, r - r')$, and the pairwise-penalty saving is at most
    $$10\binom{r}{2} - 10\binom{r'}{2} = 5(r - r')(r + r' - 1) \le 10 \max(0, r - r')(r - 1) \le 10d(n - 1) < 10nd.$$
    Any item unallocated in $a$ that is allocated in $b$ only further reduces $\Phi$ by $\frac{3}{4}$. Hence $\Phi(a; v^{(0)}) - \Phi(b; v^{(0)}) \ge d(100n - 1) - 10d(n - 1) = d(90n + 9) > 0$.
  - If $d = 0$, then $a_i \subseteq b_i$ for all $i$, so $r' \ge r$ (penalty cannot decrease) and since $b \neq a$, at least one item unallocated in $a$ is allocated in $b$, contributing $\frac{1}{4} - 1 = -\frac{3}{4}$ to $\Phi(b; v^{(0)})$. Hence $\Phi(a; v^{(0)}) - \Phi(b; v^{(0)}) \ge \frac{3}{4} > 0$.
  Since $A$ is finite and $\Phi(b; v)$ is continuous in $v$, there is a sup-norm open ball around $v^{(0)}$ contained in $\mathrm{int}(V_{\mathrm{mon}})^n$ on which $k(v) = r \ge 2$ and $\Phi(a; v) > \Phi(b; v)$ for all $b \neq a$, so $f^\Delta \equiv a$ on that open ball. $\blacksquare$

### 3.3 Part 5 — Full Player Decisiveness

Fix bidder $i \in \{1, \dots, n\}$, $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and a target bundle $S \subseteq M$.

- **If $S = \emptyset$:** Set $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ additive with $v_i(\{t\}) = \frac{1}{2}$ for all $t \in M$. For every $T \neq \emptyset$, $v_i(T) - |T| = -\frac{1}{2}|T| < 0$, so $U_i(v_i) = 0$. By Part 1, $p_i^\Delta(v_{-i}; T) \ge |T|$ for all $T \neq \emptyset$, giving $v_i(T) - p_i^\Delta(v_{-i}; T) \le -\frac{1}{2}|T| < 0 = v_i(\emptyset) - p_i^\Delta(v_{-i}; \emptyset)$. Thus $\emptyset$ is the strict menu maximizer, forcing $f_i^\Delta(v_i, v_{-i}) = \emptyset$.
- **If $S \neq \emptyset$:** Set $K := 10n + m + 10 + \sum_{r \neq i} v_r(M)$ and define additive $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ by $v_i(\{t\}) = K$ for $t \in S$ and $\frac{1}{4}$ for $t \notin S$. Then $v_i(T) - |T| = (K - 1)|T \cap S| - \frac{3}{4}|T \setminus S|$ is uniquely maximized at $T = S$, with $U_i(v_i) = (K - 1)|S| \ge K - 1 > 10$.
  - If $k_{-i} = 0$, then $k(v_i, v_{-i}) = 1$ (Region I) and $g_i(U_i(v_i)) = U_i(v_i) > 10 > g_j(U_j(v_j))$ for all $j \neq i$, so $i$ strictly uniquely wins $S$: $f_i^\Delta(v_i, v_{-i}) = S$.
  - If $k_{-i} \ge 1$, then $k(v_i, v_{-i}) \ge 2$ (Region II). Let $b \in A$ be any allocation with $b_i \neq S$:
    - If $b_i \setminus S \neq \emptyset$, dropping all items in $b_i \setminus S$ from $b_i$ (leaving them unallocated) increases $v_i(b_i) - |b_i|$ by $\frac{3}{4}|b_i \setminus S| > 0$ and never increases $\mathrm{act}$, strictly increasing $\Phi$.
    - If $S \setminus b_i \neq \emptyset$, pick $t \in S \setminus b_i$ and move $t$ to bidder $i$ (removing $t$ from whichever $r \neq i$ held it, if any). Bidder $i$'s net term increases by $K - 1$; the losing bidder $r$ (if any) loses at most $v_r(M) - 1 < \sum_{r' \neq i} v_{r'}(M)$; and $\mathrm{act}$ increases by at most $1$ (to at most $n$), increasing the pairwise penalty by at most $10(n - 1) < 10n$. Thus $\Phi$ strictly increases by at least
      $$(K - 1) - \sum_{r' \neq i} v_{r'}(M) - 10n \;=\; m + 9 \;>\; 0.$$
    Hence every maximizer of $\Phi(\cdot; (v_i, v_{-i}))$ satisfies $b_i = S$, so $f_i^\Delta(v_i, v_{-i}) = S$. $\blacksquare$

### 3.4 Part 6 — Global Continuity of Menu Prices Across $\max_{j \neq i} U_j(v_j) = 10$

Fix bidder $i \in \{1, \dots, n\}$ and $S \subseteq M$. If $S = \emptyset$, $p_i^\Delta(v_{-i}; \emptyset) \equiv 0$, which is trivially continuous.

Assume $S \neq \emptyset$. Because $U_j(v_j) = \max_{T \subseteq M}(v_j(T) - |T|)$ is continuous on $V_{\mathrm{mon}}$, the function $M_{-i}^{\mathrm{raw}}(v_{-i}) := \max_{j \neq i} U_j(v_j)$ is continuous on $V_{\mathrm{mon}}^{n-1}$. The two regimes are $\{k_{-i} = 0\} = \{M_{-i}^{\mathrm{raw}} < 10\}$ (open) and $\{k_{-i} \ge 1\} = \{M_{-i}^{\mathrm{raw}} \ge 10\}$ (closed), meeting along the boundary $\{M_{-i}^{\mathrm{raw}} = 10\}$.

- On the open set $\{k_{-i} = 0\}$, $p_i^\Delta(v_{-i}; S) = |S| + g_i^{-1}(\max_{j \neq i} g_j(U_j(v_j)))$ is a composition of continuous (in fact Lipschitz) functions, hence continuous.
- On $\{k_{-i} \ge 1\}$, $p_i^{\mathrm{II}}(v_{-i}; S) = H_i(v_{-i}) - \max_{b \in A : b_i = S}(\Phi(b; v) - v_i(S))$ is the difference of two finite maxima of affine functions of $v_{-i}$, hence continuous on $\{k_{-i} \ge 1\}$ (and therefore at every interior point $\{M_{-i}^{\mathrm{raw}} > 10\}$).
- Now consider any boundary point $v_{-i}^* \in V_{\mathrm{mon}}^{n-1}$ with $M_{-i}^{\mathrm{raw}}(v_{-i}^*) = 10$:
  1. *Approaching from $\{k_{-i} = 0\}$:* For any sequence $v_{-i}^{(t)} \to v_{-i}^*$ with $M_{-i}^{\mathrm{raw}}(v_{-i}^{(t)}) < 10$, we have $\max_{j \neq i} U_j(v_j^{(t)}) \to 10^-$. Since each $g_j$ is continuous and strictly increasing with $g_j(10) = 10$, we have $\max_{j \neq i} g_j(U_j(v_j^{(t)})) \to 10$. By continuity of $g_i^{-1}$ and $g_i^{-1}(10) = 10$,
     $$p_i^\Delta(v_{-i}^{(t)}; S) = |S| + g_i^{-1}\!\left(\max_{j \neq i} g_j(U_j(v_j^{(t)}))\right) \;\longrightarrow\; |S| + 10.$$
  2. *Approaching from $\{k_{-i} \ge 1\}$ (and value at $v_{-i}^*$ itself):* For any $v_{-i}^{(t)} \in \{k_{-i} \ge 1\}$ converging to $v_{-i}^*$, write $M_t := M_{-i}^{\mathrm{raw}}(v_{-i}^{(t)}) = 10 + \varepsilon_t$, where $\varepsilon_t \ge 0$ and $\varepsilon_t \to 0^+$.
     - *Lower bound:* By Lemma 1(3b), $p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \ge |S| + 10$ holds **identically** on $\{k_{-i} \ge 1\}$.
     - *Upper bound:* Consider any $b \in A$ with $b_i = \emptyset$, and set $r := \mathrm{act}(b) \in \{0, 1, \dots, n - 1\}$.
       - If $r = 0$ ($b = e_0$), $\Phi(b; v_{-i}^{(t)}) = 0 \le 10 + (n - 1)\varepsilon_t$.
       - If $r = 1$ ($b = e^{(j)}(T)$ for $j \neq i$), $\Phi(b; v_{-i}^{(t)}) = v_j^{(t)}(T) - |T| \le U_j(v_j^{(t)}) \le 10 + \varepsilon_t \le 10 + (n - 1)\varepsilon_t$ (since $n \ge 2$).
       - If $2 \le r \le n - 1$, each active bidder $j$ satisfies $v_j^{(t)}(b_j) - |b_j| \le U_j(v_j^{(t)}) \le 10 + \varepsilon_t$, so
         $$\Phi(b; v_{-i}^{(t)}) \;\le\; r(10 + \varepsilon_t) - 10\binom{r}{2} \;=\; 15r - 5r^2 + r\varepsilon_t \;=\; 10 - 5(r - 1)(r - 2) + r\varepsilon_t \;\le\; 10 + (n - 1)\varepsilon_t,$$
         because $2 \le r \le n - 1 \implies (r - 1)(r - 2) \ge 0$ and $r\varepsilon_t \le (n - 1)\varepsilon_t$.
       Taking the maximum over $\{b \in A : b_i = \emptyset\}$ gives $H_i(v_{-i}^{(t)}) \le 10 + (n - 1)\varepsilon_t$. Meanwhile, $e^{(i)}(S) \in A$ satisfies $e^{(i)}(S)_i = S$, so
       $$\max_{b \in A : b_i = S} \bigl(\Phi(b; v) - v_i(S)\bigr) \;\ge\; \Phi(e^{(i)}(S); v) - v_i(S) \;=\; -|S|.$$
       Subtracting yields $p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \le (10 + (n - 1)\varepsilon_t) - (-|S|) = |S| + 10 + (n - 1)\varepsilon_t$.
     - *Two-sided squeeze:* Combining both bounds gives
       $$|S| + 10 \;\le\; p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \;\le\; |S| + 10 + (n - 1)\varepsilon_t \;\xrightarrow{\varepsilon_t \to 0^+}\; |S| + 10.$$
     In particular, setting $\varepsilon_t = 0$ shows $p_i^\Delta(v_{-i}^*; S) = |S| + 10$, matching both one-sided limits. Hence $v_{-i} \mapsto p_i^\Delta(v_{-i}; S)$ is globally continuous on $V_{\mathrm{mon}}^{n-1}$. $\blacksquare$

---

## Question 4: Proof of Theorem 1, Parts 3, 4, and 7 for Mechanism $\Delta_n$

### 4.1 Part 3 — Exact Allocation Non-Bossiness (ANB)

Fix $i \in \{1, \dots, n\}$, $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and $v_i, v'_i \in V_{\mathrm{mon}}$ such that $f_i^\Delta(v_i, v_{-i}) = f_i^\Delta(v'_i, v_{-i}) = S$. We show $f^\Delta(v_i, v_{-i}) = f^\Delta(v'_i, v_{-i})$ by cases on $k_{-i}$:

- **Case $k_{-i} = 0$:** Both $(v_i, v_{-i})$ and $(v'_i, v_{-i})$ lie in Region I.
  - If $S \neq \emptyset$, then $i$ is the unique active bidder in Region I under both profiles, so $f^\Delta(v_i, v_{-i}) = e^{(i)}(S) = f^\Delta(v'_i, v_{-i})$.
  - If $S = \emptyset$, then $i$ does not win in either profile. If $\max_{j \neq i} U_j(v_j) = 0$, then necessarily $U_i(v_i) = U_i(v'_i) = 0$ (otherwise $i$ would strictly win), so both profiles yield $e_0$. If $\max_{j \neq i} U_j(v_j) > 0$, then in both profiles the Region I winner must be $j^* := \max\arg\max_{j \neq i} g_j(U_j(v_j))$ with $\prec$-first optimal bundle $S^*_{j^*} := \min_\prec \arg\max_{T \subseteq M}(v_{j^*}(T) - |T|)$, determined solely by $v_{-i}$; hence $f^\Delta(v_i, v_{-i}) = e^{(j^*)}(S^*_{j^*}) = f^\Delta(v'_i, v_{-i})$.
- **Case $k_{-i} = 1$ (unique $j_0 \neq i$ with $U_{j_0}(v_{j_0}) \ge 10$):**
  - *Subcase $S = \emptyset$:* Let $S^*_{j_0} := \min_\prec \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)$.
    - Whenever $U_i < 10$ (Region I), $g_{j_0}(U_{j_0}) = U_{j_0} \ge 10 > g_r(U_r)$ for all $r \neq j_0$, so $j_0$ strictly uniquely wins Region I and $f^\Delta = e^{(j_0)}(S^*_{j_0})$.
    - Whenever $U_i \ge 10$ (Region II), because $f_i^\Delta = \emptyset$, the outcome $f^\Delta$ is the $\prec$-first maximizer of $\Phi(b; v_{-i})$ over $\{b \in A : b_i = \emptyset\}$. By **Lemma 1(3a)**, the set of maximizers is precisely $\{e^{(j_0)}(T^*) : T^* \in \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)\}$. Because $\prec$ orders $e^{(j_0)}(T_1) \prec e^{(j_0)}(T_2) \iff T_1 \prec T_2$, the $\prec$-first maximizer is again $e^{(j_0)}(S^*_{j_0})$.
    Hence regardless of whether $(v_i, v_{-i})$ and $(v'_i, v_{-i})$ fall in the same region or on opposite sides of $U_i = 10$, both yield $e^{(j_0)}(S^*_{j_0})$.
  - *Subcase $S \neq \emptyset$:* Neither profile can lie in Region I (since $k_{-i} = 1$ and $U_i < 10$ always gives $f_i^\Delta = \emptyset$ in Region I). Thus both profiles lie in Region II. For any $b \in A$ with $b_i = S$,
    $$\Phi(b; v) \;=\; \bigl(v_i(S) - |S|\bigr) + \Psi_S(b_{-i}; v_{-i}), \qquad \Psi_S(b_{-i}; v_{-i}) := \sum_{j \neq i}\bigl(v_j(b_j) - |b_j|\bigr) - 10\binom{1 + \mathrm{act}(b_{-i})}{2},$$
    where $v_i(S) - |S|$ is constant over $\{b \in A : b_i = S\}$ and both $\Psi_S$ and feasibility of $b_{-i}$ depend only on $(S, v_{-i})$. By **coordinate separability of $\prec$** (fixing $a_i = b_i = S$, $a \prec b$ depends only on $(a_{-i}, b_{-i})$), the $\prec$-first maximizer $b_{-i}$ depends solely on $(S, v_{-i})$, so $f^\Delta(v_i, v_{-i}) = f^\Delta(v'_i, v_{-i})$.
- **Case $k_{-i} \ge 2$:** Both profiles lie in Region II. Additive separability $\Phi(b; v) = (v_i(S) - |S|) + \Psi_S(b_{-i}; v_{-i})$ (with $\mathbf{1}[S \neq \emptyset] + \mathrm{act}(b_{-i})$ inside the binomial) together with coordinate separability of $\prec$ immediately gives $f^\Delta(v_i, v_{-i}) = f^\Delta(v'_i, v_{-i})$. $\blacksquare$

### 4.2 Part 4 — Exact Monotone Weak-IIA

Suppose for contradiction that $a \neq b \in A$ and $v, v' \in V_{\mathrm{mon}}^n$ satisfy $f^\Delta(v) = a$, $f^\Delta(v') = b$, and
$$v'_i(a_i) - v'_i(b_i) \;\ge\; v_i(a_i) - v_i(b_i) \qquad \forall i \in \{1, \dots, n\}. \tag{$\star$}$$
We check all four region combinations:

1. **Both $v$ and $v'$ in Region II ($k(v), k(v') \ge 2$):**
   Summing $(\star)$ over $i = 1, \dots, n$ and adding the valuation-independent constant $\sum_{i=1}^n (|b_i| - |a_i|) - 10\binom{\mathrm{act}(a)}{2} + 10\binom{\mathrm{act}(b)}{2}$ to both sides yields
   $$\Phi(a; v') - \Phi(b; v') \;\ge\; \Phi(a; v) - \Phi(b; v).$$
   Optimality of $a$ at $v$ gives RHS $\ge 0$; optimality of $b$ at $v'$ gives LHS $\le 0$. Thus $\Phi(a; v) = \Phi(b; v)$ and $\Phi(a; v') = \Phi(b; v')$. By $\prec$-first tie-breaking in Region II, $f^\Delta(v) = a \implies a \prec b$ and $f^\Delta(v') = b \implies b \prec a$, contradicting asymmetry of $\prec$.

2. **Both $v$ and $v'$ in Region I ($k(v), k(v') \le 1$, so $\mathrm{act}(a), \mathrm{act}(b) \le 1$):**
   - *If $a = e_0, b = e^{(j)}(T)$ ($T \neq \emptyset$):* $(\star)$ at $j$ gives $0 - v'_j(T) \ge 0 - v_j(T) \implies v'_j(T) \le v_j(T)$. Since $f^\Delta(v) = e_0$, $U_j(v_j) = 0 \implies v_j(T) \le |T|$, so $v'_j(T) - |T| \le 0$, contradicting $U_j(v'_j) = v'_j(T) - |T| > 0$.
   - *If $a = e^{(i)}(S), b = e_0$ ($S \neq \emptyset$):* $(\star)$ at $i$ gives $v'_i(S) \ge v_i(S) > |S|$, so $U_i(v'_i) > 0$, contradicting $f^\Delta(v') = e_0$.
   - *If $a = e^{(i)}(S), b = e^{(i)}(T)$ ($S \neq T$):* $(\star)$ at $i$ gives $(v'_i(S) - |S|) - (v'_i(T) - |T|) \ge (v_i(S) - |S|) - (v_i(T) - |T|)$. Optimality of $S$ at $v_i$ ($\ge 0$) and $T$ at $v'_i$ ($\le 0$) forces ties at both profiles, giving $S \prec T$ and $T \prec S$, contradiction.
   - *If $a = e^{(i)}(S), b = e^{(j)}(T)$ ($i \neq j$):* Since $a_j = b_i = \emptyset$, $(\star)$ at $i$ gives $U_i(v'_i) \ge v'_i(S) - |S| \ge v_i(S) - |S| = U_i(v_i)$, and $(\star)$ at $j$ gives $U_j(v_j) \ge v_j(T) - |T| \ge v'_j(T) - |T| = U_j(v'_j)$. By strict monotonicity of $g_i, g_j$ and $i$ winning at $v$:
     $$g_i(U_i(v'_i)) \;\ge\; g_i(U_i(v_i)) \;\ge\; g_j(U_j(v_j)) \;\ge\; g_j(U_j(v'_j)),$$
     with strict middle inequality if $i < j$ (largest-index tie-breaker). Conversely, $j$ winning at $v'$ requires $g_j(U_j(v'_j)) \ge g_i(U_i(v'_i))$, strict if $j < i$. Since $i \neq j$, one inequality is strict, contradiction.

3. **$v$ in Region II ($k(v) \ge 2$), $v'$ in Region I ($k(v') \le 1$, so $\mathrm{act}(b) \le 1$):**
   - *Subcase $\mathrm{act}(a) \le 1$:* Because $k(v) \ge 2$, $\max_c \Phi(c; v) \ge 10 > 0 = \Phi(e_0; v)$, so $a = e^{(i)}(S)$ ($S \neq \emptyset$) with $v_i(S) - |S| = U_i(v_i) \ge 10$ (and $S$ is $\prec$-first optimal for $v_i$). The cases $b = e_0$ and $b = e^{(i)}(T)$ fail identically to Case 2 above. Suppose $b = e^{(j)}(T)$ with $j \neq i$ and $T \neq \emptyset$. Then $(\star)$ gives $U_i(v'_i) \ge U_i(v_i) \ge 10$ and $U_j(v_j) \ge U_j(v'_j)$.
     In Region II at $v$, optimality of $e^{(i)}(S)$ over $e^{(j)}(T^*_j)$ (where $T^*_j$ attains $U_j(v_j)$ when $U_j(v_j) > 0$; if $U_j(v_j) = 0$ then $U_i(v_i) \ge 10 > 0$ strictly) yields $U_i(v_i) \ge U_j(v_j)$. **Tie-breaking alignment:** because $\emptyset$ is strictly smallest in the bitmask order, whenever $i < j$ and $S, T^*_j \neq \emptyset$, the first differing coordinate between $e^{(j)}(T^*_j)$ and $e^{(i)}(S)$ is index $i$, where $e^{(j)}(T^*_j)_i = \emptyset \prec S = e^{(i)}(S)_i$, so $e^{(j)}(T^*_j) \prec e^{(i)}(S)$. Consequently, $\prec$-first selection in Region II cannot pick $e^{(i)}(S)$ in a tie against $e^{(j)}(T^*_j)$ when $i < j$, forcing **$U_i(v_i) > U_j(v_j)$ strictly whenever $i < j$**—matching Region I's largest-index tie-breaker identically!
     Now, since $U_i(v'_i) \ge U_i(v_i) \ge 10$, $g_i(U_i(v'_i)) = U_i(v'_i) \ge U_i(v_i)$. For any $t \ge 0$, $g_j(t) = t$ if $t \ge 10$ and $g_j(t) < 10 \le U_i(v_i)$ if $t < 10$; therefore $U_i(v_i) \ge g_j(U_j(v_j))$, **strictly** whenever $U_i(v_i) > U_j(v_j)$. By monotonicity of $g_j$,
     $$g_i(U_i(v'_i)) \;\ge\; U_i(v_i) \;\ge\; g_j(U_j(v_j)) \;\ge\; g_j(U_j(v'_j)),$$
     strict if $i < j$. Yet $f^\Delta(v') = e^{(j)}(T)$ in Region I requires $g_j(U_j(v'_j)) \ge g_i(U_i(v'_i))$, strict if $j < i$, contradiction.
   - *Subcase $\mathrm{act}(a) = r \ge 2$:* By Lemma 1(2), every active bidder $i$ of $a$ satisfies $v_i(a_i) - |a_i| \ge 10$. Whenever an active bidder $i$ of $a$ has $b_i = \emptyset$, $(\star)$ gives $v'_i(a_i) \ge v_i(a_i)$, hence $U_i(v'_i) \ge v'_i(a_i) - |a_i| \ge 10$.
     - If $b = e_0$, or $b = e^{(j)}(T)$ with $a_j = \emptyset$, or $r \ge 3$, then at least two active bidders of $a$ have $b_i = \emptyset$, forcing $k(v') \ge 2$ and contradicting $v'$ in Region I.
     - If $r = 2$ and $b = e^{(j)}(T)$ with $a_j \neq \emptyset$, then the other active bidder $i \neq j$ of $a$ has $b_i = \emptyset$, so $U_i(v'_i) \ge 10$. Because $k(v') \le 1$, bidder $j$ must have $U_j(v'_j) < 10$, whence $g_i(U_i(v'_i)) = U_i(v'_i) \ge 10 > g_j(U_j(v'_j))$, contradicting $f^\Delta(v') = e^{(j)}(T)$ in Region I.

4. **$v$ in Region I ($k(v) \le 1$, so $\mathrm{act}(a) \le 1$), $v'$ in Region II ($k(v') \ge 2$):**
   Symmetric to Case 3:
   - *Subcase $\mathrm{act}(b) \le 1$:* Since $k(v') \ge 2$, $b = e^{(j)}(T)$ with $U_j(v'_j) \ge 10$. Cases $a = e_0$ and $a = e^{(j)}(S)$ fail as above. If $a = e^{(i)}(S)$ ($i \neq j$), $(\star)$ gives $U_j(v_j) \ge U_j(v'_j) \ge 10$ and $U_i(v'_i) \ge U_i(v_i)$. In Region II at $v'$, $e^{(j)}(T)$ beating $e^{(i)}(S^*_i)$ gives $U_j(v'_j) \ge U_i(v'_i)$, **strict** if $j < i$ (since $e^{(i)}(S^*_i) \prec e^{(j)}(T)$ when $j < i$). Thus $g_j(U_j(v_j)) = U_j(v_j) \ge U_j(v'_j) \ge g_i(U_i(v'_i)) \ge g_i(U_i(v_i))$, strict if $j < i$, contradicting $f^\Delta(v) = e^{(i)}(S)$ in Region I ($g_i(U_i(v_i)) \ge g_j(U_j(v_j))$, strict if $i < j$).
   - *Subcase $\mathrm{act}(b) = r \ge 2$:* By Lemma 1(2) on $b$ at $v'$, every active bidder $j$ of $b$ satisfies $v'_j(b_j) - |b_j| \ge 10$. Whenever $a_j = \emptyset$, $(\star)$ yields $-v'_j(b_j) \ge -v_j(b_j) \implies v_j(b_j) \ge v'_j(b_j) \implies U_j(v_j) \ge 10$. If $a = e_0$, or $a = e^{(i)}(S)$ with $b_i = \emptyset$, or $r \ge 3$, then $k(v) \ge 2$ (contradiction). If $r = 2$ and $a = e^{(i)}(S)$ with $b_i \neq \emptyset$, the other active bidder $j \neq i$ has $U_j(v_j) \ge 10$, forcing $U_i(v_i) < 10$ (as $k(v) \le 1$), whence $g_j(U_j(v_j)) \ge 10 > g_i(U_i(v_i))$, contradicting $f^\Delta(v) = e^{(i)}(S)$. $\blacksquare$

### 4.3 Part 7 — Not a Global Affine Maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$ (4-Point Rational Farkas Certificate)

Suppose for contradiction that there exist $w = (w_1, \dots, w_n) \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ and $(c_a)_{a \in A} \in \mathbb{R}^A$ such that for all $v \in \mathrm{int}(V_{\mathrm{mon}})^n$,
$$f^\Delta(v) \;\in\; \arg\max_{a \in A} \left( \sum_{r=1}^n w_r v_r(a_r) + c_a \right).$$
Fix any $j \in \{2, \dots, n\}$ and consider the two allocations $e_1 := e^{(1)}(\{1\})$ and $e_j := e^{(j)}(\{1\})$. For any $(x, y) \in (0, 10)^2$, define the strictly monotone additive profile $v^{(j)}(x, y) \in \mathrm{int}(V_{\mathrm{mon}})^n$ by
$$v_1(\{1\}) = 1 + x, \qquad v_j(\{1\}) = 1 + y, \qquad \text{all other singleton values } = \tfrac{1}{4}.$$
Because every singleton value is strictly positive, $v^{(j)}(x, y) \in \mathrm{int}(V_{\mathrm{mon}})^n$. Its standalone surpluses are $U_1 = x \in (0, 10)$ (uniquely at $\{1\}$), $U_j = y \in (0, 10)$ (uniquely at $\{1\}$), and $U_r = 0$ for all $r \notin \{1, j\}$. Thus $k(v^{(j)}(x, y)) = 0$ (Region I) with $g_1(U_1) = x$, $g_j(U_j) = \phi_{\mathrm{PL}}(y)$, and $g_r(0) = 0$ ($r \notin \{1, j\}$). Since $1 < j$, Region I yields
$$f^\Delta\bigl(v^{(j)}(x, y)\bigr) \;=\; \begin{cases} e_1 & \text{if } x > \phi_{\mathrm{PL}}(y), \\ e_j & \text{if } x \le \phi_{\mathrm{PL}}(y). \end{cases}$$

Evaluate at the four rational pairs $(x, y) \in \left\{\bigl(\frac{11}{10}, 2\bigr),\; \bigl(\frac{9}{10}, 2\bigr),\; \bigl(\frac{21}{10}, 4\bigr),\; \bigl(\frac{59}{10}, 7\bigr)\right\} \subset (0, 10)^2$. Recall $\phi_{\mathrm{PL}}(2) = 1$, $\phi_{\mathrm{PL}}(4) = 2$, and $\phi_{\mathrm{PL}}(7) = 2 + \frac{4}{3}(7 - 4) = 6$:

1. At $(\frac{11}{10}, 2)$: $\frac{11}{10} > 1 = \phi_{\mathrm{PL}}(2) \implies f^\Delta = e_1$. Here $v_1(\{1\}) = \frac{21}{10}, v_j(\{1\}) = 3$. Weak optimality of $e_1$ over $e_j$ gives:
   $$\tfrac{21}{10} w_1 - 3 w_j + (c_{e_1} - c_{e_j}) \;\ge\; 0. \tag{1}$$
2. At $(\frac{9}{10}, 2)$: $\frac{9}{10} < 1 = \phi_{\mathrm{PL}}(2) \implies f^\Delta = e_j$. Here $v_1(\{1\}) = \frac{19}{10}, v_j(\{1\}) = 3$. Weak optimality of $e_j$ over $e_1$ gives:
   $$3 w_j - \tfrac{19}{10} w_1 - (c_{e_1} - c_{e_j}) \;\ge\; 0. \tag{2}$$
3. At $(\frac{21}{10}, 4)$: $\frac{21}{10} > 2 = \phi_{\mathrm{PL}}(4) \implies f^\Delta = e_1$. Here $v_1(\{1\}) = \frac{31}{10}, v_j(\{1\}) = 5$. Weak optimality of $e_1$ over $e_j$ gives:
   $$\tfrac{31}{10} w_1 - 5 w_j + (c_{e_1} - c_{e_j}) \;\ge\; 0. \tag{3}$$
4. At $(\frac{59}{10}, 7)$: $\frac{59}{10} < 6 = \phi_{\mathrm{PL}}(7) \implies f^\Delta = e_j$. Here $v_1(\{1\}) = \frac{69}{10}, v_j(\{1\}) = 8$. Weak optimality of $e_j$ over $e_1$ gives:
   $$8 w_j - \tfrac{69}{10} w_1 - (c_{e_1} - c_{e_j}) \;\ge\; 0. \tag{4}$$

Eliminating $(c_{e_1} - c_{e_j})$ via nonnegative linear combinations:
- Adding (1) + (4): $-\frac{48}{10} w_1 + 5 w_j \ge 0$; multiplying by $5$ gives
  $$25 w_j - 24 w_1 \;\ge\; 0. \tag{A}$$
- Adding (2) + (3): $\frac{12}{10} w_1 - 2 w_j \ge 0$; multiplying by $5$ gives
  $$6 w_1 - 10 w_j \;\ge\; 0. \tag{B}$$

Taking positive combinations of (A) and (B) isolates each weight:
$$2\text{(A)} + 5\text{(B)} = 2(25 w_j - 24 w_1) + 5(6 w_1 - 10 w_j) = -18 w_1 \;\ge\; 0,$$
$$\text{(A)} + 4\text{(B)} = (25 w_j - 24 w_1) + 4(6 w_1 - 10 w_j) = -15 w_j \;\ge\; 0.$$
Since $w_1 \ge 0$ and $w_j \ge 0$, this forces $w_1 = w_j = 0$. Note that every step used only weak inequalities ($\ge 0$), so the proof holds under arbitrary tie-breaking.

Repeating this construction over all $j \in \{2, \dots, n\}$ uses $4(n - 1)$ profiles in $\mathrm{int}(V_{\mathrm{mon}})^n$ in total and forces $w_1 = w_2 = \dots = w_n = 0$, contradicting $w \neq 0$. Thus $f^\Delta$ is not a global affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$. $\blacksquare$

---

## Question 5: Complete-Allocation Companion — Mechanism $\Gamma_n$ and Lemma 2

### 5.1 Definition 2 (Mechanism $\Gamma_n$ on $A_{\mathrm{full}}$, $n \ge 2, m \ge 2$)

On complete allocations $A_{\mathrm{full}}$ (no unallocated items), define the high-value count and pairwise-penalized objective:
$$k_{\mathrm{full}}(v) := \bigl|\{ i \in \{1, \dots, n\} : v_i(M) \ge 10 \}\bigr|, \qquad \Phi_{\mathrm{full}}(a; v) := \sum_{i=1}^n v_i(a_i) - 10\binom{\mathrm{act}(a)}{2}.$$

**Definition 2 (Mechanism $\Gamma_n = (f^\Gamma, p_1^\Gamma, \dots, p_n^\Gamma)$ on $A_{\mathrm{full}}$).**
- **Region I ($k_{\mathrm{full}}(v) \le 1$):** Allocate the grand bundle $M$ to $i^* := \max \arg\max_{1 \le i \le n} g_i(v_i(M))$ (largest-index tie-breaker), i.e., $f^\Gamma(v) := e^{(i^*)}(M) \in A_{\mathrm{full}}$, with payments
  $$p_{i^*}^\Gamma(v) := g_{i^*}^{-1}\!\left(\max_{j \neq i^*} g_j(v_j(M))\right), \qquad p_j^\Gamma(v) := 0 \quad (j \neq i^*).$$
- **Region II ($k_{\mathrm{full}}(v) \ge 2$):** Set $a = f^\Gamma(v)$ to be the $\prec$-first maximizer of $\Phi_{\mathrm{full}}(b; v)$ over $b \in A_{\mathrm{full}}$, with VCG payments
  $$p_i^\Gamma(v) := H_i^{\mathrm{full}}(v_{-i}) - \bigl(\Phi_{\mathrm{full}}(a; v) - v_i(a_i)\bigr), \qquad H_i^{\mathrm{full}}(v_{-i}) := \max_{b \in A_{\mathrm{full}} : b_i = \emptyset} \Phi_{\mathrm{full}}(b; v_{-i}).$$

### 5.2 Statement and Proof of Lemma 2 (Complete-Allocation Origin-Shielding Lemma)

Because items cannot be discarded on $A_{\mathrm{full}}$, Lemma 1 is replaced by **Lemma 2**, which transfers an active bidder's bundle to another active bidder rather than dropping it to $\emptyset$:

**Lemma 2 (Complete-Allocation Origin-Shielding Lemma).** *Let $v \in V_{\mathrm{mon}}^n$ and $a \in A_{\mathrm{full}}$.*
1. *If $\mathrm{act}(a) = r \ge 2$, then for any active bidder $i$ ($a_i \neq \emptyset$) and any other active bidder $j \neq i$ ($a_j \neq \emptyset$), the complete allocation $a^{(i \to j)} \in A_{\mathrm{full}}$ obtained by transferring $a_i$ from $i$ to $j$ (setting $a^{(i \to j)}_i = \emptyset$, $a^{(i \to j)}_j = a_j \cup a_i$, and keeping all other $a_l$ unchanged) satisfies*
   $$\Phi_{\mathrm{full}}(a^{(i \to j)}; v) - \Phi_{\mathrm{full}}(a; v) \;=\; \bigl(v_j(a_j \cup a_i) - v_j(a_j)\bigr) - v_i(a_i) + 10(r - 1) \;\ge\; 10(r - 1) - v_i(a_i).$$
2. *Every maximizer $a \in \arg\max_{b \in A_{\mathrm{full}}} \Phi_{\mathrm{full}}(b; v)$ with $\mathrm{act}(a) = r \ge 2$ satisfies $v_i(a_i) \ge 10(r - 1) \ge 10$ (hence $v_i(M) \ge 10$) for every active bidder $i$ of $a$.*
3. *Fix $i$ and $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, set $k_{\mathrm{full}, -i} := |\{j \neq i : v_j(M) \ge 10\}|$, and define $p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) := H_i^{\mathrm{full}}(v_{-i}) - \max_{b \in A_{\mathrm{full}} : b_i = S}(\Phi_{\mathrm{full}}(b; v) - v_i(S))$.*
   - *(a) If $k_{\mathrm{full}, -i} = 1$ with unique $j_0 \neq i$ having $v_{j_0}(M) \ge 10$, then $H_i^{\mathrm{full}}(v_{-i}) = v_{j_0}(M) \ge 10$, uniquely attained over $\{b \in A_{\mathrm{full}} : b_i = \emptyset\}$ at $e^{(j_0)}(M)$.*
   - *(b) Whenever $k_{\mathrm{full}, -i} \ge 1$, $p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) \ge 10$ for every nonempty bundle $S \subseteq M \setminus \{\emptyset\}$.*

*Proof.*
- **(1)** Clearly $a^{(i \to j)} \in A_{\mathrm{full}}$ (pairwise disjointness and union $= M$ are preserved) and $\mathrm{act}(a^{(i \to j)}) = r - 1$. The pairwise penalty drops by $10\binom{r}{2} - 10\binom{r-1}{2} = 10(r - 1)$, bidder $i$'s value drops from $v_i(a_i)$ to $v_i(\emptyset) = 0$, and bidder $j$'s value changes by $v_j(a_j \cup a_i) - v_j(a_j)$, yielding the exact identity
  $$\Phi_{\mathrm{full}}(a^{(i \to j)}; v) - \Phi_{\mathrm{full}}(a; v) = \bigl(v_j(a_j \cup a_i) - v_j(a_j)\bigr) - v_i(a_i) + 10(r - 1).$$
  **Exact step where monotonicity enters:** Because $a_j \subseteq a_j \cup a_i$ and $v_j \in V_{\mathrm{mon}}$ is monotone nondecreasing, $v_j(a_j \cup a_i) - v_j(a_j) \ge 0$, which yields the lower bound $10(r - 1) - v_i(a_i)$.
- **(2)** If $a$ maximizes $\Phi_{\mathrm{full}}(\cdot; v)$ with $\mathrm{act}(a) = r \ge 2$, then for every active $i$, choosing another active $j \neq i$ gives $0 \ge \Phi_{\mathrm{full}}(a^{(i \to j)}; v) - \Phi_{\mathrm{full}}(a; v) \ge 10(r - 1) - v_i(a_i)$, so $v_i(a_i) \ge 10(r - 1) \ge 10$, and monotonicity gives $v_i(M) \ge v_i(a_i) \ge 10$.
- **(3a)** Suppose $k_{\mathrm{full}, -i} = 1$ with unique $j_0 \neq i$ having $v_{j_0}(M) \ge 10$. For any $b \in A_{\mathrm{full}}$ with $b_i = \emptyset$ and $\mathrm{act}(b) = r \ge 2$, at least one active bidder $r' \notin \{i, j_0\}$ satisfies $v_{r'}(b_{r'}) \le v_{r'}(M) < 10 \le 10(r - 1)$ (monotonicity). Transferring $b_{r'}$ to another active bidder $j \neq r'$ (preserving $b_i = \emptyset$ since $i$ is inactive) strictly increases $\Phi_{\mathrm{full}}$ by Part (1). Thus every maximizer on $\{b \in A_{\mathrm{full}} : b_i = \emptyset\}$ must have $\mathrm{act}(b) = 1$, i.e., $b = e^{(l)}(M)$ for some $l \neq i$, with $\Phi_{\mathrm{full}}(e^{(l)}(M); v_{-i}) = v_l(M)$. Since $v_{j_0}(M) \ge 10 > v_l(M)$ for all $l \notin \{i, j_0\}$, $H_i^{\mathrm{full}}(v_{-i}) = v_{j_0}(M) \ge 10$ is uniquely attained at $e^{(j_0)}(M)$.
- **(3b)** Suppose $k_{\mathrm{full}, -i} \ge 1$ and $S \neq \emptyset$.
  - *If $S = M$:* The unique $b \in A_{\mathrm{full}}$ with $b_i = M$ is $e^{(i)}(M)$, where $\Phi_{\mathrm{full}}(e^{(i)}(M); v) - v_i(M) = 0$. Meanwhile, picking $j_0 \neq i$ with $v_{j_0}(M) \ge 10$ gives $H_i^{\mathrm{full}}(v_{-i}) \ge \Phi_{\mathrm{full}}(e^{(j_0)}(M); v_{-i}) = v_{j_0}(M) \ge 10$. Thus $p_i^{\Gamma, \mathrm{II}}(v_{-i}; M) = H_i^{\mathrm{full}}(v_{-i}) \ge 10$.
  - *If $\emptyset \subsetneq S \subsetneq M$:* Any $b \in A_{\mathrm{full}}$ with $b_i = S$ allocates $M \setminus S \neq \emptyset$ to other bidders, so $\mathrm{act}(b) = s + 1 \ge 2$ ($s \ge 1$ other active bidders). Pick any active $j \neq i$ in $b$ and form $b^{(i \to j)} \in A_{\mathrm{full}}$ (which has $b^{(i \to j)}_i = \emptyset$). By Part (1) (monotonicity of $v_j$) and $\Phi_{\mathrm{full}}(b^{(i \to j)}; v_{-i}) \le H_i^{\mathrm{full}}(v_{-i})$,
    $$H_i^{\mathrm{full}}(v_{-i}) - \bigl(\Phi_{\mathrm{full}}(b; v) - v_i(S)\bigr) \;\ge\; \Phi_{\mathrm{full}}(b^{(i \to j)}; v_{-i}) - \bigl(\Phi_{\mathrm{full}}(b; v) - v_i(S)\bigr) \;=\; \bigl(v_j(b_j \cup S) - v_j(b_j)\bigr) + 10s \;\ge\; 10s \;\ge\; 10.$$
    Taking the minimum over $\{b \in A_{\mathrm{full}} : b_i = S\}$ yields $p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) \ge 10$. $\blacksquare$

### 5.3 Verification of Theorem 2 Properties for Mechanism $\Gamma_n$

1. **DSIC, IR, NPT, zero-empty-pay:** Define the $v_i$-independent extended menu price:
   $$p_i^\Gamma(v_{-i}; S) := \begin{cases} 0 & \text{if } S = \emptyset, \\ g_i^{-1}\!\left(\max_{j \neq i} g_j(v_j(M))\right) & \text{if } S = M \text{ and } k_{\mathrm{full}, -i} = 0, \\ +\infty & \text{if } \emptyset \subsetneq S \subsetneq M \text{ and } k_{\mathrm{full}, -i} = 0, \\ p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) & \text{if } S \neq \emptyset \text{ and } k_{\mathrm{full}, -i} \ge 1. \end{cases}$$
   - When $k_{\mathrm{full}, -i} = 0$ (always Region I), only $\emptyset$ (price $0$) and $M$ (price $\tau_i = g_i^{-1}(\max_{j \neq i} g_j(v_j(M))) \in [0, 10)$) are finite; Region I selects $M$ when $v_i(M) > \tau_i$, $\emptyset$ when $v_i(M) < \tau_i$, and either (utility $0$) on a tie.
   - When $k_{\mathrm{full}, -i} = 1$ (unique $j_0 \neq i$ with $v_{j_0}(M) \ge 10$): if $v_i(M) < 10$ (Region I), $g_{j_0}(v_{j_0}(M)) \ge 10 > g_i(v_i(M))$ gives $(\emptyset, 0)$, while by Lemma 2(3b) and monotonicity every $S \neq \emptyset$ yields $v_i(S) - p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) \le v_i(M) - 10 < 0$, so $(\emptyset, 0)$ strictly maximizes the menu. If $v_i(M) \ge 10$ (Region II), standard VCG yields exact menu maximization with $p_i^{\Gamma, \mathrm{II}}(\cdot; \emptyset) = 0$ and $p_i^{\Gamma, \mathrm{II}}(\cdot; S) \ge 10 > 0$ for $S \neq \emptyset$.
   - When $k_{\mathrm{full}, -i} \ge 2$ (always Region II), standard VCG yields exact menu maximization, IR, NPT, and zero-empty-pay.
   By the Taxation Principle, $\Gamma_n$ satisfies exact DSIC, IR, NPT, and zero-empty-pay on all of $V_{\mathrm{mon}}^n$.
2. **Strong interior surjectivity onto $A_{\mathrm{full}}$:** Fix $a \in A_{\mathrm{full}}$ ($r = \mathrm{act}(a) \ge 1$).
   - If $r = 1$ ($a = e^{(i)}(M)$): take additive $v_i^{(0)}(\{t\}) = \frac{5}{m}$ ($v_i^{(0)}(M) = 5$) and $v_{r'}^{(0)}(\{t\}) = \frac{1}{m}$ ($v_{r'}^{(0)}(M) = 1$) for $r' \neq i$. Then $k_{\mathrm{full}} = 0$ (Region I) and $g_i(5) > g_{r'}(1)$ strictly (whether $i = 1$: $5 > \frac{1}{2}$, or $i \ge 2$: $\phi_{\mathrm{PL}}(5) = \frac{10}{3} > 1$), so $f^\Gamma \equiv e^{(i)}(M)$ on a sup-norm open ball in $\mathrm{int}(V_{\mathrm{mon}})^n$.
   - If $r \ge 2$: for active $i$, take additive $v_i^{(0)}(\{t\}) = 100n$ ($t \in a_i$) and $\frac{1}{m}$ ($t \notin a_i$); for inactive $i$, $\frac{1}{m}$ everywhere. Then $k_{\mathrm{full}} = r \ge 2$ (Region II), and any $b \in A_{\mathrm{full}} \setminus \{a\}$ displaces $d \ge \max(1, r - \mathrm{act}(b))$ items, losing at least $(100n - \frac{1}{m})d$ in value while saving at most $10\max(0, r - \mathrm{act}(b))(r - 1) < 10nd$ in penalty, so $\Phi_{\mathrm{full}}(a; v^{(0)}) > \Phi_{\mathrm{full}}(b; v^{(0)})$ strictly for all $b \neq a$, yielding $f^\Gamma \equiv a$ on an open ball in $\mathrm{int}(V_{\mathrm{mon}})^n$.
3. **Exact ANB:** Mirrors Theorem 1 Part 3: for $k_{\mathrm{full}, -i} = 0$, $S = M$ gives $e^{(i)}(M)$ and $S = \emptyset$ gives $e^{(j^*)}(M)$; for $k_{\mathrm{full}, -i} = 1$ with $S = \emptyset$, both Region I ($v_i(M) < 10$) and Region II ($v_i(M) \ge 10$, by Lemma 2(3a) showing $e^{(j_0)}(M)$ is the unique maximizer with $b_i = \emptyset$) produce $e^{(j_0)}(M)$; for $k_{\mathrm{full}, -i} = 1$ with $S \neq \emptyset$ (both must be in Region II) and $k_{\mathrm{full}, -i} \ge 2$, additive separability of $\Phi_{\mathrm{full}}$ and coordinate separability of $\prec$ give ANB.
4. **Exact Monotone Weak-IIA:** Mirrors Theorem 1 Part 4 across all four region pairs: II–II sums $(\star)$ to get a $\prec$-tie contradiction; I–I compares $e^{(i)}(M)$ vs. $e^{(j)}(M)$ via $(\star)$ and strict monotonicity of $g_i, g_j$; II–I (and symmetrically I–II) uses $e^{(j)}(M) \prec e^{(i)}(M)$ for $i < j$ when $\mathrm{act}(a) = 1$, and Lemma 2(2) plus monotonicity $v'_l(M) \ge v'_l(a_l) \ge v_l(a_l) \ge 10$ whenever $b_l = \emptyset$ when $\mathrm{act}(a) \ge 2$.
5. **Not a global affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$:** For each $j \in \{2, \dots, n\}$, compare $e^{(1)}(M)$ vs. $e^{(j)}(M)$ using additive profiles $v^{(j)}(x, y) \in \mathrm{int}(V_{\mathrm{mon}})^n$ with $v_1(\{t\}) = x/m$, $v_j(\{t\}) = y/m$, and $v_r(\{t\}) = \frac{1}{10m}$ ($r \notin \{1, j\}$), so $v_1(M) = x$, $v_j(M) = y$, and $v_r(M) = \frac{1}{10}$. Evaluating at the exact same four points $(x, y) \in \{(\frac{11}{10}, 2), (\frac{9}{10}, 2), (\frac{21}{10}, 4), (\frac{59}{10}, 7)\}$ puts every profile in Region I ($k_{\mathrm{full}} = 0$, $g_r(\frac{1}{10}) = \frac{1}{20} < \frac{9}{10}$) and yields $f^\Gamma = e^{(1)}(M), e^{(j)}(M), e^{(1)}(M), e^{(j)}(M)$ respectively. The four weak-optimality inequalities
   $$\tfrac{11}{10} w_1 - 2 w_j + \Delta c \ge 0, \quad 2 w_j - \tfrac{9}{10} w_1 - \Delta c \ge 0, \quad \tfrac{21}{10} w_1 - 4 w_j + \Delta c \ge 0, \quad 7 w_j - \tfrac{59}{10} w_1 - \Delta c \ge 0$$
   (where $\Delta c := c_{e^{(1)}(M)} - c_{e^{(j)}(M)}$) combine in pairs (1)+(4) and (2)+(3) to give the **identical** Farkas system $25 w_j - 24 w_1 \ge 0$ and $6 w_1 - 10 w_j \ge 0$, whence $-18 w_1 \ge 0$ and $-15 w_j \ge 0$, forcing $w_1 = \dots = w_n = 0$.

### 5.4 Contrast in Menu-Price Behavior: $S \in \{\emptyset, M\}$ vs. $\emptyset \subsetneq S \subsetneq M$

- **Global continuity on $S \in \{\emptyset, M\}$:**
  - For $S = \emptyset$, $p_i^\Gamma(v_{-i}; \emptyset) \equiv 0$, globally continuous on $V_{\mathrm{mon}}^{n-1}$.
  - For $S = M$, on $\{k_{\mathrm{full}, -i} = 0\}$ we have $p_i^\Gamma(v_{-i}; M) = g_i^{-1}(\max_{j \neq i} g_j(v_j(M)))$, which is continuous and converges to $g_i^{-1}(10) = 10$ as $\max_{j \neq i} v_j(M) \to 10^-$. On $\{k_{\mathrm{full}, -i} \ge 1\}$, because $e^{(i)}(M)$ is the unique allocation in $A_{\mathrm{full}}$ with $b_i = M$ and $\Phi_{\mathrm{full}}(e^{(i)}(M); v) - v_i(M) = 0$, we have $p_i^\Gamma(v_{-i}; M) = H_i^{\mathrm{full}}(v_{-i})$, a finite maximum of affine functions and hence continuous on $\{k_{\mathrm{full}, -i} \ge 1\}$. Approaching the boundary $\max_{j \neq i} v_j(M) = 10$ from $\{k_{\mathrm{full}, -i} \ge 1\}$ with $\max_{j \neq i} v_j^{(t)}(M) = 10 + \varepsilon_t$ ($\varepsilon_t \ge 0, \varepsilon_t \to 0^+$):
    - *Lower bound:* Picking $j^* \neq i$ achieving $\max_{j \neq i} v_j^{(t)}(M)$, $e^{(j^*)}(M) \in A_{\mathrm{full}}$ has $b_i = \emptyset$, so $H_i^{\mathrm{full}}(v_{-i}^{(t)}) \ge v_{j^*}^{(t)}(M) = 10 + \varepsilon_t$.
    - *Upper bound:* For any $b \in A_{\mathrm{full}}$ with $b_i = \emptyset$ and $\mathrm{act}(b) = r \in \{1, \dots, n - 1\}$, monotonicity gives $v_j^{(t)}(b_j) \le v_j^{(t)}(M) \le 10 + \varepsilon_t$ for each active $j$. For $r = 1$, $\Phi_{\mathrm{full}}(b; v_{-i}^{(t)}) \le 10 + \varepsilon_t \le 10 + (n - 1)\varepsilon_t$; for $2 \le r \le n - 1$,
      $$\Phi_{\mathrm{full}}(b; v_{-i}^{(t)}) \;\le\; r(10 + \varepsilon_t) - 10\binom{r}{2} \;=\; 10 - 5(r - 1)(r - 2) + r\varepsilon_t \;\le\; 10 + (n - 1)\varepsilon_t.$$
    - Combining both bounds yields the exact two-sided squeeze:
      $$10 + \varepsilon_t \;\le\; H_i^{\mathrm{full}}(v_{-i}^{(t)}) \;\le\; 10 + (n - 1)\varepsilon_t \;\xrightarrow{\varepsilon_t \to 0^+}\; 10,$$
      matching the boundary value $10$ and the $\{k_{\mathrm{full}, -i} = 0\}$ limit $10$.
- **Discontinuity on proper nonempty bundles $\emptyset \subsetneq S \subsetneq M$:** On $\{k_{\mathrm{full}, -i} = 0\}$, Region I only allocates the grand bundle $M$ to a single bidder and $\emptyset$ to all others, so no proper nonempty bundle $S$ can ever be won by bidder $i$ regardless of $v_i$: its effective menu price is $+\infty$ (and Player Decisiveness fails on $\{k_{\mathrm{full}, -i} = 0\}$ for $\emptyset \subsetneq S \subsetneq M$). Immediately upon crossing into $\{k_{\mathrm{full}, -i} \ge 1\}$ (since $n \ge 2$, assigning $S$ to $i$ and $M \setminus S$ to some $j \neq i$ is feasible in $A_{\mathrm{full}}$), $S$ becomes reachable at a **finite** VCG menu price $p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) \in [10, \infty)$ (for instance, at $\max_{j \neq i} v_j(M) = 10$ with $v_{j_0}(M) = 10$, $p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) \le 10 - (v_{j_0}(M \setminus S) - 10) = 20 - v_{j_0}(M \setminus S) \le 20$). Thus the menu price of every proper nonempty bundle jumps discontinuously from $+\infty$ to a finite value $\ge 10$ across the boundary $\max_{j \neq i} v_j(M) = 10$.

---

## Question 6: Required Counterfactual Analysis

Throughout this section, $n \ge 2$, $m \ge 3$, and $\phi = \phi_{\mathrm{PL}}$.

### 6(a) Positive Scale Invariance

#### Explicit Violation by Mechanism $\Delta_n$ (all $n \ge 2, m \ge 3$)

Define the additive profile $v \in \mathrm{int}(V_{\mathrm{mon}})^n$ by:
- $v_1(\{1\}) = \frac{5}{2}$, and $v_1(\{t\}) = \frac{1}{4}$ for $t \in \{2, \dots, m\}$;
- $v_2(\{1\}) = 3$, and $v_2(\{t\}) = \frac{1}{4}$ for $t \in \{2, \dots, m\}$;
- $v_r(\{t\}) = \frac{1}{4}$ for all $r \in \{3, \dots, n\}$ and all $t \in M$.

Since every singleton value is strictly positive, $v \in \mathrm{int}(V_{\mathrm{mon}})^n$.

- **At $\lambda = 1$:** The standalone surpluses are $U_1(v_1) = \frac{5}{2} - 1 = \frac{3}{2}$ (uniquely at $\{1\}$), $U_2(v_2) = 3 - 1 = 2$ (uniquely at $\{1\}$), and $U_r(v_r) = 0$ for $r \ge 3$. Thus $k(v) = 0$ (Region I), with transformed scores
  $$g_1(U_1(v_1)) = \tfrac{3}{2}, \qquad g_2(U_2(v_2)) = \phi_{\mathrm{PL}}(2) = \tfrac{1}{2} \cdot 2 = 1, \qquad g_r(0) = 0 \;\; (r \ge 3).$$
  Because $\frac{3}{2} > 1 > 0$, bidder $1$ strictly uniquely wins item $1$: $f^\Delta(v) = e^{(1)}(\{1\})$, so $1 \in f_1^\Delta(v)$ and $1 \notin f_2^\Delta(v)$.
- **At $\lambda = 100n > 0$:** The scaled additive profile $\lambda v$ has $(\lambda v)_1(\{1\}) = 250n$, $(\lambda v)_2(\{1\}) = 300n$, and all other singleton values equal to $25n$. Every bidder $r \in \{1, \dots, n\}$ satisfies $U_r(\lambda v_r) \ge 25n - 1 \ge 49 > 10$ (since $n \ge 2$), so $k(\lambda v) = n \ge 2$ (Region II). Now take any $a \in A$ with $1 \notin a_2$, and form $a' \in A$ by moving item $1$ to bidder $2$ (removing it from whichever bidder $j \neq 2$ holds it, if any). Item $1$'s contribution to $\sum_r ((\lambda v)_r(a_r) - |a_r|)$ rises from at most $250n - 1$ to $300n - 1$, a gain of at least $50n$; meanwhile $\mathrm{act}(a') \le \mathrm{act}(a) + 1 \le n$, so the pairwise penalty $10\binom{\mathrm{act}}{2}$ increases by at most $10\binom{n}{2} - 10\binom{n-1}{2} = 10(n - 1) < 10n$. Hence
  $$\Phi(a'; \lambda v) - \Phi(a; \lambda v) \;\ge\; 50n - 10(n - 1) \;=\; 40n + 10 \;>\; 0.$$
  Consequently every maximizer of $\Phi(\cdot; \lambda v)$ assigns item $1$ to bidder $2$: $1 \in f_2^\Delta(\lambda v)$, proving $f^\Delta(\lambda v) \neq f^\Delta(v)$.

#### General Collapse Theorem: Scale-Invariant Almost Affine Maximizer $\implies$ Global Linear Welfare Maximizer

**Proposition.** *Suppose $f : V_{\mathrm{mon}}^n \to A$ is both positively scale-invariant ($f(\lambda v) = f(v)$ for all $\lambda > 0, v \in V_{\mathrm{mon}}^n$) and an almost affine maximizer—meaning there exist $w = (w_1, \dots, w_n) \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$, $(c_a)_{a \in A} \in \mathbb{R}^A$, and $K \ge 0$ such that for every $u$ in the asymptotic cone*
$$V_K^n := \bigl\{ u \in \mathrm{int}(V_{\mathrm{mon}})^n : u_i(S) - u_i(T) > K \;\;\forall i \in \{1, \dots, n\},\; \forall T \subsetneq S \subseteq M \bigr\},$$
*we have $f(u) \in \arg\max_{a \in A} \left( \sum_{i=1}^n w_i u_i(a_i) + c_a \right)$. Then $f$ is a **global linear welfare maximizer** ($c_a \equiv 0$) on $\mathrm{int}(V_{\mathrm{mon}})^n$:*
$$f(v) \;\in\; \arg\max_{a \in A} \sum_{i=1}^n w_i v_i(a_i) \qquad \forall v \in \mathrm{int}(V_{\mathrm{mon}})^n.$$

*Proof.* Fix an arbitrary profile $v \in \mathrm{int}(V_{\mathrm{mon}})^n$. Because $n$ and $2^M$ are finite and each $v_i$ is strictly monotone, the minimum strict marginal increment
$$\delta(v) := \min_{1 \le i \le n} \; \min_{T \subsetneq S \subseteq M} \bigl(v_i(S) - v_i(T)\bigr)$$
is strictly positive ($\delta(v) > 0$). For every scalar $\lambda > \max(0, K / \delta(v))$, every $i$, and every $T \subsetneq S \subseteq M$, we have
$$(\lambda v)_i(S) - (\lambda v)_i(T) \;=\; \lambda \bigl(v_i(S) - v_i(T)\bigr) \;\ge\; \lambda \delta(v) \;>\; K,$$
so $\lambda v \in V_K^n$. Applying almost affine maximization at $\lambda v$ together with scale invariance $f(\lambda v) = f(v)$ yields, for every $a \in A$ and every $\lambda > \max(0, K / \delta(v))$,
$$\sum_{i=1}^n w_i \bigl(\lambda v_i(f_i(v))\bigr) + c_{f(v)} \;\ge\; \sum_{i=1}^n w_i \bigl(\lambda v_i(a_i)\bigr) + c_a.$$
Dividing by $\lambda > 0$ gives
$$\sum_{i=1}^n w_i v_i(f_i(v)) + \frac{c_{f(v)}}{\lambda} \;\ge\; \sum_{i=1}^n w_i v_i(a_i) + \frac{c_a}{\lambda}.$$
Letting $\lambda \to +\infty$, both $c_{f(v)} / \lambda \to 0$ and $c_a / \lambda \to 0$, leaving
$$\sum_{i=1}^n w_i v_i(f_i(v)) \;\ge\; \sum_{i=1}^n w_i v_i(a_i) \qquad \forall a \in A. \quad \blacksquare$$

#### Link to the Open Problem (Q2)

Positive scale invariance rules out all finite-threshold origin-shielding constructions (like $\Delta_n$ and $\Gamma_n$) and collapses *almost* affine maximization to *global linear welfare maximization*. Under Weak-IIA and decisiveness, Lavi–Mu'alem–Nisan (2003) already gives almost affine maximization, so adding scale invariance immediately yields global linear welfare maximization. Without Weak-IIA or ANB, however, whether onto + deterministic DSIC + positive scale invariance forces global linear welfare maximization is directly tied to **(Q2)**: a positive resolution of (Q2) would automatically prove that every scale-invariant onto DSIC rule is a global linear welfare maximizer, while any scale-invariant onto DSIC rule that is not a global linear welfare maximizer would simultaneously refute (Q2).

---

### 6(b) Removing the Pairwise Penalty ($10 \mapsto 0$ in $\Phi$)

Replace $\Phi$ by the unpenalized itemwise VCG objective $\Phi_0(a; v) := \sum_{i=1}^n (v_i(a_i) - |a_i|)$, keeping $\phi_{\mathrm{PL}}$, $U_i$, $k(v)$, and the regime switch $k(v) \le 1$ vs. $k(v) \ge 2$ unchanged.

#### Explicit Profile and Unilateral Deviation Breaking Exact DSIC (all $n \ge 2, m \ge 3$)

Define the additive profile $v = (v_1, v_{-1}) \in \mathrm{int}(V_{\mathrm{mon}})^n \subset V_{\mathrm{mon}}^n$ by:
- **Bidder $1$ (true valuation $v_1$):** $v_1(\{2\}) = 6$, and $v_1(\{t\}) = \frac{1}{4}$ for all $t \neq 2$;
- **Bidder $2$ ($v_2$):** $v_2(\{1\}) = 11$, and $v_2(\{t\}) = \frac{1}{4}$ for all $t \neq 1$;
- **Bidders $r \in \{3, \dots, n\}$ ($v_r$):** $v_r(\{t\}) = \frac{1}{4}$ for all $t \in M$.

- **Under truthful reporting $v = (v_1, v_{-1})$:**
  We have $U_1(v_1) = 6 - 1 = 5 < 10$ (at $\{2\}$), $U_2(v_2) = 11 - 1 = 10 \ge 10$ (at $\{1\}$), and $U_r(v_r) = 0$ ($r \ge 3$). Hence $k_{-1} = 1$ and $k(v) = 1$ (Region I). In Region I, $g_2(U_2(v_2)) = g_2(10) = 10 > 5 = g_1(5) > 0 = g_r(0)$, so bidder $2$ wins $\{1\}$ and bidder $1$ receives $(\emptyset, 0)$, earning truthful utility
  $$u_1^{\mathrm{truth}} \;=\; v_1(\emptyset) - 0 \;=\; 0.$$
- **Under unilateral deviation $v'_1 \in \mathrm{int}(V_{\mathrm{mon}}) \subset V_{\mathrm{mon}}$:**
  Let $v'_1$ be additive with $v'_1(\{2\}) = 11$ and $v'_1(\{t\}) = \frac{1}{4}$ for $t \neq 2$. Then $U_1(v'_1) = 11 - 1 = 10 \ge 10$, so $k(v'_1, v_{-1}) = 2$ (**Region II**).
  Because $\Phi_0(b; (v'_1, v_{-1})) = \sum_{i=1}^n (v'_i(b_i) - |b_i|)$ has zero interaction across bidders, each item is allocated independently to the bidder with the highest net surplus (if positive):
  - item $1$ goes uniquely to bidder $2$ (net surplus $11 - 1 = 10$);
  - item $2$ goes uniquely to bidder $1$ (net surplus $11 - 1 = 10$);
  - every item $t \ge 3$ remains unallocated (every bidder has net surplus $\frac{1}{4} - 1 = -\frac{3}{4} < 0$).
  Thus the unique maximizer is $a' = (\{2\}, \{1\}, \emptyset, \dots, \emptyset)$, with $\Phi_0(a'; (v'_1, v_{-1})) = 10 + 10 = 20$.
  Without bidder $1$, $H_1^{(0)}(v_{-1}) := \max_{b \in A : b_1 = \emptyset} \Phi_0(b; v_{-1}) = 10$ (attained at $e^{(2)}(\{1\})$). Hence bidder $1$'s Region II Clarke–VCG payment is
  $$p_1(v'_1, v_{-1}) \;=\; H_1^{(0)}(v_{-1}) - \bigl(\Phi_0(a'; (v'_1, v_{-1})) - v'_1(\{2\})\bigr) \;=\; 10 - (20 - 11) \;=\; 1.$$
  Bidder $1$'s utility under true valuation $v_1$ from misreporting $v'_1$ is
  $$u_1^{\mathrm{dev}} \;=\; v_1(\{2\}) - p_1(v'_1, v_{-1}) \;=\; 6 - 1 \;=\; 5 \;>\; 0 \;=\; u_1^{\mathrm{truth}},$$
  so **exact DSIC fails immediately.**

#### Exact Lemma 1 Failure and Broken Menu-Price Property

- **Exact Lemma 1 failure:** Without the $-10\binom{\mathrm{act}(a)}{2}$ penalty, Lemma 1(1) and Lemma 1(2) fail (dropping an active bidder saves $0$ rather than $10(r - 1)$), and **specifically Lemma 1(3b) breaks**: the Region II VCG menu-price floor $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$ (for $k_{-i} \ge 1$) collapses to $|S|$! In the example above, $p_1^{\mathrm{II}, 0}(v_{-1}; \{2\}) = 1 = |\{2\}|$ instead of $\ge |\{2\}| + 10 = 11$, allowing a low-surplus bidder ($U_1 = 5 < 10$) to trigger Region II and buy $\{2\}$ strictly below its valuation $6$. (Note also that Lemma 1(3a) fails whenever $k_{-i} = 1$ and some third bidder $r \notin \{i, j_0\}$ has $0 < U_r < 10$.)
- **Broken menu-price property:** **Global continuity of menu prices** (Theorem 1 Part 6) fails discontinuously across the regime boundary $\max_{j \neq 1} U_j(v_j) = 10$. Approaching $v_{-1}$ from $\{k_{-1} = 0\}$ via $v_2^{(\varepsilon)}(\{1\}) = 11 - \varepsilon$ ($\varepsilon \to 0^+$), bidder $1$'s Region I menu price for $S = \{2\}$ is $|\{2\}| + g_1^{-1}(g_2(10 - \varepsilon)) = 1 + \phi_{\mathrm{PL}}(10 - \varepsilon) \to 11$, whereas on $\{k_{-1} \ge 1\}$ at $v_{-1}$ the Region II VCG price drops discontinuously from $11$ to $1$ (a cliff of $-10$). Moreover, because of this price drop below $|S| + 10$, no single $v_1$-independent menu price function can rationalize $(f_1, p_1)$ across $U_1 < 10$ vs. $U_1 \ge 10$ when $k_{-1} = 1$.

---

### 6(c) Dropping Monotonicity on $A_{\mathrm{full}}$ vs. $A$

Replace $V_{\mathrm{mon}}$ by the non-monotone normalized domain $V_{\mathrm{norm}} := \{ v_i : 2^M \to \mathbb{R} : v_i(\emptyset) = 0 \}$ (allowing negative marginal values, i.e., "bads").

#### Failure of Mechanism $\Gamma_n$ on $A_{\mathrm{full}}$ (Lemma 2, DSIC for all $n \ge 2$, NPT for $n = 2$)

For any $n \ge 2$ and $m \ge 3$, construct the profile $v = (v_1, v_{-1}) \in V_{\mathrm{norm}}^n$:
- **Bidder $2$ ($v_2 \in V_{\mathrm{norm}} \setminus V_{\mathrm{mon}}$):**
  $$v_2(\{1\}) = 25, \qquad v_2(M) = 10, \qquad v_2(S) = 0 \quad \forall S \notin \{\{1\}, M\}.$$
  Note $v_2(\emptyset) = 0$ (since $m \ge 3$), and monotonicity fails with marginal loss $v_2(M) - v_2(\{1\}) = 10 - 25 = -15 < -10 < 0$.
- **Bidders $r \in \{3, \dots, n\}$ (when $n \ge 3$):** $v_r(S) = 0$ for all $S \subseteq M$.
- **Bidder $1$ (true valuation $v_1$, even monotone):**
  $$v_1(S) := 5 \cdot \mathbf{1}[M \setminus \{1\} \subseteq S],$$
  so $v_1(\emptyset) = 0$, $v_1(M \setminus \{1\}) = v_1(M) = 5$, and $v_1(S) = 0$ otherwise.

We check each failure explicitly:

1. **Lemma 2 breaks (Parts 1, 2, 3a for $n \ge 3$, and 3b for all $n \ge 2$):**
   Consider the complete allocation $a^* := (M \setminus \{1\}, \{1\}, \emptyset, \dots, \emptyset) \in A_{\mathrm{full}}$, which has $\mathrm{act}(a^*) = 2$.
   - *Lemma 2(1) fails:* Transferring $a^*_1 = M \setminus \{1\}$ from bidder $1$ to bidder $2$ gives $a^{*(1 \to 2)} = e^{(2)}(M)$, with
     $$\Phi_{\mathrm{full}}(a^{*(1 \to 2)}; v) - \Phi_{\mathrm{full}}(a^*; v) = \bigl(v_2(M) - v_2(\{1\})\bigr) - v_1(M \setminus \{1\}) + 10(2 - 1) = (10 - 25) - 5 + 10 = -10 < 0,$$
     contradicting Lemma 2(1)'s bound $10(r - 1) - v_1(a^*_1) = 10 - 5 = +5 > 0$.
   - *Lemma 2(2) fails:* At $v$, $\Phi_{\mathrm{full}}(a^*; v) = 5 + 25 - 10 = 20$, which strictly exceeds every other $b \in A_{\mathrm{full}}$ ($\mathrm{act}(b) = 1$ gives $\le 10$; any other $\mathrm{act}(b) = 2$ gives $\le 25 - 10 = 15$; $\mathrm{act}(b) \ge 3$ gives $\le 5 + 25 - 30 = 0$). Thus $a^*$ maximizes $\Phi_{\mathrm{full}}(\cdot; v)$ with $\mathrm{act}(a^*) = 2$, yet active bidder $1$ has $v_1(a^*_1) = 5 < 10$.
   - *Compute $H_1^{\mathrm{full}}(v_{-1})$ (note $k_{\mathrm{full}, -1} = 1$, with $v_2(M) = 10$ and $v_r(M) = 0$ for $r \ge 3$):*
     - For **$n = 2$**: the only $b \in A_{\mathrm{full}}$ with $b_1 = \emptyset$ is $e^{(2)}(M)$, so $H_1^{\mathrm{full}}(v_{-1}) = v_2(M) = 10$.
     - For **$n \ge 3$**: the allocation $(\emptyset, \{1\}, M \setminus \{1\}, \emptyset, \dots, \emptyset) \in A_{\mathrm{full}}$ has $\mathrm{act} = 2$ and achieves $\Phi_{\mathrm{full}} = 25 + 0 - 10 = 15 > 10 = v_2(M)$ (which is maximal over $\{b \in A_{\mathrm{full}} : b_1 = \emptyset\}$, since any $b$ with $b_2 = \{1\}$ has $\mathrm{act}(b) \ge 2$ and $\Phi_{\mathrm{full}} \le 25 - 10 = 15$, while $b_2 = M$ gives $10$ and $b_2 \notin \{\{1\}, M\}$ gives $\le 0$). Thus $H_1^{\mathrm{full}}(v_{-1}) = 15 \neq v_2(M) = 10$, directly breaking **Lemma 2(3a)** for $n \ge 3$.
   - *Lemma 2(3b) fails for all $n \ge 2$:* Among $\{b \in A_{\mathrm{full}} : b_1 = M \setminus \{1\}\}$, assigning $\{1\}$ to bidder $2$ achieves $\max(\Phi_{\mathrm{full}}(b; v) - v_1(M \setminus \{1\})) = 25 - 10 = 15$. Hence
     $$p_1^{\Gamma, \mathrm{II}}(v_{-1}; M \setminus \{1\}) = H_1^{\mathrm{full}}(v_{-1}) - 15 = \begin{cases} 10 - 15 = -5 < 0 < 10 & (n = 2), \\ 15 - 15 = 0 < 10 & (n \ge 3). \end{cases}$$
2. **Exact DSIC fails (all $n \ge 2$) and NPT fails ($n = 2$):**
   - *Truthful reporting $v = (v_1, v_{-1})$:* Here $v_1(M) = 5 < 10$, $v_2(M) = 10 \ge 10$, and $v_r(M) = 0 < 10$ ($r \ge 3$), so $k_{\mathrm{full}}(v) = 1$ (Region I). Since $g_2(10) = 10 > 5 = g_1(5) > 0 = g_r(0)$, bidder $2$ wins $M$ and bidder $1$ gets $(\emptyset, 0)$, earning truthful utility $u_1^{\mathrm{truth}} = 0$.
   - *Unilateral deviation $v'_1(S) := 10 \cdot \mathbf{1}[M \setminus \{1\} \subseteq S]$ (monotone, $v'_1 \in V_{\mathrm{mon}} \subset V_{\mathrm{norm}}$):* Now $v'_1(M) = 10 \ge 10$, so $k_{\mathrm{full}}(v'_1, v_{-1}) = 2$ (Region II). At $(v'_1, v_{-1})$, $a^* = (M \setminus \{1\}, \{1\}, \emptyset, \dots, \emptyset)$ achieves $\Phi_{\mathrm{full}}(a^*; (v'_1, v_{-1})) = 10 + 25 - 10 = 25$, which is the strict unique maximizer over $A_{\mathrm{full}}$ ($\mathrm{act} = 1$ gives $\le 10$; any other $\mathrm{act} = 2$ gives $\le 15$ if $b_2 = \{1\}$ or $\le 0$ if $b_2 \neq \{1\}$; $\mathrm{act} \ge 3$ gives $\le 10 + 25 - 30 = 5$). Thus $f^\Gamma(v'_1, v_{-1}) = a^*$, and bidder $1$'s VCG payment is
     $$p_1^\Gamma(v'_1, v_{-1}) = H_1^{\mathrm{full}}(v_{-1}) - \bigl(\Phi_{\mathrm{full}}(a^*; (v'_1, v_{-1})) - v'_1(M \setminus \{1\})\bigr) = H_1^{\mathrm{full}}(v_{-1}) - (25 - 10) = H_1^{\mathrm{full}}(v_{-1}) - 15.$$
     - **For $n = 2$:** $p_1^\Gamma(v'_1, v_{-1}) = 10 - 15 = -5 < 0$, which **breaks NPT** ($p_1^\Gamma < 0$) and yields true utility $v_1(M \setminus \{1\}) - (-5) = 5 + 5 = 10 > 0 = u_1^{\mathrm{truth}}$, **breaking exact DSIC**.
     - **For $n \ge 3$:** $p_1^\Gamma(v'_1, v_{-1}) = 15 - 15 = 0$, which yields true utility $v_1(M \setminus \{1\}) - 0 = 5 > 0 = u_1^{\mathrm{truth}}$, **breaking exact DSIC**.

#### Contrast with Mechanism $\Delta_n$ on $A$ (Free Disposal Allowed)

**Yes — Mechanism $\Delta_n$ on $A$ preserves all seven listed properties (Lemma 1, DSIC, IR, NPT, ANB, Monotone Weak-IIA, and non-affineness) completely intact on the non-monotone normalized domain $V_{\mathrm{norm}} = \{v_i : 2^M \to \mathbb{R} : v_i(\emptyset) = 0\}$.**

*Justification.* The structural difference is that on $A$ (where items may remain unallocated), Lemma 1 never transfers a bundle $a_i$ to another bidder $j \neq i$; it simply drops $a_i \mapsto \emptyset$ using free disposal:

1. **Well-definedness of $U_i$:** $U_i(v_i) = \max_{S \subseteq M}(v_i(S) - |S|) \ge v_i(\emptyset) - 0 = 0$ uses **only** the normalization $v_i(\emptyset) = 0$, never monotonicity or nonnegativity on $2^M \setminus \{\emptyset\}$.
2. **Lemma 1:** Part (1) replaces $a_i$ with $\emptyset$ to obtain $a^{(-i)} \in A$ without altering any other bidder's bundle, so $\Phi(a^{(-i)}; v) - \Phi(a; v) = 10(r - 1) - (v_i(a_i) - |a_i|)$ relies **only** on $v_i(\emptyset) = 0$. Part (2) is its contrapositive plus $U_i(v_i) \ge v_i(a_i) - |a_i|$ (definition of $\max$). Parts (3a) and (3b) likewise rely solely on dropping an active bidder to $\emptyset$, $v_r(b_r) - |b_r| \le U_r(v_r)$, and $v_i(\emptyset) = 0$. Nowhere is monotonicity used.
3. **DSIC, IR, NPT (and zero-empty-pay):** The menu-price construction and Taxation Principle proof of Theorem 1 Part 1 depend solely on $U_i(v_i) \ge 0$, $v_i(\emptyset) = 0$, strict monotonicity of $g_i$, and Lemma 1(3b). All hold unchanged on $V_{\mathrm{norm}}^n$.
4. **ANB:** Theorem 1 Part 3 depends only on the Region I definition, Lemma 1(3a), additive separability of $\Phi$, and coordinate separability of $\prec$—zero use of monotonicity.
5. **Monotone Weak-IIA:** Every case of Theorem 1 Part 4 relies only on $v_i(\emptyset) = 0$, the definition $U_i(v_i) = \max_{S \subseteq M}(v_i(S) - |S|)$ (specifically $U_i(v'_i) \ge v'_i(a_i) - |a_i|$ directly from the definition of $\max$, unlike $\Gamma_n$ where $v'_l(M) \ge v'_l(a_l)$ needed monotonicity), Lemma 1(2), strict monotonicity of $g_i$, and the tie-breaking alignment $e^{(j)}(T) \prec e^{(i)}(S)$ for $i < j$. Zero use of monotonicity.
6. **Non-affineness:** Because $\mathrm{int}(V_{\mathrm{mon}})^n \subset V_{\mathrm{norm}}^n$, the exact same $4(n - 1)$ strictly monotone additive test profiles and rational Farkas certificate from Theorem 1 Part 7 immediately refute global affine maximization on $V_{\mathrm{norm}}^n$ (and on $\mathrm{int}(V_{\mathrm{mon}})^n$). (In addition, global menu continuity holds on $V_{\mathrm{norm}}^{n-1}$ by the exact same two-sided squeeze $|S| + 10 \le p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \le |S| + 10 + (n - 1)\varepsilon_t$.)
