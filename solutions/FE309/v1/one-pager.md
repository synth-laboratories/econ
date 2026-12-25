# Roberts’ theorem on the full monotone combinatorial domain

**Question.** Consider a combinatorial auction with $n \ge 2$ bidders and a finite set $M = \{1, \dots, m\}$ of $m \ge 3$ heterogeneous indivisible items. Let
$$A := \bigl\{ a = (a_1, \dots, a_n) \in (2^M)^n : a_i \cap a_j = \emptyset \;\; \forall i \neq j \bigr\}$$
be the finite set of all $|A| = (n+1)^m$ feasible allocations (items may remain unallocated), and let $A_{\mathrm{full}} := \{ a \in A : \bigcup_{i=1}^n a_i = M \}$ ($|A_{\mathrm{full}}| = n^m$) denote the subset of *complete* allocations. Each bidder $i \in \{1, \dots, n\}$ privately holds a normalized, monotone nondecreasing, no-externalities valuation $v_i : 2^M \to \mathbb{R}_{\ge 0}$ satisfying $v_i(\emptyset) = 0$ and $S \subseteq T \subseteq M \implies v_i(S) \le v_i(T)$. Let $V_{\mathrm{mon}}$ be the full domain of all such valuations, and let
$$\mathrm{int}(V_{\mathrm{mon}}) := \bigl\{ v_i \in V_{\mathrm{mon}} : S \subsetneq T \subseteq M \implies v_i(S) < v_i(T) \bigr\}$$
be the strictly monotone interior.

A deterministic direct combinatorial auction $(f, p_1, \dots, p_n)$ consists of an allocation rule $f : V_{\mathrm{mon}}^n \to A$ and payment rules $p_1, \dots, p_n : V_{\mathrm{mon}}^n \to \mathbb{R}$. Bidder $i$ has quasilinear utility $v_i(f_i(v)) - p_i(v)$. Require:
- **Dominant-strategy incentive compatibility (DSIC):** for every $i$, every $v_i, v'_i \in V_{\mathrm{mon}}$, and every $v_{-i} \in V_{\mathrm{mon}}^{n-1}$,
  $$v_i(f_i(v_i, v_{-i})) - p_i(v_i, v_{-i}) \;\ge\; v_i(f_i(v'_i, v_{-i})) - p_i(v'_i, v_{-i}).$$
- **Onto $A$:** for every $a \in A$, there exists $v \in V_{\mathrm{mon}}^n$ such that $f(v) = a$.

No auxiliary axioms (such as weak independence of irrelevant alternatives, player decisiveness, or non-bossiness) are imposed. An allocation rule $f : V_{\mathrm{mon}}^n \to A$ is a *(global) affine maximizer* if there exist weights $w_1, \dots, w_n \ge 0$, not all zero, and real constants $(c_a)_{a \in A}$ such that for every profile $v \in \mathrm{int}(V_{\mathrm{mon}})^n$,
$$f(v) \;\in\; \arg\max_{a \in A} \left( \sum_{i=1}^n w_i v_i(a_i) + c_a \right).$$
For every $n \ge 2$ and $m \ge 3$, must every onto deterministic DSIC allocation rule $f : V_{\mathrm{mon}}^n \to A$ be an affine maximizer, or does there exist a pair $(n, m)$ with $n \ge 2, m \ge 3$ and an onto deterministic DSIC allocation rule on $V_{\mathrm{mon}}^n$ that is not an affine maximizer?

**Answer: No (disproof).** For **every** $n \ge 2$ and **every** $m \ge 1$ (in particular every $n \ge 2, m \ge 3$), the explicit closed-form **Mechanism $\Delta_n$** is an onto deterministic DSIC combinatorial auction on $V_{\mathrm{mon}}^n$ that is **not** a global affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$ (`FE309.fe309_disproof`). Strikingly, Mechanism $\Delta_n$ violates global affine maximization **even when every standard auxiliary axiom in the literature is simultaneously reinstated**:
1. Exact **DSIC**, **ex-post individual rationality (IR)**, **no positive transfers (NPT, $p_i \ge 0$)**, and **zero payment for the empty bundle** ($f_i(v) = \emptyset \implies p_i(v) = 0$) on all of $V_{\mathrm{mon}}^n$;
2. **Strong interior surjectivity onto $A$**: every $a \in A$ is the constant outcome on a nonempty sup-norm open ball in $\mathrm{int}(V_{\mathrm{mon}})^n$;
3. Exact **Allocation Non-Bossiness (ANB)** everywhere on $V_{\mathrm{mon}}^n$;
4. Exact **Monotone Weak-IIA** (strictly stronger than both Value-Agreement IIA and Lavi–Mu'alem–Nisan’s Difference-Agreement Weak-IIA) everywhere on $V_{\mathrm{mon}}^n$;
5. Full **Player Decisiveness** (consumer sovereignty: for every $i$, $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and $S \subseteq M$, some $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ achieves $f_i(v_i, v_{-i}) = S$);
6. **Globally continuous menu prices** $v_{-i} \mapsto p_i(v_{-i}; S)$ on $V_{\mathrm{mon}}^{n-1}$ for every $(i, S)$.

A companion construction, **Mechanism $\Gamma_n$** (`FE309.theorem2_gamma_disproof`), establishes the analogous disproof on *complete allocations* $A_{\mathrm{full}}$ for every $n \ge 2$ and $m \ge 2$, preserving exact DSIC, IR, NPT, zero-empty-pay, strong interior surjectivity onto $A_{\mathrm{full}}$, ANB, Monotone Weak-IIA, and globally continuous menu prices on $S \in \{\emptyset, M\}$ (while proper nonempty bundles $\emptyset \subsetneq S \subsetneq M$ transition from $+\infty$ on $\{k_{-i} = 0\}$ to finite VCG prices on $\{k_{-i} \ge 1\}$).

**Scope boundary — (Q1) vs. (Q2).** Lavi, Mu'alem, and Nisan (FOCS 2003, §1 & §4–5) proved under Weak-IIA and decisiveness that deterministic truthful combinatorial auctions on $V_{\mathrm{mon}}^n$ are *almost* affine maximizers (coinciding with an affine maximizer above a finite valuation margin $K$), and explicitly conjectured that the *"almost"* qualifier was merely a proof artifact. This yields two distinct questions:
- **(Q1 — Removing *"almost"*):** Global affine maximization on all of $\mathrm{int}(V_{\mathrm{mon}})^n$. **Unconditionally refuted** by Mechanism $\Delta_n$ (`FE309.fe309_disproof`), even with Monotone Weak-IIA, ANB, Player Decisiveness, IR, NPT, strong interior surjectivity, and globally continuous menus all in force.
- **(Q2 — Removing Weak-IIA / ANB from *almost* affine maximization):** Whether every onto deterministic DSIC rule on $V_{\mathrm{mon}}^n$ ($n \ge 2, m \ge 3$) without Weak-IIA or ANB must still be an *almost* affine maximizer (equivalently, a global linear welfare maximizer under positive scale invariance $f(\lambda v) = f(v)$). Because $\Delta_n$ and $\Gamma_n$ both coincide with pairwise-penalized VCG whenever valuation margins exceed $K > 11$, they are *almost* affine maximizers; **(Q2) remains open.**

---

## Construction and proof architecture

### 1. Deterministic tie-breaking and score transforms

Fix once and for all the strict linear order $\prec$ on bundles $2^M$ given by binary bitmask $\operatorname{bitmask}(S) := \sum_{t \in S} 2^{t-1}$ (for $M = \{1, \dots, m\}$, or $\sum_{t \in S} 2^t$ for `Fin m`), so $\emptyset$ is strictly smallest. Extend $\prec$ to allocations $a = (a_1, \dots, a_n) \in A$ (and $A_{\mathrm{full}}$) lexicographically: $a \prec b$ iff at the smallest bidder index $i$ with $a_i \neq b_i$, $\operatorname{bitmask}(a_i) < \operatorname{bitmask}(b_i)$. Write $e_0 := (\emptyset, \dots, \emptyset)$ and $e^{(i)}(S)$ for the single-winner allocation assigning $S \neq \emptyset$ to bidder $i$ and $\emptyset$ to all $j \neq i$. Note two crucial properties of $\prec$:
1. *Largest-index single-winner preference:* If $i < j$ and $S, T \neq \emptyset$, then at index $i$ we have $e^{(j)}(T)_i = \emptyset \prec S = e^{(i)}(S)_i$, so $e^{(j)}(T) \prec e^{(i)}(S)$. Thus lexicographic $\prec$-first selection among single-winner allocations automatically breaks ties in favor of the **largest** bidder index—matching Region I’s winner tie-breaker identically.
2. *Coordinate separability:* Fixing $a_i = b_i = S$, the relation $a \prec b$ depends strictly on $(a_{-i}, b_{-i})$ and is unaffected by $S$.

Let $\phi : [0, 10] \to [0, 10]$ be any strictly increasing continuous bijection satisfying $\phi(0) = 0$, $\phi(10) = 10$, and $\phi(t_0) \neq t_0$ for some $t_0 \in (0, 10)$. Our primary canonical choice (formalized in Lean) is the two-piece piecewise-linear bijection $\phi_{\mathrm{PL}}$ (alongside the smooth quadratic alternative $\phi_{\mathrm{quad}}$):
$$\phi_{\mathrm{PL}}(t) := \begin{cases} \tfrac{1}{2} t & 0 \le t \le 4, \\ 2 + \tfrac{4}{3}(t - 4) & 4 < t \le 10, \end{cases} \qquad \phi_{\mathrm{PL}}^{-1}(u) := \begin{cases} 2u & 0 \le u \le 2, \\ 4 + \tfrac{3}{4}(u - 2) & 2 < u \le 10, \end{cases} \qquad \phi_{\mathrm{quad}}(t) := \frac{t^2}{10}.$$
Extend $\phi$ to a strictly increasing continuous bijection $\tilde{\phi} : [0, \infty) \to [0, \infty)$ by setting $\tilde{\phi}(t) := t$ for all $t > 10$ (note $\tilde{\phi}_{\mathrm{PL}}$ is $\frac{4}{3}$-Lipschitz and $\tilde{\phi}_{\mathrm{PL}}^{-1}$ is $2$-Lipschitz on $\mathbb{R}$, with key values $\phi_{\mathrm{PL}}(0) = 0$, $\phi_{\mathrm{PL}}(2) = 1$, $\phi_{\mathrm{PL}}(4) = 2$, $\phi_{\mathrm{PL}}(7) = 6$, $\phi_{\mathrm{PL}}(10) = 10$). Define the bidder score transforms:
$$g_1(t) := t, \qquad g_i(t) := \tilde{\phi}(t) \quad (i \in \{2, \dots, n\}),$$
with inverses $g_1^{-1}(u) = u$ and $g_i^{-1}(u) = \tilde{\phi}^{-1}(u)$ ($i \ge 2$). Observe that $g_i(t) = t$ for all $t \ge 10$ and $g_i(t) < 10 \iff t < 10$ for every bidder $i$.

### 2. Mechanism $\Delta_n$ on $A$ and the Origin-Shielding Lemma (Lemma 1)

For each bidder $i \in \{1, \dots, n\}$ and $v_i \in V_{\mathrm{mon}}$, define bidder $i$’s standalone net surplus at unit item prices:
$$U_i(v_i) := \max_{S \subseteq M} \bigl(v_i(S) - |S|\bigr) \;\ge\; v_i(\emptyset) - 0 = 0.$$
Let $k(v) := |\{i \in \{1, \dots, n\} : U_i(v_i) \ge 10\}|$ be the number of high-surplus bidders, and for any $a \in A$, let $\mathrm{act}(a) := |\{i : a_i \neq \emptyset\}|$. Define the pairwise-penalized VCG objective:
$$\Phi(a; v) := \sum_{i=1}^n \bigl(v_i(a_i) - |a_i|\bigr) - 10 \binom{\mathrm{act}(a)}{2} \;=\; \sum_{i=1}^n \bigl(v_i(a_i) - |a_i|\bigr) - 5\,\mathrm{act}(a)\bigl(\mathrm{act}(a) - 1\bigr).$$

**Definition 1 (Mechanism $\Delta_n = (f^\Delta, p_1^\Delta, \dots, p_n^\Delta)$ on $V_{\mathrm{mon}}^n$).**
- **Region I ($k(v) \le 1$):**
  - If $\max_{1 \le i \le n} U_i(v_i) = 0$, set $f^\Delta(v) := e_0 = (\emptyset, \dots, \emptyset)$ and $p_i^\Delta(v) := 0$ for all $i$.
  - Otherwise ($\max_i U_i(v_i) > 0$), let $i^* := \max \arg\max_{1 \le i \le n} g_i(U_i(v_i))$ (breaking ties by largest bidder index), and let $S^* \subseteq M \setminus \{\emptyset\}$ be the $\prec$-first maximizer of $v_{i^*}(S) - |S|$ over $S \subseteq M$ (automatically $S^* \neq \emptyset$ since $U_{i^*}(v_{i^*}) > 0$). Set $f^\Delta(v) := e^{(i^*)}(S^*)$ with payments
    $$p_{i^*}^\Delta(v) := |S^*| + g_{i^*}^{-1}\!\left(\max_{j \neq i^*} g_j(U_j(v_j))\right), \qquad p_j^\Delta(v) := 0 \quad (j \neq i^*).$$
- **Region II ($k(v) \ge 2$):**
  - Let $a = f^\Delta(v)$ be the $\prec$-first maximizer of $\Phi(b; v)$ over $b \in A$, with Clarke–VCG payments
    $$p_i^\Delta(v) := H_i(v_{-i}) - \bigl(\Phi(a; v) - v_i(a_i)\bigr), \qquad H_i(v_{-i}) := \max_{b \in A : b_i = \emptyset} \Phi(b; v_{-i}).$$

Why does gluing Region I to Region II across $k(v) \le 1 \leftrightarrow k(v) \ge 2$ preserve exact DSIC, ANB, Monotone Weak-IIA, and menu continuity? Everything flows from the following lemma:

**Lemma 1 (Origin-Shielding Lemma for $\Phi$).** *Let $v \in V_{\mathrm{mon}}^n$ and $a \in A$.*
1. *If $\mathrm{act}(a) = r \ge 2$ and some active bidder $i$ ($a_i \neq \emptyset$) satisfies $v_i(a_i) - |a_i| < 10(r - 1)$, then the allocation $a^{(-i)} \in A$ obtained by setting $a_i \mapsto \emptyset$ (keeping $a_j$ unchanged for $j \neq i$) satisfies*
   $$\Phi(a^{(-i)}; v) - \Phi(a; v) \;=\; 10(r - 1) - \bigl(v_i(a_i) - |a_i|\bigr) \;>\; 0.$$
2. *Hence every maximizer $a \in \arg\max_{b \in A} \Phi(b; v)$ with $\mathrm{act}(a) = r \ge 2$ satisfies $v_i(a_i) - |a_i| \ge 10(r - 1) \ge 10$ (so $U_i(v_i) \ge 10$) for every active bidder $i$ of $a$.*
3. *Fix $i \in \{1, \dots, n\}$ and $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and set $k_{-i} := |\{j \neq i : U_j(v_j) \ge 10\}|$. Define the Region II VCG menu price $p_i^{\mathrm{II}}(v_{-i}; S) := H_i(v_{-i}) - \max_{b \in A : b_i = S}(\Phi(b; v) - v_i(S))$.*
   - *(a) If $k_{-i} = 1$ with unique $j_0 \neq i$ having $U_{j_0}(v_{j_0}) \ge 10$, then $H_i(v_{-i}) = U_{j_0}(v_{j_0}) \ge 10$, and every maximizer of $\Phi(b; v_{-i})$ over $\{b \in A : b_i = \emptyset\}$ is of the form $e^{(j_0)}(T^*)$ with $T^* \in \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)$.*
   - *(b) Whenever $k_{-i} \ge 1$ (in particular when $k_{-i} = 1$), $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$ for every nonempty bundle $S \subseteq M \setminus \{\emptyset\}$.*

*Proof of Lemma 1.* (1) Dropping $i$ changes $\mathrm{act}$ from $r$ to $r - 1$, decreasing $10\binom{\mathrm{act}}{2}$ by $10(r - 1)$ and removing $v_i(a_i) - |a_i|$. (2) Immediate from (1). (3a) For any $b \in A$ with $b_i = \emptyset$ and $\mathrm{act}(b) \ge 2$, at least one active bidder $r \neq j_0$ has $v_r(b_r) - |b_r| \le U_r(v_r) < 10 \le 10(\mathrm{act}(b) - 1)$, so dropping $r$ strictly increases $\Phi$; repeating reduces strictly to $\mathrm{act}(b) \le 1$. Among $\mathrm{act}(b) \le 1$ with $b_i = \emptyset$, $e_0$ scores $0$, any $e^{(r)}(T)$ ($r \notin \{i, j_0\}$) scores $\le U_r(v_r) < 10$, and $e^{(j_0)}(T^*)$ scores $U_{j_0}(v_{j_0}) \ge 10$. (3b) Fix $S \neq \emptyset$ and any $b \in A$ with $b_i = S$. If $b = e^{(i)}(S)$, then $\Phi(b; v) - v_i(S) = -|S|$, while $H_i(v_{-i}) \ge \max_{j \neq i} U_j(v_j) \ge 10$ (as $k_{-i} \ge 1$), giving $H_i(v_{-i}) - (\Phi(b; v) - v_i(S)) \ge |S| + 10$. If $b$ has $s := \mathrm{act}(b) - 1 \ge 1$ other active bidders, dropping $i$ yields $b^{(-i)} \in A$ with $b^{(-i)}_i = \emptyset$, so $\Phi(b^{(-i)}; v_{-i}) \le H_i(v_{-i})$ and
$$\Phi(b; v) - v_i(S) \;=\; \Phi(b^{(-i)}; v_{-i}) - |S| - 10s \;\le\; H_i(v_{-i}) - |S| - 10,$$
giving $H_i(v_{-i}) - (\Phi(b; v) - v_i(S)) \ge |S| + 10$. Taking the minimum over $\{b \in A : b_i = S\}$ proves $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$. $\blacksquare$

### 3. Proof of Theorem 1 (all 7 parts for Mechanism $\Delta_n$)

**Theorem 1 (`FE309.fe309_disproof` for $n \ge 2, m \ge 3$; parts 1–7 hold for all $n \ge 2, m \ge 1$).** *For every $n \ge 2$, $m \ge 1$, and nonlinear bijection $\phi$ as above (including $\phi_{\mathrm{PL}}$ and $\phi_{\mathrm{quad}}$), Mechanism $\Delta_n$ satisfies all seven properties below:*

**Part 1 — Exact DSIC, IR, NPT, and zero-empty-pay (`theorem1_part1_dsic_ir_npt`).**
Fix bidder $i$ and $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and define the $v_i$-independent menu price function:
$$p_i^\Delta(v_{-i}; S) := \begin{cases} 0 & \text{if } S = \emptyset, \\ |S| + g_i^{-1}\!\left(\max_{j \neq i} g_j(U_j(v_j))\right) & \text{if } S \neq \emptyset \text{ and } k_{-i} = 0, \\ p_i^{\mathrm{II}}(v_{-i}; S) & \text{if } S \neq \emptyset \text{ and } k_{-i} \ge 1. \end{cases}$$
We verify that for every $v_i \in V_{\mathrm{mon}}$, $(f_i^\Delta(v_i, v_{-i}), p_i^\Delta(v_i, v_{-i}))$ satisfies $p_i^\Delta(v) = p_i^\Delta(v_{-i}; f_i^\Delta(v)) \ge 0$ and maximizes $v_i(S) - p_i^\Delta(v_{-i}; S)$ over $S \subseteq M$ (by the Taxation Principle, this yields DSIC, ex-post IR since $\emptyset$ gives utility $0$, NPT, and zero-empty-pay simultaneously):
- *Case $k_{-i} = 0$:* Every $v_i$ lands in Region I. Set $M_{-i} := \max_{j \neq i} g_j(U_j(v_j)) \in [0, 10)$ and $\tau_i := g_i^{-1}(M_{-i}) \in [0, 10)$. For any $S \neq \emptyset$, $v_i(S) - p_i^\Delta(v_{-i}; S) = (v_i(S) - |S|) - \tau_i \le U_i(v_i) - \tau_i$. If $U_i(v_i) > \tau_i$ (i.e., $g_i(U_i(v_i)) > M_{-i}$), bidder $i$ strictly wins Region I with $S^* \in \arg\max_{S \neq \emptyset}(v_i(S) - |S|)$ at price $|S^*| + \tau_i$, achieving utility $U_i(v_i) - \tau_i > 0$. If $U_i(v_i) = \tau_i$, both $S^*$ and $\emptyset$ give utility $0$, so either tie-break maximizes the menu. If $U_i(v_i) < \tau_i$, every $S \neq \emptyset$ yields negative utility and Region I assigns $(\emptyset, 0)$.
- *Case $k_{-i} = 1$ (unique $j_0 \neq i$ with $U_{j_0}(v_{j_0}) \ge 10$):* By Lemma 1(3b), $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$ for all $S \neq \emptyset$ (and $p_i^{\mathrm{II}}(v_{-i}; \emptyset) = H_i - H_i = 0$).
  - If $U_i(v_i) < 10$: $k(v_i, v_{-i}) = 1$ (Region I), where $g_{j_0}(U_{j_0}) = U_{j_0} \ge 10 > g_i(U_i)$, so Region I allocates $(\emptyset, 0)$. Meanwhile, for every $S \neq \emptyset$, $v_i(S) - p_i^{\mathrm{II}}(v_{-i}; S) \le (v_i(S) - |S|) - 10 \le U_i(v_i) - 10 < 0 = v_i(\emptyset) - 0$. Thus $(\emptyset, 0)$ is the strict menu maximizer.
  - If $U_i(v_i) \ge 10$: $k(v_i, v_{-i}) = 2$ (Region II), where $a = f^\Delta(v)$ maximizes $\Phi(b; v) = v_i(b_i) + (\Phi(b; v) - v_i(b_i))$ and pays $p_i^\Delta(v) = H_i(v_{-i}) - (\Phi(a; v) - v_i(a_i)) = p_i^{\mathrm{II}}(v_{-i}; a_i)$, maximizing $v_i(S) - p_i^{\mathrm{II}}(v_{-i}; S)$.
- *Case $k_{-i} \ge 2$:* Every $v_i$ lands in Region II (standard VCG with $p_i^{\mathrm{II}}(v_{-i}; \emptyset) = 0$ and $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10 > 0$ by Lemma 1(3b)). $\blacksquare$

**Part 2 — Strongly onto $A$ on $\mathrm{int}(V_{\mathrm{mon}})^n$ (`theorem1_part2_strongly_onto`).**
Fix $a \in A$ with $r := \mathrm{act}(a)$ and construct an additive center profile $v^{(0)} \in \mathrm{int}(V_{\mathrm{mon}})^n$:
- *$r = 0$ ($a = e_0$):* Set $v_i^{(0)}(\{t\}) = \frac{1}{2}$ for all $i, t$. Then $v_i^{(0)}(S) - |S| = -\frac{1}{2}|S| < 0$ for all $S \neq \emptyset$, so $U_i \equiv 0$ on a small sup-norm ball, yielding $f^\Delta \equiv e_0$.
- *$r = 1$ ($a = e^{(i)}(a_i)$):* Set $v_i^{(0)}(\{t\}) = 5$ ($t \in a_i$) and $\frac{1}{2}$ ($t \notin a_i$), and $v_{r'}^{(0)}(\{t\}) = \frac{1}{2}$ for all $r' \neq i, t$. Then $U_i = 4|a_i| \ge 4 > 0$ (and $4|a_i| \neq 10$ since $4 \nmid 10$, avoiding the boundary $U_i = 10$!), while $U_{r'} = 0$ for $r' \neq i$. Thus $k(v) \le 1$ (Region I) and $i$ strictly uniquely wins $a_i$ on an open ball around $v^{(0)}$.
- *$r \ge 2$:* For active $i$, set $v_i^{(0)}(\{t\}) = 100n$ ($t \in a_i$) and $\frac{1}{4}$ ($t \notin a_i$); for inactive $i$, set $v_i^{(0)}(\{t\}) = \frac{1}{4}$ everywhere. Then $U_i = (100n - 1)|a_i| \ge 99n > 10$ for all $r \ge 2$ active bidders and $U_i = 0$ for inactive bidders, so $k(v) = r \ge 2$ (Region II). Any deviation $b \neq a$ loses at least $(100n - 1) - \frac{1}{4} = 100n - \frac{5}{4}$ per displaced active item (far exceeding the maximum penalty saving $10(r - 1) < 10n$) or loses $\frac{3}{4}$ per misassigned low-value item. Hence $\Phi(a; v^{(0)}) > \Phi(b; v^{(0)})$ strictly for every $b \neq a$, so $f^\Delta \equiv a$ on an open ball in $\mathrm{int}(V_{\mathrm{mon}})^n$. $\blacksquare$

**Part 3 — Exact Allocation Non-Bossiness (`theorem1_part3_anb`).**
Fix $i, v_{-i}$ and $v_i, v'_i \in V_{\mathrm{mon}}$ with $f_i^\Delta(v_i, v_{-i}) = f_i^\Delta(v'_i, v_{-i}) = S$.
- *$k_{-i} = 0$:* Both profiles are in Region I. If $S \neq \emptyset$, $i$ wins both so $f^\Delta = e^{(i)}(S)$ in both. If $S = \emptyset$, $i$ loses both; if $\max_{j \neq i} U_j(v_j) = 0$ both give $e_0$, else both give $e^{(j^*)}(S^*_{j^*})$ for $j^* = \max\arg\max_{j \neq i} g_j(U_j(v_j))$, independent of $v_i$.
- *$k_{-i} = 1$ (unique $j_0 \neq i$ with $U_{j_0} \ge 10$):* If $S = \emptyset$, then on $U_i < 10$ (Region I) $j_0$ uniquely wins its $\prec$-first optimal bundle $S^*_{j_0}$; on $U_i \ge 10$ (Region II), by Lemma 1(3a) the maximizers of $\Phi$ with $b_i = \emptyset$ are precisely $\{e^{(j_0)}(T^*) : T^* \in \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)\}$, and since $\prec$ orders $\{e^{(j_0)}(T)\}$ identically to $T$, the $\prec$-first maximizer is again $e^{(j_0)}(S^*_{j_0})$. If $S \neq \emptyset$, both profiles must lie in Region II (since Region I always gives $f_i^\Delta = \emptyset$ when $k_{-i} = 1$), where $\Phi(b; v) = (v_i(S) - |S|) + \Psi_S(b_{-i}; v_{-i})$ is additively separable in $v_i$ and $\prec$ is coordinate-separable, so the $\prec$-first $b_{-i}$ depends solely on $(S, v_{-i})$.
- *$k_{-i} \ge 2$:* Both profiles lie in Region II; additive and coordinate separability give the result immediately. $\blacksquare$

**Part 4 — Exact Monotone Weak-IIA (`theorem1_part4_monotone_weak_iia`).**
Suppose for contradiction that $a \neq b \in A$ and $v, v' \in V_{\mathrm{mon}}^n$ satisfy $f^\Delta(v) = a$, $f^\Delta(v') = b$, and
$$v'_i(a_i) - v'_i(b_i) \;\ge\; v_i(a_i) - v_i(b_i) \qquad \forall i \in \{1, \dots, n\}. \tag{$\star$}$$
- *Both in Region II:* Summing $(\star)$ gives $\Phi(a; v') - \Phi(b; v') \ge \Phi(a; v) - \Phi(b; v) \ge 0$, while optimality of $b$ at $v'$ gives $\le 0$; hence $\Phi$ ties at both $v$ and $v'$, forcing $a \prec b$ and $b \prec a$, contradiction.
- *Both in Region I ($\mathrm{act}(a), \mathrm{act}(b) \le 1$):*
  - If $a = e_0, b = e^{(j)}(T)$, $(\star)$ at $j$ gives $v'_j(T) \le v_j(T) \le |T|$, contradicting $U_j(v'_j) > 0$ (symmetrically for $b = e_0$).
  - If $a = e^{(i)}(S), b = e^{(i)}(T)$ ($S \neq T$), $(\star)$ forces $v_i(S) - |S| = v_i(T) - |T|$ and $v'_i(S) - |S| = v'_i(T) - |T|$, contradicting $\prec$-tie-breaking.
  - If $a = e^{(i)}(S), b = e^{(j)}(T)$ ($i \neq j$), then $a_j = b_i = \emptyset$ so $(\star)$ yields $U_i(v'_i) \ge U_i(v_i)$ and $U_j(v_j) \ge U_j(v'_j)$. By strict monotonicity of $g_i, g_j$, $g_i(U_i(v'_i)) \ge g_i(U_i(v_i)) \ge g_j(U_j(v_j)) \ge g_j(U_j(v'_j))$ (strict if $i < j$), contradicting $g_j(U_j(v'_j)) \ge g_i(U_i(v'_i))$ (strict if $j < i$).
- *$v$ in Region II, $v'$ in Region I ($\mathrm{act}(b) \le 1$):*
  - If $\mathrm{act}(a) \le 1$: since $k(v) \ge 2$, $a = e^{(i)}(S)$ with $U_i(v_i) \ge 10$. Cases $b = e_0$ and $b = e^{(i)}(T)$ fail as above. If $b = e^{(j)}(T)$ ($j \neq i$), $(\star)$ gives $U_i(v'_i) \ge U_i(v_i) \ge 10$ and $U_j(v'_j) \le U_j(v_j)$. In Region II, $f^\Delta(v) = e^{(i)}(S)$ implies $U_i(v_i) \ge U_j(v_j)$ (strict if $i < j$, since $e^{(j)}(T) \prec e^{(i)}(S)$ for $i < j$!). Because $g_i(U_i(v_i)) = U_i(v_i) \ge 10$ and $g_j(t) \le \max(10, t)$ (with $g_j(t) < 10$ for $t < 10$), we get $g_i(U_i(v'_i)) \ge U_i(v_i) \ge g_j(U_j(v_j)) \ge g_j(U_j(v'_j))$ (strict if $i < j$), contradicting $f^\Delta(v') = e^{(j)}(T)$.
  - If $\mathrm{act}(a) = r \ge 2$: by Lemma 1(2), every active bidder $i$ of $a$ has $v_i(a_i) - |a_i| \ge 10$, and whenever $b_i = \emptyset$, $(\star)$ gives $v'_i(a_i) \ge v_i(a_i) \implies U_i(v'_i) \ge 10$. If $b = e_0$, or $b = e^{(j)}(T)$ with $a_j = \emptyset$, or $r \ge 3$, at least two active bidders of $a$ have $b_i = \emptyset$, forcing $k(v') \ge 2$ (contradiction). If $r = 2$ and $b = e^{(j)}(T)$ with $a_j \neq \emptyset$, the other active bidder $i \neq j$ has $U_i(v'_i) \ge 10$; since $k(v') \le 1$, $U_j(v'_j) < 10$, giving $g_i(U_i(v'_i)) \ge 10 > g_j(U_j(v'_j))$, contradicting $f^\Delta(v') = e^{(j)}(T)$.
- *$v$ in Region I, $v'$ in Region II ($\mathrm{act}(a) \le 1$):* Symmetric to the previous case, using $(\star)$ with $-v'_j(b_j) \ge -v_j(b_j) \implies v_j(b_j) \ge v'_j(b_j)$ whenever $a_j = \emptyset$ and Lemma 1(2) on $b$. $\blacksquare$

**Part 5 — Full Player Decisiveness (`theorem1_part5_player_decisive`).**
Fix $i$, $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and $S \subseteq M$. If $S = \emptyset$, set $v_i(\{t\}) = \frac{1}{2}$ for all $t \in M$ (additive, strictly monotone): $v_i(T) - |T| < 0$ for all $T \neq \emptyset$, forcing $f_i^\Delta = \emptyset$ in both regions. If $S \neq \emptyset$, set $v_i$ additive with $v_i(\{t\}) = K := 10n + m + 10 + \sum_{r \neq i} v_r(M)$ on $S$ and $\frac{1}{4}$ off $S$: $U_i(v_i) = (K - 1)|S| > 10$, so bidder $i$ uniquely wins $S$ in Region I ($k_{-i} = 0$), and in Region II ($k_{-i} \ge 1$) adding any missing $t \in S$ increases $\Phi$ by at least $(K - 1) - \sum_{r \neq i} v_r(M) - 10n > 0$ while dropping any $t \notin S$ increases $\Phi$ by $\frac{3}{4} > 0$. $\blacksquare$

**Part 6 — Globally continuous menu prices (`theorem1_part6_menu_continuous`).**
For $S = \emptyset$, $p_i^\Delta(v_{-i}; \emptyset) \equiv 0$. For $S \neq \emptyset$: on $\{k_{-i} = 0\}$, $p_i^\Delta(v_{-i}; S) = |S| + g_i^{-1}(\max_{j \neq i} g_j(U_j(v_j)))$ is continuous (indeed Lipschitz for $\phi_{\mathrm{PL}}$); on $\{k_{-i} \ge 1\}$, $p_i^{\mathrm{II}}(v_{-i}; S) = H_i(v_{-i}) - \max_{b_i = S}(\Phi(b; v) - v_i(S))$ is a difference of finite maxima of affine functions, hence continuous. Across the boundary $\max_{j \neq i} U_j(v_j) = 10$:
- From the $\{k_{-i} = 0\}$ side, $g_i^{-1}(\max_{j \neq i} g_j(U_j)) \to g_i^{-1}(10) = 10$, so $p_i^\Delta \to |S| + 10$.
- From the $\{k_{-i} \ge 1\}$ side, write $M_t := \max_{j \neq i} U_j(v_j^{(t)}) = 10 + \varepsilon_t$ ($\varepsilon_t \to 0^+$). By Lemma 1(3b), $p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \ge |S| + 10$ holds *identically* on $\{k_{-i} \ge 1\}$. For the upper bound, any $b \in A$ with $b_i = \emptyset$ and $\mathrm{act}(b) = r \ge 2$ satisfies
  $$\Phi(b; v_{-i}^{(t)}) \;\le\; r(10 + \varepsilon_t) - 10\binom{r}{2} \;=\; 10 - 5(r - 1)(r - 2) + r\varepsilon_t \;\le\; 10 + (n - 1)\varepsilon_t$$
  (since $2 \le r \le n - 1 \implies (r-1)(r-2) \ge 0$), so $H_i(v_{-i}^{(t)}) \le 10 + (n - 1)\varepsilon_t$. Meanwhile $\max_{b_i = S}(\Phi(b; v) - v_i(S)) \ge \Phi(e^{(i)}(S); v) - v_i(S) = -|S|$. Combining both bounds gives the exact two-sided squeeze:
  $$|S| + 10 \;\le\; p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \;\le\; |S| + 10 + (n - 1)\varepsilon_t \;\xrightarrow{\varepsilon_t \to 0^+}\; |S| + 10. \quad \blacksquare$$

**Part 7 — Not a global affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$ (`theorem1_part7_not_affine`).**
Suppose $(w_1, \dots, w_n) \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ and $(c_a)_{a \in A} \in \mathbb{R}^A$ rationalize $f^\Delta$ on $\mathrm{int}(V_{\mathrm{mon}})^n$. Fix any $j \in \{2, \dots, n\}$ and consider $e_1 := e^{(1)}(\{1\})$ vs. $e_j := e^{(j)}(\{1\})$. For $(x, y) \in (0, 10)^2$, define the strictly monotone additive profile $v^{(j)}(x, y) \in \mathrm{int}(V_{\mathrm{mon}})^n$ by $v_1(\{1\}) = 1 + x$, $v_j(\{1\}) = 1 + y$, and all other singleton values equal to $\frac{1}{4}$. Then $U_1 = x$, $U_j = y$, $U_r = 0$ ($r \notin \{1, j\}$), so $k = 0$ (Region I) and $f^\Delta(v^{(j)}(x, y)) = e_1$ if $x > \phi(y)$ and $e_j$ if $x \le \phi(y)$.
- *General nonlinear $\phi$:* Continuity of the affine tie hyperplane gives $w_1 \phi(y) - w_j y + (w_1 - w_j + c_{e_1} - c_{e_j}) = 0$ for all $y \in [0, 10]$. Setting $y = 0$ kills the constant term; setting $y = 10$ gives $10(w_1 - w_j) = 0 \implies w_1 = w_j$; setting $y = y_0$ with $\phi(y_0) \neq y_0$ gives $w_1(\phi(y_0) - y_0) = 0 \implies w_1 = w_j = 0$.
- *Exact 4-profile rational Farkas certificate for $\phi_{\mathrm{PL}}$ (formalized in Lean):* Evaluate at $(x, y) \in \{(\frac{11}{10}, 2), (\frac{9}{10}, 2), (\frac{21}{10}, 4), (\frac{59}{10}, 7)\}$, where $\phi_{\mathrm{PL}}(2) = 1, \phi_{\mathrm{PL}}(4) = 2, \phi_{\mathrm{PL}}(7) = 6$, yielding $f^\Delta = e_1, e_j, e_1, e_j$ respectively. Weak affine-maximizer optimality (arbitrary tie-breaking permitted!) gives four linear inequalities:
  $$\begin{aligned}
  \text{(1)}\quad \tfrac{21}{10} w_1 - 3 w_j + (c_{e_1} - c_{e_j}) &\ge 0, &
  \text{(2)}\quad 3 w_j - \tfrac{19}{10} w_1 - (c_{e_1} - c_{e_j}) &\ge 0, \\
  \text{(3)}\quad \tfrac{31}{10} w_1 - 5 w_j + (c_{e_1} - c_{e_j}) &\ge 0, &
  \text{(4)}\quad 8 w_j - \tfrac{69}{10} w_1 - (c_{e_1} - c_{e_j}) &\ge 0.
  \end{aligned}$$
  Adding (1)+(4) and multiplying by $5$ gives $25 w_j - 24 w_1 \ge 0$; adding (2)+(3) and multiplying by $5$ gives $6 w_1 - 10 w_j \ge 0$. Taking positive combinations eliminates each weight in turn:
  $$2(25 w_j - 24 w_1) + 5(6 w_1 - 10 w_j) = -18 w_1 \ge 0, \qquad (25 w_j - 24 w_1) + 4(6 w_1 - 10 w_j) = -15 w_j \ge 0.$$
  Since $w_1, w_j \ge 0$, this forces $w_1 = w_j = 0$. (For $\phi_{\mathrm{quad}}$, the four points $(\frac{5}{10}, 2), (\frac{3}{10}, 2), (\frac{17}{10}, 4), (\frac{63}{10}, 8)$ give $30 w_j - 29 w_1 \ge 0$ and $7 w_1 - 10 w_j \ge 0$, whence $-8 w_1 \ge 0$ and $-80 w_j \ge 0$.)
Repeating over all $j \in \{2, \dots, n\}$ ($4(n - 1)$ profiles total) forces $w_1 = \dots = w_n = 0$, contradiction. $\blacksquare$

### 4. Complete-allocation companion: Mechanism $\Gamma_n$ on $A_{\mathrm{full}}$ (Theorem 2)

On complete allocations $A_{\mathrm{full}}$ (no unallocated items), define $k_{\mathrm{full}}(v) := |\{i : v_i(M) \ge 10\}|$ and $\Phi_{\mathrm{full}}(a; v) := \sum_{i=1}^n v_i(a_i) - 10\binom{\mathrm{act}(a)}{2}$.

**Definition 2 (Mechanism $\Gamma_n = (f^\Gamma, p_1^\Gamma, \dots, p_n^\Gamma)$ on $A_{\mathrm{full}}$, $n \ge 2, m \ge 2$).**
- **Region I ($k_{\mathrm{full}}(v) \le 1$):** Allocate all items $M$ to $i^* := \max\arg\max_{1 \le i \le n} g_i(v_i(M))$ at payment $p_{i^*}^\Gamma(v) := g_{i^*}^{-1}(\max_{j \neq i^*} g_j(v_j(M)))$, and give $\emptyset$ at payment $0$ to all $j \neq i^*$.
- **Region II ($k_{\mathrm{full}}(v) \ge 2$):** Allocate the $\prec$-first maximizer $a \in A_{\mathrm{full}}$ of $\Phi_{\mathrm{full}}(b; v)$ with VCG payments $p_i^\Gamma(v) := H_i^{\mathrm{full}}(v_{-i}) - (\Phi_{\mathrm{full}}(a; v) - v_i(a_i))$, where $H_i^{\mathrm{full}}(v_{-i}) := \max_{b \in A_{\mathrm{full}} : b_i = \emptyset} \Phi_{\mathrm{full}}(b; v_{-i})$.

Because items cannot be discarded on $A_{\mathrm{full}}$, Lemma 1 is replaced by **Lemma 2 (Complete-Allocation Origin-Shielding Lemma)**, which explicitly relies on **monotonicity** of $V_{\mathrm{mon}}$:
1. For any $a \in A_{\mathrm{full}}$ with $\mathrm{act}(a) = r \ge 2$, transferring $a_i$ from an active bidder $i$ to another active bidder $j \neq i$ yields $a^{(i \to j)} \in A_{\mathrm{full}}$ with
   $$\Phi_{\mathrm{full}}(a^{(i \to j)}; v) - \Phi_{\mathrm{full}}(a; v) \;=\; \bigl(v_j(a_j \cup a_i) - v_j(a_j)\bigr) - v_i(a_i) + 10(r - 1) \;\ge\; 10(r - 1) - v_i(a_i),$$
   where $v_j(a_j \cup a_i) - v_j(a_j) \ge 0$ holds **by monotonicity** of $v_j \in V_{\mathrm{mon}}$.
2. Consequently, every maximizer $a \in \arg\max_{b \in A_{\mathrm{full}}} \Phi_{\mathrm{full}}(b; v)$ with $\mathrm{act}(a) = r \ge 2$ satisfies $v_i(a_i) \ge 10(r - 1) \ge 10$ (hence $v_i(M) \ge 10$) for every active bidder $i$.
3. Whenever $k_{\mathrm{full}, -i} := |\{j \neq i : v_j(M) \ge 10\}| = 1$ (unique $j_0 \neq i$), $H_i^{\mathrm{full}}(v_{-i}) = v_{j_0}(M) \ge 10$ is uniquely attained at $e^{(j_0)}(M)$, and for every $S \neq \emptyset$, the Region II VCG menu price satisfies $p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) \ge 10$ (if $S = M$, price equals $H_i^{\mathrm{full}} = v_{j_0}(M) \ge 10$; if $\emptyset \subsetneq S \subsetneq M$, $b \in A_{\mathrm{full}}$ has another active bidder $j \neq i$, and transferring $S$ from $i$ to $j$ gives $p_i^{\Gamma, \mathrm{II}} \ge 10$).

**Theorem 2 (`FE309.theorem2_gamma_disproof`).** *For every $n \ge 2$ and $m \ge 2$, Mechanism $\Gamma_n$ is deterministic, exact DSIC, IR, NPT, zero-empty-pay, strongly onto $A_{\mathrm{full}}$ on $\mathrm{int}(V_{\mathrm{mon}})^n$, exact ANB, exact Monotone Weak-IIA, and **not** a global affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$ (same 4-point Farkas certificate on $e^{(1)}(M)$ vs. $e^{(j)}(M)$ with additive $v_1(\{t\}) = x/m, v_j(\{t\}) = y/m, v_r(\{t\}) = 1/(10m)$). Its menu prices are globally continuous on $S \in \{\emptyset, M\}$—since $p_i^\Gamma(\cdot; \emptyset) \equiv 0$, while for $S = M$, $p_i^\Gamma(v_{-i}; M)$ equals $g_i^{-1}(\max_{j \neq i} g_j(v_j(M))) \to 10$ from $\{k_{\mathrm{full}, -i} = 0\}$ and satisfies $10 + \varepsilon_t \le H_i^{\mathrm{full}}(v_{-i}^{(t)}) \le 10 + (n - 1)\varepsilon_t \to 10$ from $\{k_{\mathrm{full}, -i} \ge 1\}$. By contrast, every proper nonempty bundle $\emptyset \subsetneq S \subsetneq M$ is unreachable on $\{k_{\mathrm{full}, -i} = 0\}$ (effective menu price $+\infty$) and jumps to a finite VCG price $p_i^{\Gamma, \mathrm{II}}(v_{-i}; S) \in [10, \infty)$ on $\{k_{\mathrm{full}, -i} \ge 1\}$.*

*(Complementary bossy constructions — Theorem 3, unformalized in Lean: if one drops ANB and Weak-IIA, even purely piecewise-VCG dead-zone rules—Mechanism $\mathrm{B}_n$ switching reserve prices $1 \leftrightarrow 2$ across $v_1(M) < 5 \le v_1(M) < 10 \le v_1(M)$ on $A$, and Mechanism $\mathrm{A}_n$ switching bidder weights $(w_2, w_3)$ between $(1, 1)$ and $(1, 2)$ on $A_{\mathrm{full}}$ for $n \ge 3$—already break global affine maximization while keeping DSIC, IR, NPT, strong interior surjectivity, and Player Decisiveness.)*

### 5. Structural boundaries: scale invariance, penalty removal, and monotonicity

Three structural perturbations reveal exactly why Mechanism $\Delta_n$ and Mechanism $\Gamma_n$ succeed and where their limits lie:

1. **Positive scale invariance ($f(\lambda v) = f(v)$ for all $\lambda > 0$) rules out all finite-threshold origin-shielding.**
   - *Concrete violation by $\Delta_n$:* Take $v \in \mathrm{int}(V_{\mathrm{mon}})^n$ additive with $v_1(\{1\}) = \frac{5}{2}$, $v_2(\{1\}) = 3$, and all other singleton values $\frac{1}{4}$. At $\lambda = 1$, $U_1 = \frac{3}{2}$ and $U_2 = 2$ give $k(v) = 0$ (Region I) and $g_1(\frac{3}{2}) = \frac{3}{2} > 1 = \phi_{\mathrm{PL}}(2) = g_2(2)$, so $f^\Delta(v) = e^{(1)}(\{1\})$ (bidder $1$ gets item $1$). Scaling by $\lambda = 100n$ yields $(\lambda v)_1(\{1\}) = 250n$, $(\lambda v)_2(\{1\}) = 300n$, and all other item values $25n$, so $k(\lambda v) = n \ge 2$ (Region II). Moving item $1$ to bidder $2$ increases the additive value sum by at least $300n - 250n = 50n$, strictly exceeding the maximum possible pairwise-penalty increase $10(n - 1) < 10n$; thus $1 \in f_2^\Delta(\lambda v)$ and $f^\Delta(\lambda v) \neq f^\Delta(v)$.
   - *General collapse of scale-invariant almost affine maximizers:* Suppose $f : V_{\mathrm{mon}}^n \to A$ is **both** scale-invariant and an *almost* affine maximizer—meaning there exist $(w, c) \in (\mathbb{R}_{\ge 0}^n \setminus \{0\}) \times \mathbb{R}^A$ and $K \ge 0$ such that $f(v) \in \arg\max_{a \in A}(\sum_i w_i v_i(a_i) + c_a)$ on the asymptotic cone $V_K^n := \{v \in \mathrm{int}(V_{\mathrm{mon}})^n : v_i(S) - v_i(T) > K \;\forall i, \forall T \subsetneq S\}$. Then for *every* $v \in \mathrm{int}(V_{\mathrm{mon}})^n$, $\delta(v) := \min_{i,\, T \subsetneq S}(v_i(S) - v_i(T)) > 0$, so every $\lambda > K/\delta(v)$ puts $\lambda v \in V_K^n$. Scale invariance yields
     $$\sum_{i=1}^n w_i v_i(f_i(v)) + \frac{c_{f(v)}}{\lambda} \;\ge\; \sum_{i=1}^n w_i v_i(a_i) + \frac{c_a}{\lambda} \qquad \forall a \in A,\; \forall \lambda > \frac{K}{\delta(v)}.$$
     Letting $\lambda \to +\infty$ gives $f(v) \in \arg\max_{a \in A} \sum_{i=1}^n w_i v_i(a_i)$ for all $v \in \mathrm{int}(V_{\mathrm{mon}})^n$: every scale-invariant almost affine maximizer is automatically a **global linear welfare maximizer** ($c_a \equiv 0$). Thus deciding whether onto + DSIC + scale invariance (without Weak-IIA/ANB) forces global linear welfare maximization is directly tied to the open asymptotic problem (Q2).
2. **Removing the pairwise penalty ($10 \mapsto 0$) immediately destroys DSIC and menu continuity.**
   Without the $-10\binom{\mathrm{act}(a)}{2}$ penalty in $\Phi$, Region II becomes unpenalized itemwise VCG $\Phi_0(a; v) = \sum_i (v_i(a_i) - |a_i|)$, and Lemma 1(3b)’s price floor $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$ collapses to $|S|$. Specifically, if $v_2$ is additive with $v_2(\{1\}) = 11$ and $\frac{1}{4}$ elsewhere ($U_2 = 10$, so $k_{-1} = 1$), $v_r(\{t\}) = \frac{1}{4}$ for $r \ge 3$, and bidder $1$ has true additive valuation $v_1(\{2\}) = 6$ and $\frac{1}{4}$ elsewhere ($U_1 = 5 < 10$), truthful reporting puts $k = 1$ (Region I) and gives bidder $1$ bundle $\emptyset$ (utility $0$). Misreporting $v'_1(\{2\}) = 11$ ($U_1 = 10$) triggers Region II ($k = 2$) where bidder $2$ takes item $1$ and bidder $1$ takes item $2$ with zero conflict at VCG payment $p_1 = 10 - (20 - 11) = 1$, earning true utility $6 - 1 = 5 > 0$. Both DSIC and menu continuity across $U_2 = 10$ (where the price of $\{2\}$ drops from $11$ to $1$) fail.
3. **Role of monotonicity ($V_{\mathrm{mon}}$) on $A_{\mathrm{full}}$ vs. $A$.**
   In Mechanism $\Gamma_n$ on complete allocations $A_{\mathrm{full}}$, Lemma 2(1) uses monotonicity ($v_j(a_j \cup a_i) \ge v_j(a_j)$) to ensure that transferring a bundle from bidder $i$ to bidder $j$ never reduces $v_j$. If monotonicity is dropped (allowing normalized valuations $v_i(\emptyset) = 0$ with negative marginal values, i.e., "bads"), Lemma 2, DSIC, and (for $n = 2$) NPT all fail: take $v_2(\{1\}) = 25$, $v_2(M) = 10$, and $v_2(S) = 0$ otherwise ($v_2(M) - v_2(\{1\}) = -15 < -10$, $k_{\mathrm{full}, -1} = 1$), $v_r \equiv 0$ ($r \ge 3$), and bidder $1$ with true $v_1(S) = 5 \cdot \mathbf{1}[M \setminus \{1\} \subseteq S]$ ($v_1(M) = 5 < 10$). Truthfully, bidder $1$ gets $(\emptyset, 0)$ in Region I; misreporting $v'_1(S) = 10 \cdot \mathbf{1}[M \setminus \{1\} \subseteq S]$ triggers Region II where $(M \setminus \{1\}, \{1\}, \emptyset, \dots, \emptyset)$ uniquely maximizes $\Phi_{\mathrm{full}}$ at $10 + 25 - 10 = 25$, charging bidder $1$ payment $p_1^\Gamma = 10 - 15 = -5 < 0$ (for $n = 2$, utility $10 > 0$, breaking both NPT and DSIC) or $p_1^\Gamma = 15 - 15 = 0 < 10$ (for $n \ge 3$, utility $5 > 0$, breaking DSIC). By contrast, on $A$ (free disposal allowed), Lemma 1 drops $a_i$ to $\emptyset$ without transferring it to any $j \neq i$, so Mechanism $\Delta_n$ retains DSIC, IR, NPT, ANB, Monotone Weak-IIA, and non-affineness even if monotonicity on $2^M \setminus \{\emptyset\}$ is dropped (keeping $v_i(\emptyset) = 0$).

---

## Lean 4 formalization

Formalized end-to-end in `5,283` lines of Lean `4.36.0` (standard axioms `[propext, Classical.choice, Quot.sound]` only, double `leanchecker` replay passed, independent scope review `ACCEPT`, zero escape hatches). Every piece—including bitmask/lexicographic tie-breaking (`bundleOrd`, `revFinOrd`, `allocOrd`, `fullAllocOrd`), $\phi_{\mathrm{PL}}$, Lemma 1, all 7 parts of Theorem 1 (`theorem1_part1_dsic_ir_npt`–`theorem1_part7_not_affine`), Lemma 2, and all 6 parts of Theorem 2—is proved from scratch inside [Solution.lean](lean/Solution.lean). Headline theorems:

```lean
theorem fe309_disproof {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    ∃ (f : Profile n m → Alloc n m) (p : Profile n m → Fin n → ℝ)
      (menu : Profile n m → Fin n → Finset (Fin m) → ℝ),
      IsDSIC Alloc.bundle f p ∧ IsIR Alloc.bundle f p ∧ IsNPT p ∧
      ZeroEmptyPay Alloc.bundle f p ∧ IsOnto f ∧ StronglyOntoInt f ∧
      IsANB Alloc.bundle f ∧ IsMonotoneWeakIIA Alloc.bundle f ∧
      IsPlayerDecisive Alloc.bundle f ∧ MenuIndep menu ∧
      (∀ v, ProfileVMon v → ∀ i, p v i = menu v i ((f v).bundle i)) ∧
      (∀ v, ProfileVMon v → ∀ i S, v i S - menu v i S ≤ v i ((f v).bundle i) - p v i) ∧
      (∀ i S, MenuContinuousAt menu i S) ∧
      ¬ IsGlobalAffineMaximizer Alloc.bundle f

theorem theorem2_gamma_disproof {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (f : Profile n m → FullAlloc n m) (p : Profile n m → Fin n → ℝ)
      (menu : Profile n m → Fin n → Finset (Fin m) → ℝ),
      IsDSIC fullBundle f p ∧ IsIR fullBundle f p ∧ IsNPT p ∧
      ZeroEmptyPay fullBundle f p ∧ IsOnto f ∧ StronglyOntoInt f ∧
      IsANB fullBundle f ∧ IsMonotoneWeakIIA fullBundle f ∧
      MenuIndep menu ∧
      (∀ v, ProfileVMon v → ∀ i, p v i = menu v i (fullBundle (f v) i)) ∧
      (∀ v, ProfileVMon v → ∀ i S, (S = ∅ ∨ S = Finset.univ) →
        v i S - menu v i S ≤ v i (fullBundle (f v) i) - p v i) ∧
      (∀ i S, S = ∅ ∨ S = Finset.univ → MenuContinuousAt menu i S) ∧
      ¬ IsGlobalAffineMaximizer fullBundle f
```

[Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md) · Human review pending
