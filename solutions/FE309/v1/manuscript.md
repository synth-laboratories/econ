# FE-309 · Roberts’ Theorem on the Full Monotone Combinatorial Domain

## 1. Problem Statement

We study Roberts’ characterization of dominant-strategy incentive-compatible (DSIC) deterministic combinatorial auctions on the full domain of normalized monotone valuations, matching 309.md verbatim:

- **Environment.** A combinatorial auction with $n \ge 2$ bidders and a finite set $M = \{1, \dots, m\}$ of $m \ge 3$ heterogeneous indivisible items. Let
  $$A := \bigl\{ a = (a_1, \dots, a_n) \in (2^M)^n \;:\; a_i \cap a_j = \emptyset \;\; \forall i \neq j \bigr\}$$
  denote the finite set of all $|A| = (n+1)^m$ feasible allocations (items may remain unallocated). We also consider the restricted set of *complete allocations* $A_{\mathrm{full}} := \{ a \in A : \bigcup_{i=1}^n a_i = M \}$ ($|A_{\mathrm{full}}| = n^m$, no unallocated items).
- **Monotone Valuation Domain.** Each bidder $i \in \{1, \dots, n\}$ privately holds a normalized, monotone nondecreasing, no-externalities valuation $v_i : 2^M \to \mathbb{R}_{\ge 0}$ satisfying $v_i(\emptyset) = 0$ and $S \subseteq T \subseteq M \implies v_i(S) \le v_i(T)$. Let $V_{\mathrm{mon}}$ denote the full domain of all such valuations, and let
  $$\mathrm{int}(V_{\mathrm{mon}}) := \bigl\{ v_i \in V_{\mathrm{mon}} \;:\; S \subsetneq T \subseteq M \implies v_i(S) < v_i(T) \bigr\}$$
  denote the subset of strictly monotone valuations.
- **Deterministic Direct Mechanisms & DSIC.** A deterministic direct combinatorial auction $(f, p_1, \dots, p_n)$ consists of an allocation rule $f : V_{\mathrm{mon}}^n \to A$ and real payment rules $p_1, \dots, p_n : V_{\mathrm{mon}}^n \to \mathbb{R}$. It is *dominant-strategy incentive-compatible (DSIC)* if for every bidder $i \in \{1, \dots, n\}$, every $v_i, v'_i \in V_{\mathrm{mon}}$, and every $v_{-i} \in V_{\mathrm{mon}}^{n-1}$,
  $$v_i(f_i(v_i, v_{-i})) - p_i(v_i, v_{-i}) \;\ge\; v_i(f_i(v'_i, v_{-i})) - p_i(v'_i, v_{-i}).$$
  It is *onto $A$* if for every $a \in A$, there exists $v \in V_{\mathrm{mon}}^n$ with $f(v) = a$. No auxiliary axioms (such as weak independence of irrelevant alternatives, player decisiveness, or allocation non-bossiness) are imposed.
- **Affine Maximizers.** An allocation rule $f : V_{\mathrm{mon}}^n \to A$ is an *affine maximizer* if there exist nonnegative real weights $w_1, \dots, w_n \ge 0$, not all zero, and real constants $(c_a)_{a \in A}$ such that for every profile $v \in \mathrm{int}(V_{\mathrm{mon}})^n$,
  $$f(v) \;\in\; \arg\max_{a \in A} \left( \sum_{i=1}^n w_i v_i(a_i) + c_a \right).$$
- **Question (FE-309).** For every $n \ge 2$ and $m \ge 3$, must every onto deterministic DSIC allocation rule $f : V_{\mathrm{mon}}^n \to A$ be an affine maximizer, or does there exist a pair $(n, m)$ with $n \ge 2, m \ge 3$ and an onto deterministic DSIC allocation rule on $V_{\mathrm{mon}}^n$ that is not an affine maximizer?

---

## 2. Verdict

**Verdict: `disproof` (unconditional, for every pair $(n, m)$ with $n \ge 2$ and $m \ge 1$ — in particular every $n \ge 2, m \ge 3$).**

The answer is **no**: for *every* $n \ge 2$ and *every* $m \ge 1$ (hence every $n \ge 2, m \ge 3$), there exists an explicit, closed-form, deterministic, onto, DSIC combinatorial auction on $V_{\mathrm{mon}}^n$ that is **not** an affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$.

Strikingly, our primary counterexample family (**Mechanism $\Delta_n$**, Theorem 1) demonstrates that Roberts’ global affine-maximizer characterization on $V_{\mathrm{mon}}^n$ fails **even if every standard auxiliary axiom in the literature is simultaneously reinstated**:
1. Exact **DSIC** on all of $V_{\mathrm{mon}}^n$, together with **ex-post individual rationality (IR)**, **no positive transfers ($p_i \ge 0$)**, and **zero payment for the empty bundle** ($f_i(v) = \emptyset \implies p_i(v) = 0$);
2. **Strong surjectivity onto $A$ on $\mathrm{int}(V_{\mathrm{mon}})^n$**: every feasible allocation $a \in A$ is the strict unique outcome on a nonempty open ball in $\mathrm{int}(V_{\mathrm{mon}})^n$;
3. Exact **Allocation Non-Bossiness (ANB)** everywhere on $V_{\mathrm{mon}}^n$;
4. Exact **Monotone Weak-IIA** (strictly stronger than both Value-Agreement IIA and Lavi–Mu'alem–Nisan’s Difference-Agreement Weak-IIA) everywhere on $V_{\mathrm{mon}}^n$;
5. Full **Player Decisiveness** (consumer sovereignty: for every bidder $i$, every $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and every bundle $S \subseteq M$, there exists $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ with $f_i(v_i, v_{-i}) = S$);
6. **Globally continuous menu prices** $v_{-i} \mapsto p_i(v_{-i}; S)$ on $V_{\mathrm{mon}}^{n-1}$ (piecewise-affine for $\phi = \phi_{\mathrm{PL}}$, or smooth on the single-winner interior for $\phi = \phi_{\mathrm{quad}}$).

**Why this occurs (the origin-shielding mechanism) and reconciliation with prior work.**
On an *unrestricted* selfish valuation domain (e.g., Roberts 1979; Nath and Sen 2015), valuations are unbounded below, so no additive outcome penalty can confine an entire open subcone of valuations to a single-winner regime. On the nonnegative monotone cone $V_{\mathrm{mon}}$, however, the lower bound $v_i(\emptyset) = 0 \le v_i(S)$ creates a **structural shield**: penalizing every pairwise co-allocation ($a_r \neq \emptyset \land a_s \neq \emptyset$) by a fixed constant $-10$ guarantees that whenever at most one bidder has net standalone surplus $U_i(v_i) = \max_{S \subseteq M}(v_i(S) - |S|) \ge 10$, no multi-bidder allocation can ever be optimal in the base VCG mechanism, and every nonempty bundle in the base VCG menu has price at least $|S| + 10$. Consequently, the single-winner corner $\{U_i < 10\}$ is completely decoupled from multi-bidder allocations, allowing the pairwise competition threshold $U_1(v_1) = U_j(v_j)$ on $[0, 10]^2$ to be deformed by *any* strictly increasing nonlinear bijection $\phi : [0, 10] \to [0, 10]$ with $\phi(0) = 0, \phi(10) = 10$ while preserving DSIC, ANB, Monotone Weak-IIA, Player Decisiveness, and menu continuity simultaneously.

This directly resolves a key conjecture of Lavi, Mu'alem, and Nisan (FOCS 2003): under Weak-IIA and decisiveness, they proved an *almost* affine maximizer characterization (agreement with an affine maximizer only above a finite valuation threshold $M_0$) and conjectured that the *"almost"* qualifier was merely an artifact of their proof technique. Mechanism $\Delta_n$ **refutes that conjecture**, proving that the *"almost"* qualifier is structurally unavoidable on $V_{\mathrm{mon}}^n$ — global affine maximization fails even with Monotone Weak-IIA, ANB, Player Decisiveness, IR, NPT, strong interior surjectivity, and globally continuous menus all in force. At the same time, because all mechanisms constructed here collapse to affine maximizers above valuation margin $K > 11$, they are *almost* affine maximizers; the distinct open problem of whether dropping Weak-IIA/ANB still forces *almost* affine maximization (or global affine maximization under scale invariance) remains open (see Section 6).

To map the complete structural landscape, we also establish two complementary counterexample families:
- **Mechanism $\Gamma_n$ (Theorem 2):** On *complete allocations* $A_{\mathrm{full}}$ (no unallocated items), for every $n \ge 2$ and $m \ge 2$, an explicit non-affine deterministic DSIC rule that is strongly onto $A_{\mathrm{full}}$ on $\mathrm{int}(V_{\mathrm{mon}})^n$ and satisfies IR, NPT, zero-empty-pay, ANB, Monotone Weak-IIA, and globally continuous menu prices on $S \in \{\emptyset, M\}$ (while proper nonempty bundles $\emptyset \subsetneq S \subsetneq M$ transition from $+\infty$ — unreachable on $\{k_{-i} = 0\}$ — to finite VCG prices on $\{k_{-i} \ge 1\}$).
- **Mechanisms $\mathrm{B}_n$ and $\mathrm{A}_n$ (Theorem 3):** Purely piecewise-VCG dead-zone bossy switching mechanisms (requiring no nonlinear $\phi$ at all): Mechanism $\mathrm{B}_n$ switches reserve prices on $A$ for all $n \ge 2, m \ge 1$, while Mechanism $\mathrm{A}_n$ switches actual *welfare weights* $(w_2, w_3)$ between $(1, 1)$ and $(1, 2)$ on $A_{\mathrm{full}}$ for all $n \ge 3, m \ge 1$ while satisfying Player Decisiveness on $\mathrm{int}(V_{\mathrm{mon}})^n$ over $A_{\mathrm{full}}$.

---

## 3. Main Theorems

Fix once and for all a total order $\prec$ on $2^M$ with $\emptyset$ strictly smallest (concretely, integer order on bitmasks $\sum_{j \in S} 2^{j-1}$), and extend $\prec$ to $A$ lexicographically on tuples $(a_1, \dots, a_n)$.

For any $n \ge 2, m \ge 1$, let $\phi : [0, 10] \to [0, 10]$ be any strictly increasing continuous bijection satisfying $\phi(0) = 0$, $\phi(10) = 10$, and $\phi(t) \neq t$ for some $t \in (0, 10)$ — specifically, our two canonical choices are:
$$\phi_{\mathrm{PL}}(t) := \begin{cases} \tfrac{1}{2} t & 0 \le t \le 4, \\ 2 + \tfrac{4}{3}(t - 4) & 4 < t \le 10, \end{cases} \qquad\text{and}\qquad \phi_{\mathrm{quad}}(t) := \frac{t^2}{10} \quad (0 \le t \le 10).$$
Extend $\phi$ to a strictly increasing continuous bijection $\tilde{\phi} : [0, \infty) \to [0, \infty)$ by setting $\tilde{\phi}(t) := t$ for all $t > 10$. Define score transforms $g_1(t) := t$ and $g_i(t) := \tilde{\phi}(t)$ for $i \in \{2, \dots, n\}$.

### Definition 1 (Mechanism $\Delta_n$ on $A$)
For each bidder $i \in \{1, \dots, n\}$ and valuation $v_i \in V_{\mathrm{mon}}$, define bidder $i$’s standalone surplus at unit item prices:
$$U_i(v_i) := \max_{S \subseteq M} \bigl(v_i(S) - |S|\bigr) \;\ge\; 0,$$
and let $k(v) := \bigl|\{i \in \{1, \dots, n\} : U_i(v_i) \ge 10\}\bigr|$. For every $a \in A$, let $\mathrm{act}(a) := |\{i : a_i \neq \emptyset\}|$ and define the pairwise-penalized VCG welfare objective
$$\Phi(a; v) := \sum_{i=1}^n \bigl(v_i(a_i) - |a_i|\bigr) - 10 \binom{\mathrm{act}(a)}{2}.$$
Define the deterministic mechanism $(f^\Delta, p_1^\Delta, \dots, p_n^\Delta)$ on $V_{\mathrm{mon}}^n$ by:
- **Region I ($k(v) \le 1$):**
  - If $\max_{1 \le i \le n} U_i(v_i) = 0$, set $f^\Delta(v) := (\emptyset, \dots, \emptyset)$ and $p_i^\Delta(v) := 0$ for all $i$.
  - Otherwise ($\max_i U_i(v_i) > 0$), let $i^* := \max \arg\max_{1 \le i \le n} g_i(U_i(v_i))$ (breaking ties in favor of the largest bidder index), and let $S^* \subseteq M \setminus \{\emptyset\}$ be the $\prec$-first maximizer of $v_{i^*}(S) - |S|$ over $S \subseteq M$. Allocate $f^\Delta_{i^*}(v) := S^*$ and $f^\Delta_j(v) := \emptyset$ for all $j \neq i^*$, with payments
    $$p^\Delta_{i^*}(v) := |S^*| + g_{i^*}^{-1}\!\left(\max_{j \neq i^*} g_j(U_j(v_j))\right), \qquad p^\Delta_j(v) := 0 \quad (j \neq i^*).$$
- **Region II ($k(v) \ge 2$):**
  - Let $a = f^\Delta(v)$ be the $\prec$-first maximizer of $\Phi(b; v)$ over $b \in A$, with VCG payments
    $$p^\Delta_i(v) := \max_{b \in A : b_i = \emptyset} \Phi(b; v) - \bigl(\Phi(a; v) - v_i(a_i)\bigr) \qquad (i = 1, \dots, n).$$

---

### Theorem 1 (Unconditional Disproof of FE-309 for All $n \ge 2, m \ge 1$, Even Under All Auxiliary Axioms)
*For every $n \ge 2$, every $m \ge 1$ (in particular every $n \ge 2, m \ge 3$), and every nonlinear bijection $\phi$ as above (including $\phi_{\mathrm{PL}}$ and $\phi_{\mathrm{quad}}$), Mechanism $\Delta_n = (f^\Delta, p_1^\Delta, \dots, p_n^\Delta)$ satisfies all of the following properties:*
1. *(Exact DSIC, IR, NPT, zero-empty-pay)* $(f^\Delta, p_1^\Delta, \dots, p_n^\Delta)$ is deterministic and DSIC on all of $V_{\mathrm{mon}}^n$, with $v_i(f^\Delta_i(v)) - p^\Delta_i(v) \ge 0$, $p^\Delta_i(v) \ge 0$, and $f^\Delta_i(v) = \emptyset \implies p^\Delta_i(v) = 0$ for all $i$ and all $v \in V_{\mathrm{mon}}^n$.
2. *(Strongly onto $A$ on $\mathrm{int}(V_{\mathrm{mon}})^n$)* For every feasible allocation $a \in A$, there exists an open ball $B_a \subseteq \mathrm{int}(V_{\mathrm{mon}})^n$ such that $f^\Delta(v) = a$ for all $v \in B_a$.
3. *(Exact Allocation Non-Bossiness)* For every bidder $i$, every $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and every $v_i, v'_i \in V_{\mathrm{mon}}$, $f^\Delta_i(v_i, v_{-i}) = f^\Delta_i(v'_i, v_{-i}) \implies f^\Delta(v_i, v_{-i}) = f^\Delta(v'_i, v_{-i})$.
4. *(Exact Monotone Weak-IIA)* For every $a \neq b \in A$ and every $v, v' \in V_{\mathrm{mon}}^n$, if $f^\Delta(v) = a$ and $v'_i(a_i) - v'_i(b_i) \ge v_i(a_i) - v_i(b_i)$ for all $i \in \{1, \dots, n\}$, then $f^\Delta(v') \neq b$. (In particular, $f^\Delta$ satisfies both Value-Agreement IIA and Difference-Agreement Weak-IIA.)
5. *(Full Player Decisiveness)* For every bidder $i$, every $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and every bundle $S \subseteq M$, there exists $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ such that $f^\Delta_i(v_i, v_{-i}) = S$.
6. *(Globally continuous menus)* For every bidder $i$ and every bundle $S \subseteq M$, the induced menu price $v_{-i} \mapsto p_i(v_{-i}; S)$ is finite and continuous everywhere on $V_{\mathrm{mon}}^{n-1}$.
7. *(Not an affine maximizer)* $f^\Delta$ is **not** an affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$: for $\phi_{\mathrm{PL}}$ (and for $\phi_{\mathrm{quad}}$), an explicit finite set of $4(n - 1)$ additive profiles in $\mathrm{int}(V_{\mathrm{mon}})^n$ admits an exact rational Farkas certificate proving that any $(w, c) \in \mathbb{R}_{\ge 0}^n \times \mathbb{R}^A$ rationalizing $f^\Delta$ on those $4(n-1)$ profiles must satisfy $w_1 = \dots = w_n = 0$.

---

### Theorem 2 (Complete-Allocation Disproof on $A_{\mathrm{full}}$ for All $n \ge 2, m \ge 2$)
*For every $n \ge 2$ and $m \ge 2$, define Mechanism $\Gamma_n = (f^\Gamma, p_1^\Gamma, \dots, p_n^\Gamma) : V_{\mathrm{mon}}^n \to A_{\mathrm{full}} \times \mathbb{R}^n$ using $k_{\mathrm{full}}(v) := |\{i : v_i(M) \ge 10\}|$ and $\Phi_{\mathrm{full}}(a; v) := \sum_{i=1}^n v_i(a_i) - 10 \binom{\mathrm{act}(a)}{2}$:*
- *Region I ($k_{\mathrm{full}}(v) \le 1$): allocate all items $M$ to $i^* := \max \arg\max_i g_i(v_i(M))$ at payment $p^\Gamma_{i^*}(v) := g_{i^*}^{-1}(\max_{j \neq i^*} g_j(v_j(M)))$, and give $\emptyset$ at payment $0$ to all $j \neq i^*$.*
- *Region II ($k_{\mathrm{full}}(v) \ge 2$): allocate the $\prec$-first maximizer $a \in A_{\mathrm{full}}$ of $\Phi_{\mathrm{full}}(b; v)$ with VCG payments $p^\Gamma_i(v) := \max_{b \in A_{\mathrm{full}} : b_i = \emptyset} \Phi_{\mathrm{full}}(b; v) - (\Phi_{\mathrm{full}}(a; v) - v_i(a_i))$.*

*Then Mechanism $\Gamma_n$ is deterministic, exact DSIC on $V_{\mathrm{mon}}^n$, ex-post IR, NPT, zero-empty-pay, strongly onto $A_{\mathrm{full}}$ on $\mathrm{int}(V_{\mathrm{mon}})^n$, exact Allocation Non-Bossy, exact Monotone Weak-IIA, has globally continuous menu prices on $S \in \{\emptyset, M\}$ (while proper nonempty bundles $\emptyset \subsetneq S \subsetneq M$ transition from $+\infty$ on $\{k_{-i} = 0\}$ to finite VCG prices on $\{k_{-i} \ge 1\}$), and is **not** an affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$.*

---

### Theorem 3 (Pure Piecewise-VCG Dead-Zone Bossy Switching Disproofs)
1. *(Price-switching Mechanism $\mathrm{B}_n$ on $A$, all $n \ge 2, m \ge 1$)* Partition $V_{\mathrm{mon}}^n$ solely by $v_1(M)$:
   - Regime A ($v_1(M) < 5$): $a_1 = \emptyset$, $p_1 = 0$, and $(a_2, \dots, a_n)$ maximizes $\sum_{i=2}^n (v_i(a_i) - |a_i|)$ with VCG payments.
   - Regime B ($5 \le v_1(M) < 10$): $a_1 = \emptyset$, $p_1 = 0$, and $(a_2, \dots, a_n)$ maximizes $\sum_{i=2}^n (v_i(a_i) - 2|a_i|)$ with VCG payments.
   - Regime C ($v_1(M) \ge 10$): maximize $\sum_{i=1}^n (v_i(a_i) - |a_i|) - 10 \cdot \mathbf{1}[a_1 \neq \emptyset]$ over $A$ with VCG payments.

   Then Mechanism $\mathrm{B}_n$ is deterministic, exact DSIC on $V_{\mathrm{mon}}^n$, IR, NPT, strongly onto $A$ on $\mathrm{int}(V_{\mathrm{mon}})^n$, fully Player-Decisive, uses only linear menus in every regime, and is **not** an affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$.
2. *(Weight-switching Mechanism $\mathrm{A}_n$ on $A_{\mathrm{full}}$, all $n \ge 3, m \ge 1$)* Partition $V_{\mathrm{mon}}^n$ by $v_1(M)$:
   - Regime A ($v_1(M) < 5$): $a_1 = \emptyset$, $p_1 = 0$, maximize $\sum_{i=2}^n v_i(a_i)$ over $\{a \in A_{\mathrm{full}} : a_1 = \emptyset\}$ with VCG payments.
   - Regime B ($5 \le v_1(M) < 10$): $a_1 = \emptyset$, $p_1 = 0$, maximize $v_2(a_2) + 2\sum_{i=3}^n v_i(a_i)$ over $\{a \in A_{\mathrm{full}} : a_1 = \emptyset\}$ with weighted-VCG payments.
   - Regime C ($v_1(M) \ge 10$): maximize $\sum_{i=1}^n v_i(a_i) - 10 \cdot \mathbf{1}[a_1 \neq \emptyset]$ over $A_{\mathrm{full}}$ with VCG payments.

   Then Mechanism $\mathrm{A}_n$ is deterministic, exact DSIC on $V_{\mathrm{mon}}^n$, IR, NPT, strongly onto $A_{\mathrm{full}}$ on $\mathrm{int}(V_{\mathrm{mon}})^n$, Player-Decisive on $\mathrm{int}(V_{\mathrm{mon}})^n$ (for every $v_{-i} \in \mathrm{int}(V_{\mathrm{mon}})^{n-1}$ and $S \subseteq M$, there exists $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ with $f_i(v_i, v_{-i}) = S$), and **not** an affine maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$.

---

## 4. Complete Proofs

### 4.1. Proof of Theorem 1 (Mechanism $\Delta_n$)

We first record a fundamental structural lemma for the pairwise-penalized VCG objective $\Phi$.

**Lemma 1 (Origin-Shielding Lemma for $\Phi$).**
*Let $v \in V_{\mathrm{mon}}^n$ and $a \in A$.*
1. *If $a$ has $\mathrm{act}(a) = r \ge 2$ active bidders and some active bidder $i$ satisfies $v_i(a_i) - |a_i| < 10(r - 1)$, then the allocation $a^{(-i)} \in A$ obtained by replacing $a_i$ with $\emptyset$ (leaving $a_j$ unchanged for $j \neq i$) satisfies $\Phi(a^{(-i)}; v) > \Phi(a; v)$.*
2. *Consequently, if $a \in \arg\max_{b \in A} \Phi(b; v)$ and $\mathrm{act}(a) = r \ge 2$, then $v_i(a_i) - |a_i| \ge 10(r - 1) \ge 10$ (and hence $U_i(v_i) \ge 10$) for every active bidder $i$ of $a$.*
3. *Fix any bidder $i \in \{1, \dots, n\}$ and any $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and let $k_{-i} := |\{j \neq i : U_j(v_j) \ge 10\}|$ and $H_i(v_{-i}) := \max_{b \in A : b_i = \emptyset} \Phi(b; v_{-i})$. If $k_{-i} = 1$ with unique $j_0 \neq i$ having $U_{j_0}(v_{j_0}) \ge 10$, then:*
   - *(a) $H_i(v_{-i}) = U_{j_0}(v_{j_0}) \ge 10$, and every $b \in \arg\max_{b \in A : b_i = \emptyset} \Phi(b; v_{-i})$ has $b_{j_0} \in \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)$ and $b_r = \emptyset$ for all $r \neq j_0$.*
   - *(b) For every $S \subseteq M \setminus \{\emptyset\}$, the Region II VCG menu price $p_i^{\mathrm{II}}(v_{-i}; S) := H_i(v_{-i}) - \max_{b \in A : b_i = S}(\Phi(b; v) - v_i(S))$ satisfies $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$.*

*Proof of Lemma 1.*
(1) Removing bidder $i$ reduces the active count from $r$ to $r - 1$, decreasing $\binom{\mathrm{act}}{2}$ by $r - 1$, so
$$\Phi(a^{(-i)}; v) - \Phi(a; v) = 10(r - 1) - \bigl(v_i(a_i) - |a_i|\bigr) > 0.$$
(2) Immediate from (1) by optimality of $a$.
(3a) Consider any $b \in A$ with $b_i = \emptyset$. If $\mathrm{act}(b) \ge 2$, at least one active bidder $r \neq j_0$ has $v_r(b_r) - |b_r| \le U_r(v_r) < 10 \le 10(\mathrm{act}(b) - 1)$, so by (1), dropping $r$ strictly increases $\Phi$. Repeating reduces strictly to an allocation with $\mathrm{act} \le 1$. Among allocations with $b_i = \emptyset$ and $\mathrm{act}(b) \le 1$, any allocation giving $T \neq \emptyset$ to $r \notin \{i, j_0\}$ scores $\le U_r(v_r) < 10 \le U_{j_0}(v_{j_0})$, and $(\emptyset, \dots, \emptyset)$ scores $0 < 10 \le U_{j_0}(v_{j_0})$. Thus the maximizers are precisely the single-bidder allocations giving $j_0$ an optimal bundle $T^* \in \arg\max_{T \neq \emptyset}(v_{j_0}(T) - |T|)$, achieving $H_i(v_{-i}) = U_{j_0}(v_{j_0}) \ge 10$.
(3b) Fix any $S \neq \emptyset$ and any $b \in A$ with $b_i = S$.
- If $b_j = \emptyset$ for all $j \neq i$, then $\Phi(b; v) - v_i(S) = -|S|$, so $H_i(v_{-i}) - (\Phi(b; v) - v_i(S)) = U_{j_0}(v_{j_0}) + |S| \ge 10 + |S|$.
- If $b$ has $s := \mathrm{act}(b) - 1 \ge 1$ active bidders other than $i$, let $b^{(-i)} \in A$ be obtained by setting $b_i \mapsto \emptyset$. Then $b^{(-i)}$ is feasible with $b^{(-i)}_i = \emptyset$, so $\Phi(b^{(-i)}; v_{-i}) \le H_i(v_{-i})$. Moreover,
  $$\Phi(b; v) - v_i(S) = \Phi(b^{(-i)}; v_{-i}) - |S| - 10 s \;\le\; H_i(v_{-i}) - |S| - 10,$$
  giving $H_i(v_{-i}) - (\Phi(b; v) - v_i(S)) \ge |S| + 10$.
Taking the minimum over all $b \in A$ with $b_i = S$ yields $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10$. $\square$

---

**Proof of Theorem 1(1) (Exact DSIC, IR, NPT, Zero-Empty-Pay).**
Fix any bidder $i \in \{1, \dots, n\}$ and any $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and let $k_{-i} := |\{j \neq i : U_j(v_j) \ge 10\}|$. We exhibit an explicit $v_i$-independent price menu $\{p_i(v_{-i}; S)\}_{S \subseteq M}$ with $p_i(v_{-i}; \emptyset) = 0$ and $p_i(v_{-i}; S) \ge 0$ for all $S$ such that for every $v_i \in V_{\mathrm{mon}}$, $(f^\Delta_i(v_i, v_{-i}), p^\Delta_i(v_i, v_{-i}))$ attains $\max_{S \subseteq M} (v_i(S) - p_i(v_{-i}; S))$ (by the Taxation Principle, this implies DSIC, ex-post IR since $v_i(\emptyset) - 0 = 0$, NPT, and zero-empty-pay simultaneously):

- **Case 1 ($k_{-i} = 0$):** For every $v_i \in V_{\mathrm{mon}}$, $k(v_i, v_{-i}) \le 1$, so the mechanism is always in Region I. Set $M_{-i} := \max_{j \neq i} g_j(U_j(v_j)) \in [0, 10)$ and $\tau_i := g_i^{-1}(M_{-i}) \in [0, 10)$. Define menu prices $p_i(v_{-i}; \emptyset) := 0$ and $p_i(v_{-i}; S) := |S| + \tau_i > 0$ for all $S \neq \emptyset$. For any $v_i \in V_{\mathrm{mon}}$:
  $$\max_{S \neq \emptyset} \bigl(v_i(S) - p_i(v_{-i}; S)\bigr) = \max_{S \neq \emptyset} \bigl(v_i(S) - |S|\bigr) - \tau_i.$$
  - If $U_i(v_i) > \tau_i$ (equivalently $g_i(U_i(v_i)) > M_{-i}$), then $U_i(v_i) > 0$, bidder $i$ strictly wins Region I with $S^* \in \arg\max_{S \neq \emptyset}(v_i(S) - |S|)$ and pays $|S^*| + \tau_i = p_i(v_{-i}; S^*)$, attaining utility $U_i(v_i) - \tau_i > 0$.
  - If $U_i(v_i) = \tau_i$ (equivalently $g_i(U_i(v_i)) = M_{-i}$), both $S^*$ (at price $|S^*| + \tau_i$) and $\emptyset$ (at price $0$) yield exact utility $0$, so whichever outcome Region I tie-breaking selects maximizes $v_i(S) - p_i(v_{-i}; S)$.
  - If $U_i(v_i) < \tau_i$ (equivalently $g_i(U_i(v_i)) < M_{-i}$), then every $S \neq \emptyset$ gives strictly negative utility $< 0$, and Region I allocates $f^\Delta_i = \emptyset$ at payment $p^\Delta_i = 0$.

- **Case 2 ($k_{-i} = 1$, unique $j_0 \neq i$ with $U_{j_0}(v_{j_0}) \ge 10$):** Define the menu prices to be the Region II VCG menu $p_i(v_{-i}; S) := p_i^{\mathrm{II}}(v_{-i}; S)$ for all $S \subseteq M$. Note that $p_i^{\mathrm{II}}(v_{-i}; \emptyset) = H_i(v_{-i}) - H_i(v_{-i}) = 0$, and by Lemma 1(3b), $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| + 10 > 0$ for every $S \neq \emptyset$.
  - If $U_i(v_i) < 10$: then $k(v_i, v_{-i}) = 1$ (Region I), where $g_{j_0}(U_{j_0}(v_{j_0})) = U_{j_0}(v_{j_0}) \ge 10 > g_i(U_i(v_i))$, so Region I allocates $f^\Delta_i = \emptyset$ and charges $p^\Delta_i = 0$. Meanwhile, for every $S \neq \emptyset$,
    $$v_i(S) - p_i^{\mathrm{II}}(v_{-i}; S) \;\le\; \bigl(v_i(S) - |S|\bigr) - 10 \;\le\; U_i(v_i) - 10 \;<\; 0 = v_i(\emptyset) - p_i^{\mathrm{II}}(v_{-i}; \emptyset).$$
    Hence $(\emptyset, 0)$ is the strict global maximizer of the menu $p_i^{\mathrm{II}}(v_{-i}; \cdot)$.
  - If $U_i(v_i) \ge 10$: then $k(v_i, v_{-i}) = 2$ (Region II), where $a = f^\Delta(v)$ maximizes $\Phi(b; v) = v_i(b_i) + (\Phi(b; v) - v_i(b_i))$ over all $b \in A$, and the VCG payment satisfies
    $$p^\Delta_i(v) = H_i(v_{-i}) - \bigl(\Phi(a; v) - v_i(a_i)\bigr) = p_i^{\mathrm{II}}(v_{-i}; a_i)$$
    (since fixing $b_i = a_i$, $a$ maximizes $\Phi(b; v) - v_i(a_i)$ over $\{b \in A : b_i = a_i\}$). Thus $a_i$ maximizes $v_i(S) - p_i^{\mathrm{II}}(v_{-i}; S)$ over all $S \subseteq M$.

- **Case 3 ($k_{-i} \ge 2$):** For every $v_i \in V_{\mathrm{mon}}$, $k(v_i, v_{-i}) \ge 2$, so the mechanism is always in Region II (standard VCG with objective $\Phi$), with menu prices $p_i^{\mathrm{II}}(v_{-i}; S)$. For $S = \emptyset$, $p_i^{\mathrm{II}}(v_{-i}; \emptyset) = 0$. For any $S \neq \emptyset$ and any $b \in A$ with $b_i = S$, setting $b_i \mapsto \emptyset$ gives a feasible $b^{(-i)}$ with $b^{(-i)}_i = \emptyset$ and
  $$\Phi(b^{(-i)}; v_{-i}) - \bigl(\Phi(b; v) - v_i(S)\bigr) = |S| + 10 \cdot \mathrm{act}(b^{(-i)}) \;\ge\; |S| \;\ge\; 1,$$
  so $p_i^{\mathrm{II}}(v_{-i}; S) \ge |S| > 0$.

Thus DSIC, IR, NPT, and zero-empty-pay hold universally on $V_{\mathrm{mon}}^n$. $\square$

---

**Proof of Theorem 1(2) (Strongly Onto $A$ on $\mathrm{int}(V_{\mathrm{mon}})^n$).**
Fix any $a = (a_1, \dots, a_n) \in A$ and let $r := \mathrm{act}(a)$.
- If $r = 0$ ($a = (\emptyset, \dots, \emptyset)$): set every $v_i$ additive with $v_i(\{j\}) = \frac{1}{2}$ for all $j \in M$. Then $v \in \mathrm{int}(V_{\mathrm{mon}})^n$ and $v_i(S) - |S| = -\frac{1}{2}|S| < 0$ for all $S \neq \emptyset$, so $U_i(v_i) = 0$ strictly on a small open ball around $v$, giving $f^\Delta = (\emptyset, \dots, \emptyset)$ on that ball.
- If $r = 1$ (unique active bidder $i$ with $a_i \neq \emptyset$): set $v_i$ additive with $v_i(\{j\}) = 5$ for $j \in a_i$ and $v_i(\{j\}) = \frac{1}{2}$ for $j \notin a_i$; for every $r' \neq i$, set $v_{r'}$ additive with $v_{r'}(\{j\}) = \frac{1}{2}$ for all $j \in M$. Then $v \in \mathrm{int}(V_{\mathrm{mon}})^n$, $U_i(v_i) = 4|a_i| \ge 4 > 0$, $U_{r'}(v_{r'}) = 0 < 10$ for all $r' \neq i$, so $k(v) \le 1$ (Region I; even if $4|a_i| \ge 10$, still $k(v) = 1$, and perturbing $5$ to $5 + \varepsilon$ avoids $U_i = 10$ if needed — note $4|a_i|$ is never $10$ since $4 \nmid 10$!). Thus $i$ strictly wins Region I with unique optimal bundle $a_i$, and every valuation in a small open ball around $v$ gives $f^\Delta = a$.
- If $r \ge 2$: for each active bidder $i$ ($a_i \neq \emptyset$), set $v_i$ additive with $v_i(\{j\}) = 100n$ for $j \in a_i$ and $v_i(\{j\}) = \frac{1}{4}$ for $j \notin a_i$; for each inactive bidder $i$ ($a_i = \emptyset$), set $v_i$ additive with $v_i(\{j\}) = \frac{1}{4}$ for all $j \in M$. Then $v \in \mathrm{int}(V_{\mathrm{mon}})^n$, $U_i(v_i) = (100n - 1)|a_i| \ge 99n > 10$ for all $r \ge 2$ active bidders, and $U_i(v_i) = 0$ for inactive bidders, so $k(v) = r \ge 2$ (Region II). For any $b \in A \setminus \{a\}$:
  - Any inactive bidder of $a$ receiving $b_i \neq \emptyset$ contributes $-\frac{3}{4}|b_i| < 0$ plus extra penalties;
  - Any item $j \in a_i$ not given to $i$ loses at least $(100n - 1) - \frac{1}{4} = 100n - \frac{5}{4}$, whereas dropping bidder $i$ completely saves at most $10(r - 1) < 10n$ in pairwise penalties;
  - Any item $j \notin \bigcup_t a_t$ given to any bidder changes $\Phi$ by $-\frac{3}{4} < 0$.
  Hence $\Phi(a; v) > \Phi(b; v)$ strictly for every $b \neq a$, so $f^\Delta = a$ on an open ball in $\mathrm{int}(V_{\mathrm{mon}})^n$. $\square$

---

**Proof of Theorem 1(3) (Exact Allocation Non-Bossiness).**
Fix any bidder $i$, any $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and any $v_i, v'_i \in V_{\mathrm{mon}}$ with $f^\Delta_i(v_i, v_{-i}) = f^\Delta_i(v'_i, v_{-i}) = S$. Let $k_{-i} := |\{j \neq i : U_j(v_j) \ge 10\}|$.
- If $k_{-i} = 0$: both profiles are in Region I. If $S \neq \emptyset$, then $i$ wins in both, so all $j \neq i$ receive $\emptyset$. If $S = \emptyset$, then $i$ does not win in either; the winner (if $\max_{j \neq i} U_j(v_j) > 0$) is $j^* = \max \arg\max_{j \neq i} g_j(U_j(v_j))$ receiving the $\prec$-first maximizer $S^*_{j^*}(v_{j^*})$, which depends solely on $v_{-i}$.
- If $k_{-i} = 1$ (unique $j_0 \neq i$ with $U_{j_0}(v_{j_0}) \ge 10$):
  - If $S = \emptyset$: whenever $U_i < 10$ (Region I), $j_0$ uniquely wins the $\prec$-first maximizer $S^*_{j_0}(v_{j_0})$ and all other bidders receive $\emptyset$. Whenever $U_i \ge 10$ (Region II), by Lemma 1(3a) the maximizers of $\Phi(b; v)$ with $b_i = \emptyset$ are precisely the single-bidder allocations giving $j_0$ a maximizer of $v_{j_0}(T) - |T|$; because $\prec$ orders single-bidder allocations of $j_0$ in the same order as subsets $T \subseteq M$, the $\prec$-first maximizer is identically $S^*_{j_0}(v_{j_0})$ with all other bidders receiving $\emptyset$.
  - If $S \neq \emptyset$: both profiles must be in Region II (since Region I yields $f^\Delta_i = \emptyset$ whenever $k_{-i} = 1$). In Region II, with $b_i = S$ fixed, $\Phi(b; v) = (v_i(S) - |S|) + \Psi_S(b_{-i}; v_{-i})$ where $\Psi_S(b_{-i}; v_{-i}) := \sum_{j \neq i}(v_j(b_j) - |b_j|) - 10\binom{\mathrm{act}(b_{-i}) + 1}{2}$ depends solely on $S$ and $v_{-i}$. Because $\prec$ is lexicographic on $(b_1, \dots, b_n)$, fixing $b_i = S$ preserves the relative order of $b_{-i}$, so the $\prec$-first maximizer $b_{-i}$ depends solely on $S$ and $v_{-i}$.
- If $k_{-i} \ge 2$: both profiles are in Region II, and the same lexicographic-separability argument applies. $\square$

---

**Proof of Theorem 1(4) (Exact Monotone Weak-IIA).**
Suppose for contradiction that $a \neq b \in A$ and $v, v' \in V_{\mathrm{mon}}^n$ satisfy $f^\Delta(v) = a$, $f^\Delta(v') = b$, and
$$v'_i(a_i) - v'_i(b_i) \;\ge\; v_i(a_i) - v_i(b_i) \qquad \forall i \in \{1, \dots, n\}. \tag{$\star$}$$
Write $e_0 := (\emptyset, \dots, \emptyset)$, and write $e^{(i)}(S)$ for the allocation giving $S \neq \emptyset$ to $i$ and $\emptyset$ to all $j \neq i$. Note that under our lexicographic order $\prec$ with $\emptyset$ smallest, $e^{(j)}(T) \prec e^{(i)}(S)$ whenever $i < j$ ($S, T \neq \emptyset$), matching Region I’s largest-index tie-breaker.

- **Case 1 ($v, v'$ both in Region II):** Summing $(\star)$ over $i = 1, \dots, n$ yields
  $$\Phi(a; v') - \Phi(b; v') \;\ge\; \Phi(a; v) - \Phi(b; v) \;\ge\; 0,$$
  while optimality of $b$ at $v'$ gives $\Phi(a; v') - \Phi(b; v') \le 0$. Thus $\Phi(a; v) = \Phi(b; v)$ and $\Phi(a; v') = \Phi(b; v')$, so $f^\Delta(v) = a \implies a \prec b$ and $f^\Delta(v') = b \implies b \prec a$, contradiction.

- **Case 2 ($v, v'$ both in Region I):** Then $\mathrm{act}(a) \le 1$ and $\mathrm{act}(b) \le 1$.
  - If $a = e_0$ and $b = e^{(j)}(T)$: $(\star)$ for $j$ gives $-v'_j(T) \ge -v_j(T)$, so $v'_j(T) \le v_j(T) \le |T|$ (as $U_j(v_j) = 0$), contradicting $v'_j(T) - |T| = U_j(v'_j) > 0$. Symmetrically if $b = e_0$ and $a = e^{(i)}(S)$, $(\star)$ gives $v'_i(S) \ge v_i(S) > |S|$, contradicting $U_i(v'_i) = 0$.
  - If $a = e^{(i)}(S)$ and $b = e^{(i)}(T)$ (same active bidder $i$, $S \neq T$): $(\star)$ gives $v'_i(S) - v'_i(T) \ge v_i(S) - v_i(T) \ge |S| - |T|$, while $f^\Delta(v') = b$ gives $v'_i(T) - |T| \ge v'_i(S) - |S|$, forcing equality and contradicting consistent $\prec$-tie-breaking between $S$ and $T$.
  - If $a = e^{(i)}(S)$ and $b = e^{(j)}(T)$ ($i \neq j$): then $a_j = \emptyset$ and $b_i = \emptyset$, so $(\star)$ gives $v'_i(S) \ge v_i(S)$ and $v_j(T) \ge v'_j(T)$. Hence $U_i(v'_i) \ge v'_i(S) - |S| \ge v_i(S) - |S| = U_i(v_i)$ and $U_j(v_j) \ge v_j(T) - |T| \ge v'_j(T) - |T| = U_j(v'_j)$. By strict monotonicity of $g_i, g_j$:
    $$g_i(U_i(v'_i)) \;\ge\; g_i(U_i(v_i)) \;\ge\; g_j(U_j(v_j)) \;\ge\; g_j(U_j(v'_j)),$$
    where the middle inequality is strict if $i < j$, while $f^\Delta(v') = b$ requires $g_j(U_j(v'_j)) \ge g_i(U_i(v'_i))$ with strict inequality if $j < i$. Since $i \neq j$, one of the two inequalities is strict, contradiction.

- **Case 3 ($v$ in Region II, $v'$ in Region I):** Here $\mathrm{act}(b) \le 1$.
  - *Subcase 3a ($\mathrm{act}(a) \le 1$):* Since $k(v) \ge 2$, $\max_r U_r(v_r) \ge 10 > 0$, so $a \neq e_0$; thus $a = e^{(i)}(S)$ with $U_i(v_i) = v_i(S) - |S| \ge 10$. If $b = e_0$, $(\star)$ gives $U_i(v'_i) \ge v'_i(S) - |S| \ge 10 > 0$, contradicting $f^\Delta(v') = e_0$. If $b = e^{(i)}(T)$, $(\star)$ forces $v'_i(S) - |S| = v'_i(T) - |T|$ and $v_i(S) - |S| = v_i(T) - |T|$, contradicting consistent $\prec$-tie-breaking. If $b = e^{(j)}(T)$ ($j \neq i$), then $(\star)$ gives $U_i(v'_i) \ge U_i(v_i) \ge 10$ and $U_j(v'_j) \le U_j(v_j)$; in Region II, $f^\Delta(v) = e^{(i)}(S)$ gives $U_i(v_i) \ge U_j(v_j)$ (strictly if $i < j$ by $\prec$). Since $U_i(v_i) \ge 10$ implies $g_i(U_i(v_i)) = U_i(v_i) \ge 10$ and $g_j(t) \le \max(10, t)$ (with $g_j(t) < 10$ whenever $t < 10$), we get $g_i(U_i(v'_i)) \ge U_i(v_i) \ge g_j(U_j(v_j)) \ge g_j(U_j(v'_j))$ (strictly if $i < j$), contradicting $f^\Delta(v') = e^{(j)}(T)$.
  - *Subcase 3b ($\mathrm{act}(a) = r \ge 2$):* By Lemma 1(2), $v_i(a_i) - |a_i| \ge 10$ for every active bidder $i$ of $a$. For every active bidder $i$ of $a$ with $b_i = \emptyset$, $(\star)$ yields $v'_i(a_i) \ge v_i(a_i)$, hence $U_i(v'_i) \ge v'_i(a_i) - |a_i| \ge 10$.
    - If $b = e_0$, or $b = e^{(j)}(T)$ with $a_j = \emptyset$, or $r \ge 3$, then at least two active bidders $i$ of $a$ satisfy $b_i = \emptyset$, so $k(v') \ge 2$, contradicting that $v'$ is in Region I.
    - If $r = 2$ and $b = e^{(j)}(T)$ with $a_j \neq \emptyset$, let $i \neq j$ be the other active bidder of $a$. Then $b_i = \emptyset \implies U_i(v'_i) \ge 10$. Because $v'$ is in Region I ($k(v') \le 1$), we must have $U_j(v'_j) < 10$, whence $g_i(U_i(v'_i)) = U_i(v'_i) \ge 10 > g_j(U_j(v'_j))$, contradicting $f^\Delta(v') = e^{(j)}(T)$.

- **Case 4 ($v$ in Region I, $v'$ in Region II):** Here $\mathrm{act}(a) \le 1$.
  - *Subcase 4a ($\mathrm{act}(b) \le 1$):* Since $k(v') \ge 2$, $b = e^{(j)}(T)$ with $U_j(v'_j) = v'_j(T) - |T| \ge 10$. If $a = e_0$, $(\star)$ gives $U_j(v_j) \ge U_j(v'_j) \ge 10 > 0$, contradicting $f^\Delta(v) = e_0$. If $a = e^{(j)}(S)$, $(\star)$ contradicts consistent $\prec$-tie-breaking. If $a = e^{(i)}(S)$ ($i \neq j$), then $a_j = \emptyset \implies v_j(T) \ge v'_j(T) \implies U_j(v_j) \ge 10$; since $v$ is in Region I ($k(v) \le 1$), we must have $U_i(v_i) < 10$, giving $g_j(U_j(v_j)) = U_j(v_j) \ge 10 > g_i(U_i(v_i))$, contradicting $f^\Delta(v) = e^{(i)}(S)$.
  - *Subcase 4b ($\mathrm{act}(b) = r \ge 2$):* By Lemma 1(2), $v'_j(b_j) - |b_j| \ge 10$ for every active bidder $j$ of $b$. For every active bidder $j$ of $b$ with $a_j = \emptyset$, $(\star)$ gives $-v'_j(b_j) \ge -v_j(b_j)$, hence $U_j(v_j) \ge v_j(b_j) - |b_j| \ge 10$.
    - If $a = e_0$, or $a = e^{(i)}(S)$ with $b_i = \emptyset$, or $r \ge 3$, then at least two active bidders $j$ of $b$ satisfy $a_j = \emptyset$, so $k(v) \ge 2$, contradicting that $v$ is in Region I.
    - If $r = 2$ and $a = e^{(i)}(S)$ with $b_i \neq \emptyset$, the other active bidder $j \neq i$ of $b$ has $a_j = \emptyset \implies U_j(v_j) \ge 10$; since $v$ is in Region I, $U_i(v_i) < 10$, giving $g_j(U_j(v_j)) \ge 10 > g_i(U_i(v_i))$, contradicting $f^\Delta(v) = e^{(i)}(S)$. $\square$

---

**Proof of Theorem 1(5) (Full Player Decisiveness).**
Fix $i \in \{1, \dots, n\}$, $v_{-i} \in V_{\mathrm{mon}}^{n-1}$, and $S \subseteq M$.
- If $S = \emptyset$: take additive $v_i$ with $v_i(\{t\}) = \frac{1}{2}$ for all $t \in M$. Then $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ and $v_i(T) - |T| < 0$ for all $T \neq \emptyset$, so $f^\Delta_i(v_i, v_{-i}) = \emptyset$ in both Region I and Region II.
- If $S \neq \emptyset$: take additive $v_i$ with $v_i(\{t\}) = K$ for $t \in S$ and $v_i(\{t\}) = \frac{1}{4}$ for $t \notin S$, where $K := 10n + m + 10 + \sum_{r \neq i} v_r(M)$. Then $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ and $U_i(v_i) = (K - 1)|S| > 10$.
  - If $k_{-i} = 0$: we are in Region I with $g_i(U_i(v_i)) = U_i(v_i) > 10 > \max_{r \neq i} g_r(U_r(v_r))$, so bidder $i$ wins its unique optimal bundle $S$.
  - If $k_{-i} \ge 1$: we are in Region II. For any $b \in A$ with $b_i \neq S$: if $S \not\subseteq b_i$, transferring $S \setminus b_i$ to $i$ increases $\Phi$ by at least $(K - 1) - \sum_{r \neq i} v_r(M) - 10n > 0$; if $b_i \supsetneq S$, removing $b_i \setminus S$ from $i$ increases $\Phi$ by $\frac{3}{4}|b_i \setminus S| > 0$. Thus $f^\Delta_i(v_i, v_{-i}) = S$. $\square$

---

**Proof of Theorem 1(6) (Globally Continuous Menu Prices).**
Fix $i \in \{1, \dots, n\}$ and $S \subseteq M$. For $S = \emptyset$, $p_i(v_{-i}; \emptyset) \equiv 0$. For $S \neq \emptyset$:
- On $\{v_{-i} : k_{-i} = 0\}$, $p_i(v_{-i}; S) = |S| + g_i^{-1}(\max_{j \neq i} g_j(U_j(v_j)))$, which is continuous in $v_{-i}$.
- On $\{v_{-i} : k_{-i} \ge 1\}$, $p_i(v_{-i}; S) = p_i^{\mathrm{II}}(v_{-i}; S) = H_i(v_{-i}) - \max_{b_i = S}(\Phi(b; v) - v_i(S))$, a difference of finite maxima of affine functions of $v_{-i}$, hence continuous.
- Across the boundary $\max_{j \neq i} U_j(v_j) = 10$ between $k_{-i} = 0$ and $k_{-i} \ge 1$: let $v_{-i}^{(t)} \to v_{-i}$ with $\max_{j \neq i} U_j(v_j) = 10$. From the $k_{-i} = 0$ side, $g_i^{-1}(\max_{j \neq i} g_j(U_j)) \to g_i^{-1}(10) = 10$, so $p_i \to |S| + 10$. From the $k_{-i} \ge 1$ side, let $M_t := \max_{j \neq i} U_j(v_j^{(t)}) = 10 + \varepsilon_t$ ($\varepsilon_t \to 0^+$). First, the dropping-$i$ argument of Lemma 1(3b) holds for every $v_{-i}^{(t)}$ with $k_{-i} \ge 1$ (for $b = e^{(i)}(S)$, $H_i(v_{-i}^{(t)}) - (-|S|) \ge M_t + |S| \ge |S| + 10$; for any $b$ with $b_i = S$ and $s \ge 1$ other active bidders, $\Phi(b) - v_i(S) = \Phi(b^{(-i)}; v_{-i}^{(t)}) - |S| - 10s \le H_i(v_{-i}^{(t)}) - |S| - 10$), yielding the exact lower bound $p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \ge |S| + 10$. Second, for the upper bound, any $b$ with $b_i = \emptyset$ and $\mathrm{act}(b) = r \ge 2$ satisfies $\Phi(b; v_{-i}^{(t)}) \le r(10 + \varepsilon_t) - 10\binom{r}{2} = 10 - 5(r - 1)(r - 2) + r\varepsilon_t \le 10 + (n - 1)\varepsilon_t$, so $H_i(v_{-i}^{(t)}) \le 10 + (n - 1)\varepsilon_t$; together with $\max_{b_i = S}(\Phi(b) - v_i(S)) \ge \Phi(e^{(i)}(S)) - v_i(S) = -|S|$, this gives $p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \le |S| + 10 + (n - 1)\varepsilon_t$. Therefore $|S| + 10 \le p_i^{\mathrm{II}}(v_{-i}^{(t)}; S) \le |S| + 10 + (n - 1)\varepsilon_t \to |S| + 10$, matching continuously. $\square$

---

**Proof of Theorem 1(7) (Not an Affine Maximizer on $\mathrm{int}(V_{\mathrm{mon}})^n$).**
Suppose for contradiction that there exist $w_1, \dots, w_n \ge 0$, not all zero, and $(c_a)_{a \in A} \in \mathbb{R}^A$ such that $f^\Delta(v) \in \arg\max_{a \in A}(\sum_{i=1}^n w_i v_i(a_i) + c_a)$ for all $v \in \mathrm{int}(V_{\mathrm{mon}})^n$.

Fix any $j \in \{2, \dots, n\}$, and consider the two allocations $e_1 := e^{(1)}(\{1\})$ and $e_j := e^{(j)}(\{1\})$. For any $(x, y) \in (0, 10)^2$, define the strictly monotone additive profile $v^{(j)}(x, y) \in \mathrm{int}(V_{\mathrm{mon}})^n$ by:
- $v_1(\{1\}) = 1 + x$, $v_1(\{t\}) = \frac{1}{4}$ for $t \in M \setminus \{1\}$;
- $v_j(\{1\}) = 1 + y$, $v_j(\{t\}) = \frac{1}{4}$ for $t \in M \setminus \{1\}$;
- $v_r(\{t\}) = \frac{1}{4}$ for all $r \notin \{1, j\}$ and all $t \in M$.

Then $U_1 = x \in (0, 10)$, $U_j = y \in (0, 10)$, and $U_r = 0$ for all $r \notin \{1, j\}$, so $k(v^{(j)}(x, y)) = 0$ (Region I), and
$$f^\Delta\bigl(v^{(j)}(x, y)\bigr) = \begin{cases} e_1 & \text{if } x > \phi(y), \\ e_j & \text{if } x \le \phi(y). \end{cases}$$
- **General nonlinear $\phi$:** Since $w_1(1 + x) + c_{e_1} \ge w_j(1 + y) + c_{e_j}$ whenever $x > \phi(y)$ and the reverse holds whenever $x \le \phi(y)$, continuity gives
  $$w_1 \phi(y) - w_j y + (w_1 - w_j + c_{e_1} - c_{e_j}) = 0 \qquad \forall y \in (0, 10).$$
  Because $\phi(0) = 0, \phi(10) = 10$ and $\phi(y) \neq y$ for some $y_0 \in (0, 10)$ (by continuity extending to $[0, 10]$), evaluating at $y = 0$ gives $w_1 - w_j + c_{e_1} - c_{e_j} = 0$; evaluating at $y = 10$ gives $10(w_1 - w_j) = 0 \implies w_1 = w_j$; evaluating at $y = y_0$ gives $w_1(\phi(y_0) - y_0) = 0 \implies w_1 = w_j = 0$.
- **Explicit 4-profile rational Farkas certificate for $\phi = \phi_{\mathrm{PL}}$:** Evaluating at $(x, y) \in \{(\frac{11}{10}, 2), (\frac{9}{10}, 2), (\frac{21}{10}, 4), (\frac{59}{10}, 7)\}$ (where $\phi_{\mathrm{PL}}(2) = 1, \phi_{\mathrm{PL}}(4) = 2, \phi_{\mathrm{PL}}(7) = 6$) yields $f^\Delta = e_1, e_j, e_1, e_j$ respectively, giving the four linear inequalities:
  $$\begin{aligned}
  \tfrac{21}{10} w_1 - 3 w_j + (c_{e_1} - c_{e_j}) &\ge 0, & 3 w_j - \tfrac{19}{10} w_1 - (c_{e_1} - c_{e_j}) &\ge 0, \\
  \tfrac{31}{10} w_1 - 5 w_j + (c_{e_1} - c_{e_j}) &\ge 0, & 8 w_j - \tfrac{69}{10} w_1 - (c_{e_1} - c_{e_j}) &\ge 0.
  \end{aligned}$$
  Adding (1)+(4) and (2)+(3) eliminates $c_{e_1} - c_{e_j}$ to yield $25 w_j - 24 w_1 \ge 0$ and $6 w_1 - 10 w_j \ge 0$. Taking positive combinations:
  $$2(25 w_j - 24 w_1) + 5(6 w_1 - 10 w_j) = -18 w_1 \ge 0, \qquad (25 w_j - 24 w_1) + 4(6 w_1 - 10 w_j) = -15 w_j \ge 0.$$
  Since $w_1, w_j \ge 0$, this forces $w_1 = w_j = 0$. (For $\phi_{\mathrm{quad}}$, the four points $(\frac{5}{10}, 2), (\frac{3}{10}, 2), (\frac{17}{10}, 4), (\frac{63}{10}, 8)$ similarly give $30 w_j - 29 w_1 \ge 0$ and $7 w_1 - 10 w_j \ge 0$, whence $-8 w_1 \ge 0$ and $-80 w_j \ge 0$.)

Repeating for every $j \in \{2, \dots, n\}$ forces $w_1 = w_2 = \dots = w_n = 0$, contradicting that $(w_1, \dots, w_n)$ are not all zero. $\square$

---

### 4.2. Proof of Theorem 2 (Mechanism $\Gamma_n$ on $A_{\mathrm{full}}$)

The proof mirrors Theorem 1 with $U_i(v_i)$ replaced by $v_i(M)$, using monotonicity of $V_{\mathrm{mon}}$ when reassigning bundles instead of discarding them.

**Lemma 2 (Complete-Allocation Origin-Shielding Lemma).**
*For any $v \in V_{\mathrm{mon}}^n$ and any $a \in A_{\mathrm{full}}$ with $\mathrm{act}(a) = r \ge 2$:*
1. *Transferring $a_i$ from an active bidder $i$ to any other active bidder $j \neq i$ produces $a^{(i \to j)} \in A_{\mathrm{full}}$ with*
   $$\Phi_{\mathrm{full}}(a^{(i \to j)}; v) - \Phi_{\mathrm{full}}(a; v) = \bigl(v_j(a_j \cup a_i) - v_j(a_j)\bigr) - v_i(a_i) + 10(r - 1) \;\ge\; 10(r - 1) - v_i(a_i),$$
   *where $v_j(a_j \cup a_i) \ge v_j(a_j)$ holds by monotonicity of $v_j \in V_{\mathrm{mon}}$.*
2. *Hence every maximizer $a \in \arg\max_{b \in A_{\mathrm{full}}} \Phi_{\mathrm{full}}(b; v)$ with $\mathrm{act}(a) = r \ge 2$ satisfies $v_i(a_i) \ge 10(r - 1) \ge 10$ (so $v_i(M) \ge 10$) for every active bidder $i$ of $a$.*
3. *If $k_{-i} := |\{j \neq i : v_j(M) \ge 10\}| = 1$ with unique $j_0 \neq i$ having $v_{j_0}(M) \ge 10$, then $H^{\mathrm{full}}_i(v_{-i}) := \max_{b \in A_{\mathrm{full}} : b_i = \emptyset} \Phi_{\mathrm{full}}(b; v_{-i}) = v_{j_0}(M) \ge 10$ (uniquely attained at $e^{(j_0)}(M)$), and for every $S \subseteq M \setminus \{\emptyset\}$, the Region II VCG menu price $p_i^{\Gamma,\mathrm{II}}(v_{-i}; S) \ge 10$.*

*Proof.* (1)–(2) are immediate from monotonicity. For (3), any $b \in A_{\mathrm{full}}$ with $b_i = \emptyset$ and $\mathrm{act}(b) \ge 2$ has an active bidder $r \neq j_0$ with $v_r(b_r) \le v_r(M) < 10$, so transferring $b_r$ to another active bidder strictly increases $\Phi_{\mathrm{full}}$; among single-winner allocations $e^{(r)}(M)$ ($r \neq i$), $e^{(j_0)}(M)$ strictly uniquely maximizes $v_r(M)$. For any $b \in A_{\mathrm{full}}$ with $b_i = S \neq \emptyset$: if $S = M$, then $b = e^{(i)}(M)$ has $\Phi_{\mathrm{full}}(b) - v_i(M) = 0$, giving price $H^{\mathrm{full}}_i(v_{-i}) = v_{j_0}(M) \ge 10$; if $S \subsetneq M$, then $b$ has another active bidder $j \neq i$ (as $b \in A_{\mathrm{full}}$), and transferring $S$ from $i$ to $j$ yields $b^{(i \to j)} \in A_{\mathrm{full}}$ with $b^{(i \to j)}_i = \emptyset$ and $\Phi_{\mathrm{full}}(b^{(i \to j)}) \ge (\Phi_{\mathrm{full}}(b) - v_i(S)) + 10(\mathrm{act}(b) - 1) \ge (\Phi_{\mathrm{full}}(b) - v_i(S)) + 10$, hence $p_i^{\Gamma,\mathrm{II}}(v_{-i}; S) \ge 10$. $\square$

**Proof of Theorem 2.**
- *DSIC, IR, NPT, zero-empty-pay:* Identical three-case menu verification as Theorem 1(1), replacing $U_i(v_i)$ by $v_i(M)$ and Lemma 1 by Lemma 2: when $k_{-i} = 0$, Region I offers $\emptyset$ at price $0$ and $M$ at price $g_i^{-1}(\max_{j \neq i} g_j(v_j(M)))$ (and all proper $S \subsetneq M$ at $+\infty$); when $k_{-i} = 1$, Lemma 2(3) gives $p_i^{\Gamma,\mathrm{II}}(v_{-i}; S) \ge 10$ for all $S \neq \emptyset$, so $v_i(M) < 10 \implies v_i(S) - p_i^{\Gamma,\mathrm{II}}(v_{-i}; S) < 0$, matching Region I’s $(\emptyset, 0)$; when $k_{-i} \ge 2$, Region II is standard VCG with $p_i^{\Gamma,\mathrm{II}}(v_{-i}; S) \ge 0$ (for $S = M$, $H^{\mathrm{full}}_i \ge 0$; for $\emptyset \subsetneq S \subsetneq M$, transferring $S$ to another active bidder gives $p_i^{\Gamma,\mathrm{II}} \ge 10$).
- *Strongly onto $A_{\mathrm{full}}$ on $\mathrm{int}(V_{\mathrm{mon}})^n$:* For $a = e^{(i)}(M)$, set $v_i(\{t\}) = \frac{5}{m}$ and $v_r(\{t\}) = \frac{1}{m}$ for $r \neq i$ (Region I strictly outputs $e^{(i)}(M)$). For any $a \in A_{\mathrm{full}}$ with $\mathrm{act}(a) = r \ge 2$, set $v_i$ additive with $v_i(\{t\}) = 100n$ for $t \in a_i$ and $1$ for $t \notin a_i$ (for active $i$), and $v_i(\{t\}) = 1$ for inactive $i$. Then $k_{\mathrm{full}}(v) = r \ge 2$ (Region II) and $\Phi_{\mathrm{full}}(a; v) > \Phi_{\mathrm{full}}(b; v)$ strictly for every $b \in A_{\mathrm{full}} \setminus \{a\}$ (moving any item away from its owner in $a$ loses $100n - 1$, far exceeding the maximum penalty saving $10(r-1) < 10n$).
- *ANB, Monotone Weak-IIA, menu structure, and non-affineness:* ANB, Monotone Weak-IIA, and non-affineness follow identically line-by-line from Theorem 1(3)–(4) and (7), replacing $U_i(v_i)$ by $v_i(M)$ and $(e^{(1)}(\{1\}), e^{(j)}(\{1\}))$ by $(e^{(1)}(M), e^{(j)}(M))$ using additive profiles $v_1(\{t\}) = \frac{x}{m}$, $v_j(\{t\}) = \frac{y}{m}$, and $v_r(\{t\}) = \frac{1}{10m}$ for $r \notin \{1, j\}$. For menu prices: $p_i^\Gamma(v_{-i}; \emptyset) \equiv 0$ everywhere; for $S = M$, $p_i^\Gamma(v_{-i}; M) = g_i^{-1}(\max_{j \neq i} g_j(v_j(M)))$ on $\{k_{-i} = 0\}$ and $p_i^{\Gamma,\mathrm{II}}(v_{-i}; M) = H_i^{\mathrm{full}}(v_{-i})$ on $\{k_{-i} \ge 1\}$, both continuous on their domains and converging to $10$ across $\max_{j \neq i} v_j(M) = 10$ (since for $M_t := \max_{j \neq i} v_j^{(t)}(M) = 10 + \varepsilon_t$, $10 + \varepsilon_t \le H_i^{\mathrm{full}}(v_{-i}^{(t)}) \le 10 + (n - 1)\varepsilon_t \to 10$). By contrast, every proper nonempty bundle $\emptyset \subsetneq S \subsetneq M$ is unreachable on $\{k_{-i} = 0\}$ ($p_i^\Gamma(v_{-i}; S) = +\infty$) and transitions to a finite VCG price $p_i^{\Gamma,\mathrm{II}}(v_{-i}; S) \in 10, +\infty)$ on $\{k_{-i} \ge 1\}$. $\square$

---

### 4.3. Proof of Theorem 3 (Mechanisms $\mathrm{B}_n$ and $\mathrm{A}_n$)

**Proof of Theorem 3(1) (Mechanism $\mathrm{B}_n$ on $A$, all $n \ge 2, m \ge 1$).**
- *DSIC, IR, NPT:* For any bidder $i \ge 2$, fixing $v_{-i}$ fixes $v_1(M)$ and hence fixes the regime (A, B, or C); within each regime, $(f, p_2, \dots, p_n)$ is a standard VCG mechanism over $\{b \in A : b_1 = \emptyset\}$ (Regimes A, B) or $A$ (Regime C), hence DSIC, IR, and NPT. For bidder $1$, fix $v_{-1}$ and let $H_1^C(v_{-1}) := \max_{b \in A : b_1 = \emptyset} \sum_{j=2}^n (v_j(b_j) - |b_j|)$. In Regime C, any $a' = f(v'_1, v_{-1})$ with $a'_1 = \emptyset$ maximizes $\Phi_C$ over $\{b_1 = \emptyset\}$, giving $p_1 = 0$; any $a'$ with $a'_1 \neq \emptyset$ satisfies $p_1 = 10 + |a'_1| + (H_1^C(v_{-1}) - \sum_{j=2}^n (v_j(a'_j) - |a'_j|)) \ge 11$ (since $(\emptyset, a'_2, \dots, a'_n) \in A$). Thus when $v_1(M) < 10$, truthful reporting yields utility $0$, whereas deviating to Regime C yields either $0$ (if $a'_1 = \emptyset$) or $\le v_1(M) - 11 < -1 < 0$ (if $a'_1 \neq \emptyset$). When $v_1(M) \ge 10$, truthful reporting maximizes $\Phi_C(\cdot; v) - H_1^C(v_{-1}) \ge 0$, dominating any deviation into Regime A/B (utility $0$) or Regime C.
- *Strongly onto $A$ on $\mathrm{int}(V_{\mathrm{mon}})^n$ & Player Decisiveness:* For $a_1 \neq \emptyset$, take additive $v_1(\{t\}) = 100$ ($t \in a_1$) and $\frac{1}{4}$ ($t \notin a_1$) (Regime C), and $v_i(\{t\}) = 2$ ($t \in a_i$), $\frac{1}{4}$ ($t \notin a_i$) for $i \ge 2$. For $a_1 = \emptyset$, take $v_1(\{t\}) = \frac{1}{m}$ (Regime A) and the same $v_i$ for $i \ge 2$. Player decisiveness follows by setting $v_i(\{t\}) = K \gg 10 + m + \sum_{r \neq i} v_r(M)$ on $S$ and $\frac{1}{4}$ off $S$ (or $\frac{1}{4}$ everywhere for $S = \emptyset$).
- *Not an affine maximizer:* Fix any $k \in \{2, \dots, n\}$, and compare $b_0 := (\emptyset, \dots, \emptyset)$ against $b_k := e^{(k)}(\{1\})$ at $v_1^{(A)}(\{t\}) = \frac{1}{m}$ (Regime A) vs $v_1^{(B)}(\{t\}) = \frac{6}{m}$ (Regime B), with $v_k(\{1\}) = x \in \{\frac{3}{2}, \frac{7}{4}\}$ and all other singleton values $\frac{1}{4}$. In Regime A, $f = b_k \implies w_k x + c_{b_k} \ge c_{b_0}$; in Regime B, $f = b_0 \implies c_{b_0} \ge w_k x + c_{b_k}$. Hence $w_k x = c_{b_0} - c_{b_k}$ for both $x = \frac{3}{2}$ and $x = \frac{7}{4}$, forcing $w_k = 0$ for all $k \in \{2, \dots, n\}$. With $w_2 = \dots = w_n = 0$, compare $d_1 := e^{(1)}(\{1\})$ and $d_2 := e^{(2)}(\{1\})$ in Regime C with $v_1(\{1\}) = x \in \{20, 30\}$, $v_2(\{1\}) = z \in \{1, 100\}$, and all other singleton values $\frac{1}{4}$: at $z = 1$, $f = d_1 \implies w_1 x + c_{d_1} \ge c_{d_2}$; at $z = 100$, $f = d_2 \implies c_{d_2} \ge w_1 x + c_{d_1}$. Thus $w_1 x = c_{d_2} - c_{d_1}$ for $x \in \{20, 30\}$, forcing $w_1 = 0$, contradiction. $\square$

**Proof of Theorem 3(2) (Mechanism $\mathrm{A}_n$ on $A_{\mathrm{full}}$, all $n \ge 3, m \ge 1$).**
- *DSIC, IR, NPT:* For $i \ge 2$, the regime depends solely on $v_1(M)$, and each regime is a positive-weighted VCG mechanism. For bidder $1$ in Regime C, if $a'_1 \neq \emptyset$, transferring $a'_1$ to bidder $2$ produces $b' = (\emptyset, a'_2 \cup a'_1, a'_3, \dots, a'_n) \in A_{\mathrm{full}}$ with $\sum_{j=2}^n v_j(b'_j) \ge \sum_{j=2}^n v_j(a'_j)$ by monotonicity of $v_2 \in V_{\mathrm{mon}}$, hence $p_1 \ge 10$; thus when $v_1(M) < 10$, deviating into Regime C with $a'_1 \neq \emptyset$ yields $v_1(a'_1) - p_1 \le v_1(M) - 10 < 0$.
- *Strongly onto $A_{\mathrm{full}}$ & Player Decisiveness on $\mathrm{int}(V_{\mathrm{mon}})^n$:* For $a \in A_{\mathrm{full}}$ with $a_1 \neq \emptyset$, take additive $v_1$ with $100$ on $a_1$ and $1$ off $a_1$ (Regime C), and $v_i$ ($i \ge 2$) with $10$ on $a_i$ and $1$ off $a_i$; for $a_1 = \emptyset$, take $v_1(\{t\}) = \frac{1}{m}$ (Regime A) and the same $v_i$ ($i \ge 2$). For Player Decisiveness on $\mathrm{int}(V_{\mathrm{mon}})^n$: given any $v_{-i} \in \mathrm{int}(V_{\mathrm{mon}})^{n-1}$ and $S \subseteq M$, let $\delta := \min_{r \neq i, \, T \subsetneq T'} (v_r(T') - v_r(T)) > 0$. Setting $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ additive with $v_i(\{t\}) = 10 + 2\sum_{r \neq i} v_r(M) + 1$ for $t \in S$ and $v_i(\{t\}) = \frac{\delta}{4}$ for $t \notin S$ (or $v_1(\{t\}) = \min(\frac{1}{m}, \frac{\delta}{4})$ when $i = 1, S = \emptyset$) forces $f_i(v_i, v_{-i}) = S$: in every regime (including $i = 2$ in Regime B, where bidders $r \ge 3$ carry weight $2$), assigning all items of $S$ to $i$ strictly increases the weighted objective by at least $10 + 2\sum_{r \neq i} v_r(M) + 1 - 10 - 2\sum_{r \neq i} v_r(M) = 1 > 0$, while reassigning any item $t \notin S$ from $i$ to another bidder $j \in \{2, \dots, n\} \setminus \{i\}$ (which exists since $n \ge 3$ and leaves $b_1$ unchanged in Regime C) gains at least $\delta$ against a loss of at most $2 \cdot \frac{\delta}{4} = \frac{\delta}{2}$ at $i$. (On the degenerate boundary $v_{-i} \equiv 0$, no $v_i \in \mathrm{int}(V_{\mathrm{mon}})$ can avoid receiving $M$ in any VCG mechanism on $A_{\mathrm{full}}$.)
- *Not an affine maximizer:* For every $k \in \{3, \dots, n\}$, compare $e_2 := e^{(2)}(M)$ and $e_k := e^{(k)}(M)$ with additive $v_2(M) = x, v_k(M) = y$, and $v_r(M) = \frac{1}{10}$ ($r \notin \{1, 2, k\}$). At $(x, y) \in \{(3, 2), (30, 20)\}$, Regime A gives $e_2$ and Regime B gives $e_k$, forcing $3 w_2 - 2 w_k = c_{e_k} - c_{e_2} = 30 w_2 - 20 w_k \implies 3 w_2 = 2 w_k$. At $(x, y) \in \{(5, 4), (50, 40)\}$, Regime A gives $e_2$ and Regime B gives $e_k$, forcing $5 w_2 = 4 w_k$. Together, $w_2 = w_k = 0$ for all $k \in \{3, \dots, n\}$. Then Regime C on $(e^{(1)}(M), e^{(2)}(M))$ with $v_1(M) \in \{20, 30\}$ and $v_2(M) \in \{1, 100\}$ forces $w_1 = 0$, contradiction. $\square$

---

## 5. Verification Receipts

Every theorem, universal DSIC/IR/NPT/zero-empty-pay claim, universal Allocation Non-Bossiness claim, universal Monotone Weak-IIA claim, open-ball surjectivity witness, Player Decisiveness check, and non-affineness certificate (both Z3 `UNSAT` and solver-free exact `Fraction` Farkas certificates) is machine-verified by the self-contained script [verify.py.

Executing `PYTHONDONTWRITEBYTECODE=1 python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/white-whales-15/work/FE309/verify.py` exits with code `0` in `20.64s` and produces:

```text
=== FE-309 Exact Verification Suite ===

[1] Mechanism Delta-n (Main Disproof on full A: DSIC + Onto + ANB + Monotone Weak-IIA + Player Decisiveness)
  [PASS] Mechanism Delta-2 (n=2, m=3, |A|=27): end-to-end joint Region I+II Z3 proof of DSIC + IR + NPT + zero-empty-pay
  [PASS] Mechanism Delta-2 (n=2, m=3, |A|=27): universal Z3 proof of DSIC + IR + NPT + zero-empty-pay
  [PASS] Mechanism Delta-3 (n=3, m=2, |A|=16): universal Z3 proof of DSIC + IR + NPT + zero-empty-pay
  [PASS] Mechanism Delta-3 (n=3, m=3, |A|=64): universal Z3 proof of DSIC + IR + NPT + zero-empty-pay
  [PASS] Mechanism Delta-2 (n=2, m=2): universal Z3 proof of Monotone Weak-IIA (72 pairs) and ANB
  [PASS] Mechanism Delta-2 (n=2, m=3): universal Z3 proof of Monotone Weak-IIA (702 pairs) and ANB
  [PASS] Mechanism Delta-3 (n=3, m=1): universal Z3 proof of Monotone Weak-IIA (12 pairs) and ANB
  [PASS] Mechanism Delta-3 (n=3, m=2): universal Z3 proof of Monotone Weak-IIA (240 pairs) and ANB
  [PASS] Mechanism Delta-2 (PL, n=2, m=3): strongly onto 27/27 on int(V_mon)^2, non-affine UNSAT + exact Farkas certificate on 4 profiles
  [PASS] Mechanism Delta-2 (quad, n=2, m=3): strongly onto 27/27 on int(V_mon)^2, non-affine UNSAT + exact Farkas certificate on 4 profiles
  [PASS] Mechanism Delta-3 (PL, n=3, m=3): strongly onto 64/64 on int(V_mon)^3, non-affine UNSAT + exact Farkas certificate on 8 profiles
  [PASS] Mechanism Delta-3 (quad, n=3, m=3): strongly onto 64/64 on int(V_mon)^3, non-affine UNSAT + exact Farkas certificate on 8 profiles
  [PASS] Mechanism Delta-2 (PL, n=2, m=4): strongly onto 81/81 on int(V_mon)^2, non-affine UNSAT + exact Farkas certificate on 4 profiles
  [PASS] Mechanism Delta-2 (n=2, m=3): 300 randomized exact-Fraction DSIC/IR/NPT/ANB trials
  [PASS] Mechanism Delta-3 (n=3, m=3): 150 randomized exact-Fraction DSIC/IR/NPT/ANB trials

[2] Mechanism Gamma-n (Complete-Allocation Disproof on A_full: DSIC + Onto + ANB + Monotone Weak-IIA)
  [PASS] Mechanism Gamma-2 on A_full (n=2, m=3, |A_full|=8): strongly onto + non-affine UNSAT + universal Z3 DSIC/WIIA/ANB
  [PASS] Mechanism Gamma-3 on A_full (n=3, m=2, |A_full|=9): strongly onto + non-affine UNSAT + universal Z3 DSIC/WIIA/ANB
  [PASS] Mechanism Gamma-3 on A_full (n=3, m=3, |A_full|=27): strongly onto + non-affine UNSAT + universal Z3 DSIC/WIIA/ANB
  [PASS] Mechanism Gamma-2 on A_full (n=2, m=4, |A_full|=16): strongly onto + non-affine UNSAT

[3] Mechanisms Beta & Alpha (Pure Piecewise-VCG Bossy Switching)
  [PASS] Mechanism Beta (n=2, m=3 on A): onto 27/27 + universal Z3 DSIC + non-affine UNSAT
  [PASS] Mechanism Alpha (n=3, m=3 on A_full): onto 27/27 + universal Z3 DSIC + Player Decisiveness (incl. Regime B counterexample fix) + weight-switching non-affine UNSAT

ALL FE-309 VERIFICATION CHECKS PASSED in 20.64s!
```

---

## 6. Scope, Caveats, and Open Directions

1. **Exact resolution of FE-309.** Theorems 1–3 unconditionally resolve 309.md in the negative (`disproof`) for every $n \ge 2$ and every $m \ge 1$ (in particular all $n \ge 2, m \ge 3$), under both the specified allocation space $A$ (items may remain unallocated) and the restricted complete-allocation space $A_{\mathrm{full}}$ (no unallocated items).
2. **Global affine maximizers vs. *almost* affine maximizers (Lavi–Mu'alem–Nisan, FOCS 2003).** Notice that all four constructions ($\Delta_n, \Gamma_n, \mathrm{B}_n, \mathrm{A}_n$) exploit the lower-bound origin $0 \in V_{\mathrm{mon}}$ via a finite threshold ($10$): on the asymptotic large-valuation cone $V_K^n := \{v \in \mathrm{int}(V_{\mathrm{mon}})^n : v_i(S) - v_i(T) > K \;\;\forall i, \forall T \subsetneq S\}$ with $K > 11$, all four mechanisms coincide with an affine maximizer. That is, all four are *almost affine maximizers* in the sense of Lavi, Mu'alem, and Nisan (FOCS 2003). This sharply separates two questions:
   - **Refutation of global affine maximization and of LMN (FOCS 2003)’s *"almost"*-is-an-artifact conjecture:** The *global* affine-maximizer statement of FE-309 is false, and Mechanism $\Delta_n$ refutes Lavi, Mu'alem, and Nisan (FOCS 2003)’s conjecture that the *"almost"* qualifier in their theorem was merely a proof artifact — even when Monotone Weak-IIA, Allocation Non-Bossiness, Player Decisiveness, IR, NPT, strong interior surjectivity, and globally continuous menus are all imposed simultaneously.
   - **Open asymptotic question without Weak-IIA:** Whether *every* onto deterministic DSIC combinatorial auction on $V_{\mathrm{mon}}^n$ ($n \ge 2, m \ge 3$) without Weak-IIA or ANB must still be an *almost affine maximizer* (agreeing with some affine maximizer on $V_K^n$ for sufficiently large $K$) remains a genuinely open and mathematically deep question beyond FE-309 and outside the scope of $\Delta_n, \Gamma_n, \mathrm{B}_n, \mathrm{A}_n$.
3. **Positive-scale / scale-invariance obstruction.** If one additionally imposes *scale invariance* ($f(\lambda v) = f(v)$ for all $\lambda > 0$), then finite-threshold shielding at $10$ is ruled out, pushing the characterization back into the asymptotic cone $V_K^n$. Whether scale invariance + DSIC + onto $A$ (without Weak-IIA or ANB) forces linear welfare maximization on $V_{\mathrm{mon}}^n$ is an equivalent open refinement.

---

## References

- S. Bikhchandani, S. Chatterji, R. Lavi, A. Mu'alem, N. Nisan, and A. Sen (2006). *Weak Monotonicity Characterizes Deterministic Dominant-Strategy Implementation*. Econometrica 74(4), 1109–1132.
- S. Dobzinski and N. Nisan (2007). *Limitations of VCG-Based Mechanisms*. STOC 2007; journal version in *Combinatorica* (2011).
- R. Lavi, A. Mu'alem, and N. Nisan (2003). *Towards a Characterization of Truthful Combinatorial Auctions*. FOCS 2003, 574–583.
- R. Lavi, A. Mu'alem, and N. Nisan (2009). *Two Simplified Proofs for Roberts’ Theorem*. Social Choice and Welfare 32(3), 407–423.
- D. Mishra and A. Sen (2012). *Roberts’ Theorem with Neutrality: A Social Welfare Ordering Approach*. Games and Economic Behavior 75(1), 283–298.
- S. Nath and A. Sen (2015). *Affine Maximizers in Domains with Selfish Valuations*. ACM Transactions on Economics and Computation 3(4), Article 25.
- K. Roberts (1979). *The Characterization of Implementable Choice Rules*. In *Aggregation and Revelation of Preferences* (ed. J.-J. Laffont), 321–348.
- J.-C. Rochet (1987). *A Necessary and Sufficient Condition for Rationalizability in a Quasi-Linear Context*. Journal of Mathematical Economics 16(2), 191–200.
