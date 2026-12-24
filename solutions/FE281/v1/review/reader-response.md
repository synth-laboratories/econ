# FE-281 · Blind Reader Comprehension Response

---

## 1. Definitions, non-measurable costs, and universal direction

### Definitions
Let $\Theta$ be a finite state set with $|\Theta| \ge 2$, $P := \Delta(\Theta)$ its probability simplex with the relative Euclidean topology, $R := \Delta(P)$ the Borel probability laws on $P$ with the weak topology, $T := \{\delta_p : p \in P\} \subseteq R$ the point masses, $b(\pi) := \int_P p \, d\pi(p) \in P$ the barycenter, and $\mathrm{supp}(\mu)$ closed topological support. Write $\beta \succeq_{\mathrm{MPS}} \pi$ if $b(\beta) = b(\pi)$ and $\int_P f \, d\beta \ge \int_P f \, d\pi$ for every continuous convex $f : P \to \mathbb{R}$. Let $\mathcal{D}$ be the class of all direct costs $D : R \to [0, \infty]$ satisfying $D(\rho) = 0$ for all $\rho \in T$ (with no continuity or measurability assumptions).

For $D \in \mathcal{D}$ and $\pi \in R$:
- **Two-round optimization:**
  $$\Psi(D)(\pi) := \inf_{\Lambda} \left[ D(\alpha) + \int_R D(\rho) \, d\Lambda(\rho) \right],$$
  where the infimum runs over Borel probability laws $\Lambda$ on $R$ with $F := \mathrm{supp}(\Lambda) \setminus T$ finite, first-round law $\alpha := b_\# \Lambda$, and terminal law $\beta := \int_R \rho \, d\Lambda(\rho)$ satisfying $\beta \succeq_{\mathrm{MPS}} \pi$.
- **Sequential optimization:**
  $$\Phi(D)(\pi) := \lim_{n \to \infty} \Psi^n(D)(\pi) \quad \text{pointwise in } [0, \infty],$$
  where $\Psi^0(D) := D$ and $\Psi^{n+1}(D) := \Psi(\Psi^n(D))$.
- **Feasible-prior set:**
  $$B(D) := \{ b(\pi) : \pi \in R \setminus T,\ D(\pi) < \infty \} \subseteq P.$$
- **Cover-restricted cost:** For any family $\mathcal{U}$ of relatively open subsets of $P$ with $B(D) \subseteq \bigcup \mathcal{U}$,
  $$D_{\mathcal{U}}(\pi) := \begin{cases} D(\pi) & \text{if } \pi \in T \text{ or } \mathrm{supp}(\pi) \subseteq U \text{ for some } U \in \mathcal{U}, \\ +\infty & \text{otherwise.} \end{cases}$$
- **Incremental-learning operator:**
  $$I(D)(\pi) := \sup_{\mathcal{U}} \Phi(D_{\mathcal{U}})(\pi),$$
  where the supremum ranges over all relatively open covers $\mathcal{U}$ of $B(D)$ in $P$.

### Well-definedness of $\int_R D(\rho) \, d\Lambda(\rho)$ for arbitrary non-measurable $D$
Because $P$ is compact metrizable, $R = \Delta(P)$ with the weak topology is compact metrizable, hence Hausdorff and second-countable. Second-countability implies $\Lambda(\mathrm{supp}(\Lambda)) = 1$. Since $p \mapsto \delta_p$ is continuous from compact $P$ into Hausdorff $R$, $T$ is compact and thus closed in $R$. Because $F = \mathrm{supp}(\Lambda) \setminus T$ is finite, $\mathrm{supp}(\Lambda) \subseteq T \cup F$, so $\Lambda(T \cup F) = 1$. Moreover, for each $\rho \in F$, the set
$$O_\rho := R \setminus \bigl(T \cup (F \setminus \{\rho\})\bigr)$$
is open in $R$ (its complement is a closed set union a finite set), contains $\rho \in \mathrm{supp}(\Lambda)$, and satisfies $O_\rho \cap \mathrm{supp}(\Lambda) = \{\rho\}$. By definition of topological support, $\Lambda(O_\rho) > 0$, hence $\Lambda(\{\rho\}) = \Lambda(O_\rho \cap \mathrm{supp}(\Lambda)) = \Lambda(O_\rho) > 0$. Because $D \equiv 0$ on $T$ and $\Lambda(R \setminus (T \cup F)) = 0$,
$$\int_R D(\rho) \, d\Lambda(\rho) = \sum_{\rho \in F} \Lambda(\{\rho\}) \, D(\rho) \in [0, \infty],$$
a finite sum with strictly positive weights $\Lambda(\{\rho\}) \in (0, 1]$, which is unambiguously defined in $[0, \infty]$ without requiring $D$ to be measurable.

### Universal inequality $I(I(C))(\pi) \ge I(C)(\pi)$
1. **Monotonicity and contraction.** If $D_1 \le D_2$ pointwise, the finite-sum representation immediately gives $\Psi(D_1) \le \Psi(D_2)$. For any $\beta \succeq_{\mathrm{MPS}} \pi$, taking $\Lambda := (\delta_\cdot)_\# \beta$ gives $\mathrm{supp}(\Lambda) \subseteq T$ (so $F = \emptyset$ and $\int_R D \, d\Lambda = 0$), $\alpha = b_\# \Lambda = \beta$, and $\int_R \rho \, d\Lambda(\rho) = \beta \succeq_{\mathrm{MPS}} \pi$; hence $\Psi(D)(\pi) \le D(\beta)$. Taking $\beta = \pi$ gives $\Psi(D) \le D$. By induction, $(\Psi^n(D))_{n \ge 0}$ is pointwise nonincreasing, so $\Phi(D) = \inf_{n \ge 0} \Psi^n(D)$ exists and $\Phi$ is monotone. Also $\Psi, \Phi$, cover restriction, and $I$ preserve $\mathcal{D}$ (vanishing on $T$).
2. **Exact fixed-point property $\Psi(\Phi(D)) = \Phi(D) = \Phi(\Phi(D))$.** Let $(D_n)_{n \ge 0}$ decrease pointwise to $D_\infty$ in $\mathcal{D}$. Monotonicity gives $\Psi(D_\infty) \le \inf_n \Psi(D_n)$. Conversely, for any admissible $\Lambda$ for $\pi$ with finite $F = \mathrm{supp}(\Lambda) \setminus T$ and strictly positive weights $\Lambda(\{\rho\}) > 0$, finiteness of $F$ and monotonicity of each term in $[0, \infty]$ give
   $$\inf_{n \ge 0} \Psi(D_n)(\pi) \le \inf_{n \ge 0} \left[ D_n(\alpha) + \sum_{\rho \in F} \Lambda(\{\rho\}) D_n(\rho) \right] = D_\infty(\alpha) + \sum_{\rho \in F} \Lambda(\{\rho\}) D_\infty(\rho)$$
   (if any term has limit $+\infty$, that term is $+\infty$ for all $n$ and both sides equal $+\infty$; otherwise all finitely many terms are eventually finite and decrease to their limits). Taking $\inf_\Lambda$ yields $\inf_n \Psi(D_n) \le \Psi(D_\infty)$, so $\Psi$ commutes with pointwise decreasing limits. Applying this to $D_n = \Psi^n(D) \downarrow \Phi(D)$ gives
   $$\Psi(\Phi(D)) = \inf_{n \ge 0} \Psi^{n+1}(D) = \Phi(D),$$
   and hence by induction $\Psi^n(\Phi(D)) = \Phi(D)$ for all $n$, so $\Phi(\Phi(D)) = \Phi(D)$.
3. **$\Phi(I(C)) = I(C)$ and the outer bound.** For every open cover $\mathcal{U}$ of $B(C)$, $\Phi(C_{\mathcal{U}}) \le I(C)$. Applying monotonicity of $\Psi$ and the fixed-point identity gives
   $$\Phi(C_{\mathcal{U}}) = \Psi(\Phi(C_{\mathcal{U}})) \le \Psi(I(C)).$$
   Taking $\sup_{\mathcal{U}}$ yields $I(C) \le \Psi(I(C)) \le I(C)$, so $\Psi(I(C)) = I(C)$ and therefore $\Phi(I(C)) = I(C)$. Finally, the trivial single-set family $\mathcal{V}_0 := \{P\}$ is an open cover of $B(I(C))$ with $I(C)_{\mathcal{V}_0} = I(C)$, so
   $$I(I(C))(\pi) = \sup_{\mathcal{V}} \Phi(I(C)_{\mathcal{V}})(\pi) \ge \Phi(I(C)_{\mathcal{V}_0})(\pi) = \Phi(I(C))(\pi) = I(C)(\pi).$$

---

## 2. Feasible-prior shrinkage and the lower bound on $I(C)(\pi)$

### Exact determination of $B(C)$
We claim $B(C) = P \setminus \{e_\theta : \theta \in \Theta\}$.
- **No vertex lies in $B(C)$:** If $b(\rho) = e_\theta$, then $1 - p(\theta) \ge 0$ on $P$ and $\int_P (1 - p(\theta)) \, d\rho(p) = 1 - b(\rho)(\theta) = 0$, forcing $p(\theta) = 1$ (hence $p = e_\theta$) $\rho$-a.s., so $\rho = \delta_{e_\theta} \in T$. Thus no $\rho \in R \setminus T$ has barycenter $e_\theta$, so $e_\theta \notin B(C)$.
- **Every non-vertex $q \in P \setminus \{e_\theta : \theta \in \Theta\}$ lies in $B(C)$:**
  - If $q_1 = \frac{1}{2}$, then $\tilde{q} := 2q - e_1 \in P \setminus \{e_1\}$ (since $\tilde{q}(\theta_1) = 0$ and $\tilde{q}(\theta) = 2q(\theta) \ge 0$ for $\theta \neq \theta_1$, summing to $1$). Thus $\rho^*_q = \frac{1}{2}\delta_{e_1} + \frac{1}{2}\delta_{\tilde{q}} \in S^* \subseteq R \setminus T$ has $b(\rho^*_q) = q$ and $C(\rho^*_q) = 1 < \infty$, so $q \in B(C)$.
  - If $q_1 \neq \frac{1}{2}$, let $\sigma_q := \sum_{\theta \in \Theta} q(\theta) \delta_{e_\theta}$. Because $q$ is not a vertex, at least two coordinates $q(\theta)$ are positive, so $\sigma_q \in R \setminus T$, while $b(\sigma_q) = q$ and $C(\sigma_q) = \mathrm{Var}_1(\sigma_q) = q_1(1 - q_1) \le \frac{1}{4} < \infty$. Hence $q \in B(C)$.

### Preservation $B(\Psi(D)) = B(\Phi(D)) = B(D)$ and shrinkage $B(I(C)) \subseteq B(C_{\mathcal{U}})$
Notice that $D_1 \le D_2 \implies B(D_2) \subseteq B(D_1)$. From $\Phi(D) \le \Psi(D) \le D$, we immediately have $B(D) \subseteq B(\Psi(D)) \subseteq B(\Phi(D))$.

For the reverse inclusion $B(\Psi(D)) \subseteq B(D)$, suppose $q \notin B(D)$ and $\sigma \in R \setminus T$ has $b(\sigma) = q$. If some admissible $\Lambda$ for $\sigma$ (with $F = \mathrm{supp}(\Lambda) \setminus T$ finite, $\alpha = b_\# \Lambda$, and $\beta = \int_R \rho \, d\Lambda(\rho) \succeq_{\mathrm{MPS}} \sigma$) had finite cost $D(\alpha) + \sum_{\rho \in F} \Lambda(\{\rho\}) D(\rho) < \infty$, then:
1. $b(\alpha) = b(\beta) = b(\sigma) = q$ and $D(\alpha) < \infty$ with $q \notin B(D)$ force $\alpha \in T$, so $\alpha = \delta_q$.
2. Because $b : R \to P$ is continuous, $b^{-1}(\{q\})$ is closed in $R$, and $\Lambda(b^{-1}(\{q\})) = \alpha(\{q\}) = 1$ forces $\mathrm{supp}(\Lambda) \subseteq b^{-1}(\{q\})$.
3. Every $\rho \in F \subseteq \mathrm{supp}(\Lambda)$ satisfies $\rho \notin T$, $b(\rho) = q$, and $\Lambda(\{\rho\}) > 0$; finiteness of $\sum_{\rho \in F} \Lambda(\{\rho\}) D(\rho)$ then forces $D(\rho) < \infty$, contradicting $q \notin B(D)$. Thus $F = \emptyset$.
4. Hence $\mathrm{supp}(\Lambda) \subseteq T \cap b^{-1}(\{q\}) = \{\delta_q\}$, so $\Lambda = \delta_{\delta_q}$ and $\beta = \delta_q$.
5. Applying $\beta \succeq_{\mathrm{MPS}} \sigma$ to the continuous convex function $p \mapsto \|p - q\|_2^2$ gives
   $$0 = \int_P \|p - q\|_2^2 \, d\delta_q(p) \ge \int_P \|p - q\|_2^2 \, d\sigma(p) \ge 0,$$
   forcing $\sigma = \delta_q \in T$, a contradiction.

Thus $\Psi(D)(\sigma) = +\infty$, so $q \notin B(\Psi(D))$, proving $B(\Psi(D)) = B(D)$. By induction $B(\Psi^n(D)) = B(D)$ for all $n \ge 0$. If $q \in B(\Phi(D))$, there is $\sigma \in R \setminus T$ with $b(\sigma) = q$ and $\Phi(D)(\sigma) = \inf_n \Psi^n(D)(\sigma) < \infty$, so $\Psi^n(D)(\sigma) < \infty$ for some $n$, giving $q \in B(\Psi^n(D)) = B(D)$. Hence $B(\Phi(D)) = B(D)$.

Consequently, for *every* open cover $\mathcal{U}$ of $B(C)$, the pointwise bound $\Phi(C_{\mathcal{U}}) \le I(C)$ yields
$$B(I(C)) \subseteq B(\Phi(C_{\mathcal{U}})) = B(C_{\mathcal{U}}) \subseteq B(C).$$

### Application of $\mathcal{U}_0 = \{P \setminus \{e_1\}\}$
Because $e_1 \notin B(C)$ and $P \setminus \{e_1\}$ is relatively open in $P$, $\mathcal{U}_0 := \{P \setminus \{e_1\}\}$ is an open cover of $B(C)$.
- **Hyperplane excision:** Every $\rho^*_q \in S^*$ satisfies $e_1 \in \mathrm{supp}(\rho^*_q) = \{e_1, \tilde{q}\}$, so $\mathrm{supp}(\rho^*_q) \not\subseteq P \setminus \{e_1\}$ and hence $C_{\mathcal{U}_0}(\rho^*_q) = +\infty$. Since $C(\rho) = +\infty$ for all other $\rho \notin T$ with $b_1(\rho) = \frac{1}{2}$, we have $C_{\mathcal{U}_0}(\rho) = +\infty$ for every $\rho \in R \setminus T$ with $b_1(\rho) = \frac{1}{2}$. Therefore
  $$B(I(C)) \subseteq B(C_{\mathcal{U}_0}) \subseteq \{p \in P : p_1 \neq \tfrac{1}{2}\}.$$
- **Lower bound $I(C)(\pi) \ge \frac{1}{18}$:** Everywhere on $R$, $C_{\mathcal{U}_0} \ge \mathrm{Var}_1 = J_{p_1^2}$ (both vanish on $T$; if $\rho \notin T$ and $b_1(\rho) \neq \frac{1}{2}$, then $C_{\mathcal{U}_0}(\rho) \ge C(\rho) = \mathrm{Var}_1(\rho)$; if $\rho \notin T$ and $b_1(\rho) = \frac{1}{2}$, then $C_{\mathcal{U}_0}(\rho) = +\infty \ge \mathrm{Var}_1(\rho)$). Since $p \mapsto p_1^2$ is continuous and convex, $\Phi(J_{p_1^2}) = J_{p_1^2}$ (proved in Question 3), and monotonicity of $\Phi$ gives
  $$I(C)(\pi) \ge \Phi(C_{\mathcal{U}_0})(\pi) \ge \Phi(J_{p_1^2})(\pi) = J_{p_1^2}(\pi) = \mathrm{Var}_1(\pi).$$
  For $\pi = \frac{2}{3}\delta_{q(1/4)} + \frac{1}{3}\delta_{q(3/4)}$, we have $b_1(\pi) = \frac{2}{3}\cdot\frac{1}{4} + \frac{1}{3}\cdot\frac{3}{4} = \frac{5}{12}$ and
  $$\mathrm{Var}_1(\pi) = \frac{2}{3}\cdot\frac{1}{3}\cdot\left(\frac{3}{4} - \frac{1}{4}\right)^2 = \frac{1}{18},$$
  hence $I(C)(\pi) \ge \frac{1}{18}$.

---

## 3. Convex potentials and the outer divergence $I(I(C))(\pi) = +\infty$

### Fixed-point property $\Psi(J_g) = \Phi(J_g) = J_g$
Let $g : P \to \mathbb{R}$ be continuous and convex, and $J_g(\rho) := \int_P g \, d\rho - g(b(\rho))$. By Jensen's inequality $J_g \ge 0$, and $J_g = 0$ on $T$, so $J_g \in \mathcal{D}$. By Question 1, $\Psi(J_g) \le J_g$. Conversely, for any $\pi \in R$ and any admissible $\Lambda$ with $\alpha = b_\# \Lambda$ and $\beta = \int_R \rho \, d\Lambda(\rho) \succeq_{\mathrm{MPS}} \pi$, we have $\int_P g \, d\alpha = \int_R g(b(\rho)) \, d\Lambda(\rho)$, $\int_R (\int_P g \, d\rho) \, d\Lambda(\rho) = \int_P g \, d\beta$, and $b(\alpha) = b(\beta) = b(\pi)$. Therefore the two-round objective telescopes identically:
$$J_g(\alpha) + \int_R J_g(\rho) \, d\Lambda(\rho) = \left[\int_P g \, d\alpha - g(b(\alpha))\right] + \int_R \left[\int_P g \, d\rho - g(b(\rho))\right] d\Lambda(\rho) = \int_P g \, d\beta - g(b(\beta)) = J_g(\beta).$$
Since $\beta \succeq_{\mathrm{MPS}} \pi$ and $g$ is continuous convex, $\int_P g \, d\beta \ge \int_P g \, d\pi$ while $b(\beta) = b(\pi)$, so $J_g(\beta) \ge J_g(\pi)$. Taking $\inf_\Lambda$ yields $\Psi(J_g)(\pi) \ge J_g(\pi)$, hence $\Psi(J_g) = J_g$. By induction $\Psi^n(J_g) = J_g$ for all $n \ge 0$, so $\Phi(J_g) = J_g$.

### Infinite-cost barrier
Suppose $D \in \mathcal{D}$ satisfies $D(\rho) < \infty \implies J_g(\rho) = 0$ for every $\rho \in R$, and $J_g(\pi) > 0$. For every scalar $M > 0$, the function $Mg : P \to \mathbb{R}$ is continuous and convex with $J_{Mg} = M J_g$, and $D(\rho) \ge M J_g(\rho)$ holds for all $\rho \in R$ (trivially if $D(\rho) = +\infty$, and because $D(\rho) \ge 0 = M \cdot 0 = M J_g(\rho)$ if $D(\rho) < \infty$). By monotonicity of $\Phi$ and the fixed-point identity for $Mg$,
$$\Phi(D)(\pi) \ge \Phi(J_{Mg})(\pi) = J_{Mg}(\pi) = M J_g(\pi) \qquad \forall M > 0.$$
Because $J_g(\pi) > 0$, letting $M \to +\infty$ yields $\Phi(D)(\pi) = +\infty$.

### Proof that $I(I(C))(\pi) = +\infty$
Set $E := I(C)$. By Question 2, $B(E) \subseteq \{p \in P : p_1 \neq \frac{1}{2}\} = V_1 \cup V_2$, where $V_1 := \{p \in P : p_1 < \frac{1}{2}\}$ and $V_2 := \{p \in P : p_1 > \frac{1}{2}\}$ are relatively open convex subsets of $P$. Hence $\mathcal{V} := \{V_1, V_2\}$ is an open cover of $B(E)$.

Let $g(p) := \max(p_1 - \frac{1}{2}, 0)$, which is continuous and convex on $P$. Whenever $E_{\mathcal{V}}(\rho) < \infty$, either $\rho \in T$ (giving $J_g(\rho) = 0$) or $\mathrm{supp}(\rho) \subseteq V_i$ for some $i \in \{1, 2\}$. In the latter case, compactness of $\mathrm{supp}(\rho)$ and convexity of the open half-space $V_i$ ensure $b(\rho) \in V_i$ as well (specifically, $p_1 < \frac{1}{2}$ on $\mathrm{supp}(\rho)$ gives $b_1(\rho) < \frac{1}{2}$, and $p_1 > \frac{1}{2}$ gives $b_1(\rho) > \frac{1}{2}$). Since $g$ is affine on $V_1$ ($g(p) = 0$) and on $V_2$ ($g(p) = p_1 - \frac{1}{2}$), we have $\int_P g \, d\rho = g(b(\rho))$, so $J_g(\rho) = 0$.

Computing $J_g(\pi)$ explicitly for $\pi = \frac{2}{3}\delta_{q(1/4)} + \frac{1}{3}\delta_{q(3/4)}$:
- $b_1(\pi) = \frac{5}{12} < \frac{1}{2} \implies g(b(\pi)) = \max(\frac{5}{12} - \frac{1}{2}, 0) = 0$;
- $g(q(\frac{1}{4})) = \max(\frac{1}{4} - \frac{1}{2}, 0) = 0$ and $g(q(\frac{3}{4})) = \max(\frac{3}{4} - \frac{1}{2}, 0) = \frac{1}{4}$;
- therefore
  $$J_g(\pi) = \frac{2}{3} \cdot 0 + \frac{1}{3} \cdot \frac{1}{4} - 0 = \frac{1}{12} > 0.$$

By the infinite-cost barrier, $\Phi(E_{\mathcal{V}})(\pi) = +\infty$. Since $\mathcal{V}$ is an open cover of $B(E)$,
$$I(I(C))(\pi) = \sup_{\mathcal{V}'} \Phi(E_{\mathcal{V}'})(\pi) \ge \Phi(E_{\mathcal{V}})(\pi) = +\infty.$$

---

## 4. Lebesgue number and staggered-grid crossing for $I(C)(\pi) \le \frac{1}{18}$

### Existence of a Lebesgue number $\delta > 0$ on $S$
Let $\mathcal{U}$ be an arbitrary relatively open cover of $B(C)$. The segment $S := \{q(t) : t \in [\frac{7}{36}, \frac{29}{36}]\}$ (with $q(t) = t e_1 + (1-t) e_2$) is the continuous image of a closed bounded interval, hence a compact subset of the metric space $P$. For every $t \in [\frac{7}{36}, \frac{29}{36}] \subset (0, 1)$, both coordinates $q(t)(\theta_1) = t$ and $q(t)(\theta_2) = 1 - t$ are strictly positive, so $q(t)$ is not a vertex $e_\theta$. By Question 2 ($B(C) = P \setminus \{e_\theta : \theta \in \Theta\}$), $S \subseteq B(C)$—crucially including $q(\frac{1}{2}) \in B(C)$. Therefore $\{U \cap S : U \in \mathcal{U}\}$ is an open cover of the compact metric space $S$, and the Lebesgue number lemma yields $\delta > 0$ such that every subset of $S$ of Euclidean diameter $\le \delta$ is contained in a single $U \in \mathcal{U}$.

### Staggered grid, hyperplane avoidance, and local step cost
Choose an integer $M \ge 1$ large enough that
$$h := \frac{1}{6(2M+1)} \le \frac{\delta}{2\sqrt{2}}$$
(note $h \le \frac{1}{18}$ since $M \ge 1$). Set $L := 2M + 2$, $R_0 := 4M + 3$, $N := L + R_0 = 6M + 5$, and $q_j := q(x_j)$ for $0 \le j \le N$, where $x_j := (\frac{1}{4} - h) + jh$. Then:
- **Containment in $S$ and key anchors:** $x_0 = \frac{1}{4} - h \ge \frac{1}{4} - \frac{1}{18} = \frac{7}{36}$, $x_1 = \frac{1}{4}$, $x_L = \frac{1}{4} + (2M+1)h = \frac{1}{4} + \frac{1}{6} = \frac{5}{12} = b_1(\pi)$, $x_{N-1} = \frac{1}{4} + 3(2M+1)h = \frac{3}{4}$, and $x_N = \frac{3}{4} + h \le \frac{3}{4} + \frac{1}{18} = \frac{29}{36}$. Thus every $q_j \in S$, with $q_1 = q(\frac{1}{4})$, $q_L = b(\pi)$, and $q_{N-1} = q(\frac{3}{4})$.
- **Avoidance of $\{p_1 = \frac{1}{2}\}$:** Solving $x_j = \frac{1}{2}$ gives
  $$\frac{1}{4} + (j - 1)h = \frac{1}{2} \iff j - 1 = \frac{1}{4h} = \frac{3(2M+1)}{2} \iff j = 3M + \frac{5}{2} = L + M + \frac{1}{2} \notin \mathbb{Z}.$$
  Thus **no** grid point lies on $\{p_1 = \frac{1}{2}\}$; the closest points straddle it at $x_{L+M} = \frac{1}{2} - \frac{h}{2}$ and $x_{L+M+1} = \frac{1}{2} + \frac{h}{2}$.
- **Exact variance cost for every interior step:** For each $1 \le j \le N - 1$, define the symmetric binary split $\rho_j := \frac{1}{2}\delta_{q_{j-1}} + \frac{1}{2}\delta_{q_{j+1}} \in R \setminus T$. Its barycenter is $b(\rho_j) = q_j$, so $b_1(\rho_j) = x_j \neq \frac{1}{2}$, which gives $C(\rho_j) = \mathrm{Var}_1(\rho_j) = J_{p_1^2}(\rho_j)$. Moreover, its support $\{q_{j-1}, q_{j+1}\} \subseteq S$ has Euclidean diameter
  $$\|q_{j+1} - q_{j-1}\|_2 = 2h \|e_1 - e_2\|_2 = 2\sqrt{2}\, h \le \delta.$$
  By the Lebesgue number property of $\delta$, $\mathrm{supp}(\rho_j)$ lies inside a single open set $U \in \mathcal{U}$, so $C_{\mathcal{U}}(\rho_j) = C(\rho_j) = \mathrm{Var}_1(\rho_j)$ for **every** $1 \le j \le N - 1$—including the two steps $j = L + M$ and $j = L + M + 1$ whose supports cross the hyperplane $\{p_1 = \frac{1}{2}\}$.

---

## 5. Finite-time absorption, widened interval, and MPS domination

### Impossibility of exact equality $\beta = \pi$ with a finite-depth tree of small steps
Suppose a finite-depth tree of small splits (every split having Euclidean support diameter $< \|q(\frac{3}{4}) - q(\frac{1}{4})\|_2 = \frac{\sqrt{2}}{2}$) starts at $b(\pi) = q(\frac{5}{12}) \in (q(\frac{1}{4}), q(\frac{3}{4}))$ and yields $\beta = \pi$ exactly. Because $\pi \notin T$, the tree must contain at least one non-degenerate split; consider a deepest (last) non-degenerate split $\rho \notin T$ in the finite tree. Since none of its child beliefs split further, every point in $\mathrm{supp}(\rho)$ must appear in the terminal support $\mathrm{supp}(\beta) = \mathrm{supp}(\pi) = \{q(\frac{1}{4}), q(\frac{3}{4})\}$. As $\rho \notin T$, this forces $\mathrm{supp}(\rho) = \{q(\frac{1}{4}), q(\frac{3}{4})\}$, which has Euclidean diameter $\frac{\sqrt{2}}{2}$, contradicting the small-step bound. (Equivalently, the last non-degenerate split inside $(q(\frac{1}{4}), q(\frac{3}{4}))$ cannot empty the open gap.)

### Second-moment increment and $p_K(N) > \frac{1}{3}$ at $K = 3N^3$
Define the absorbing random walk starting at $\beta_0 := \delta_{q_L}$ via $\beta_{n+1} := \sum_{j=0}^N p_n(j) K(q_j)$, where $p_n(j) := \beta_n(\{q_j\})$, $K(q_j) := \rho_j$ for $1 \le j \le N - 1$, and $K(q_j) := \delta_{q_j}$ for $j \in \{0, N\}$. Let $r_n := \sum_{j=1}^{N-1} p_n(j)$ be the interior mass.
1. Because $0$ and $N$ are absorbing, $p_{n+1}(0) \ge p_n(0)$ and $p_{n+1}(N) \ge p_n(N)$, so $r_n = 1 - p_n(0) - p_n(N)$ is nonincreasing in $n$.
2. For each $1 \le j \le N - 1$, $\frac{1}{2}(j-1)^2 + \frac{1}{2}(j+1)^2 = j^2 + 1$, whereas boundary states $j \in \{0, N\}$ remain fixed; averaging against $p_n(j)$ yields the exact second-moment increment
   $$\sum_{j=0}^N j^2 p_{n+1}(j) - \sum_{j=0}^N j^2 p_n(j) = \sum_{j=1}^{N-1} p_n(j) = r_n.$$
3. Summing from $n = 0$ to $K - 1$ and using monotonicity of $r_n$ gives
   $$K r_K \le \sum_{n=0}^{K-1} r_n = \sum_{j=0}^N j^2 p_K(j) - L^2 \le N^2 - L^2 < N^2 \implies r_K < \frac{N^2}{K}.$$
4. Because each step preserves the mean ($\frac{1}{2}(j-1) + \frac{1}{2}(j+1) = j$), $\sum_{j=0}^N j p_K(j) = L$. Bounding $\sum_{j=1}^{N-1} j p_K(j) \le N r_K$ gives $L \le N r_K + N p_K(N)$, hence
   $$p_K(N) \ge \frac{L}{N} - r_K > \frac{L}{N} - \frac{N^2}{K}.$$
5. Evaluating at $K := 3N^3$ with $L = 2M + 2$ and $N = 6M + 5$:
   $$p_K(N) > \frac{2M + 2}{6M + 5} - \frac{1}{3(6M + 5)} = \frac{6M + 6 - 1}{3(6M + 5)} = \frac{6M + 5}{3(6M + 5)} = \frac{1}{3}.$$

### Widened interval, affine secant + Jensen $\implies \beta_K \succeq_{\mathrm{MPS}} \pi$ and $I(C)(\pi) \le \frac{1}{18}$
Widening the absorbing endpoints to $x_0 = \frac{1}{4} - h$ and $x_N = \frac{3}{4} + h$ raises the long-run absorption probability $\frac{L}{N} = \frac{2M+2}{6M+5}$ strictly above $\frac{1}{3}$ (enabling $p_K(N) > \frac{1}{3}$ in finite time) and pushes the right mass beyond $\frac{3}{4}$. Since $p_K(N) > \frac{1}{3}$, we can decompose
$$\beta_K = \frac{1}{3}\delta_{q_N} + \frac{2}{3}\nu$$
for a probability law $\nu \in R$ supported on $\{q_0, \dots, q_N\}$. Mean conservation $b_1(\beta_K) = x_L = \frac{5}{12}$ and $x_N = \frac{3}{4} + h$ force
$$\frac{5}{12} = \frac{1}{3}\left(\frac{3}{4} + h\right) + \frac{2}{3} b_1(\nu) \implies b_1(\nu) = \frac{1}{4} - \frac{h}{2} < \frac{1}{4},$$
with $b(\nu) = q(b_1(\nu))$.

Now let $f : P \to \mathbb{R}$ be any continuous convex function, set $\tilde{f}(t) := f(q(t))$, and let $L_f(t)$ be the affine secant passing through $(\frac{1}{4}, \tilde{f}(\frac{1}{4}))$ and $(\frac{3}{4}, \tilde{f}(\frac{3}{4}))$. By convexity of $\tilde{f}$, we have $\tilde{f}(t) \ge L_f(t)$ for all $t \notin (\frac{1}{4}, \frac{3}{4})$—in particular at both $\frac{3}{4} + h > \frac{3}{4}$ and $b_1(\nu) = \frac{1}{4} - \frac{h}{2} < \frac{1}{4}$. Applying Jensen's inequality to $\nu$, affinity of $L_f$, and $\frac{1}{3}(\frac{3}{4} + h) + \frac{2}{3}b_1(\nu) = \frac{5}{12} = \frac{2}{3}\cdot\frac{1}{4} + \frac{1}{3}\cdot\frac{3}{4}$:
$$\int_P f \, d\beta_K = \frac{1}{3}\tilde{f}\!\left(\tfrac{3}{4} + h\right) + \frac{2}{3}\int_P f \, d\nu \ge \frac{1}{3}\tilde{f}\!\left(\tfrac{3}{4} + h\right) + \frac{2}{3}\tilde{f}(b_1(\nu)) \ge \frac{1}{3}L_f\!\left(\tfrac{3}{4} + h\right) + \frac{2}{3}L_f(b_1(\nu)) = L_f\!\left(\tfrac{5}{12}\right) = \int_P f \, d\pi.$$
Together with $b(\beta_K) = q(\frac{5}{12}) = b(\pi)$, this proves $\beta_K \succeq_{\mathrm{MPS}} \pi$.

Finally, by induction on $n$ using $\Lambda_n := \sum_{j=0}^N p_n(j) \delta_{K(q_j)}$ (which has $\alpha_n = \beta_n$, compound law $\beta_{n+1}$, and $C_{\mathcal{U}}(K(q_j)) = J_{p_1^2}(K(q_j))$ for all $0 \le j \le N$), together with $\Psi^n(C_{\mathcal{U}}) \le C_{\mathcal{U}}$ and telescoping of $J_{p_1^2}$, we obtain
$$\Psi^n(C_{\mathcal{U}})(\beta_n) \le J_{p_1^2}(\beta_n) \le \mathrm{Var}_1\!\left(\frac{R_0}{N}\delta_{q_0} + \frac{L}{N}\delta_{q_N}\right) = (x_L - x_0)(x_N - x_L) = \left(\frac{1}{6} + h\right)\left(\frac{1}{3} + h\right) = \frac{1}{18} + \frac{h}{2} + h^2$$
(the middle inequality holds because $\beta_n$ is supported on $[q_0, q_N]$ with mean $q_L$, hence MPS-dominated by the two-point endpoint law $\frac{R_0}{N}\delta_{q_0} + \frac{L}{N}\delta_{q_N}$). Using $\beta_K \succeq_{\mathrm{MPS}} \pi$ and MPS-monotonicity of $\Psi$ (Question 1):
$$\Phi(C_{\mathcal{U}})(\pi) \le \Psi^{K+1}(C_{\mathcal{U}})(\pi) \le \Psi^K(C_{\mathcal{U}})(\beta_K) \le \frac{1}{18} + \frac{h}{2} + h^2.$$
Letting $M \to \infty$ sends $h \to 0$, giving $\Phi(C_{\mathcal{U}})(\pi) \le \frac{1}{18}$ for every open cover $\mathcal{U}$ of $B(C)$, and hence $I(C)(\pi) \le \frac{1}{18}$.

---

## 6. Counterfactual: replacing the vertex-hitting jump by a strictly interior jump

### Which specific step breaks, and why
**Step 2 (hyperplane excision using the single-set cover $\mathcal{U}_0 = \{P \setminus \{e_1\}\}$)** breaks.

For every $q \in P$ with $q_1 = \frac{1}{2}$, we have $q^+ = \frac{1}{2}q + \frac{1}{2}e_1 \in P$ with $q^+_1 = \frac{3}{4}$ and $q^- = \frac{1}{2}q + \frac{1}{2}\tilde{q} \in P$ with $q^-_1 = \frac{1}{4}$. Because both coordinates lie in $(0, 1)$, neither $q^+$ nor $q^-$ is a vertex $e_\theta$; in particular, $e_1 \notin \mathrm{supp}(\hat{\rho}_q) = \{q^+, q^-\}$. Therefore
$$\mathrm{supp}(\hat{\rho}_q) = \{q^+, q^-\} \subseteq P \setminus \{e_\theta : \theta \in \Theta\} = B(\hat{C}) \subseteq P \setminus \{e_1\},$$
so $\hat{C}_{\mathcal{U}_0}(\hat{\rho}_q) = \hat{C}(\hat{\rho}_q) = 1 < +\infty$. Thus $\mathcal{U}_0$ fails to kill the big-jump laws $\hat{\rho}_q$ and fails to exclude $\{p_1 = \frac{1}{2}\}$ from $B(\hat{C}_{\mathcal{U}_0})$ or $B(I(\hat{C}))$. Indeed, because $\mathrm{supp}(\hat{\rho}_q) \subseteq B(\hat{C})$, **no single-set open cover** $\{U\}$ of $B(\hat{C})$ can kill $\hat{\rho}_q$. (Without repairing Step 2, Step 3 cannot use $\mathcal{V} = \{V_1, V_2\}$ as an open cover of $B(I(\hat{C}))$. By contrast, Step 1's $B(\hat{C}) = P \setminus \{e_\theta : \theta \in \Theta\}$ still holds since $b(\hat{\rho}_q) = q$ and $\hat{C}(\hat{\rho}_q) = 1 < \infty$, and Step 4 is unaffected because it never evaluates the cost at $b_1(\rho) = \frac{1}{2}$.)

### Repair using the definition of $I$ and explicit replacement cover
**Yes, Step 2 can be repaired.** By definition, $I(\hat{C}) = \sup_{\mathcal{U}} \Phi(\hat{C}_{\mathcal{U}})$ ranges over *all* relatively open covers $\mathcal{U}$ of $B(\hat{C})$ (not merely single-set covers), and $\hat{C}_{\mathcal{U}}(\rho)$ remains finite for $\rho \notin T$ only when $\mathrm{supp}(\rho)$ fits inside a *single* member $U \in \mathcal{U}$. Because $q^+_1 = \frac{3}{4}$ and $q^-_1 = \frac{1}{4}$ are macroscopically separated by $\frac{1}{2}$ in the $p_1$-coordinate, we replace $\mathcal{U}_0$ with the **two-set** relatively open cover
$$\widehat{\mathcal{U}}_0 := \{W_1, W_2\}, \qquad W_1 := \left\{p \in P : p_1 < \tfrac{2}{3}\right\}, \quad W_2 := \left\{p \in P : p_1 > \tfrac{1}{3}\right\}$$
(equivalently, $\{\{p \in P : p_1 < \frac{3}{4}\}, \{p \in P : p_1 > \frac{1}{4}\}\}$ also works).

Verification:
- $W_1$ and $W_2$ are relatively open in $P$ and satisfy $W_1 \cup W_2 = P \supseteq B(\hat{C})$, so $\widehat{\mathcal{U}}_0$ is an open cover of $B(\hat{C})$.
- For every $q \in P$ with $q_1 = \frac{1}{2}$, $\mathrm{supp}(\hat{\rho}_q) = \{q^+, q^-\}$ satisfies $q^+_1 = \frac{3}{4} > \frac{2}{3}$ (so $q^+ \notin W_1$) and $q^-_1 = \frac{1}{4} < \frac{1}{3}$ (so $q^- \notin W_2$). Thus $\mathrm{supp}(\hat{\rho}_q) \not\subseteq W_1$ and $\mathrm{supp}(\hat{\rho}_q) \not\subseteq W_2$, giving $\hat{C}_{\widehat{\mathcal{U}}_0}(\hat{\rho}_q) = +\infty$.
- Since $\hat{C}(\rho) = +\infty$ for every other $\rho \notin T$ with $b_1(\rho) = \frac{1}{2}$, we have $\hat{C}_{\widehat{\mathcal{U}}_0}(\rho) = +\infty$ for all $\rho \in R \setminus T$ with $b_1(\rho) = \frac{1}{2}$. By Question 2's feasible-prior shrinkage,
  $$B(I(\hat{C})) \subseteq B(\hat{C}_{\widehat{\mathcal{U}}_0}) \subseteq \{p \in P : p_1 \neq \tfrac{1}{2}\},$$
  fully restoring Step 2.

### Exact resulting values and status of idempotence
- **$I(\hat{C})(\pi) = \frac{1}{18}$:**
  - *Lower bound:* $\hat{C}_{\widehat{\mathcal{U}}_0} \ge \mathrm{Var}_1 = J_{p_1^2}$ everywhere on $R$ (in fact $\hat{C} \ge \mathrm{Var}_1$ already holds globally, since $\mathrm{Var}_1(\hat{\rho}_q) = \frac{1}{16} < 1 = \hat{C}(\hat{\rho}_q)$), so $I(\hat{C})(\pi) \ge \Phi(\hat{C}_{\widehat{\mathcal{U}}_0})(\pi) \ge \Phi(J_{p_1^2})(\pi) = \mathrm{Var}_1(\pi) = \frac{1}{18}$.
  - *Upper bound:* Since $B(\hat{C}) = B(C) = P \setminus \{e_\theta : \theta \in \Theta\}$ and every interior step $\rho_j$ of the staggered absorbing walk in Steps 4–5 has $b_1(\rho_j) = x_j \neq \frac{1}{2}$ (where $\hat{C} = C$), the upper-bound proof applies verbatim to yield $\Phi(\hat{C}_{\mathcal{U}})(\pi) \le \frac{1}{18}$ for every open cover $\mathcal{U}$ of $B(\hat{C})$, hence $I(\hat{C})(\pi) \le \frac{1}{18}$.
- **$I(I(\hat{C}))(\pi) = +\infty$:**
  - With $B(I(\hat{C})) \subseteq \{p \in P : p_1 \neq \frac{1}{2}\}$ restored via $\widehat{\mathcal{U}}_0$, Step 3 applies verbatim with the barrier cover $\mathcal{V} = \{\{p_1 < \frac{1}{2}\}, \{p_1 > \frac{1}{2}\}\}$ and $g(p) = \max(p_1 - \frac{1}{2}, 0)$ ($J_g(\pi) = \frac{1}{12} > 0$), yielding $I(I(\hat{C}))(\pi) = +\infty$.
- **Idempotence still fails** for every finite $|\Theta| \ge 2$, with the exact same strict separation:
  $$I(\hat{C})(\pi) = \frac{1}{18} < +\infty = I(I(\hat{C}))(\pi).$$
