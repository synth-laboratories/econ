# FE255 Blind Reader Comprehension Check

Answers are derived strictly from [one-pager.md](../one-pager.md).

## 1. Information, Rounding, and Objective Definitions

- **Who observes the realized qualities:** Only the **sender** observes the realized independent qualities $v_i \in [1, V]$. The sender commits to a joint signal kernel (allowing public randomization and randomized tie-breaking). The receiver sees only the signal realization $s$ and forms posterior means $\mu_i = \mu_i(s) = \mathbb{E}[v_i \mid s]$.
- **How the approximate receiver modifies posterior means:** Given $\varepsilon \in (0, 1]$, set
  $$K = \max\!\left\{1, \left\lceil \frac{\log V}{\log(1+\varepsilon)} \right\rceil\right\}.$$
  Partition $[1, V]$ at the interior powers of $1+\varepsilon$, with left endpoints included and $V$ included in the final interval:
  $$[1, 1+\varepsilon), \; [1+\varepsilon, (1+\varepsilon)^2), \; \dots, \; [(1+\varepsilon)^{K-1}, V]$$
  (or just $[1, V]$ when $K = 1$). Each posterior mean $\mu_i$ is rounded down to the left endpoint $\tilde{\mu}_i$ of the interval containing it. The approximate receiver maximizes $\sum_i \tilde{\mu}_i x_i$ over the polymatroid $\{x \ge 0 : \sum_{i \in S} x_i \le f(S)\ \forall S\}$. (By contrast, an exact receiver maximizes $\sum_i \mu_i x_i$ over the same feasible set.)
- **Definitions of $L_k(U)$ and $B_k$:** Letting $U_i = \mathbb{E}[v_i x_i]$ be the expected utility of element $i$, $L_k(U)$ is the sum of the $k$ smallest coordinates of $U$, and $B_k$ is the supremum of $L_k(U)$ over all sender signal policies under exact receiver selection.

## 2. Quantifier Order, $C$-Dependence, $C = 1$ Refutation, and $K$

- **Quantifier order to disprove FE-255:** The claim to refute is that there exists a constant $C \ge 1$ guaranteeing $L_k(U) \ge B_k / (CK)$ for all $k$ on every instance (and every $\varepsilon \in (0, 1]$). The negation requires:
  $$\forall C \ge 1,\; \exists \varepsilon \in (0, 1],\; \exists \text{ instance } \mathcal{I},\; \forall \text{ approximate-receiver policies } \sigma,\; \exists k \in \{1,\dots,n\},\; L_k(U) < \frac{B_k}{CK}.$$
  The construction actually proves the stronger statement holding for **every** $\varepsilon \in (0, 1]$ (with $\mathcal{I} = \mathcal{I}(M, \varepsilon)$ for $M = \lceil 14C \rceil$):
  $$\forall C \ge 1,\; \forall \varepsilon \in (0, 1],\; \exists M \ge 2,\; \forall \text{ approximate-receiver policies } \sigma,\; \exists k \in \{1,\dots,n\},\; L_k(U) < \frac{B_k}{CK}.$$
- **Instance parameters that depend on $C$:** $M = \lceil 14C \rceil$ depends on $C$, and therefore so do all parameters defined from $M$: the ground-set size $n = 2M + 1$ (and partition sizes $|Q| = M+1$, $|G| = M$), the low-quality probability $p = 1/M^2$, the geometric base $B = M^4 + 1$, and the ladder weights $W_t = B^t$ ($t = 1, \dots, M$), hence $f$. The parameters $\varepsilon \in (0, 1]$, $V = 1 + \frac{3}{2}\varepsilon$, $v_G = 1 + \frac{3}{4}\varepsilon$, and $K = 2$ do not depend on $C$.
- **Concrete instance refuting $C = 1$:** For any $\varepsilon \in (0, 1]$, $\mathcal{I}(12, \varepsilon)$ — i.e., $M = 12$, $n = 25$, $p = 1/144$, $B = 12^4 + 1 = 20737$, $W_t = 20737^t$, $V = 1 + \frac{3}{2}\varepsilon$, $v_G = 1 + \frac{3}{4}\varepsilon$ — already yields
  $$\min_{1 \le k \le 25} \frac{L_k(U)}{B_k} \le \frac{10/12 + \frac{3}{2}(11)/144}{2 - 1/144} = \frac{273/288}{574/288} = \frac{39}{82} < \frac{1}{2} = \frac{1}{1 \cdot K}.$$
- **Value of $K$ throughout the family:** $K = 2$ for every $\varepsilon \in (0, 1]$ and $M \ge 2$. Since $\varepsilon > 0$,
  $$1 + \varepsilon < 1 + \frac{3}{2}\varepsilon < 1 + 2\varepsilon + \varepsilon^2 = (1 + \varepsilon)^2,$$
  so $1 < \log V / \log(1+\varepsilon) < 2$, giving $K = \max\{1, \lceil \log V / \log(1+\varepsilon) \rceil\} = 2$.

## 3. Single-Target Binary Signal and Allocations

For fixed $t \in \{1, \dots, M\}$, the sender reveals the single binary indicator of whether $(v_h, v_{q_t}) \ne (V, V)$:

- **Signal realization $E_1 = \{(v_h, v_{q_t}) \ne (V, V)\}$** (probability $1 - (1-p)^2 = 2p - p^2$):
  - For $i \in C_t = \{h, q_t\}$, $\mathbb{P}(v_i = 1 \mid E_1) = p / (2p - p^2) = 1/(2-p)$, so $\mu_i = 1 + \frac{3}{2}\varepsilon \frac{1-p}{2-p} < 1 + \frac{3}{4}\varepsilon = v_G$ (since $p > 0$).
  - For $i \in Q \setminus C_t$, the signal is independent of $v_i$, so $\mu_i = 1 + \frac{3}{2}\varepsilon(1-p) \ge 1 + \varepsilon > v_G$ (for $0 < p \le 1/3$).
  - Under exact greedy selection (order $Q \setminus C_t$, then $G$, then $C_t$):
    - **$Q \setminus C_t$:** each leaf $q_\ell$ ($\ell \ne t$) covers its modular term $W_M$ and all coverage sets $C_\ell \cup \{g_r\}$ for $r = \ell, \dots, M$, receiving $x_{q_\ell} = W_M + (M - \ell + 1)W_\ell$.
    - **$g_1, \dots, g_{t-1}$:** receive $0$, since every set $C_\ell \cup \{g_r\}$ containing them has $\ell \le r < t$ and is already covered by $q_\ell \in Q \setminus C_t$.
    - **$g_t, \dots, g_M$:** each $g_r$ ($r \ge t$) covers the unique remaining uncovered set $C_t \cup \{g_r\}$ of weight $W_t$, receiving $x_{g_r} = W_t$.
    - **$C_t = \{h, q_t\}$:** all coverage terms are already covered, so $h$ and $q_t$ receive only their modular weights, $x_h = x_{q_t} = W_M$.

- **Signal realization $E_0 = \{(v_h, v_{q_t}) = (V, V)\}$** (probability $(1-p)^2$):
  - For $i \in C_t$, $\mu_i = V = 1 + \frac{3}{2}\varepsilon$, strictly above $\mu_j = 1 + \frac{3}{2}\varepsilon(1-p)$ for $j \in Q \setminus C_t$ and strictly above $v_G$.
  - Under exact greedy selection (order $C_t$, then $Q \setminus C_t$, then $G$):
    - **$C_t = \{h, q_t\}$:** takes all coverage weight plus modular weight $W_M$ each. Breaking the tie at $V$ in favor of $h$ gives $x_h = W_M + \sum_{\ell=1}^M (M-\ell+1)W_\ell$ and $x_{q_t} = W_M$. (If the tie were broken in favor of $q_t$, then $x_{q_t} = W_M + (M-t+1)W_t$ and $x_h = W_M + \sum_{\ell \ne t}(M-\ell+1)W_\ell$.)
    - **$Q \setminus C_t$:** since $h \in C_\ell$ for all $\ell$, all coverage terms are already covered; each $q_\ell$ ($\ell \ne t$) receives only $x_{q_\ell} = W_M$.
    - **$g_1, \dots, g_{t-1}$ and $g_t, \dots, g_M$:** all receive $0$.

Consequently, every $i \in Q$ has $x_i \ge W_M$ on both realizations and hence $U_i \ge W_M$; each of $g_1, \dots, g_{t-1}$ has $U_{g_r} = 0$; and each of $g_t, \dots, g_M$ ($M-t+1 \ge 1$ items) has $U_{g_r} = (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t$. Since $W_M > (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t$ for $\varepsilon \in (0,1]$ and $0 < p \le 1/3$ (indeed $\frac{7}{4}(2p-p^2) \le \frac{35}{36} < 1$), the $t$ smallest utilities are $g_1, \dots, g_{t-1}$ and one item from $\{g_t, \dots, g_M\}$, yielding
$$B_t \ge L_t(U) = \left(1 + \frac{3}{4}\varepsilon\right)(2p - p^2)W_t = \Omega(pW_t) > 0.$$

## 4. Upper Bound on $L_t(U)$ from Polymatroid Optimality and Geometric Weights

Under any approximate-receiver policy $\sigma$, since $K = 2$ and $V = 1 + \frac{3}{2}\varepsilon \in (1+\varepsilon, (1+\varepsilon)^2)$, the rounded weights satisfy $\tilde{\mu}_i(s) \in \{1, 1+\varepsilon\}$:

1. **Level sets:** Every target $g \in G$ has deterministic posterior mean $\mu_g(s) = v_G = 1 + \frac{3}{4}\varepsilon < 1 + \varepsilon$, so $\tilde{\mu}_g(s) = 1$. In $Q$, $H(s) = \{i \in Q : \mu_i(s) \ge 1+\varepsilon\}$ is precisely the set of elements in $E$ with rounded weight $1+\varepsilon$, while $L(s) \cup G$ (with $L(s) = Q \setminus H(s)$) all have rounded weight $1$.
2. **Tightness on $H(s)$:** Because $x = x(s)$ maximizes $\sum_{i \in E} \tilde{\mu}_i(s) x_i$ over the polymatroid $\{x \ge 0 : \sum_{i \in S} x_i \le f(S)\}$, optimality prioritizes the strictly higher-weight set $H(s)$ and makes it tight:
   $$\sum_{i \in H(s)} x_i = f(H(s)).$$
   (For randomized tie-breaking, this holds for every allocation in the receiver's support given $s$.)
3. **Feasibility on $H(s) \cup S_t$:** Let $S_t = \{g_1, \dots, g_t\}$. Since $H(s) \cap S_t = \emptyset$, feasibility gives $\sum_{i \in H(s)} x_i + \sum_{r=1}^t x_{g_r} \le f(H(s) \cup S_t)$. Subtracting $\sum_{i \in H(s)} x_i = f(H(s))$ yields
   $$\sum_{r=1}^t x_{g_r} \le f(H(s) \cup S_t) - f(H(s)).$$
   In $f(H(s) \cup S_t) - f(H(s))$, the modular term $W_M |S \cap Q|$ cancels (as $S_t \cap Q = \emptyset$), and a coverage term $W_\ell \mathbf{1}\{S \cap (C_\ell \cup \{g_r\}) \ne \emptyset\}$ ($\ell \le r \le M$) jumps from $0$ to $1$ iff $H(s) \cap C_\ell = \emptyset$ (equivalently $C_\ell \subseteq L(s)$) and $g_r \in S_t$ (i.e., $r \le t$). There are $t - \ell + 1$ such indices $r$ for each $1 \le \ell \le t$, and none for $\ell > t$, so
   $$f(H(s) \cup S_t) - f(H(s)) = W_t \mathbf{1}\{C_t \subseteq L(s)\} + \sum_{\ell=1}^{t-1} (t - \ell + 1) W_\ell \mathbf{1}\{C_\ell \subseteq L(s)\}.$$
4. **Geometric tail bound:** Using $\mathbf{1}\{C_\ell \subseteq L(s)\} \le 1$, $t - \ell + 1 \le t \le M$, and $W_\ell = B^\ell$ ($B = M^4 + 1 > 1$),
   $$\sum_{\ell=1}^{t-1} (t - \ell + 1) W_\ell \mathbf{1}\{C_\ell \subseteq L(s)\} \le M \sum_{\ell=1}^{t-1} B^\ell = M \frac{B^t - B}{B - 1} < W_t \frac{M}{B - 1}.$$
   (The strict inequality also holds for $t = 1$, where the sum is $0$.) Hence, pointwise for every signal realization $s$,
   $$\sum_{r=1}^t x_{g_r}(s) < W_t\!\left(\mathbf{1}\{C_t \subseteq L(s)\} + \frac{M}{B - 1}\right).$$
5. **Bound on $L_t(U)$:** Since $|S_t| = t$, the sum of the $t$ smallest utilities $L_t(U)$ is at most $\sum_{r=1}^t U_{g_r}$. Every $g_r$ has deterministic quality $1 + \frac{3}{4}\varepsilon$, so taking expectations gives
   $$L_t(U) \le \sum_{r=1}^t \mathbb{E}\!\left[\left(1 + \frac{3}{4}\varepsilon\right) x_{g_r}(s)\right] \le \left(1 + \frac{3}{4}\varepsilon\right) W_t\!\left(\mathbb{P}(C_t \subseteq L(s)) + \frac{M}{B - 1}\right).$$

## 5. Derivation of the Conservation Bound and Decoupling

1. **Single-agent obedience inequality:** For every $i \in Q$, $v_i \in \{1, 1 + \frac{3}{2}\varepsilon\}$, so
   $$v_i - (1 + \varepsilon) = \frac{\varepsilon}{2} - \frac{3\varepsilon}{2}\mathbf{1}\{v_i = 1\}.$$
   Let $F \subseteq A_i = \{\mu_i(s) < 1 + \varepsilon\}$ be any signal-measurable event. By the tower property,
   $$0 \ge \mathbb{E}\!\left[\mathbf{1}_F\bigl(\mu_i(s) - (1+\varepsilon)\bigr)\right] = \mathbb{E}\!\left[\mathbf{1}_F\bigl(v_i - (1+\varepsilon)\bigr)\right] = \frac{\varepsilon}{2}\mathbb{P}(F) - \frac{3\varepsilon}{2}\mathbb{E}\!\left[\mathbf{1}_F \mathbf{1}\{v_i = 1\}\right].$$
   Since $\varepsilon > 0$, dividing by $\varepsilon/2$ yields
   $$\mathbb{P}(F) \le 3\,\mathbb{E}\!\left[\mathbf{1}_F \mathbf{1}\{v_i = 1\}\right].$$
2. **Application to $h$ and to $C_t$:**
   - Taking $i = h$ and $F = A_h$:
     $$\mathbb{P}(A_h) \le 3\,\mathbb{E}\!\left[\mathbf{1}_{A_h}\mathbf{1}\{v_h = 1\}\right] \le 3\,\mathbb{P}(v_h = 1) = 3p.$$
   - For each $t \in \{1, \dots, M\}$, $\{C_t \subseteq L(s)\} = A_h \cap A_{q_t}$ is a signal-measurable subset of $A_{q_t}$. Taking $i = q_t$ and $F = A_h \cap A_{q_t}$:
     $$\mathbb{P}(C_t \subseteq L(s)) \le 3\,\mathbb{E}\!\left[\mathbf{1}_{A_h \cap A_{q_t}}\mathbf{1}\{v_{q_t} = 1\}\right] \le 3\,\mathbb{E}\!\left[\mathbf{1}_{A_h}\mathbf{1}\{v_{q_t} = 1\}\right].$$
   - Summing over $t = 1, \dots, M$ and setting $S' = \sum_{t=1}^M \mathbf{1}\{v_{q_t} = 1\} \in \mathbb{Z}_{\ge 0}$:
     $$\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 3\,\mathbb{E}\!\left[\mathbf{1}_{A_h} S'\right].$$
3. **Pointwise decoupling:** For every $b \in \{0, 1\}$ and $k \in \mathbb{Z}_{\ge 0}$, $bk \le b + \binom{k}{2}$ (trivial for $b = 0$ since $\binom{k}{2} \ge 0$; for $b = 1$, $1 + \frac{k(k-1)}{2} - k = \frac{(k-1)(k-2)}{2} \ge 0$ for all integers $k \ge 0$). Applying this pointwise with $b = \mathbf{1}_{A_h}$ and $k = S'$ and taking expectations gives
   $$\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 3\,\mathbb{E}\!\left[\mathbf{1}_{A_h} + \binom{S'}{2}\right] = 3\,\mathbb{P}(A_h) + 3\,\mathbb{E}\!\left[\binom{S'}{2}\right].$$
   Using $\mathbb{P}(A_h) \le 3p$ bounds the first term by $9p$. For the second term, $\binom{S'}{2} = \sum_{1 \le t < u \le M} \mathbf{1}\{v_{q_t} = 1\}\mathbf{1}\{v_{q_u} = 1\}$; mutual independence of the leaf qualities with $\mathbb{P}(v_{q_t} = 1) = p$ gives $\mathbb{E}[\binom{S'}{2}] = \binom{M}{2}p^2 = \frac{1}{2}M(M-1)p^2$. Therefore,
   $$\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 9p + \frac{3}{2}M(M-1)p^2.$$
- **Why this handles arbitrary correlation between $A_h$ and the leaf qualities:** A joint signal kernel can correlate $A_h$ arbitrarily with $(v_{q_1}, \dots, v_{q_M})$, so $\mathbb{E}[\mathbf{1}_{A_h} S']$ cannot generally be factored as $\mathbb{P}(A_h)\mathbb{E}[S']$. Because $\mathbf{1}_{A_h} S' \le \mathbf{1}_{A_h} + \binom{S'}{2}$ holds pointwise on every outcome, linearity of expectation splits the product into two separate terms without any independence assumption between $A_h$ and $S'$: $\mathbf{1}_{A_h}$ depends only on the hub event (controlled by single-agent obedience on $h$ alone), and $\binom{S'}{2}$ depends only on the exogenous leaf qualities (evaluated purely from leaf independence, regardless of the signal).

## 6. Counterfactual: Replacing $p = 1/M^2$ with $p = 1/M$ ($M \ge 3$)

- **Which parts of the argument still hold:**
  - **$K$:** Unchanged; $V = 1 + \frac{3}{2}\varepsilon$ still lies in $(1+\varepsilon, (1+\varepsilon)^2)$, so $K = 2$ for all $\varepsilon \in (0,1]$.
  - **Lower bound on $B_t$:** Still holds. Because $M \ge 3$, $p = 1/M$ still satisfies $0 < p \le 1/3$. Thus on $E_1$, $C_t$ has posterior mean strictly below $v_G$ while $Q \setminus C_t$ has posterior mean $1 + \frac{3}{2}\varepsilon(1-p) \ge 1 + \varepsilon > v_G$; on $E_0$, $C_t$ still takes all coverage weight and $G$ gets $0$; and $(1+\frac{3}{4}\varepsilon)(2p - p^2)W_t \le \frac{7}{4}(\frac{2}{3} - \frac{1}{9})W_M = \frac{35}{36}W_M < W_M$. Hence
    $$B_t \ge \left(1 + \frac{3}{4}\varepsilon\right)(2p - p^2)W_t = \left(1 + \frac{3}{4}\varepsilon\right)\left(\frac{2}{M} - \frac{1}{M^2}\right)W_t = \Omega(pW_t) > 0.$$
  - **Polymatroid upper bound and tail $M/(B-1)$ relative to $p/M$:** The bound $L_t(U) \le (1+\frac{3}{4}\varepsilon)W_t(\mathbb{P}(C_t \subseteq L(s)) + M/(B-1))$ does not depend on $p$ and still holds. Here $M/(B-1) = M/M^4 = 1/M^3$, while $p/M = 1/M^2$, so the tail is **strictly smaller** than $p/M$ by an extra factor of $1/M$:
    $$\frac{M}{B-1} = \frac{1}{M^3} = \frac{p}{M^2} < \frac{p}{M} \qquad (M \ge 3).$$
  - **Conservation bound:** The general inequality $\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 9p + \frac{3}{2}M(M-1)p^2$ holds for all $p \in (0,1]$, so it still holds. Substituting $p = 1/M$ gives
    $$\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le \frac{9}{M} + \frac{3}{2}M(M-1)\frac{1}{M^2} = \frac{3}{2} + \frac{15}{2M}.$$
    Unlike the $p = 1/M^2$ case (where $\frac{3}{2}M(M-1)p^2 = O(1/M^2) \to 0$), the quadratic term now stays $\Theta(1)$ (approaching $3/2$).

- **Limit of the averaged ratio upper bound as $M \to \infty$:** Averaging $L_t(U)/B_t$ over $t = 1, \dots, M$ gives
  $$\min_{1 \le k \le n} \frac{L_k(U)}{B_k} \le \frac{1}{M}\sum_{t=1}^M \frac{L_t(U)}{B_t} \le \frac{\frac{1}{M}\bigl(\frac{3}{2} + \frac{15}{2M}\bigr) + \frac{1}{M^3}}{\frac{2}{M} - \frac{1}{M^2}} = \frac{\frac{3}{2} + \frac{15}{2M} + \frac{1}{M^2}}{2 - \frac{1}{M}} = \frac{3M^2 + 15M + 2}{2M(2M - 1)}.$$
  As $M \to \infty$, this upper bound converges to
  $$\lim_{M \to \infty} \frac{\frac{3}{2} + \frac{15}{2M} + \frac{1}{M^2}}{2 - \frac{1}{M}} = \frac{3}{4}$$
  (approaching $3/4$ from above; if the tail is relaxed to $p/M = 1/M^2$, the numerator becomes $\frac{3}{2} + \frac{17}{2M}$ and still converges to $3/4$).

- **Conclusion on simultaneous approximation for the modified instances:**
  - Because $K = 2$, the target benchmark is $1/(CK) = 1/(2C) \le 1/2$ for every $C \ge 1$, whereas the upper bound stays strictly above $3/4 > 1/2$ for all $M \ge 3$. Thus, this proof **fails to refute** FE-255 on the $p = 1/M$ family — it cannot rule out a $1/(CK)$ guarantee for any constant $C \ge 1$ (not even $C = 1$).
  - It does still rule out simultaneous approximation strictly better than $3/4$ asymptotically: specifically, $\frac{3M^2 + 15M + 2}{2M(2M-1)} < 1$ holds for all $M \ge 18$ (at $M = 17$ it is $1124/1122 > 1$; at $M = 18$ it is $311/315 < 1$), so exact simultaneous attainment ($1$-factor) is impossible for $M \ge 18$, and any constant factor strictly above $3/4$ is impossible for sufficiently large $M$.
  - However, failure of the upper bound to go below $1/2$ is **not** a positive guarantee: from [one-pager.md](../one-pager.md) alone, we cannot determine whether a simultaneous $1/(CK)$ (or $1/2$, or $3/4$) approximation actually exists on the $p = 1/M$ instances.
