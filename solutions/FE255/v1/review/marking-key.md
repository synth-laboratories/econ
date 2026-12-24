# FE255 · Marking key

Total: **12 points** (2 points per question). Award partial credit (1/2) when the core idea is right but a key quantifier, inequality, or edge case is omitted.

## Q1 — Model and definitions (2 points)
- **1 pt:** Only the sender observes the realized independent qualities $v_i \in [1,V]$ and commits to a joint signal kernel (with public randomization and randomized tie-breaking); the receiver observes the signal and chooses a feasible allocation $x \ge 0$ with $\sum_{i \in S} x_i \le f(S)$.
- **1 pt:** For $\varepsilon \in (0,1]$ and $K = \max\{1, \lceil \log V/\log(1+\varepsilon) \rceil\}$, the approximate receiver rounds each posterior mean $\mu_i$ down to the left endpoint $\tilde{\mu}_i$ of its interval in the partition of $[1,V]$ at interior powers of $1+\varepsilon$ (left endpoints included, $V$ in the last interval). Actual expected utilities are $U_i = \mathbb{E}[v_i x_i]$, $L_k(U)$ sums the $k$ smallest coordinates of $U$, and $B_k$ is the supremum of $L_k(U)$ over exact-selection policies.

## Q2 — Quantifiers and parameters (2 points)
- **1 pt:** Disproving FE-255 requires showing that for every constant $C \ge 1$ there exist an instance, $\varepsilon \in (0,1]$, and some $k \in \{1,\dots,n\}$ such that every approximate-receiver policy $\sigma$ satisfies $L_k(U(\sigma)) < B_k/(CK)$ (negating $\exists C \ge 1\,\forall \mathcal{I}\,\forall \varepsilon\,\exists \sigma\,\forall k$).
- **1 pt:** Taking $M = \lceil 14C \rceil$ (so $n = 2M+1$) defeats any $C \ge 1$ for every $\varepsilon \in (0,1]$; already $M = 12$ ($n = 25$) achieves ratio at most $39/82 < 1/2$, refuting $C = 1$. Throughout, $V = 1+\frac{3}{2}\varepsilon$ satisfies $1+\varepsilon < V < (1+\varepsilon)^2$, so $K = 2$.

## Q3 — Exact-selection benchmark witness (2 points)
- **1 pt:** Reveals only whether $(v_h, v_{q_t}) \ne (V,V)$ (probability $2p-p^2$). Because $0 < p \le 1/3$, on that event both agents in $C_t$ have posterior mean strictly below $v_G$ while $Q \setminus C_t$ stays strictly above $v_G$, releasing $W_t$ to each of $g_t,\dots,g_M$ and $0$ to $g_1,\dots,g_{t-1}$; on $(V,V)$ the hub takes all coverage weight and $G$ gets $0$.
- **1 pt:** Every $i \in Q$ receives at least $W_M$ (with $v_i \ge 1$), and $W_M > (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t$, so the $t$ smallest expected utilities consist of $t-1$ zeros and one entry $(1+\frac{3}{4}\varepsilon)(2p-p^2)W_t$, giving $B_t \ge (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t > 0$.

## Q4 — Approximate-receiver upper bound (2 points)
- **1 pt:** Every $g \in G$ has $\tilde{\mu}_g = 1$, so exact maximality under $\tilde{\mu}$ forces $\sum_{i \in H(s)} x_i = f(H(s))$ a.s., where $H(s) = \{i \in Q : \mu_i(s) \ge 1+\varepsilon\}$ and $L(s) = Q \setminus H(s)$. Feasibility on $S_t = \{g_1,\dots,g_t\}$ then gives $\sum_{r=1}^t x_{g_r} \le f(H(s)\cup S_t) - f(H(s))$.
- **1 pt:** Expanding $f(H(s)\cup S_t) - f(H(s))$ leaves $W_t\mathbf{1}\{C_t \subseteq L(s)\}$ plus lower-index terms $\sum_{\ell=1}^{t-1}(t-\ell+1)W_\ell\mathbf{1}\{C_\ell \subseteq L(s)\}$. Since $W_\ell = B^\ell$ with $B = M^4+1$, the geometric tail is strictly less than $\frac{M}{B-1}W_t$, yielding $L_t(U) \le \sum_{r=1}^t U_{g_r} \le (1+\frac{3}{4}\varepsilon)W_t(\mathbb{P}(C_t \subseteq L(s)) + M/(B-1))$.

## Q5 — Conservation bound and decoupling (2 points)
- **1 pt:** From $v_i - (1+\varepsilon) = \frac{\varepsilon}{2} - \frac{3\varepsilon}{2}\mathbf{1}\{v_i=1\}$, any signal event $F \subseteq A_i = \{\mu_i(s) < 1+\varepsilon\}$ obeys $\mathbb{P}(F) \le 3\mathbb{E}[\mathbf{1}_F\mathbf{1}\{v_i=1\}]$. Taking $F = A_h$ yields $\mathbb{P}(A_h) \le 3p$; taking $F = A_h \cap A_{q_t}$ and summing over $t$ yields $\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 3\mathbb{E}[\mathbf{1}_{A_h} S']$ with $S' = \sum_{t=1}^M \mathbf{1}\{v_{q_t}=1\}$.
- **1 pt:** For $b \in \{0,1\}$ and integer $k \ge 0$, $bk \le b + \binom{k}{2}$ holds pointwise (trivially for $b=0$; for $b=1$, $1 + \frac{k(k-1)}{2} - k = \frac{(k-1)(k-2)}{2} \ge 0$). Because it holds pointwise, taking expectations handles arbitrary correlation between $A_h$ and $S'$ without needing independence between them; leaf independence then evaluates $\mathbb{E}[\binom{S'}{2}] = \frac{M(M-1)}{2}p^2$, giving $9p + \frac{3}{2}M(M-1)p^2$.

## Q6 — Counterfactual: $p = 1/M$ with $M \ge 3$ (2 points)
- **1 pt (what survives):** $K = 2$ is unchanged; because $0 < p = 1/M \le 1/3$, the witness lower bound $B_t \ge (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t > 0$ still holds; the geometric tail satisfies $M/(B-1) = 1/M^3 \le 1/M^2 = p/M$; and both single-agent obedience and the conservation bound $\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 9p + \frac{3}{2}M(M-1)p^2$ still hold verbatim.
- **1 pt (what breaks and conclusion):** Substituting $p = 1/M$ into the averaged ratio bound yields $\frac{10/M + \frac{3}{2}(1-1/M)}{2 - 1/M} = \frac{3M+17}{4M-2}$ (or $\frac{3/2 + 15/(2M) + 1/M^2}{2 - 1/M}$ keeping the exact tail $1/M^3$), which stays strictly above $\frac{3}{4}$ and tends to $\frac{3}{4} > \frac{1}{2} = \frac{1}{K}$ as $M \to \infty$. Thus the certificate loses its guarantee to refute $C = 1$ (or any $C \ge 1$) on these instances — while not proving that a constant-factor simultaneous policy exists for them.
