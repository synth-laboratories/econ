# Comprehension check

**12/12 on the assessed page, including 2/2 on the required counterfactual.** This is an automated check. Human review remains pending.

An independent blind grader received only the [one-pager](../one-pager.md), all six [questions](../exercise.md), the [marking key](marking-key.md) and the [response](reader-response.md), with no proof, hints or prior conversation. Each question was graded strictly against the marking key on a 0–2 scale (12 total; 12/12 including 2/2 on Q6 required for pass). The test checks whether an automated reader can reconstruct the explanation. It does not measure human comprehension.

## Assessment record

- FE255 · 12/12 · Counterfactual 2/2 · Pass

## Recorded reasoning for each mark

1. **2/2** Correctly states that only the sender observes the independent qualities $v_i \in [1,V]$ and commits to a joint signal kernel (allowing public randomization and randomized tie-breaking), while the receiver sees only the signal and chooses a feasible polymatroid allocation $x \ge 0$ with $\sum_{i \in S} x_i \le f(S)$. Gives the exact $K$ formula, the partition of $[1,V]$ at interior powers of $1+\varepsilon$ with left endpoints included and $V$ in the final interval (including the $K=1$ case), downward rounding to $\tilde{\mu}_i$, and the definitions of $U_i = \mathbb{E}[v_i x_i]$, $L_k(U)$ and $B_k$.

2. **2/2** States the exact negated quantifier order ($\forall C \ge 1\,\exists \varepsilon\,\exists \mathcal{I}\,\forall \sigma\,\exists k,\,L_k(U) < B_k/(CK)$) and notes the stronger $\forall \varepsilon \in (0,1]$ version actually proved. Identifies $M = \lceil 14C \rceil$ and all parameters derived from it ($n = 2M+1$, $p = 1/M^2$, $B = M^4+1$, $W_t = B^t$, hence $f$), while noting $\varepsilon$, $V$, $v_G$ and $K$ do not depend on $C$. Verifies the concrete $C = 1$ refutation at $M = 12$ ($n = 25$, ratio $\le 39/82 < 1/2$) and proves $1+\varepsilon < V = 1+\frac{3}{2}\varepsilon < (1+\varepsilon)^2$, so $K = 2$ throughout.

3. **2/2** Describes the binary signal indicating $(v_h, v_{q_t}) \ne (V,V)$ (probability $2p-p^2$), verifies that for $0 < p \le 1/3$ both elements of $C_t$ fall strictly below $v_G$ while $Q \setminus C_t$ stays at least $1+\varepsilon > v_G$, and derives the exact allocations for $Q \setminus C_t$, $g_1,\dots,g_{t-1}$, $g_t,\dots,g_M$ and $C_t$ on both realizations (including both tie-break orders between $h$ and $q_t$ on $(V,V)$). Checks $W_M > (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t$ via $\frac{7}{4}(2p-p^2) \le \frac{35}{36} < 1$, identifies the $t$ smallest utilities as $t-1$ zeros plus one entry $(1+\frac{3}{4}\varepsilon)(2p-p^2)W_t$, and concludes $B_t \ge (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t = \Omega(pW_t) > 0$.

4. **2/2** Establishes $\tilde{\mu}_g(s) = 1$ for all $g \in G$ and identifies $H(s) = \{i \in Q : \mu_i(s) \ge 1+\varepsilon\}$ as the sole weight-$(1+\varepsilon)$ set, so polymatroid maximality under $\tilde{\mu}$ forces $\sum_{i \in H(s)} x_i = f(H(s))$ (including under randomized tie-breaking). Applies feasibility on $H(s) \cup S_t$, expands $f(H(s) \cup S_t) - f(H(s))$ into $W_t\mathbf{1}\{C_t \subseteq L(s)\} + \sum_{\ell=1}^{t-1}(t-\ell+1)W_\ell\mathbf{1}\{C_\ell \subseteq L(s)\}$, bounds the geometric tail strictly below $\frac{M}{B-1}W_t$ (including $t=1$), and concludes $L_t(U) \le \sum_{r=1}^t U_{g_r} \le (1+\frac{3}{4}\varepsilon)W_t(\mathbb{P}(C_t \subseteq L(s)) + M/(B-1))$.

5. **2/2** Derives $\mathbb{P}(F) \le 3\mathbb{E}[\mathbf{1}_F\mathbf{1}\{v_i=1\}]$ for any signal-measurable $F \subseteq A_i$ from $v_i - (1+\varepsilon) = \frac{\varepsilon}{2} - \frac{3\varepsilon}{2}\mathbf{1}\{v_i=1\}$ and the tower property. Obtains $\mathbb{P}(A_h) \le 3p$ and $\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 3\mathbb{E}[\mathbf{1}_{A_h}S']$, verifies $bk \le b + \binom{k}{2}$ pointwise for $b \in \{0,1\}$ and $k \in \mathbb{Z}_{\ge 0}$ via $\frac{(k-1)(k-2)}{2} \ge 0$, explains why pointwiseness handles arbitrary signal-induced correlation between $A_h$ and the leaf qualities, and applies leaf independence to get $9p + \frac{3}{2}M(M-1)p^2$.

6. **2/2** Confirms that $K = 2$, the witness lower bound $B_t \ge (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t > 0$ (since $p = 1/M \le 1/3$ for $M \ge 3$), the tail bound $M/(B-1) = 1/M^3 < 1/M^2 = p/M$, and the conservation bound $\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 9p + \frac{3}{2}M(M-1)p^2 = \frac{3}{2} + \frac{15}{2M}$ all survive. Substitutes $p = 1/M$ into the averaged ratio bound to obtain $\frac{3/2 + 15/(2M) + 1/M^2}{2 - 1/M} = \frac{3M^2 + 15M + 2}{2M(2M-1)}$ (also noting the relaxed-tail numerator $\frac{3}{2} + \frac{17}{2M}$), proves it stays strictly above $3/4$ and converges to $3/4 > 1/2 = 1/K$, notes the exact threshold $M \ge 18$ where it drops below $1$ ($1124/1122$ at $M = 17$, $311/315$ at $M = 18$), and properly concludes that the argument fails to refute any $C \ge 1$ on these instances without proving that a simultaneous constant-factor policy exists.

The page, exercise and marking key are consistent. Minor editorial notes that did not affect scoring: question 3's response uses $v_i \ge 1$ implicitly from question 1 when writing $U_i \ge W_M$, and question 6 covers single-agent obedience implicitly by stating that the conservation bound derived in question 5 holds verbatim for all $p \in (0,1]$ (matching question 6's prompt wording).

## Version

- One-pager · `b8ff45561ef73c053c18138ef67b2d9a84129d8a2f01f031ddbb0cf40691f9bd`
- Assessment · `60a0a33687fdd140c591de4e57e0582eb5f71d040dba2a0e0452734480a92173`
- Marking key · `ae17645648e24a037b8c49a4b32fd2e5e1e65fb777b7b37645645f30d5f9f7d5`
- Response · `a3d7d50ff5c73b089cb20f1d8fb5733aaeed174da2f317142373803f9f75ae39`
