# Comprehension check

**12/12 on the assessed page, including 2/2 on the required counterfactual.** This is an automated check. Human review remains pending.

An independent blind grader received only the [one-pager](../one-pager.md), all six [questions](../exercise.md), the frozen [marking key](marking-key.md), and the [response](reader-response.md). No proof, extra files, or prior conversation history were read. The check verifies whether the response reconstructs the explanation to the marking key; it does not measure human comprehension.

## Assessment record

- FE274 blind grading · 12/12 · Counterfactual 2/2 · Pass

## Recorded reasoning for each mark

1. **2/2** States finite sets of unit-weight players choosing nonempty resource subsets, nonnegative degree-$\le d$ polynomial latencies (allowing the zero polynomial) with $\mathrm{OPT}(G) > 0$, instance- and population-independent local rules $T(\ell)(k) \in \mathbb{R}$ for $k \in \mathbb{Z}_{\ge 1}$, effective-cost minimization versus social-cost ratios $C(s)/\mathrm{OPT}(G)$ excluding tolls, $P_d$ as the infimum over local rules of the worst-case ratio across general games, and $Q_d$ as the worst-case untolled ratio when each player picks one eligible machine sharing a single latency polynomial.

2. **2/2** Derives $M_k = m!\,p_k \in \mathbb{Z}_{\ge 1}$ and $kM_k = y_{k-1}M_{k-1}$, placing load $k$ on level-$k$ machines in $s$ with each player's unique alternative at load exactly $k-1$. Shows deviation yields load $(k-1)+1 = k$ and identical effective cost $\ell_j(k) + T(\ell_j)(k)$ under every real local rule $T$ (including negative or non-monotone rules), verifies $\mathrm{OPT}(G) \ge n \ge 1 > 0$ via $x^{j+1} \ge x$, and concludes $C(s)/\mathrm{OPT}(G) \ge C(s)/C(s^*) = R_j(\mathbf{y})$ and $L^*_{\le d} \le \min(P_d, Q_d)$.

3. **2/2** Gives the exact recurrence $c_j(0) = 0$, $c_j(k+1) = \inf_{y \in \mathbb{Z}_{\ge 1}}(L_j^* y^{j+1} + k c_j(k) - k^{j+1})/y$; proves attainment from $L_j^* \ge 1$ and $j \ge 1$ forcing the objective above $f_k(1)$ for large $y$; weights the attained equalities by $p_k(\mathbf{y})$ and telescopes against $R_j(\mathbf{y}) \le L_j^*$ to force $c_j(m) \ge m^j$; and concludes $k^{j+1} + y c_j(k+1) - k c_j(k) \le L_j^* y^{j+1}$ for all integers $k, y \ge 0$ (handling $y \ge 1$ and $y = 0$ explicitly).

4. **2/2** Establishes finite attainment of $\tilde{c}_j(k) = \min_{m \ge k} c_j(m)$ from $c_j(m) \ge m^j$, proves monotonicity from nested feasible sets, and verifies $\tilde{c}_j(0) = 0$ and $\tilde{c}_j(k) \ge k^j$. In the case $\tilde{c}_j(k) < c_j(k)$, identifies a minimizer $m^* > k$ (yielding $\tilde{c}_j(k+1) = \tilde{c}_j(k)$ and $c_j(m^*+1) \ge \tilde{c}_j(k)$) and the largest $0 \le r^* < k$ with $c_j(r^*) \le \tilde{c}_j(k)$ (yielding $c_j(r^*+1) > \tilde{c}_j(k)$), then applies convexity of $h(x) = x^{j+1} + (y - x)\tilde{c}_j(k)$ on $[0, \infty)$ to get $h(k) \le \max\{h(r^*), h(m^*)\} \le L_j^* y^{j+1}$ with no constant loss.

5. **2/2** Defines $\tilde{c}_0(k) = \mathbf{1}_{k \ge 1}$, $c^*(\ell)(k) = \sum_{j=0}^d a_j \tilde{c}_j(k)$, and $T^*(\ell)(k) = c^*(\ell)(k) - \ell(k)$ ($k \ge 1$), verifying zero and constant latencies, linearity, nonnegativity ($T^*(0) = 0$), monotonicity of $c^*(\ell)$, and the combined resource smoothness inequality with $L^*_{\le d}$. Uses monotonicity both to replace $c^*(\ell_e)(x_e)$ by $c^*(\ell_e)(x_e + 1)$ on $e \in s_i^* \cap s_i$ for $P_d \le L^*_{\le d}$ and to convert $x_e(s) \le x_{e'}(s) + 1$ (from strict monotonicity of non-constant $\ell$ on $\mathbb{Z}_{\ge 1}$) into an equilibrium condition under $T^*$ for $Q_d \le L^*_{\le d}$, while handling constant positive latencies directly (ratio $1 \le L^*_{\le d}$).

6. **2/2** Correctly identifies what survives ($T$ remains an allowable linear nonnegative local rule with $T(0) = 0$, $c_j(0) = 0$, $c_j(k) \ge k^j$, the exact smoothness inequality with $L^*_{\le d}$, the constant-latency $Q_d$ case, and the lower bound $L^*_{\le d} \le \min(P_d, Q_d)$). Correctly pinpoints both proof steps losing their guarantee without monotonicity of $c(\ell)$: replacing $c(\ell_e)(x_e)$ by $c(\ell_e)(x_e + 1)$ on $e \in s_i^* \cap s_i$ in $P_d \le L^*_{\le d}$, and deducing $c(\ell)(x_e(s)) \le c(\ell)(x_{e'}(s) + 1)$ from $x_e(s) \le x_{e'}(s) + 1$ for non-constant latencies in $Q_d \le L^*_{\le d}$ (plus the downstream $s_i^* \cap s_i$ step). Rightly concludes that omitting monotonization removes the proof guarantee for raw $T$ without refuting raw $T$ or the theorem $P_d = Q_d = L^*_{\le d}$ (which still holds via $T^*$).

The page, exercise, and marking key are consistent; a minor phrasing note is that `one-pager.md` writes "nonnegative degree-$\le d$ latency polynomials" while implicitly using nonnegative coefficients $a_j \ge 0$ (which the response notes explicitly).

## Version

- One-pager · `b0d7e602261fafdc8c7bbd93e2050bd7c9a7a1ea9e74e94a68c93588d90dacb4`
- Assessment · `c33cec88e785daeea1507c279812f7127157f4d1b5fcae3308c95cc69d7ab2f5`
- Marking key · `4c64b9ac6746f9ae93c1bce4af11f5bdb7cc58ff3ad7fc98e7987edcbc6761c9`
- Response · `1ec0d8f61fb49f64694c21cd0c0666f0d31887fb54acbaf0689c312613a23a35`
