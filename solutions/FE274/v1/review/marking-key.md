# FE274 · Marking key

Total: **12 points** (2 points per question). Grade strictly against `one-pager.md`.

## Q1 — Model, local rules, and definitions of $P_d$ and $Q_d$ (2 points)

- **2/2:** States all core ingredients: finite sets of unit-weight players choosing nonempty subsets of resources; nonnegative degree-$\le d$ polynomial latencies (allowing the zero polynomial) with strictly positive minimum social cost $\mathrm{OPT}(G) > 0$; local rules $T(\ell)(k) \in \mathbb{R}$ depending only on the latency polynomial $\ell$ and positive integer load $k$ (same rule across all instances and population sizes); players minimize latency plus toll at resulting loads, while the ratio is social cost over $\mathrm{OPT}(G)$ excluding tolls; $P_d = \inf_T \sup_{G, s}$ over all such games and $Q_d$ is the worst-case untolled ratio when each player picks one eligible machine and all machines share one latency polynomial.
- **1/2:** Captures the distinction between $P_d$ and $Q_d$ and the role of tolls, but omits one or two key conditions (e.g., $\mathrm{OPT}(G) > 0$, zero polynomial allowed, tolls excluded from the ratio, or instance/population independence of $T$).
- **0/2:** Confuses local with network-dependent tolls, includes tolls in the ratio, or misstates $Q_d$.

## Q2 — Universal exact-step-1 lower bound (2 points)

- **2/2:** Explains that machine counts $M_k = m!\,p_k$ satisfy $kM_k = y_{k-1}M_{k-1}$ so profile $s$ assigns load $k$ on level-$k$ machines and each player's unique alternative lies at load exactly $k-1$. Deviating raises the destination load to $(k-1)+1 = k$, so pre- and post-deviation effective costs are identically $\ell_j(k) + T(\ell_j)(k)$ for *every* real toll rule $T$ (even negative or non-monotone). Notes that every profile costs at least the player count $\ge 1$, ensuring $\mathrm{OPT}(G) > 0$, and $C(s)/\mathrm{OPT}(G) \ge C(s)/C(s^*) = R_j(\mathbf{y})$, giving $L^*_{\le d} \le \min(P_d, Q_d)$.
- **1/2:** Explains the exact-step-1 invariance ($\ell_j(k)+T(\ell_j)(k)$ unchanged on deviation) and the resulting lower bound, but omits the scaling/positivity check ($\mathrm{OPT}(G) > 0$) or conflates $C(s)/C(s^*)$ with $C(s)/\mathrm{OPT}(G)$.
- **0/2:** Fails to explain why deviation leaves the effective cost unchanged under arbitrary real rules $T$.

## Q3 — Greedy dual sequence at $L_j^*$ (2 points)

- **2/2:** Gives the recurrence $c_j(0) = 0$, $c_j(k+1) = \inf_{y \ge 1}(L_j^* y^{j+1} + k c_j(k) - k^{j+1})/y$; explains attainment via $L_j^* \ge 1$ and $j \ge 1$ forcing the objective above its value at $y = 1$ for large $y$; explains that weighting the attained equalities by $p_k(\mathbf{y})$ and telescoping against $R_j(\mathbf{y}) \le L_j^*$ yields $c_j(m) \ge m^j$; and concludes $k^{j+1} + y c_j(k+1) - k c_j(k) \le L_j^* y^{j+1}$ for all integers $k, y \ge 0$.
- **1/2:** Gives the recurrence and smoothness inequality, but omits either why a minimizer $y_k \ge 1$ exists or how telescoping against $R_j(\mathbf{y}) \le L_j^*$ delivers $c_j(m) \ge m^j$.
- **0/2:** Appeals to LP duality/compactness or misstates the recurrence or lower bound $c_j(m) \ge m^j$.

## Q4 — Monotonization Lemma via convexity (2 points)

- **2/2:** Notes $\tilde{c}_j(k) = \min_{m \ge k} c_j(m)$ is attained on a finite set because $c_j(m) \ge m^j$, is nondecreasing, and preserves $\tilde{c}_j(0) = 0$ and $\tilde{c}_j(k) \ge k^j$. In the case $\tilde{c}_j(k) < c_j(k)$, identifies a minimizer $m^* > k$ (giving $\tilde{c}_j(k+1) = \tilde{c}_j(k)$) and the largest $r^* < k$ with $c_j(r^*) \le \tilde{c}_j(k)$, and explains that convexity of $h(x) = x^{j+1} + (y - x)\tilde{c}_j(k)$ on $[0, \infty)$ yields $h(k) \le \max\{h(r^*), h(m^*)\} \le L_j^* y^{j+1}$.
- **1/2:** Correctly defines $\tilde{c}_j$ and identifies monotonicity plus finite attainment, or invokes convexity qualitatively without identifying both endpoints $r^*$ and $m^*$ and $\tilde{c}_j(k+1) = \tilde{c}_j(k)$.
- **0/2:** Does not explain why the minimum exists or why the exact constant $L_j^*$ is preserved.

## Q5 — Constructing $T^*$ and closing both upper bounds (2 points)

- **2/2:** Sets $\tilde{c}_0(k) = \mathbf{1}_{k \ge 1}$, forms $c^*(\ell)(k) = \sum_{j=0}^d a_j \tilde{c}_j(k)$ and $T^*(\ell)(k) = c^*(\ell)(k) - \ell(k)$ ($k \ge 1$), noting linearity, nonnegativity (with $T^*(0) = 0$), nondecreasing effective cost $c^*(\ell)$, and the combined resource smoothness inequality with $L^*_{\le d}$. Uses monotonicity in two places: (i) replacing $c^*(\ell_e)(x_e)$ with $c^*(\ell_e)(x_e + 1)$ on overlapping resources $e \in s_i^* \cap s_i$ to get $P_d \le L^*_{\le d}$; and (ii) for non-constant identical-machine latencies (which are strictly increasing on $\mathbb{Z}_{\ge 1}$), turning $x_e(s) \le x_{e'}(s) + 1$ into an equilibrium condition under $T^*$ to get $Q_d \le L^*_{\le d}$ (while constant positive latencies have ratio $1 \le L^*_{\le d}$).
- **1/2:** Gives the linear rule $T^*$ and mentions monotonicity, but covers only one of the two places where monotonicity is needed or omits the constant/zero latency cases.
- **0/2:** Misses the linear combination over monomials or fails to connect $T^*$ to $Q_d$.

## Q6 — Counterfactual: omitting the Monotonization Lemma (2 points)

- **2/2:** Covers all three parts accurately:
  1. *Survives:* $c_j(0) = 0$ and $c_j(k) \ge k^j$ still hold, so the rule $T$ remains well-defined, linear in $\ell$, and nonnegative (with $T(0) = 0$), and the resource-level smoothness inequality $k\ell(k) + y c(\ell)(k+1) - k c(\ell)(k) \le L^*_{\le d}\,y\ell(y)$ still holds for all $k, y \ge 0$ (as does the universal lower bound $L^*_{\le d} \le \min(P_d, Q_d)$).
  2. *Loses guarantee:* Without monotonicity of $c(\ell)$, (a) in general congestion games, overlapping resources $e \in s_i^* \cap s_i$ can no longer be bounded by $c(\ell_e)(x_e) \le c(\ell_e)(x_e + 1)$ when combining $s_i^* \cap s_i$ with $s_i^* \setminus s_i$; and (b) in untolled identical-machine games with non-constant latency, $x_e(s) \le x_{e'}(s) + 1$ no longer guarantees $c(\ell)(x_e(s)) \le c(\ell)(x_{e'}(s) + 1)$, so untolled equilibria need not remain equilibria under $T$.
  3. *Conclusion:* Omitting monotonization removes the proof guarantee for this unmonotonized candidate rule $T$; it neither shows that raw $c_j$ must fail nor refutes $P_d = Q_d = L^*_{\le d}$ (which still holds via the monotonized rule $T^*$).
- **1/2:** Identifies what breaks in at least one of the two upper bounds and notes what survives, but misses either the second broken step (overlap vs identical-machine equilibrium preservation) or overclaims that $P_d = Q_d$ fails.
- **0/2:** Incorrectly claims smoothness fails without monotonization, or claims omitting monotonization breaks the theorem itself.
