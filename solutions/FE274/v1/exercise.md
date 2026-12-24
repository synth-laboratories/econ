## Reconstruct the argument

1. Describe the games, allowable local toll rules, and equilibrium ratios compared in $P_d$ and $Q_d$. Which polynomials and instances are permitted or excluded?
2. In the exact-step-1 construction, why does the profile $s$ remain a pure Nash equilibrium under *every* real-valued local toll rule $T$ (including negative or non-monotone rules)? Why is $\mathrm{OPT}(G)$ strictly positive, and what inequality relating $L^*_{\le d}$, $P_d$, and $Q_d$ follows?
3. How is the greedy dual sequence $c_j$ defined directly at $L_j^*$, why is the infimum attained at every step, and how does telescoping produce $c_j(m) \ge m^j$ and the smoothness inequality for all integers $k, y \ge 0$?
4. Why is the monotonized sequence $\tilde{c}_j(k) = \min_{m \ge k} c_j(m)$ well-defined and nondecreasing? In the case $\tilde{c}_j(k) < c_j(k)$, identify the two comparison points $r^*$ and $m^*$ and explain how convexity preserves the exact constant $L_j^*$.
5. How is the optimal rule $T^*$ built for general degree-$\le d$ polynomials (including zero and constant latencies), and where is monotonicity of $c^*(\ell)$ used in proving both $P_d \le L^*_{\le d}$ and $Q_d \le L^*_{\le d}$?

## Required counterfactual

6. Suppose you omit the Monotonization Lemma and build a local rule $T$ directly from the raw greedy duals $c_j$ (together with $\tilde{c}_0$) via $c(\ell)(k) = \sum_{j=0}^d a_j c_j(k)$ and $T(\ell)(k) = c(\ell)(k) - \ell(k)$ for $k \ge 1$. Which properties of $T$ and the smoothness inequality survive, which exact steps of the two upper-bound proofs lose their guarantee, and what can you conclude about whether $P_d = Q_d = L^*_{\le d}$ still holds for all $d \ge 2$?
