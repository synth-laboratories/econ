## Reconstruct the argument

1. Who observes the realized qualities, how does the approximate receiver modify posterior means before maximizing, and how are $L_k(U)$ and $B_k$ defined?
2. Give the quantifier order needed to disprove FE-255. Which instance parameters depend on $C$, which concrete instance already refutes $C = 1$, and what is the value of $K$ throughout the family?
3. For a fixed $t \in \{1,\dots,M\}$, describe the binary correlated signal that achieves $B_t \ge (1+\frac{3}{4}\varepsilon)(2p-p^2)W_t$. What allocations do $C_t$, $Q \setminus C_t$, $g_1,\dots,g_{t-1}$, and $g_t,\dots,g_M$ receive on each signal realization?
4. Under an arbitrary approximate-receiver policy $\sigma$, explain how polymatroid optimality on $H(s)$ and the geometric weights $W_\ell = B^\ell$ ($B = M^4+1$) produce the upper bound $L_t(U) \le (1+\frac{3}{4}\varepsilon)W_t(\mathbb{P}(C_t \subseteq L(s)) + M/(B-1))$.
5. Derive the conservation bound $\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 9p + \frac{3}{2}M(M-1)p^2$ from single-agent obedience and the pointwise inequality $bk \le b + \binom{k}{2}$. Why does that pointwise inequality accommodate arbitrary correlation between the hub event $A_h$ and the leaf qualities?

## Required counterfactual

6. Keep $n = 2M+1$, $V = 1+\frac{3}{2}\varepsilon$, $B = M^4+1$, $W_t = B^t$, and the star/ladder structure of $\mathcal{I}(M,\varepsilon)$ fixed, but replace $p = 1/M^2$ by $p = 1/M$ (with $M \ge 3$). Which parts of the argument still hold (check $K$, the lower bound on $B_t$, the tail $M/(B-1)$ relative to $p/M$, and the conservation bound), what happens to the averaged ratio upper bound as $M \to \infty$, and what can you conclude about simultaneous approximation on those modified instances?
