# FE-281 · Reader Comprehension Exercise

Read [one-pager.md](one-pager.md) only (without consulting the manuscript or [lean/Solution.lean](lean/Solution.lean)) and answer all six questions below (2 points each, 12 points total).

## Reconstruct the argument

1. **(2 pts) Definitions, non-measurable costs, and universal direction.**
   State the definitions of $\Psi(D)$, $\Phi(D)$, the feasible-prior set $B(D)$, the cover-restricted cost $D_{\mathcal{U}}$, and the incremental-learning operator $I(D)$. Explain why $\int_R D(\rho) \, d\Lambda(\rho)$ is well-defined even when $D$ is arbitrary and non-measurable, and prove that $I(I(C))(\pi) \ge I(C)(\pi)$ holds for every $\Theta$, $C$, and $\pi$.

2. **(2 pts) Feasible-prior shrinkage and the lower bound on $I(C)(\pi)$.**
   In the primary counterexample ($C$ and $\pi = \frac{2}{3}\delta_{q(1/4)} + \frac{1}{3}\delta_{q(3/4)}$), determine $B(C)$ exactly, explain why $B(\Psi(D)) = B(\Phi(D)) = B(D)$ implies $B(I(C)) \subseteq B(C_{\mathcal{U}})$ for every open cover $\mathcal{U}$ of $B(C)$, and show how the single-set cover $\mathcal{U}_0 = \{P \setminus \{e_1\}\}$ yields both $B(I(C)) \subseteq \{p \in P : p_1 \neq \frac{1}{2}\}$ and $I(C)(\pi) \ge \frac{1}{18}$.

3. **(2 pts) Convex potentials and the outer divergence $I(I(C))(\pi) = +\infty$.**
   For a continuous convex function $g : P \to \mathbb{R}$ and $J_g(\rho) := \int_P g \, d\rho - g(b(\rho))$, explain why $\Psi(J_g) = \Phi(J_g) = J_g$ and derive the infinite-cost barrier ($D(\rho) < \infty \implies J_g(\rho) = 0$ and $J_g(\pi) > 0$ force $\Phi(D)(\pi) = +\infty$). Apply this to $I(C)$ with the cover $\mathcal{V} = \{\{p_1 < \frac{1}{2}\}, \{p_1 > \frac{1}{2}\}\}$ and $g(p) = \max(p_1 - \frac{1}{2}, 0)$, computing $J_g(\pi)$ explicitly to conclude $I(I(C))(\pi) = +\infty$.

4. **(2 pts) Lebesgue number and staggered-grid crossing for $I(C)(\pi) \le \frac{1}{18}$.**
   For an arbitrary open cover $\mathcal{U}$ of $B(C)$, why does the compact segment $S = \{q(t) : t \in [\frac{7}{36}, \frac{29}{36}]\}$ admit a Lebesgue number $\delta > 0$? Explain how the staggered grid $x_j = (\frac{1}{4} - h) + jh$ with $h = \frac{1}{6(2M+1)}$, $L = 2M+2$, and $N = 6M+5$ avoids the hyperplane $\{p_1 = \frac{1}{2}\}$ while letting every interior binary step $\rho_j$—including those straddling $p_1 = \frac{1}{2}$—satisfy $C_{\mathcal{U}}(\rho_j) = \mathrm{Var}_1(\rho_j)$.

5. **(2 pts) Finite-time absorption, widened interval, and MPS domination.**
   Why can no finite-depth tree of small steps achieve $\beta = \pi$ with exact equality? Show how the second-moment increment $\sum_{j=0}^N j^2 p_{n+1}(j) - \sum_{j=0}^N j^2 p_n(j) = r_n$ yields $p_K(N) > \frac{1}{3}$ at $K = 3N^3$, and explain how widening the absorbing endpoints to $\frac{1}{4} - h$ and $\frac{3}{4} + h$ together with the affine secant through $(\frac{1}{4}, \frac{3}{4})$ and Jensen's inequality implies $\beta_K \succeq_{\mathrm{MPS}} \pi$ and $I(C)(\pi) \le \frac{1}{18}$.

## Required counterfactual

6. **(2 pts) Replacing the vertex-hitting jump by a strictly interior jump.**
   Modify the primary cost $C$ only on the hyperplane $\{b_1(\rho) = \frac{1}{2}\}$: for every $q \in P$ with $q_1 = \frac{1}{2}$, replace $\rho^*_q = \frac{1}{2}\delta_{e_1} + \frac{1}{2}\delta_{\tilde{q}}$ by the strictly interior binary law
   $$\hat{\rho}_q := \frac{1}{2}\delta_{q^+} + \frac{1}{2}\delta_{q^-}, \qquad q^+ := \frac{1}{2}q + \frac{1}{2}e_1,\quad q^- := \frac{1}{2}q + \frac{1}{2}\tilde{q}$$
   (where $\tilde{q} = 2q - e_1$, so $q^+_1 = \frac{3}{4}$ and $q^-_1 = \frac{1}{4}$), setting $\hat{C}(\hat{\rho}_q) = 1$, $\hat{C}(\rho) = +\infty$ for all other $\rho \notin T$ with $b_1(\rho) = \frac{1}{2}$, and keeping $\hat{C} = C$ everywhere else and the same target $\pi$.
   - Which specific step of the original proof breaks under $\hat{C}$, and why?
   - Can that step be repaired using the definition of $I$ (and if so, write an explicit replacement open cover of $B(\hat{C})$)?
   - What are the exact resulting values of $I(\hat{C})(\pi)$ and $I(I(\hat{C}))(\pi)$, and does idempotence still fail?
