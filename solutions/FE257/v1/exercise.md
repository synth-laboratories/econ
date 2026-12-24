# FE257 · Comprehension Exercise (12 points total)

Answer all six questions using only the one-pager. Each question is worth **2 points** (12 points total).

## Reconstruct the argument (10 points)

1. *(2 points)* Specify the finite-horizon mean-field game primitives, the Lipschitz assumptions on $(r_t, p_t)$, the two deviation classes ($\mathcal{U}_{\mathrm{CE}}$ and $\mathcal{U}_{\mathrm{CCE}}$), and the distinction between $D_\infty$ and $D_N$. State the universal upper bound on $|D_N - D_\infty|$ and $|\varepsilon_N - \varepsilon_\infty|$, naming exactly which parameters enter $C_0$ and which do not.

2. *(2 points)* Why do standard general-device analyses degrade to $O(N^{-1/4})$ when $\rho$ is not finitely supported, and how does the proof's fixed-$\nu$ coupling to independent McKean–Vlasov trajectories $Y_t^{1:N}$ avoid both discretizing $\rho$ and conditioning on empirical policy counts $N_\pi$?

3. *(2 points)* Write down the explicit maximal coupling $\Gamma(P, Q)$ on $X \times X$ (including the $\theta = 1$ case) and state its disagreement probability. Then explain why every cross term $\mathbb{E}[\langle Z_i, Z_j \rangle]$ ($i \ne j$) in $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2]$ vanishes—even in Case (a) when player $1$ deviates to a policy $\pi'$ outside $\mathrm{supp}(\nu)$—and how this produces $\eta_N = \frac{\sqrt{N+1}}{N}$ in Case (a) and $\eta_N = \frac{1}{\sqrt{N}}$ in Case (b).

4. *(2 points)* Starting from the one-step coupling inequality $\mathbb{E}[D_{t+1}^i] \le \mathbb{E}[D_t^i] + \tilde{L}_p M_t$, derive both $M_t \le \alpha^t \eta_N$ and $\mathbb{E}[D_t^1] \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$. Why cannot one simply invoke symmetry to set $\mathbb{E}[D_t^1] = e_t$ in Case (a)?

5. *(2 points)* Explain how the fixed-$\nu$ payoff bounds lift to the global bound $|D_N - D_\infty| \le \frac{(1 + \sqrt{2})C_0}{\sqrt{N}}$ for any Borel measure $\rho$: address (i) the algebraic link between $V_N^{\mathrm{dev}}(u \mid \nu)$ and $J_N(\cdot; \nu)$, (ii) why all four conditional payoffs are $\rho$-integrable, (iii) why $u$ sits outside the $\rho$-integral, and (iv) how the finite $\max_u$ and $(\cdot)_+$ steps work. State the explicit threshold on $N$ beyond which $D_N - D_\infty < c N^{-1/4}$.

## Required counterfactual (2 points)

6. *(2 points)* Suppose we relax Euclidean-Lipschitzness of rewards $r_t$ to $1/2$-Hölder continuity,
   $$|r_t(x, a, m) - r_t(x, a, m')| \le L_r \|m - m'\|_2^{1/2},$$
   while keeping transitions $p_t$ Euclidean $L_p$-Lipschitz and leaving every other model assumption unchanged.
   - Which steps of the proof (Steps 1–4) survive completely unchanged, and which single estimate changes?
   - What new $\rho$-uniform upper-bound rate on $|D_N - D_\infty|$ does Step 4 yield, and by what inequality?
   - Does the answer to FE-257 change? Justify your verdict explicitly by adapting the $T = 1$ sharpness construction from the one-pager.
