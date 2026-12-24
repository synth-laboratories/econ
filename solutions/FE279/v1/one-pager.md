# When face scales decouple under prior invariance

Let $\Theta$ be a finite state space and $P$ its probability simplex, including all boundary faces. Write $R$ for Borel probability laws on $P$ with the weak topology, $T$ for the point masses, and $b(\pi)$ for the mean belief under $\pi$. A cost $C:R\to[0,\infty)$ must be finite everywhere, zero on $T$, positive somewhere, and identical-support prior invariant: for every Polish-signal experiment $\sigma$ and any priors $p,p'$ with the same support, $C(H(\sigma,p))=C(H(\sigma,p'))$. It must also satisfy $\Psi(C)=C$, where $\Psi(C)(\pi)$ infimizes $C(\alpha)+\int C(\rho)\,d\Lambda(\rho)$ over Borel laws $\Lambda$ on $R$ with $\mathrm{supp}(\Lambda)\setminus T$ finite, first-round law $\alpha=b_\#\Lambda$, and terminal mixture $\beta=\int\rho\,d\Lambda(\rho)$ a mean-preserving spread of $\pi$ (same mean, weakly higher expectation of every continuous convex function). No continuity or separability is assumed.

Define $M(\pi)=\int h_{b(\pi)}(q)\,d\pi(q)$, where $h_p(q)=1-\min_{\theta\in\mathrm{supp}(p)}q(\theta)/p(\theta)\in[0,1]$ is continuous and convex on $P$. Must every admissible $C$ equal $\lambda M$ for one $\lambda>0$?

**No.** On $\Theta=\{1,2,3\}$, take

$$C^*(\pi)=\begin{cases}2M(\pi) & \text{if }|\mathrm{supp}(b(\pi))|=3,\\ M(\pi) & \text{if }|\mathrm{supp}(b(\pi))|\le 2.\end{cases}$$

More generally, any nonnegative weights $\{\lambda_F\}$ (with $\lambda_F=0$ on singletons, not all zero) define an admissible cost $C_\lambda(\pi)=\lambda_{\mathrm{supp}(b(\pi))}M(\pi)$. Finiteness, vanishing on $T$, and positivity hold immediately.

**Face decoupling via boundary saturation.** Choosing $\Lambda=\delta_\pi$ gives $\Psi(C_\lambda)(\pi)\le C_\lambda(\pi)$. Conversely, fix $\pi$ with mean $p$ and support $F$, and any admissible $\Lambda$. Because $b(\beta)=p$ vanishes outside $F$, $\Lambda$-almost every $\rho$ has mean $r=b(\rho)$ supported on some $G\subseteq F$.
- If $G=F$, then $q(\theta)/p(\theta)\ge a\,u(q)$ for $a=\min_{\theta\in F}r(\theta)/p(\theta)$ and $u(q)=\min_{\theta\in F}q(\theta)/r(\theta)$ in $[0,1]$. Since $(1-a)(1-u(q))\ge 0$, $h_p(r)+h_r(q)\ge h_p(q)$, so $\lambda_F h_p(r)+\lambda_G M(\rho)\ge\lambda_F\int h_p\,d\rho$.
- If $G\subsetneq F$, some $\theta_0\in F$ has $r(\theta_0)=0<p(\theta_0)$, saturating $h_p(r)=1$. Because $h_p\le 1$ and $\lambda_G M(\rho)\ge 0$, the first-round term alone gives $\lambda_F+\lambda_G M(\rho)\ge\lambda_F\int h_p\,d\rho$ for every $\lambda_G\ge 0$.

Integrating over $\Lambda$ and applying the mean-preserving spread property to $h_p$ yields $C_\lambda(\alpha)+\int C_\lambda(\rho)\,d\Lambda(\rho)\ge\lambda_F M(\beta)\ge\lambda_F M(\pi)=C_\lambda(\pi)$.

**Prior invariance.** For any Polish-signal experiment $\sigma$ and prior $p$ with support $F$, set $\nu_F=\sum_{\theta\in F}\sigma_\theta$ and normalize Borel Radon–Nikodym densities $g_\theta=d\sigma_\theta/d\nu_F$ to sum to $1$. Then $Z_p=\sum_{\theta\in F}p(\theta)g_\theta>0$ everywhere, the posterior is $q_p(\theta)=p(\theta)g_\theta/Z_p$ on $F$ (zero outside) with mean $p$, and $Z_p$ cancels in the meet-deficit identity:

$$M(H(\sigma,p))=1-\int_S\min_{\theta\in F}g_\theta(s)\,d\nu_F(s).$$

Both this integral and $\lambda_F$ depend only on $\sigma$ and $F$, giving identical-support prior invariance.

**Why no single $\lambda>0$ fits.** At $\pi_3=\frac{1}{3}(\delta_{e_1}+\delta_{e_2}+\delta_{e_3})$ and $\pi_2=\frac{1}{2}(\delta_{e_1}+\delta_{e_2})$, every vertex omits a state in the mean's support, so $h_p(e_\theta)=1$ and $M(\pi_3)=M(\pi_2)=1$, yet $C^*(\pi_3)=2\neq 1=C^*(\pi_2)$. Because $\lambda_G\le\lambda_F$ for $G\subseteq F$ ($|G|\ge 2$), $C^*$ is also weakly lower semicontinuous ($\liminf C^*(\pi_n)\ge C^*(\pi)$ when $\pi_n\to\pi$ weakly).

[Proof](manuscript.md) · [Prior work](review/prior.md) · Human review pending
