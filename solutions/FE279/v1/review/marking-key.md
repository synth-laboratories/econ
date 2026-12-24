# FE279 · Marking key

Total: **12 points** (2 points per question). Award partial credit (1 point) only where specified.

## Reconstruct the argument

### Q1 — Setting, axioms, finiteness restriction, and omitted regularity (2 pts)
- **2 pts:** Names all core elements: finite state set $\Theta$, probability simplex $P$ including all boundary faces, Borel probability laws $R$ on $P$ with weak topology, point masses $T$, mean belief $b(\pi)$; all required axioms ($C:R\to[0,\infty)$ finite, $C|_T=0$, positive somewhere, identical-support prior invariance for Polish-signal experiments, and $\Psi(C)=C$ with $\alpha=b_\#\Lambda$ and terminal mixture $\beta=\int\rho\,d\Lambda(\rho)$ a mean-preserving spread of $\pi$); notes that only $\mathrm{supp}(\Lambda)\setminus T$ is required finite; and notes no continuity or separability is assumed.
- **1 pt:** Captures the main axioms and $\Psi(C)=C$ but omits one or two details (e.g., all boundary faces, the finiteness scope $\mathrm{supp}(\Lambda)\setminus T$, or the omitted regularity assumptions).
- **0 pts:** Missing the core problem setup or misstates a required axiom (e.g., requires cross-support invariance or continuity).

### Q2 — Witness $C^*$ and failure of single-scalar proportionality (2 pts)
- **2 pts:** States $C^*(\pi)=2M(\pi)$ for $|\mathrm{supp}(b(\pi))|=3$ and $M(\pi)$ for $|\mathrm{supp}(b(\pi))|\le 2$ on $\Theta=\{1,2,3\}$; evaluates $\pi_3=\frac{1}{3}(\delta_{e_1}+\delta_{e_2}+\delta_{e_3})$ and $\pi_2=\frac{1}{2}(\delta_{e_1}+\delta_{e_2})$, explains why $M(\pi_3)=M(\pi_2)=1$ (every vertex omits a state in the corresponding mean's support, so $h_p(e_\theta)=1$), and notes $C^*(\pi_3)=2\neq 1=C^*(\pi_2)$, ruling out any single $\lambda>0$.
- **1 pt:** Gives the right formula for $C^*$ and asserts $2\neq 1$ without justifying $M(\pi_3)=M(\pi_2)=1$ or without naming the two test laws.
- **0 pts:** Wrong witness or fails to rule out a single $\lambda>0$.

### Q3 — Upper bound and subface confinement (2 pts)
- **2 pts:** Shows $\Psi(C_\lambda)(\pi)\le C_\lambda(\pi)$ via the point mass $\Lambda=\delta_\pi$ (giving $\alpha=\delta_{b(\pi)}\in T$, so $C_\lambda(\alpha)=0$, and $\beta=\pi$), and explains that $b(\beta)=b(\pi)=p$ vanishes outside $F=\mathrm{supp}(p)$, forcing $\Lambda$-almost every $\rho$ to have mean $r=b(\rho)$ supported on some $G\subseteq F$.
- **1 pt:** Gets only one of the two parts (either $\Lambda=\delta_\pi$ or subface confinement $G\subseteq F$).
- **0 pts:** Neither part is correct.

### Q4 — Two cases of $\Psi(C_\lambda)(\pi)\ge C_\lambda(\pi)$ and MPS step (2 pts)
- **2 pts:** Covers both cases:
  - $G=F$: uses $q(\theta)/p(\theta)\ge a\,u(q)$ with $a=\min_{\theta\in F}r(\theta)/p(\theta)$, $u(q)=\min_{\theta\in F}q(\theta)/r(\theta)\in[0,1]$, and $(1-a)(1-u(q))\ge 0$ to deduce $h_p(r)+h_r(q)\ge h_p(q)$, hence $\lambda_F h_p(r)+\lambda_G M(\rho)\ge\lambda_F\int h_p\,d\rho$ using $\lambda_G=\lambda_F$.
  - $G\subsetneq F$: picks $\theta_0\in F$ with $r(\theta_0)=0<p(\theta_0)$ to get boundary saturation $h_p(r)=1$, then uses $h_p\le 1$ and $\lambda_G M(\rho)\ge 0$ to deduce $\lambda_F+\lambda_G M(\rho)\ge\lambda_F\int h_p\,d\rho$ for every $\lambda_G\ge 0$.
  Also explains that integrating over $\Lambda$ gives $\lambda_F M(\beta)$, and applying the mean-preserving spread property to the continuous convex function $h_p$ yields $\lambda_F M(\beta)\ge\lambda_F M(\pi)=C_\lambda(\pi)$.
- **1 pt:** States both cases and boundary saturation qualitatively, or omits either the $(1-a)(1-u(q))\ge 0$ step or the final MPS step on $h_p$.
- **0 pts:** Misses boundary saturation or fails to separate $G=F$ and $G\subsetneq F$.

### Q5 — Radon–Nikodym meet-deficit identity and prior invariance (2 pts)
- **2 pts:** Defines the dominating measure $\nu_F=\sum_{\theta\in F}\sigma_\theta$ and normalized Borel Radon–Nikodym densities $g_\theta=d\sigma_\theta/d\nu_F$ summing to $1$; notes $Z_p=\sum_{\theta\in F}p(\theta)g_\theta>0$ everywhere, posterior $q_p(\theta)=p(\theta)g_\theta/Z_p$ on $F$ (zero outside) with mean $p$, and cancellation of $Z_p$ (and $p(\theta)$) to get $M(H(\sigma,p))=1-\int_S\min_{\theta\in F}g_\theta(s)\,d\nu_F(s)$; concludes that both this integral and $\lambda_F$ depend only on $\sigma$ and $F=\mathrm{supp}(p)$.
- **1 pt:** States the meet-deficit formula and links it to identical-support invariance, but omits $\nu_F$, normalization, strict positivity of $Z_p$, or the cancellation mechanism.
- **0 pts:** Incorrect posterior/density setup or fails to show independence from $p$ within fixed support $F$.

## Required counterfactual

### Q6 — Non-monotone face weights $C_{\mathrm{flip}}$ ($\lambda_{\{1,2,3\}}=1$, $\lambda_{|F|=2}=5$) (2 pts)
- **2 pts:** All three parts correct:
  1. **Surviving axioms:** Every required axiom still holds—finiteness, vanishing on $T$, positivity, identical-support prior invariance, $\Psi(C_{\mathrm{flip}})=C_{\mathrm{flip}}$, and non-proportionality to $M$ ($C_{\mathrm{flip}}(\pi_3)=1\neq 5=C_{\mathrm{flip}}(\pi_2)$).
  2. **Why the two-round inequality survives:** When an interior belief ($F=\{1,2,3\}$, $\lambda_F=1$) splits onto a two-state face ($G\subsetneq F$, $\lambda_G=5$), some $\theta_0\in F$ has $r(\theta_0)=0<p(\theta_0)$, so boundary saturation gives $h_p(r)=1$. The first-round term alone is $\lambda_F\cdot 1 = 1\ge\int h_p\,d\rho$ (as $h_p\le 1$), and the second-round term $5M(\rho)\ge 0$ only adds to the left-hand side regardless of $\lambda_G>\lambda_F$.
  3. **Failing regularity property and proof:** Weak lower semicontinuity fails (monotonicity $\lambda_G\le\lambda_F$ for $G\subseteq F$, $|G|\ge 2$, is violated since $5>1$). For $\pi_n=(1-\frac{1}{n})\pi_2+\frac{1}{n}\delta_{e_3}$ ($n\ge 2$), $\pi_n\to\pi_2$ weakly, $b(\pi_n)$ has full support $\{1,2,3\}$, and every vertex omits a state in $\{1,2,3\}$, so $M(\pi_n)=1$ and $C_{\mathrm{flip}}(\pi_n)=1$ for all $n\ge 2$. Hence $\liminf_{n\to\infty}C_{\mathrm{flip}}(\pi_n)=1<5=C_{\mathrm{flip}}(\pi_2)$.
- **1 pt:** Correctly states that all required axioms survive and weak lower semicontinuity fails, but omits either the exact boundary-saturation mechanism for $\lambda_G=5$ or the full calculation $C_{\mathrm{flip}}(\pi_n)=1\to 1<5=C_{\mathrm{flip}}(\pi_2)$.
- **0 pts:** Claims $\Psi(C_{\mathrm{flip}})=C_{\mathrm{flip}}$ or prior invariance breaks, or fails to identify weak lower semicontinuity failure via $\pi_n$.
