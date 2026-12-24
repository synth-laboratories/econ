# Comprehension check

**12/12 on the assessed page, including 2/2 on the required counterfactual.** This is an automated check. Human review remains pending.

An independent blind grader session received the [one-pager](../one-pager.md), all six [questions](../exercise.md), the frozen [marking key](marking-key.md), and the [response](reader-response.md), with no proof, manuscript, prior review, or reader conversation history. It graded each answer strictly against the marking key (0, 1, or 2 points per question; 12/12 including 2/2 on Q6 required for pass). The test checks whether an independent reader can reconstruct the explanation from the one-pager alone. It does not measure human comprehension.

## Assessment record

- FE279 · `reader-response.md` · 12/12 · Counterfactual 2/2 · Pass

## Recorded reasoning for each mark

1. **2/2** Names all core objects—finite state set $\Theta$, probability simplex $P$ including all boundary faces, Borel probability laws $R$ on $P$ with the weak topology, point masses $T$, and mean belief $b(\pi)$—and all required axioms ($C:R\to[0,\infty)$ finite and nonnegative, $C|_T=0$, positive somewhere, identical-support prior invariance for Polish-signal experiments, and $\Psi(C)=C$ with $\alpha=b_\#\Lambda$ and terminal mixture $\beta=\int\rho\,d\Lambda(\rho)$ a mean-preserving spread of $\pi$). Explicitly states that only $\mathrm{supp}(\Lambda)\setminus T$ must be finite and that neither continuity nor separability is assumed.

2. **2/2** Gives the exact witness $C^*(\pi)=2M(\pi)$ for $|\mathrm{supp}(b(\pi))|=3$ and $M(\pi)$ for $|\mathrm{supp}(b(\pi))|\le 2$ on $\Theta=\{1,2,3\}$ (and checks agreement with $C_\lambda$ on singletons via $M(\delta_{e_\theta})=0$). Evaluates at $\pi_3=\frac{1}{3}(\delta_{e_1}+\delta_{e_2}+\delta_{e_3})$ and $\pi_2=\frac{1}{2}(\delta_{e_1}+\delta_{e_2})$, shows why every vertex omits a state in the corresponding mean's support so $h_p(e_i)=1$ and $M(\pi_3)=M(\pi_2)=1$, and concludes $C^*(\pi_3)=2\neq 1=C^*(\pi_2)$, ruling out any single $\lambda>0$.

3. **2/2** Proves $\Psi(C_\lambda)(\pi)\le C_\lambda(\pi)$ via $\Lambda=\delta_\pi$, checking admissibility ($\mathrm{supp}(\delta_\pi)\setminus T\subseteq\{\pi\}$ finite, $\alpha=\delta_{b(\pi)}\in T$ so $C_\lambda(\alpha)=0$, and $\beta=\pi$). Shows subface confinement from $b(\beta)=b(\pi)=p$ vanishing outside $F=\mathrm{supp}(p)$, using nonnegativity of $b(\rho)(\theta)$ and finiteness of $\Theta\setminus F$ to conclude that $\Lambda$-a.e. $\rho$ has mean $r=b(\rho)$ supported on some $G\subseteq F$ (and notes $\rho$-a.e. posterior $q$ likewise vanishes outside $G$).

4. **2/2** Covers both cases after writing $C_\lambda(\alpha)=\lambda_F\int h_p(b(\rho))\,d\Lambda(\rho)$. For $G=F$, defines $a=\min_{\theta\in F}r(\theta)/p(\theta)$ and $u(q)=\min_{\theta\in F}q(\theta)/r(\theta)$ in $[0,1]$, derives $q(\theta)/p(\theta)\ge a\,u(q)$, applies $(1-a)(1-u(q))\ge 0$ to obtain $h_p(r)+h_r(q)\ge h_p(q)$, and concludes $\lambda_F h_p(r)+\lambda_G M(\rho)\ge\lambda_F\int h_p\,d\rho$ using $\lambda_G=\lambda_F$. For $G\subsetneq F$, picks $\theta_0\in F$ with $r(\theta_0)=0<p(\theta_0)$ to get boundary saturation $h_p(r)=1$, then uses $h_p\le 1$ and $\lambda_G M(\rho)\ge 0$ to obtain $\lambda_F+\lambda_G M(\rho)\ge\lambda_F\int h_p\,d\rho$ for every $\lambda_G\ge 0$. Integrates over $\Lambda$ to get $\lambda_F M(\beta)$ and applies the mean-preserving spread condition to the continuous convex function $h_p$ to yield $\lambda_F M(\beta)\ge\lambda_F M(\pi)=C_\lambda(\pi)$.

5. **2/2** Defines $\nu_F=\sum_{\theta\in F}\sigma_\theta$ and normalized Borel Radon–Nikodym densities $g_\theta=d\sigma_\theta/d\nu_F\ge 0$ summing to $1$ everywhere (after adjusting on a $\nu_F$-null set). Introduces $\mu_p=Z_p\nu_F$ with $Z_p=\sum_{\theta\in F}p(\theta)g_\theta\ge\min_{\theta\in F}p(\theta)>0$ everywhere, defines the posterior $q_p(\theta)=p(\theta)g_\theta/Z_p$ on $F$ (zero outside), verifies mean $b(H(\sigma,p))=p$, cancels both $p(\theta)$ and $Z_p$ to derive $M(H(\sigma,p))=1-\int_S\min_{\theta\in F}g_\theta(s)\,d\nu_F(s)$, and concludes that both this integral (by $\nu_F$-a.e. uniqueness of $g_\theta$) and $\lambda_F$ depend only on $\sigma$ and $F=\mathrm{supp}(p)$, giving identical-support prior invariance for $C_\lambda$.

6. **2/2** Correctly answers all three parts for $C_{\mathrm{flip}}$ ($\lambda_{\{1,2,3\}}=1$, $\lambda_{|F|=2}=5$, $\lambda_{|F|=1}=0$): (i) every required axiom still holds—finiteness ($C_{\mathrm{flip}}\in[0,5]$), vanishing on $T$, positivity, identical-support prior invariance, and $\Psi(C_{\mathrm{flip}})=C_{\mathrm{flip}}$—along with non-proportionality ($C_{\mathrm{flip}}(\pi_3)=1\neq 5=C_{\mathrm{flip}}(\pi_2)$); (ii) when $F=\{1,2,3\}$ splits onto a two-state face $G\subsetneq F$, some $\theta_0\in\{1,2,3\}\setminus G$ satisfies $r(\theta_0)=0<p(\theta_0)$, saturating $h_p(r)=1$, so $1+5M(\rho)\ge 1\ge\int h_p\,d\rho$ regardless of $\lambda_G=5>\lambda_F=1$; and (iii) weak lower semicontinuity fails (and hence weak continuity). Proves $\pi_n=(1-\frac{1}{n})\pi_2+\frac{1}{n}\delta_{e_3}\to\pi_2$ weakly, computes $b(\pi_n)=(\frac{n-1}{2n},\frac{n-1}{2n},\frac{1}{n})$ with full support $\{1,2,3\}$ for all $n\ge 2$, confirms $M(\pi_n)=1$ and $C_{\mathrm{flip}}(\pi_n)=1$, evaluates $C_{\mathrm{flip}}(\pi_2)=5$, and concludes $\liminf_{n\to\infty}C_{\mathrm{flip}}(\pi_n)=1<5=C_{\mathrm{flip}}(\pi_2)$.

The page, exercise, and marking key are consistent. Minor wording note: question 3 asks why almost every $\rho$ "lies on" a subface $G\subseteq F$ (shorthand for $b(\rho)$—and hence $\mathrm{supp}(\rho)$—being supported on $G$), and in question 6 the response does not restate "$5>1$ violates $\lambda_G\le\lambda_F$" inline inside the third bullet, though it notes that $\lambda_G\le\lambda_F$ is not required and proves the weak lower semicontinuity failure directly from $\pi_n$.

## Version

- One-pager · `177661de7f614793dc77210b3286c24a014466ce22c59b47a727649d95b77365`
- Assessment · `dc977e4f2758f746810c7bed0d6ab8ff0f4a895df2a240e60440abf83fb24ebc`
- Marking key · `ccad0a1b335f8c7d88686acf6cc74f13838c5d9266e7cfba83a65119900d338a`
- Response · `ff49833eefd06c74c8dc40cd7f6534aa1b8234cf5dcc21520da858e4a02a56b5`
