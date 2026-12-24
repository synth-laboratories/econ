# Nonlinear memory rules that sustain cooperation

Two players repeatedly and simultaneously choose $C$ or $D$. Realized $C$ costs $c$ and gives the other $b$ ($b>c>0$); $D$ transfers nothing. Each intended action flips independently with error rate $u\in(0,1/2)$, and both observe both realized actions.

Fix memory $n\ge1$ and error $\varepsilon\in(0,1/2)$. Let $a_j,d_j\in\{0,1\}$ indicate cooperation $j$ rounds ago by the focal player and opponent, and $g_j=ba_j-cd_j$ be the opponent's payoff then. A nominal memory-$n$ strategy maps both players' last $n$ realized pairs to an intended-$C$ probability in $[0,1]$; a reactive-$n$ rule $p$ uses only $(d_1,\dots,d_n)$. Error $u$ turns intended probability $r$ into effective probability $\tilde r_u=(1-2u)r+u$, yielding a unique stationary distribution $\mu_u(q,p)$ and expected payoff $\pi_u(q,p)=b\mathbb{E}[Y_t]-c\mathbb{E}[X_t]$ for $q$ against $p$ (realized $X_t,Y_t\in\{0,1\}$). Swap invariance of $\mu_u(p,p)$ gives $\pi_u(p,p)=(b-c)s(u)$ with $s(u)=\mathbb{E}[X_t]=\mathbb{E}[Y_t]$. Call $p$ a partner at $\varepsilon$ if, holding nominal $p$ fixed, $\lim_{u\downarrow0}\pi_u(p,p)=b-c$ and $\pi_\varepsilon(p,p)\ge\pi_\varepsilon(q,p)$ for every nominal memory-$n$ deviation $q$, including deviations using both players' histories.

The candidate family consists of valid rules $p(h)=(\sum_{j=1}^n\lambda_j(a_j-g_j/b)+1-c/b-2\varepsilon)/(1-2\varepsilon)$ with $\lambda_j\ge0$ summing to $1$. Since $a_j-g_j/b=(c/b)d_j$, every member is reactive-$n$ and affine in $(d_1,\dots,d_n)$, so its cross-difference in $(d_1,d_2)$ vanishes. Must every reactive-$n$ partner at $\varepsilon$ have this form?

**No.** At $n=3$, $b=4$, $c=1$, $\varepsilon=1/4$, take

$$p(d_1,d_2,d_3)=\frac{1}{2}+\frac{1}{4}(d_1+d_3+d_1d_2-d_2d_3).$$

On all eight triples in $\{0,1\}^3$, $d_1+d_3+d_1d_2-d_2d_3\in\{0,1,2\}$, so $p\in\{1/2,3/4,1\}\subset[0,1]$. At $\varepsilon=1/4$, $\tilde p_{1/4}(d)=\frac{1}{2}+\frac{1}{8}(d_1+d_3+d_1d_2-d_2d_3)$. Because $d_1d_2-d_2d_3$ is a discrete-time coboundary, stationarity gives $\mathbb{E}[X_{t-1}]=\mathbb{E}[X_{t-3}]=\mathbb{E}[X_t]$ and $\mathbb{E}[X_{t-1}X_{t-2}]=\mathbb{E}[X_{t-2}X_{t-3}]$. Thus every nominal memory-$3$ deviation $q$ yields $\mathbb{E}[Y_t]=\frac{1}{2}+\frac{1}{4}\mathbb{E}[X_t]$ and $\pi_{1/4}(q,p)=4\mathbb{E}[Y_t]-\mathbb{E}[X_t]=2=\pi_{1/4}(p,p)$. Equivalently, the Bellman potential $h(x,y)=x_1+\frac{1}{2}x_2+\frac{1}{2}x_3-\frac{1}{2}x_2x_3$ satisfies $r(s,q(s))+\mathbb{E}[h(S')\mid s,q(s)]-h(s)=2$ pointwise—effective action $\tilde a=\tilde q_{1/4}(s)$ cancels between cost and next-state $x_1$, while past actions shift by one slot—and the $h$-terms cancel under stationarity.

For $u\in(0,1/2)$, $\tilde p_u(d)=\frac{1}{2}+\frac{1-2u}{4}(d_1+d_3+d_1d_2-d_2d_3)$. Stationary cancellation gives $s(u)=\frac{1}{2}+\frac{1-2u}{2}s(u)$, so $s(u)=1/(1+2u)$ and $\pi_u(p,p)=3/(1+2u)\to3=b-c$ as $u\downarrow0$. Thus $p$ is a partner at $\varepsilon=1/4$. Yet $p(1,1,0)-p(1,0,0)-p(0,1,0)+p(0,0,0)=1-3/4-1/2+1/2=1/4\ne0$, so $p$ lies outside the candidate affine family.

One admissible counterexample refutes the universal claim. Human review pending.

[Proof](manuscript.md) · [Prior work](review/prior.md) · Human review pending
