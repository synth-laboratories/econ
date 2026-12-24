# When small discounts force condensation

Actions $x$ and types $y$ lie in $[0,1]$. A profile $m$ assigns each type $y$ a Borel probability measure $m_y$ on $[0,1]$, varying continuously in total variation. Fix an initial profile $\mu^0$ and a utility $0 \le U(x,y,m) \le M$ defined for signed-measure families with family norm at most $2$, with a common continuous nondecreasing modulus in $(x,y)$ vanishing at zero and a uniform finite Lipschitz constant in the family norm. No monotonicity in $m$ is assumed.

At discount $\delta>0$, a solution pairs a profile $m$ with a continuous value $\Phi:[0,1]^2\to[0,M]$. Writing $A_y=\int\Phi(z,y)\,m_y(dz)$ and $[a]_+=\max(a,0)$, require the literal density equation
$$m_y(E)=\int_E \frac{\delta}{\delta-\Phi(x,y)+A_y}\,\mu^0_y(dx)$$
with strictly positive denominator $\mu^0_y$-almost everywhere, integrable density, and no singular component, together with the Bellman equation
$$\Phi(x,y)=U(x,y,m)+\frac{1}{2\delta}\int [\Phi(z,y)-\Phi(x,y)]_+^2\,m_y(dz).$$

With $(\mu^0,U,M)$ fixed as $\delta$ varies, must there exist $\delta_0>0$ guaranteeing a solution for every $0<\delta<\delta_0$?

**No, literal-density solutions can fail at all small discounts.** Take $M=1$, the smooth type-independent profile $\mu^0_y(dx)=2(1-x)\,dx$, and $U(x,y,m)=x$. Every primitive condition holds, yet no solution exists for any $0<\delta<\delta_*\approx 0.341249$—and in particular for any $0<\delta\le 1/4$.

**A Bose–Einstein condensation obstruction.** Fix a type $y$, let $\bar u=\max_x U(x,y,m)$, and set $\eta(x)=\bar u-U(x,y,m)$. Suppose a maximizer $x^*$ lies in $\operatorname{supp}(\mu^0_y)$, and define $K_y(m)=\int \eta(x)^{-1}\,\mu^0_y(dx)$. Evaluating the Bellman equation at a maximizer of $\Phi(\cdot,y)$ and at $x^*$ forces $\max_x\Phi(x,y)=\Phi(x^*,y)=\bar u$. Because $D(x)=\delta-\Phi(x,y)+A_y$ is continuous and positive $\mu^0_y$-almost everywhere, $x^*\in\operatorname{supp}(\mu^0_y)$ forces $D(x^*)\ge 0$, so $D(x)\ge\Delta(x):=\bar u-\Phi(x,y)$. The Bellman equation then yields $\eta(x)\le\Delta(x)+\Delta(x)^2/(2\delta)$, giving the coupled lower bound
$$\Delta(x)\ge\sqrt{\delta^2+2\delta\eta(x)}-\delta.$$
If $K_y(m)<\infty$, then $\mu^0_y(\{\eta=0\})=0$, and normalizing $\delta/D(x)\le\delta/\Delta(x)$ requires
$$1\le\int_{\{\eta>0\}}\frac{\delta+\sqrt{\delta^2+2\delta\eta(x)}}{2\eta(x)}\,\mu^0_y(dx)<\delta K_y(m)+\sqrt{\delta K_y(m)/2},$$
giving the necessary condition $\delta>1/(2K_y(m))$. When $\delta\le 1/(2K_y(m))$, the literal density cannot integrate to $1$, forcing any stationary equilibrium to carry a singular atom on the maximizers of $\Phi$.

**Exact certificate and contrast.** In the counterexample, $x^*=1$ lies in $\operatorname{supp}(\mu^0_y)$, $\eta(x)=1-x$, and $K_y(m)=2$, excluding $0<\delta\le 1/4$ directly. Canceling $2(1-x)$ yields $I(\delta)=\int_0^1(\delta+\sqrt{\delta^2+2\delta t})\,dt$, with exact rational certificate $I(1/4)=19/24<1$ (and $I(\delta)<1$ throughout $(0,\delta_*)$). Yet for the same primitives, a literal-density solution exists for every $\delta>1/2$—a genuine small-$\delta$ phase transition. The obstruction disappears when $K_y(m)=\infty$ (as for $\mu^0_y=\mathrm{Unif}[0,1]$, $U=x$, where literal-density solutions persist at small $\delta$) or when $x^*\notin\operatorname{supp}(\mu^0_y)$ (for $\mu^0_y=\delta_0$, $U=x$, $m_y=\delta_0$ and $\Phi=x$ solve every $\delta>0$).

[Proof](manuscript.md) · [Prior work](review/prior.md) · Human review pending
