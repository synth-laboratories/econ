# FE261 Comprehension Check Response

1. **Spaces, regularity, and monotonicity.**
   - **Action and type spaces:** Actions $x$ and types $y$ both lie in $[0,1]$.
   - **Profiles and initial profile $\mu^0$:** A profile $m$ assigns each type $y \in [0,1]$ a Borel probability measure $m_y$ on $[0,1]$ that varies continuously in $y$ in total variation. The fixed initial profile $\mu^0$ is such a profile (so $\mu^0_y$ is a Borel probability measure on $[0,1]$ for each $y$, varying continuously in total variation in $y$).
   - **Utility $U$:** Bounded by $0 \le U(x,y,m) \le M$; defined on signed-measure families with family norm at most $2$; equipped with a common continuous nondecreasing modulus in $(x,y)$ vanishing at zero; and possessing a uniform finite Lipschitz constant in the family norm. (The one-pager does not specify which particular norm is used for the family norm or metric on $[0,1]^2$.)
   - **Monotonicity in $m$:** **No.** No monotonicity in $m$ is assumed.

2. **Quantifier order, dependence of $\delta_0$, and variation of $(m,\Phi)$.**
   - **Claim being disproved:**
     $$\forall\,(\mu^0, U, M)\;\;\exists\,\delta_0 > 0\;\;\forall\,\delta \in (0,\delta_0)\;\;\exists\,(m,\Phi)\text{ solving the literal-density and Bellman equations at }\delta,$$
     where $m$ is a profile (continuous in total variation) and $\Phi : [0,1]^2 \to [0,M]$ is continuous. (The counterexample proves the strong negation $\exists\,(\mu^0, U, M)\;\exists\,\delta_* > 0\;\forall\,\delta \in (0,\delta_*)$ with no solution $(m,\Phi)$.)
   - **May $\delta_0$ depend on $(\mu^0, U, M)$?** **Yes.** $\delta_0$ is chosen after $(\mu^0, U, M)$ are fixed.
   - **Does $(m, \Phi)$ stay fixed as $\delta$ varies?** **No.** $(m, \Phi)$ is chosen inside $\forall\,\delta \in (0,\delta_0)$ and may vary freely with $\delta$.

3. **Proving $\max_x \Phi(x,y) = \Phi(x^*,y) = \bar u$ and $D(x) \ge \Delta(x)$.**
   Fix $y \in [0,1]$ and a solution $(m,\Phi)$ at $\delta > 0$. By continuity on compact $[0,1]$, both $U(\cdot,y,m)$ and $\Phi(\cdot,y)$ attain their maxima; let $x^*$ maximize $U(\cdot,y,m)$ (so $U(x^*,y,m) = \bar u$) and let $\hat x$ maximize $\Phi(\cdot,y)$.
   - **Value at the maximum:** At $\hat x$, $\Phi(z,y) - \Phi(\hat x,y) \le 0$ for all $z$, so $[\Phi(z,y) - \Phi(\hat x,y)]_+ = 0$, and the Bellman equation gives
     $$\max_x \Phi(x,y) = \Phi(\hat x,y) = U(\hat x,y,m) \le \bar u.$$
     At $x^*$, the integral term $\frac{1}{2\delta}\int [\Phi(z,y)-\Phi(x^*,y)]_+^2\,m_y(dz)$ is nonnegative (as $\delta > 0$), so the Bellman equation gives
     $$\Phi(x^*,y) \ge U(x^*,y,m) = \bar u.$$
     Together, $\bar u \le \Phi(x^*,y) \le \max_x \Phi(x,y) \le \bar u$, forcing $\max_x \Phi(x,y) = \Phi(x^*,y) = \bar u$. (This step uses only the Bellman equation.)
   - **Denominator bound:** Recall $D(x) = \delta - \Phi(x,y) + A_y$ and $\Delta(x) := \bar u - \Phi(x,y)$. Evaluating at $x^*$ gives $D(x^*) = \delta - \bar u + A_y$, so $D(x) - \Delta(x) = D(x^*)$ for every $x \in [0,1]$. If $D(x^*) \ge 0$, then $D(x) \ge \Delta(x)$ for all $x \in [0,1]$.
   - **Why $\mu^0_y$-a.e. positivity of $D$ suffices:** Suppose for contradiction that $D(x^*) < 0$. Because $\Phi(\cdot,y)$ is continuous (and $\delta, A_y$ are constants in $x$), $D$ is continuous, so $D < 0$ on some open neighborhood $V \subseteq [0,1]$ of $x^*$. Since $x^* \in \operatorname{supp}(\mu^0_y)$, every open neighborhood of $x^*$ has positive measure, giving $\mu^0_y(V) > 0$—contradicting the requirement that $D > 0$ $\mu^0_y$-almost everywhere. Pointwise positivity everywhere is unnecessary because continuity upgrades a strict failure at $x^*$ into a positive-measure open set of failures; this yields only the weak inequality $D(x^*) \ge 0$ (as $\mu^0_y(\{x^*\})$ may be $0$), which already suffices for $D(x) \ge \Delta(x)$.

4. **Coupled lower bound, mass-normalization integral, and $\delta > 1/(2K_y(m))$.**
   - **Lower bound on $\Delta(x)$:** Because $\max_z \Phi(z,y) = \bar u$, we have $\Delta(x) = \bar u - \Phi(x,y) \ge 0$ and $\Phi(z,y) - \Phi(x,y) \le \Delta(x)$ for all $z$, so $[\Phi(z,y) - \Phi(x,y)]_+^2 \le \Delta(x)^2$. Since $m_y$ is a probability measure and $\delta > 0$, the Bellman equation implies
     $$\Phi(x,y) \le U(x,y,m) + \frac{\Delta(x)^2}{2\delta}.$$
     Subtracting from $\bar u$ yields $\eta(x) = \bar u - U(x,y,m) \le \Delta(x) + \Delta(x)^2/(2\delta)$. Multiplying by $2\delta > 0$ and completing the square gives
     $$(\Delta(x) + \delta)^2 = \Delta(x)^2 + 2\delta\Delta(x) + \delta^2 \ge \delta^2 + 2\delta\eta(x).$$
     Since $\Delta(x) + \delta > 0$ (and $\delta^2 + 2\delta\eta(x) > 0$), taking the positive square root yields
     $$\Delta(x) \ge \sqrt{\delta^2 + 2\delta\eta(x)} - \delta.$$
   - **Feeding into mass normalization when $K_y(m) < \infty$:** Finiteness of $K_y(m) = \int \eta(x)^{-1}\,\mu^0_y(dx)$ (with $\eta \ge 0$) forces $\mu^0_y(\{\eta = 0\}) = 0$, and also $K_y(m) > 0$ since $\eta^{-1} > 0$ on the measure-$1$ set $\{\eta > 0\}$. On $\{\eta > 0\}$, we have $\sqrt{\delta^2 + 2\delta\eta(x)} - \delta > 0$, hence $D(x) \ge \Delta(x) > 0$, and rationalizing gives
     $$\frac{\delta}{D(x)} \le \frac{\delta}{\Delta(x)} \le \frac{\delta}{\sqrt{\delta^2 + 2\delta\eta(x)} - \delta} = \frac{\delta\bigl(\delta + \sqrt{\delta^2 + 2\delta\eta(x)}\bigr)}{(\delta^2 + 2\delta\eta(x)) - \delta^2} = \frac{\delta + \sqrt{\delta^2 + 2\delta\eta(x)}}{2\eta(x)}.$$
     Because the literal-density equation requires $m_y([0,1]) = 1$ with no singular component and $\mu^0_y(\{\eta = 0\}) = 0$, integrating gives
     $$1 = \int_{\{\eta > 0\}} \frac{\delta}{D(x)}\,\mu^0_y(dx) \le \int_{\{\eta > 0\}} \frac{\delta + \sqrt{\delta^2 + 2\delta\eta(x)}}{2\eta(x)}\,\mu^0_y(dx).$$
   - **Strict upper bound and threshold:** For every $x \in \{\eta > 0\}$, $\delta^2 > 0$ and $2\delta\eta(x) > 0$ give the strict inequality $\sqrt{\delta^2 + 2\delta\eta(x)} < \delta + \sqrt{2\delta\eta(x)}$, so
     $$\frac{\delta + \sqrt{\delta^2 + 2\delta\eta(x)}}{2\eta(x)} < \frac{\delta}{\eta(x)} + \sqrt{\frac{\delta}{2}}\,\eta(x)^{-1/2}.$$
     Integrating over the probability space $(\{\eta > 0\}, \mu^0_y)$ preserves strictness because both terms are finite: $\int \delta\eta^{-1}\,d\mu^0_y = \delta K_y(m) < \infty$, and by Cauchy–Schwarz $\int \eta^{-1/2}\,d\mu^0_y \le \sqrt{K_y(m)} < \infty$. Thus
     $$1 < \delta K_y(m) + \sqrt{\delta K_y(m)/2}.$$
     Setting $s = \sqrt{\delta K_y(m)} > 0$, this reads $s^2 + s/\sqrt{2} - 1 > 0$, i.e., $(s - 1/\sqrt{2})(s + \sqrt{2}) > 0$. Since $s + \sqrt{2} > 0$, we must have $s > 1/\sqrt{2}$, hence $\delta K_y(m) > 1/2$, i.e.,
     $$\delta > \frac{1}{2K_y(m)}.$$
     (When $\delta \le 1/(2K_y(m))$, the literal density cannot integrate to $1$, forcing any stationary equilibrium to carry a singular atom on the maximizers of $\Phi$.)

5. **Counterexample calculations and phase transition.**
   Take $M = 1$, $\mu^0_y(dx) = 2(1-x)\,dx$, and $U(x,y,m) = x$. Then $\bar u = 1$, the unique maximizer $x^* = 1$ lies in $\operatorname{supp}(\mu^0_y) = [0,1]$, $\eta(x) = 1 - x$, and $\mu^0_y(\{\eta = 0\}) = \mu^0_y(\{1\}) = 0$.
   - **$K_y(m)$ and threshold:**
     $$K_y(m) = \int_0^1 \frac{1}{1-x}\cdot 2(1-x)\,dx = \int_0^1 2\,dx = 2.$$
     The necessary condition $\delta > 1/(2K_y(m))$ becomes $\delta > 1/4$, directly excluding all $0 < \delta \le 1/4$.
   - **Integral certificate $I(1/4) = 19/24 < 1$:** Canceling $2(1-x)$ and substituting $t = 1 - x$ gives
     $$I(\delta) = \int_0^1 \frac{\delta + \sqrt{\delta^2 + 2\delta(1-x)}}{2(1-x)}\cdot 2(1-x)\,dx = \int_0^1 \bigl(\delta + \sqrt{\delta^2 + 2\delta t}\bigr)\,dt.$$
     Using $u = \delta^2 + 2\delta t$ ($du = 2\delta\,dt$),
     $$I(\delta) = \delta + \frac{(\delta^2 + 2\delta)^{3/2} - \delta^3}{3\delta}.$$
     At $\delta = 1/4$, we have $\delta^2 = 1/16$, $\delta^2 + 2\delta = 9/16 = (3/4)^2$, so $(\delta^2 + 2\delta)^{3/2} = 27/64$ and $\delta^3 = 1/64$, giving
     $$I(1/4) = \frac{1}{4} + \frac{27/64 - 1/64}{3/4} = \frac{1}{4} + \frac{13}{32}\cdot\frac{4}{3} = \frac{6}{24} + \frac{13}{24} = \frac{19}{24} < 1.$$
     Since $I(\delta)$ is continuous and strictly increasing in $\delta > 0$ (with $\lim_{\delta\to 0^+} I(\delta) = 0$ and $I(1/2) = (5 + 5\sqrt{5})/12 > 1$), $I(\delta) < 1$ holds throughout $(0, \delta_*)$ for the unique root $\delta_* \approx 0.341249$ reported in the one-pager, sharpening the excluded range from $(0, 1/4]$ to $(0, \delta_*)$.
   - **Contrast with $\delta > 1/2$:** For the same primitives, no literal-density solution exists for any $0 < \delta < \delta_* \approx 0.341249$ (in particular, $0 < \delta \le 1/4$), whereas a literal-density solution exists for every $\delta > 1/2$. Thus the failure is a genuine small-$\delta$ phase transition rather than global nonexistence. (The one-pager does not state what happens on $[\delta_*, 1/2]$.)

6. **Counterfactual: $\mu^0_y(dx) = (1-\alpha)\,2(1-x)\,dx + \alpha\,dx$ for fixed $\alpha \in (0,1]$.**
   - **Primitive conditions surviving:** **All** of them. $M = 1$, $U(x,y,m) = x$, $\bar u = 1$, $x^* = 1$, and $\eta(x) = 1 - x$ are unchanged, so the utility bounds, common modulus, and Lipschitz condition (with constant $0$ in $m$) still hold. The mixed measure is a convex combination of two Borel probability measures on $[0,1]$ independent of $y$ (hence a probability measure varying continuously in total variation), and its density $2(1-\alpha)(1-x) + \alpha \ge \alpha > 0$ on $[0,1]$ keeps $\operatorname{supp}(\mu^0_y) = [0,1]$, so $x^* = 1 \in \operatorname{supp}(\mu^0_y)$ still holds. Also $\mu^0_y(\{\eta = 0\}) = \mu^0_y(\{1\}) = 0$ still holds.
   - **Bellman-derived inequalities surviving:** All steps prior to assuming $K_y(m) < \infty$ survive for any putative solution at $\delta > 0$:
     - $\max_x \Phi(x,y) = \Phi(1,y) = 1$;
     - $D(1) \ge 0$ and hence $D(x) \ge \Delta(x) := 1 - \Phi(x,y)$ for all $x \in [0,1]$ (by continuity, $\mu^0_y$-a.e. positivity of $D$, and $1 \in \operatorname{supp}(\mu^0_y)$);
     - $1 - x \le \Delta(x) + \Delta(x)^2/(2\delta)$ and $\Delta(x) \ge \sqrt{\delta^2 + 2\delta(1-x)} - \delta$;
     - on $[0,1)$, $\delta/D(x) \le \bigl(\delta + \sqrt{\delta^2 + 2\delta(1-x)}\bigr)/(2(1-x))$, and therefore $1 \le I_\alpha(\delta)$.
   - **What happens to $K_y(m)$:**
     $$K_y(m) = \int_0^1 \frac{(1-\alpha)\,2(1-x) + \alpha}{1-x}\,dx = 2(1-\alpha) + \alpha\int_0^1 \frac{dx}{1-x} = +\infty$$
     for every $\alpha \in (0,1]$, because $\alpha > 0$ and $\int_0^1 (1-x)^{-1}\,dx$ diverges logarithmically at $x = 1$. Thus the finite-$K_y(m)$ hypothesis fails, the upper bound $\delta K_y(m) + \sqrt{\delta K_y(m)/2}$ becomes $+\infty$, and the threshold $1/(2K_y(m))$ collapses to $0$, giving no positive lower bound on $\delta$.
   - **What happens to the integral certificate $I(\delta)$:** Writing $I_\alpha(\delta)$ for the modified normalization upper bound and substituting $t = 1 - x$,
     $$I_\alpha(\delta) = (1-\alpha)\int_0^1 \bigl(\delta + \sqrt{\delta^2 + 2\delta t}\bigr)\,dt + \alpha\int_0^1 \frac{\delta + \sqrt{\delta^2 + 2\delta t}}{2t}\,dt.$$
     For every $\delta > 0$ and $t \in (0,1]$, the second integrand satisfies $\bigl(\delta + \sqrt{\delta^2 + 2\delta t}\bigr)/(2t) > \delta/t$, whose integral over $(0,1]$ diverges logarithmically to $+\infty$ at $t = 0$. Since $\alpha > 0$ and the first term is nonnegative and finite, $I_\alpha(\delta) = +\infty$ for every $\delta > 0$ (in particular, $I_\alpha(1/4) = +\infty$, destroying the rational certificate $19/24 < 1$). The inequality $1 \le I_\alpha(\delta)$ still holds, but only vacuously as $1 \le +\infty$.
   - **Conclusion for small-$\delta$ literal-density solutions:** The condensation obstruction **disappears** for every $\alpha \in (0,1]$: neither $\delta > 1/(2K_y(m))$ nor $I_\alpha(\delta) < 1$ excludes any $\delta > 0$. However, the one-pager's obstruction is only a *necessary* condition when $K_y(m) < \infty$, not a general existence theorem when $K_y(m) = \infty$. At the endpoint $\alpha = 1$ ($\mu^0_y = \mathrm{Unif}[0,1]$, $U = x$), the one-pager explicitly states that literal-density solutions persist at small $\delta$. For $\alpha \in (0,1)$, based strictly on the one-pager, one can conclude only that this obstruction no longer rules out small-$\delta$ literal-density solutions—actual small-$\delta$ existence is not established by the one-pager alone.
