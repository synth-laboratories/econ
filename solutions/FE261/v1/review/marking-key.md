# FE261 · Marking key

**Total: 12 points (2 points per question).** Score strictly against [`one-pager.md`](../one-pager.md).

## Reconstruct the argument

1. **Model and primitives (2 points)**
   - **1 pt:** Identifies $\Omega = [0,1]$ (actions), $I = [0,1]$ (types), and that $m$ and $\mu^0$ assign each type $y$ a Borel probability measure varying continuously in total variation.
   - **1 pt:** States $0 \le U(x,y,m) \le M$ on signed-measure families with family norm at most $2$, common continuous nondecreasing modulus in $(x,y)$ vanishing at $0$, uniform finite family-norm Lipschitz constant, and **no** monotonicity in $m$.

2. **Quantifier order (2 points)**
   - **1 pt:** States the universal claim accurately: for every admissible $(\mu^0, U, M)$, there exists $\delta_0 > 0$ such that for every $0 < \delta < \delta_0$, there exists a literal-density solution $(m, \Phi)$ (no singular component, $\mu^0_y$-a.e. positive denominator, integrable density, Bellman equation).
   - **1 pt:** Notes $\delta_0$ may depend on the fixed primitives $(\mu^0, U, M)$, while $(m, \Phi)$ may vary with $\delta$ (disproof exhibits one fixed admissible primitive triple with no solution across $(0, \delta_*)$, hence no $\delta_0 > 0$).

3. **Maximum value and denominator bound (2 points)**
   - **1 pt:** Evaluates the Bellman equation at a maximizer $x_0$ of $\Phi(\cdot,y)$ (positive-part term vanishes, giving $\max \Phi \le U(x_0,y,m) \le \bar u$) and at $x^*$ (nonnegative integral gives $\Phi(x^*,y) \ge U(x^*,y,m) = \bar u$), concluding $\max_x \Phi(x,y) = \Phi(x^*,y) = \bar u$.
   - **1 pt:** Uses continuity of $D(x) = \delta - \Phi(x,y) + A_y$ and $x^* \in \operatorname{supp}(\mu^0_y)$ to show $D(x^*) < 0$ would violate $\mu^0_y$-a.e. positivity on an open neighborhood of positive measure; hence $D(x^*) \ge 0$ (equality at $x^*$ is allowed) and $D(x) = D(x^*) + \Delta(x) \ge \Delta(x)$.

4. **Coupled Bellman lower bound and $\delta > 1/(2K_y(m))$ (2 points)**
   - **1 pt:** Uses $\Phi(z,y) - \Phi(x,y) \le \bar u - \Phi(x,y) = \Delta(x)$ to bound $[\Phi(z,y)-\Phi(x,y)]_+^2 \le \Delta(x)^2$, integrates over the probability measure $m_y$ to obtain $\eta(x) \le \Delta(x) + \Delta(x)^2/(2\delta)$, completes the square $(\Delta(x)+\delta)^2 \ge \delta^2 + 2\delta\eta(x)$, and takes square roots to get $\Delta(x) \ge \sqrt{\delta^2 + 2\delta\eta(x)} - \delta$.
   - **1 pt:** Uses $K_y(m) < \infty \implies \mu^0_y(\{\eta=0\}) = 0$, rationalizes $\delta/D(x) \le \delta/\Delta(x) \le (\delta + \sqrt{\delta^2+2\delta\eta(x)})/(2\eta(x))$ to get $1 < \delta K_y(m) + \sqrt{\delta K_y(m)/2}$, and observes that $s := \delta K_y(m) \le 1/2$ yields $s + \sqrt{s/2} \le 1/2 + 1/2 = 1$, contradicting the strict inequality, so $\delta > 1/(2K_y(m))$.

5. **Counterexample, certificate, and phase transition (2 points)**
   - **1 pt:** Identifies $x^* = 1 \in \operatorname{supp}(\mu^0_y)$, $\eta(x) = 1-x$, computes $K_y(m) = \int_0^1 \frac{2(1-x)}{1-x}\,dx = 2$ (ruling out $0 < \delta \le 1/4$), and verifies $I(1/4) = \int_0^1 (\frac{1}{4} + \sqrt{\frac{1}{16}+\frac{t}{2}})\,dt = \frac{1}{4} + \frac{4}{3}(\frac{27}{64} - \frac{1}{64}) = \frac{1}{4} + \frac{13}{24} = \frac{19}{24} < 1$ (with nonexistence extending to $(0, \delta_*)$, $\delta_* \approx 0.341249$).
   - **1 pt:** Contrasts this with existence of a literal-density solution for every $\delta > 1/2$ for the same primitives (genuine small-$\delta$ condensation phase transition rather than global unsolvability).

## Required counterfactual

6. **Mixed uniform initial profile $\mu^0_y(dx) = (1-\alpha)\,2(1-x)\,dx + \alpha\,dx$, $\alpha \in (0,1]$ (2 points)**
   - **1 pt:** Correctly identifies what survives: all admissibility conditions ($\mu^0_y$ remains a type-independent TV-continuous probability measure, $U=x \in [0,1]$, $M=1$), $x^*=1 \in \operatorname{supp}(\mu^0_y)$, $\eta(x)=1-x$, and the Bellman/support bounds $\max_x\Phi(x,y)=\Phi(1,y)=1$, $D(1)\ge 0$, $D(x)\ge\Delta(x)$, and $\Delta(x)\ge\sqrt{\delta^2+2\delta(1-x)}-\delta$. Also identifies what fails: $K_y(m) = 2(1-\alpha) + \alpha\int_0^1 (1-x)^{-1}\,dx = +\infty$ and the exact density-bound integral diverges to $+\infty$ (near $x=1$, the added $\alpha\,dx$ term is no longer canceled by $1-x$).
   - **1 pt:** Draws the logically exact conclusion: the necessary condition $\delta > 1/(2K_y(m))$ collapses to $\delta > 0$ and the certificate $I(\delta) < 1$ loses all guarantee, so the condensation obstruction **disappears**; crucially, failing a necessary condition does **not** by itself prove existence for all $\alpha \in (0,1]$ (only noting that at $\alpha = 1$, $\mu^0_y = \mathrm{Unif}[0,1]$, literal-density solutions persist at small $\delta$).
