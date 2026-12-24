## Verdict

**`disproof`**

The answer to FE-261 is **no**. Even for smooth, bounded, action-only utilities and smooth, full-support, type-independent initial profiles, the literal density formulation with no singular component can fail to admit any solution at all sufficiently small discounts $\delta > 0$.

Specifically, for the admissible primitives $M = 1$, $\mu^0_y(dx) = 2(1 - x)\,dx$ on $\Omega = [0, 1]$, and $U(x, y, m) = x$, **no solution pair $(m, \Phi)$ exists for any $0 < \delta < \delta_* \approx 0.341249$** (and in particular for all $0 < \delta \le 1/4$, with exact rational certificate $1 \le I(1/4) = 19/24 < 1$ and general integrability bound $\delta > 1/(2K) = 1/4$). The obstruction is a **Bose–Einstein condensation** mechanism: whenever a utility maximizer $x^* \in \operatorname{supp}(\mu^0_y)$ satisfies $K_y(m) := \int_\Omega (U(x^*, y, m) - U(x, y, m))^{-1}\,\mu^0_y(dx) < \infty$, the literal density cannot integrate to $1$ once $\delta \le 1/(2K_y(m))$, forcing any stationary equilibrium measure to carry a singular atom on $\arg\max_x \Phi(x, y)$. The same obstruction holds with the uniform Lebesgue initial profile $\mu^0_y = \mathrm{Unif}[0, 1]$ and $U(x, y, m) = 1 - \sqrt{1 - x}$, as well as for heterogeneous, $y$-varying $\mu^0_y$ and non-monotone $m$-coupled utilities. Conversely, for the primary counterexample, a literal-density solution **does** exist for every $\delta > 1/2$ (proved via Schauder's fixed-point theorem), confirming a genuine small-$\delta$ condensation phase transition rather than a vacuous incompatibility.

## Statement

Let $\Omega = [0, 1]$ be the action space and $I = [0, 1]$ the type space. Equip the space of finite signed Borel measures on $\Omega$ with the total variation norm
$$\|\nu\|_{\mathrm{TV}} := \sup\left\{\left|\int_\Omega f(x)\,\nu(dx)\right| : f : \Omega \to [-1, 1] \text{ Borel measurable}\right\},$$
and equip families $m = (m_y)_{y \in I}$ of finite signed Borel measures on $\Omega$ with the supremum norm
$$\|m\|_{\mathrm{fam}} := \sup_{y \in I} \|m_y\|_{\mathrm{TV}}.$$
A **profile** is a map $y \mapsto m_y$ assigning each $y \in I$ a Borel probability measure $m_y$ on $\Omega$, continuously with respect to $\|\cdot\|_{\mathrm{TV}}$. Fix an initial profile $\mu^0$ of this kind.

Take a fixed utility function $U(x, y, m)$ defined for $x \in \Omega$, $y \in I$, and families $m$ of finite signed Borel measures on $\Omega$ with $\|m\|_{\mathrm{fam}} \le 2$, satisfying:
1. $0 \le U(x, y, m) \le M$ for a finite constant $M > 0$;
2. there exists a common continuous, nondecreasing modulus of continuity $\omega : [0, \infty) \to [0, \infty)$ with $\omega(0) = 0$ such that $|U(x, y, m) - U(x', y', m)| \le \omega(d((x, y), (x', y')))$ for all $(x, y), (x', y') \in \Omega \times I$ and all $m$ with $\|m\|_{\mathrm{fam}} \le 2$;
3. there exists a uniform finite Lipschitz constant $L \ge 0$ such that $|U(x, y, m) - U(x, y, m')| \le L \|m - m'\|_{\mathrm{fam}}$ for all $(x, y) \in \Omega \times I$ and all $m, m'$ with $\|m\|_{\mathrm{fam}}, \|m'\|_{\mathrm{fam}} \le 2$.

No monotonicity in $m$ is assumed. The primitives $(\mu^0, U, M)$ are fixed independently of $\delta$.

At discount $\delta > 0$, a **solution** is a profile $m$ and a continuous function $\Phi : \Omega \times I \to [0, M]$ such that, writing $A_y := \int_\Omega \Phi(z, y)\,m_y(dz)$ and $[a]_+ := \max(a, 0)$:
- **(D)** For every $y \in I$, the denominator $\delta - \Phi(x, y) + A_y$ is strictly positive for $\mu^0_y$-almost every $x \in \Omega$, the density $x \mapsto \frac{\delta}{\delta - \Phi(x, y) + A_y}$ is $\mu^0_y$-integrable, and for every Borel set $E \subseteq \Omega$,
  $$m_y(E) = \int_E \frac{\delta}{\delta - \Phi(x, y) + A_y}\,\mu^0_y(dx)$$
  (literal density formulation with no extra singular component).
- **(B)** For every $(x, y) \in \Omega \times I$,
  $$\Phi(x, y) = U(x, y, m) + \frac{1}{2\delta}\int_\Omega [\Phi(z, y) - \Phi(x, y)]_+^2\,m_y(dz).$$

**Question (FE-261).** *For every such choice of primitives $(\mu^0, U, M)$, does there exist $\delta_0 > 0$, possibly depending on $(\mu^0, U, M)$, such that for each $0 < \delta < \delta_0$ there is at least one solution pair $(m, \Phi)$?*

We disprove this universal statement via the following theorems.

**Theorem 1 (Main Disproof).** *Let $M = 1$, let $\mu^0_y(E) := \int_E 2(1 - x)\,dx$ for every $y \in I$ and Borel $E \subseteq \Omega$, and let $U(x, y, m) := x$ for all $x \in \Omega$, $y \in I$, and $\|m\|_{\mathrm{fam}} \le 2$. Then $(\mu^0, U, M)$ satisfies all primitive assumptions of FE-261, yet for every $\delta \in (0, \delta_*)$—where $\delta_* \approx 0.341249486194$ is the unique real root of $12\delta^3 - 3\delta^2 + 26\delta - 9 = 0$, and in particular for every $\delta \in (0, 1/3]$ and every $\delta \in (0, 1/4]$—there exists **no** solution pair $(m, \Phi)$ at discount $\delta$. Consequently, no $\delta_0 > 0$ exists.*

**Theorem 2 (General Condensation Obstruction).** *Let $(\mu^0, U, M)$ be any admissible primitives and suppose $(m, \Phi)$ is a solution at discount $\delta > 0$. Fix $y \in I$, let $\bar{u}_y := \max_{x \in \Omega} U(x, y, m)$, and set $\eta_y(x) := \bar{u}_y - U(x, y, m) \ge 0$. Suppose there exists $x^* \in \operatorname{supp}(\mu^0_y)$ with $U(x^*, y, m) = \bar{u}_y$, and define*
$$K_y(m) := \int_\Omega \frac{1}{\eta_y(x)}\,\mu^0_y(dx) \in (0, +\infty].$$
*If $K_y(m) < \infty$, then $\mu^0_y(\{\eta_y = 0\}) = 0$,*
$$1 \le \int_{\{\eta_y > 0\}} \frac{\delta + \sqrt{\delta^2 + 2\delta\,\eta_y(x)}}{2\,\eta_y(x)}\,\mu^0_y(dx) < \delta K_y(m) + \sqrt{\frac{\delta K_y(m)}{2}},$$
*and necessarily*
$$\delta > \frac{1}{2\,K_y(m)}.$$

## Argument

### 1. Proof of Theorem 2 (General Condensation Obstruction)

Assume $(\mu^0, U, M)$ are admissible primitives and $(m, \Phi)$ is a solution at discount $\delta > 0$. Fix $y \in I$, and abbreviate $\mu := \mu^0_y$, $\nu := m_y$, $\varphi(x) := \Phi(x, y)$, $u(x) := U(x, y, m)$, and $A := A_y$. Since $U$ has a continuous modulus of continuity in $(x, y)$ vanishing at $0$, the function $u : [0, 1] \to [0, M]$ is continuous; hence $\bar{u} := \max_{x \in [0, 1]} u(x)$ is attained, and $\eta(x) := \bar{u} - u(x) \ge 0$ is continuous on $[0, 1]$. Thus $1/\eta : [0, 1] \to (0, +\infty]$ is Borel measurable (with $1/\eta(x) \ge 1/M > 0$ when $\bar{u} > 0$, or $1/\eta \equiv +\infty$ if $u$ is constant), so $K := \int_{[0, 1]} \frac{1}{\eta(x)}\,\mu(dx) \in (0, +\infty]$ is well-defined. Assume $x^* \in \operatorname{supp}(\mu)$ satisfies $u(x^*) = \bar{u}$ and $K < \infty$.

**Step 1 ($\max_{x \in [0, 1]} \varphi(x) = \varphi(x^*) = \bar{u}$).**
Because $\varphi : [0, 1] \to [0, M]$ is continuous on the compact interval $[0, 1]$, its maximum $\bar{\varphi} := \max_{z \in [0, 1]} \varphi(z)$ is attained at some $x_0 \in [0, 1]$. For every $z \in [0, 1]$, $\varphi(z) - \varphi(x_0) \le 0$, so $[\varphi(z) - \varphi(x_0)]_+ = 0$. Evaluating (B) at $x_0$ gives
$$\bar{\varphi} = \varphi(x_0) = u(x_0) + \frac{1}{2\delta}\int_{[0, 1]} [\varphi(z) - \varphi(x_0)]_+^2\,\nu(dz) = u(x_0) \le \bar{u}.$$
On the other hand, evaluating (B) at $x^*$ gives
$$\bar{\varphi} \ge \varphi(x^*) = u(x^*) + \frac{1}{2\delta}\int_{[0, 1]} [\varphi(z) - \varphi(x^*)]_+^2\,\nu(dz) \ge u(x^*) = \bar{u}.$$
Therefore $\bar{\varphi} = \varphi(x^*) = \bar{u}$.

**Step 2 ($\delta + A \ge \bar{u}$).**
Define the continuous function $D(x) := \delta - \varphi(x) + A$ on $[0, 1]$. Suppose for contradiction that $D(x^*) < 0$. By continuity of $D$ at $x^*$, there exists an open neighborhood $V \subseteq [0, 1]$ of $x^*$ (in the subspace topology of $[0, 1]$) such that $D(x) < 0$ for all $x \in V$. Since $x^* \in \operatorname{supp}(\mu)$, we have $\mu(V) > 0$. Thus $\{x \in [0, 1] : D(x) \le 0\} \supseteq V$ has strictly positive $\mu$-measure, contradicting the requirement in (D) that $D(x) > 0$ for $\mu$-almost every $x \in [0, 1]$. Hence $D(x^*) \ge 0$, which by Step 1 means $\delta + A \ge \varphi(x^*) = \bar{u}$.

**Step 3 (Pointwise quadratic lower bound on $\Delta(x) := \bar{u} - \varphi(x)$).**
By Step 1, $\Delta(x) := \bar{u} - \varphi(x) \ge 0$ for every $x \in [0, 1]$. For every $x, z \in [0, 1]$,
$$\varphi(z) - \varphi(x) = (\bar{u} - \Delta(z)) - (\bar{u} - \Delta(x)) = \Delta(x) - \Delta(z) \le \Delta(x)$$
because $\Delta(z) \ge 0$. Since $\Delta(x) \ge 0$, it follows that $0 \le [\varphi(z) - \varphi(x)]_+ \le \Delta(x)$, hence $[\varphi(z) - \varphi(x)]_+^2 \le \Delta(x)^2$ for all $x, z \in [0, 1]$. Subtracting (B) from $\bar{u}$ and using that $\nu$ is a probability measure ($\nu([0, 1]) = 1$), we obtain for every $x \in [0, 1]$:
$$\eta(x) = \bar{u} - u(x) = \Delta(x) + \frac{1}{2\delta}\int_{[0, 1]} [\varphi(z) - \varphi(x)]_+^2\,\nu(dz) \le \Delta(x) + \frac{\Delta(x)^2}{2\delta}.$$
Multiplying by $2\delta > 0$ and adding $\delta^2$ to both sides yields
$$(\Delta(x) + \delta)^2 = \Delta(x)^2 + 2\delta\Delta(x) + \delta^2 \ge \delta^2 + 2\delta\,\eta(x).$$
Because $\Delta(x) + \delta > 0$, taking nonnegative square roots gives
$$\Delta(x) \ge \sqrt{\delta^2 + 2\delta\,\eta(x)} - \delta \qquad \text{for all } x \in [0, 1].$$
For every $x \in \{\eta > 0\}$, we have $\sqrt{\delta^2 + 2\delta\,\eta(x)} > \delta$, so $\Delta(x) > 0$. By Step 2, $D(x) = (\delta + A - \bar{u}) + \Delta(x) \ge \Delta(x) > 0$ on $\{\eta > 0\}$. Rationalizing the reciprocal yields, for every $x \in \{\eta > 0\}$,
$$0 < \frac{\delta}{D(x)} \le \frac{\delta}{\Delta(x)} \le \frac{\delta}{\sqrt{\delta^2 + 2\delta\,\eta(x)} - \delta} = \frac{\delta\left(\sqrt{\delta^2 + 2\delta\,\eta(x)} + \delta\right)}{(\delta^2 + 2\delta\,\eta(x)) - \delta^2} = \frac{\delta + \sqrt{\delta^2 + 2\delta\,\eta(x)}}{2\,\eta(x)}.$$

**Step 4 (Mass-normalization bound and strict lower bound on $\delta$).**
Since $K = \int_{[0, 1]} \frac{1}{\eta(x)}\,\mu(dx) < \infty$ and $1/\eta = +\infty$ on the closed Borel set $\{\eta = 0\}$, we have $\mu(\{\eta = 0\}) = 0$, so $\mu(\{\eta > 0\}) = 1$. Applying (D) with $E = [0, 1]$ and using $\nu([0, 1]) = 1$ gives
$$1 = \nu([0, 1]) = \int_{[0, 1]} \frac{\delta}{D(x)}\,\mu(dx) = \int_{\{\eta > 0\}} \frac{\delta}{D(x)}\,\mu(dx) \le \int_{\{\eta > 0\}} \frac{\delta + \sqrt{\delta^2 + 2\delta\,\eta(x)}}{2\,\eta(x)}\,\mu(dx).$$
Next, for every $x \in \{\eta > 0\}$ we have $\delta > 0$ and $\eta(x) > 0$, so $(\delta + \sqrt{2\delta\,\eta(x)})^2 = \delta^2 + 2\delta\,\eta(x) + 2\delta\sqrt{2\delta\,\eta(x)} > \delta^2 + 2\delta\,\eta(x)$, hence strictly
$$\sqrt{\delta^2 + 2\delta\,\eta(x)} < \delta + \sqrt{2\delta\,\eta(x)}, \qquad \frac{\delta + \sqrt{\delta^2 + 2\delta\,\eta(x)}}{2\,\eta(x)} < \frac{\delta}{\eta(x)} + \sqrt{\frac{\delta}{2\,\eta(x)}}.$$
Because $\mu(\{\eta > 0\}) = 1 > 0$, integrating this strict pointwise inequality against $\mu$ gives
$$1 < \delta \int_{\{\eta > 0\}} \frac{1}{\eta(x)}\,\mu(dx) + \sqrt{\frac{\delta}{2}} \int_{\{\eta > 0\}} \frac{1}{\sqrt{\eta(x)}}\,\mu(dx).$$
To bound the second integral elementarily, note that for every $w \ge 0$ and $c > 0$, $(\sqrt{w} - c)^2 \ge 0$ implies $\sqrt{w} \le \frac{w}{2c} + \frac{c}{2}$. Applying this with $w = 1/\eta(x)$ and $c = \sqrt{K} > 0$ and integrating against the probability measure $\mu$ on $\{\eta > 0\}$ gives
$$\int_{\{\eta > 0\}} \frac{1}{\sqrt{\eta(x)}}\,\mu(dx) \le \frac{K}{2\sqrt{K}} + \frac{\sqrt{K}}{2} = \sqrt{K}.$$
Therefore, writing $s := \delta K > 0$,
$$1 < s + \sqrt{\frac{s}{2}}.$$
If $s \le 1/2$, then $\sqrt{s/2} \le \sqrt{1/4} = 1/2$, whence $s + \sqrt{s/2} \le 1/2 + 1/2 = 1$, a contradiction. Thus $s > 1/2$, i.e., $\delta > \frac{1}{2K}$. $\square$

---

### 2. Proof of Theorem 1 (Primary Counterexample and Exact Nonexistence Range)

Define the fixed primitives $(\mu^0, U, M)$ by $M := 1$,
$$\mu^0_y(E) := \int_E 2(1 - x)\,dx \qquad (y \in I,\; E \in \mathcal{B}([0, 1])),$$
and
$$U(x, y, m) := x \qquad \text{for all } x \in [0, 1],\; y \in [0, 1],\; \text{and } m \text{ with } \|m\|_{\mathrm{fam}} \le 2.$$

**Admissibility of primitives.**
1. *Initial profile $\mu^0$:* For each $y \in [0, 1]$, the density $x \mapsto 2(1 - x)$ is nonnegative and continuous on $[0, 1]$ with $\int_0^1 2(1 - x)\,dx = [-(1 - x)^2]_0^1 = 1$, so $\mu^0_y$ is a Borel probability measure on $\Omega$. Since $\mu^0_y$ does not depend on $y$, $\|\mu^0_y - \mu^0_{y'}\|_{\mathrm{TV}} = 0$ for all $y, y' \in I$, so $y \mapsto \mu^0_y$ is continuous in total variation.
2. *Utility $U$ and bound $M$:* $M = 1 \in (0, \infty)$, and $0 \le U(x, y, m) = x \le 1 = M$ on the entire domain $\Omega \times I \times \{m : \|m\|_{\mathrm{fam}} \le 2\}$. For any $(x, y), (x', y') \in [0, 1]^2$ and any $m$ with $\|m\|_{\mathrm{fam}} \le 2$,
   $$|U(x, y, m) - U(x', y', m)| = |x - x'| \le d((x, y), (x', y')),$$
   where $d$ is any of the standard product metrics ($\ell_1$, $\ell_2$, or $\ell_\infty$) on $[0, 1]^2$; hence $\omega(r) = r$ is a common continuous, nondecreasing modulus of continuity vanishing at $0$. For all $m, m'$ with family norm at most $2$, $|U(x, y, m) - U(x, y, m')| = 0 \le L\|m - m'\|_{\mathrm{fam}}$ for any $L \ge 0$ (e.g., $L = 0$, or $L = 1$).
3. *Independence of $\delta$:* $\mu^0$, $U$, and $M$ are fixed independently of $\delta$.

**Nonexistence for $0 < \delta \le 1/4$ (immediate from Theorem 2).**
Fix $y = 0$. For any profile $m$, $u(x) = x$ has unique maximizer $x^* = 1$ with $\bar{u}_0 = 1$ and $\eta_0(x) = 1 - x$. For every $\eta \in (0, 1]$,
$$\mu^0_0([1 - \eta, 1]) = \int_{1 - \eta}^1 2(1 - x)\,dx = \eta^2 > 0,$$
so $x^* = 1 \in \operatorname{supp}(\mu^0_0)$. Moreover,
$$K_0(m) = \int_0^1 \frac{1}{1 - x} \cdot 2(1 - x)\,dx = \int_0^1 2\,dx = 2 < \infty.$$
By Theorem 2, any solution $(m, \Phi)$ at discount $\delta > 0$ must satisfy $\delta > \frac{1}{2 \cdot 2} = \frac{1}{4}$. Hence no solution exists for any $\delta \in (0, 1/4]$.

**Sharper exact bound $0 < \delta < \delta_* \approx 0.341249$.**
Applying the first inequality of Theorem 2 directly to $\eta_0(x) = 1 - x$ and $\mu^0_0(dx) = 2(1 - x)\,dx$, the factor $2(1 - x)$ cancels exactly on $[0, 1)$:
$$1 \le \int_0^1 \frac{\delta + \sqrt{\delta^2 + 2\delta(1 - x)}}{2(1 - x)} \cdot 2(1 - x)\,dx = \int_0^1 \left(\delta + \sqrt{\delta^2 + 2\delta t}\right) dt =: I(\delta),$$
where $t = 1 - x$. Since $\frac{d}{dt}\left(\frac{(\delta^2 + 2\delta t)^{3/2}}{3\delta}\right) = \sqrt{\delta^2 + 2\delta t}$ for $\delta > 0$, we evaluate $I(\delta)$ in closed form:
$$I(\delta) = \delta + \frac{(\delta^2 + 2\delta)^{3/2} - \delta^3}{3\delta} = \delta + \frac{\sqrt{\delta}(\delta + 2)^{3/2} - \delta^2}{3}.$$
At $\delta = 1/4$, both $\delta = (1/2)^2$ and $\delta + 2 = (3/2)^2$ are exact rational squares, yielding the exact rational certificate
$$I(1/4) = \frac{1}{4} + \frac{\frac{1}{2}\cdot\left(\frac{3}{2}\right)^3 - \frac{1}{16}}{3} = \frac{1}{4} + \frac{\frac{27}{16} - \frac{1}{16}}{3} = \frac{1}{4} + \frac{13}{24} = \frac{19}{24} < 1.$$
Because $\delta \mapsto \delta + \sqrt{\delta^2 + 2\delta t}$ is strictly increasing on $(0, \infty)$ for every $t \in [0, 1]$, $I(\delta)$ is strictly increasing on $(0, \infty)$ with $\lim_{\delta \downarrow 0} I(\delta) = 0$ and $\lim_{\delta \to \infty} I(\delta) = \infty$. Furthermore, for every $\delta > 0$, $\delta^2 - 3\delta + 3 = (\delta - 3/2)^2 + 3/4 > 0$, so
$$I(\delta) < 1 \iff \sqrt{\delta}(\delta + 2)^{3/2} < \delta^2 - 3\delta + 3 \iff \delta(\delta + 2)^3 < (\delta^2 - 3\delta + 3)^2.$$
Expanding both sides cancels the $\delta^4$ term identically:
$$\delta(\delta + 2)^3 - (\delta^2 - 3\delta + 3)^2 = (\delta^4 + 6\delta^3 + 12\delta^2 + 8\delta) - (\delta^4 - 6\delta^3 + 15\delta^2 - 18\delta + 9) = 12\delta^3 - 3\delta^2 + 26\delta - 9 =: P(\delta).$$
Since $P'(\delta) = 36\delta^2 - 6\delta + 26 = 36(\delta - 1/12)^2 + 103/4 > 0$ for all $\delta \in \mathbb{R}$, $P$ has a unique real root $\delta_*$. Because $P(1/3) = 4/9 - 1/3 + 26/3 - 9 = -2/9 < 0$ and $P(1/2) = 3/2 - 3/4 + 13 - 9 = 19/4 > 0$, we have $\delta_* \in (1/3, 1/2)$ (numerically $\delta_* \approx 0.341249486194$). For every $\delta \in (0, \delta_*)$, $P(\delta) < 0$, hence $I(\delta) < 1$, contradicting $1 \le I(\delta)$. Therefore no solution exists for any $\delta \in (0, \delta_*)$, and no $\delta_0 > 0$ exists. $\square$

---

### 3. Additional Counterexamples (Uniform $\mu^0$ and Non-Monotone Coupled Utilities)

Theorem 2 immediately yields two further counterexamples showing that the failure is not caused by the vanishing density of $\mu^0$ at $x = 1$, by homogeneity across types $y$, or by the absence of $m$-coupling.

**Corollary 1 (Strictly positive uniform initial profile $\mu^0_y = \mathrm{Unif}[0, 1]$).**
*Let $M = 1$, $\mu^0_y(E) := \int_E 1\,dx$ (Lebesgue measure on $[0, 1]$ for every $y \in I$), and $U(x, y, m) := 1 - \sqrt{1 - x}$. Then $(\mu^0, U, M)$ is admissible, and no solution exists for any $\delta \in (0, \delta_*)$.*

*Proof.* Clearly $\mu^0$ is TV-continuous (constant in $y$) with strictly positive constant density $1$ everywhere on $[0, 1]$, and $0 \le U \le 1 = M$ with family-norm Lipschitz constant $0$. For any $x, x' \in [0, 1]$, writing $a = 1 - x \ge 0$ and $b = 1 - x' \ge 0$, we have $(\sqrt{a} - \sqrt{b})^2 \le |\sqrt{a} - \sqrt{b}|(\sqrt{a} + \sqrt{b}) = |a - b|$, so
$$|U(x, y, m) - U(x', y', m)| = |\sqrt{1 - x} - \sqrt{1 - x'}| \le \sqrt{|x - x'|} \le \sqrt{d((x, y), (x', y'))}$$
for $\ell_1$, $\ell_2$, and $\ell_\infty$ metrics; thus $\omega(r) = \sqrt{r}$ is a common continuous, nondecreasing modulus of continuity with $\omega(0) = 0$. At $y = 0$, $x^* = 1 \in \operatorname{supp}(\mu^0_0) = [0, 1]$ uniquely maximizes $u(x) = 1 - \sqrt{1 - x}$, with $\eta_0(x) = \sqrt{1 - x}$ and
$$K_0(m) = \int_0^1 \frac{1}{\sqrt{1 - x}}\,dx = 2 < \infty.$$
Theorem 2 immediately excludes all $\delta \in (0, 1/4]$. Moreover, on $[0, 1)$ the function $F(x) := -\delta\sqrt{1 - x} - \frac{(\delta^2 + 2\delta\sqrt{1 - x})^{3/2}}{3\delta}$ is continuous on $[0, 1]$ and differentiable on $[0, 1)$ with $F'(x) = \frac{\delta + \sqrt{\delta^2 + 2\delta\sqrt{1 - x}}}{2\sqrt{1 - x}}$, so by Monotone Convergence on $[0, 1 - \varepsilon]$ as $\varepsilon \downarrow 0$ (equivalently substituting $s = \sqrt{1 - x}$),
$$\int_0^1 \frac{\delta + \sqrt{\delta^2 + 2\delta\sqrt{1 - x}}}{2\sqrt{1 - x}}\,dx = F(1) - F(0) = \delta + \frac{(\delta^2 + 2\delta)^{3/2} - \delta^3}{3\delta} = I(\delta).$$
Thus Theorem 2 yields $1 \le I(\delta)$, excluding every $\delta \in (0, \delta_*)$. $\square$

**Corollary 2 (Heterogeneous $\mu^0_y$ and non-monotone $m$-coupled utility).**
*Let $M = 1$, define $\mu^0_y(E) := \int_E (2 + y)(1 - x)^{1 + y}\,dx$ for $y \in I$, and define*
$$U(x, y, m) := \frac{1}{8} + \frac{1}{2}x - \frac{1}{16}x\int_{[0, 1]} z\,m_0(dz) + \frac{1}{8}y$$
*for $x \in \Omega$, $y \in I$, and any family $m$ of finite signed Borel measures with $\|m\|_{\mathrm{fam}} \le 2$. Then $(\mu^0, U, M)$ is admissible (with nonconstant TV-Lipschitz $\mu^0_y$ and strictly anti-monotone $m_0$-coupling), and no solution exists for any $\delta \in (0, \frac{7}{16}\delta_*)$ (in particular for all $\delta \in (0, 7/64]$).*

*Proof.*
1. *Admissibility of $\mu^0$:* For each $y \in [0, 1]$, $\int_0^1 (2 + y)(1 - x)^{1 + y}\,dx = [-(1 - x)^{2 + y}]_0^1 = 1$. Setting $g(t, y) := (2 + y)t^{1 + y}$ for $t \in (0, 1]$, $y \in [0, 1]$, we have $\left|\frac{\partial g}{\partial y}(t, y)\right| = t^{1 + y}|1 + (2 + y)\ln t| \le t(1 - 3\ln t)$ since $t \in (0, 1]$ and $y \in [0, 1]$. By the fundamental theorem of calculus and Fubini–Tonelli, for all $y, y' \in [0, 1]$,
   $$\|\mu^0_y - \mu^0_{y'}\|_{\mathrm{TV}} = \int_0^1 |g(t, y) - g(t, y')|\,dt \le |y - y'|\int_0^1 t(1 - 3\ln t)\,dt = \frac{5}{4}|y - y'|,$$
   because $\int_0^1 t\,dt = 1/2$ and $\int_0^1 (-t\ln t)\,dt = 1/4$. Thus $\mu^0$ is TV-continuous (indeed TV-Lipschitz).
2. *Admissibility of $U$ on $\|m\|_{\mathrm{fam}} \le 2$:* Since $z \mapsto z$ is Borel measurable with $|z| \le 1$ on $[0, 1]$, every family $m$ with $\|m\|_{\mathrm{fam}} \le 2$ satisfies $\left|\int_{[0, 1]} z\,m_0(dz)\right| \le \|m_0\|_{\mathrm{TV}} \le 2$. Setting $c(m) := \frac{1}{2} - \frac{1}{16}\int_{[0, 1]} z\,m_0(dz)$, we have $c(m) \in [3/8, 5/8]$ on the entire signed-measure domain $\|m\|_{\mathrm{fam}} \le 2$, so
   $$\frac{1}{8} \le U(x, y, m) = \frac{1}{8} + c(m)x + \frac{1}{8}y \le \frac{1}{8} + \frac{5}{8} + \frac{1}{8} = \frac{7}{8} \le 1 = M.$$
   Because $c(m)$ does not depend on $(x, y)$ (note carefully that evaluating at the fixed type $m_0$ avoids requiring continuity of $y \mapsto m_y$ on the full signed-measure ball $\|m\|_{\mathrm{fam}} \le 2$), we have
   $$|U(x, y, m) - U(x', y', m)| \le \frac{5}{8}|x - x'| + \frac{1}{8}|y - y'| \le \frac{3}{4}\max(|x - x'|, |y - y'|) \le d((x, y), (x', y'))$$
   uniformly over all $m$ with $\|m\|_{\mathrm{fam}} \le 2$ for $\ell_1$, $\ell_2$, and $\ell_\infty$ metrics, giving common modulus $\omega(r) = r$. Finally, for all $m, m'$ with family norm at most $2$,
   $$|U(x, y, m) - U(x, y, m')| = \frac{x}{16}\left|\int_{[0, 1]} z\,(m_0 - m'_0)(dz)\right| \le \frac{1}{16}\|m_0 - m'_0\|_{\mathrm{TV}} \le \frac{1}{16}\|m - m'\|_{\mathrm{fam}}.$$
3. *Nonexistence for small $\delta$:* For any probability profile $m$, $\int_{[0, 1]} z\,m_0(dz) \in [0, 1]$, so $c(m) \in [7/16, 1/2]$. At $y = 0$, $\mu^0_0(dx) = 2(1 - x)\,dx$, $x^* = 1 \in \operatorname{supp}(\mu^0_0)$ uniquely maximizes $x \mapsto U(x, 0, m) = \frac{1}{8} + c(m)x$, and $\eta_0(x) = c(m)(1 - x) \ge \frac{7}{16}(1 - x)$. Thus $K_0(m) = \frac{2}{c(m)} \le \frac{32}{7}$, and by Theorem 2 (using that $\eta \mapsto \frac{\delta + \sqrt{\delta^2 + 2\delta\eta}}{2\eta}$ is decreasing in $\eta > 0$),
   $$1 \le \int_0^1 \frac{\delta + \sqrt{\delta^2 + 2\delta\cdot\frac{7}{16}(1 - x)}}{2\cdot\frac{7}{16}(1 - x)}\cdot 2(1 - x)\,dx = \int_0^1 \left(\tilde{\delta} + \sqrt{\tilde{\delta}^2 + 2\tilde{\delta}t}\right)dt = I(\tilde{\delta}), \qquad \tilde{\delta} := \frac{16}{7}\delta.$$
   For every $\delta \in (0, \frac{7}{16}\delta_*)$, we have $\tilde{\delta} < \delta_*$, hence $I(\tilde{\delta}) < 1$, contradiction. (In particular, for $\delta \in (0, 7/64]$, $\tilde{\delta} \le 1/4$ and $I(\tilde{\delta}) \le 19/24 < 1$.) $\square$

## Adversarial checks

### 1. Audit of specification details and potential loopholes

- **Allowing the denominator to vanish at $x = 1$:** The spec requires $\delta - \Phi(x, y) + A_y > 0$ only $\mu^0_y$-almost everywhere, not everywhere. In Step 2 of Theorem 2 we deduce only $D(x^*) \ge 0$ (not $D(x^*) > 0$). Even if $D(1) = 0$, we still have $D(x) \ge \Delta(x) > 0$ on $[0, 1)$, and $\{1\}$ has $\mu^0_0$-measure $0$, so Step 4 holds without assuming $D(1) > 0$.
- **Role of $A_y = \int \Phi\,dm_y$ and the range bound $\Phi \le M$:** Neither Step 1–4 of Theorem 2 nor Theorem 1 uses the formula $A_y = \int \Phi\,dm_y$ (only that $A_y \in \mathbb{R}$) or the upper codomain bound $\Phi \le M$: Step 1 derives $\max \Phi(\cdot, y) = \bar{u}_y$ purely from (B) and continuity of $\Phi$. Thus no rescaling of $M$ (e.g., taking $M = 100$ for $U = x$) can rescue existence.
- **TV norm and product metric conventions:** The spec defines $\|\nu\|_{\mathrm{TV}} = \sup_{|f| \le 1} |\int f\,d\nu|$, which equals $\int |h|\,dx$ for a signed measure with Lebesgue density $h$ (no factor of $1/2$). Both Theorem 1 and Corollary 1 use constant $\mu^0_y$ and $m$-independent $U$, so they are invariant under every norm convention; Corollary 2 uses the exact spec definition directly ($|z| \le 1 \implies |\int z\,(m_0 - m'_0)(dz)| \le \|m_0 - m'_0\|_{\mathrm{TV}}$ and $\|\mu^0_y - \mu^0_{y'}\|_{\mathrm{TV}} = \int_0^1 |g(t, y) - g(t, y')|\,dt$). All moduli of continuity $\omega$ hold simultaneously for the $\ell_1$, $\ell_2$, and $\ell_\infty$ metrics on $[0, 1]^2$.
- **Signed-measure domain $\|m\|_{\mathrm{fam}} \le 2$:** A subtle trap when building coupled counterexamples is writing $\int z\,m_y(dz)$: on arbitrary families $m$ of signed measures with $\|m\|_{\mathrm{fam}} \le 2$ (which need not vary continuously with $y$), $y \mapsto \int z\,m_y(dz)$ would not have a common modulus of continuity in $(x, y)$. Corollary 2 avoids this trap completely by coupling through $m_0$, and verifies $0 \le U \le 1$ on the entire signed-measure ball $\|m\|_{\mathrm{fam}} \le 2$ (where $\int z\,m_0(dz) \in [-2, 2]$), not merely on probability measures.
- **Why $x^* \in \operatorname{supp}(\mu^0_y)$ is indispensable in Theorem 2:** If $\mu^0_y = \delta_0$ (point mass at $0$) and $U(x, y, m) = x$, then $K_0 = \int (1 - x)^{-1}\delta_0(dx) = 1 < \infty$, yet $m_y = \delta_0$ and $\Phi(x, y) = x$ (with $A_y = 0$, $\delta - \Phi(0, y) + A_y = \delta > 0$) is a valid literal-density solution for **every** $\delta > 0$. This does not contradict Theorem 2 because the maximizer $x^* = 1$ does not lie in $\operatorname{supp}(\delta_0) = \{0\}$; in that case Step 2 only constrains $D(0) \ge 0$, not $D(1) \ge 0$.

### 2. Non-vacuity and genuine phase transition (existence for $\delta > 1/2$)

To confirm that Counterexample A is not pathologically unsolvable at all $\delta$, we prove that it **does** admit a literal-density solution for every $\delta > 1/2$.

**Proposition 1 (Existence at large discounts in Counterexample A).** *For the primitives of Theorem 1 ($M = 1$, $\mu^0_y(dx) = 2(1 - x)\,dx$, $U(x, y, m) = x$), a literal-density solution $(m, \Phi)$ exists for every $\delta > 1/2$.*

*Proof.* Fix $\delta > 1/2$ and consider the subset of $(C([0, 1]), \|\cdot\|_\infty)$:
$$\mathcal{K} := \left\{\Delta \in C([0, 1]) : 0 \le \Delta(t) \le t \;\forall t \in [0, 1], \text{ and } 0 \le \Delta(t_2) - \Delta(t_1) \le t_2 - t_1 \;\forall 0 \le t_1 \le t_2 \le 1\right\}.$$
Then $\mathcal{K}$ is nonempty ($\mathrm{id} \in \mathcal{K}$), convex, closed, uniformly bounded by $1$, and $1$-Lipschitz, hence compact in $C([0, 1])$ by Arzelà–Ascoli.

For each $\Delta \in \mathcal{K}$ and $\epsilon > 0$, define $H_\Delta(\epsilon) := \int_0^1 \frac{\delta}{\epsilon + \Delta(t)}\,2t\,dt$. Then $H_\Delta$ is continuous and strictly decreasing on $(0, \infty)$. Since $0 \le \Delta(t) \le t$, we have
$$H_\Delta(\epsilon) \ge H_{\mathrm{id}}(\epsilon) := \int_0^1 \frac{\delta}{\epsilon + t}\,2t\,dt \quad (\forall \epsilon > 0), \qquad H_\Delta(\delta) = \int_0^1 \frac{\delta}{\delta + \Delta(t)}\,2t\,dt \le \int_0^1 2t\,dt = 1.$$
By Monotone Convergence, $\lim_{\epsilon \downarrow 0} H_{\mathrm{id}}(\epsilon) = \int_0^1 2\delta\,dt = 2\delta > 1$, while $\lim_{\epsilon \to \infty} H_{\mathrm{id}}(\epsilon) = 0$; hence there exists a unique $\epsilon_0 = \epsilon_0(\delta) > 0$ with $H_{\mathrm{id}}(\epsilon_0) = 1$. For every $\Delta \in \mathcal{K}$, $H_\Delta(\epsilon_0) \ge 1 \ge H_\Delta(\delta)$, so there is a unique $\epsilon(\Delta) \in [\epsilon_0, \delta]$ solving $H_\Delta(\epsilon(\Delta)) = 1$. If $\Delta_n \to \Delta$ in $\|\cdot\|_\infty$, then along any convergent subsequence $\epsilon(\Delta_{n_k}) \to \epsilon^* \in [\epsilon_0, \delta]$, uniform convergence of the integrands (as $\epsilon(\Delta_{n_k}) + \Delta_{n_k} \ge \epsilon_0 > 0$) gives $H_\Delta(\epsilon^*) = 1$, hence $\epsilon^* = \epsilon(\Delta)$; by compactness of $[\epsilon_0, \delta]$, $\epsilon(\Delta_n) \to \epsilon(\Delta)$.

Define the probability measure $\nu_\Delta(dt) := \frac{\delta}{\epsilon(\Delta) + \Delta(t)}\,2t\,dt$ on $[0, 1]$ and the function
$$g_\Delta(D) := D + \frac{1}{2\delta}\int_0^1 [D - \Delta(s)]_+^2\,\nu_\Delta(ds) \qquad (D \in [0, 1]).$$
Then $g_\Delta(0) = 0$, $g_\Delta(1) \ge 1$, and for $0 \le D_1 \le D_2 \le 1$, $g_\Delta(D_2) - g_\Delta(D_1) \ge D_2 - D_1$. Thus $g_\Delta$ has a continuous inverse $T(\Delta) := g_\Delta^{-1}|_{[0, 1]}$ satisfying $0 \le T(\Delta)(t) \le t$ and $0 \le T(\Delta)(t_2) - T(\Delta)(t_1) \le t_2 - t_1$, so $T(\mathcal{K}) \subseteq \mathcal{K}$. If $\Delta_n \to \Delta$ in $\|\cdot\|_\infty$, the densities of $\nu_{\Delta_n}$ converge uniformly to that of $\nu_\Delta$ (as $\epsilon(\Delta_n) + \Delta_n \ge \epsilon_0 > 0$), and $|[D - \Delta_n(s)]_+^2 - [D - \Delta(s)]_+^2| \le 2\|\Delta_n - \Delta\|_\infty$, so $\|g_{\Delta_n} - g_\Delta\|_\infty \to 0$. For any $t \in [0, 1]$, setting $D_n = T(\Delta_n)(t)$ and $D = T(\Delta)(t)$,
$$|D_n - D| \le |g_\Delta(D_n) - g_\Delta(D)| = |g_\Delta(D_n) - g_{\Delta_n}(D_n)| \le \|g_\Delta - g_{\Delta_n}\|_\infty \to 0,$$
proving continuity of $T : \mathcal{K} \to \mathcal{K}$. By Schauder's fixed-point theorem, there exists $\Delta^* \in \mathcal{K}$ with $T(\Delta^*) = \Delta^*$.

Set $\Phi(x, y) := 1 - \Delta^*(1 - x) \in [0, 1]$ and $m_y(E) := \int_E \frac{\delta}{\epsilon(\Delta^*) + \Delta^*(1 - x)}\,2(1 - x)\,dx$ (constant in $y$, hence TV-continuous, with $m_y([0, 1]) = H_{\Delta^*}(\epsilon(\Delta^*)) = 1$). Then $A_y = \int_0^1 (1 - \Delta^*(1 - x))\,m_y(dx)$ satisfies
$$\epsilon(\Delta^*) + 1 - A_y = \int_0^1 \left(\epsilon(\Delta^*) + \Delta^*(1 - x)\right) m_y(dx) = \int_0^1 \delta \cdot 2(1 - x)\,dx = \delta,$$
so $\epsilon(\Delta^*) + \Delta^*(1 - x) = \delta - \Phi(x, y) + A_y \ge \epsilon_0 > 0$ everywhere on $[0, 1]$, verifying (D). Finally, substituting $t = 1 - x$ and $s = 1 - z$ into $g_{\Delta^*}(\Delta^*(t)) = t$ gives
$$1 - \Phi(x, y) + \frac{1}{2\delta}\int_0^1 [\Phi(z, y) - \Phi(x, y)]_+^2\,m_y(dz) = 1 - x,$$
verifying (B). $\square$

### 3. Sharpness of the integrability criterion and contrast regimes

In uncoupled problems ($U(x, y, m) = u(x)$ with $x^* \in \operatorname{supp}(\mu^0_y)$), the condition $K = \int \eta^{-1}\,d\mu^0 = +\infty$ is the exact boundary against condensation: since (B) always implies $\Delta(x) \le \eta(x)$, we have $\int \frac{\delta}{\Delta}\,d\mu^0 \ge \delta K = +\infty$ whenever $K = +\infty$, so no condensation obstruction occurs at any $\delta > 0$. In particular:
- If $\mu^0_y$ has a Lebesgue density bounded below by $c > 0$ near $x^*$ **and** $U(\cdot, y, m)$ is $L$-Lipschitz in $x$, then $\eta(x) \le L|x - x^*|$ and $K \ge \int \frac{c}{L|x - x^*|}\,dx = +\infty$; thus the condensation mechanism requires either vanishing initial mass near $x^*$ (as in Theorem 1 and Corollary 2) or a non-Lipschitz utility cusp at $x^*$ (as in Corollary 1).
- In the contrast benchmark $\mu^0_y = \mathrm{Unif}[0, 1]$ and $U(x, y, m) = x$ ($K = +\infty$), literal-density solutions exist at small $\delta$, with $\epsilon(\delta)$ shrinking exponentially ($\sim e^{-1/\delta}$).

### 4. Computational verification

All analytical bounds, identities, and fixed-point phase transitions were checked independently in `verify.py` (pure Python stdlib, `PYTHONDONTWRITEBYTECODE=1`, exit code `0`):
- **Exact rational arithmetic (`fractions.Fraction`):** verified $I(1/4) = 19/24 < 1$, the cubic identity $\delta(\delta + 2)^3 - (\delta^2 - 3\delta + 3)^2 = 12\delta^3 - 3\delta^2 + 26\delta - 9$, $P(1/4) = -5/2 < 0$, $P(1/3) = -2/9 < 0$, $P(1/2) = 19/4 > 0$, positivity of $P'(\delta) = 36(\delta - 1/12)^2 + 103/4$, and all rational domain/threshold bounds for Corollary 2 ($U \in [1/8, 7/8]$, $c(m) \in [7/16, 1/2]$, $K_0(m) \le 32/7$, nonexistence for $\delta \le 7/64$).
- **Quadrature and modulus checks:** verified $I(\delta)$ against composite Simpson quadrature to $< 10^{-10}$, verified Corollary 1's direct improper integral in $x$ against $I(\delta)$ on dyadic panels to $< 10^{-12}$, verified the Hölder-$1/2$ modulus on a $201 \times 201$ grid, and verified Corollary 2's exact TV distance formula $2(t_*^{2 + y_1} - t_*^{2 + y_2}) \le \frac{5}{4}|y_1 - y_2|$ against numerical quadrature to $< 10^{-11}$ (observed max Lipschitz ratio $0.358942 \le 1.25$).
- **Fixed-point phase transition & condensate verification:** solved discretized Counterexample A ($N = 800$ exact-measure cells) across $\delta \in [0.05, 2.0]$ with Bellman residuals $< 10^{-11}$ and $A$-consistency errors $< 10^{-12}$. Confirmed condensation (singular atom $c(\delta) > 0$ at $x = 1$, $A = 1 - \delta$, density mass strictly $< I(\delta) < 1$ for $\delta < \delta_*$) below the numerical critical threshold $\delta_c \approx 0.459129$, and literal-density solutions ($\epsilon(\delta) > 0$) above $\delta_c$ (matching $\delta_* \approx 0.341249 < \delta_c \approx 0.459129 < 0.5$). Also verified coupled Counterexample C at $y = 0$ (condensed at $\delta \in \{0.05, 7/64\}$, literal density at $\delta = 1.0$) and the contrast benchmark $\mu^0 = \mathrm{Unif}[0, 1], U = x$ (literal density at $\delta \in \{0.5, 0.2, 0.1\}$).

## Lean plan

Formalizing the disproof of FE-261 in Lean 4 with Mathlib requires **only Theorem 1** (Counterexample A) and avoids all fixed-point theory, functional analysis, and singular-measure decompositions. The entire formalization fits in ~200 lines of elementary real analysis and measure theory:

1. **Definitions (`FE261/Spec.lean`):**
   - `abbrev Ω := Set.Icc (0 : ℝ) 1` and `abbrev I := Set.Icc (0 : ℝ) 1`.
   - Define the total variation norm on `MeasureTheory.SignedMeasure Ω` directly via `sSup { |∫ x, f x ∂ν| | Measurable f ∧ ∀ x, |f x| ≤ 1 }` (or prove equivalence with `ν.totalVariation Set.univ`), and the supremum family norm over `I`.
   - Define structures `Profile`, `AdmissiblePrimitives`, and `IsSolution (P : AdmissiblePrimitives) (δ : ℝ) (m : Profile) (Φ : Ω × I → ℝ)` encoding exact continuity of `Φ`, range `[0, P.M]`, `A y := ∫ z, Φ (z, y) ∂(m y)`, `∀ᵐ x ∂(P.μ0 y), 0 < δ - Φ (x, y) + A y`, integrability and `withDensity` equality for (D), and pointwise equality for (B).
   - State `def FE261Statement : Prop := ∀ P : AdmissiblePrimitives, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∃ m Φ, IsSolution P δ m Φ`.

2. **Counterexample primitives (`FE261/Counterexample.lean`):**
   - Construct `μ0_A : I → Measure Ω` by restricting Lebesgue measure on `[0, 1]` and weighting by `ENNReal.ofReal (2 * (1 - (x : ℝ)))`.
   - Prove `IsProbabilityMeasure (μ0_A y)` using `intervalIntegral.integral_eq_sub_of_hasDerivAt` with antiderivative `-(1 - x)^2`.
   - Prove TV-continuity trivially (`continuous_const`), and define `U_A (x : Ω) (_ : I) (_ : _) := (x : ℝ)` with `M_A := 1`, modulus `ω r := r`, and family-norm Lipschitz constant `L := 0`.

3. **Four-lemma disproof chain (`FE261/Disproof.lean`):** Fix `δ ∈ (0, 1/4]` and assume `(m, Φ)` satisfies `IsSolution P_A δ m Φ`; specialize to `y = ⟨0, ...⟩`, `φ x := Φ (x, 0)`, `ν := m 0`, `A := A_0`.
   - `lemma phi_max_eq_one : (∀ x, φ x ≤ 1) ∧ φ 1 = 1`: apply `isCompact_Icc.exists_isMaxOn` to `φ`, evaluate (B) at the maximizer `x*` to get `φ x* = x* ≤ 1`, and evaluate (B) at `1` to get `1 ≤ φ 1`.
   - `lemma denom_at_one_nonneg : 0 ≤ δ - φ 1 + A`: by contradiction; if `δ - φ 1 + A < 0`, `ContinuousAt.eventually_lt` yields `η ∈ (0, 1)` with denominator `< 0` on `Icc (1 - η) 1`, while `μ0_A 0 (Icc (1 - η) 1) = ENNReal.ofReal (η^2) > 0`, contradicting `ae` strict positivity.
   - `lemma delta_pointwise_bound (hx : x < 1) : δ / (δ - φ x + A) * (2 * (1 - x)) ≤ 2 * δ + Real.sqrt (2 * δ) * Real.sqrt (1 - x)`: set `Δ x := 1 - φ x ≥ 0`, bound `∫ z, max (Δ x - Δ z) 0 ^ 2 ∂ν ≤ Δ x ^ 2` via `MeasureTheory.integral_mono` and `measure_univ = 1`, complete the square with `nlinarith` and `Real.sqrt_le_sqrt`, rationalize `δ / Δ x`, and apply the elementary inequality `Real.sqrt (δ^2 + 2*δ*(1 - x)) ≤ δ + Real.sqrt (2*δ*(1 - x))` (avoids needing the antiderivative of `√(δ^2 + 2δt)`!).
   - `lemma no_solution_le_quarter (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/4) : ¬ ∃ m Φ, IsSolution P_A δ m Φ`: apply `MeasureTheory.integral_mono` on `Ico 0 1` (using `μ0_A 0 {1} = 0`), evaluate `∫ t in (0:ℝ)..1, (2 * δ + √(2 * δ) * √t) = 2 * δ + (2 * √2 / 3) * √δ` via `intervalIntegral.integral_rpow`, and deduce contradiction with `1 ≤ 2 * (1/4) + (2 * √2 / 3) * (1/2) = 1/2 + √2 / 3 < 1` via `nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]`. (Optionally, substitute the exact antiderivative `F(t) = δ*t + (δ^2 + 2*δ*t)^(3/2)/(3*δ)` to certify `I(1/4) = 19/24 < 1` purely by `norm_num`.)

4. **Final theorem:**
   - `theorem fe261_false : ¬ FE261Statement`: given any `δ0 > 0`, instantiate `δ := min (δ0 / 2) (1 / 4)`, verify `0 < δ`, `δ < δ0`, `δ ≤ 1 / 4`, and apply `no_solution_le_quarter`.
