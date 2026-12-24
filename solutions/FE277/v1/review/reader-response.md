# FE277 · Reader Response

---

## 1. System laws, parameters, forward invariance, and exclusion of $(k, k)$

### Parameters and differential-inclusion laws
Fix $s > 0$, $r > 0$, and $k \in (0, 1)$, and define
$$\alpha := \frac{r}{s} > 0, \qquad x_- := \frac{\alpha k}{1 + \alpha}, \qquad x_+ := \frac{1 + \alpha k}{1 + \alpha}.$$
These satisfy $0 < x_- < k < x_+ < 1$, with $(1 + \alpha)x_- = \alpha k$, $(1 + \alpha)x_+ = 1 + \alpha k$, $k - x_- = \frac{k}{1 + \alpha}$, $x_+ - k = \frac{1 - k}{1 + \alpha}$, and $x_+ - x_- = \frac{1}{1 + \alpha}$.

An **admissible trajectory** is a pair $(x, y) : [0, \infty) \to \mathbb{R}^2$ that is locally absolutely continuous on every bounded interval $[0, T]$, starts in $[0, 1] \times \mathbb{R} \setminus \{(k, k)\}$, and satisfies Lebesgue-almost everywhere (with **no fixed tie-breaking selection** on $x = y$):
$$y'(t) = \alpha\bigl(x(t) - k\bigr),$$
$$x'(t) = 1 - x(t) \;\; (x > y), \qquad x'(t) \in \bigl[-x(t),\, 1 - x(t)\bigr] \;\; (x = y), \qquad x'(t) = -x(t) \;\; (x < y).$$

### Forward invariance of $x(t) \in [0, 1]$ (and non-invariance of $y(t) \in [0, 1]$)
Because $-x \le 1 - x$ everywhere, all three branches of the best-response inclusion satisfy
$$-x(t) \le x'(t) \le 1 - x(t) \qquad \text{for a.e. } t \ge 0.$$
Since $x$ is locally absolutely continuous, applying integrating factors gives, for a.e. $t \ge 0$:
$$\frac{d}{dt}\bigl(e^t x(t)\bigr) = e^t\bigl(x'(t) + x(t)\bigr) \ge 0, \qquad \frac{d}{dt}\bigl(e^t(1 - x(t))\bigr) = e^t\bigl(1 - x(t) - x'(t)\bigr) \ge 0.$$
Integrating from $0$ to $t$ yields $e^t x(t) \ge x(0) \ge 0$ and $e^t(1 - x(t)) \ge 1 - x(0) \ge 0$, hence $0 \le x(t) \le 1$ for all $t \ge 0$.

By contrast, $y(t)$ is not restricted to $[0, 1]$: initial values $y(0) \in \mathbb{R}$ are unrestricted, and even trajectories starting inside $[0, 1]^2$—indeed, the unique limit cycle $\Gamma$ itself—can leave $[0, 1]$ in $y$. Because $y' = \alpha(x - k)$, $y$ continues rising past $x$ while $x > k$ (on the lower leg from $(b^*, b^*)$ down to $x = k$) and continues falling below $x$ while $x < k$ (on the upper leg from $(a^*, a^*)$ up to $x = k$); for example, at $\alpha = 1, k = 1/2$, $\Gamma$ attains $y_{\min} \approx -0.1217 < 0$ and $y_{\max} \approx 1.1217 > 1$.

### Necessity of excluding $(k, k)$
Because $k \in (0, 1)$, we have $-k < 0 < 1 - k$, so $0 \in [-k, 1 - k]$. Consequently, the constant path $(x(t), y(t)) \equiv (k, k)$ is locally absolutely continuous and satisfies both $y' = 0 = \alpha(k - k)$ and $x' = 0 \in [-k, 1 - k]$ everywhere. Its $\omega$-limit set is the singleton $\{(k, k)\}$, which differs from the nonconstant cycle $\Gamma$. Therefore $(k, k)$ must be excluded from the global-convergence claim.

---

## 2. Repelling sliding segment $[x_-, x_+]$ and global diagonal escape

### Why $[x_-, x_+]$ is a repelling Filippov sliding segment with non-unique trajectories
Let $z(t) := x(t) - y(t)$. Subtracting $y' = \alpha(x - k)$ from the two off-diagonal branches gives
$$z'_+ = (1 - x) - \alpha(x - k) = (1 + \alpha)(x_+ - x) \;\; (z > 0), \qquad z'_- = -x - \alpha(x - k) = (1 + \alpha)(x_- - x) \;\; (z < 0).$$
On $(x_-, x_+)$, we have $z'_+ > 0$ and $z'_- < 0$, so the smooth vector fields on **both** sides of the diagonal $x = y$ point strictly **away** from it: $[x_-, x_+]$ is a repelling Filippov sliding segment. At the same time, sliding along $x = y$ requires $x' = y' = \alpha(x - k)$, which lies in the admissible set $[-x, 1 - x]$ precisely when $-x \le \alpha(x - k) \le 1 - x$, i.e., $x \in [x_-, x_+]$. Hence solutions starting at any $(x_0, x_0)$ with $x_0 \in (x_-, x_+) \setminus \{k\}$ are genuinely non-unique: they can slide along the diagonal obeying $x(t) - k = (x_0 - k)e^{\alpha t}$ for an arbitrary finite duration (while remaining inside $[x_-, x_+]$) and then exit into **either** half-plane ($z > 0$ or $z < 0$).

### Global contradiction proof of diagonal escape (Lemma 3)
**Claim.** Every admissible trajectory starting in $[0, 1] \times \mathbb{R} \setminus \{(k, k)\}$ reaches some time $t_1 \ge 0$ with $z(t_1) \neq 0$.

**Proof.** Suppose for contradiction that $z(t) = 0$ for **all** $t \ge 0$. Then $x(t) = y(t)$ for every $t \ge 0$, so their derivatives agree Lebesgue-a.e.:
$$x'(t) = y'(t) = \alpha\bigl(x(t) - k\bigr) \qquad \text{a.e. on } [0, \infty).$$
Note that this uses only $x \equiv y$ and the $y'$ law—no tie-breaking selection for $x'$ on $x = y$ is assumed. Applying the integrating factor $e^{-\alpha t}$ to the locally AC function $x(t) - k$ gives
$$\frac{d}{dt}\bigl(e^{-\alpha t}(x(t) - k)\bigr) = e^{-\alpha t}\bigl(x'(t) - \alpha(x(t) - k)\bigr) = 0 \qquad \text{a.e.}$$
Hence $e^{-\alpha t}(x(t) - k)$ is constant, yielding
$$x(t) - k = \bigl(x(0) - k\bigr)e^{\alpha t} \qquad \text{for all } t \ge 0.$$
Because $(x(0), y(0)) \neq (k, k)$ and $z(0) = 0$ (so $x(0) = y(0)$), we must have $x(0) \neq k$. Since $\alpha > 0$, $|x(t) - k| \to \infty$ as $t \to \infty$, contradicting forward invariance $x(t) \in [0, 1]$. Thus there exists $t_1 \ge 0$ with $z(t_1) \neq 0$. $\square$

### Why negating $z \equiv 0$ globally rules out all three pathologies without selection assumptions
- **No eternal sliding:** Staying on $x = y$ for all $t \ge 0$ is literally $z \equiv 0$, directly contradicted above.
- **No eternal chattering (even on a positive-measure Cantor set):** Because the proof negates $z \equiv 0$ globally rather than attempting to define a "first exit time" or apply a selection rule on $x = y$, it immediately produces at least one off-diagonal instant $t_1 \ge 0$ with $z(t_1) \neq 0$. By Lemma 4 (Question 3), *any* single off-diagonal instant drives the trajectory to hit the diagonal strictly outside $[x_-, x_+]$ and traps it forever in strictly alternating transversal crossings outside $[x_-, x_+]$, ruling out persistent chattering or lingering on any subset of $x = y$.
- **Never reaching $(k, k)$ from outside:** Suppose a trajectory starting outside $(k, k)$ reached $(k, k)$ at some time $\tau > 0$. If $z \equiv 0$ on $[0, \tau]$, then either directly $x(\tau) - k = (x(0) - k)e^{\alpha \tau} \neq 0$ (contradiction), or concatenating the constant solution $(k, k)$ for $t \ge \tau$ would yield an admissible trajectory starting outside $(k, k)$ with $z \equiv 0$ globally, contradicting Lemma 3. If instead $z(t_1) \neq 0$ for some $t_1 \in [0, \tau)$, Lemma 4 forces all subsequent diagonal crossings to occur strictly outside $[x_-, x_+]$, so the trajectory can never visit $(k, k) \in (x_-, x_+)$ after $t_1$.

---

## 3. First integrals $H_\pm$, Poincaré map $P = G \circ F$, finite-time return, and forced transversal crossings

### First integrals $H_\pm$ and diagonal restrictions $g_\pm$
Define
$$H_+(x, y) := y + \alpha x + \alpha(1 - k)\ln(1 - x) \quad \text{on } [0, 1) \times \mathbb{R},$$
$$H_-(x, y) := y + \alpha x - \alpha k\ln x \quad \text{on } (0, 1] \times \mathbb{R},$$
and their diagonal restrictions $g_\pm(x) := H_\pm(x, x)$:
$$g_+(x) = (1 + \alpha)x + \alpha(1 - k)\ln(1 - x) \;\; (x \in [0, 1)), \qquad g_-(x) = (1 + \alpha)x - \alpha k\ln x \;\; (x \in (0, 1]).$$
They satisfy the exact identities
$$g_+(x) - H_+(x, y) = x - y = z, \qquad H_-(x, y) - g_-(x) = y - x = -z.$$

### Monotonicity profiles and construction of $F$, $G$, and $P$
Direct differentiation gives
$$g_+'(x) = (1 + \alpha) - \frac{\alpha(1 - k)}{1 - x} = \frac{(1 + \alpha)(x_+ - x)}{1 - x} \;\; (x \in [0, 1)),$$
$$g_-'(x) = (1 + \alpha) - \frac{\alpha k}{x} = \frac{(1 + \alpha)(x - x_-)}{x} \;\; (x \in (0, 1]).$$
Hence:
- $g_+$ is **strictly increasing** on $[0, x_+]$ and **strictly decreasing** on $[x_+, 1)$ with $\lim_{x \to 1^-} g_+(x) = -\infty$.
- $g_-$ is **strictly decreasing** on $(0, x_-]$ from $\lim_{x \to 0^+} g_-(x) = +\infty$ and **strictly increasing** on $[x_-, 1]$.

Because $0 < x_- < x_+ < 1$:
- For each $a \in [0, x_-]$, $g_+(a) < g_+(x_+)$, so continuity and strict monotonicity of $g_+$ on $[x_+, 1)$ (down to $-\infty$) yield a unique $F(a) \in (x_+, 1)$ with $g_+(F(a)) = g_+(a)$. Since $g_+$ strictly increases on $[0, x_-]$ and strictly decreases on $(x_+, 1)$, $F : [0, x_-] \to (x_+, 1)$ is **continuous and strictly decreasing**.
- Symmetrically, for each $b \in [x_+, 1]$, $g_-(b) > g_-(x_-)$, so continuity and strict monotonicity of $g_-$ on $(0, x_-]$ (from $+\infty$) yield a unique $G(b) \in (0, x_-)$ with $g_-(G(b)) = g_-(b)$. Since $g_-$ strictly increases on $[x_+, 1]$ and strictly decreases on $(0, x_-)$, $G : [x_+, 1] \to (0, x_-)$ is **continuous and strictly decreasing**.

Therefore the Poincaré return map $P := G \circ F : [0, x_-] \to (0, x_-)$ is well-defined, **continuous**, and **strictly increasing** (as the composition of two continuous, strictly decreasing functions), and since its range lies in $(0, x_-)$, it satisfies $P(0) > 0$ and $P(x_-) < x_-$.

### Finite-time return outside $[x_-, x_+]$ (including boundary starts)
Suppose $z(t_1) \neq 0$, and define $t_* := \inf\{t > t_1 : z(t) = 0\}$.

- **Upper leg ($z(t_1) > 0$):** On $[t_1, t_*)$, $x' = 1 - x$ and $y' = \alpha(x - k)$ a.e., integrating explicitly to
  $$1 - x(t) = \bigl(1 - x(t_1)\bigr)e^{-(t - t_1)}, \qquad y(t) = y(t_1) + \alpha(1 - k)(t - t_1) - \alpha\bigl(1 - x(t_1)\bigr)\bigl(1 - e^{-(t - t_1)}\bigr).$$
  Because $\alpha(1 - k) > 0$, linear upward drift in $y$ against $x(t) \le 1$ forces $y(t) > x(t)$ for large $t$, so $t_* < \infty$ with $z(t_*) = 0$.
  - *Boundary start $x(t_1) = 1$:* Directly $x(t) \equiv 1$ on $[t_1, t_*]$, so $x(t_*) = 1 \in (x_+, 1]$ (avoiding singular $H_+$ at $x = 1$).
  - *Interior start $x(t_1) < 1$:* Then $x(t) < 1$ is strictly increasing on $[t_1, t_*]$ with $t - t_1 = \ln\frac{1 - x(t_1)}{1 - x(t)}$ and $(1 - x(t_1))(1 - e^{-(t - t_1)}) = x(t) - x(t_1)$. Substituting into $y(t)$ proves $H_+(x(t), y(t)) = H_+(x(t_1), y(t_1))$ *algebraically* (requiring no AC chain rule for $\ln$). At $t_*$,
    $$g_+(x(t_*)) = H_+(x(t_1), y(t_1)) = g_+(x(t_1)) - z(t_1) < g_+(x(t_1)).$$
    Since $x(t_*) > x(t_1)$ and $g_+$ strictly increases on $[0, x_+]$, we cannot have $x(t_*) \le x_+$; hence $x(t_*) \in (x_+, 1)$.
  In both cases, $x(t_*) \in (x_+, 1]$.

- **Lower leg ($z(t_1) < 0$):** Symmetrically, on $[t_1, t_*)$, $x' = -x$ a.e., giving
  $$x(t) = x(t_1)e^{-(t - t_1)}, \qquad y(t) = y(t_1) - \alpha k(t - t_1) + \alpha x(t_1)\bigl(1 - e^{-(t - t_1)}\bigr).$$
  Because $\alpha k > 0$, downward linear drift $-\alpha k(t - t_1)$ against $x(t) \ge 0$ forces $t_* < \infty$ with $z(t_*) = 0$.
  - *Boundary start $x(t_1) = 0$:* Directly $x(t) \equiv 0$ on $[t_1, t_*]$, so $x(t_*) = 0 \in [0, x_-)$ (avoiding singular $H_-$ at $x = 0$).
  - *Interior start $x(t_1) > 0$:* Then $x(t) > 0$ strictly decreases on $[t_1, t_*]$, $t - t_1 = \ln\frac{x(t_1)}{x(t)}$ algebraically conserves $H_-(x(t), y(t)) = H_-(x(t_1), y(t_1))$, and at $t_*$,
    $$g_-(x(t_*)) = H_-(x(t_1), y(t_1)) = g_-(x(t_1)) - z(t_1) > g_-(x(t_1)).$$
    Since $x(t_*) < x(t_1)$ and $g_-$ strictly increases on $[x_-, 1]$, we cannot have $x(t_*) \ge x_-$; hence $x(t_*) \in (0, x_-)$.
  In both cases, $x(t_*) \in [0, x_-)$.

### Forced transversal crossings under arbitrary tie-breaking
From $-x \le x' \le 1 - x$ a.e. and $y' = \alpha(x - k)$ a.e., Lemma 1 gives the tie-breaking-independent universal bounds
$$(1 + \alpha)\bigl(x_- - x(t)\bigr) \le z'(t) \le (1 + \alpha)\bigl(x_+ - x(t)\bigr) \qquad \text{for a.e. } t \ge 0.$$
- At any diagonal hit $(b, b)$ at time $s$ with $b \in (x_+, 1]$, continuity of $x$ gives $\delta > 0$ such that $x(t) \ge x_+ + \frac{b - x_+}{2}$ on $[s, s + \delta]$, forcing $z'(t) \le -(1 + \alpha)\frac{b - x_+}{2} < 0$ a.e. on $[s, s + \delta]$ regardless of tie-breaking. Integrating pushes $z(t) < 0$ on $(s, s + \delta]$. Since $b \in (x_+, 1] \subset (0, 1]$, $H_-$ is regular at $b$ (even if $b = 1$) and conserved to the next hit $(G(b), G(b))$ with $G(b) \in (0, x_-)$ in time $\ln\frac{b}{G(b)}$.
- Symmetrically, at any hit $(a, a)$ at time $t$ with $a \in [0, x_-)$, continuity of $x$ and the lower bound enforce $z'(u) \ge (1 + \alpha)\frac{x_- - a}{2} > 0$ a.e. on $[t, t + \delta]$ regardless of tie-breaking, pushing $z(u) > 0$ immediately. Since $a \in [0, x_-) \subset [0, 1)$, $H_+$ is regular at $a$ (even if $a = 0$) and conserved to the next hit $(F(a), F(a))$ with $F(a) \in (x_+, 1)$ in time $\ln\frac{1 - a}{1 - F(a)}$.

By induction, every trajectory with $z(t_1) \neq 0$ enters an infinite alternating sequence of transversal crossings $t_0 < s_0 < t_1 < s_1 < \cdots$ with $x(t_n) = y(t_n) = a_n = P^n(a_0)$ ($a_0 \in [0, x_-)$, $a_n \in (0, x_-)$ for $n \ge 1$) and $x(s_n) = y(s_n) = b_n = F(a_n) \in (x_+, 1)$, never revisiting $[x_-, x_+]$.

---

## 4. Scalar equation $\Psi_k(\Delta) = 1 + 1/\alpha$, uniqueness of $a^*$, and monotone convergence

### Existence of a fixed point
Because $P$ is continuous on $[0, x_-]$ with $P(0) - 0 > 0$ and $P(x_-) - x_- < 0$, the Intermediate Value Theorem yields at least one fixed point $a^* \in (0, x_-)$ with $P(a^*) = a^*$.

### Derivation of $\Psi_k(\Delta) = 1 + 1/\alpha$
Let $a \in (0, x_-)$ be any fixed point of $P$, and set $b := F(a) \in (x_+, 1)$. Then $G(b) = a$, so both $g_+(b) = g_+(a)$ and $g_-(b) = g_-(a)$ hold. Expanding the definitions of $g_+$ and $g_-$ gives:
$$(1 + \alpha)(b - a) = \alpha(1 - k)\ln\frac{1 - a}{1 - b}, \qquad (1 + \alpha)(b - a) = \alpha k\ln\frac{b}{a}.$$
Note $b - a > x_+ - x_- > 0$. Define
$$\Delta := \frac{1 + \alpha}{\alpha}(b - a) > 0, \qquad u_1 := \frac{\Delta}{2(1 - k)} > 0, \qquad u_2 := \frac{\Delta}{2k} > 0,$$
$$E_1 := e^{2u_1} = e^{\Delta / (1 - k)} > 1, \qquad E_2 := e^{2u_2} = e^{\Delta / k} > 1.$$
Dividing the two logarithmic identities by $\alpha(1 - k)$ and $\alpha k$ yields
$$\frac{1 - a}{1 - b} = E_1, \qquad \frac{b}{a} = E_2.$$
Substituting $b = E_2 a$ into $1 - a = E_1(1 - b)$ gives $(E_1 E_2 - 1)a = E_1 - 1$, solving uniquely to
$$a = \frac{E_1 - 1}{E_1 E_2 - 1}, \qquad b = \frac{E_2(E_1 - 1)}{E_1 E_2 - 1}, \qquad b - a = \frac{(E_1 - 1)(E_2 - 1)}{E_1 E_2 - 1}.$$
Now apply the exact rational identity
$$\frac{E_1 + 1}{E_1 - 1} + \frac{E_2 + 1}{E_2 - 1} = \frac{(E_1 + 1)(E_2 - 1) + (E_2 + 1)(E_1 - 1)}{(E_1 - 1)(E_2 - 1)} = \frac{2(E_1 E_2 - 1)}{(E_1 - 1)(E_2 - 1)}.$$
Substituting $b - a$ into $\frac{\Delta}{b - a} = \frac{1 + \alpha}{\alpha} = 1 + \frac{1}{\alpha}$ yields
$$1 + \frac{1}{\alpha} = \frac{\Delta}{b - a} = \frac{\Delta}{2}\left(\frac{E_1 + 1}{E_1 - 1} + \frac{E_2 + 1}{E_2 - 1}\right).$$
Using $\frac{\Delta}{2} = (1 - k)u_1$ in the first term, $\frac{\Delta}{2} = k u_2$ in the second, $E_i = e^{2u_i}$, and $h(u) := u\frac{e^{2u} + 1}{e^{2u} - 1} = u\coth u$, we obtain
$$\Psi_k(\Delta) := (1 - k)\,h\!\left(\frac{\Delta}{2(1 - k)}\right) + k\,h\!\left(\frac{\Delta}{2k}\right) = 1 + \frac{1}{\alpha}.$$

### Strict monotonicity of $\Psi_k$ and uniqueness of $a^*$
Differentiating $h(u)$ for $u > 0$:
$$h'(u) = \frac{e^{2u} + 1}{e^{2u} - 1} + u\,\frac{2e^{2u}(e^{2u} - 1) - (e^{2u} + 1)2e^{2u}}{(e^{2u} - 1)^2} = \frac{(e^{4u} - 1) - 4u e^{2u}}{(e^{2u} - 1)^2} = \frac{e^{2u}\,q(2u)}{(e^{2u} - 1)^2},$$
where $q(w) := e^w - e^{-w} - 2w$. Since $q(0) = 0$ and
$$q'(w) = e^w + e^{-w} - 2 = \bigl(e^{w/2} - e^{-w/2}\bigr)^2 > 0 \qquad \text{for all } w > 0,$$
we have $q(w) > 0$ for all $w > 0$, hence $h'(u) > 0$ for all $u > 0$. Differentiating $\Psi_k$ gives
$$\Psi_k'(\Delta) = \frac{1}{2}\,h'\!\left(\frac{\Delta}{2(1 - k)}\right) + \frac{1}{2}\,h'\!\left(\frac{\Delta}{2k}\right) > 0 \qquad \text{for all } \Delta > 0,$$
so $\Psi_k$ is strictly increasing on $(0, \infty)$. Thus $\Psi_k(\Delta) = 1 + 1/\alpha$ has at most one solution $\Delta^* > 0$. Because $\Delta$ uniquely determines $E_1, E_2$ and hence uniquely determines $a = \frac{E_1 - 1}{E_1 E_2 - 1}$ and $b = \frac{E_2(E_1 - 1)}{E_1 E_2 - 1}$, the fixed point $a^* \in (0, x_-)$ (and $b^* = F(a^*) \in (x_+, 1)$) is unique.

### Monotone convergence $P^n(a_0) \to a^*$ for all $a_0 \in [0, x_-]$
Since $P(a) - a$ is continuous on $[0, x_-]$, positive at $0$, negative at $x_-$, and vanishes *only* at $a^*$, IVT forces
$$P(a) > a \;\; \text{on } [0, a^*), \qquad P(a) < a \;\; \text{on } (a^*, x_-].$$
Because $P$ is strictly increasing with $P(a^*) = a^*$:
- If $a_0 = a^*$, $P^n(a_0) \equiv a^*$.
- If $a_0 \in [0, a^*)$, induction gives $a_n < P(a_n) = a_{n+1} < P(a^*) = a^*$ for all $n \ge 0$, so $(a_n)$ is strictly increasing and bounded above by $a^*$.
- If $a_0 \in (a^*, x_-]$, induction gives $a^* = P(a^*) < P(a_n) = a_{n+1} < a_n$ for all $n \ge 0$, so $(a_n)$ is strictly decreasing and bounded below by $a^*$.

In every case $(a_n)$ converges monotonically to a limit $L \in [0, x_-]$. By continuity of $P$, $P(L) = \lim_{n \to \infty} P(a_n) = \lim_{n \to \infty} a_{n+1} = L$, so uniqueness of the fixed point forces $L = a^*$. (By continuity and strict decrease of $F$, $b_n = F(a_n) \to b^*$ monotonically as well.)

---

## 5. Explicit periodic orbit $\Gamma$, $\omega$-limit set equality, and cycle uniqueness

### Explicit periodic solution $(x^*, y^*)$ and periods
Concatenating the upper-leg solution starting at $(a^*, a^*)$ of duration
$$T_+^* = \ln\frac{1 - a^*}{1 - b^*} = \frac{\Delta^*}{1 - k}$$
(reaching $(b^*, b^*)$) with the lower-leg solution starting at $(b^*, b^*)$ of duration
$$T_-^* = \ln\frac{b^*}{a^*} = \frac{\Delta^*}{k}$$
(returning to $(a^*, a^*)$) and extending periodically yields a piecewise-$C^1$ (hence locally AC) nonconstant admissible periodic solution $(x^*, y^*)$ of full period
$$T^* = T_+^* + T_-^* = \frac{\Delta^*}{1 - k} + \frac{\Delta^*}{k} = \frac{\Delta^*}{k(1 - k)}.$$
Its image in $[0, 1] \times \mathbb{R}$ is $\Gamma = \Gamma_+ \cup \Gamma_-$, where
$$\Gamma_+ := \bigl\{(x, y) \in [a^*, b^*] \times \mathbb{R} : H_+(x, y) = g_+(a^*)\bigr\}, \qquad \Gamma_- := \bigl\{(x, y) \in [a^*, b^*] \times \mathbb{R} : H_-(x, y) = g_-(b^*)\bigr\}.$$

### Proof that $\omega(x, y) = \Gamma$
For any admissible trajectory starting outside $(k, k)$, $a_n \to a^* \in (0, x_-)$ and $b_n \to b^* \in (x_+, 1)$ imply
$$s_n - t_n = \ln\frac{1 - a_n}{1 - b_n} \to T_+^* > 0, \qquad t_{n+1} - s_n = \ln\frac{b_n}{a_{n+1}} \to T_-^* > 0,$$
so $t_n \to \infty$ and $s_n \to \infty$.

- **$\omega(x, y) \subseteq \Gamma$:** Take any $(\bar{x}, \bar{y}) \in \omega(x, y)$ with $(x(u_j), y(u_j)) \to (\bar{x}, \bar{y})$ along $u_j \to \infty$. For large $j$, $u_j \ge t_0$, so each $u_j$ lies in either an upper leg $[t_{n_j}, s_{n_j}]$ or a lower leg $[s_{n_j}, t_{n_j + 1}]$ with $n_j \to \infty$. Passing to a subsequence lying entirely on upper legs gives $a_{n_j} \le x(u_j) \le b_{n_j}$ (so $\bar{x} \in [a^*, b^*] \subset (0, 1)$) and $H_+(x(u_j), y(u_j)) = g_+(a_{n_j})$; continuity of $H_+$ and $g_+$ on $[0, 1)$ yields $H_+(\bar{x}, \bar{y}) = g_+(a^*)$, hence $(\bar{x}, \bar{y}) \in \Gamma_+ \subseteq \Gamma$. Symmetrically, a lower-leg subsequence gives $a_{n_j + 1} \le x(u_j) \le b_{n_j}$ ($\bar{x} \in [a^*, b^*] \subset (0, 1)$) and $H_-(x(u_j), y(u_j)) = g_-(b_{n_j})$, yielding $H_-(\bar{x}, \bar{y}) = g_-(b^*)$ by continuity on $(0, 1]$, hence $(\bar{x}, \bar{y}) \in \Gamma_- \subseteq \Gamma$.
- **$\Gamma \subseteq \omega(x, y)$:** First, the crossing sequences $t_n, s_n \to \infty$ yield $(x(t_n), y(t_n)) = (a_n, a_n) \to (a^*, a^*)$ and $(x(s_n), y(s_n)) = (b_n, b_n) \to (b^*, b^*)$, so both endpoints lie in $\omega(x, y)$. Next, for any interior point $(\bar{x}, \bar{y}) \in \Gamma_+$ with $\bar{x} \in (a^*, b^*)$, we have $a_n < \bar{x} < b_n$ for all sufficiently large $n$. By IVT on $x$ over $[t_n, s_n]$, there exists $u_n \in (t_n, s_n)$ (so $u_n \ge t_n \to \infty$) with $x(u_n) = \bar{x}$. Since $H_+(x, y)$ is linear in $y$ with unit coefficient and $x(u_n) = \bar{x}$,
  $$y(u_n) - \bar{y} = H_+\bigl(x(u_n), y(u_n)\bigr) - H_+(\bar{x}, \bar{y}) = g_+(a_n) - g_+(a^*) \to 0,$$
  so $(x(u_n), y(u_n)) \to (\bar{x}, \bar{y}) \in \omega(x, y)$. Symmetrically, for any $(\bar{x}, \bar{y}) \in \Gamma_-$ with $\bar{x} \in (a^*, b^*)$, IVT on $[s_n, t_{n+1}]$ yields $v_n \to \infty$ with $x(v_n) = \bar{x}$ and $y(v_n) - \bar{y} = H_-(x(v_n), y(v_n)) - H_-(\bar{x}, \bar{y}) = g_-(b_n) - g_-(b^*) \to 0$, giving $(\bar{x}, \bar{y}) \in \omega(x, y)$.

Combining both inclusions gives $\omega(x, y) = \Gamma$.

### Uniqueness of the cycle $\Gamma$
Let $\Gamma'$ be any cycle, traced by a nonconstant $T'$-periodic admissible solution $(\tilde{x}, \tilde{y})$. Because $(\tilde{x}, \tilde{y})$ is nonconstant, it visits some point $\neq (k, k)$ at some time $\tau \ge 0$. Time-shifting to $\tau$ gives an admissible trajectory $(\hat{x}(t), \hat{y}(t)) := (\tilde{x}(t + \tau), \tilde{y}(t + \tau))$ starting outside $(k, k)$ with the same compact periodic image $\Gamma'$. By periodicity and compactness of $\Gamma'$, $\omega(\hat{x}, \hat{y}) = \Gamma'$; by the global-convergence result just proved, $\omega(\hat{x}, \hat{y}) = \Gamma$. Therefore $\Gamma' = \Gamma$.

---

## 6. Counterfactual: boundary value $k = 1$

Now set $k = 1$ with $s > 0$, $r > 0$ ($\alpha = r/s > 0$), so $y' = \alpha(x - 1)$ a.e., with admissible trajectories starting in $[0, 1] \times \mathbb{R} \setminus \{(1, 1)\}$.

### Parts of the proof that survive
1. **Threshold parameters $x_-, x_+$:**
   $$x_- = \frac{\alpha}{1 + \alpha} \in (0, 1), \qquad x_+ = \frac{1 + \alpha}{1 + \alpha} = 1.$$
   Thus $0 < x_- < x_+ = k = 1$: the interior lower threshold $x_-$ remains strictly inside $(0, 1)$, while $x_+$ collides with $k = 1$, eliminating the interval $(x_+, 1]$.
2. **Forward invariance and universal $z'$-bounds (Lemma 1):** The inclusion for $x'$ is unchanged ($-x \le x' \le 1 - x$ a.e.), so $x(t) \in [0, 1]$ remains forward invariant for all $t \ge 0$, and the universal bounds survive as
   $$(1 + \alpha)\bigl(x_- - x(t)\bigr) \le z'(t) \le (1 + \alpha)\bigl(1 - x(t)\bigr) \qquad \text{for a.e. } t \ge 0.$$
   Moreover, $x(t) \in [0, 1]$ implies $y'(t) = \alpha(x(t) - 1) \le 0$ a.e., so $y(t)$ is **nonincreasing** on $[0, \infty)$.
3. **Global diagonal escape (Lemma 3):** Survives unchanged. If $z(t) = 0$ for all $t \ge 0$, then $x \equiv y$ implies $x' = y' = \alpha(x - 1)$ a.e., giving $x(t) - 1 = (x(0) - 1)e^{\alpha t}$ for all $t \ge 0$. Because $(x(0), y(0)) \neq (1, 1)$ and $x(0) = y(0)$, we have $x(0) < 1$, so $x(t) - 1 \to -\infty$, contradicting $x(t) \in [0, 1]$. Hence every admissible trajectory starting outside $(1, 1)$ reaches some $t_1 \ge 0$ with $z(t_1) \neq 0$.
4. **Lower half-plane $x < y$ ($z < 0$) and upward transversal crossing:** Survive unchanged. The first integral $H_-(x, y) = y + \alpha x - \alpha\ln x$ and $g_-(x) = (1 + \alpha)x - \alpha\ln x$ still satisfy $g_-'(x) = \frac{(1 + \alpha)(x - x_-)}{x}$ (strictly decreasing from $+\infty$ on $(0, x_-]$ and strictly increasing on $[x_-, 1]$). On any lower leg ($z(t_1) < 0$), $x(t) = x(t_1)e^{-(t - t_1)}$ and $y(t) = y(t_1) - \alpha(t - t_1) + \alpha x(t_1)(1 - e^{-(t - t_1)})$; because $\alpha k = \alpha > 0$, downward linear drift still forces a finite return time $t_* < \infty$ with $x(t_*) \in [0, x_-)$ (handling $x(t_1) = 0$ directly and conserving $H_-$ for $x(t_1) > 0$). At $(a_0, a_0)$ with $a_0 := x(t_*) \in [0, x_-)$, continuity of $x$ and the universal lower bound $z' \ge (1 + \alpha)(x_- - x)$ still force immediate transversal crossing strictly into $z > 0$ under arbitrary tie-breaking.

### Exactly where and why the proof breaks down on the upper half-plane $x > y$
The proof breaks down at the **upper-leg return** (Lemma 4, upper branch) and the **upper first integral / half-return map** (Lemma 2, $H_+, g_+, F$):

1. **Vanishing upward drift eliminates finite-time return ($t_* = \infty$):** On $z > 0$, the explicit upper-leg solution loses its linear drift term $\alpha(1 - k)(t - t_1)$ because $1 - k = 0$, becoming
   $$1 - x(t) = \bigl(1 - x(t_1)\bigr)e^{-(t - t_1)}, \qquad y(t) = y(t_1) - \alpha\bigl(1 - x(t_1)\bigr)\bigl(1 - e^{-(t - t_1)}\bigr).$$
   Consequently,
   $$z'(t) = (1 - x(t)) - \alpha(x(t) - 1) = (1 + \alpha)\bigl(1 - x(t)\bigr) \ge 0,$$
   and explicitly $z(t) = z(t_1) + (1 + \alpha)(1 - x(t_1))(1 - e^{-(t - t_1)}) \ge z(t_1) > 0$ for all $t \ge t_1$. Thus **no trajectory in $z > 0$ ever returns to the diagonal $x = y$** ($t_* = \infty$).
2. **Collapse of $H_+$, $g_+$, $F$, $P$, and $\Psi_k$:** At $k = 1$, the logarithmic barrier $\alpha(1 - k)\ln(1 - x)$ vanishes identically, reducing $H_+(x, y) = y + \alpha x$ and $g_+(x) = (1 + \alpha)x$ to linear functions with $g_+'(x) = 1 + \alpha > 0$ everywhere on $[0, 1]$. Because $g_+$ no longer turns around at an interior maximum $x_+ < 1$ to tend to $-\infty$ at $1^-$ (and $(x_+, 1] = \emptyset$, with the universal upper bound $z' \le (1 + \alpha)(1 - x)$ never negative on $[0, 1]$), $g_+(F(a)) = g_+(a)$ has no solution $F(a) \neq a$. Hence the upper half-return map $F$, the Poincaré map $P = G \circ F$, downward transversal crossings, and the scalar fixed-point equation $\Psi_k(\Delta) = 1 + 1/\alpha$ (whose argument $\frac{\Delta}{2(1 - k)}$ and upper half-period $\frac{\Delta^*}{1 - k}$ diverge as $k \to 1^-$) all fail to exist.

### Existence of cycles and $\omega$-limit sets when $k = 1$
- **No cycles exist.** This follows in two equivalent ways:
  1. *Directly from monotonicity of $y$:* For any admissible trajectory, $y'(t) = \alpha(x(t) - 1) \le 0$ a.e., so $y$ is nonincreasing. Any $T'$-periodic admissible solution must satisfy $y(T') = y(0)$, forcing $y' = 0$ a.e. on $[0, T']$, hence $x(t) \equiv 1$ (by continuity) and $y(t) \equiv y(0)$ constant—contradicting nonconstancy.
  2. *Via $\omega$-limit sets below:* Every trajectory starting outside $(1, 1)$ has a singleton $\omega$-limit set, whereas a nonconstant periodic solution time-shifted to a point $\neq (1, 1)$ would have its non-singleton compact image as its $\omega$-limit set.

- **$\omega$-limit sets of admissible trajectories starting in $[0, 1] \times \mathbb{R} \setminus \{(1, 1)\}$:**
  By Lemma 3, every such trajectory reaches some $t_1 \ge 0$ with $z(t_1) \neq 0$:
  - If $z(t_1) > 0$, the trajectory stays strictly in $z > 0$ for all $t \ge t_1$ and satisfies
    $$x(t) = 1 - \bigl(1 - x(t_1)\bigr)e^{-(t - t_1)} \to 1, \qquad y(t) = y(t_1) - \alpha\bigl(1 - x(t_1)\bigr)\bigl(1 - e^{-(t - t_1)}\bigr) \to y_\infty := y(t_1) - \alpha\bigl(1 - x(t_1)\bigr).$$
    Notice that $1 - y_\infty = z(t_1) + (1 + \alpha)(1 - x(t_1)) > 0$, so $y_\infty < 1$ strictly.
  - If $z(t_1) < 0$, the lower leg hits the diagonal once at finite $t_* > t_1$ with $a_0 = x(t_*) \in [0, x_-)$, crosses immediately into $z > 0$ for all $t > t_*$, and conserves $H_+(x(t), y(t)) = y(t) + \alpha x(t) = (1 + \alpha)a_0$ for all $t \ge t_*$, converging as $t \to \infty$ to
    $$(1, y_\infty) = \bigl(1,\; (1 + \alpha)a_0 - \alpha\bigr) = \bigl(1,\; (1 + \alpha)(a_0 - x_-)\bigr),$$
    where $y_\infty \in [-\alpha, 0) \subset (-\infty, 1)$.

  Consequently, **every** admissible trajectory starting in $[0, 1] \times \mathbb{R} \setminus \{(1, 1)\}$ converges to a **single, trajectory-dependent equilibrium point** on the stationary half-line $\{1\} \times (-\infty, 1)$:
  $$\omega(x, y) = \{(1, y_\infty)\} \qquad \text{for some } y_\infty < 1.$$
  In particular, there is no common $\omega$-limit set:
  - Starts in $x_0 > y_0$ converge uniquely to $\bigl(1,\, y_0 - \alpha(1 - x_0)\bigr)$ (realizing every $y_\infty < 1$, including the constant equilibria $(1, c)$ for $c < 1$).
  - Starts in $x_0 < y_0$ converge uniquely to $\bigl(1,\, (1 + \alpha)(a_0 - x_-)\bigr) \in \{1\} \times [-\alpha, 0)$, where $a_0 = 0$ if $x_0 = 0$ and $a_0 \in (0, x_-)$ solves $g_-(a_0) = H_-(x_0, y_0)$ if $x_0 > 0$.
  - Starts on $x_0 = y_0 \in [0, x_-]$ exit immediately into $z > 0$ and converge uniquely to $\bigl(1,\, (1 + \alpha)(x_0 - x_-)\bigr) \in \{1\} \times [-\alpha, 0]$.
  - Starts on the repelling sliding segment $x_0 = y_0 \in (x_-, 1)$ admit non-unique trajectories that slide downward to some exit point $x_e \in [x_-, x_0]$ and either enter $z > 0$ (converging to $y_\infty = (1 + \alpha)(x_e - x_-) \in [0, (1 + \alpha)(x_0 - x_-)] \subset [0, 1)$) or, for $x_e > x_-$, enter $z < 0$ (hitting $a_0 \in (0, x_-)$ with $g_-(a_0) = g_-(x_e)$ and converging to $y_\infty = (1 + \alpha)(a_0 - x_-) \in (-\alpha, 0)$).
  - No trajectory starting outside $(1, 1)$ can reach or converge to $(1, 1)$, since $y_\infty < 1$ strictly in every case.
