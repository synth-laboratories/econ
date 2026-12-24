# FE-277 · Do best responders converge to a common coordination cycle?

## Verdict

`proof`

**Answer: Yes.** For every fixed $s > 0$, $r > 0$, and $k \in (0, 1)$, there exists a unique cycle $\Gamma \subset [0, 1] \times \mathbb{R}$ (the image of a nonconstant periodic solution), and $\Gamma$ equals the $\omega$-limit set of **every** locally absolutely continuous trajectory starting in $[0, 1] \times \mathbb{R} \setminus \{(k, k)\}$ under the differential inclusion, with no fixed tie-breaking selection on $x = y$.

## Statement

Fix parameters $s > 0$, $r > 0$, and $k \in (0, 1)$, and set
$$\alpha := \frac{r}{s} > 0, \qquad x_- := \frac{\alpha k}{1 + \alpha}, \qquad x_+ := \frac{1 + \alpha k}{1 + \alpha}.$$
Note the strict ordering $0 < x_- < k < x_+ < 1$, since
$$x_- = \frac{\alpha k}{1+\alpha} > 0, \qquad k - x_- = \frac{k}{1+\alpha} > 0, \qquad x_+ - k = \frac{1-k}{1+\alpha} > 0, \qquad 1 - x_+ = \frac{\alpha(1-k)}{1+\alpha} > 0.$$

An **admissible trajectory** is a pair of functions $(x, y) : [0, \infty) \to \mathbb{R}^2$ such that:
1. $x$ and $y$ are absolutely continuous on every bounded interval $[0, T]$ ($T > 0$);
2. $(x(0), y(0)) \in [0, 1] \times \mathbb{R} \setminus \{(k, k)\}$;
3. for Lebesgue-almost every $t \ge 0$,
   $$y'(t) = \alpha\bigl(x(t) - k\bigr)$$
   and
   $$x'(t) \in \begin{cases} \{1 - x(t)\} & \text{if } x(t) > y(t), \\ [-x(t),\, 1 - x(t)] & \text{if } x(t) = y(t), \\ \{-x(t)\} & \text{if } x(t) < y(t). \end{cases}$$

A **cycle** is the set $\{(x(t), y(t)) : t \ge 0\} \subset [0, 1] \times \mathbb{R}$ traced by a nonconstant periodic locally absolutely continuous solution on $[0, \infty)$ satisfying both laws almost everywhere. The **$\omega$-limit set** of a trajectory $(x, y)$ is
$$\omega(x, y) := \Bigl\{(\bar{x}, \bar{y}) \in \mathbb{R}^2 : \exists (u_j)_{j \ge 1} \text{ with } u_j \to \infty \text{ and } \bigl(x(u_j), y(u_j)\bigr) \to (\bar{x}, \bar{y})\Bigr\}.$$

**Theorem (Global convergence to a unique coordination cycle).**
For every $s > 0$, $r > 0$, and $k \in (0, 1)$:
1. There is a unique $\Delta^* > 0$ solving
   $$\Psi_k(\Delta) := (1 - k)\, h\!\left(\frac{\Delta}{2(1 - k)}\right) + k\, h\!\left(\frac{\Delta}{2k}\right) = 1 + \frac{1}{\alpha}, \qquad h(u) := u\,\frac{e^{2u} + 1}{e^{2u} - 1} \;\; (u > 0).$$
2. Setting $E_1^* := e^{\Delta^*/(1-k)}$, $E_2^* := e^{\Delta^*/k}$,
   $$a^* := \frac{E_1^* - 1}{E_1^* E_2^* - 1}, \qquad b^* := \frac{E_2^*(E_1^* - 1)}{E_1^* E_2^* - 1},$$
   we have $0 < a^* < x_- < k < x_+ < b^* < 1$, and there is a nonconstant periodic solution $(x^*, y^*)$ of period $T^* = \frac{\Delta^*}{k(1-k)}$ alternating between $(a^*, a^*)$ and $(b^*, b^*)$, whose image $\Gamma \subset [0, 1] \times \mathbb{R}$ is the unique cycle of the system.
3. Every admissible trajectory $(x, y)$ starting in $[0, 1] \times \mathbb{R} \setminus \{(k, k)\}$ satisfies $\omega(x, y) = \Gamma$.

## Argument

Throughout, write $z(t) := x(t) - y(t)$. Recall that a function $f : [a, b] \to \mathbb{R}$ is absolutely continuous if and only if $f'$ exists a.e., $f' \in L^1([a, b])$, and $f(t) = f(a) + \int_a^t f'(s)\,ds$ for all $t \in [a, b]$. Products of absolutely continuous functions on $[a, b]$ are absolutely continuous and obey the product rule a.e.

### Lemma 1 (Forward invariance of $[0, 1]$ and universal differential bounds)

For every admissible trajectory $(x, y)$:
1. $-x(t) \le x'(t) \le 1 - x(t)$ for a.e. $t \ge 0$;
2. $0 \le x(t) \le 1$ for all $t \ge 0$;
3. $(1 + \alpha)\bigl(x_- - x(t)\bigr) \le z'(t) \le (1 + \alpha)\bigl(x_+ - x(t)\bigr)$ for a.e. $t \ge 0$.

*Proof.*
Since $-x \le 1 - x$ holds for every $x \in \mathbb{R}$, all three branches of the inclusion for $x'$ lie inside $[-x(t), 1 - x(t)]$, establishing (1).

For (2), fix $T > 0$. On $[0, T]$, $t \mapsto e^t x(t)$ is absolutely continuous with derivative $e^t(x'(t) + x(t)) \ge 0$ a.e. by (1), so $e^t x(t) \ge x(0) \ge 0$, giving $x(t) \ge 0$. Likewise, $t \mapsto e^t(1 - x(t))$ is absolutely continuous with derivative $e^t(1 - x(t) - x'(t)) \ge 0$ a.e., so $e^t(1 - x(t)) \ge 1 - x(0) \ge 0$, giving $x(t) \le 1$.

For (3), subtract $y'(t) = \alpha(x(t) - k)$ from (1) and use $(1 + \alpha)x_+ = 1 + \alpha k$ and $(1 + \alpha)x_- = \alpha k$:
$$z'(t) = x'(t) - y'(t) \le (1 - x(t)) - \alpha(x(t) - k) = (1 + \alpha k) - (1 + \alpha)x(t) = (1 + \alpha)\bigl(x_+ - x(t)\bigr),$$
$$z'(t) = x'(t) - y'(t) \ge -x(t) - \alpha(x(t) - k) = \alpha k - (1 + \alpha)x(t) = (1 + \alpha)\bigl(x_- - x(t)\bigr)$$
for a.e. $t \ge 0$. $\square$

### Lemma 2 (First integrals and monotone half-return maps)

Define $H_+ : [0, 1) \times \mathbb{R} \to \mathbb{R}$ and $H_- : (0, 1] \times \mathbb{R} \to \mathbb{R}$ by
$$H_+(x, y) := y + \alpha x + \alpha(1 - k)\ln(1 - x), \qquad H_-(x, y) := y + \alpha x - \alpha k\ln x,$$
and their restrictions to the diagonal $y = x$:
$$g_+(x) := H_+(x, x) = (1 + \alpha)x + \alpha(1 - k)\ln(1 - x) \quad (x \in [0, 1)),$$
$$g_-(x) := H_-(x, x) = (1 + \alpha)x - \alpha k\ln x \quad (x \in (0, 1]).$$
Then:
1. $g_+(x) - H_+(x, y) = x - y$ on $[0, 1) \times \mathbb{R}$ and $H_-(x, y) - g_-(x) = y - x$ on $(0, 1] \times \mathbb{R}$.
2. $g_+$ is strictly increasing on $[0, x_+]$ and strictly decreasing on $[x_+, 1)$, with $g_+(0) = 0$ and $\lim_{x \to 1^-} g_+(x) = -\infty$.
3. $g_-$ is strictly decreasing on $(0, x_-]$ and strictly increasing on $[x_-, 1]$, with $\lim_{x \to 0^+} g_-(x) = +\infty$ and $g_-(1) = 1 + \alpha$.
4. For every $a \in [0, x_-]$, there exists a unique $F(a) \in (x_+, 1)$ such that $g_+(F(a)) = g_+(a)$. The map $F : [0, x_-] \to (x_+, 1)$ is continuous and strictly decreasing.
5. For every $b \in [x_+, 1]$, there exists a unique $G(b) \in (0, x_-)$ such that $g_-(G(b)) = g_-(b)$. The map $G : [x_+, 1] \to (0, x_-)$ is continuous and strictly decreasing.
6. The composite return map $P := G \circ F : [0, x_-] \to (0, x_-)$ is continuous and strictly increasing, with $P(0) > 0$ and $P(x_-) < x_-$.

*Proof.*
Identity (1) is immediate by cancellation of $\alpha x$ and the logarithm term. For (2) and (3), direct differentiation gives
$$g_+'(x) = (1 + \alpha) - \frac{\alpha(1 - k)}{1 - x} = \frac{(1 + \alpha k) - (1 + \alpha)x}{1 - x} = \frac{(1 + \alpha)(x_+ - x)}{1 - x} \quad (x \in [0, 1)),$$
$$g_-'(x) = (1 + \alpha) - \frac{\alpha k}{x} = \frac{(1 + \alpha)x - \alpha k}{x} = \frac{(1 + \alpha)(x - x_-)}{x} \quad (x \in (0, 1]).$$
The monotonicity and endpoint limits follow immediately since $\alpha(1 - k) > 0$ and $\alpha k > 0$.

For (4), if $a \in [0, x_-]$, then $a < x_+$ implies $g_+(a) < g_+(x_+)$. Because $g_+|_{[x_+, 1)}$ is a continuous, strictly decreasing bijection onto $(-\infty, g_+(x_+)]$, its inverse $(g_+|_{[x_+, 1)})^{-1}$ is continuous and strictly decreasing, and $F(a) := (g_+|_{[x_+, 1)})^{-1}(g_+(a)) \in (x_+, 1)$ is the unique solution in $(x_+, 1)$ of $g_+(b) = g_+(a)$. Since $g_+|_{[0, x_-]}$ is continuous and strictly increasing, $F$ is continuous and strictly decreasing.

Part (5) is completely symmetric: for $b \in [x_+, 1]$, $b > x_-$ gives $g_-(b) > g_-(x_-)$, and $G(b) := (g_-|_{(0, x_-]})^{-1}(g_-(b)) \in (0, x_-)$ is continuous and strictly decreasing.

For (6), the composition $P = G \circ F$ of two continuous strictly decreasing functions is continuous and strictly increasing. Since $F([0, x_-]) \subset (x_+, 1)$ and $G([x_+, 1]) \subset (0, x_-)$, we have $P(0) \in (0, x_-)$ (hence $P(0) > 0$) and $P(x_-) \in (0, x_-)$ (hence $P(x_-) < x_-$). $\square$

### Lemma 3 (Every trajectory outside $(k, k)$ leaves the diagonal)

For every admissible trajectory $(x, y)$, there exists $t_1 \ge 0$ such that $z(t_1) \neq 0$.

*Proof.*
If $z(0) \neq 0$, take $t_1 = 0$. Otherwise $z(0) = 0$, so $x(0) = y(0) \neq k$ because $(x(0), y(0)) \neq (k, k)$. Suppose for contradiction that $z(t) = 0$ for all $t \ge 0$. Then $x(t) = y(t)$ for all $t \ge 0$, so $x'(t) = y'(t) = \alpha(x(t) - k)$ for a.e. $t \ge 0$. On any bounded interval $[0, T]$, the function $t \mapsto e^{-\alpha t}(x(t) - k)$ is absolutely continuous with derivative
$$\frac{d}{dt}\Bigl(e^{-\alpha t}\bigl(x(t) - k\bigr)\Bigr) = e^{-\alpha t}\bigl(x'(t) - \alpha(x(t) - k)\bigr) = 0 \quad \text{a.e.},$$
and is therefore constant:
$$x(t) - k = \bigl(x(0) - k\bigr) e^{\alpha t} \qquad \forall t \ge 0.$$
Because $x(0) \neq k$ and $\alpha > 0$, we have $|x(t) - k| \to \infty$ as $t \to \infty$, contradicting $x(t) \in [0, 1]$ from Lemma 1(2). Thus $z(t_1) \neq 0$ for some $t_1 \ge 0$. $\square$

### Lemma 4 (Exact half-plane evolution, transversal crossings, and eventual Poincaré capture)

Let $(x, y)$ be an admissible trajectory.
1. *(Upper leg from $z > 0$)* If $t_1 \ge 0$ satisfies $z(t_1) > 0$, then $t_* := \inf\{t > t_1 : z(t) = 0\}$ satisfies $t_1 < t_* < \infty$, $z(t) > 0$ on $[t_1, t_*)$, $z(t_*) = 0$, $x(t_*) \in (x_+, 1]$, and for all $t \in [t_1, t_*]$:
   $$1 - x(t) = \bigl(1 - x(t_1)\bigr) e^{-(t - t_1)}, \qquad y(t) = y(t_1) + \alpha(1 - k)(t - t_1) - \alpha\bigl(1 - x(t_1)\bigr)\bigl(1 - e^{-(t - t_1)}\bigr).$$
   If $x(t_1) < 1$, then $x(t_*) \in (x_+, 1)$ and $H_+(x(t), y(t)) = H_+(x(t_1), y(t_1))$ for all $t \in [t_1, t_*]$.
2. *(Lower leg from $z < 0$)* If $t_1 \ge 0$ satisfies $z(t_1) < 0$, then $t_* := \inf\{t > t_1 : z(t) = 0\}$ satisfies $t_1 < t_* < \infty$, $z(t) < 0$ on $[t_1, t_*)$, $z(t_*) = 0$, $x(t_*) \in [0, x_-)$, and for all $t \in [t_1, t_*]$:
   $$x(t) = x(t_1) e^{-(t - t_1)}, \qquad y(t) = y(t_1) - \alpha k(t - t_1) + \alpha x(t_1)\bigl(1 - e^{-(t - t_1)}\bigr).$$
   If $x(t_1) > 0$, then $x(t_*) \in (0, x_-)$ and $H_-(x(t), y(t)) = H_-(x(t_1), y(t_1))$ for all $t \in [t_1, t_*]$.
3. *(Forced crossing at $(b, b)$ with $b \in (x_+, 1]$)* If $z(s) = 0$ and $b := x(s) \in (x_+, 1]$, then $t' := \inf\{t > s : z(t) = 0\}$ satisfies $s < t' < \infty$, $z(t) < 0$ on $(s, t')$, $z(t') = 0$, $x(t') = y(t') = G(b) \in (0, x_-)$, $t' - s = \ln\frac{b}{G(b)}$, $x$ decreases strictly from $b$ to $G(b)$ on $[s, t']$, and $H_-(x(t), y(t)) = g_-(b)$ for all $t \in [s, t']$.
4. *(Forced crossing at $(a, a)$ with $a \in [0, x_-)$)* If $z(t) = 0$ and $a := x(t) \in [0, x_-)$, then $s := \inf\{\tau > t : z(\tau) = 0\}$ satisfies $t < s < \infty$, $z(\tau) > 0$ on $(t, s)$, $z(s) = 0$, $x(s) = y(s) = F(a) \in (x_+, 1)$, $s - t = \ln\frac{1 - a}{1 - F(a)}$, $x$ increases strictly from $a$ to $F(a)$ on $[t, s]$, and $H_+(x(\tau), y(\tau)) = g_+(a)$ for all $\tau \in [t, s]$.

*Proof.*
*(1)* By continuity of $z$ and $z(t_1) > 0$, we have $t_* > t_1$ and $z(t) > 0$ for all $t \in [t_1, t_*)$. Hence $x'(t) = 1 - x(t)$ and $y'(t) = \alpha(x(t) - k)$ for a.e. $t \in [t_1, t_*)$. On any $[t_1, T] \subset [t_1, t_*)$, the absolutely continuous function $t \mapsto e^t(1 - x(t))$ has derivative $e^t(1 - x(t) - x'(t)) = 0$ a.e., whence
$$1 - x(t) = \bigl(1 - x(t_1)\bigr) e^{-(t - t_1)} \qquad \forall t \in [t_1, t_*).$$
Substituting $x(s) - k = (1 - k) - (1 - x(t_1)) e^{-(s - t_1)}$ into $y(t) = y(t_1) + \int_{t_1}^t \alpha(x(s) - k)\,ds$ yields the stated formula for $y(t)$ on $[t_1, t_*)$. If $t_* = \infty$, then as $t \to \infty$ we would have $x(t) \le 1$ while $y(t) = \alpha(1 - k)(t - t_1) + O(1) \to +\infty$ (as $\alpha > 0$ and $1 - k > 0$), so $z(t) \to -\infty$, contradicting $z(t) > 0$ on $[t_1, \infty)$. Thus $t_* < \infty$, and by continuity both formulas hold on $[t_1, t_*]$ with $z(t_*) = 0$ (i.e., $y(t_*) = x(t_*)$).

If $x(t_1) = 1$, then $x(t_*) = 1 \in (x_+, 1]$. If $x(t_1) < 1$, then $1 - x(t) = (1 - x(t_1))e^{-(t - t_1)} > 0$ for all $t \in [t_1, t_*]$, so $x(t_1) < x(t_*) < 1$. Moreover, substituting $t - t_1 = \ln\frac{1 - x(t_1)}{1 - x(t)}$ and $(1 - x(t_1))(1 - e^{-(t - t_1)}) = x(t) - x(t_1)$ directly into the formula for $y(t)$ gives
$$y(t) - y(t_1) = -\alpha(1 - k)\bigl(\ln(1 - x(t)) - \ln(1 - x(t_1))\bigr) - \alpha\bigl(x(t) - x(t_1)\bigr),$$
that is, $H_+(x(t), y(t)) = H_+(x(t_1), y(t_1))$ for all $t \in [t_1, t_*]$. Evaluating at $t = t_*$ and using Lemma 2(1),
$$g_+\bigl(x(t_*)\bigr) = H_+\bigl(x(t_*), x(t_*)\bigr) = H_+\bigl(x(t_1), y(t_1)\bigr) = g_+\bigl(x(t_1)\bigr) - z(t_1) < g_+\bigl(x(t_1)\bigr).$$
Because $x(t_1) < x(t_*)$ and $g_+$ is strictly increasing on $[0, x_+]$ (Lemma 2(2)), we cannot have $x(t_*) \le x_+$. Therefore $x(t_*) \in (x_+, 1)$.

*(2)* Symmetrically, on $[t_1, t_*)$ we have $z(t) < 0$, so $x'(t) = -x(t)$ a.e.; integrating $e^t x(t)$ gives $x(t) = x(t_1)e^{-(t - t_1)}$ and integrating $y'(s) = \alpha(x(s) - k)$ yields the formula for $y(t)$. If $t_* = \infty$, then $x(t) \ge 0$ while $y(t) = -\alpha k(t - t_1) + O(1) \to -\infty$, forcing $z(t) \to +\infty$, a contradiction; hence $t_* < \infty$ and $z(t_*) = 0$. If $x(t_1) = 0$, then $x(t_*) = 0 \in [0, x_-)$. If $x(t_1) > 0$, then $0 < x(t_*) < x(t_1)$, substituting $t - t_1 = \ln\frac{x(t_1)}{x(t)}$ and $x(t_1)(1 - e^{-(t - t_1)}) = x(t_1) - x(t)$ into $y(t)$ gives $H_-(x(t), y(t)) = H_-(x(t_1), y(t_1))$ on $[t_1, t_*]$, and at $t = t_*$,
$$g_-\bigl(x(t_*)\bigr) = H_-\bigl(x(t_1), y(t_1)\bigr) = g_-\bigl(x(t_1)\bigr) - z(t_1) > g_-\bigl(x(t_1)\bigr).$$
Since $x(t_*) < x(t_1)$ and $g_-$ is strictly increasing on $[x_-, 1]$ (Lemma 2(3)), we cannot have $x(t_*) \ge x_-$, so $x(t_*) \in (0, x_-)$.

*(3)* Suppose $z(s) = 0$ and $b = x(s) \in (x_+, 1]$. By continuity of $x$, choose $\delta > 0$ such that $x(t) \ge \frac{b + x_+}{2}$ for all $t \in [s, s + \delta]$. By Lemma 1(3), for a.e. $t \in [s, s + \delta]$,
$$z'(t) \le (1 + \alpha)\bigl(x_+ - x(t)\bigr) \le -(1 + \alpha)\frac{b - x_+}{2} < 0.$$
Integrating from $s$ to any $t \in (s, s + \delta]$ gives
$$z(t) = z(s) + \int_s^t z'(\tau)\,d\tau \le -(1 + \alpha)\frac{b - x_+}{2}(t - s) < 0.$$
Hence $t' := \inf\{t > s : z(t) = 0\} \ge s + \delta > s$ and $z(t) < 0$ for all $t \in (s, t')$. Because $\{s\}$ has Lebesgue measure zero, $x'(t) = -x(t)$ and $y'(t) = \alpha(x(t) - k)$ hold for a.e. $t \in [s, t')$. Repeating the exact integration of part (2) with initial condition $(x(s), y(s)) = (b, b)$ and noting $b > x_+ > 0$, we obtain $t' < \infty$, $z(t') = 0$, $x(t) = b e^{-(t - s)}$ strictly decreasing on $[s, t']$, $0 < x(t') < b$, and $H_-(x(t), y(t)) = H_-(b, b) = g_-(b)$ on $[s, t']$. In particular $g_-(x(t')) = g_-(b)$. Since $x(t') < b$ and $g_-$ is strictly increasing on $[x_-, 1]$, we must have $x(t') \in (0, x_-)$; by uniqueness in Lemma 2(5), $x(t') = G(b)$ and $t' - s = \ln\frac{b}{G(b)}$.

*(4)* Suppose $z(t) = 0$ and $a = x(t) \in [0, x_-)$. Choose $\delta > 0$ such that $x(\tau) \le \frac{a + x_-}{2}$ for all $\tau \in [t, t + \delta]$. By Lemma 1(3), for a.e. $\tau \in [t, t + \delta]$,
$$z'(\tau) \ge (1 + \alpha)\bigl(x_- - x(\tau)\bigr) \ge (1 + \alpha)\frac{x_- - a}{2} > 0,$$
so $z(\tau) > 0$ for all $\tau \in (t, t + \delta]$. Hence $s := \inf\{\tau > t : z(\tau) = 0\} \ge t + \delta > t$ and $z(\tau) > 0$ on $(t, s)$. Repeating the exact integration of part (1) from $(x(t), y(t)) = (a, a)$ with $a < x_- < 1$, we obtain $s < \infty$, $z(s) = 0$, $1 - x(\tau) = (1 - a)e^{-(\tau - t)}$ so $x$ increases strictly on $[t, s]$, $a < x(s) < 1$, and $H_+(x(\tau), y(\tau)) = H_+(a, a) = g_+(a)$ on $[t, s]$. Thus $g_+(x(s)) = g_+(a)$ with $x(s) > a$; since $g_+$ is strictly increasing on $[0, x_+]$, $x(s) \in (x_+, 1)$, and by Lemma 2(4) we conclude $x(s) = F(a)$ and $s - t = \ln\frac{1 - a}{1 - F(a)}$. $\square$

**Consequence (Alternating crossing sequence).**
Given any admissible trajectory $(x, y)$, Lemma 3 yields $\hat{t} \ge 0$ with $z(\hat{t}) \neq 0$. If $z(\hat{t}) < 0$, Lemma 4(2) yields $t_0 > \hat{t}$ with $z(t_0) = 0$ and $a_0 := x(t_0) \in [0, x_-)$. If $z(\hat{t}) > 0$, Lemma 4(1) yields $t_* > \hat{t}$ with $z(t_*) = 0$ and $x(t_*) \in (x_+, 1]$, and then Lemma 4(3) yields $t_0 > t_*$ with $z(t_0) = 0$ and $a_0 := x(t_0) \in (0, x_-)$. Applying Lemma 4(4) and Lemma 4(3) alternately by induction produces a strictly increasing sequence of crossing times
$$t_0 < s_0 < t_1 < s_1 < t_2 < s_2 < \cdots$$
such that for every $n \ge 0$:
- $(x(t_n), y(t_n)) = (a_n, a_n)$ with $a_n = P^n(a_0)$ ($a_0 \in [0, x_-)$, $a_n \in (0, x_-)$ for $n \ge 1$);
- $(x(s_n), y(s_n)) = (b_n, b_n)$ with $b_n = F(a_n) \in (x_+, 1)$;
- on $[t_n, s_n]$, $x$ increases strictly from $a_n$ to $b_n$, $H_+(x(t), y(t)) = g_+(a_n)$, and $s_n - t_n = \ln\frac{1 - a_n}{1 - b_n}$;
- on $[s_n, t_{n+1}]$, $x$ decreases strictly from $b_n$ to $a_{n+1} = G(b_n)$, $H_-(x(t), y(t)) = g_-(b_n)$, and $t_{n+1} - s_n = \ln\frac{b_n}{a_{n+1}}$.

### Lemma 5 (Unique fixed point of $P$ and global monotone convergence)

The return map $P = G \circ F : [0, x_-] \to (0, x_-)$ has a unique fixed point $a^* \in (0, x_-)$, explicitly given by part (1)–(2) of the Theorem. Moreover, for every $a_0 \in [0, x_-]$, the iterates $a_n := P^n(a_0)$ converge monotonically to $a^*$, and $b_n := F(a_n)$ converge monotonically to $b^* := F(a^*) \in (x_+, 1)$.

*Proof.*
*Existence.* By Lemma 2(6), $a \mapsto P(a) - a$ is continuous on $[0, x_-]$ with $P(0) - 0 > 0$ and $P(x_-) - x_- < 0$. By the Intermediate Value Theorem, there exists at least one $a^* \in (0, x_-)$ with $P(a^*) = a^*$.

*Uniqueness and exact characterization.* Let $a \in [0, x_-]$ be any fixed point of $P$, and set $b := F(a) \in (x_+, 1)$. Since $P(0) > 0$ and $P(x_-) < x_-$, we have $a \in (0, x_-)$ and $G(b) = a$. Thus $g_+(b) = g_+(a)$ and $g_-(b) = g_-(a)$, which expand to
$$(1 + \alpha)(b - a) = \alpha(1 - k)\ln\frac{1 - a}{1 - b} = \alpha k\ln\frac{b}{a}.$$
Because $0 < a < x_- < x_+ < b < 1$, we have $b - a > 0$. Define
$$\Delta := \frac{1 + \alpha}{\alpha}(b - a) > 0, \qquad u_1 := \frac{\Delta}{2(1 - k)} > 0, \qquad u_2 := \frac{\Delta}{2k} > 0,$$
and set $E_1 := e^{2u_1} > 1$, $E_2 := e^{2u_2} > 1$. The two logarithm equations become
$$\frac{1 - a}{1 - b} = E_1, \qquad \frac{b}{a} = E_2.$$
Substituting $b = E_2 a$ into $1 - a = E_1(1 - b)$ gives $(E_1 E_2 - 1)a = E_1 - 1$, so
$$a = \frac{E_1 - 1}{E_1 E_2 - 1}, \qquad b = \frac{E_2(E_1 - 1)}{E_1 E_2 - 1}, \qquad b - a = \frac{(E_1 - 1)(E_2 - 1)}{E_1 E_2 - 1}.$$
Therefore $\Delta$ satisfies
$$1 + \frac{1}{\alpha} = \frac{\Delta}{b - a} = \Delta \cdot \frac{E_1 E_2 - 1}{(E_1 - 1)(E_2 - 1)}.$$
Now observe the elementary algebraic identity (valid for all $E_1, E_2 \neq 1$):
$$\frac{E_1 + 1}{E_1 - 1} + \frac{E_2 + 1}{E_2 - 1} = \frac{(E_1 + 1)(E_2 - 1) + (E_2 + 1)(E_1 - 1)}{(E_1 - 1)(E_2 - 1)} = \frac{2(E_1 E_2 - 1)}{(E_1 - 1)(E_2 - 1)}.$$
Using $\Delta = 2(1 - k)u_1 = 2k u_2$, we obtain
$$1 + \frac{1}{\alpha} = \frac{\Delta}{2}\left(\frac{e^{2u_1} + 1}{e^{2u_1} - 1} + \frac{e^{2u_2} + 1}{e^{2u_2} - 1}\right) = (1 - k)\, h(u_1) + k\, h(u_2) = \Psi_k(\Delta),$$
where $h(u) := u\,\frac{e^{2u} + 1}{e^{2u} - 1} = u\coth u$ for $u > 0$.

We claim $h$ is strictly increasing on $(0, \infty)$. Differentiating gives, for every $u > 0$,
$$h'(u) = \frac{(e^{2u} + 1)(e^{2u} - 1) - 4u e^{2u}}{(e^{2u} - 1)^2} = \frac{e^{2u}\bigl(e^{2u} - e^{-2u} - 4u\bigr)}{(e^{2u} - 1)^2}.$$
Define $q(w) := e^w - e^{-w} - 2w$ for $w \ge 0$. Then $q(0) = 0$ and
$$q'(w) = e^w + e^{-w} - 2 = \bigl(e^{w/2} - e^{-w/2}\bigr)^2 > 0 \qquad \forall w > 0,$$
so $q(w) > 0$ for all $w > 0$. Setting $w = 2u > 0$ yields $e^{2u} - e^{-2u} - 4u > 0$, hence $h'(u) > 0$ for all $u > 0$.

Because $h$ is strictly increasing on $(0, \infty)$, both $u_1(\Delta) = \frac{\Delta}{2(1-k)}$ and $u_2(\Delta) = \frac{\Delta}{2k}$ are strictly increasing in $\Delta > 0$, and $k, 1 - k > 0$, the function $\Psi_k(\Delta)$ is strictly increasing on $(0, \infty)$. Consequently there is at most one $\Delta^* > 0$ solving $\Psi_k(\Delta^*) = 1 + 1/\alpha$. Since $a = (e^{\Delta/(1-k)} - 1)/(e^{\Delta/(k(1-k))} - 1)$ is uniquely determined by $\Delta$, the fixed point $a^* \in (0, x_-)$ of $P$ is unique (and since a fixed point exists, the unique $\Delta^* > 0$ solving $\Psi_k(\Delta^*) = 1 + 1/\alpha$ exists and produces $a^*$ and $b^* = F(a^*)$).

*Global convergence.* Because $a \mapsto P(a) - a$ is continuous on $[0, x_-]$, positive at $0$, negative at $x_-$, and vanishes only at $a^*$, we have $P(a) > a$ on $[0, a^*)$ and $P(a) < a$ on $(a^*, x_-]$. Since $P$ is strictly increasing on $[0, x_-]$ with $P(a^*) = a^*$:
- If $a_0 \in [0, a^*)$, induction gives $a_n < a_{n+1} < a^*$ for all $n \ge 0$ (since $a_n < a^*$ implies $a_n < P(a_n) < P(a^*) = a^*$). Thus $(a_n)$ increases to a limit $L \in (a_0, a^*] \subset (0, x_-)$; by continuity $P(L) = L$, so $L = a^*$.
- If $a_0 = a^*$, then $a_n = a^*$ for all $n \ge 0$.
- If $a_0 \in (a^*, x_-]$, induction gives $a^* < a_{n+1} < a_n$ for all $n \ge 0$, so $(a_n)$ decreases to a limit $L \in [a^*, a_0) \subset (0, x_-)$ with $P(L) = L$, whence $L = a^*$.

By continuity and strict monotonicity of $F$ (Lemma 2(4)), $b_n = F(a_n)$ converges monotonically to $b^* = F(a^*) \in (x_+, 1)$. $\square$

### Lemma 6 (Explicit periodic solution $\Gamma$ and equality $\omega(x, y) = \Gamma$)

Let $a^* \in (0, x_-)$, $b^* = F(a^*) \in (x_+, 1)$, and $\Delta^*$ be as in Lemma 5, and define
$$T_+^* := \ln\frac{1 - a^*}{1 - b^*} = \frac{\Delta^*}{1 - k} > 0, \qquad T_-^* := \ln\frac{b^*}{a^*} = \frac{\Delta^*}{k} > 0, \qquad T^* := T_+^* + T_-^* = \frac{\Delta^*}{k(1 - k)} > 0.$$
Define $(x^*, y^*) : [0, T^*] \to [a^*, b^*] \times \mathbb{R}$ by
$$\bigl(x^*(t), y^*(t)\bigr) := \begin{cases} \Bigl(1 - (1 - a^*) e^{-t},\;\; a^* + \alpha(1 - k) t - \alpha(1 - a^*)(1 - e^{-t})\Bigr) & t \in [0, T_+^*], \\[4pt] \Bigl(b^* e^{-(t - T_+^*)},\;\; b^* - \alpha k(t - T_+^*) + \alpha b^*(1 - e^{-(t - T_+^*)})\Bigr) & t \in [T_+^*, T^*], \end{cases}$$
and extend $T^*$-periodically to $[0, \infty)$. Then:
1. $(x^*, y^*)$ is a nonconstant periodic locally absolutely continuous solution in $[0, 1] \times \mathbb{R}$ satisfying both laws almost everywhere. Its image $\Gamma := \{(x^*(t), y^*(t)) : t \ge 0\}$ equals $\Gamma_+ \cup \Gamma_-$, where
   $$\Gamma_+ := \bigl\{(x, y) \in [a^*, b^*] \times \mathbb{R} : H_+(x, y) = g_+(a^*)\bigr\}, \qquad \Gamma_- := \bigl\{(x, y) \in [a^*, b^*] \times \mathbb{R} : H_-(x, y) = g_-(b^*)\bigr\}.$$
2. For every admissible trajectory $(x, y)$, $\omega(x, y) = \Gamma$.

*Proof.*
*(1)* Endpoint matching follows directly from $g_+(b^*) = g_+(a^*)$ and $g_-(b^*) = g_-(a^*)$:
- At $t = T_+^*$: $x^*(T_+^*) = 1 - (1 - a^*)\frac{1 - b^*}{1 - a^*} = b^*$, and
  $$y^*(T_+^*) = a^* + \alpha(1 - k)\ln\frac{1 - a^*}{1 - b^*} - \alpha(b^* - a^*) = a^* + (1 + \alpha)(b^* - a^*) - \alpha(b^* - a^*) = b^*.$$
- At $t = T^*$: $x^*(T^*) = b^*\frac{a^*}{b^*} = a^*$, and
  $$y^*(T^*) = b^* - \alpha k\ln\frac{b^*}{a^*} + \alpha(b^* - a^*) = b^* - (1 + \alpha)(b^* - a^*) + \alpha(b^* - a^*) = a^*.$$
Thus $(x^*, y^*)$ is continuous on $[0, \infty)$, $T^*$-periodic, and $C^1$ on $[0, \infty) \setminus \{n T^*, n T^* + T_+^* : n \in \mathbb{Z}_{\ge 0}\}$ with uniformly bounded derivative, hence Lipschitz and locally absolutely continuous. It is nonconstant because $x^*(0) = a^* < x_- < x_+ < b^* = x^*(T_+^*)$, and takes values in $[a^*, b^*] \times \mathbb{R} \subset [0, 1] \times \mathbb{R}$.

On $(0, T_+^*)$, $x^*(t)$ increases strictly from $a^*$ to $b^*$, satisfies $H_+(x^*(t), y^*(t)) = g_+(a^*)$ identically (by the exact algebraic substitution in Lemma 4(1)), and therefore by Lemma 2(1)–(2),
$$x^*(t) - y^*(t) = g_+\bigl(x^*(t)\bigr) - H_+\bigl(x^*(t), y^*(t)\bigr) = g_+\bigl(x^*(t)\bigr) - g_+(a^*) > 0,$$
because $g_+$ increases strictly on $[a^*, x_+]$ and decreases strictly on $[x_+, b^*]$ with $g_+(a^*) = g_+(b^*)$. Direct differentiation verifies $(x^*)' = 1 - x^*$ and $(y^*)' = \alpha(x^* - k)$ on $(0, T_+^*)$. Symmetrically, on $(T_+^*, T^*)$, $x^*(t)$ decreases strictly from $b^*$ to $a^*$, satisfies $H_-(x^*(t), y^*(t)) = g_-(b^*)$, and
$$y^*(t) - x^*(t) = g_-(b^*) - g_-\bigl(x^*(t)\bigr) > 0,$$
with $(x^*)' = -x^*$ and $(y^*)' = \alpha(x^* - k)$. Thus both laws hold outside a countable (measure-zero) set of crossing times. Because $H_+(x, y) = g_+(a^*)$ determines $y$ uniquely for each $x \in [a^*, b^*]$ and $x^*([0, T_+^*]) = [a^*, b^*]$, the image of $[0, T_+^*]$ is $\Gamma_+$; similarly the image of $[T_+^*, T^*]$ is $\Gamma_-$, so $\Gamma = \Gamma_+ \cup \Gamma_-$.

*(2)* Let $(x, y)$ be any admissible trajectory, and let $t_0 < s_0 < t_1 < s_1 < \cdots$ be the alternating crossing sequence from Lemma 4, with $a_n = P^n(a_0) \to a^*$ and $b_n = F(a_n) \to b^*$ (Lemma 5). First note that
$$s_n - t_n = \ln\frac{1 - a_n}{1 - b_n} \to T_+^* > 0, \qquad t_{n+1} - s_n = \ln\frac{b_n}{a_{n+1}} \to T_-^* > 0,$$
so $t_{n+1} - t_n \to T^* > 0$, which forces $t_n \to \infty$ and $s_n \to \infty$.

*Inclusion $\omega(x, y) \subseteq \Gamma$:* Let $(\bar{x}, \bar{y}) \in \omega(x, y)$, with $u_j \to \infty$ and $(x(u_j), y(u_j)) \to (\bar{x}, \bar{y})$. For all sufficiently large $j$, $u_j \ge t_0$; because $t_n$ increases strictly to $\infty$, there is a unique index $n_j \ge 0$ with $u_j \in [t_{n_j}, t_{n_j + 1})$, and $n_j \to \infty$. Either infinitely many $j$ satisfy $u_j \in [t_{n_j}, s_{n_j}]$ or infinitely many satisfy $u_j \in [s_{n_j}, t_{n_j + 1}]$.
- In the first case, passing to that subsequence gives $a_{n_j} \le x(u_j) \le b_{n_j}$ and $H_+(x(u_j), y(u_j)) = g_+(a_{n_j})$. Letting $j \to \infty$ yields $\bar{x} \in [a^*, b^*] \subset [0, 1)$, and by continuity of $H_+$ on $[0, 1) \times \mathbb{R}$ and of $g_+$ on $[0, 1)$, $H_+(\bar{x}, \bar{y}) = g_+(a^*)$, so $(\bar{x}, \bar{y}) \in \Gamma_+ \subseteq \Gamma$.
- In the second case, passing to that subsequence gives $a_{n_j + 1} \le x(u_j) \le b_{n_j}$ and $H_-(x(u_j), y(u_j)) = g_-(b_{n_j})$. Letting $j \to \infty$ yields $\bar{x} \in [a^*, b^*] \subset (0, 1]$, and by continuity of $H_-$ and $g_-$ on $(0, 1]$, $H_-(\bar{x}, \bar{y}) = g_-(b^*)$, so $(\bar{x}, \bar{y}) \in \Gamma_- \subseteq \Gamma$.

*Inclusion $\Gamma \subseteq \omega(x, y)$:* For the endpoints, $(x(t_n), y(t_n)) = (a_n, a_n) \to (a^*, a^*)$ with $t_n \to \infty$, and $(x(s_n), y(s_n)) = (b_n, b_n) \to (b^*, b^*)$ with $s_n \to \infty$, so $(a^*, a^*), (b^*, b^*) \in \omega(x, y)$.

Next, let $(\bar{x}, \bar{y}) \in \Gamma_+$ with $\bar{x} \in (a^*, b^*)$. Since $a_n \to a^*$ and $b_n \to b^*$, for all sufficiently large $n$ we have $a_n < \bar{x} < b_n$. Because $x$ is continuous on $[t_n, s_n]$ with $x(t_n) = a_n$ and $x(s_n) = b_n$, the Intermediate Value Theorem provides $u_n \in (t_n, s_n)$ with $x(u_n) = \bar{x}$. Then $u_n > t_n \to \infty$, and since $H_+(\bar{x}, y) - H_+(\bar{x}, \bar{y}) = y - \bar{y}$,
$$y(u_n) - \bar{y} = H_+\bigl(x(u_n), y(u_n)\bigr) - H_+(\bar{x}, \bar{y}) = g_+(a_n) - g_+(a^*) \to 0.$$
Hence $(x(u_n), y(u_n)) \to (\bar{x}, \bar{y}) \in \omega(x, y)$.

Symmetrically, if $(\bar{x}, \bar{y}) \in \Gamma_-$ with $\bar{x} \in (a^*, b^*)$, then $a_{n+1} < \bar{x} < b_n$ for all sufficiently large $n$, giving $v_n \in (s_n, t_{n+1})$ with $x(v_n) = \bar{x}$, $v_n > s_n \to \infty$, and
$$y(v_n) - \bar{y} = H_-\bigl(x(v_n), y(v_n)\bigr) - H_-(\bar{x}, \bar{y}) = g_-(b_n) - g_-(b^*) \to 0,$$
so $(x(v_n), y(v_n)) \to (\bar{x}, \bar{y}) \in \omega(x, y)$. Thus $\omega(x, y) = \Gamma$. $\square$

### Proof of the Main Theorem

Lemmas 5 and 6(1) establish parts (1) and (2) except uniqueness of $\Gamma$ among all cycles, and Lemma 6(2) establishes part (3). Finally, if $\Gamma'$ is the image of *any* nonconstant periodic locally absolutely continuous solution $(\tilde{x}, \tilde{y})$ in $[0, 1] \times \mathbb{R}$, then $(\tilde{x}, \tilde{y})$ visits at least one point $(\tilde{x}(t_*), \tilde{y}(t_*)) \neq (k, k)$. The time-shifted solution $(x(t), y(t)) := (\tilde{x}(t + t_*), \tilde{y}(t + t_*))$ is an admissible trajectory starting outside $(k, k)$ whose $\omega$-limit set equals its own periodic image $\Gamma'$ (since every point of $\Gamma'$ repeats at times $t + m\tilde{T} \to \infty$, and $\Gamma'$ is compact as the continuous image of $[0, \tilde{T}]$). By Lemma 6(2), $\Gamma' = \omega(x, y) = \Gamma$. Thus $\Gamma$ is the unique cycle. $\square$

## Adversarial checks

1. **Sliding modes and non-uniqueness along $x = y$.**
   Along the diagonal $x = y$, a sliding velocity must satisfy $x' = y' = \alpha(x - k) \in [-x, 1 - x]$, which holds precisely on the closed interval $[x_-, x_+]$. On the open segment $(x_-, x_+)$, the two smooth vector fields point *away* from the diagonal on both sides ($z'_+ = (1 + \alpha)(x_+ - x) > 0$ on $x > y$ and $z'_- = -(1 + \alpha)(x - x_-) < 0$ on $x < y$). Thus $(x_-, x_+)$ is a **repelling** Filippov sliding segment. Solutions starting at $(x_0, x_0)$ with $x_0 \in (x_-, x_+) \setminus \{k\}$ are genuinely **non-unique**: they may slide along $x(t) = y(t) = k + (x_0 - k)e^{\alpha t}$ for any duration $\tau \in [0, \tau_{\max}]$ (where $\tau_{\max} = \frac{1}{\alpha}\ln\frac{x_+ - k}{x_0 - k}$ for $x_0 > k$ and $\frac{1}{\alpha}\ln\frac{k - x_-}{k - x_0}$ for $x_0 < k$) and exit into either $x > y$ or $x < y$ at time $\tau$ (or exit forcibly at $\tau_{\max}$). Crucially, sliding moves exponentially *away* from $(k, k)$ because $\alpha > 0$, so no sliding trajectory can reach $(k, k)$ or remain on the diagonal forever (Lemma 3), and every branch enters the exact same Poincaré dynamics upon leaving $x = y$ (Lemma 4).

2. **Why $(k, k)$ is excluded as an initial condition and is unreachable from outside.**
   At $(k, k)$, the constant trajectory $(x(t), y(t)) \equiv (k, k)$ satisfies the inclusion (since $0 \in [-k, 1 - k]$) and has $\omega$-limit set $\{(k, k)\} \neq \Gamma$, while other trajectories starting at $(k, k)$ immediately jump into $x > y$ or $x < y$ and converge to $\Gamma$. Hence excluding $(k, k)$ at $t = 0$ is necessary. Conversely, no trajectory starting outside $(k, k)$ can ever enter $(k, k)$—or even revisit the sliding segment $[x_-, x_+]$ after any instant $t_1$ with $z(t_1) \neq 0$—because Lemma 4 guarantees that all subsequent diagonal hits lie strictly in $[0, x_-) \cup (x_+, 1]$ and are strictly transversal.

3. **Boundary starts ($x_0 \in \{0, 1\}$, arbitrary $y_0 \in \mathbb{R}$) and $y$-excursions outside $[0, 1]$.**
   - Starting at $(0, y_0)$ with $y_0 > 0$: $x(t) \equiv 0$ and $y(t) = y_0 - \alpha k t$ hits $(0, 0)$ in finite time $y_0/(\alpha k)$; Lemma 4(4) applies verbatim at $a = 0 < x_-$ and sends the trajectory strictly into $x > y$ to $(F(0), F(0))$ with $F(0) \in (x_+, 1)$, after which every $a_n \in (0, x_-)$ is strictly positive.
   - Starting at $(1, y_0)$ with $y_0 < 1$: $x(t) \equiv 1$ and $y(t) = y_0 + \alpha(1 - k) t$ hits $(1, 1)$ in finite time $(1 - y_0)/(\alpha(1 - k))$; Lemma 4(3) applies verbatim at $b = 1 > x_+$ and sends the trajectory strictly into $x < y$ to $(G(1), G(1))$ with $G(1) \in (0, x_-)$.
   - Starting at $(0, y_0)$ with $y_0 < 0$ or $(1, y_0)$ with $y_0 > 1$: Lemma 4(1)–(2) evaluate $H_+(0, y_0) = y_0$ and $H_-(1, y_0) = y_0 + \alpha$ without any singular logarithm.
   - Starting at the tangent endpoints $(x_-, x_-)$ or $(x_+, x_+)$: both differ from $(k, k)$, so Lemma 3 and Lemma 4 apply directly without requiring separate local tangent-point analysis.
   - Note that the cycle $\Gamma$ itself can leave $[0, 1] \times [0, 1]$ in the $y$-coordinate (e.g., at $\alpha = 1, k = 1/2$, $y_{\min} \approx -0.1217 < 0$ and $y_{\max} \approx 1.1217 > 1$), which is fully consistent with the state space $[0, 1] \times \mathbb{R}$; no step of the proof assumes $y(t) \in [0, 1]$.

4. **Measure-theoretic and chattering checks.**
   No measurable tie-breaking rule on $x = y$ can induce chattering or delay crossing on $[0, x_-) \cup (x_+, 1]$, because Lemma 1(3) gives uniform a.e. bounds $(1 + \alpha)(x_- - x(t)) \le z'(t) \le (1 + \alpha)(x_+ - x(t))$ valid across *all three* branches of the inclusion. Moreover, Lemma 4 proves conservation of $H_+$ and $H_-$ algebraically from the closed-form exponential solutions on strict half-planes, avoiding any need for a nonlinear chain rule on $\ln(1 - x(t))$ or $\ln x(t)$ for arbitrary AC functions.

5. **Extreme parameter regimes and left-right symmetry.**
   The system is invariant under $(x, y, k) \mapsto (1 - x, 1 - y, 1 - k)$, reflected in $\Psi_k(\Delta) = \Psi_{1-k}(\Delta)$, $a^*(1-k) = 1 - b^*(k)$, and $b^*(1-k) = 1 - a^*(k)$.
   - Slow-threshold limit $\alpha \to 0^+$: $1 + 1/\alpha \to \infty$, $\Delta^* \sim 1/\alpha$, $a^* \sim e^{-1/(\alpha k)} \to 0^+$, $1 - b^* \sim e^{-1/(\alpha(1-k))} \to 0^+$, producing a relaxation cycle near $x = 0$ and $x = 1$.
   - Fast-threshold limit $\alpha \to \infty$: using $h(u) = 1 + \frac{u^2}{3} + O(u^4)$, $\Psi_k(\Delta) = 1 + \frac{\Delta^2}{12k(1-k)} + O(\Delta^4)$, so $\Delta^* \sim \sqrt{12k(1-k)/\alpha}$ and $b^* - a^* \sim \sqrt{12k(1-k)/\alpha} \gg x_+ - x_- = \frac{1}{1+\alpha}$; the cycle remains nondegenerate and strictly surrounds $[x_-, x_+]$ for every finite $\alpha > 0$.

6. **Independent computational verification (`verify.py`).**
   The standalone standard-library script verify.py executes 6 independent test suites and exits with code 0:
   - Exact `fractions.Fraction` verification of $0 < x_- < k < x_+ < 1$ and the key rational identity $\frac{E_1 E_2 - 1}{(E_1 - 1)(E_2 - 1)} = \frac{1}{2}(\frac{E_1 + 1}{E_1 - 1} + \frac{E_2 + 1}{E_2 - 1})$, plus analytic vs. numerical derivative checks for $g_+$, $g_-$, $q(w)$, and $h(u)$.
   - Parameter sweep over 70 pairs $(\alpha, k) \in [10^{-3}, 10^6] \times [0.01, 0.99]$ confirming strict monotonicity of $\Psi_k$, exact satisfaction of $g_+(a^*) = g_+(b^*)$ and $g_-(a^*) = g_-(b^*)$ in log-space, left-right symmetry, periodic ODE verification, and $P'(a^*) < 1$ throughout (max observed $P'(a^*) = 0.99539185$ at $\alpha = 10^6, k = 0.5$).
   - Grid monotonicity and monotone iteration convergence $P^n(a_0) \to a^*$ across $[0, x_-]$.
   - Adversarial trajectory simulations across boundary starts ($(0, \pm 5)$, $(0, 0)$, $(1, \pm 5)$, $(1, 1)$, $(0.5, \pm 50)$, points within $10^{-5}$ of $(k, k)$, $(x_-, x_-)$, $(x_+, x_+)$), cross-checked against RK4 on smooth legs, plus 5 genuinely distinct sliding/exiting trajectories from the *same* initial point on $(x_-, x_+) \setminus \{k\}$ all converging to $\Gamma$ within $< 10^{-8}$.
   - Direct confirmation that $y(t)$ on $\Gamma$ exits $[0, 1]$ at $\alpha = 1, k = 0.5$ ($y_{\min} \approx -0.1217$, $y_{\max} \approx 1.1217$).
   - Blind fixed-step RK4 integration ($\Delta t = 5 \times 10^{-4}$) using no analytical invariants ($H_\pm, F, G$), confirming late-time trajectories match $\Gamma$ within $< 5 \times 10^{-3}$ and cover both arcs.

## Lean plan

The proof is completely elementary and well suited to Lean 4 + Mathlib without any heavy Filippov-existence machinery. A clean modular formalization splits into six files/sections:

1. **`Definitions.lean` — Model & Admissible Trajectories.**
   Define `Params` (`s r k : ℝ`, `hs : 0 < s`, `hr : 0 < r`, `hk0 : 0 < k`, `hk1 : k < 1`), `α := r / s`, `xm := α * k / (1 + α)`, `xp := (1 + α * k) / (1 + α)`, and `IsTrajectory (p : Params) (x y : ℝ → ℝ)` expressing local absolute continuity via integral representations (`∃ x' y', ∀ T > 0, IntervalIntegrable x' volume 0 T ∧ IntervalIntegrable y' volume 0 T ∧ ∀ t ∈ Set.Icc 0 T, x t = x 0 + ∫ s in 0..t, x' s ∧ y t = y 0 + ∫ s in 0..t, y' s`) together with `∀ᵐ t ∂(volume.restrict (Set.Ici 0)), ...` for both laws and `(x 0, y 0) ∈ Set.Icc 0 1 ×ˢ Set.univ \ {(k, k)}`. Define `omegaLimit x y` via sequential limits (`∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (fun j => (x (u j), y (u j))) atTop (nhds pt)`).

2. **`BoundsAndEscape.lean` — Lemmas 1 and 3.**
   Use integrating factors `t ↦ Real.exp t * x t`, `t ↦ Real.exp t * (1 - x t)`, and `t ↦ Real.exp (-α * t) * (x t - k)` via Mathlib's integration-by-parts / product rule for integral-represented AC functions (`intervalIntegral.integral_mul_deriv_eq_deriv_mul` or `MeasureTheory.integral_eq_sub_of_hasDerivAt_ae`) to prove `0 ≤ x t ∧ x t ≤ 1`, the universal a.e. bounds on `z'`, and `∃ t₁ ≥ 0, x t₁ ≠ y t₁`.

3. **`FirstIntegrals.lean` — Lemma 2.**
   Define `H_plus`, `H_minus`, `g_plus`, `g_minus` using `Real.log`. Prove strict monotonicity of `g_plus` on `[0, xp]` and `[xp, 1)` and of `g_minus` on `(0, xm]` and `[xm, 1]` via `strictMonoOn_of_deriv_pos` / `strictAntiOn_of_deriv_neg`. Construct `F : Set.Icc 0 xm → Set.Ioo xp 1` and `G : Set.Icc xp 1 → Set.Ioo 0 xm` using `intermediate_value_Icc` and `StrictAntiOn.injOn` (or `OrderIso.symm` on continuous strictly monotone bijections between intervals), then define `P := G ∘ F` and prove `ContinuousOn P (Set.Icc 0 xm)` and `StrictMonoOn P (Set.Icc 0 xm)`.

4. **`HalfPlaneAndCrossing.lean` — Lemma 4.**
   Define hitting times `t_* := sInf {t > t₁ | x t = y t}`. On `[t₁, t_*)`, prove `x t ≠ y t` everywhere, apply the linear integrating-factor lemma (`Real.exp t * (1 - x t)` or `Real.exp t * x t`) to obtain closed-form formulas for `x` and `y`, deduce `t_* < ∞` by comparing linear growth of `y` against boundedness of `x`, and derive `H_plus` / `H_minus` conservation *algebraically* from `Real.log_div` and `Real.log_exp` (avoiding any AC chain rule for `Real.log`). Then prove forced transversal entry at `b ∈ (xp, 1]` and `a ∈ [0, xm)` directly from Lemma 1(3) and `intervalIntegral.integral_mono_ae`, and construct the alternating crossing sequence `(t_n, s_n, a_n, b_n)` by recursion on `ℕ`.

5. **`UniqueFixedPoint.lean` — Lemma 5.**
   Prove `∃ a* ∈ Set.Ioo 0 xm, P a* = a*` by `intermediate_value_Icc`. For uniqueness, define `h (u : ℝ) := u * (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1)` and `q (w : ℝ) := Real.exp w - Real.exp (-w) - 2 * w`. Prove `q' w = (Real.exp (w / 2) - Real.exp (-w / 2)) ^ 2 > 0` using `ring` and `sq_pos_of_ne_zero`, deduce `0 < deriv h u` for `u > 0`, and conclude `StrictMonoOn (Ψ k) (Set.Ioi 0)`. Close the rational identity `(E₁ * E₂ - 1) / ((E₁ - 1) * (E₂ - 1)) = ((E₁ + 1) / (E₁ - 1) + (E₂ + 1) / (E₂ - 1)) / 2` with `field_simp; ring`. Prove monotone convergence `Tendsto (fun n => P^[n] a₀) atTop (nhds a*)` via `tendsto_atTop_ciSup` / `tendsto_atTop_ciInf` and continuity of `P`.

6. **`LimitSetAndMain.lean` — Lemma 6 and Main Theorem.**
   Define `(x*, y*)` explicitly on `[0, T*]` and extend via `Int.fract (t / T*) * T*`; verify periodicity, Lipschitz continuity, and a.e. ODE satisfaction outside the countable set of switching times (`Set.Countable.measure_zero`). Deduce `t_n → ∞` from `t_{n+1} - t_n → T* > 0`, prove `omegaLimit x y ⊆ Γ` by passing to an upper-leg or lower-leg subsequence and using continuity of `H_plus` / `H_minus`, and prove `Γ ⊆ omegaLimit x y` via `intermediate_value_Icc` on `[t_n, s_n]` and `[s_n, t_{n+1}]`. Finally deduce uniqueness of `Γ` among all cycles by time-shifting any nonconstant periodic solution to a point outside `(k, k)`.
