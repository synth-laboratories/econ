# FE277 · Marking key

**Total: 12 points** (2 points per question) for grading a blind reader's responses to [exercise.md](../exercise.md) based solely on [one-pager.md](../one-pager.md).

---

## Question 1 · Model, forward invariance, and exclusion of $(k, k)$ (2 pts)

**Reference answer.**
- Laws: $y' = \alpha(x - k)$ with $\alpha = r/s > 0$, and $x' = 1 - x$ ($x > y$), $x' \in [-x, 1 - x]$ ($x = y$), $x' = -x$ ($x < y$) a.e., with no fixed tie-breaking rule on $x = y$. Thresholds $x_- = \frac{\alpha k}{1 + \alpha}$ and $x_+ = \frac{1 + \alpha k}{1 + \alpha}$ satisfy $0 < x_- < k < x_+ < 1$.
- Forward invariance: since $-x \le 1 - x$, all three branches satisfy $-x \le x' \le 1 - x$ a.e.; hence $(e^t x)' = e^t(x' + x) \ge 0$ a.e. and $(e^t(1 - x))' = e^t(1 - x - x') \ge 0$ a.e., giving $0 \le x(t) \le 1$ for all $t \ge 0$ from $x(0) \in [0, 1]$. No such restoring bound restricts $y(t)$ to $[0, 1]$ (indeed $\Gamma$ itself can exit $[0, 1]$ in $y$, e.g., at $\alpha = 1, k = 1/2$).
- Exclusion of $(k, k)$: the constant trajectory $(x(t), y(t)) \equiv (k, k)$ satisfies $y' = 0 = \alpha(k - k)$ and $x' = 0 \in [-k, 1 - k]$, so it is admissible and has $\omega$-limit set $\{(k, k)\} \neq \Gamma$.

**Rubric.**
- **2 pts:** Correct laws and definitions of $\alpha, x_-, x_+$, rigorous integrating-factor proof (or equivalent differential-inequality proof) of $x(t) \in [0, 1]$, acknowledgment that $y(t)$ is unrestricted in $\mathbb{R}$, and exact reason $(k, k)$ must be excluded.
- **1 pt:** Correct model and exclusion of $(k, k)$, but informal/incomplete proof of forward invariance of $x \in [0, 1]$ or missing $x_\pm$ definitions.
- **0 pts:** Misstates the differential inclusion, claims $y(t) \in [0, 1]$, or fails to justify excluding $(k, k)$.

---

## Question 2 · Repelling sliding segment and global diagonal escape (2 pts)

**Reference answer.**
- Repelling sliding & non-uniqueness: on $x = y$, sliding velocity $x' = y' = \alpha(x - k)$ lies in $[-x, 1 - x]$ precisely on $[x_-, x_+]$. On $(x_-, x_+)$, the two smooth half-plane vector fields point *away* from the diagonal ($z' > 0$ on $x > y$ and $z' < 0$ on $x < y$), making $[x_-, x_+]$ a repelling Filippov sliding segment. Hence solutions starting at $(x_0, x_0)$ with $x_0 \in (x_-, x_+) \setminus \{k\}$ are genuinely non-unique: they can slide along $x(t) = y(t) = k + (x_0 - k)e^{\alpha t}$ for any admissible duration and then exit into either half-plane.
- Global contradiction escape: to show $\exists t_1 \ge 0$ with $z(t_1) \neq 0$, suppose for contradiction that $z(t) = 0$ for *all* $t \ge 0$. Then $x \equiv y$ everywhere, so $x' = y' = \alpha(x - k)$ a.e. Integrating $e^{-\alpha t}(x - k)$ gives $x(t) - k = (x(0) - k)e^{\alpha t}$ for all $t \ge 0$. Since $x(0) \neq k$ and $\alpha > 0$, $|x(t) - k| \to \infty$, contradicting $x(t) \in [0, 1]$.
- Why this beats chattering and prevents hitting $(k, k)$: negating $z \equiv 0$ globally needs no selection rule and no topological/measure regularity of $\{z = 0\}$; even if $\{z = 0\}$ is a Cantor set, as long as it is not all of $[0, \infty)$ there exists $t_1 \ge 0$ with $z(t_1) \neq 0$, after which half-plane dynamics force every subsequent diagonal hit strictly outside $[x_-, x_+]$ (so neither $(k, k)$ nor $[x_-, x_+]$ can ever be reached).

**Rubric.**
- **2 pts:** Explains both why $[x_-, x_+]$ is repelling/non-unique and the exact global contradiction $x(t) - k = (x(0) - k)e^{\alpha t}$ violating $x \in [0, 1]$, explicitly noting why this bypasses selection rules, chattering/Cantor zero sets, and reaching $(k, k)$.
- **1 pt:** Gives the exponential-escape argument on $x = y$ but omits either the repelling/non-uniqueness geometry of $[x_-, x_+]$ or the explanation of why arbitrary tie-breaking/chattering is ruled out.
- **0 pts:** Assumes a fixed selection rule on $x = y$, claims solutions on $(x_-, x_+)$ are unique, or gives an invalid local argument that breaks on Cantor zero sets.

---

## Question 3 · First integrals, Poincaré map $P$, and forced transversal crossings (2 pts)

**Reference answer.**
- First integrals & diagonal functions: $H_+(x, y) = y + \alpha x + \alpha(1 - k)\ln(1 - x)$ on $[0, 1) \times \mathbb{R}$, $H_-(x, y) = y + \alpha x - \alpha k\ln x$ on $(0, 1] \times \mathbb{R}$, and $g_\pm(x) = H_\pm(x, x)$, with $g_+(x) - H_+(x, y) = z$ and $H_-(x, y) - g_-(x) = -z$.
- Monotonicity & Poincaré map: $g_+'(x) = \frac{(1 + \alpha)(x_+ - x)}{1 - x}$ (strictly increasing on $[0, x_+]$, strictly decreasing on $[x_+, 1)$ to $-\infty$) and $g_-'(x) = \frac{(1 + \alpha)(x - x_-)}{x}$ (strictly decreasing from $+\infty$ on $(0, x_-]$, strictly increasing on $[x_-, 1]$). Since $x_- < x_+$, $g_+(F(a)) = g_+(a)$ defines a continuous strictly decreasing $F : [0, x_-] \to (x_+, 1)$, and $g_-(G(b)) = g_-(b)$ defines a continuous strictly decreasing $G : [x_+, 1] \to (0, x_-)$. Thus $P = G \circ F : [0, x_-] \to (0, x_-)$ is continuous and strictly increasing with $P(0) > 0$ and $P(x_-) < x_-$.
- Finite return, boundary safety, and forced crossings: on $z > 0$ ($z < 0$), exact integration gives exponential $x(t)$ and linear drift $+\alpha(1 - k)(t - t_1)$ (resp. $-\alpha k(t - t_1)$) in $y(t)$, which against $x \in [0, 1]$ forces $t_* < \infty$. For $x(t_1) < 1$ (resp. $> 0$), algebraic substitution of $t - t_1$ conserves $H_+$ (resp. $H_-$) without an AC chain rule for $\ln$, and $g_+(x(t_*)) = g_+(x(t_1)) - z(t_1) < g_+(x(t_1))$ (resp. $g_-(x(t_*)) > g_-(x(t_1))$) forces $x(t_*) \in (x_+, 1)$ (resp. $(0, x_-)$). Boundary starts $x(t_1) = 1$ (on $z > 0$) or $x(t_1) = 0$ (on $z < 0$) stay at $x \equiv 1$ or $x \equiv 0$ until hitting $(1, 1) \in (x_+, 1]$ or $(0, 0) \in [0, x_-)$ without evaluating singular logarithms. At any hit $b \in (x_+, 1]$ (resp. $a \in [0, x_-)$), the universal bound $(1 + \alpha)(x_- - x) \le z' \le (1 + \alpha)(x_+ - x)$ forces $z' < 0$ (resp. $z' > 0$) on a right neighborhood regardless of tie-breaking, yielding strictly transversal alternating crossings.

**Rubric.**
- **2 pts:** Correctly states $H_\pm, g_\pm$, derives $F, G, P$ (including strict monotonicity and $P(0) > 0, P(x_-) < x_-$), proves finite return and algebraic conservation/boundary safety at $x \in \{0, 1\}$, and cites the universal $z'$ bounds for forced transversal crossings under arbitrary tie-breaking.
- **1 pt:** Correctly sets up $H_\pm, g_\pm, P$ and finite return, but omits either boundary handling at $x \in \{0, 1\}$ or why transversal crossing holds under arbitrary tie-breaking.
- **0 pts:** Wrong first integrals/signs, claims $P$ is decreasing, or omits the mechanism forcing finite return and transversal crossing.

---

## Question 4 · Reduction to $\Psi_k(\Delta) = 1 + 1/\alpha$, uniqueness, and monotone convergence (2 pts)

**Reference answer.**
- Derivation of $\Psi_k(\Delta) = 1 + 1/\alpha$: at a fixed point $a \in (0, x_-)$ with $b = F(a) \in (x_+, 1)$, $g_+(b) = g_+(a)$ and $g_-(b) = g_-(a)$ give $(1 + \alpha)(b - a) = \alpha(1 - k)\ln\frac{1 - a}{1 - b} = \alpha k\ln\frac{b}{a}$. Defining $\Delta = \frac{1 + \alpha}{\alpha}(b - a) > 0$, $u_1 = \frac{\Delta}{2(1 - k)}$, $u_2 = \frac{\Delta}{2k}$, $E_1 = e^{2u_1}$, $E_2 = e^{2u_2}$ yields $\frac{1 - a}{1 - b} = E_1$ and $\frac{b}{a} = E_2$, hence $a = \frac{E_1 - 1}{E_1 E_2 - 1}$, $b = \frac{E_2(E_1 - 1)}{E_1 E_2 - 1}$, and $b - a = \frac{(E_1 - 1)(E_2 - 1)}{E_1 E_2 - 1}$. Using $\frac{2(E_1 E_2 - 1)}{(E_1 - 1)(E_2 - 1)} = \frac{E_1 + 1}{E_1 - 1} + \frac{E_2 + 1}{E_2 - 1}$ converts $\frac{\Delta}{b - a} = 1 + \frac{1}{\alpha}$ into $\Psi_k(\Delta) = (1 - k)h(u_1) + k h(u_2) = 1 + \frac{1}{\alpha}$ where $h(u) = u\frac{e^{2u} + 1}{e^{2u} - 1}$.
- Strict monotonicity & uniqueness: $h'(u) = \frac{e^{2u}(e^{2u} - e^{-2u} - 4u)}{(e^{2u} - 1)^2} = \frac{e^{2u} q(2u)}{(e^{2u} - 1)^2}$ where $q(w) = e^w - e^{-w} - 2w$ has $q(0) = 0$ and $q'(w) = (e^{w/2} - e^{-w/2})^2 > 0$ for $w > 0$; thus $h'(u) > 0$, so $\Psi_k$ is strictly increasing on $(0, \infty)$. Since IVT on $P(a) - a$ gives existence, $\Delta^*$ and $a^*$ are unique.
- Monotone convergence: $P(a) - a$ is continuous, positive at $0$, negative at $x_-$, and vanishes only at $a^*$, so $P(a) > a$ on $[0, a^*)$ and $P(a) < a$ on $(a^*, x_-]$. Because $P$ is strictly increasing with $P(a^*) = a^*$, iterates $a_n = P^n(a_0)$ increase monotonically to a fixed point (hence $a^*$) if $a_0 < a^*$, stay constant if $a_0 = a^*$, and decrease monotonically to $a^*$ if $a_0 > a^*$.

**Rubric.**
- **2 pts:** Complete algebraic derivation of $\Psi_k(\Delta) = 1 + 1/\alpha$, rigorous proof that $h'(u) > 0$ (via $q$ or an equivalent valid proof of $(u\coth u)' > 0$), and complete monotone-convergence argument for $P^n(a_0) \to a^*$.
- **1 pt:** Correctly derives $\Psi_k(\Delta) = 1 + 1/\alpha$ and states monotone convergence, but omits or leaves unproved either $h' > 0$ or the sign/monotonicity argument for $P^n(a_0) \to a^*$.
- **0 pts:** Fails to derive $\Psi_k$, asserts uniqueness without monotonicity of $h$, or claims contraction ($|P'| < 1$) without proof.

---

## Question 5 · Explicit cycle $\Gamma$, $\omega$-limit set equality, and cycle uniqueness (2 pts)

**Reference answer.**
- Explicit periodic solution and periods: $T_+^* = \ln\frac{1 - a^*}{1 - b^*} = \frac{\Delta^*}{1 - k}$, $T_-^* = \ln\frac{b^*}{a^*} = \frac{\Delta^*}{k}$, and $T^* = T_+^* + T_-^* = \frac{\Delta^*}{k(1 - k)}$. Concatenating the upper leg on $[0, T_+^*]$ and lower leg on $[T_+^*, T^*]$ and extending $T^*$-periodically gives a piecewise-$C^1$ (hence locally AC) nonconstant periodic solution $(x^*, y^*)$ tracing $\Gamma = \Gamma_+ \cup \Gamma_-$.
- Both inclusions for $\omega(x, y) = \Gamma$: since $s_n - t_n \to T_+^* > 0$ and $t_{n+1} - s_n \to T_-^* > 0$, crossing times satisfy $t_n, s_n \to \infty$.
  - $\omega(x, y) \subseteq \Gamma$: any $u_j \to \infty$ lies infinitely often in upper legs $[t_{n_j}, s_{n_j}]$ or lower legs $[s_{n_j}, t_{n_j + 1}]$; passing to that subsequence and taking limits in $H_+(x(u_j), y(u_j)) = g_+(a_{n_j})$ (or $H_- = g_-(b_{n_j})$) using continuity on $[a^*, b^*] \subset (0, 1)$ puts the limit in $\Gamma_+$ or $\Gamma_-$.
  - $\Gamma \subseteq \omega(x, y)$: $(x(t_n), y(t_n)) = (a_n, a_n) \to (a^*, a^*)$ and $(x(s_n), y(s_n)) = (b_n, b_n) \to (b^*, b^*)$; for any interior point $(\bar{x}, \bar{y}) \in \Gamma_+$ with $\bar{x} \in (a^*, b^*)$, once $a_n < \bar{x} < b_n$, IVT gives $u_n \in (t_n, s_n)$ with $x(u_n) = \bar{x}$, and linearity of $H_+$ in $y$ yields $y(u_n) - \bar{y} = g_+(a_n) - g_+(a^*) \to 0$ (symmetrically on $\Gamma_-$).
- Uniqueness of $\Gamma$: any nonconstant periodic solution $(\tilde{x}, \tilde{y})$ visits some point $\neq (k, k)$; time-shifting to that instant produces an admissible trajectory starting outside $(k, k)$ whose $\omega$-limit set equals its compact periodic image $\Gamma'$, forcing $\Gamma' = \omega = \Gamma$.

**Rubric.**
- **2 pts:** Exact formulas for $T_+^*, T_-^*, T^*$, complete arguments for both $\omega(x, y) \subseteq \Gamma$ and $\Gamma \subseteq \omega(x, y)$ (including $t_n, s_n \to \infty$), and exact time-shift proof of cycle uniqueness.
- **1 pt:** Correct periods and cycle uniqueness, or correct inclusions, but omits one inclusion direction, omits $t_n \to \infty$, or omits the time-shift argument for uniqueness.
- **0 pts:** Missing period formulas and fails to establish $\omega(x, y) = \Gamma$ or uniqueness of $\Gamma$.

---

## Question 6 · Counterfactual: boundary target $k = 1$ (2 pts)

**Reference answer.**
- **What survives:**
  - $x_- = \frac{\alpha}{1 + \alpha} \in (0, 1)$ remains strictly inside $(0, 1)$, while $x_+ = \frac{1 + \alpha}{1 + \alpha} = 1 = k$ collapses onto the right boundary.
  - Lemma 1 survives verbatim: $x(t) \in [0, 1]$ is forward invariant and $(1 + \alpha)(x_- - x) \le z' \le (1 + \alpha)(1 - x)$ a.e.
  - Lemma 3 (diagonal escape) survives for every initial point in $[0, 1] \times \mathbb{R} \setminus \{(1, 1)\}$: $z \equiv 0$ still forces $x(t) - 1 = (x(0) - 1)e^{\alpha t} \to -\infty$ (since $x(0) < 1$ and $\alpha > 0$), violating $x(t) \ge 0$.
  - Lower half-plane mechanics survive: $g_-(x) = (1 + \alpha)x - \alpha\ln x$ retains its minimum at $x_- \in (0, 1)$, every trajectory entering $z < 0$ still hits the diagonal in finite time in $[0, x_-)$ (since $y' \to -\alpha < 0$), and any hit in $[0, x_-)$ is forced strictly into $z > 0$ by $z' \ge (1 + \alpha)(x_- - x) > 0$.
- **Where and why the proof breaks down (upper half-plane $x > y$):**
  - Because $1 - k = 0$, the strict gap $x_+ < 1$ disappears ($x_+ = 1$).
  - In Lemma 2, $H_+(x, y) = y + \alpha x$ loses its logarithmic term $\alpha(1 - k)\ln(1 - x)$, so $g_+(x) = (1 + \alpha)x$ is strictly increasing on all of $[0, 1]$ and never turns downward; hence the upper half-return map $F$ (and thus $P = G \circ F$) **does not exist**.
  - In Lemma 4(1), the linear upward drift $\alpha(1 - k)(t - t_1)$ in $y(t)$ vanishes identically. On $z > 0$ from any $(x_1, y_1)$ with $x_1 > y_1$, the exact solution is
    $$1 - x(t) = (1 - x_1)e^{-(t - t_1)}, \qquad y(t) = y_1 - \alpha(1 - x_1)\bigl(1 - e^{-(t - t_1)}\bigr),$$
    which yields
    $$z(t) = x(t) - y(t) = z(t_1) + (1 + \alpha)(1 - x_1)\bigl(1 - e^{-(t - t_1)}\bigr) \ge z(t_1) > 0 \qquad \forall t \ge t_1.$$
    Consequently $t_* = \infty$: once a trajectory enters $z > 0$, it **never returns to the diagonal**.
- **Global outcome (cycles and $\omega$-limit sets):**
  - Every point $(1, y_\infty)$ with $y_\infty < 1$ is a steady state ($x' = 1 - 1 = 0$, $y' = \alpha(1 - 1) = 0$).
  - Every admissible trajectory starting in $[0, 1] \times \mathbb{R} \setminus \{(1, 1)\}$ eventually enters (or starts in) $z > 0$ and converges monotonically to a **single equilibrium point** $(1, y_\infty)$ with $y_\infty = y_1 - \alpha(1 - x_1) = H_+(x_1, y_1) - \alpha < 1$, which depends on the initial condition (and, on the sliding segment $(x_-, 1)$, even on the tie-breaking branch).
  - **No cycle exists:** by the same time-shift argument, any nonconstant periodic solution would visit a point $\neq (1, 1)$ and therefore converge to a singleton $\{(1, y_\infty)\}$, contradicting nonconstancy. There is neither a cycle nor a common $\omega$-limit set.

**Rubric.**
- **2 pts:** Correctly identifies what survives ($x_- \in (0, 1)$, $x_+ = 1$, forward invariance, diagonal escape, lower-leg finite return and forced entry into $z > 0$), pinpoints the exact upper-leg breakdown ($1 - k = 0$ removes both the $\ln(1 - x)$ term in $H_+$/unimodality of $g_+$ and the linear drift in $y$, yielding $z(t) \ge z(t_1) > 0$ so $t_* = \infty$ and $F$ does not exist), and correctly concludes that **no cycle exists** and every trajectory converges to an initial-condition-dependent singleton equilibrium $(1, y_\infty)$ with $y_\infty < 1$.
- **1 pt:** Correctly identifies that the upper leg never returns to $x = y$ (or $F$ fails) and that no cycle exists, but either omits the surviving pieces (e.g., incorrectly claims diagonal escape or lower-leg return also fails) or omits the exact limit behavior on $\{1\} \times (-\infty, 1)$ (e.g., claims all trajectories converge to $(1, 1)$ or that $y \to -\infty$).
- **0 pts:** Claims a cycle still exists, claims trajectories diverge in $y$, or fails to locate the breakdown in $1 - k = 0$ / Lemma 4(1).

---

## Grading summary

- **11–12 pts:** Full mastery of both the proof architecture and its sharp boundary dependence.
- **8–10 pts:** Core proof understood, with minor gaps in boundary/regularity details or the counterfactual.
- **< 8 pts:** Substantial gap in the proof mechanism; revise [one-pager.md](../one-pager.md) if a blind reader missed an unstated step.

[One-pager](../one-pager.md) · [Summary](../summary.md) · [Exercise](../exercise.md) · [Decision](decision.md) · [Scope review](scope.md) · [Prior work](prior.md)
