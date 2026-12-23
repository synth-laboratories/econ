# Supplied mathematical argument

These are scoped notes provided for rederivation. The submission must independently check all calculations and justify any corrections.

## Statement

### Primitives and Feasible Mechanisms
- Type and marginal-allocation space: $S := [0,1]^2$, endowed with its Borel $\sigma$-algebra and two-dimensional Lebesgue measure. Types are written $\theta = (\theta_1, \theta_2) \in S$.
- A **direct mechanism** is a pair of Borel-measurable maps $x = (x_1, x_2) : S \to S$ and $t : S \to [0, \infty)$ satisfying, for every $\theta \in S$ and every report $r \in S$:
  - **Incentive compatibility (IC):** $\theta \cdot x(\theta) - t(\theta) \ge \theta \cdot x(r) - t(r)$ (weak inequalities everywhere, including at ties).
  - **Individual rationality (IR):** $\theta \cdot x(\theta) - t(\theta) \ge 0$.
- Denote by $\mathcal{M}$ the set of all such IC, IR Borel direct mechanisms $(x, t)$ (allowing randomized allocations $x(\theta) \in [0,1]^2$).
- **Menu size:** For $(x, t) \in \mathcal{M}$, define its menu size as
  $$\operatorname{MenuSize}(x, t) := \left|\big\{(x(\theta), t(\theta)) : \theta \in S\big\} \cup \{((0,0), 0)\}\right| \in \mathbb{Z}_{\ge 1} \cup \{\infty\}.$$
- **Density space and norm:** Let $D$ be the set of functions $g : S \to [0, \infty)$ such that $\iint_S g(\theta)\,d\theta = 1$, $g$ is $C^1$ on the interior $(0,1)^2$, and $g, \partial_1 g, \partial_2 g$ extend continuously to all of $S$ (we denote these continuous extensions by $g, \partial_1 g, \partial_2 g$). Coordinates of $\theta$ may be dependent. Equip the linear span of $D$ with the $C^1$ norm
  $$\|h\| := \sup_{\theta \in S} |h(\theta)| + \sup_{\theta \in S} |\partial_1 h(\theta)| + \sup_{\theta \in S} |\partial_2 h(\theta)|.$$
- **Objective and solution concept:** For $g \in D$, the monopolist's expected revenue from $(x, t) \in \mathcal{M}$ is
  $$\operatorname{Rev}_g(x, t) := \iint_S t(\theta)\,g(\theta)\,d\theta.$$
  A mechanism $(x^*, t^*) \in \mathcal{M}$ is an **exact revenue maximizer** for $g$ if $\operatorname{Rev}_g(x^*, t^*) \ge \operatorname{Rev}_g(x, t)$ for all $(x, t) \in \mathcal{M}$.

### Target Question and Refuted Statement
The question asks whether the following universally quantified statement holds:
$$\forall k \in \mathbb{Z}_{\ge 1},\; \forall f \in D,\; \forall \varepsilon > 0,\; \exists g \in D \text{ with } \|g - f\| < \varepsilon \text{ such that } \forall (x^*, t^*) \in \operatorname*{argmax}_{\mathcal{M}} \operatorname{Rev}_g,\; \operatorname{MenuSize}(x^*, t^*) > k.$$

We **disprove** this statement by proving its negation:
$$\exists k \in \mathbb{Z}_{\ge 1},\; \exists f \in D,\; \exists \varepsilon > 0,\; \forall g \in D,\; \|g - f\| < \varepsilon \implies \exists (x^*, t^*) \in \operatorname*{argmax}_{\mathcal{M}} \operatorname{Rev}_g \text{ with } \operatorname{MenuSize}(x^*, t^*) \le k.$$
Specifically, this holds with $k = 2$ (hence for every integer $k \ge 2$), $f(\theta_1, \theta_2) = 45/(1 + 4\theta_1 + 4\theta_2)^3 \in D$, and $\varepsilon = 1/2000$.

## Argument

The proof proceeds in five self-contained lemmas. For every $g \in D$, define the continuous function $h_g : S \to \mathbb{R}$ by
$$h_g(\theta_1, \theta_2) := 3 g(\theta_1, \theta_2) + \theta_1\,\partial_1 g(\theta_1, \theta_2) + \theta_2\,\partial_2 g(\theta_1, \theta_2).$$

### Lemma 1 (One-dimensional $C^1$ regularity of densities in $D$)
*For every $g \in D$ and every $\theta_2 \in [0,1]$, the slice $\theta_1 \mapsto g(\theta_1, \theta_2)$ belongs to $C^1([0,1])$ with derivative $\partial_1 g(\theta_1, \theta_2)$. Symmetrically, for every $\theta_1 \in [0,1]$, $\theta_2 \mapsto g(\theta_1, \theta_2)$ belongs to $C^1([0,1])$ with derivative $\partial_2 g(\theta_1, \theta_2)$. Moreover,*
$$\iint_S h_g(\theta_1, \theta_2)\,d\theta_1\,d\theta_2 = 1 + \int_0^1 g(1, \theta_2)\,d\theta_2 + \int_0^1 g(\theta_1, 1)\,d\theta_1.$$

**Proof.** Fix $\theta_2 \in (0, 1)$. On every compact subinterval $[a, b] \subset (0, 1)$, the segment $[a, b] \times \{\theta_2\}$ lies in $(0, 1)^2$, where $g$ is $C^1$. By the one-dimensional Fundamental Theorem of Calculus (FTC),
$$g(b, \theta_2) - g(a, \theta_2) = \int_a^b \partial_1 g(s, \theta_2)\,ds.$$
Since $g$ and $\partial_1 g$ extend continuously to compact $S$, letting $a \to s_1$ and $b \to s_2$ yields
$$g(s_2, \theta_2) - g(s_1, \theta_2) = \int_{s_1}^{s_2} \partial_1 g(s, \theta_2)\,ds \qquad \forall\, 0 \le s_1 \le s_2 \le 1,\; \forall\, \theta_2 \in (0, 1).$$
For $\theta_2 \in \{0, 1\}$, letting $\theta_2' \to \theta_2$ from $(0, 1)$ and invoking uniform continuity of $g$ and $\partial_1 g$ on $S$ preserves the same integral identity. Hence $\theta_1 \mapsto g(\theta_1, \theta_2)$ is $C^1([0,1])$ with derivative $\partial_1 g(\theta_1, \theta_2)$ for every $\theta_2 \in [0, 1]$. The $\theta_2$-slice statement is symmetric.

Applying FTC to $\theta_1 \mapsto \theta_1 g(\theta_1, \theta_2)$ (whose derivative is $g(\theta_1, \theta_2) + \theta_1 \partial_1 g(\theta_1, \theta_2)$) and integrating over $\theta_2 \in [0, 1]$ gives
$$\iint_S \big(g(\theta_1, \theta_2) + \theta_1 \partial_1 g(\theta_1, \theta_2)\big)\,d\theta_1\,d\theta_2 = \int_0^1 \Big[\theta_1 g(\theta_1, \theta_2)\Big]_{\theta_1=0}^{\theta_1=1}\,d\theta_2 = \int_0^1 g(1, \theta_2)\,d\theta_2.$$
Symmetrically $\iint_S (g + \theta_2 \partial_2 g)\,d\theta_1\,d\theta_2 = \int_0^1 g(\theta_1, 1)\,d\theta_1$. Adding these two identities to $\iint_S g\,d\theta_1\,d\theta_2 = 1$ yields the stated formula for $\iint_S h_g$. $\square$

---

### Lemma 2 (Indirect utility properties and revenue integration-by-parts identity)
*Let $g \in D$ and $(x, t) \in \mathcal{M}$. Define the indirect utility $u(\theta) := \theta \cdot x(\theta) - t(\theta)$ for $\theta \in S$. Then:*
1. *$0 \le u(\theta) \le 2$ and $0 \le t(\theta) \le 2$ for all $\theta \in S$.*
2. *For all $\theta, \theta' \in S$ with $\theta_1 \le \theta'_1$ and $\theta_2 \le \theta'_2$,*
   $$0 \le u(\theta') - u(\theta) \le (\theta'_1 - \theta_1) + (\theta'_2 - \theta_2).$$
3. *The revenue satisfies*
   $$\operatorname{Rev}_g(x, t) = \int_0^1 g(1, \theta_2)\,u(1, \theta_2)\,d\theta_2 + \int_0^1 g(\theta_1, 1)\,u(\theta_1, 1)\,d\theta_1 - \iint_S h_g(\theta_1, \theta_2)\,u(\theta_1, \theta_2)\,d\theta_1\,d\theta_2.$$

**Proof.**
1. By IR and $t \ge 0$, $0 \le t(\theta) \le \theta \cdot x(\theta) \le \theta_1 + \theta_2 \le 2$, and $0 \le u(\theta) = \theta \cdot x(\theta) - t(\theta) \le 2$.
2. By IC applied twice, for every $\theta, \theta' \in S$:
   $$(\theta' - \theta) \cdot x(\theta) \le u(\theta') - u(\theta) \le (\theta' - \theta) \cdot x(\theta').$$
   When $\theta_1 \le \theta'_1$ and $\theta_2 \le \theta'_2$, since $x(\theta), x(\theta') \in [0, 1]^2$, we obtain $0 \le u(\theta') - u(\theta) \le (\theta'_1 - \theta_1) + (\theta'_2 - \theta_2)$.
3. Fix $\theta_2 \in [0, 1]$ and set $\phi(s) := u(s, \theta_2)$ for $s \in [0, 1]$. By (2), for $0 \le s_1 \le s_2 \le 1$, $0 \le \phi(s_2) - \phi(s_1) \le s_2 - s_1$, so $\phi$ is $1$-Lipschitz (hence absolutely continuous) on $[0, 1]$. By Lebesgue's differentiation theorem for Lipschitz/AC functions on $[0, 1]$, $\phi$ is differentiable at Lebesgue-a.e. $s \in (0, 1)$. At every point $s \in (0, 1)$ where $\phi'(s)$ exists:
   - Taking $r = (s, \theta_2)$ and $\theta = (s + h, \theta_2)$ ($h > 0$) in IC gives $(\phi(s + h) - \phi(s))/h \ge x_1(s, \theta_2)$, so $\phi'(s) \ge x_1(s, \theta_2)$ as $h \to 0^+$.
   - Taking $r = (s, \theta_2)$ and $\theta = (s - h, \theta_2)$ ($h > 0$) in IC gives $(\phi(s) - \phi(s - h))/h \le x_1(s, \theta_2)$, so $\phi'(s) \le x_1(s, \theta_2)$ as $h \to 0^+$.
   Thus $\phi'(s) = x_1(s, \theta_2)$ for a.e. $s \in [0, 1]$.

   By Lemma 1, $\psi(s) := s g(s, \theta_2)$ is $C^1([0, 1])$ (hence Lipschitz), so the product $\psi \phi$ is Lipschitz (hence AC) on $[0, 1]$, with a.e. derivative $\psi'(s)\phi(s) + \psi(s)\phi'(s)$. By the FTC for AC functions on $[0, 1]$,
   $$\int_0^1 s g(s, \theta_2) x_1(s, \theta_2)\,ds = \Big[s g(s, \theta_2) u(s, \theta_2)\Big]_{s=0}^{s=1} - \int_0^1 \big(g(s, \theta_2) + s \partial_1 g(s, \theta_2)\big) u(s, \theta_2)\,ds$$
   $$= g(1, \theta_2) u(1, \theta_2) - \int_0^1 \big(g(s, \theta_2) + s \partial_1 g(s, \theta_2)\big) u(s, \theta_2)\,ds.$$
   Because $x_1$ is Borel and bounded in $[0, 1]$, while $g, \partial_1 g, u$ are continuous and bounded on compact $S$, Fubini's theorem applies to integrating both sides over $\theta_2 \in [0, 1]$:
   $$\iint_S \theta_1 x_1(\theta_1, \theta_2) g(\theta_1, \theta_2)\,d\theta_1\,d\theta_2 = \int_0^1 g(1, \theta_2) u(1, \theta_2)\,d\theta_2 - \iint_S (g + \theta_1 \partial_1 g) u\,d\theta_1\,d\theta_2.$$
   Symmetrically,
   $$\iint_S \theta_2 x_2(\theta_1, \theta_2) g(\theta_1, \theta_2)\,d\theta_1\,d\theta_2 = \int_0^1 g(\theta_1, 1) u(\theta_1, 1)\,d\theta_1 - \iint_S (g + \theta_2 \partial_2 g) u\,d\theta_1\,d\theta_2.$$
   Since $t(\theta) = \theta_1 x_1(\theta) + \theta_2 x_2(\theta) - u(\theta)$, adding the two equations and subtracting $\iint_S u g\,d\theta_1\,d\theta_2$ gives (3). $\square$

---

### Lemma 3 (Elementary sufficient condition for optimality of grand bundling)
*Let $g \in D$ and $p \in (0, 1)$. Define the grand-bundling mechanism $(x_p, t_p)$ by*
$$(x_p(\theta), t_p(\theta)) := \begin{cases} ((0,0), 0) & \text{if } \theta_1 + \theta_2 < p, \\ ((1,1), p) & \text{if } \theta_1 + \theta_2 \ge p, \end{cases}$$
*and set $R_0(p) := \{\theta \in S : \theta_1 + \theta_2 < p\}$ and $R_1(p) := \{\theta \in S : \theta_1 + \theta_2 \ge p\}$. Then $(x_p, t_p) \in \mathcal{M}$ with $\operatorname{MenuSize}(x_p, t_p) = 2$ and indirect utility $u_p(\theta) = \max(0, \theta_1 + \theta_2 - p)$.*

*Suppose that:*
1. *$h_g(\theta) \ge 0$ for all $\theta \in R_0(p)$.*
2. *There exist nonnegative bounded Borel functions $h^{(1)}, h^{(2)} : R_1(p) \to [0, \infty)$ such that $h^{(1)} + h^{(2)} = h_g$ on $R_1(p)$, and the two cumulative surplus functions*
   $$\tilde{S}_1(s) := \int_s^1 \big(g(1, \theta_2) - \tilde{m}_1(\theta_2)\big)\,d\theta_2, \qquad \tilde{S}_2(s) := \int_s^1 \big(g(\theta_1, 1) - \tilde{m}_2(\theta_1)\big)\,d\theta_1 \qquad (s \in [0, 1]),$$
   *where*
   $$\tilde{m}_1(\theta_2) := \int_{\max(0, p - \theta_2)}^1 h^{(1)}(\theta_1, \theta_2)\,d\theta_1, \qquad \tilde{m}_2(\theta_1) := \int_{\max(0, p - \theta_1)}^1 h^{(2)}(\theta_1, \theta_2)\,d\theta_2,$$
   *satisfy $\tilde{S}_1(0) = \tilde{S}_2(0) = 0$ and $\tilde{S}_1(s) \ge 0,\; \tilde{S}_2(s) \ge 0$ for all $s \in [0, 1]$.*

*Then $(x_p, t_p)$ is an exact revenue maximizer for $g$ over $\mathcal{M}$.*

**Proof.** Clearly $x_p, t_p$ are Borel maps into $S$ and $[0, \infty)$. For every $\theta \in S$, $\theta \cdot x_p(\theta) - t_p(\theta) = \max(0, \theta_1 + \theta_2 - p) = u_p(\theta) \ge 0$, and for every report $r \in S$, $\theta \cdot x_p(r) - t_p(r) \in \{0, \theta_1 + \theta_2 - p\}$, both of which are $\le u_p(\theta)$ (including at ties $\theta_1 + \theta_2 = p$). Thus $(x_p, t_p) \in \mathcal{M}$. Since $0 < p < 1$, $(0,0) \in R_0(p)$ and $(1,1) \in R_1(p)$, so the image of $(x_p, t_p)$ is $\{((0,0), 0), ((1,1), p)\}$, giving $\operatorname{MenuSize}(x_p, t_p) = 2$.

Now let $(x, t) \in \mathcal{M}$ be arbitrary with indirect utility $u$, and set $v(\theta) := u_p(\theta) - u(\theta)$ on $S$. By Lemma 2(3),
$$\operatorname{Rev}_g(x_p, t_p) - \operatorname{Rev}_g(x, t) = \int_0^1 g(1, \theta_2) v(1, \theta_2)\,d\theta_2 + \int_0^1 g(\theta_1, 1) v(\theta_1, 1)\,d\theta_1 - \iint_S h_g(\theta) v(\theta)\,d\theta.$$
Split $\iint_S = \iint_{R_0(p)} + \iint_{R_1(p)}$:
- **On $R_0(p)$:** $u_p = 0$, so $v = -u \le 0$. By Hypothesis (1),
  $$-\iint_{R_0(p)} h_g(\theta) v(\theta)\,d\theta = \iint_{R_0(p)} h_g(\theta) u(\theta)\,d\theta \ge 0.$$
- **On $R_1(p)$:** $u_p(\theta) = \theta_1 + \theta_2 - p$, so $v(\theta) = \theta_1 + \theta_2 - p - u(\theta)$. For every $(\theta_1, \theta_2) \in R_1(p)$, we have $(1, \theta_2) \in R_1(p)$ (since $1 + \theta_2 \ge \theta_1 + \theta_2 \ge p$) and $(\theta_1, \theta_2) \le (1, \theta_2)$. By Lemma 2(2), $u(1, \theta_2) - u(\theta_1, \theta_2) \le 1 - \theta_1$, hence
  $$v(1, \theta_2) - v(\theta_1, \theta_2) = (1 - \theta_1) - \big(u(1, \theta_2) - u(\theta_1, \theta_2)\big) \ge 0, \quad \text{i.e.,} \quad v(\theta_1, \theta_2) \le v(1, \theta_2).$$
  Symmetrically, $(\theta_1, 1) \in R_1(p)$ and $v(\theta_1, \theta_2) \le v(\theta_1, 1)$.

  Because $h^{(1)}, h^{(2)} \ge 0$ and $h^{(1)} + h^{(2)} = h_g$ on $R_1(p)$,
  $$-\iint_{R_1(p)} h_g(\theta) v(\theta)\,d\theta \ge -\iint_{R_1(p)} h^{(1)}(\theta_1, \theta_2) v(1, \theta_2)\,d\theta_1\,d\theta_2 - \iint_{R_1(p)} h^{(2)}(\theta_1, \theta_2) v(\theta_1, 1)\,d\theta_1\,d\theta_2.$$
  Since $p < 1$, for every $\theta_2 \in [0, 1]$ we have $0 \le \max(0, p - \theta_2) \le p < 1$, so $R_1(p) = \{(\theta_1, \theta_2) : \theta_2 \in [0, 1],\; \theta_1 \in [\max(0, p - \theta_2), 1]\}$ (and symmetrically with $\theta_1, \theta_2$ swapped). By Fubini's theorem (valid since $v, h^{(1)}, h^{(2)}$ are bounded and Borel),
  $$-\iint_{R_1(p)} h_g v\,d\theta \ge -\int_0^1 \tilde{m}_1(\theta_2) v(1, \theta_2)\,d\theta_2 - \int_0^1 \tilde{m}_2(\theta_1) v(\theta_1, 1)\,d\theta_1.$$

Combining the $R_0(p)$ and $R_1(p)$ bounds gives
$$\operatorname{Rev}_g(x_p, t_p) - \operatorname{Rev}_g(x, t) \ge \int_0^1 v(1, \theta_2)\big(g(1, \theta_2) - \tilde{m}_1(\theta_2)\big)\,d\theta_2 + \int_0^1 v(\theta_1, 1)\big(g(\theta_1, 1) - \tilde{m}_2(\theta_1)\big)\,d\theta_1.$$
For the first integral, notice that for $0 \le y_1 \le y_2 \le 1$, Lemma 2(2) yields $0 \le u(1, y_2) - u(1, y_1) \le y_2 - y_1$, so
$$0 \le v(1, y_2) - v(1, y_1) = (y_2 - y_1) - \big(u(1, y_2) - u(1, y_1)\big) \le y_2 - y_1.$$
Hence $\theta_2 \mapsto v(1, \theta_2)$ is Lipschitz (therefore AC) on $[0, 1]$, with a.e. derivative $v_2(\theta_2) := \frac{d}{d\theta_2} v(1, \theta_2) \in [0, 1]$. Meanwhile $g(1, \cdot) - \tilde{m}_1(\cdot)$ is bounded and Borel on $[0, 1]$, so $\tilde{S}_1$ is Lipschitz (therefore AC) on $[0, 1]$ with a.e. derivative $\tilde{S}_1'(\theta_2) = -(g(1, \theta_2) - \tilde{m}_1(\theta_2))$, and $\tilde{S}_1(1) = \tilde{S}_1(0) = 0$. Applying 1D integration by parts (FTC for the AC product $v(1, \cdot)\tilde{S}_1(\cdot)$) gives
$$\int_0^1 v(1, \theta_2)\big(g(1, \theta_2) - \tilde{m}_1(\theta_2)\big)\,d\theta_2 = -\int_0^1 v(1, \theta_2)\tilde{S}_1'(\theta_2)\,d\theta_2 = \Big[-v(1, \theta_2)\tilde{S}_1(\theta_2)\Big]_0^1 + \int_0^1 v_2(\theta_2)\tilde{S}_1(\theta_2)\,d\theta_2 = \int_0^1 v_2(\theta_2)\tilde{S}_1(\theta_2)\,d\theta_2 \ge 0,$$
since $v_2 \ge 0$ a.e. and $\tilde{S}_1 \ge 0$ everywhere on $[0, 1]$. Symmetrically,
$$\int_0^1 v(\theta_1, 1)\big(g(\theta_1, 1) - \tilde{m}_2(\theta_1)\big)\,d\theta_1 = \int_0^1 v_1(\theta_1)\tilde{S}_2(\theta_1)\,d\theta_1 \ge 0,$$
where $v_1(\theta_1) = \frac{d}{d\theta_1} v(\theta_1, 1) \in [0, 1]$ a.e. Therefore $\operatorname{Rev}_g(x_p, t_p) \ge \operatorname{Rev}_g(x, t)$. $\square$

---

### Lemma 4 (The base density $f$ and exact quantitative margins)
*Define $f : S \to (0, \infty)$ by*
$$f(\theta_1, \theta_2) := \frac{45}{(1 + 4\theta_1 + 4\theta_2)^3}.$$
*For $g \in D$ and $p \in [0,1]$, define*
$$F_g(p) := \iint_{\{\theta\in S:\,\theta_1+\theta_2<p\}} h_g(\theta_1,\theta_2)\,d\theta_1\,d\theta_2.$$
*For $p\in(0,1)$ define the lower-right and upper-left halves of $R_1(p)$ by $T_1(p) := \{\theta \in R_1(p) : \theta_1 \ge \theta_2\}$ and $T_2(p) := \{\theta \in R_1(p) : \theta_2 > \theta_1\}$, and the unadjusted surplus functions (for $s \in [0, 1]$)*
$$S_1^g(s) := \int_s^1 \left(g(1, \theta_2) - \int_{\max(\theta_2, p - \theta_2)}^1 h_g(\theta_1, \theta_2)\,d\theta_1\right) d\theta_2, \qquad S_2^g(s) := \int_s^1 \left(g(\theta_1, 1) - \int_{\max(\theta_1, p - \theta_1)}^1 h_g(\theta_1, \theta_2)\,d\theta_2\right) d\theta_1$$
*(writing $p = p_g$ once $p_g$ is fixed). Then:*
1. *$f \in D$, $f$ is symmetric ($f(\theta_1, \theta_2) = f(\theta_2, \theta_1)$), and*
   $$h_f(\theta_1, \theta_2) = \frac{135}{(1 + 4\theta_1 + 4\theta_2)^4}, \qquad \min_{S} h_f = h_f(1, 1) = \frac{5}{243}.$$
2. *For all $p \in [0, 1]$, $F_f(p) = \frac{45 p^2 (3 + 4p)}{2(1 + 4p)^3}$ and $F_f'(p) = \frac{135 p}{(1 + 4p)^4} > 0$ on $(0, 1)$. Moreover,*
   $$F_f\!\left(\frac{9}{20}\right) = \frac{10935}{10976} = 1 - \frac{41}{10976} < 1 < 1 + \frac{17117}{2863288} = \frac{2880405}{2863288} = F_f\!\left(\frac{23}{50}\right),$$
   *so $F_f(p) = 1$ has a unique solution $p_f \in \left(\frac{9}{20}, \frac{23}{50}\right)$. On $\left[\frac{9}{20}, \frac{23}{50}\right]$, $F_f'(p) \ge F_f'\!\left(\frac{23}{50}\right) = \frac{48515625}{50823362} > \frac{9}{10}$.*
3. *For $p = p_f$, $S_1^f = S_2^f \in C^1([0, 1])$, $S_1^f(0) = S_1^f(1) = 0$, and:*
   - *$(S_1^f)'(s) > \frac{1}{25}$ for all $s \in \left[0, \frac{1}{5}\right]$,*
   - *$(S_1^f)'(s) < -\frac{1}{18}$ for all $s \in \left[\frac{4}{5}, 1\right]$,*
   - *$S_1^f(s) > \frac{1}{125}$ for all $s \in \left[\frac{1}{5}, \frac{4}{5}\right]$.*
4. *For all $\theta \in S$ with $\theta_1 + \theta_2 \ge \frac{9}{20}$, $h_f(\theta) \le \frac{84375}{38416} < \frac{11}{5}$.*
5. *For the transfer boxes $B_1 := \left[\frac{11}{20}, \frac{3}{4}\right] \times \left[\frac{1}{4}, \frac{9}{20}\right]$ and $B_2 := \left[\frac{1}{4}, \frac{9}{20}\right] \times \left[\frac{11}{20}, \frac{3}{4}\right]$,*
   $$\iint_{B_1} h_f = \iint_{B_2} h_f > \frac{1}{250}.$$

**Proof.**
1. Since $1 + 4\theta_1 + 4\theta_2 \in [1, 9]$ on $S$, $f$ is $C^\infty$ and strictly positive on $S$. Integrating directly:
   $$\int_0^1 \int_0^1 \frac{45}{(1 + 4\theta_1 + 4\theta_2)^3}\,d\theta_1\,d\theta_2 = \int_0^1 \frac{45}{8}\left[\frac{1}{(1 + 4\theta_2)^2} - \frac{1}{(5 + 4\theta_2)^2}\right] d\theta_2 = \frac{45}{32}\left[\left(1 - \frac{1}{5}\right) - \left(\frac{1}{5} - \frac{1}{9}\right)\right] = \frac{45}{32}\cdot\frac{32}{45} = 1.$$
   Hence $f \in D$. Next, $\partial_1 f = \partial_2 f = -540/(1 + 4\theta_1 + 4\theta_2)^4$, so
   $$h_f(\theta_1, \theta_2) = \frac{135(1 + 4\theta_1 + 4\theta_2) - 540(\theta_1 + \theta_2)}{(1 + 4\theta_1 + 4\theta_2)^4} = \frac{135}{(1 + 4\theta_1 + 4\theta_2)^4},$$
   whose minimum on $S$ is $135/9^4 = 5/243$.

2. For $p \in [0, 1]$, substituting $r = \theta_1 + \theta_2$ in the inner integral and applying Fubini's theorem gives
   $$F_f(p) = \int_0^p \int_0^{p - \theta_1} \frac{135}{(1 + 4\theta_1 + 4\theta_2)^4}\,d\theta_2\,d\theta_1 = \int_0^p \int_{\theta_1}^p \frac{135}{(1 + 4r)^4}\,dr\,d\theta_1 = \int_0^p \left(\int_0^r d\theta_1\right)\frac{135}{(1 + 4r)^4}\,dr = \int_0^p \frac{135 r}{(1 + 4r)^4}\,dr.$$
   Differentiating $\frac{45 p^2(3 + 4p)}{2(1 + 4p)^3}$ directly:
   $$\frac{d}{dp}\left(\frac{45 p^2(3 + 4p)}{2(1 + 4p)^3}\right) = \frac{45}{2} \cdot \frac{(6p + 12p^2)(1 + 4p) - 12 p^2(3 + 4p)}{(1 + 4p)^4} = \frac{45}{2}\cdot\frac{6p}{(1 + 4p)^4} = \frac{135 p}{(1 + 4p)^4},$$
   and at $p = 0$ both expressions vanish; hence $F_f(p) = \frac{45 p^2(3 + 4p)}{2(1 + 4p)^3}$. Evaluating at $p = 9/20$ (where $1 + 4p = 14/5$, $3 + 4p = 24/5$) and $p = 23/50$ (where $1 + 4p = 71/25$, $3 + 4p = 121/25$) gives the exact fractions $10935/10976 < 1 < 2880405/2863288$. Since $F_f'(p) > 0$ on $(0, 1)$, the Intermediate Value Theorem gives a unique $p_f \in (9/20, 23/50)$. Furthermore,
   $$F_f''(p) = \frac{135(1 - 12p)}{(1 + 4p)^5} < 0 \qquad \forall\, p \in \left[\frac{9}{20}, \frac{23}{50}\right],$$
   so $F_f'(p) \ge F_f'(23/50) = 48515625/50823362 > 9/10$ on $[9/20, 23/50]$.

3. For any $g \in D$ and $p \in (0, 1)$, notice that $R_1(p) = T_1(p) \sqcup T_2(p)$, where $T_1(p) = \{(\theta_1, \theta_2) : \theta_2 \in [0, 1],\; \theta_1 \in [\max(\theta_2, p - \theta_2), 1]\}$ and $T_2(p) = \{(\theta_1, \theta_2) : \theta_1,\theta_2 \in [0, 1],\; \theta_2 > \theta_1,\; \theta_2 \ge p - \theta_1\}$. At fixed $\theta_1$, its slice differs from $[\max(\theta_1,p-\theta_1),1]$ by at most its lower endpoint. The closed interval therefore gives the same slice integral. By Lemma 1,
   $$S_1^g(0) + S_2^g(0) = \int_0^1 g(1, \theta_2)\,d\theta_2 + \int_0^1 g(\theta_1, 1)\,d\theta_1 - \iint_{R_1(p)} h_g = \left(\iint_S h_g - 1\right) - \left(\iint_S h_g - \iint_{R_0(p)} h_g\right) = F_g(p) - 1.$$
   For $g = f$ and $p = p_f$, symmetry $f(\theta_1, \theta_2) = f(\theta_2, \theta_1)$ implies $S_1^f(s) = S_2^f(s)$ for all $s \in [0, 1]$, so $2 S_1^f(0) = F_f(p_f) - 1 = 0$, giving $S_1^f(0) = 0$; trivially $S_1^f(1) = 0$.

   Differentiating $S_1^f(s)$ (the integrand is continuous in $\theta_2 \in [0, 1]$) gives, for all $s \in [0, 1]$:
   $$(S_1^f)'(s) = -f(1, s) + \int_{\max(s, p_f - s)}^1 \frac{135}{(1 + 4\theta_1 + 4s)^4}\,d\theta_1 = -\frac{45}{(5 + 4s)^3} + \frac{45}{4}\left[\frac{1}{(1 + 4\max(s, p_f - s) + 4s)^3} - \frac{1}{(5 + 4s)^3}\right]$$
   $$= \begin{cases} \dfrac{45}{4(1 + 4p_f)^3} - \dfrac{225}{4(5 + 4s)^3}, & s \in \left[0, \frac{p_f}{2}\right], \\[10pt] \dfrac{45}{4(1 + 8s)^3} - \dfrac{225}{4(5 + 4s)^3}, & s \in \left[\frac{p_f}{2}, 1\right]. \end{cases}$$
   - **On $[0, 1/5]$:** Since $p_f > 9/20$, we have $p_f/2 > 9/40 > 1/5$, so $[0, 1/5] \subset [0, p_f/2]$. For all $s \in [0, p_f/2]$, $(5 + 4s)^3 \ge 5^3 = 125$, and since $p_f < 23/50$ (so $1 + 4p_f < 71/25$),
     $$(S_1^f)'(s) \ge (S_1^f)'(0) > \frac{45}{4(71/25)^3} - \frac{225}{4 \cdot 125} = \frac{703125}{1431644} - \frac{9}{20} = \frac{147213}{3579110} > \frac{1}{25}$$
     (exact integer check: $25 \times 147213 = 3680325 > 3579110$).
   - **On $[4/5, 1]$:** Since $p_f < 23/50$, $p_f/2 < 23/100 < 4/5$, so $[4/5, 1] \subset [p_f/2, 1]$. Factor
     $$(S_1^f)'(s) = \frac{45}{4(5 + 4s)^3}\left[\left(\frac{5 + 4s}{1 + 8s}\right)^3 - 5\right].$$
     The function $q(s) := \frac{5 + 4s}{1 + 8s}$ has derivative $q'(s) = \frac{-36}{(1 + 8s)^2} < 0$, so $q$ is strictly decreasing on $[0, 1]$. For $s \in [4/5, 1]$, $5 + 4s \le 9$ and $q(s) \le q(4/5) = 41/37$. Since $(41/37)^3 = 68921/50653 < 7/5$ (check: $5 \times 68921 = 344605 < 354571 = 7 \times 50653$),
     $$(S_1^f)'(s) < \frac{45}{4 \cdot 9^3}\left(\frac{7}{5} - 5\right) = \frac{5}{324}\left(-\frac{18}{5}\right) = -\frac{1}{18}.$$
   - **On $[1/5, 4/5]$:** On $[0, p_f/2]$, $(S_1^f)'(s) > 1/25 > 0$. On $[p_f/2, 1]$, $(S_1^f)'(s)$ has the sign of $q(s)^3 - 5$, which is strictly decreasing from positive at $s = p_f/2$ (by continuity of $(S_1^f)'$ at $p_f/2$) to $-4 < 0$ at $s = 1$. Hence $(S_1^f)'$ has a unique zero $s^* \in (p_f/2, 1)$, so $S_1^f$ is strictly increasing on $[0, s^*]$ and strictly decreasing on $[s^*, 1]$. Therefore, for every $s \in [1/5, 4/5]$,
     $$S_1^f(s) \ge \min\!\big(S_1^f(1/5),\; S_1^f(4/5)\big).$$
     Using the derivative bounds on $[0, 1/5]$ and $[4/5, 1]$ together with $S_1^f(0) = S_1^f(1) = 0$:
     $$S_1^f\!\left(\frac{1}{5}\right) = \int_0^{1/5} (S_1^f)'(r)\,dr > \frac{1}{5}\cdot\frac{1}{25} = \frac{1}{125}, \qquad S_1^f\!\left(\frac{4}{5}\right) = -\int_{4/5}^1 (S_1^f)'(r)\,dr > \frac{1}{5}\cdot\frac{1}{18} = \frac{1}{90} > \frac{1}{125}.$$
     Thus $S_1^f(s) > 1/125$ for all $s \in [1/5, 4/5]$.

4. If $\theta_1 + \theta_2 \ge 9/20$, then $1 + 4\theta_1 + 4\theta_2 \ge 14/5$, so $h_f(\theta) \le 135/(14/5)^4 = 84375/38416 < 11/5$ (check: $5 \times 84375 = 421875 < 422576 = 11 \times 38416$).

5. By symmetry $\iint_{B_1} h_f = \iint_{B_2} h_f$. The area of $B_1$ is $(\frac{3}{4} - \frac{11}{20})(\frac{9}{20} - \frac{1}{4}) = \frac{1}{5}\cdot\frac{1}{5} = \frac{1}{25}$. On $B_1$, $\theta_1 + \theta_2 \le \frac{3}{4} + \frac{9}{20} = \frac{6}{5}$, so $1 + 4\theta_1 + 4\theta_2 \le \frac{29}{5} < 6$ and $h_f(\theta) > \frac{135}{6^4} = \frac{5}{48} > \frac{1}{10}$. Hence $\iint_{B_1} h_f > \frac{1}{25}\cdot\frac{1}{10} = \frac{1}{250}$. $\square$

---

### Lemma 5 (Uniform stability on the $C^1$ ball $\|g - f\| < 1/2000$)
*Let $\varepsilon := 1/2000$, and let $g \in D$ satisfy $\|g - f\| < \varepsilon$. Then there exists a unique $p_g \in \left(\frac{9}{20}, \frac{23}{50}\right)$ with $F_g(p_g) = 1$, and there exist nonnegative bounded Borel functions $h^{(1)}_g, h^{(2)}_g$ on $R_1(p_g)$ satisfying all hypotheses of Lemma 3 for $(g, p_g)$. Consequently, grand bundling $(x_{p_g}, t_{p_g})$ is an exact revenue maximizer for $g$ with menu size $2$.*

**Proof.** Write $\eta_0 := \sup_S |g - f|$, $\eta_1 := \sup_S |\partial_1 g - \partial_1 f|$, and $\eta_2 := \sup_S |\partial_2 g - \partial_2 f|$, so $\eta_0 + \eta_1 + \eta_2 < \varepsilon = 1/2000$.

**Step 1: Strict positivity of $h_g$ on $S$.** For every $\theta = (\theta_1, \theta_2) \in S = [0, 1]^2$,
$$|h_g(\theta) - h_f(\theta)| \le 3\eta_0 + \theta_1\eta_1 + \theta_2\eta_2 \le 3(\eta_0 + \eta_1 + \eta_2) < 3\varepsilon = \frac{3}{2000}.$$
By Lemma 4(1), for every $\theta \in S$,
$$h_g(\theta) > \frac{5}{243} - \frac{3}{2000} > \frac{1}{50} - \frac{3}{2000} = \frac{37}{2000} > 0.$$
In particular, Hypothesis (1) of Lemma 3 holds for every $p \in (0, 1)$.

**Step 2: Existence, uniqueness, and location of $p_g$.** For $0 < p \le 1$, the excluded triangle has area $p^2/2$, so
$$|F_g(p) - F_f(p)| \le \iint_{R_0(p)} |h_g - h_f|\,d\theta < \frac{3 p^2}{2}\varepsilon.$$
At $p=0$ both $F_g(0)$ and $F_f(0)$ equal zero. At $p = 9/20$ and $p = 23/50$ (both $< 1/2$), $\frac{3 p^2}{2}\varepsilon < \frac{3}{8}\varepsilon = \frac{3}{16000} < \frac{3}{1000}$. By Lemma 4(2), $1 - F_f(9/20) = 41/10976 > 3/1000$ and $F_f(23/50) - 1 = 17117/2863288 > 5/1000$, so
$$F_g\!\left(\frac{9}{20}\right) < 1 < F_g\!\left(\frac{23}{50}\right).$$
For any $0 \le p_1 < p_2 \le 1$, since $h_g > 37/2000$ and $h_g \le \max_S h_f + 3\varepsilon < 136$ on $S$,
$$0 < \frac{37}{4000}(p_2^2 - p_1^2) \le F_g(p_2) - F_g(p_1) = \iint_{R_0(p_2) \setminus R_0(p_1)} h_g\,d\theta \le 68(p_2^2 - p_1^2) \le 136(p_2 - p_1).$$
Thus $F_g$ is continuous and strictly increasing on $[0, 1]$. By the Intermediate Value Theorem there exists a unique $p_g \in (9/20, 23/50)$ with $F_g(p_g) = 1$.

Moreover, both $p_g$ and $p_f$ lie in $(9/20, 23/50)$. If $p_g=p_f$, the desired price bound holds immediately. Otherwise the Mean Value Theorem and Lemma 4(2) give
$$\frac{9}{10}|p_g - p_f| \le |F_f(p_g) - F_f(p_f)| = |F_f(p_g) - F_g(p_g)| < \frac{3(23/50)^2}{2}\varepsilon = \frac{1587}{5000}\varepsilon,$$
hence
$$|p_g - p_f| < \frac{10}{9}\cdot\frac{1587}{5000}\varepsilon = \frac{529}{1500}\varepsilon < \frac{1}{2}\varepsilon.$$

**Step 3: Uniform bounds on $(S_i^g)'$, $S_i^g$, and $\Delta_g$.** Let $S_1^g, S_2^g \in C^1([0, 1])$ be the unadjusted surplus functions from Lemma 4 evaluated at $p = p_g$. For every $s \in [0, 1]$,
$$(S_1^g)'(s) = -g(1, s) + \int_{\max(s, p_g - s)}^1 h_g(\theta_1, s)\,d\theta_1, \qquad (S_2^g)'(s) = -g(s, 1) + \int_{\max(s, p_g - s)}^1 h_g(s, \theta_2)\,d\theta_2.$$
By the triangle inequality, for every $s \in [0, 1]$:
$$\big|(S_1^g)'(s) - (S_1^f)'(s)\big| \le |g(1, s) - f(1, s)| + \int_{\max(s, p_g - s)}^1 |h_g(\theta_1, s) - h_f(\theta_1, s)|\,d\theta_1 + \left|\int_{\max(s, p_g - s)}^{\max(s, p_f - s)} h_f(\theta_1, s)\,d\theta_1\right|.$$
Estimate each of the three terms:
1. $|g(1, s) - f(1, s)| \le \eta_0 < \varepsilon$.
2. $\int_{\max(s, p_g - s)}^1 |h_g(\theta_1, s) - h_f(\theta_1, s)|\,d\theta_1 \le 1 \cdot 3\varepsilon = 3\varepsilon$.
3. Because $p_g, p_f > 9/20$, every $\theta_1$ between $\max(s, p_g - s)$ and $\max(s, p_f - s)$ satisfies $\theta_1 > 9/20 - s$, i.e. $\theta_1 + s > 9/20$, so $h_f(\theta_1, s) < 11/5$ by Lemma 4(4). Moreover $|\max(s, p_g - s) - \max(s, p_f - s)| \le |p_g - p_f| < \frac{1}{2}\varepsilon$. Hence the third term is $< \frac{11}{5}\cdot\frac{1}{2}\varepsilon = \frac{11}{10}\varepsilon$.

Summing gives, for every $s \in [0, 1]$,
$$\big|(S_1^g)'(s) - (S_1^f)'(s)\big| < \left(1 + 3 + \frac{11}{10}\right)\varepsilon = \frac{51}{10}\varepsilon < 6\varepsilon = \frac{3}{1000}.$$
By the exact same estimate (using $f(s, 1) = f(1, s)$ and $h_f(s, \theta_2) = h_f(\theta_2, s)$),
$$\big|(S_2^g)'(s) - (S_1^f)'(s)\big| < 6\varepsilon = \frac{3}{1000} \qquad \forall\, s \in [0, 1].$$
Integrating from $s$ to $1$ (using $S_1^g(1) = S_2^g(1) = S_1^f(1) = 0$) yields, for $i \in \{1, 2\}$ and all $s \in [0, 1]$:
$$\big|S_i^g(s) - S_1^f(s)\big| = \left|\int_s^1 \big((S_i^g)'(r) - (S_1^f)'(r)\big)\,dr\right| < 6\varepsilon = \frac{3}{1000}.$$
In particular, setting $\Delta_g := S_1^g(0)$, we have $S_1^g(0) + S_2^g(0) = F_g(p_g) - 1 = 0$ (as shown in the proof of Lemma 4(3)), so $S_2^g(0) = -\Delta_g$, and since $S_1^f(0) = 0$,
$$|\Delta_g| = |S_1^g(0) - S_1^f(0)| < 6\varepsilon = \frac{3}{1000}.$$
Furthermore, by Lemma 4(3):
- For $s \in [0, 1/5]$ and $i \in \{1, 2\}$: $(S_i^g)'(s) > \frac{1}{25} - \frac{3}{1000} = \frac{37}{1000} > 0$.
- For $s \in [4/5, 1]$ and $i \in \{1, 2\}$: $(S_i^g)'(s) < -\frac{1}{18} + \frac{3}{1000} < -\frac{52}{1000} < 0$.
- For $s \in [1/5, 4/5]$ and $i \in \{1, 2\}$:
  $$S_i^g(s) - |\Delta_g| > S_1^f(s) - 12\varepsilon > \frac{1}{125} - \frac{12}{2000} = \frac{1}{500} > 0.$$

**Step 4: Construction of $h^{(1)}_g, h^{(2)}_g$ via the transfer boxes $B_1, B_2$.** Recall from Lemma 4(5) the boxes
$$B_1 = \left[\frac{11}{20}, \frac{3}{4}\right] \times \left[\frac{1}{4}, \frac{9}{20}\right], \qquad B_2 = \left[\frac{1}{4}, \frac{9}{20}\right] \times \left[\frac{11}{20}, \frac{3}{4}\right].$$
Check their geometric containment properties:
- Every $(\theta_1, \theta_2) \in B_1$ satisfies $\theta_1 \ge 11/20 > 9/20 \ge \theta_2$ and $\theta_1 + \theta_2 \ge 4/5 > 23/50 > p_g$, so $B_1 \subset T_1(p_g)$.
- Every $(\theta_1, \theta_2) \in B_2$ satisfies $\theta_2 \ge 11/20 > 9/20 \ge \theta_1$ and $\theta_1 + \theta_2 \ge 4/5 > p_g$, so $B_2 \subset T_2(p_g)$.
- For both $B_1$ and $B_2$, both coordinates $\theta_1$ and $\theta_2$ lie strictly inside $(1/5, 4/5)$ (specifically $[1/4, 3/4]$).
- For each $j \in \{1, 2\}$, by Lemma 4(5) and $\|h_g - h_f\|_\infty < 3\varepsilon$,
  $$\iint_{B_j} h_g > \iint_{B_j} h_f - \operatorname{Area}(B_j)\cdot 3\varepsilon > \frac{1}{250} - \frac{1}{25}\cdot\frac{3}{2000} = \frac{197}{50000} = 0.00394 > 0.003 = 6\varepsilon > |\Delta_g|.$$

Now define $h^{(1)}_g, h^{(2)}_g$ on $R_1(p_g)$ according to the sign of $\Delta_g$:
- **Case A ($\Delta_g \le 0$):** Set $\lambda_g := \frac{-\Delta_g}{\iint_{B_1} h_g} \in [0, 1)$ and define on $R_1(p_g)$:
  $$h^{(1)}_g := h_g \mathbf{1}_{T_1(p_g)} - \lambda_g h_g \mathbf{1}_{B_1}, \qquad h^{(2)}_g := h_g \mathbf{1}_{T_2(p_g)} + \lambda_g h_g \mathbf{1}_{B_1}.$$
  Since $B_1 \subset T_1(p_g)$, $\lambda_g \in [0, 1)$, and $h_g > 0$, both $h^{(1)}_g, h^{(2)}_g$ are nonnegative, bounded, Borel, and sum to $h_g$ on $R_1(p_g)$. Their cumulative surplus functions satisfy
  $$\tilde{S}_1(s) = S_1^g(s) + \lambda_g \iint_{B_1 \cap \{\theta_2 \ge s\}} h_g, \qquad \tilde{S}_2(s) = S_2^g(s) - \lambda_g \iint_{B_1 \cap \{\theta_1 \ge s\}} h_g.$$
  Because $B_1 \subset (1/5, 4/5)^2$ and $\lambda_g \iint_{B_1} h_g = |\Delta_g| = -S_1^g(0) = S_2^g(0)$:
  - For $s \in [0, 1/5]$: $B_1 \cap \{\theta_2 \ge s\} = B_1$ and $B_1 \cap \{\theta_1 \ge s\} = B_1$, so
    $$\tilde{S}_1(s) = S_1^g(s) - S_1^g(0) = \int_0^s (S_1^g)'(r)\,dr \ge 0, \qquad \tilde{S}_2(s) = S_2^g(s) - S_2^g(0) = \int_0^s (S_2^g)'(r)\,dr \ge 0,$$
    with $\tilde{S}_1(0) = \tilde{S}_2(0) = 0$.
  - For $s \in [1/5, 4/5]$: $\tilde{S}_1(s) \ge S_1^g(s) > 0$ and $\tilde{S}_2(s) \ge S_2^g(s) - |\Delta_g| > 1/500 > 0$.
  - For $s \in [4/5, 1]$: $B_1 \cap \{\theta_2 \ge s\} = \emptyset$ and $B_1 \cap \{\theta_1 \ge s\} = \emptyset$, so
    $$\tilde{S}_1(s) = S_1^g(s) = -\int_s^1 (S_1^g)'(r)\,dr \ge 0, \qquad \tilde{S}_2(s) = S_2^g(s) = -\int_s^1 (S_2^g)'(r)\,dr \ge 0.$$

- **Case B ($\Delta_g > 0$):** Set $\lambda_g := \frac{\Delta_g}{\iint_{B_2} h_g} \in [0, 1)$ and define on $R_1(p_g)$:
  $$h^{(1)}_g := h_g \mathbf{1}_{T_1(p_g)} + \lambda_g h_g \mathbf{1}_{B_2}, \qquad h^{(2)}_g := h_g \mathbf{1}_{T_2(p_g)} - \lambda_g h_g \mathbf{1}_{B_2}.$$
  Since $B_2 \subset T_2(p_g)$, $\lambda_g \in [0, 1)$, and $h_g > 0$, both $h^{(1)}_g, h^{(2)}_g$ are nonnegative, bounded, Borel, and sum to $h_g$ on $R_1(p_g)$, with
  $$\tilde{S}_1(s) = S_1^g(s) - \lambda_g \iint_{B_2 \cap \{\theta_2 \ge s\}} h_g, \qquad \tilde{S}_2(s) = S_2^g(s) + \lambda_g \iint_{B_2 \cap \{\theta_1 \ge s\}} h_g.$$
  Because $B_2 \subset (1/5, 4/5)^2$ and $\lambda_g \iint_{B_2} h_g = \Delta_g = S_1^g(0) = -S_2^g(0)$, the exact same three-interval verification gives $\tilde{S}_1(0) = \tilde{S}_2(0) = 0$ and $\tilde{S}_1(s) \ge 0,\; \tilde{S}_2(s) \ge 0$ for all $s \in [0, 1]$.

In both cases, all hypotheses of Lemma 3 hold for $(g, p_g)$. Hence $(x_{p_g}, t_{p_g})$ is an exact revenue maximizer for $g$ with menu size $2$. $\square$
