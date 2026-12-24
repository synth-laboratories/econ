## Verdict

**`proof`**

The exact infimum $C^*$ over all universally strategyproof randomized rules (without assuming anonymity, onto-reports, or rank-based selection) is
$$C^* = \frac{5}{4}.$$
Moreover, the infimum is attained as a minimum by the uniform two-rule lottery $\mu^* = \frac{1}{2}\delta_{f_2} + \frac{1}{2}\delta_{f_3}$ over the second and third order statistics $f_2(s) = s_{(2)}$ and $f_3(s) = s_{(3)}$. This closes the open $(\frac{9}{8}, \frac{5}{4})$ gap for arbitrary universally strategyproof randomized rules left by Alexandros A. Voudouris (2026), *Optimal Rank Lotteries for Truthful Unit-Interval Covering*, `arXiv:2608.24193v2`, §6 (which proved the $\frac{5}{4}$ bound and its optimality within rank lotteries). As an immediate corollary of the same two-profile construction, the exact infimum over deterministic strategyproof rules is $C_{\mathrm{det}}^* = \frac{3}{2}$, attained by $f_2$ (or $f_3$).

## Statement

### Model

Let $N = \{1, 2, 3, 4\}$ be a set of four agents. A **profile** is a vector $s = (s_1, s_2, s_3, s_4) \in \mathbb{R}^4$, where $s_i$ denotes the starting point of agent $i$'s private unit interval $[s_i, s_i + 1]$. For a public starting point $y \in \mathbb{R}$, agent $i$ incurs the capped distance cost
$$c(y, s_i) := \min\{1, |s_i - y|\}.$$
The **social cost** of $y$ at profile $s$ is
$$\mathrm{SC}(y, s) := \sum_{i=1}^4 c(y, s_i) = \sum_{i=1}^4 \min\{1, |s_i - y|\},$$
and the **optimal social cost** is
$$\mathrm{OPT}(s) := \inf_{y \in \mathbb{R}} \mathrm{SC}(y, s) = \min_{y \in \mathbb{R}} \mathrm{SC}(y, s).$$
(Existence of the minimum is proved in Lemma 1 below.)

A **deterministic rule** is any function $f : \mathbb{R}^4 \to \mathbb{R}$. It is **strategyproof (SP)** if for every $i \in \{1, 2, 3, 4\}$, every $s_{-i} \in \mathbb{R}^3$, and every $s_i, s'_i \in \mathbb{R}$,
$$c\big(f(s_i, s_{-i}), s_i\big) \le c\big(f(s'_i, s_{-i}), s_i\big).$$
A **universally strategyproof (USP) randomized rule** is a report-independent lottery over deterministic strategyproof rules: formally, a probability space $(\Omega, \mathcal{F}, \mathbb{P})$ together with a family $\{f_\omega : \omega \in \Omega\}$ of deterministic strategyproof rules such that for every fixed $s \in \mathbb{R}^4$, the induced social cost $X_s(\omega) := \mathrm{SC}(f_\omega(s), s)$ is $\mathcal{F}$-measurable. No anonymity, onto-reports (selecting a reported location), rank-based selection, continuity, or Moulin/phantom structure is assumed.

A USP rule achieves **approximation ratio** $C \ge 1$ if
$$\mathbb{E}\big[\mathrm{SC}(f_\omega(s), s)\big] \le C \cdot \mathrm{OPT}(s) \qquad \text{for every } s \in \mathbb{R}^4,$$
including zero-optimum profiles (i.e., profiles with $\mathrm{OPT}(s) = 0$, which are precisely the unanimous profiles $(x, x, x, x)$). Let
$$C^* := \inf\big\{C \ge 1 : \exists \text{ USP rule achieving approximation ratio } C \text{ on all } s \in \mathbb{R}^4\big\}.$$

### Main Theorem

**Theorem.**
1. *(Exact USP optimal ratio and attainment.)* $C^* = \frac{5}{4}$, attained by the USP lottery $\mu^*$ that selects $f_2(s) = s_{(2)}$ with probability $\frac{1}{2}$ and $f_3(s) = s_{(3)}$ with probability $\frac{1}{2}$, where $s_{(1)} \le s_{(2)} \le s_{(3)} \le s_{(4)}$ denote the nondecreasing order statistics of $s$.
2. *(Impossibility for every $C < \frac{5}{4}$.)* For every integer $m \ge 4$, every USP rule achieving finite approximation ratio $C$ on all profiles $s \in \mathbb{R}^4$ satisfies
   $$C \ge \frac{5m - 4}{4m - 2} = \frac{5}{4} - \frac{3}{4(2m - 1)}.$$
   Taking $m \to \infty$ yields $C \ge \frac{5}{4}$.
3. *(Deterministic corollary.)* For every deterministic SP rule achieving finite approximation ratio $C_{\mathrm{det}}$, $C_{\mathrm{det}} \ge \frac{3m - 3}{2m - 1}$ for all $m \ge 4$, hence $C_{\mathrm{det}}^* = \frac{3}{2}$, attained by $f_2$ (and by $f_3$).
4. *(Invariance to excluding zero-optimum profiles.)* Even if the ratio inequality $\mathbb{E}[\mathrm{SC}(f_\omega(s), s)] \le C \cdot \mathrm{OPT}(s)$ is imposed only on positive-optimum profiles ($\mathrm{OPT}(s) > 0$), every finite-ratio USP rule still satisfies $f_\omega(q, q, q, q) = q$ almost surely for each $q \in \mathbb{R}$, so the exact infimum remains $C^* = \frac{5}{4}$.

## Argument

### 1. Upper Bound: $C^* \le \frac{5}{4}$ and $C_{\mathrm{det}}^* \le \frac{3}{2}$

For any profile $s \in \mathbb{R}^4$, sort its coordinates as $s_{(1)} \le s_{(2)} \le s_{(3)} \le s_{(4)}$ and set the nonnegative gaps
$$a := s_{(2)} - s_{(1)} \ge 0, \qquad b := s_{(3)} - s_{(2)} \ge 0, \qquad c := s_{(4)} - s_{(3)} \ge 0.$$

**Lemma 1 (Optimal location characterization).** *For every $s \in \mathbb{R}^4$, $\mathrm{OPT}(s)$ is attained and satisfies*
$$\mathrm{OPT}(s) = \min\big\{\mathrm{SC}(s_{(2)}, s), \; \mathrm{SC}(s_{(3)}, s)\big\}.$$
*Moreover, $\mathrm{OPT}(s) = 0$ if and only if $s_1 = s_2 = s_3 = s_4$.*

*Proof.* For each $i \in \{1, 2, 3, 4\}$, the function $y \mapsto \min\{1, |s_i - y|\}$ equals $\min\{1, s_i - y\}$ on $(-\infty, s_i]$ and $\min\{1, y - s_i\}$ on $[s_i, \infty)$; as the pointwise minimum of two affine functions on each half-line, it is concave on $(-\infty, s_i]$ and concave on $[s_i, \infty)$. Consequently, $\mathrm{SC}(\cdot, s)$ is concave on each closed interval $[s_{(k)}, s_{(k+1)}]$ ($k = 1, 2, 3$), nonincreasing on $(-\infty, s_{(1)}]$, and nondecreasing on $[s_{(4)}, \infty)$. A concave function on a compact interval attains its minimum at an endpoint, so $\mathrm{OPT}(s) = \min_{k \in \{1, 2, 3, 4\}} \mathrm{SC}(s_{(k)}, s)$.

Writing out the costs at the four reported locations in terms of $(a, b, c)$:
$$\begin{aligned}
\mathrm{SC}(s_{(1)}, s) &= \min\{1, a\} + \min\{1, a + b\} + \min\{1, a + b + c\}, \\
\mathrm{SC}(s_{(2)}, s) &= \min\{1, a\} + \min\{1, b\} + \min\{1, b + c\}, \\
\mathrm{SC}(s_{(3)}, s) &= \min\{1, a + b\} + \min\{1, b\} + \min\{1, c\}, \\
\mathrm{SC}(s_{(4)}, s) &= \min\{1, a + b + c\} + \min\{1, b + c\} + \min\{1, c\}.
\end{aligned}$$
Since $t \mapsto \min\{1, t\}$ is nondecreasing on $[0, \infty)$ and $b \le a + b$, $b + c \le a + b + c$, we have $\mathrm{SC}(s_{(2)}, s) \le \mathrm{SC}(s_{(1)}, s)$. Symmetrically, $b \le b + c$ and $a + b \le a + b + c$ yield $\mathrm{SC}(s_{(3)}, s) \le \mathrm{SC}(s_{(4)}, s)$. Hence $\mathrm{OPT}(s) = \min\{\mathrm{SC}(s_{(2)}, s), \mathrm{SC}(s_{(3)}, s)\}$. Finally, $\mathrm{SC}(y, s) = 0$ if and only if $|s_i - y| = 0$ for all $i$, so $\mathrm{OPT}(s) = 0 \iff s_1 = s_2 = s_3 = s_4$. $\square$

**Lemma 2 (Strategyproofness of order statistics).** *The deterministic rules $f_2(s) = s_{(2)}$ and $f_3(s) = s_{(3)}$ are strategyproof under the capped cost $c(y, s_i) = \min\{1, |s_i - y|\}$.*

*Proof.* Fix $i \in \{1, 2, 3, 4\}$ and $s_{-i} \in \mathbb{R}^3$, and sort the three fixed reports as $z_1 \le z_2 \le z_3$. As agent $i$'s report $x$ varies over $\mathbb{R}$,
$$f_2(x, s_{-i}) = \begin{cases} z_1 & \text{if } x \le z_1, \\ x & \text{if } z_1 \le x \le z_2, \\ z_2 & \text{if } x \ge z_2, \end{cases}
\qquad
f_3(x, s_{-i}) = \begin{cases} z_2 & \text{if } x \le z_2, \\ x & \text{if } z_2 \le x \le z_3, \\ z_3 & \text{if } x \ge z_3. \end{cases}$$
Thus $f_2(x, s_{-i}) = \arg\min_{r \in [z_1, z_2]} |x - r|$ and the image of $x' \mapsto f_2(x', s_{-i})$ is $[z_1, z_2]$. Because $t \mapsto \min\{1, t\}$ is nondecreasing on $[0, \infty)$, minimizing $|x - r|$ over $r \in [z_1, z_2]$ also minimizes $\min\{1, |x - r|\}$ over $r \in [z_1, z_2]$. Hence $c(f_2(x, s_{-i}), x) \le c(f_2(x', s_{-i}), x)$ for all $x, x' \in \mathbb{R}$. The proof for $f_3$ is identical with $[z_2, z_3]$. $\square$

**Proposition 1 (Upper bound).** *The USP rule $\mu^* = \frac{1}{2}\delta_{f_2} + \frac{1}{2}\delta_{f_3}$ achieves approximation ratio exactly $\frac{5}{4}$ on all profiles $s \in \mathbb{R}^4$ (including zero-optimum profiles). Each of $f_2$ and $f_3$ individually achieves deterministic approximation ratio exactly $\frac{3}{2}$.*

*Proof.* Set $C_2 := \mathrm{SC}(s_{(2)}, s)$ and $C_3 := \mathrm{SC}(s_{(3)}, s)$. On any zero-optimum profile $(x, x, x, x)$, $f_2(x, x, x, x) = f_3(x, x, x, x) = x$, so $C_2 = C_3 = \mathrm{OPT} = 0$ and the inequality holds with equality.

For an arbitrary profile $s \in \mathbb{R}^4$ with gaps $a, b, c \ge 0$, write $m(t) := \min\{1, t\}$ for $t \ge 0$. Note that $m$ is nondecreasing and subadditive on $[0, \infty)$: $m(u + v) \le m(u) + m(v)$ for all $u, v \ge 0$ (clear when $u + v \le 1$, and when $u + v > 1$ either $\max(u, v) \ge 1$ so $m(u) + m(v) \ge 1$, or $u, v < 1$ so $m(u) + m(v) = u + v > 1 = m(u + v)$). Expanding $3 C_2 - 2 C_3$ gives the exact sum of four nonnegative terms:
$$\begin{aligned}
3 C_2 - 2 C_3
&= \big(3 m(a) + 3 m(b) + 3 m(b + c)\big) - \big(2 m(a + b) + 2 m(b) + 2 m(c)\big) \\
&= 2\big(m(a) + m(b) - m(a + b)\big) + m(a) + 2\big(m(b + c) - m(c)\big) + \big(m(b + c) - m(b)\big) \\
&\ge 0.
\end{aligned}$$
Thus $C_3 \le \frac{3}{2} C_2$. By reflection symmetry ($a \leftrightarrow c$, which swaps $C_2$ and $C_3$), we likewise have $C_2 \le \frac{3}{2} C_3$. Combining with Lemma 1 ($\mathrm{OPT}(s) = \min\{C_2, C_3\}$):
- For deterministic rules: $C_2 \le \frac{3}{2}\min\{C_2, C_3\} = \frac{3}{2}\mathrm{OPT}(s)$ and $C_3 \le \frac{3}{2}\mathrm{OPT}(s)$.
- For the lottery $\mu^*$:
  $$\mathbb{E}_{\mu^*}[\mathrm{SC}(y, s)] = \frac{C_2 + C_3}{2} \le \frac{\min\{C_2, C_3\} + \frac{3}{2}\min\{C_2, C_3\}}{2} = \frac{5}{4}\mathrm{OPT}(s).$$
Tightness holds on $s = (0, 0, 1, 2)$ (where $a = 0, b = 1, c = 1$, $C_2 = 2 = \mathrm{OPT}(s)$, $C_3 = 3$, $\frac{C_2 + C_3}{2} = \frac{5}{2} = \frac{5}{4}\mathrm{OPT}(s)$) and symmetrically on $(0, 1, 2, 2)$. $\square$

---

### 2. Lower Bound: $C^* \ge \frac{5}{4}$ Over All Universally Strategyproof Lotteries

We prove the matching lower bound directly from the raw definition of strategyproofness, without invoking Moulin's or Border–Jordan's characterization theorems and without any anonymity, onto-reports, rank-based, or continuity assumptions (and avoiding any countable intersection across profiles in Theorem 2).

**Lemma 3 (Universal Push Lemma).** *Let $f : \mathbb{R}^4 \to \mathbb{R}$ be deterministic strategyproof. Fix $s \in \mathbb{R}^4$ and $i \in \{1, 2, 3, 4\}$, and set $y := f(s)$.*
1. *(Upward push.) If $s_i < x' \le y$ and $y - x' < 1$, then $y' := f(x', s_{-i})$ satisfies*
   $$\min\{y, \; s_i + 1\} \le y' \le y.$$
2. *(Downward push.) If $y \le x' < s_i$ and $x' - y < 1$, then $y' := f(x', s_{-i})$ satisfies*
   $$y \le y' \le \max\{y, \; s_i - 1\}.$$

*Proof.* For (1), first suppose $x' = y$. At $(y, s_{-i})$, agent $i$ (located at $y$) can misreport $s_i$ to obtain $y$ at cost $0$. Strategyproofness gives $\min\{1, |y' - y|\} \le 0$, so $y' = y$, which satisfies $\min\{y, s_i + 1\} \le y \le y$.

Now suppose $s_i < x' < y$ with $y - x' < 1$. By strategyproofness for agent $i$ at $(x', s_{-i})$ considering the misreport $s_i$,
$$\min\{1, |y' - x'|\} \le \min\{1, |y - x'|\} = y - x' < 1.$$
Because the right-hand side is strictly less than $1$, we obtain $|y' - x'| \le y - x'$, which is equivalent to
$$2x' - y \le y' \le y.$$
By strategyproofness for agent $i$ at $(s_i, s_{-i})$ considering the misreport $x'$,
$$\min\{1, |y' - s_i|\} \ge \min\{1, |y - s_i|\} = \min\{1, y - s_i\}.$$
We consider two exhaustive subcases:
- *Subcase 1 ($y - s_i \le 1$):* Then $|y' - s_i| \ge y - s_i$, so either $y' \ge y$ or $y' \le 2s_i - y$. Since $s_i < x'$, we have $2s_i - y < 2x' - y \le y'$, ruling out the second branch. Hence $y' \ge y$, and combining with $y' \le y$ gives $y' = y = \min\{y, s_i + 1\}$.
- *Subcase 2 ($y - s_i > 1$):* Then $\min\{1, |y' - s_i|\} \ge 1$, so $|y' - s_i| \ge 1$, meaning either $y' \ge s_i + 1$ or $y' \le s_i - 1$. Observe that
  $$(2x' - y) - (s_i - 1) = (x' - s_i) + \big(1 - (y - x')\big) > 0 + 0 = 0,$$
  so $y' \ge 2x' - y > s_i - 1$, ruling out $y' \le s_i - 1$. Hence $y' \ge s_i + 1 = \min\{y, s_i + 1\}$.

In both subcases $\min\{y, s_i + 1\} \le y' \le y$. Part (2) follows by applying part (1) to the reflected deterministic strategyproof rule $\hat{f}(r) := -f(-r)$ at $(-s_i, -s_{-i})$ with $-s_i < -x' \le -y$ and $(-y) - (-x') = x' - y < 1$. $\square$

**Lemma 4 (Diameter-$<1$ Pareto Efficiency).** *Let $f : \mathbb{R}^4 \to \mathbb{R}$ be deterministic strategyproof. Suppose $u < v$ satisfy $v - u < 1$, and suppose $f(u, u, u, u) = u$ and $f(v, v, v, v) = v$. Then for every profile $s \in [u, v]^4$, we have $f(s) \in [u, v]$.*

*Proof.* We first establish a **forbidden strip** property: for every $r \in [u, v]^4$,
$$f(r) \notin (u - 1, u) \cup (v, v + 1).$$
Suppose toward a contradiction that $y_0 := f(r) \in (v, v + 1)$ for some $r \in [u, v]^4$. Set $t := \min\{y_0, u + 1\}$. Since $y_0 > v$ and $v - u < 1 \implies u + 1 > v$, we have $v < t \le y_0 < v + 1$. Define $r^{(j)} := (v, \dots, v, r_{j+1}, \dots, r_4)$ (the first $j$ coordinates set to $v$) and $y_j := f(r^{(j)})$ for $j = 0, 1, 2, 3, 4$. We verify $t \le y_j \le y_0$ by induction on $j$:
- For $j = 0$, $r^{(0)} = r$ and $t \le y_0 \le y_0$.
- For $j - 1 \to j$ ($1 \le j \le 4$), if $r_j = v$ then $r^{(j)} = r^{(j-1)}$ and $y_j = y_{j-1} \in [t, y_0]$. Otherwise $r_j \in [u, v)$ satisfies $r_j < v < t \le y_{j-1} \le y_0 < v + 1$, so $y_{j-1} - v < 1$. Applying Lemma 3(1) to agent $j$ moving from $r_j$ to $v$ yields
  $$\min\{y_{j-1}, \; r_j + 1\} \le y_j \le y_{j-1}.$$
  Since $y_{j-1} \ge t$ and $r_j + 1 \ge u + 1 \ge t$, we obtain $t \le y_j \le y_{j-1} \le y_0$.

At $j = 4$, $r^{(4)} = (v, v, v, v)$, giving $v = f(v, v, v, v) = y_4 \ge t > v$, a contradiction. Applying the same argument to the reflected rule $\hat{f}(s) := -f(-s)$ on $[-v, -u]^4$ rules out $f(r) \in (u - 1, u)$.

Now fix any $s \in [u, v]^4$ and define $w^{(k)} := (s_1, \dots, s_k, u, \dots, u) \in [u, v]^4$ and $z_k := f(w^{(k)})$ for $k = 0, 1, 2, 3, 4$. We show $z_k \in [u, v]$ by induction on $k$:
- For $k = 0$, $z_0 = f(u, u, u, u) = u \in [u, v]$.
- For $k - 1 \to k$ ($1 \le k \le 4$), assume $z_{k-1} \in [u, v]$. At profile $w^{(k)}$, agent $k$ (at $s_k \in [u, v]$) can misreport $u$ to obtain $z_{k-1}$, incurring cost $|s_k - z_{k-1}| \le v - u < 1$. By strategyproofness,
  $$\min\{1, |z_k - s_k|\} \le |s_k - z_{k-1}| \le v - u < 1 \implies |z_k - s_k| \le v - u.$$
  Therefore $z_k \le s_k + (v - u) \le v + (v - u) < v + 1$ and $z_k \ge s_k - (v - u) \ge u - (v - u) > u - 1$, so $z_k \in (u - 1, v + 1)$. Since $w^{(k)} \in [u, v]^4$, the forbidden strip property excludes $z_k \in (u - 1, u) \cup (v, v + 1)$, forcing $z_k \in [u, v]$.

At $k = 4$, $f(s) = z_4 \in [u, v]$. $\square$

**Lemma 5 (Local Monotonicity on Diameter-$<1$ Boxes).** *Under the hypotheses of Lemma 4 ($v - u < 1$, $f(u, u, u, u) = u$, $f(v, v, v, v) = v$), for every $i \in \{1, 2, 3, 4\}$, every $s_{-i} \in [u, v]^3$, and every $u \le x < x' \le v$,*
$$f(x, s_{-i}) \le f(x', s_{-i}).$$

*Proof.* Let $y := f(x, s_{-i})$ and $y' := f(x', s_{-i})$. By Lemma 4, $y, y' \in [u, v]$, so all four distances $|y - x|, |y' - x|, |y' - x'|, |y - x'|$ are at most $v - u < 1$. Strategyproofness for agent $i$ at $x$ and at $x'$ therefore gives the uncapped inequalities $|y - x| \le |y' - x|$ and $|y' - x'| \le |y - x'|$. Squaring both yields
$$(y - y')(y + y' - 2x) = (y - x)^2 - (y' - x)^2 \le 0,$$
$$(y - y')(y + y' - 2x') = (y - x')^2 - (y' - x')^2 \ge 0.$$
Subtracting the second inequality from the first gives $2(y - y')(x' - x) \le 0$. Since $x' - x > 0$, we conclude $y \le y'$. $\square$

**Lemma 6 (Finite-Grid Diagonal Extension).** *Let $f : \mathbb{R}^4 \to \mathbb{R}$ be deterministic strategyproof, let $M \in \mathbb{Z}_{\ge 1}$, and let $\delta > 0$.*
1. *(Rightward extension.) Suppose $u < v_0 < v_1 < \dots < v_M$ satisfy $v_M - u < 1$, $v_{r+1} - v_r = \delta$ for $0 \le r < M$, and $f(q, q, q, q) = q$ for all $q \in \{u, v_0, v_1, \dots, v_M\}$. Set $p := f(u, u, v_0, v_0)$. If $p \le v_0 - 2\delta$, then*
   $$f(u, u, v_M, v_M) = p.$$
2. *(Leftward extension.) Suppose $u_M < \dots < u_1 < u_0 < v$ satisfy $v - u_M < 1$, $u_r - u_{r+1} = \delta$ for $0 \le r < M$, and $f(q, q, q, q) = q$ for all $q \in \{u_M, \dots, u_0, v\}$. Set $p := f(u_0, u_0, v, v)$. If $p \ge u_0 + 2\delta$, then*
   $$f(u_M, u_M, v, v) = p.$$

*Proof.* For (1), we prove $f(u, u, v_r, v_r) = p$ by induction on $r \in \{0, 1, \dots, M\}$. The base $r = 0$ holds by definition. For the inductive step $r \to r + 1$ ($0 \le r < M$), assume $f(u, u, v_r, v_r) = p$. Since $v_{r+1} - u \le v_M - u < 1$ and $f$ is unanimous at both $u$ and $v_{r+1}$, Lemmas 4 and 5 apply on $[u, v_{r+1}]^4$. Setting $w := f(u, u, v_r, v_{r+1})$ and $z := f(u, u, v_{r+1}, v_{r+1})$, Lemmas 4 and 5 (increasing coordinate 4, then coordinate 3, from $v_r$ to $v_{r+1}$) give
$$u \le p = f(u, u, v_r, v_r) \le w \le z \le v_{r+1}.$$
Note that $v_r - p \ge v_0 - p \ge 2\delta > \delta = v_{r+1} - v_r$, and all pairwise distances in $[u, v_{r+1}]$ are strictly less than $1$.
- Comparing $(u, u, v_r, v_r) \to p$ against $(u, u, v_r, v_{r+1}) \to w$, strategyproofness for agent 4 at $v_r$ gives $v_r - p = |p - v_r| \le |w - v_r|$. If $w \in (p, v_r]$ then $|w - v_r| = v_r - w < v_r - p$; if $w \in (v_r, v_{r+1}]$ then $|w - v_r| = w - v_r \le v_{r+1} - v_r = \delta < v_r - p$. Both contradict $v_r - p \le |w - v_r|$, so $w = p$.
- Comparing $(u, u, v_r, v_{r+1}) \to w = p$ against $(u, u, v_{r+1}, v_{r+1}) \to z$, strategyproofness for agent 3 at $v_r$ gives $v_r - p \le |z - v_r|$. Since $p \le z \le v_{r+1}$ and $v_{r+1} - v_r = \delta < v_r - p$, the exact same two cases force $z = p$.

At $r = M$, $f(u, u, v_M, v_M) = p$.

For (2), define the reflected and pair-swapped rule
$$\tilde{f}(s_1, s_2, s_3, s_4) := -f(-s_3, -s_4, -s_1, -s_2).$$
Because the cost $c(-y, -s_i) = c(y, s_i)$ is invariant under negation and relabeling of coordinates preserves strategyproofness, $\tilde{f}$ is deterministic strategyproof, and $\tilde{f}(-q, -q, -q, -q) = -f(q, q, q, q) = -q$ for all $q \in \{u_M, \dots, u_0, v\}$. Applying (1) to $\tilde{f}$ with $\tilde{u} := -v$ and $\tilde{v}_r := -u_r$ (so $\tilde{v}_M - \tilde{u} = v - u_M < 1$, $\tilde{v}_{r+1} - \tilde{v}_r = u_r - u_{r+1} = \delta$, and $\tilde{p} := \tilde{f}(\tilde{u}, \tilde{u}, \tilde{v}_0, \tilde{v}_0) = -p \le -u_0 - 2\delta = \tilde{v}_0 - 2\delta$) yields $-f(u_M, u_M, v, v) = \tilde{f}(\tilde{u}, \tilde{u}, \tilde{v}_M, \tilde{v}_M) = -p$, hence $f(u_M, u_M, v, v) = p$. $\square$

We now assemble the two-profile Yao bound. For any integer $m \ge 4$, define the rational parameters
$$a := \frac{m - 1}{m} = 1 - \frac{1}{m}, \qquad h := \frac{a}{2}, \qquad \delta := \frac{h}{m} = \frac{m - 1}{2m^2},$$
the five anchor points $x_k := k h$ ($k = 0, 1, 2, 3, 4$, so $x_0 = 0, x_1 = \frac{a}{2}, x_2 = a, x_3 = \frac{3a}{2}, x_4 = 2a$), the finite grid of $4m + 1$ points
$$Q_m := \{j \delta : j = 0, 1, \dots, 4m\} \subset [0, 2a],$$
and the two test profiles
$$s^* := (0, 0, a, 2a), \qquad s^{**} := (0, a, 2a, 2a).$$
Observe the exact parameter inequalities for every $m \ge 4$:
- $\frac{3}{4} \le a < 1$, hence $2a \ge \frac{3}{2} > 1$;
- $h = m\delta \ge 4\delta$;
- $a + 2\delta = 1 - \frac{1}{m} + \frac{m - 1}{m^2} = 1 - \frac{1}{m^2} < 1$;
- $a - 2\delta = \frac{(m - 1)^2}{m^2} > 0$.

By Lemma 1, $\mathrm{OPT}(s^*) = \min\{\mathrm{SC}(0, s^*), \mathrm{SC}(a, s^*)\} = \min\{a + 1, 3a\} = 1 + a$ (since $a > \frac{1}{2}$ and $2a > 1$), and symmetrically $\mathrm{OPT}(s^{**}) = 1 + a$.

**Theorem 1 (Deterministic two-profile sum bound).** *Fix any integer $m \ge 4$. Let $f : \mathbb{R}^4 \to \mathbb{R}$ be any deterministic strategyproof rule satisfying $f(q, q, q, q) = q$ for all $q \in Q_m$. Then either $f(s^*) \ge a - 2\delta$ or $f(s^{**}) \le a + 2\delta$. Consequently,*
$$\max\big\{\mathrm{SC}(f(s^*), s^*), \; \mathrm{SC}(f(s^{**}), s^{**})\big\} \ge 3a,$$
*and*
$$\mathrm{SC}(f(s^*), s^*) + \mathrm{SC}(f(s^{**}), s^{**}) \ge 1 + 4a.$$

*Proof.* Note that $\{x_0, x_1, x_2, x_3, x_4\} \subset Q_m$ since $x_k = (k m)\delta$. Set $p_1 := f(x_1, x_1, x_2, x_2)$ and $p_2 := f(x_2, x_2, x_3, x_3)$. Since $x_2 - x_1 = x_3 - x_2 = h < \frac{1}{2} < 1$, Lemma 4 gives $p_1 \in [x_1, x_2]$ and $p_2 \in [x_2, x_3]$. We consider two exhaustive cases.

**Case I: $p_1 \ge x_2 - 2\delta$.**
Since $x_2 - x_1 = h \ge 4\delta$, we have $p_1 \ge x_2 - 2\delta \ge x_1 + 2\delta$. Apply Lemma 6(2) (leftward extension) with $v = x_2$, $u_r = x_1 - r\delta$ ($0 \le r \le m$, so $u_0 = x_1$, $u_m = x_0 = 0$, and $v - u_m = a < 1$). This yields
$$f(0, 0, a, a) = f(x_0, x_0, x_2, x_2) = p_1 \in [a - 2\delta, a].$$
Now consider profile $s^* = (0, 0, a, 2a)$. Agent 4 (at $2a$) can misreport $a$ to obtain $f(0, 0, a, a) = p_1$, incurring cost
$$c(p_1, 2a) = \min\{1, 2a - p_1\} = 2a - p_1 \le a + 2\delta = 1 - \frac{1}{m^2} < 1.$$
By strategyproofness of agent 4 at $s^*$,
$$\min\{1, |f(s^*) - 2a|\} \le 2a - p_1 \le a + 2\delta < 1 \implies |f(s^*) - 2a| \le a + 2\delta \implies f(s^*) \ge 2a - (a + 2\delta) = a - 2\delta.$$

We claim that $\mathrm{SC}(y, s^*) \ge 3a$ for every $y \ge a - 2\delta$:
- *Subcase $y \in [a - 2\delta, a]$:* Write $t := a - y \in [0, 2\delta]$. Then $0 < a - 2\delta \le a - t < 1$, $0 \le t < 1$, and $a + t \le a + 2\delta < 1$, so
  $$\mathrm{SC}(y, s^*) = 2(a - t) + t + (a + t) = 3a.$$
- *Subcase $y \in (a, 2a]$:* Write $t := y - a \in (0, a]$. Then $\min\{1, a + t\} \ge a$ and $t, a - t < 1$, so
  $$\mathrm{SC}(y, s^*) = 2\min\{1, a + t\} + t + (a - t) \ge 2a + a = 3a.$$
- *Subcase $y > 2a$:* Since $2a > 1$ and $y - a > a$,
  $$\mathrm{SC}(y, s^*) = 2 \cdot 1 + \min\{1, y - a\} + \min\{1, y - 2a\} \ge 2 + a > 3a.$$
Thus $\mathrm{SC}(f(s^*), s^*) \ge 3a$, while $\mathrm{SC}(f(s^{**}), s^{**}) \ge \mathrm{OPT}(s^{**}) = 1 + a$, giving $\mathrm{SC}(f(s^*), s^*) + \mathrm{SC}(f(s^{**}), s^{**}) \ge 1 + 4a$.

**Case II: $p_1 < x_2 - 2\delta$.**
We first prove that $p_2 < x_2 + 2\delta$. Suppose for contradiction that $p_2 \ge x_2 + 2\delta$. Since $x_3 - x_1 = 2h = a < 1$:
- Applying Lemma 6(1) (rightward extension) on $[x_1, x_3]$ with $u = x_1$, $v_r = x_2 + r\delta$ ($0 \le r \le m$) to $p_1 < x_2 - 2\delta$ gives $f(x_1, x_1, x_3, x_3) = p_1 < x_2 - 2\delta$.
- Applying Lemma 6(2) (leftward extension) on $[x_1, x_3]$ with $v = x_3$, $u_r = x_2 - r\delta$ ($0 \le r \le m$) to $p_2 \ge x_2 + 2\delta$ gives $f(x_1, x_1, x_3, x_3) = p_2 \ge x_2 + 2\delta$.

This yields $x_2 - 2\delta > f(x_1, x_1, x_3, x_3) \ge x_2 + 2\delta$, contradicting $\delta > 0$. Therefore $p_2 < x_2 + 2\delta$.

Since $x_3 - x_2 = h \ge 4\delta$, we have $p_2 < x_2 + 2\delta \le x_3 - 2\delta$. Applying Lemma 6(1) (rightward extension) on $[x_2, x_4]$ (length $a < 1$) with $u = x_2$ and $v_r = x_3 + r\delta$ ($0 \le r \le m$) gives
$$f(a, a, 2a, 2a) = f(x_2, x_2, x_4, x_4) = p_2 \in [a, a + 2\delta).$$
Now consider profile $s^{**} = (0, a, 2a, 2a)$. Agent 1 (at $0$) can misreport $a$ to obtain $f(a, a, 2a, 2a) = p_2$, incurring cost
$$c(p_2, 0) = \min\{1, p_2\} = p_2 < a + 2\delta < 1.$$
By strategyproofness of agent 1 at $s^{**}$,
$$\min\{1, |f(s^{**}) - 0|\} \le p_2 < a + 2\delta < 1 \implies |f(s^{**})| < a + 2\delta \implies f(s^{**}) \le a + 2\delta.$$

For any $y \le a + 2\delta$, the reflection $\tilde{y} := 2a - y$ satisfies $\tilde{y} \ge a - 2\delta$ and $\mathrm{SC}(y, s^{**}) = \mathrm{SC}(\tilde{y}, s^*) \ge 3a$ by the three subcases proved in Case I. Hence $\mathrm{SC}(f(s^{**}), s^{**}) \ge 3a$, while $\mathrm{SC}(f(s^*), s^*) \ge \mathrm{OPT}(s^*) = 1 + a$, again yielding $\mathrm{SC}(f(s^*), s^*) + \mathrm{SC}(f(s^{**}), s^{**}) \ge 1 + 4a$. $\square$

**Theorem 2 (Impossibility for all USP lotteries and deterministic rules).** *Let $(\Omega, \mathcal{F}, \mathbb{P}, \{f_\omega\})$ be any USP randomized rule achieving finite approximation ratio $C$ on every profile $s \in \mathbb{R}^4$ (including zero-optimum profiles). Then $C \ge \frac{5}{4}$. If the rule is deterministic, $C \ge \frac{3}{2}$.*

*Proof.* Fix any integer $m \ge 4$. For every $q \in Q_m$, the unanimous profile $s_q := (q, q, q, q)$ has $\mathrm{OPT}(s_q) = 0$. Because $X_{s_q}(\omega) = \mathrm{SC}(f_\omega(s_q), s_q) = 4\min\{1, |f_\omega(s_q) - q|\} \ge 0$ satisfies $\mathbb{E}[X_{s_q}] \le C \cdot 0 = 0$, the measurable event
$$E_q := \{\omega \in \Omega : X_{s_q}(\omega) = 0\} = \{\omega \in \Omega : f_\omega(q, q, q, q) = q\}$$
has $\mathbb{P}(E_q) = 1$. Since $Q_m$ is finite ($|Q_m| = 4m + 1$), the finite intersection $E_m := \bigcap_{q \in Q_m} E_q$ is $\mathcal{F}$-measurable and satisfies $\mathbb{P}(E_m) = 1$.

For every $\omega \in E_m$, the deterministic strategyproof rule $f_\omega$ satisfies the hypotheses of Theorem 1, so pointwise on $E_m$,
$$X_{s^*}(\omega) + X_{s^{**}}(\omega) \ge 1 + 4a.$$
Because $X_{s^*}$ and $X_{s^{**}}$ are nonnegative and $\mathcal{F}$-measurable, linearity and monotonicity of expectation give
$$2 C (1 + a) = C \cdot \mathrm{OPT}(s^*) + C \cdot \mathrm{OPT}(s^{**}) \ge \mathbb{E}[X_{s^*}] + \mathbb{E}[X_{s^{**}}] = \mathbb{E}[X_{s^*} + X_{s^{**}}] \ge (1 + 4a)\mathbb{P}(E_m) = 1 + 4a.$$
Dividing by $2(1 + a)$ and substituting $a = \frac{m - 1}{m}$ yields
$$C \ge \frac{1 + 4a}{2(1 + a)} = \frac{5m - 4}{4m - 2} = \frac{5}{4} - \frac{3}{4(2m - 1)}.$$
Taking $m \to \infty$ gives $C \ge \frac{5}{4}$.

If the rule is deterministic (i.e., $f_\omega \equiv f$), then $f(q, q, q, q) = q$ for all $q \in Q_m$, and Theorem 1 gives $\max\{\mathrm{SC}(f(s^*), s^*), \mathrm{SC}(f(s^{**}), s^{**})\} \ge 3a$, so
$$C \ge \frac{3a}{1 + a} = \frac{3m - 3}{2m - 1} = \frac{3}{2} - \frac{3}{2(2m - 1)} \xrightarrow{m \to \infty} \frac{3}{2}.$$
Combined with Proposition 1, this proves $C^* = \frac{5}{4}$ and $C_{\mathrm{det}}^* = \frac{3}{2}$. $\square$

---

### 3. Remark: Unanimity Is Forced Even Without Zero-Optimum Profiles

Suppose a USP rule satisfies $\mathbb{E}[\mathrm{SC}(f_\omega(s), s)] \le C \cdot \mathrm{OPT}(s)$ for a finite constant $C$ on all profiles with $\mathrm{OPT}(s) > 0$, without imposing the inequality on zero-optimum profiles. Fix any $q \in \mathbb{R}$, $t \in (0, 1]$, and $\eta \in (0, 1)$, and consider the positive-optimum profile $s_\eta := (q, q, q, q + \eta)$, which satisfies $\mathrm{OPT}(s_\eta) = \eta$. For any deterministic strategyproof rule $f$ with $|f(q, q, q, q) - q| \ge t$, agent 4 at $(q, q, q, q)$ (true location $q$) can misreport $q + \eta$ to obtain $f(s_\eta)$, so strategyproofness implies
$$\min\{1, |f(s_\eta) - q|\} \ge \min\{1, |f(q, q, q, q) - q|\} \ge t.$$
Since agents $1, 2, 3$ are located at $q$ in $s_\eta$, we obtain $\mathrm{SC}(f(s_\eta), s_\eta) \ge 3\min\{1, |f(s_\eta) - q|\} \ge 3t$. Note that for $t \in (0, 1]$, the event $\{|f_\omega(q, q, q, q) - q| \ge t\} = \{4\min\{1, |f_\omega(s_q) - q|\} \ge 4t\} = \{X_{s_q} \ge 4t\}$ belongs to $\mathcal{F}$ directly from the measurability of $X_{s_q}$ in the Model. Therefore,
$$3t \cdot \mathbb{P}\big(|f_\omega(q, q, q, q) - q| \ge t\big) \le \mathbb{E}\big[\mathrm{SC}(f_\omega(s_\eta), s_\eta)\big] \le C \cdot \eta.$$
Letting $\eta \to 0^+$ forces $\mathbb{P}(|f_\omega(q, q, q, q) - q| \ge t) = 0$ for every $t \in (0, 1]$; taking a countable union over $t = 1/k$ ($k \in \mathbb{N}$) yields $\mathbb{P}(f_\omega(q, q, q, q) = q) = 1$. Hence Theorem 2 and $C^* = \frac{5}{4}$ continue to hold verbatim even if zero-optimum profiles are omitted from the guarantee.

## Adversarial checks

1. **Genuine existence of non-Moulin unanimous strategyproof rules (and why single-anchor separated-cluster Yao bounds fail).**
   Under uncapped cost $|s_i - y|$, every unanimous deterministic SP rule is a Moulin generalized median rule (in particular, coordinatewise monotone). Under capped cost $\min\{1, |s_i - y|\}$, this fails: for any $p, q \in \mathbb{R}$, the rules
   $$f_p(s) := \begin{cases} s_{(2)} & \text{if } s_{(4)} \ge p + 1, \\ \mathrm{med}(s_1, s_2, s_3, s_4, p) & \text{if } s_{(4)} < p + 1, \end{cases}
   \qquad
   g_q(s) := \begin{cases} s_{(3)} & \text{if } s_{(1)} \le q - 1, \\ \mathrm{med}(s_1, s_2, s_3, s_4, q) & \text{if } s_{(1)} > q - 1 \end{cases}$$
   are unanimous and 100% deterministic SP on $\mathbb{R}^4$, yet non-monotone (e.g., $f_{1/2}(0, 0, 1, 1) = \frac{1}{2} > 0 = f_{1/2}(0, 0, 1, \frac{3}{2})$). Crucially, on separated single-anchor pairs such as $h_{\mathrm{sep}} = (0, \frac{9}{10}, 5, 5)$ and $v_{\mathrm{sep}} = (0, 0, 5, \frac{59}{10})$ (both with $\mathrm{OPT} = 2$), the single rule $f_{49/10}$ outputs $\frac{49}{10}$ on $h_{\mathrm{sep}}$ (cost $\frac{11}{5}$) and $0$ on $v_{\mathrm{sep}}$ (cost $2$), achieving average ratio $\frac{21}{20} = 1.05 < \frac{5}{4}$. Our proof defeats $f_p, g_q$ and all non-Moulin rules because $s^* = (0, 0, a, 2a)$ and $s^{**} = (0, a, 2a, 2a)$ share the common midpoint $a$ with both half-blocks $[0, a]$ and $[a, 2a]$ of length $a < 1$, forcing local Moulin-like rigidity across the shared overlap $[a/2, 3a/2]$ (also of length $a < 1$).

2. **Why coarse grids fail without intermediate points in $Q_m$.**
   On the coarse 3-point domain $\{0, a, 2a\}$ alone (with $a = \frac{9}{10}$), setting $f(0, 0, a, a) = f(0, 0, a, 2a) = 0$ and $f(0, a, 2a, 2a) = f(a, a, 2a, 2a) = 2a$ creates an exact tie at $a$ ($|a - 0| = a = |a - 2a|$) that avoids any SP violation on $\{0, a, 2a\}^4$ while attaining ratio $1$ on both $s^*$ and $s^{**}$. Introducing the fine grid $Q_m \subset [0, 2a]$ with step $\delta = \frac{a}{2m}$ breaks that tie via Lemma 6, leaving zero wiggle room at $x_2 = a$.

3. **Zero hidden structural or measure-theoretic assumptions.**
   - *No anonymity / rank-based / onto-reports assumption:* Lemma 6(2) explicitly uses the pair-swapping reflection $\tilde{f}(s_1, s_2, s_3, s_4) = -f(-s_3, -s_4, -s_1, -s_2)$ so the fixed ordered split $\{1, 2\}$ vs. $\{3, 4\}$ is respected for completely asymmetric rules (including dictators $f(s) = s_i$ and asymmetric committees).
   - *Boundary precision:* Both Case I ($p_1 \ge x_2 - 2\delta$) and Case II ($p_1 < x_2 - 2\delta$) rely on $h = m\delta \ge 4\delta$ and $a + 2\delta = 1 - \frac{1}{m^2} < 1$ (valid for all $m \ge 4$). Notably, the subcase $y \in [a - 2\delta, a]$ incurs $\mathrm{SC}(y, s^*) = 2(a - t) + t + (a + t) = 3a$ with **zero $\delta$-loss**.
   - *Measurability:* Theorem 2 avoids intersecting infinitely many profile events—it intersects only the $|Q_m| = 4m + 1$ measurable events $E_q = \{X_{s_q} = 0\}$—while using standard countable additivity of the probability space $(\Omega, \mathcal{F}, \mathbb{P})$ solely to deduce $\mathbb{P}(X_{s_q} = 0) = 1$ from $X_{s_q} \ge 0$ and $\mathbb{E}[X_{s_q}] = 0$ (and requiring measurability only of $X_s$ for each profile $s$, not of $\omega \mapsto f_\omega(s)$).

4. **Exact-arithmetic automated verification (`verify.py`).**
   The standalone Python standard-library script `verify.py` runs with `PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3` in ~2 seconds using exact `fractions.Fraction` arithmetic and passes all five independent verification pillars (exit code 0):
   - **Pillar 1 (Upper bound):** Verifies 419,904 single-agent deviations for $f_2, f_3$ on a 9-point grid; verifies $\mathrm{OPT} = \min(C_2, C_3)$, the sum-of-nonnegative-terms identity, $3 C_2 \ge 2 C_3$, and $3 C_3 \ge 2 C_2$ at all 27 vertices of the exact hyperplane arrangement $\{a, b, c \in \{0, 1, 2\},\, a+b=1,\, b+c=1,\, a+b+c=1\}$ on $[0, 2]^3$ (with 8 tight vertices attaining exact $\frac{5}{4}$).
   - **Pillar 2 (Piecewise-linear cost bounds):** Verifies exact breakpoint minimization of $\mathrm{OPT}(s^*)$, $\mathrm{OPT}(s^{**})$, $\min_{y \ge a - 2\delta}\mathrm{SC}(y, s^*) = 3a$, and $\min_{y \le a + 2\delta}\mathrm{SC}(y, s^{**}) = 3a$ for $m \in \{4, 5, 6, 8, 10, 20, 50, 100, 1000\}$ (yielding $C^* \ge \frac{2498}{1999} \approx 1.249625$ at $m = 1000$).
   - **Pillar 3 (Machine-certified refutation over all real-valued $f : \mathcal{P}_m \to \mathbb{R}$):** For $m \in \{4, 5, 6, 8, 10\}$, constructs the exact finite profile graph $\mathcal{P}_m$ ($283$ to $691$ profiles, $803$ to $2333$ single-agent SP edges) and runs exact `Fraction` closed-interval worklist propagation using **only** raw strategyproofness and unanimity on $Q_m$ (without assuming Lemmas 3–6, monotonicity, Pareto efficiency, or output discretization). Every closed cell of the cover of $[x_1, x_2] \times [x_2, x_3]$ is either refuted to $\emptyset$ or forced into $f(s^*) \ge a - 2\delta$ or $f(s^{**}) \le a + 2\delta$, independently machine-certifying $C^* \ge \frac{23}{19} \approx 1.210526$ at $m = 10$ with 0 failures.
   - **Pillar 4 (Adversarial rule-family battery):** Exhaustively enumerates all $166$ nontrivial 4-agent monotone Boolean committee rules ($D(4) - 2 = 166$, covering all non-anonymous coalition/dictatorial rules), plus phantom generalized medians, 2-agent non-anonymous phantom rules, and the grid-verified non-Moulin SP rules $f_p, g_q$; confirms every rule obeys $\mathrm{SC}(s^*) + \mathrm{SC}(s^{**}) \ge 1 + 4a$ (while confirming $f_{49/10}$ beats $\frac{5}{4}$ on the separated pair $\{h_{\mathrm{sep}}, v_{\mathrm{sep}}\}$).
   - **Pillar 5 (Zero-optimum-free remark & supplemental deterministic check):** Verifies the exact breakpoint inequalities $\mathrm{OPT}(q, q, q, q + \eta) = \eta$ and $\mathrm{SC}(y, s_\eta) \ge 3t$ for $|y - q| \ge t$ (Section 3), together with a supplemental deterministic sanity check $\min_{y \le 2} \mathrm{SC}(y, (0, a, 3, 3)) = 2 + a$.

## Lean plan

The entire proof is elementary, self-contained, and avoids Moulin/Border–Jordan representation theorems, making it unusually clean to formalize in Lean 4 with Mathlib (`Mathlib.Data.Real.Basic`, `Mathlib.Order.Fin.Basic`, `Mathlib.MeasureTheory.Integral.Bochner.Basic`). A modular formalization splits into five files:

1. **`Defs.lean` (Model & Core Cost Algebra):**
   - `abbrev Profile := Fin 4 → ℝ`
   - `def cost (y x : ℝ) : ℝ := min 1 |x - y|`
   - `def sc (y : ℝ) (s : Profile) : ℝ := ∑ i : Fin 4, cost y (s i)`
   - `def opt (s : Profile) : ℝ := sInf (Set.range (fun y => sc y s))`
   - `def Strategyproof (f : Profile → ℝ) : Prop := ∀ (s : Profile) (i : Fin 4) (x' : ℝ), cost (f s) (s i) ≤ cost (f (Function.update s i x')) (s i)`
   - `structure USPRule (Ω : Type*) [MeasurableSpace Ω]` carrying a `ProbabilityMeasure Ω` (or `Measure Ω` with `[IsProbabilityMeasure μ]`), `rule : Ω → Profile → ℝ`, `sp : ∀ ω, Strategyproof (rule ω)`, and `meas : ∀ s, Measurable (fun ω => sc (rule ω s) s)`.
   - Helper lemmas: `cost_nonneg`, `cost_le_one`, `cost_eq_zero_iff`, `cost_neg_neg` (`cost (-y) (-x) = cost y x`), and `min_one_subadditive` (`min 1 (u + v) ≤ min 1 u + min 1 v` for `0 ≤ u, 0 ≤ v`, discharged by `linarith` after `min_cases`).

2. **`UpperBound.lean` (Lemma 1, Lemma 2, Proposition 1):**
   - `def sorted (s : Profile) : Fin 4 → ℝ` via `Tuple.sort` / `Finset.orderEmbOfFin` (or direct explicit sorting permutation `∃ σ : Equiv.Perm (Fin 4), Monotone (s ∘ σ)`).
   - `theorem opt_eq_min_s2_s3 (s : Profile) : opt s = min (sc (s2 s) s) (sc (s3 s) s)`: prove `∀ y, min (sc (s2 s) s) (sc (s3 s) s) ≤ sc y s` directly by case-splitting `y` against the 4 sorted coordinates and applying piecewise concavity / explicit `linarith` on each interval `[s_(k), s_(k+1)]` (actually simpler than importing general concavity: for `y ∈ [s_(k), s_(k+1)]`, write `y = (1 - t) * s_(k) + t * s_(k+1)` with `t ∈ [0, 1]` and prove `min 1 ((1 - t) * u + t * v) ≥ (1 - t) * min 1 u + t * min 1 v` by `nlinarith`!).
   - `theorem sp_s2 : Strategyproof f2` and `theorem sp_s3 : Strategyproof f3`: characterize `f2 (Function.update s i x)` as `max z1 (min z2 x)` where `z1 ≤ z2 ≤ z3` are the sorted remaining 3 coordinates, then discharge `cost` monotonicity by `linarith` + `abs_cases`.
   - `theorem upper_bound_5_4 (s : Profile) : (sc (f2 s) s + sc (f3 s) s) / 2 ≤ (5 / 4 : ℝ) * opt s`: prove `3 * C2 - 2 * C3 ≥ 0` directly from the 4-term identity and `min_one_subadditive` via `linarith`; deduce `C2 ≤ (3/2) * opt s`, `C3 ≤ (3/2) * opt s`, and the `5/4` bound. Construct `μ_star` on `Ω = Bool` with uniform probability measure (`PMF.uniformOfFintype Bool`).

3. **`LocalRigidity.lean` (Lemmas 3, 4, 5, 6):**
   - `lemma universal_push_up` & `lemma universal_push_down` (Lemma 3): pure `linarith` + `abs_cases` + `min_cases`, with `down` derived by applying `up` to `fun r => -f (fun i => -r i)`.
   - `lemma forbidden_strip` & `lemma pareto_lt_one` (Lemma 4): 4-step `Fin 4` induction (or explicit 4 sequential `Function.update` steps—even shorter in Lean than a general loop!).
   - `lemma local_monotone` (Lemma 5): 3 lines using `nlinarith` on `(y - x)^2 ≤ (y' - x)^2` and `(y' - x')^2 ≤ (y - x')^2`.
   - `lemma diag_ext_right` & `lemma diag_ext_left` (Lemma 6): `Nat.induction` on `r ≤ M`, with `left` derived via the pair-swapping reflection `fun s => -f ![-(s 2), -(s 3), -(s 0), -(s 1)]`.

4. **`LowerBound.lean` (Theorems 1 & 2, and Positive-Optimum Remark):**
   - `lemma sc_s_star_ge (m : ℕ) (hm : 4 ≤ m) (y : ℝ) (hy : a m - 2 * δ m ≤ y) : 3 * a m ≤ sc y (sStar m)`: direct 3-way split on `y ≤ a`, `y ≤ 2*a`, `2*a < y`, discharged by `linarith` / `field_simp` / `norm_num`.
   - `theorem det_two_profile_bound (m : ℕ) (hm : 4 ≤ m) (f : Profile → ℝ) (hf : Strategyproof f) (hun : ∀ j : Fin (4 * m + 1), f (fun _ => (j : ℝ) * δ m) = (j : ℝ) * δ m) : sc (f (sStar m)) (sStar m) + sc (f (sDStar m)) (sDStar m) ≥ 1 + 4 * a m`: direct Case I / Case II split using `diag_ext_left` and `diag_ext_right`.
   - `theorem usp_lower_bound (M : USPRule Ω) (C : ℝ) (hC : ∀ s, ∫ ω, sc (M.rule ω s) s ∂M.μ ≤ C * opt s) : (5 / 4 : ℝ) ≤ C`: for each `m ≥ 4`, use `MeasureTheory.ae_eq_zero_of_integral_eq_zero` on each of the `4 * m + 1` unanimous profiles, combine via `Filter.Eventually.all` over `Fin (4 * m + 1)` (finite intersection, no countable-choice overhead!), integrate `1 + 4 * a m ≤ X_{s*} + X_{s**}` via `integral_mono_ae` and `integral_add`, deduce `(5 * m - 4 : ℝ) / (4 * m - 2) ≤ C`, and finish by `le_of_tendsto` as `m → ∞`.

5. **`Main.lean` (Assembly & Tightness):**
   - Package `theorem fe241_infimum_eq_five_fourths : sInf {C : ℝ | ∃ M, AchievesRatio M C} = 5 / 4` (using `le_antisymm` and `csInf_le` / `le_csInf`) and `theorem fe241_det_infimum_eq_three_halves`.
