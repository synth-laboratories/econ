# FE277 · Technical summary

**Question.** For fixed $s > 0$, $r > 0$, and $k \in (0, 1)$, does the best-response coordination differential inclusion
$$y' = \frac{r}{s}(x - k), \qquad x' \in \begin{cases} \{1 - x\} & x > y, \\ [-x,\, 1 - x] & x = y, \\ \{-x\} & x < y \end{cases}$$
admit a single cycle $\Gamma \subset [0, 1] \times \mathbb{R}$ equal to the $\omega$-limit set of every locally absolutely continuous trajectory on $[0, \infty)$ starting in $[0, 1] \times \mathbb{R} \setminus \{(k, k)\}$ under arbitrary tie-breaking?

**Answer.** **Yes.** For every $(s, r, k) \in (0, \infty)^2 \times (0, 1)$, there is a unique cycle $\Gamma$ (as a subset of $[0, 1] \times \mathbb{R}$), and $\omega(x, y) = \Gamma$ for every admissible trajectory starting outside $(k, k)$. This resolves the best-response branch of the uniqueness conjecture in Loginov (2022).

## Model and exact theorem

Set $\alpha := r/s > 0$, $x_- := \frac{\alpha k}{1 + \alpha}$, and $x_+ := \frac{1 + \alpha k}{1 + \alpha}$, so $0 < x_- < k < x_+ < 1$.

- **Admissible trajectory (`Admissible`):** $(x, y) : [0, \infty) \to \mathbb{R}^2$ with $x(0) \in [0, 1]$ and $x', y' \in L^1_{\mathrm{loc}}([0, \infty))$ such that $(x(t), y(t)) = (x(0), y(0)) + \int_0^t (x'(u), y'(u))\,du$ for all $t \ge 0$ and the differential laws hold Lebesgue-a.e. on $[0, \infty)$, with no fixed selection on $x = y$.
- **Cycle (`IsCycle`):** The image $\{(x(t), y(t)) : t \ge 0\} \subset [0, 1] \times \mathbb{R}$ of a nonconstant periodic admissible solution of period $T > 0$, compared as sets.
- **Limit set (`omegaLimit`):** All limits of $(x(t_j), y(t_j))$ along sequences $t_j \to \infty$.

**Theorem (`FE277.fe277_main`).** For all $s > 0$, $r > 0$, $k \in (0, 1)$:
1. There is a unique $\Delta^* > 0$ solving
   $$\Psi_k(\Delta) := (1 - k)\,h\!\left(\frac{\Delta}{2(1 - k)}\right) + k\,h\!\left(\frac{\Delta}{2k}\right) = 1 + \frac{1}{\alpha}, \qquad h(u) := u\,\frac{e^{2u} + 1}{e^{2u} - 1} = u\coth u.$$
2. With $E_1^* := e^{\Delta^*/(1 - k)}$ and $E_2^* := e^{\Delta^*/k}$, the diagonal crossing points
   $$a^* := \frac{E_1^* - 1}{E_1^* E_2^* - 1} \in (0, x_-), \qquad b^* := \frac{E_2^*(E_1^* - 1)}{E_1^* E_2^* - 1} \in (x_+, 1)$$
   define an explicit piecewise-$C^1$ periodic solution $(x^*, y^*)$ of period $T^* = T_+^* + T_-^* = \frac{\Delta^*}{1 - k} + \frac{\Delta^*}{k} = \frac{\Delta^*}{k(1 - k)}$ whose image $\Gamma = \Gamma_+ \cup \Gamma_- \subset [a^*, b^*] \times \mathbb{R}$ is the unique cycle of the system.
3. Every admissible trajectory starting in $[0, 1] \times \mathbb{R} \setminus \{(k, k)\}$ satisfies $\omega(x, y) = \Gamma$.

## Proof architecture

The proof is completely elementary and avoids Filippov existence machinery or nonlinear AC chain rules:

1. **AC integration by parts & universal bounds (Lemma 1):** Fubini-based integration by parts for integral-represented AC functions applied to $e^t x$ and $e^t(1 - x)$ proves forward invariance $x(t) \in [0, 1]$. All three inclusion branches yield $(1 + \alpha)(x_- - x) \le z' \le (1 + \alpha)(x_+ - x)$ a.e. for $z := x - y$.
2. **Global diagonal escape (Lemma 3):** Negating $\exists t_1 \ge 0,\; z(t_1) \neq 0$ forces $x \equiv y$ everywhere, hence $x(t) - k = (x(0) - k)e^{\alpha t}$, contradicting $x(t) \in [0, 1]$ for $x(0) \neq k$. This rules out eternal sliding on the repelling segment $[x_-, x_+]$, eternal Cantor-set chattering, and entry to $(k, k)$ from outside.
3. **First integrals and Poincaré return map (Lemma 2):** On $[0, 1) \times \mathbb{R}$ and $(0, 1] \times \mathbb{R}$, $H_+(x, y) = y + \alpha x + \alpha(1 - k)\ln(1 - x)$ and $H_-(x, y) = y + \alpha x - \alpha k\ln x$ restrict to unimodal/anti-unimodal diagonal functions $g_\pm(x) = H_\pm(x, x)$ with extrema at $x_+$ and $x_-$. Matching $g_+(F(a)) = g_+(a)$ and $g_-(G(b)) = g_-(b)$ defines continuous, strictly decreasing half-maps $F : [0, x_-] \to (x_+, 1)$ and $G : [x_+, 1] \to (0, x_-)$, so $P := G \circ F : [0, x_-] \to (0, x_-)$ is continuous and strictly increasing with $P(0) > 0$ and $P(x_-) < x_-$.
4. **Exact half-plane legs & forced transversal capture (Lemma 4):** Closed-form exponential integration on strict half-planes yields finite return times $t_* < \infty$, algebraic conservation of $H_\pm$ (handling boundary starts $x \in \{0, 1\}$ without singular logarithms), and landing points outside $[x_-, x_+]$. Universal bounds on $z'$ force strict transversal crossings at every hit in $[0, x_-) \cup (x_+, 1]$, producing alternating crossings $(a_n, a_n)$ and $(b_n, b_n)$ with $a_n = P^n(a_0)$ and $b_n = F(a_n)$.
5. **Fixed-point uniqueness & global monotone convergence (Lemma 5):** Existence of $a^*$ follows from IVT on $P(a) - a$. At any fixed point, solving $(1 - a)/(1 - b) = E_1$ and $b/a = E_2$ and applying $\frac{2(E_1 E_2 - 1)}{(E_1 - 1)(E_2 - 1)} = \frac{E_1 + 1}{E_1 - 1} + \frac{E_2 + 1}{E_2 - 1}$ yields $\Psi_k(\Delta) = 1 + 1/\alpha$. Strict positivity of $h'(u) = e^{2u} q(2u)/(e^{2u} - 1)^2$ (via $q(w) = e^w - e^{-w} - 2w$, $q'(w) = (e^{w/2} - e^{-w/2})^2 > 0$) makes $\Psi_k$ strictly increasing, proving uniqueness of $a^*$ and monotone convergence $a_n \to a^*$, $b_n \to b^*$.
6. **Periodic orbit, limit set, and cycle uniqueness (Lemma 6 & Main Theorem):** Explicit periodic concatenation gives $(x^*, y^*)$ tracing $\Gamma = \Gamma_+ \cup \Gamma_-$. Leg durations converge to $T_+^*, T_-^* > 0$, forcing $t_n, s_n \to \infty$; continuity of $H_\pm, g_\pm$ proves $\omega(x, y) \subseteq \Gamma$, and IVT on $x$ plus linearity of $H_\pm$ in $y$ proves $\Gamma \subseteq \omega(x, y)$. Time-shifting any nonconstant periodic solution to a point outside $(k, k)$ yields $\Gamma' = \Gamma$.

## Lean verification

The formalization in [Solution.lean](lean/Solution.lean) (2,943 lines) proves:

```lean
theorem fe277_main {s r k : ℝ} (hs : 0 < s) (hr : 0 < r) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃! Γ : Set (ℝ × ℝ),
      IsCycle s r k Γ ∧
      ∀ sol : ℝ → ℝ × ℝ, Admissible s r k sol → sol 0 ≠ (k, k) → omegaLimit sol = Γ
```

- **Toolchain & replay:** Lean `4.36.0`, two independent `leanchecker` kernel replays passed (`replay_passed: true`) with identical hashes:
  - Source SHA-256: `80d30859c9339e475ab40465fcb984f12c2f80d5ae4918c3ed1ce9559719b34e`
  - `.olean` SHA-256: `84d73b530dde097614f044bdc44dd1945e46806a96bd18e4a351fdf6cc7a2480`
- **Axioms & hygiene:** `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, or `implemented_by`.
- **Reviews & auxiliary checks:** Mathematical review `verified` / `full` / `novel`, independent Lean fidelity & scope review `ACCEPT` ([scope.md](review/scope.md)), and standalone Python verification (`verify.py`) passing 6/6 suites (exact rational algebra, 70-pair sweep over $(\alpha, k) \in [10^{-3}, 10^6] \times [0.01, 0.99]$, grid monotonicity, non-unique sliding/boundary tests, $y$-excursion check, and blind RK4 integration). **Human technical review pending.**

[One-pager](one-pager.md) · [Exercise](exercise.md) · [Lean proof](lean/Solution.lean) · [Prior work](review/prior.md) · [Scope review](review/scope.md) · [Decision](review/decision.md)
