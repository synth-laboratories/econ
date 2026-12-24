# FE-281 · Technical Summary

**Question.** For every finite state space $\Theta$ with $|\Theta| \ge 2$, every direct cost $C : R \to [0, \infty]$ vanishing on point masses $T \subseteq R := \Delta(\Delta(\Theta))$, and every belief distribution $\pi \in R$, does the incremental-learning cost operator $I$ satisfy idempotence $I(I(C))(\pi) = I(C)(\pi)$, where the outer application forms the feasible-prior set $B(I(C))$ and its open covers from $I(C)$?

**Verdict: Disproof.** No. For every finite $|\Theta| \ge 2$, there exist an explicit direct cost $C \in \mathcal{D}$ and a two-point law $\pi \in R$ with
$$I(C)(\pi) = \frac{1}{18} < +\infty = I(I(C))(\pi).$$
Universally, $I(I(C))(\pi) \ge I(C)(\pi)$ holds for all $\Theta, C, \pi$, so idempotence can fail only strictly upward.

---

## 1. Model and Operators

- **Spaces:** $P = \Delta(\Theta)$ with the relative Euclidean topology; $R = \Delta(P)$ with the weak topology and Borel $\sigma$-algebra; $T = \{\delta_p : p \in P\} \subseteq R$; barycenter $b(\pi) = \int_P p \, d\pi(p)$; closed topological support $\mathrm{supp}(\mu)$.
- **Mean-preserving spread:** $\beta \succeq_{\mathrm{MPS}} \pi$ iff $b(\beta) = b(\pi)$ and $\int_P f \, d\beta \ge \int_P f \, d\pi$ for every continuous convex $f : P \to \mathbb{R}$.
- **Sequential optimization:** $\Psi(D)(\pi) = \inf_{\Lambda} \bigl[ D(b_\# \Lambda) + \int_R D(\rho) \, d\Lambda(\rho) \bigr]$ over Borel probability laws $\Lambda$ on $R$ with $F := \mathrm{supp}(\Lambda) \setminus T$ finite and $\int_R \rho \, d\Lambda(\rho) \succeq_{\mathrm{MPS}} \pi$; $\Phi(D) = \lim_{n \to \infty} \Psi^n(D) = \inf_{n \ge 0} \Psi^n(D)$ pointwise in $[0, \infty]$.
- **Incremental optimization:** $B(D) = \{b(\pi) : \pi \in R \setminus T,\ D(\pi) < \infty\}$; for any relatively open cover $\mathcal{U}$ of $B(D)$ in $P$, $D_{\mathcal{U}}(\pi) = D(\pi)$ if $\pi \in T$ or $\mathrm{supp}(\pi) \subseteq U$ for some $U \in \mathcal{U}$ and $+\infty$ otherwise; $I(D)(\pi) = \sup_{\mathcal{U}} \Phi(D_{\mathcal{U}})(\pi)$.

---

## 2. Main Theorems and Proof Architecture

1. **Structural foundation and universal direction (Lemma 1 & Theorem 1).**
   - Because $R$ is compact metrizable (second-countable) and $T$ is closed, any admissible $\Lambda$ satisfies $\Lambda(T \cup F) = 1$ with $\Lambda(\{\rho\}) > 0$ on finite $F$, so $\int_R D \, d\Lambda = \sum_{\rho \in F} \Lambda(\{\rho\}) D(\rho)$ is exact even for arbitrary non-measurable $D \in \mathcal{D}$.
   - Finiteness of $F$ implies $\Psi$ commutes with pointwise decreasing limits, so $\Phi(\Phi(D)) = \Phi(D) = \Psi(\Phi(D))$.
   - Sequential optimization preserves feasible priors: $B(\Psi(D)) = B(\Phi(D)) = B(D)$, yielding $B(I(C)) \subseteq B(\Phi(C_{\mathcal{U}})) = B(C_{\mathcal{U}}) \subseteq B(C)$ for every open cover $\mathcal{U}$ of $B(C)$.
   - As a supremum of $\Psi$-fixed points, $I(C)$ satisfies $\Psi(I(C)) = \Phi(I(C)) = I(C)$, and evaluating $I(I(C))$ at the trivial cover $\{P\}$ gives $I(I(C)) \ge I(C)$.
2. **Primary disproof for every $|\Theta| \ge 2$ (Theorem 2 — formalized in Lean 4).**
   - Fix distinct $\theta_1, \theta_2 \in \Theta$, edge $q(t) = t e_1 + (1-t) e_2$, and $\pi = \frac{2}{3}\delta_{q(1/4)} + \frac{1}{3}\delta_{q(3/4)}$. Define $C(\rho) = 0$ on $T$, $\mathrm{Var}_1(\rho)$ when $b_1(\rho) \neq \frac{1}{2}$, $1$ on $S^* = \{\frac{1}{2}\delta_{e_1} + \frac{1}{2}\delta_{2q - e_1} : q_1 = \frac{1}{2}\}$, and $+\infty$ elsewhere on $\{b_1 = \frac{1}{2}\}$.
   - $B(C) = P \setminus \{e_\theta\}$. The open cover $\mathcal{U}_0 = \{P \setminus \{e_1\}\}$ eliminates $S^*$, forcing $B(I(C)) \subseteq \{p_1 \neq \frac{1}{2}\}$ and $I(C)(\pi) \ge \Phi(C_{\mathcal{U}_0})(\pi) \ge \mathrm{Var}_1(\pi) = \frac{1}{18}$.
   - On $B(I(C))$, the disconnecting cover $\mathcal{V} = \{\{p_1 < \frac{1}{2}\}, \{p_1 > \frac{1}{2}\}\}$ makes $J_g(\rho) = 0$ for $g(p) = \max(p_1 - \frac{1}{2}, 0)$ whenever $I(C)_{\mathcal{V}}(\rho) < \infty$, while $J_g(\pi) = \frac{1}{12} > 0$; scaling $M g \to \infty$ forces $I(I(C))(\pi) = +\infty$.
   - For any open cover $\mathcal{U}$ of $B(C)$, a Lebesgue number $\delta > 0$ on $S = \{q(t) : t \in [\frac{7}{36}, \frac{29}{36}]\} \subset B(C)$ permits a staggered absorbing random walk on $x_j = (\frac{1}{4}-h) + jh$ ($h = \frac{1}{6(2M+1)}$, $N = 6M+5$, $L = 2M+2$) that never lands on $p_1 = \frac{1}{2}$, crosses it inside single cover sets at cost $\mathrm{Var}_1$, achieves right-endpoint absorption $p_K(N) > \frac{1}{3}$ by $K = 3N^3$ via the second-moment increment, dominates $\pi$ in MPS by a secant-line + Jensen argument, and bounds $\Phi(C_{\mathcal{U}})(\pi) \le \frac{1}{18} + \frac{h}{2} + h^2 \to \frac{1}{18}$.
3. **Companion strengthenings (analytical + exact rational Python verification; not formalized in Lean).**
   - *Weak lower semicontinuity (Theorem 3, $|\Theta| \ge 2$):* Scaling $C_{\mathrm{lsc}}(\rho) = \mathrm{Var}(\rho) / \sqrt{|b_1(\rho) - \frac{1}{2}|}$ away from $\{b_1 = \frac{1}{2}\}$ while keeping $S^*$ at cost $1$ produces a weakly l.s.c. cost with $0 < I(C_{\mathrm{lsc}})(\pi) < 4 < +\infty = I(I(C_{\mathrm{lsc}}))(\pi)$ (upper bound via $G(p) = \frac{32}{3}|p_1 - \frac{1}{2}|^{3/2}$).
   - *Strictly finite separation (Theorem 4, $|\Theta| \ge 3$):* Excising a partial wall $W = \{x = \frac{1}{4}, y \le \frac{3}{8}\}$ gives $0 < I(C)(\pi) = \frac{5}{576} < \frac{1}{48} \le I(I(C))(\pi) \le 24 < +\infty$, where $I(I(C))$ detours around $W$ via a two-stage random walk.

---

## 3. Lean 4 Verification Record

[lean/Solution.lean](lean/Solution.lean) formalizes all primitives of FE-281 verbatim—weak topology on `Law Θ` with matching Borel $\sigma$-algebra (`instBorelSpaceLaw`, no instance diamond), closed topological support (`measureSupport`), barycenter, Giry mixture, MPS, `Psi`, `Phi`, `feasiblePriors`, `IsOpenCover`, `restrictCover`, and `I`—and proves:

- `FE281.theorem2_any_finite`: for every `[Fintype Θ]` with `2 ≤ Fintype.card Θ`, `I C_counter π_counter = 1 / 18` and `I (I C_counter) π_counter = ⊤`;
- `FE281.theorem2_fin2`: explicit specialization on `Fin 2`;
- `FE281.fe281_disproof_forall`: `∀ (Θ : Type*) [Fintype Θ], 2 ≤ Fintype.card Θ → ∃ (C : Cost Θ) (π : Law Θ), I (I C) π ≠ I C π`;
- `FE281.fe281_disproof`: `¬ (∀ (Θ : Type) [Fintype Θ] (_ : 2 ≤ Fintype.card Θ) (C : Cost Θ) (π : Law Θ), I (I C) π = I C π)`.

**Machine-checked receipts:**
- **Lean version:** `4.36.0`
- **Dual kernel replay (`leanchecker`):** both independent runs passed (`replay_passed: true`) with identical hashes:
  - `source_sha256`: `9cada5125549794ad29c61cf647d842dda0c6f289426708b290aa1b8f6cdcf81`
  - `olean_sha256`: `67fa1aede8f292113164555ee280349edac857ecfd7f3b05221125785dd0b7d2`
- **Axioms (kernel-printed):** `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, or `implemented_by`.
- **Independent reviews:** Lean fidelity and scope review `ACCEPT` ([review/scope.md](review/scope.md)); mathematical audit `verified` / `full` / `novel` with exact rational arithmetic verification; editorial decision in [review/decision.md](review/decision.md) and prior-work comparison in [review/prior.md](review/prior.md). **Human technical review pending.**
