# FE257 · Technical Summary

## Resolution

**Disproof (No).** There does not exist a deviation class ($\mathcal{U}_{\mathrm{CE}}$ or $\mathcal{U}_{\mathrm{CCE}}$), a fixed finite-horizon, finite-state/action mean-field game with Euclidean-Lipschitz rewards and transitions, a fixed Borel correlation device $\rho$ on $\Delta(\Pi)$ (finitely supported or not), and $c > 0$ such that $D_N - D_\infty \ge c N^{-1/4}$ (or $\varepsilon_N - \varepsilon_\infty \ge c N^{-1/4}$, where $\varepsilon_N = \max(0, D_N)$ and $\varepsilon_\infty = \max(0, D_\infty)$) for infinitely many $N$.

Instead, for every such game, every Borel probability measure $\rho$ on $\Delta(\Pi)$, either deviation class, and every $N \ge 1$,
$$|\varepsilon_N - \varepsilon_\infty| \le |D_N - D_\infty| \le C_0 \left(\frac{1}{\sqrt{N}} + \frac{\sqrt{N+1}}{N}\right) \le \frac{(1 + \sqrt{2})\,C_0}{\sqrt{N}},$$
where
$$\tilde{L}_p := \frac{\sqrt{|X|}}{2}\,L_p, \qquad \alpha := 1 + \sqrt{2}\,\tilde{L}_p = 1 + \sqrt{\frac{|X|}{2}}\,L_p, \qquad C_0 := \sum_{t=0}^{T-1} \left(\frac{R_{\mathrm{osc}}}{\sqrt{2}}(\alpha^t - 1) + L_r \alpha^t\right) < \infty$$
depends only on $(T, |X|, L_r, L_p, R_{\mathrm{osc}})$ and is completely independent of $N$, $\nu$, $\rho$, and $|\Pi|$. Consequently, for any $c > 0$, $D_N - D_\infty < c N^{-1/4}$ for all $N > \big((1 + \sqrt{2}) C_0 / c\big)^4$. Supplementary mathematical analysis (outside the Lean formalization) constructs a $T = 1$ game with non-finitely-supported $\rho = \mathrm{Unif}(\Delta(\Pi))$ attaining $D_N - D_\infty = \frac{1}{4}\binom{2\lfloor N/2\rfloor}{\lfloor N/2\rfloor}2^{-2\lfloor N/2\rfloor} \sim \frac{1}{2\sqrt{2\pi}} N^{-1/2}$ for both CE and CCE, confirming that $\Theta(N^{-1/2})$ is the exact optimal rate.

## Model Formalized

- **Spaces & game data (`Game X A T`):** Finite nonempty `X`, `A`, horizon `T : ℕ` (dates `Fin T`), probability simplex `Simplex X := { m : X → ℝ // (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1 }`, Euclidean norm `l2Norm`, initial law `μ₀ : Simplex X`, time-dependent rewards `r` and transitions `p` uniformly Euclidean-Lipschitz in `m` with constants `L_r, L_p ≥ 0`. Finite reward oscillation `R_osc G` is derived from compactness of `Simplex X` and `r_lip` rather than assumed.
- **Policies & devices:** Both time-indexed deterministic Markov policies `Policy X A T := Fin T → X → A` and stationary policies `X → A` (when time is encoded in `X`) are covered via a unified generic layer. The device `ρ : Measure (Simplex (Policy X A T))` ranges over all Borel probability measures on $\Delta(\Pi)$; omitting the "non-finitely-supported" restriction inside `¬ ∃` strictly strengthens the disproof.
- **Mean-field limit & $N$-player implementation:** For fixed $\nu \in \Delta(\Pi)$, `typeFlow` and `popFlow` evolve $\mu_t^{\nu,\pi}$ and $m_t^\nu = \sum_\pi \nu(\pi)\mu_t^{\nu,\pi}$ from $\mu_0$. For $N \ge 1$, `nPlayerInit` and `nPlayerKernel` evolve $N$ players starting i.i.d. from $\mu_0$ with i.i.d. recommendations $\pi^i \sim \nu$, empirical measure `empDist` over all $N$ players, and independent next-state draws under the executed profile (`πs` for obedience; `Function.update πs 0 (u (πs 0))` for deviation `u`). `DevClass` covers `.CE` (all maps $\Pi \to \Pi$) and `.CCE` (all constant maps $\Pi \to \Pi$), with `D_inf`, `D_N` maximizing ex-ante gain outside the $\rho$-integral.

## Exact Headline Theorems

Declared in [`lean/Solution.lean`](lean/Solution.lean) (namespace `FE257`):

```lean
theorem theorem2_universal_bound (cls : DevClass) (G : Game X A T)
    (ρ : Measure (Simplex (Policy X A T))) [IsProbabilityMeasure ρ]
    (N : ℕ) (hN : 1 ≤ N) :
    |D_N cls G ρ N - D_inf cls G ρ| ≤ (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ)

theorem fe257_disproof :
    ¬ ∃ (cls : DevClass) (G : Game X A T)
      (ρ : Measure (Simplex (Policy X A T))) (_ : IsProbabilityMeasure ρ)
      (c : ℝ), 0 < c ∧
        ∀ N₀ : ℕ, ∃ N ≥ N₀,
          D_N cls G ρ N - D_inf cls G ρ ≥ c * (N : ℝ) ^ (-(1 / 4 : ℝ))
```

Companion headline theorems prove the identical universal bound and disproof for nonnegative incentive tolerances (`theorem2_universal_bound_tol`, `fe257_disproof_tol`) and for stationary policies `X → A` (`fe257_disproof_stationary`).

## Proof Architecture

1. **Simplex norms & explicit maximal coupling:** Cauchy–Schwarz bounds $d_{\mathrm{TV}}(P, Q) \le \frac{\sqrt{|X|}}{2}\|P - Q\|_2$; pointwise identities give $\|\delta_x - \delta_y\|_2 = \sqrt{2}\mathbf{1}_{\{x\ne y\}}$, $\|\delta_x - m\|_2^2 \le 2$, and $\mathbb{E}[\|\delta_Y - m\|_2^2] = 1 - \|m\|_2^2 \le 1$ for $Y \sim m$. An explicit piecewise maximal coupling $\Gamma(P, Q)$ on $X \times X$ attains marginals $P, Q$ and off-diagonal mass $d_{\mathrm{TV}}(P, Q)$.
2. **Fixed-$\nu$ coupled finite-space chain:** Fixing $\nu \in \Delta(\Pi)$, couple the $N$-player chain $X_t^{1:N}$ step-by-step via $\Gamma(P_t^i, Q_t^i)$ to $N$ independent McKean–Vlasov chains $Y_t^{1:N}$ driven by $m_t^\nu$, in Case (a) (fixed deviating $\pi^1 = \pi'$) and Case (b) (obeying $\pi^1 \sim \nu$). Backward peeling preserves both marginals and makes $(\pi^i, Y_{0:T-1}^i)$ mutually independent with $Y_t^2, \dots, Y_t^N \stackrel{\text{i.i.d.}}{\sim} m_t^\nu$ unconditionally—avoiding any conditioning on empirical policy counts $N_\pi$. Cross terms in $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2^2]$ vanish identically, yielding $\mathbb{E}[\|\bar{m}_t^N - m_t^\nu\|_2] \le \eta_N$ ($\frac{\sqrt{N+1}}{N}$ in Case (a), $\frac{1}{\sqrt{N}}$ in Case (b)), independent of $\nu, \rho, |\Pi|$.
3. **Propagation-of-chaos recursion:** Setting $S_t = \sqrt{2}\,e_t + \eta_N$ and splitting on $D_t^i = \mathbf{1}_{\{X_t^i \ne Y_t^i\}}$ yields $\mathbb{E}[D_{t+1}^i] \le \mathbb{E}[D_t^i] + \tilde{L}_p M_t$ and $S_{t+1} \le \alpha S_t$, hence $M_t \le \alpha^t \eta_N$ and $e_t \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$. Telescoping $i = 1$ handles non-exchangeability in Case (a), yielding $\mathbb{E}[D_t^1] \le \frac{\alpha^t - 1}{\sqrt{2}}\eta_N$.
4. **Payoff bounds, $\rho$-integration, and $\max_u$ contraction:** Summing $R_{\mathrm{osc}} D_t^1 + L_r \|\hat{m}_t^N - m_t^\nu\|_2$ over $t$ yields uniform fixed-$\nu$ bounds on $J_N(\pi'; \nu)$, $V_N^{\mathrm{obey}}(\nu)$, and $V_N^{\mathrm{dev}}(u \mid \nu) = \sum_\pi \nu(\pi) J_N(u(\pi); \nu)$. Continuity of all four payoffs on compact `Simplex (Policy X A T)` guarantees genuine Bochner integrability under every Borel probability measure $\rho$ (zero silent `0`-integral fallback). Integrating over $\rho$ with $u$ outside the integral and applying contraction of finite `Finset.sup'` and `max 0` completes the proof.

## Verification Status

- **Lean version & dual kernel replay:** Lean `4.36.0`; two independent `leanchecker` replays passed (`replay_passed: true`), with matching hashes: source SHA-256 `62f536ed18abd9e943ade45349d2e823910a4477b4c840d458ba98336e9d9240`, `.olean` SHA-256 `8c88af924d04ab13aa623d71e94bcd2b740405358366702de3034c976eae413d` (compile/replay: 10.41s / 3.34s and 18.41s / 6.53s).
- **Axioms & hygiene:** `#print axioms FE257.fe257_disproof` reports only `[propext, Classical.choice, Quot.sound]`; 2,380 lines contain zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `@[extern]`, `opaque`, `sorryAx`, or `lcProof`.
- **Independent reviews:** Mathematical and computational verification (`verify.py`, 6/6 suites passed) graded `verified` / `full` / `novel`; independent Lean fidelity and scope review graded `ACCEPT` ([`review/scope.md`](review/scope.md)). **Human technical review pending.**

[Lean proof](lean/Solution.lean) · [Decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md)
