# Nonlinear coboundary cancellation in memory-3 strategies

Every rule in the candidate family of `specs/275.md` has the form $p(h) = \bigl(\sum_{j=1}^n \lambda_j(a_j - g_j/b) + 1 - c/b - 2\varepsilon\bigr)/(1 - 2\varepsilon)$ with $\lambda_j \ge 0$, $\sum_j \lambda_j = 1$, and $g_j = b a_j - c d_j$. Because $a_j - g_j/b = (c/b)d_j$, the family collapses to affine functions $1 - \alpha + \alpha\sum_{j=1}^n \lambda_j d_j$ of the opponent's last $n$ actions, where $\alpha = c/(b(1 - 2\varepsilon))$.

At $n = 3$, $b = 4$, $c = 1$, and $\varepsilon = 1/4$ (so $\alpha = 1/2$), the rule

$$p(d_1, d_2, d_3) = \frac{1}{2} + \frac{1}{4}\bigl(d_1 + d_3 + d_1 d_2 - d_2 d_3\bigr)$$

adds a discrete-time coboundary $-\frac{1}{4}d_1 + \frac{1}{4}d_3 + \frac{1}{4}(d_1 d_2 - d_2 d_3)$ to the baseline $\frac{1}{2} + \frac{1}{2}d_1$. All eight values lie in $\{1/2, 3/4, 1\} \subset [0, 1]$, and the cross-difference $p(1,1,0) - p(1,0,0) - p(0,1,0) + p(0,0,0) = 1/4$ excludes it from the affine candidate family (even without enforcing $\lambda_j \ge 0$ or $\sum_j \lambda_j = 1$).

Payoff equalization against every nominal memory-$3$ deviation $q$—including deviations depending on both players' histories—is certified pointwise in Lean by the Bellman potential $h(x, y) = x_1 + \frac{1}{2}x_2 + \frac{1}{2}x_3 - \frac{1}{2}x_2 x_3$: at every state $s$, $r(s, q(s)) + \mathbb E[h(S') \mid s, q(s)] - h(s) = 2$, so summing against the unique stationary distribution $\mu_{1/4}(q, p)$ yields $\pi_{1/4}(q, p) = 2 = \pi_{1/4}(p, p)$. Under self-play at any $u \in (0, 1/2)$, uniqueness and player-swap symmetry give $\mathbb E[X_t] = \mathbb E[Y_t] = s(u)$, and shift-invariance cancels the coboundary to yield $s(u) = 1/(1 + 2u)$ and $\pi_u(p, p) = 3/(1 + 2u) \to 3 = b - c$ as $u \downarrow 0$.

## Mapping from Lean declarations (`Solution.lean`) to `specs/275.md`

| Declaration (`FE275.*`) | Location | Role in `specs/275.md` |
| --- | --- | --- |
| `Action` | L48–75 | Binary stage actions `C`, `D` (with `coopInd`, L78–80, mapping `C ↦ 1`, `D ↦ 0`). |
| `Strategy` | L88 | Nominal memory-$n$ strategy `Hist n → ℝ` assigning cooperation probability to histories of both players' last $n$ realized actions (`Hist n = (Fin n → Action) × (Fin n → Action)`, L85; paired with `IsValidStrategy`, L106–107, requiring values in `[0, 1]`). |
| `IsReactive` | L110–111 | Reactive-$n$ predicate `∀ a₁ a₂ d, p (a₁, d) = p (a₂, d)` requiring dependence only on the opponent's last $n$ actions. |
| `IsPartner` | L754–759 | Partner predicate at $\varepsilon$: `IsValidStrategy p`, right-hand limit `Tendsto (fun u => stationaryPayoff b c u p p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (b - c))` with nominal `p` fixed, and `stationaryPayoff b c ε q p ≤ stationaryPayoff b c ε p p` for every valid nominal memory-$n$ strategy `q` (using `stationaryDist`, L651–656, unique on `(0, 1/2)` via Doeblin $L^1$-contraction `transMat_pow_ge` / `stationary_existsUnique`, and `stationaryPayoff`, L702–716, cross-checked against realized payoffs in `stationaryPayoff_eq_realized`, L740–748). |
| `InCandidateFamily` | L764–778 | Verbatim candidate family with `λ₁,…,λₙ ≥ 0`, `∑ λ_j = 1`, `oppStagePayoff` (L120–121) encoding $g_j = b a_j - c d_j$, and $p(h) = (\sum \lambda_j(a_j - g_j/b) + 1 - c/b - 2\varepsilon)/(1 - 2\varepsilon)$. |
| `pCounter` | `FE275` | Concrete reactive-$3$ counterexample $\frac{1}{2} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ at $(n, b, c, \varepsilon) = (3, 4, 1, 1/4)$, certified by `pCounter_reactive`, `pCounter_valid`, `pCounter_bellman`, `pCounter_payoff_eq_two`, `pCounter_self_payoff`, `pCounter_not_in_candidate`, and `pCounter_counterexample`. |
| `fe275_disproof` | L1075–1086 | Negation of the universal spec question: `¬ (∀ n ≥ 1, ∀ b c ε, 0 < c → c < b → 0 < ε → ε < 1/2 → ∀ p : Strategy n, IsReactive p → IsPartner b c ε p → InCandidateFamily b c ε p)`. |

Supporting primitives in `Solution.lean` match the remaining spec clauses: `stagePayoff` (L115–116) defines `b * coopInd y - c * coopInd x`; `effProb` (L127–133) and `actionProb` (L135–137) model independent action reversal with rate `u`; `swapHist` (L91), `shiftVec` (L159–162), `shiftHist` (L165–166), and `transMat` (L174–179) encode simultaneous play, focal-player perspective, and private randomization with matching row-stochastic left multiplication (`μ T = μ`).

Track A of the formalization proves the exact disproof posed in `specs/275.md`. The supplementary complete characterization for all $n \ge 1$ (including $n \in \{1, 2\}$ exactness and universal $n \ge 3$ failure for $\alpha < 1$) is proved in `research.md` Theorem 2 and audited in `review.md`, not in `Solution.lean`.

[Full argument](manuscript.md)
