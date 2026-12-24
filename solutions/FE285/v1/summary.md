# FE-285 · Technical Summary: APX-Hardness of Costly Two-Sided Matching

## Model and Question

An instance $I = (G, \{(X_{e,i}, c_{e,i})\})$ of **FE-285** (*costly two-sided matching*, or Pandora's Matching Problem) consists of a finite undirected graph $G = (V, E)$ in which each end $(e, 1)$ and $(e, 2)$ of every edge $e \in E$ has a nonnegative rational inspection cost $c_{e,i} \in \mathbb{Q}_{\ge 0}$ and an explicitly listed finite rational prize distribution $X_{e,i}$ (possibly negative values, probabilities summing to $1$, all rationals encoded in binary). All $2|E|$ prizes are mutually independent. An adaptive (possibly randomized) policy iteratively inspects previously uninspected edge-ends, paying $c_{e,i}$ to observe $X_{e,i}$, and upon stopping outputs a matching $M \subseteq E$ using only edges whose two ends were both inspected. The payoff is $\sum_{e \in M}(X_{e,1} + X_{e,2}) - \sum_{(e,i) \in Q} c_{e,i}$, and $\mathrm{OPT}(I) := \sup_\pi \mathbb{E}[\mathrm{Pay}(\pi)] \ge 0$.

FE-285 asks whether there exists a polynomial-time approximation scheme (PTAS): for every fixed rational $\varepsilon \in (0, 1)$, a polynomial-time algorithm producing a feasible policy with polynomial online execution time per history and expected payoff at least $(1 - \varepsilon)\mathrm{OPT}(I)$ on every instance.

## Main Theorem (Disproof)

**Theorem (No PTAS for FE-285).** There exists an absolute rational constant $\varepsilon_0 \in (0, 1)$ such that, already on **simple undirected graphs of maximum degree $5$** with **one-sided inspection** ($c_{e,2} = 0$, $X_{e,2} \equiv 0$ deterministically) and **nonnegative two-point prizes** ($X_{e,1} \in \{0, w_e\}$):

1. No deterministic polynomial-time algorithm approximates the scalar value $\mathrm{OPT}(I)$ within factor $(1 - \varepsilon_0)$ unless $\mathrm{P} = \mathrm{NP}$.
2. No polynomial-time algorithm outputs a feasible (possibly randomized) policy with polynomial online execution time per history and expected payoff at least $(1 - \varepsilon_0)\mathrm{OPT}(I)$ unless $\mathrm{NP} = \mathrm{RP}$ (which collapses the polynomial hierarchy to $\Sigma_2^p$).

The intermediate reduction simultaneously proves the same APX-hardness (no PTAS unless $\mathrm{P} = \mathrm{NP}$ for scalar $\mathrm{OPT}$ or $\mathrm{NP} = \mathrm{RP}$ for executable policies) for **free-order, unlimited-patience weighted Query-Commit Stochastic Matching**. This resolves Open Problem 1 of Bowers and Waggoner (*Matching with Nested and Bundled Pandora Boxes*, November 2024 revision, `arXiv:2406.08711v2`, §6.1, p. 20).

## Proof Architecture

The disproof decomposes into three self-contained stages:

1. **Stage 1 — Exact martingale embedding of Query-Commit Stochastic Matching into FE-285 (Theorem 2).**
   Given any weighted Query-Commit instance $(G, p, w)$ ($E \neq \emptyset$, $W := \sum_e w_e$, $p_{\min} := \min_e p_e > 0$, $w_{\min} := \min_e w_e > 0$) and rational $\eta \in (0, 1)$ with $\eta W \le (1 - \eta)p_{\min}w_{\min}$ (e.g., $\eta = \frac{p_{\min}w_{\min}}{W + p_{\min}w_{\min}}$), define $I_\eta(G, p, w)$ with $X_{e,1} = w_e$ w.p. $p_e$ (else $0$), $c_{e,1} = p_e w_e(1 - \eta)$, $X_{e,2} \equiv 0$, and $c_{e,2} = 0$.
   - Sequential independence cancels $\sum_{e \in Q_1}((1 - \eta)X_{e,1} - c_{e,1})$ in expectation, yielding $\mathrm{Val}(\tilde{\pi}_{\mathrm{QC}}) = \eta \cdot \mathrm{QC}(\pi_{\mathrm{QC}})$.
   - Any FE-285 policy $\pi$ converts online ($O(1)$ per step) to a $\mathrm{QC}$ policy $\pi'$ that ignores $(e, 2)$ queries and stops immediately at the first conflicting end-1 inspection $(\tau, e^*)$ adjacent to $e' \in M_\tau$. On $\{\tau < \infty\}$, an exact algebraic identity isolates a conditional discard penalty of at least $(1 - \eta)p_{\min}w_{\min} \ge \eta W$, dominating any residual $\eta$-scaled gain. Hence $\mathrm{Val}(\pi) \le \eta \cdot \mathrm{QC}(\pi')$ and $\mathrm{OPT}_{\mathrm{FE285}}(I_\eta) = \eta \cdot \mathrm{OPT}_{\mathrm{QC}}$ with zero gap loss.

2. **Stage 2 — Gap-preserving reduction from Cubic MAX-IS to Query-Commit Matching (Theorems 3–4).**
   For a simple $3$-regular graph $K = (V_K, E_K)$ on $n$ vertices and fixed $\delta \in (0, 1/4)$, set $p = 1 - \delta$, $w = \frac{2}{4 - \delta^3} \in (1/2, 1)$, and $C(\delta) = w(2 - \delta^4) - 1 = \frac{\delta^3(1 - 2\delta)}{4 - \delta^3} > 0$, satisfying the sharp 4-vs-3 threshold $w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0 < C(\delta)$.
   - Graph $G(K)$ ($10n$ vertices, $12n$ edges, simple, max degree $5$) attaches to each $v \in V_K$ a 7-vertex gadget $G_v$ (safe core $(a_v, b_v)$ of weight $1$, risky $(a_v, x_v)$, private dummy $(b_v, d_v)$, and $3$ risky out-ports $(b_v, y_{v,e})$) linked by $3n$ directed safe bridges $c_{u \to v}$ (weight $1$), which partition into $n$ vertex-disjoint bridge components $B_u$ of capacity $3 - \max(0, r_u - 1)$.
   - *Completeness (Theorem 3):* Processing an independent set $S$ sequentially—skipping $v_i$ if any neighbor has $k_u \ge 1$ and querying private dummy $(b_{v_i}, d_{v_i})$ before out-ports—avoids breaking any bridge and loses at most a $6\delta$ distance-2 union bound per vertex, achieving $\mathrm{QC}(\pi_S) \ge 4n + (1 - 6\delta)(1 - \delta)C(\delta)|S|$.
   - *Soundness and sample-path extraction (Theorem 4):* Charging every bridge penalty $\max(0, r_u - 1)$ to the offending gadget via $D_v$ yields the unconditional pointwise inequality $w(M(\pi')) \le 4n + \sum_v \widetilde{Y}_v$ (even under early safe queries). Classifying each gadget at its stopping time $\tau_v$ (first risky success in $G_v$) produces an $O(n)$-observable subset $\mathcal{G}'(\pi') \subseteq V_K$ that is **deterministically an independent set of $K$ on every sample path**, while conditional expectation bounds at $\tau_v$ give $\le C(\delta)$ on $\mathcal{G}_v$ and $\le -\frac{\delta^3}{4 - \delta^3} < 0$ on both subcases of $\mathcal{B}_v$, yielding $\mathrm{QC}(\pi') \le 4n + C(\delta)\mathbb{E}[|\mathcal{G}'(\pi')|] \le 4n + C(\delta)\alpha_{\mathrm{IS}}(K)$.

3. **Stage 3 — Cubic MAX-IS normalization, dyadic gap, and $\mathrm{RP}$ extraction (Proposition 5 & Theorem 1).**
   Starting from $(\gamma, \beta)$-Gap Cubic MAX-IS ($0 < \beta < \gamma \le 1/2$, also derived self-containedly in Proposition 5 from $\mathrm{Gap\text{-}MAX\text{-}E3SAT}(B)$ via conflict graph, vertex splitting, 5-vertex degree-2 padding, and exact $(K_4, K_{3,3}, \text{3-prism})$ normalization to $|V_K| = 60Bm$ and $\alpha_{\mathrm{IS}}(K) = \mathrm{MAX\text{-}SAT}(\Phi) + 24Bm$), choose the smallest integer $k \ge 3$ with $7 \cdot 2^{-k} \le \frac{\gamma - \beta}{2\gamma}$ and set $\delta = 2^{-k}$. Then $I(K) = I_\eta(G(K))$ has binary encoding length $O(n \log n)$, strict scalar $\mathrm{OPT}$ separation around $U = \eta u_{\mathrm{YES}} n$ with explicit constant $\varepsilon_0 = \frac{\frac{\gamma - \beta}{4}C(\delta)}{u_{\mathrm{YES}}} \in (0, 1)$, and exact $k$-bit coin sampling for $p = 1 - 2^{-k}$. Running $\pi'$ for $T = \lceil \frac{4}{\gamma - \beta} \rceil$ independent trials and testing $\max_j |\mathcal{G}'_j| > \beta n$ yields zero false positives ($q = 0$) on NO instances and acceptance probability $1 - (1 - q)^T > 1/2$ on YES instances.

## Lean 4 Verification

The complete mathematical proof is formalized in [Solution.lean](lean/Solution.lean) (`6,789` lines, Lean `4.36.0`) with zero `sorry`, `admit`, custom axioms, or escape hatches, using only the three standard axioms `[propext, Classical.choice, Quot.sound]`. Two independent Lean `4.36.0` builds and `leanchecker` kernel replays passed with identical SHA-256 hashes (`source_sha256`: `301ed3485ecf37400ac35692290f9d7e40b854e8b0ea787d59626d02f9d5ccfd`, `olean_sha256`: `8370ddc91e341e8ddb709cf480a1d495b9efa3a59014a79e42c4221771693187`), and the independent Lean fidelity and scope review returned `ACCEPT`.

Two headline theorems are exported:
- `FE285.fe285_disproof` — quantifies absolute constants `ε₀ ∈ (0, 1)`, `k ≥ 3`, `uYES > 0`, `T ≥ 2` outside all cubic graphs `K`, certifying graph dimensions (`10|V_K|` vertices, `12|V_K|` edges, max degree `≤ 5`), one-sided nonnegative prizes, exact embedding `OPT_FE285 I = η * OPT_QC`, strict YES/NO `OPT` separation, and exact one-sided `RP` extraction (`q = 0` on NO; `(γ - β)/4 ≤ q` and `1/2 < 1 - (1 - q)^T` on YES) for every behavioral randomized policy `π : RandFEPolicy I ∅`.
- `FE285.fe285_disproof_from_e3sat` — composes Proposition 5 with `fe285_disproof` directly from `E3CNF m B` (`B ≥ 3`, `m ≥ 1`), certifying `600 B m` vertices, `720 B m` edges, max degree `≤ 5`, strict `OPT` gap, `q = 0` on NO, and `ρ / (240 B) ≤ q` with `1/2 < 1 - (1 - q)^T` on YES.

Independent mathematical and exact-rational Python auditing (`verify.py`, 7/7 exact-`Fraction` suites passing with `-W error`) returned `verified` / `full` / `novel`. Human technical review is pending.

See [One-pager](one-pager.md) · [Exercise](exercise.md) · [Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md)
