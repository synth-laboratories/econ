# Blind Reader Response — FE285

## 1. Problem Definition, Negative Resolution, Restricted Subclass, and Intermediate Theorem

**Costly two-sided matching (FE-285).**
- **Inputs:** A finite undirected graph $G = (V, E)$, together with—for each end $i \in \{1, 2\}$ of every edge $e \in E$—a separate prize random variable $X_{e,i}$ and a nonnegative rational inspection cost $c_{e,i} \in \mathbb{Q}_{\ge 0}$. All $2|E|$ prizes are mutually independent (including the two prizes $X_{e,1}$ and $X_{e,2}$ on the same edge), each has an explicitly listed finite distribution with possibly negative rational values and rational probabilities summing to $1$, and all rationals are encoded in binary.
- **Feasible adaptive actions:** An adaptive (possibly randomized) policy iteratively selects any previously uninspected edge-end $(e, i)$, pays $c_{e,i}$, and observes $X_{e,i}$. Upon stopping, it outputs a matching $M \subseteq E$ (possibly empty) consisting solely of edges for which **both** ends $(e, 1)$ and $(e, 2)$ were inspected.
- **Objective:** Letting $Q$ be the set of inspected edge-ends, the policy earns payoff
  $$\sum_{e \in M}(X_{e,1} + X_{e,2}) - \sum_{(e,i) \in Q} c_{e,i}$$
  (inspection costs are paid for all inspected edge-ends, including those outside $M$). Let $\mathrm{OPT}$ denote the maximum expected payoff over all adaptive policies. A PTAS would take any fixed rational $\varepsilon \in (0, 1)$ and run in polynomial time to produce a feasible policy with polynomial online execution time per history and expected payoff at least $(1 - \varepsilon)\mathrm{OPT}$ on every instance.

**Exact negative resolution (disproof).**
FE-285 does **not** admit a PTAS; it is **APX-hard**, meaning there exists an absolute rational constant $\varepsilon_0 \in (0, 1)$ with the following distinct complexity-class consequences:
1. **Policy-producing PTAS:** No polynomial-time algorithm produces a feasible (possibly randomized) policy with polynomial online execution time per history and expected payoff at least $(1 - \varepsilon_0)\mathrm{OPT}$ on every instance, unless **$\mathrm{NP} = \mathrm{RP}$** (which implies $\mathrm{NP} \subseteq \mathrm{BPP}$ and collapses the polynomial hierarchy to $\Sigma_2^p$).
2. **Deterministic scalar-$\mathrm{OPT}$ approximation:** No deterministic polynomial-time algorithm computes a $(1 - \varepsilon_0)$-approximation to the optimal expected welfare $\mathrm{OPT}$ on every instance, unless **$\mathrm{P} = \mathrm{NP}$**.

(This resolves Open Problem 1 of Bowers and Waggoner, *Matching with Nested and Bundled Pandora Boxes*, November 2024 revision, `arXiv:2406.08711v2`, §6.1, p. 20, while remaining consistent with their constant-factor approximation in Theorem 1.)

**Sharper restricted subclass.**
The same APX-hardness already holds on **simple undirected graphs of maximum degree $5$** with **one-sided inspection** ($c_{e,2} = 0$ and deterministic $X_{e,2} \equiv 0$ on one end of every edge) and **nonnegative two-point distributions** ($X_{e,1} \in \{0, w_e\}$).

**Intermediate theorem for Query-Commit Stochastic Matching.**
As an intermediate result of independent interest, the proof establishes the **exact same APX-hardness** (same constant $\varepsilon_0$, same $\mathrm{NP} = \mathrm{RP}$ / $\mathrm{P} = \mathrm{NP}$ dichotomy, on simple graphs of maximum degree $5$) for **free-order, unlimited-patience weighted Query-Commit Stochastic Matching ($\mathrm{QC}$)**.

---

## 2. Stage 1 — Exact Embedding of Query-Commit Stochastic Matching (Theorem 2)

**Construction of $I_\eta(G, p, w)$ and condition (1).**
Given a weighted $\mathrm{QC}$ instance $(G, p, w)$ on a simple graph $G = (V, E)$ ($E \neq \emptyset$) with positive rational weights $w_e \in \mathbb{Q}_{>0}$, rational presence probabilities $p_e \in (0, 1] \cap \mathbb{Q}$, and independent $Z_e \sim \mathrm{Bernoulli}(p_e)$, let $W := \sum_{e \in E} w_e$, $p_{\min} := \min_{e \in E} p_e > 0$, and $w_{\min} := \min_{e \in E} w_e > 0$. Fix a rational $\eta \in (0, 1)$ satisfying condition (1):
$$\eta W \le (1 - \eta) p_{\min} w_{\min}, \qquad \text{for example } \eta := \frac{p_{\min} w_{\min}}{W + p_{\min} w_{\min}}. \tag{1}$$
Form the FE-285 instance $I_\eta(G, p, w)$ on $G$ by arbitrarily orienting each edge $e \in E$ into ends $(e, 1)$ and $(e, 2)$:
- **End $(e, 1)$:** prize $X_{e,1} = w_e$ with probability $p_e$ and $0$ with probability $1 - p_e$; inspection cost $c_{e,1} := p_e w_e(1 - \eta) \ge 0$.
- **End $(e, 2)$:** deterministic prize $X_{e,2} \equiv 0$; inspection cost $c_{e,2} := 0$.

**(a) Simulation: $\mathrm{Val}(\tilde{\pi}_{\mathrm{QC}}) = \eta \cdot \mathrm{QC}(\pi_{\mathrm{QC}})$.**
Any $\mathrm{QC}$ policy $\pi_{\mathrm{QC}}$ is implemented as a feasible FE-285 policy $\tilde{\pi}_{\mathrm{QC}}$ as follows: whenever $\pi_{\mathrm{QC}}$ queries edge $e$, $\tilde{\pi}_{\mathrm{QC}}$ inspects $(e, 1)$; if $X_{e,1} = w_e$, it immediately inspects $(e, 2)$ (cost $0$, prize $0$) and irrevocably commits $e$ to the output matching $M$ (otherwise $e$ is discarded). Let $Q_1$ be the set of edges whose end $1$ is inspected. Because every $e \in Q_1 \setminus M$ has $X_{e,1} = 0$, we have $\sum_{e \in M} X_{e,1} = \sum_{e \in Q_1} X_{e,1}$, and since $X_{e,2} \equiv 0$ and $c_{e,2} = 0$,
$$\mathrm{Pay}(\tilde{\pi}_{\mathrm{QC}}) = \sum_{e \in M} X_{e,1} - \sum_{e \in Q_1} c_{e,1} = \eta \sum_{e \in M} X_{e,1} + \sum_{e \in Q_1}\big((1 - \eta)X_{e,1} - c_{e,1}\big).$$
For the $t$-th end-1 inspection $e_t$, $X_{e_t, 1}$ is uninspected before step $t$ and therefore independent of the prior history $\mathcal{H}_{t-1}$ and the choice $e_t$. Hence
$$\mathbb{E}\big[(1 - \eta)X_{e,1} - c_{e,1} \mid \mathcal{H}_{t-1}, e_t = e\big] = (1 - \eta)p_e w_e - p_e w_e(1 - \eta) = 0.$$
By the tower property and linearity of expectation over steps, the martingale sum has expectation $0$, yielding $\mathrm{Val}(\tilde{\pi}_{\mathrm{QC}}) = \eta \cdot \mathbb{E}[\sum_{e \in M} X_{e,1}] = \eta \cdot \mathrm{QC}(\pi_{\mathrm{QC}})$.

**(b) Online conversion $\pi \mapsto \pi'$ and proof of $\mathrm{Val}(\pi) \le \eta \cdot \mathrm{QC}(\pi')$.**
Given *any* adaptive (possibly randomized, non-committing) FE-285 policy $\pi$, construct an online $\mathrm{QC}$ policy $\pi'$ with $O(1)$ per-step overhead by sharing $\pi$'s internal randomness and maintaining the matching $M_t$ of edges whose end $1$ realized to $w_e$ strictly before step $t$:
- Whenever $\pi$ inspects an end $(e, 2)$, $\pi'$ does not query $\mathrm{QC}$ and feeds deterministic $0$ back to $\pi$ (revealing zero information about $\{X_{f,1}\}$).
- Whenever $\pi$ inspects $(e, 1)$ for an edge $e$ with neither endpoint matched in $M_t$, $\pi'$ queries $e$ in $\mathrm{QC}$, feeds $w_e Z_e$ to $\pi$, and adds $e$ to $M_{t+1}$ if $Z_e = 1$.
- At the **first step $\tau$** where $\pi$ inspects end $1$ of an edge $e^*$ incident to some edge $e' \in M_\tau$ (distinct from $e'$ since each edge-end is inspected at most once), $\pi'$ **stops immediately** and outputs $M_\tau$ (setting $\tau = \infty$ if no such conflicting inspection occurs).

Couple $\pi$ and $\tilde{\pi}'$ (the FE-285 simulation of $\pi'$, which has $\mathrm{Val}(\tilde{\pi}') = \eta \cdot \mathrm{QC}(\pi')$ by part (a)) on identical internal randomness and prize realizations $\{X_{e,1}\}$. Let $M^+(\pi) := \{f \in M(\pi) : X_{f,1} = w_f\}$.
- **On $\neg B := \{\tau = \infty\}$:** Both $\pi$ and $\tilde{\pi}'$ inspect the exact same end-1 edges (paying identical inspection costs), and every positive-prize edge inspected by $\pi$ is committed into $\tilde{\pi}'$'s final matching $M_{\mathrm{end}}$, so $M^+(\pi) \subseteq M_{\mathrm{end}}$. Since all $w_f > 0$, $\mathrm{Pay}(\pi) \le \mathrm{Pay}(\tilde{\pi}')$ pointwise on $\neg B$.
- **On $B := \{\tau < \infty\}$:** Prior to $\tau$, $\pi$ and $\tilde{\pi}'$ inspect the same end-1 edges $Q_1^{<\tau}$ (paying the same costs), and $\tilde{\pi}'$ stops and outputs $M_\tau = \{f \in Q_1^{<\tau} : X_{f,1} = w_f\}$. Let $Q_1^{\ge \tau}(\pi)$ be the edges whose end $1$ is inspected by $\pi$ at or after $\tau$, and $A^{\ge \tau} := \{f \in Q_1^{\ge \tau}(\pi) : X_{f,1} = w_f\}$. Since every edge in $M^+(\pi)$ must have had end $1$ inspected and realized to $w_f$, we have $M^+(\pi) \subseteq M_\tau \sqcup A^{\ge \tau}$ (disjoint because end $1$ of each edge is inspected at most once). Splitting $\sum_{M^+(\pi)} X_{f,1} - \sum_{M_\tau} X_{f,1}$ into $\eta$ and $(1-\eta)$ fractions and adding/subtracting $(1-\eta)\sum_{Q_1^{\ge \tau}(\pi)} X_{f,1} = (1-\eta)\sum_{A^{\ge \tau}} X_{f,1}$ yields the exact algebraic identity:
  $$\mathrm{Pay}(\pi) - \mathrm{Pay}(\tilde{\pi}') = \eta\Big(\sum_{M^+(\pi)} X_{f,1} - \sum_{M_\tau} X_{f,1}\Big) + \sum_{Q_1^{\ge \tau}(\pi)}\big((1 - \eta)X_{f,1} - c_{f,1}\big) - (1 - \eta)\sum_{(M_\tau \sqcup A^{\ge \tau}) \setminus M^+(\pi)} X_{f,1}. \tag{2}$$
  Condition on $\mathcal{F}_\tau^-$ (all randomness and realizations strictly prior to observing $X_{e^*,1}$, on the event $B$):
  1. **First term:** Bounded pointwise by $\eta \sum_{M^+(\pi)} w_f \le \eta W$ (since $\sum_{M_\tau} X_{f,1} \ge 0$).
  2. **Second term:** Conditional expectation $0$ by sequential independence of each newly inspected $(f, 1) \in Q_1^{\ge \tau}(\pi)$ from its prior history, as $\mathbb{E}[(1-\eta)X_{f,1} - c_{f,1} \mid \mathcal{H}] = 0$.
  3. **Third term:** Pointwise $\le 0$. Moreover, on the event $\{X_{e^*, 1} = w_{e^*}\}$ (conditional probability $p_{e^*} \ge p_{\min}$ given $\mathcal{F}_\tau^-$), both adjacent edges $e^* \in A^{\ge \tau}$ and $e' \in M_\tau$ lie in $M_\tau \sqcup A^{\ge \tau}$. Because $M^+(\pi)$ is a matching, it must exclude at least one of $e^*$ or $e'$, forfeiting weight at least $\min(w_{e^*}, w_{e'}) \ge w_{\min}$. Hence the third term has conditional expectation at most $-(1 - \eta)p_{\min}w_{\min}$.

  Combining the three terms and applying condition (1) gives
  $$\mathbb{E}\big[\mathrm{Pay}(\pi) - \mathrm{Pay}(\tilde{\pi}') \mid \mathcal{F}_\tau^-\big] \le \eta W - (1 - \eta)p_{\min} w_{\min} \le 0 \quad \text{on } B.$$

Integrating over $\neg B$ and $B$ yields $\mathrm{Val}(\pi) \le \mathrm{Val}(\tilde{\pi}') = \eta \cdot \mathrm{QC}(\pi')$, and combining (a) and (b) establishes $\mathrm{OPT}_{\mathrm{FE285}}(I_\eta(G, p, w)) = \eta \cdot \mathrm{OPT}_{\mathrm{QC}}(G, p, w)$ with zero multiplicative gap loss.

---

## 3. Stage 2 — The 4-Way Supermodular Threshold Graph $G(K)$ and Completeness (Theorem 3)

**Construction of $G(K)$ from a cubic graph $K = (V_K, E_K)$ ($|V_K| = n$, $|E_K| = \frac{3}{2}n$, $3n$ ordered adjacent pairs).**
- **Threshold parameters:** For a fixed rational $\delta \in (0, 1/4)$, define
  $$p := 1 - \delta, \qquad w := \frac{2}{4 - \delta^3} \in \Big(\frac{1}{2}, 1\Big), \qquad C(\delta) := w(2 - \delta^4) - 1 = \frac{\delta^3(1 - 2\delta)}{4 - \delta^3} > 0, \tag{3}$$
  enforcing the sharp 4-vs-3 threshold:
  $$w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0 < \frac{\delta^3(1 - 2\delta)}{4 - \delta^3} = w(2 - \delta^4) - 1 = C(\delta). \tag{4}$$
  Thus breaking a safe core edge $(a_v, b_v)$ (weight $1$) by matching $(a_v, x_v)$ (weight $w$) earns strictly positive expected net gain $C(\delta) > 0$ if and only if **all $4$** risky $b$-edges of $G_v$ are unblocked; with $\le 3$ unblocked $b$-edges, the expected net change is at most $-\frac{\delta^3}{4-\delta^3} < 0$.
- **Vertex gadgets $G_v$ ($v \in V_K$):** $7$ vertices—$a_v$, $b_v$, in-port $x_v$, private dummy $d_v$, and $3$ out-ports $\{y_{v,e} : e \in E_K, v \in e\}$—with $6$ edges:
  - $1$ **safe core edge** $(a_v, b_v)$ ($p = 1$, weight $1$);
  - $1$ **risky $a$-edge** $(a_v, x_v)$ ($p = 1 - \delta$, weight $w$);
  - $4$ **risky $b$-edges**: the private dummy $(b_v, d_v)$ and the $3$ out-port edges $(b_v, y_{v,e})$ (each $p = 1 - \delta$, weight $w$).
- **Directed bridges and bridge components $B_u$:** For each of the $3n$ ordered adjacent pairs $(u, v)$ with $e = \{u, v\} \in E_K$, add $1$ bridge vertex $c_{u \to v}$ and $2$ **safe bridge edges** $(c_{u \to v}, y_{u,e})$ and $(c_{u \to v}, x_v)$ (each $p = 1$, weight $\alpha := 1$). The $6n$ safe bridge edges partition into $n$ vertex-disjoint **bridge components** $B_u$ ($u \in V_K$), each joining the $3$ bridge vertices $\{c_{v \to u} : v \in N_K(u)\}$ to the $4$ port vertices $\{x_u\} \cup \{y_{v, \{v, u\}} : v \in N_K(u)\}$.
- **Graph dimensions:** $G(K)$ is simple with $|V| = 7n + 3n = 10n$ vertices, $|E| = 6n + 6n = 12n$ edges ($7n$ safe: $n$ core + $6n$ bridge; $5n$ risky), and **maximum degree $5$** ($\deg(b_v) = 5$, $\deg(x_v) = 4$, $\deg(a_v) = \deg(y_{v,e}) = \deg(c_{u \to v}) = 2$, $\deg(d_v) = 1$).

**Completeness policy $\pi_S$ (Theorem 3).**
Given any independent set $S = \{v_1, \dots, v_s\} \subseteq V_K$, maintain for each $u \in V_K$ the count $k_u$ of out-port edges $(b_v, y_{v,\{v,u\}})$ succeeded so far and $z_u \in \{0, 1\}$ indicating whether $(a_u, x_u)$ succeeded. Policy $\pi_S$ processes $i = 1, \dots, s$ sequentially:
1. If $k_u \ge 1$ for any $u \in N_K(v_i)$, skip $v_i$.
2. Otherwise (event $A_i$), query $(a_{v_i}, x_{v_i})$. If it succeeds, query the **private dummy $(b_{v_i}, d_{v_i})$ first**; only if $(b_{v_i}, d_{v_i})$ fails, query $v_i$'s $3$ out-port edges $(b_{v_i}, y_{v_i, \{v_i, u\}})$ sequentially until one succeeds or all fail.
3. After $i = s$, query a maximum matching of all remaining safe edges.

- **Guarantee that all $3n$ bridges match on every sample path ($z_u + k_u \le 1$):**
  - If $u \in S$: because $S$ is an independent set, no neighbor $v \in N_K(u)$ belongs to $S$, so no out-port edge targeting $B_u$ is ever queried; thus $k_u = 0$ and $z_u \le 1$, giving $z_u + k_u \le 1$.
  - If $u \notin S$: $(a_u, x_u)$ is never queried, so $z_u = 0$; the skipping rule ensures no further neighbor of $u$ is attempted once $k_u = 1$, and each vertex increments at most one $k_u$ by $1$, giving $k_u \le 1$ and $z_u + k_u \le 1$.
  - In every $B_u$, having $z_u + k_u \le 1$ leaves at most one of its $4$ ports matched to a risky edge: if $x_u$ is matched ($z_u = 1, k_u = 0$), all $3$ bridges $c_{v \to u}$ match to their respective free out-ports $y_{v,\{v,u\}}$; if one out-port $y_{v^*, \{v^*, u\}}$ is matched ($z_u = 0, k_u = 1$), $c_{v^* \to u}$ matches to the free shared in-port $x_u$ and the other two bridges match to their free out-ports; if $z_u = k_u = 0$, all $3$ bridges match to their out-ports. Hence all $3n$ bridges match deterministically for total weight $3n$.
- **Exact roles of querying $(b_v, d_v)$ first and the cubic-graph distance-2 bound, yielding (5):**
  - **Private dummy first:** Querying $(b_{v_j}, d_{v_j})$ before the out-ports ensures that an attempted vertex $v_j$ queries an out-port—and hence can increment $k_u$ for a neighbor $u$—*only* if $(a_{v_j}, x_{v_j})$ succeeds *and* $(b_{v_j}, d_{v_j})$ fails, an event of probability $(1 - \delta)\delta < \delta$ (rather than $\approx 1 - \delta$).
  - **Cubic-graph distance-2 bound:** Vertex $v_i \in S$ is skipped ($\neg A_i$) only if some earlier $v_j \in S$ ($j < i$) sharing a common neighbor $u \in N_K(v_i)$ matched an out-port into $B_u$. Because $K$ is $3$-regular, $v_i$ has $3$ neighbors $u$, each having $3 - 1 = 2$ other neighbors besides $v_i$, so there are at most $3 \times 2 = 6$ such distance-2 vertices $v_j$. By the union bound, $\Pr[\neg A_i] \le 6(1 - \delta)\delta < 6\delta$, so $\Pr[A_i] \ge 1 - 6\delta$.
  - **Payoff lower bound:** Every $v \notin S$ matches its safe core edge for weight $1$. For $v_i \in S$, $A_i$ depends only on $G_{v_1}, \dots, G_{v_{i-1}}$, independent of $G_{v_i}$: on $\neg A_i$ or when $(a_{v_i}, x_{v_i})$ fails, $G_{v_i}$ matches its safe core edge for weight $1$ (net gain $0$); on $A_i$ with $(a_{v_i}, x_{v_i})$ succeeding (conditional probability $1 - \delta$), trying all $4$ risky $b$-edges yields conditional expected gadget weight $w + w(1 - \delta^4) = 1 + C(\delta)$ (net gain $C(\delta)$). Summing over all $n$ vertex gadgets plus the $3n$ matched bridges yields
    $$\mathrm{QC}(\pi_S) \ge 3n + n + \sum_{i=1}^{s} \Pr[A_i](1 - \delta)C(\delta) \ge 4n + (1 - 6\delta)(1 - \delta)C(\delta)|S|. \tag{5}$$

---

## 4. Soundness and Sample-Path Independent-Set Extraction (Theorem 4)

Let $\pi'$ be *any* feasible (possibly randomized) $\mathrm{QC}$ policy on $G(K)$ with filtration $\{\mathcal{F}_t\}$ up to termination $T$. Let $z_u(t) \in \{0, 1\}$ and $k_u(t) \in \{0, 1, 2, 3\}$ be the monotone nondecreasing step-$t$ risky occupancy counters of $B_u$, and set $r_u(t) := z_u(t) + k_u(t) \in \{0, 1, 2, 3, 4\}$ with final value $r_u := r_u(T)$.

**(a) Pointwise sample-path charge decomposition (6).**
Partition $M(\pi') = M_R \sqcup M_S$ into risky and safe committed edges.
- **Why early safe-edge queries cannot break the bound:** Regardless of when safe edges are queried, $M_R \sqcup M_S$ is a valid matching, so $M_S$ is necessarily a matching of safe edges in the residual graph $G(K) \setminus V(M_R)$ (committing safe edges early only constrains subsequent risky queries and cannot exceed the maximum safe matching weight in $G(K) \setminus V(M_R)$).
- **Gadget bound:** In $G_v$, if $M_R \cap E(G_v) = \emptyset$, at most the safe core edge $(a_v, b_v)$ (weight $1$) can enter $M_S$; if $M_R \cap E(G_v) \neq \emptyset$, at least one of $a_v, b_v$ is matched by $M_R$, barring $(a_v, b_v)$ from $M_S$. Defining $Y_v := 1$ if $M_R \cap E(G_v) = \emptyset$ and $Y_v := w|M_R \cap E(G_v)|$ otherwise, $G_v$'s risky and core edges contribute at most $Y_v$.
- **Bridge capacity bound:** Every safe edge in $B_u \setminus V(M_R)$ connects one of the $3$ bridge vertices to one of the $4 - r_u$ surviving port vertices, so
  $$|M_S \cap E(B_u)| \le \min(3, 4 - r_u) = 3 - \max(0, r_u - 1).$$
- **Identity $\sum_u \max(0, r_u - 1) = \sum_v D_v$:** Assign target $B_v$ to $(a_v, x_v)$, target $B_u$ to $(b_v, y_{v,\{v,u\}})$, and no target to $(b_v, d_v)$. Let $D_v$ count the risky edges of $G_v$ that succeed at a step $t$ whose target $B_u$ already had $r_u(t - 1) \ge 1$. Because $r_u(t)$ starts at $r_u(0) = 0$ and increments in unit steps ($+1$) each time a risky edge targeting $B_u$ succeeds (at most one query per step), the first success targeting $B_u$ (if $r_u \ge 1$) finds $r_u(t - 1) = 0$, while each of the remaining $\max(0, r_u - 1)$ successes targeting $B_u$ finds $r_u(t - 1) \ge 1$ and adds $+1$ to $D_v$ of its owning gadget $G_v$. Summing over all $u \in V_K$ and regrouping by owning gadget $v \in V_K$ yields $\sum_{u \in V_K} \max(0, r_u - 1) = \sum_{v \in V_K} D_v$ identically on every sample path.
- **Combining:** Setting $\widetilde{Y}_v := Y_v - 1 - D_v$ gives
  $$w(M(\pi')) = w(M_R) + w(M_S) \le \sum_{v \in V_K} Y_v + \sum_{u \in V_K}\big(3 - \max(0, r_u - 1)\big) = 4n + \sum_{v \in V_K} \widetilde{Y}_v. \tag{6}$$

**(b) Why $\mathcal{G}'(\omega)$ is deterministically an independent set of $K$.**
Let $\tau_v \in \{1, \dots, T, \infty\}$ be the stopping time of the first step at which any risky edge of $G_v$ succeeds. Define the $\mathcal{F}_{\tau_v}$-measurable events
$$\mathcal{G}_v := \big\{\tau_v < \infty,\; (a_v, x_v) \text{ succeeds at } \tau_v,\; \text{and } r_u(\tau_v - 1) = 0 \text{ for all } u \in N_K(v)\big\}, \qquad \mathcal{B}_v := \{\tau_v < \infty\} \setminus \mathcal{G}_v,$$
and set $\mathcal{G}'(\omega) := \{v \in V_K : \omega \in \mathcal{G}_v\}$ (computable in $O(n)$ time from a single execution trace). Suppose for contradiction that an edge $\{u, v\} \in E_K$ has both $u, v \in \mathcal{G}'(\omega)$. Since distinct gadgets $G_u$ and $G_v$ have disjoint risky edge sets and $\pi'$ queries at most one edge per step, $\tau_u \neq \tau_v$. Without loss of generality $\tau_u \le \tau_v - 1$. Because $(a_u, x_u)$ succeeded at step $\tau_u$, monotonicity of $z_u$ and nonnegativity of $k_u$ give
$$r_u(\tau_v - 1) \ge z_u(\tau_v - 1) \ge z_u(\tau_u) = 1,$$
contradicting the condition $r_u(\tau_v - 1) = 0$ in $\mathcal{G}_v$ (since $u \in N_K(v)$). Hence $\mathcal{G}'(\omega)$ is an independent set of $K$ on every sample path $\omega$.

**(c) Conditional expectation bounds on $\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}]$.**
On $\{\tau_v = \infty\}$, no risky edge of $G_v$ succeeds, so $Y_v = 1$, $D_v = 0$, and $\widetilde{Y}_v = 0$.
- **On $\mathcal{G}_v$:** $(a_v, x_v)$ succeeds at $\tau_v$, $D_v \ge 0$, and at most $4$ unqueried risky $b$-edges remain independent $\mathrm{Bernoulli}(1 - \delta)$ given $\mathcal{F}_{\tau_v}$ (at most one can be matched to $b_v$, with conditional probability $\le 1 - \delta^4$). Thus
  $$\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le (w - 1) + w(1 - \delta^4) = w(2 - \delta^4) - 1 = C(\delta).$$
- **On $\mathcal{B}_v$, Subcase (i) (a risky $b$-edge of $G_v$ succeeds at $\tau_v$):** Only the single risky edge $(a_v, x_v)$ remains available for $a_v$ (conditional success probability $\le 1 - \delta$), and $D_v \ge 0$, so
  $$\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le (w - 1) + w(1 - \delta) = w(2 - \delta) - 1 < w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0.$$
- **On $\mathcal{B}_v$, Subcase (ii) ($(a_v, x_v)$ succeeds at $\tau_v$, and some $u^* \in N_K(v)$ has $r_{u^*}(\tau_v - 1) \ge 1$):** Partition $b_v$'s $4$ risky edges into the $\mathcal{F}_{\tau_v}$-measurable sets
  $$U_v := \{(b_v, d_v)\} \cup \{(b_v, y_{v,\{v,u\}}) : r_u(\tau_v - 1) = 0\}, \qquad L_v := \{(b_v, y_{v,\{v,u\}}) : r_u(\tau_v - 1) \ge 1\}.$$
  Because $(b_v, y_{v,\{v,u^*\}}) \notin U_v$, we have $|U_v| \le 3$. Let $E_U$ and $E_L$ be the events that $b_v$ matches after $\tau_v$ in $U_v$ vs. $L_v$; since $b_v$ matches at most one edge, $E_U$ and $E_L$ are mutually exclusive. On $E_L$, some edge $(b_v, y_{v,\{v,u\}})$ with $r_u(\tau_v - 1) \ge 1$ succeeds at a step $t > \tau_v$, and monotonicity of $r_u$ forces $r_u(t - 1) \ge r_u(\tau_v - 1) \ge 1$, so $D_v \ge 1$ on $E_L$ (and $D_v \ge 0$ everywhere). Therefore, pointwise,
  $$\widetilde{Y}_v = Y_v - 1 - D_v \le (w - 1) + w\mathbf{1}[E_U] + (w - 1)\mathbf{1}[E_L].$$
  Because $w < 1$, the term $(w - 1)\mathbf{1}[E_L] \le 0$ drops out pointwise, while $\Pr[E_U \mid \mathcal{F}_{\tau_v}] \le 1 - \delta^{|U_v|} \le 1 - \delta^3$. Taking conditional expectations yields
  $$\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le (w - 1) + w(1 - \delta^3) = w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0.$$

Applying the tower property to (6) yields $\mathrm{QC}(\pi') \le 4n + C(\delta)\mathbb{E}[|\mathcal{G}'(\pi')|] \le 4n + C(\delta)\alpha_{\mathrm{IS}}(K)$.

---

## 5. Stage 3 — Cubic MAX-IS Normalization, Dyadic Gap, and One-Sided-Error $\mathrm{RP}$ Decider

**Proposition 5: $\mathrm{Gap\text{-}MAX\text{-}E3SAT}(B) \to (\gamma, \beta)$-Gap Cubic MAX-IS.**
Given an E3CNF formula $\Phi$ with $m \ge 1$ clauses of $3$ distinct variables, occurrence bound $B \ge 3$, and promise gap $\mathrm{MAX\text{-}SAT}(\Phi) \ge cm$ vs. $\le (c - \rho)m$ ($0 < \rho < c \le 1$):
1. **Literal conflict graph $H(\Phi)$:** Form a $3m$-vertex graph (one vertex per literal occurrence, triangles inside each clause, edges between complementary literals across clauses), which satisfies $\alpha_{\mathrm{IS}}(H(\Phi)) = \mathrm{MAX\text{-}SAT}(\Phi)$.
2. **Vertex splitting:** Repeatedly split any vertex of degree $d \ge 4$ into a $3$-vertex path $v_1 - u - v_2$ (partitioning its incident edges between $v_1$ and $v_2$), adding $2$ vertices and $+1$ to $\alpha_{\mathrm{IS}}$ per split, until all vertex degrees lie in $\{2, 3\}$.
3. **Degree-$2$ padding:** To each remaining degree-$2$ vertex, attach a disjoint copy of a $5$-vertex padding gadget $P$ (degree sequence $3, 3, 3, 3, 2$ with unique degree-$2$ vertex $w$ satisfying $\alpha_{\mathrm{IS}}(P) = \alpha_{\mathrm{IS}}(P \setminus \{w\}) = 2$) via an edge to $w$, adding $5$ vertices and $+2$ to $\alpha_{\mathrm{IS}}$ per gadget while making the graph simple and $3$-regular.
4. **Block normalization:** Add nonnegative disjoint copies of the simple $3$-regular blocks $K_4$ (adding $(|V|, \alpha_{\mathrm{IS}}) = (4, 1)$), $K_{3,3}$ $(6, 3)$, and the $3$-prism $(6, 2)$ to obtain a simple $3$-regular graph $K$ with exactly $|V_K| = 60Bm$ vertices and $\alpha_{\mathrm{IS}}(K) = \mathrm{MAX\text{-}SAT}(\Phi) + 24Bm$.

This yields $(\gamma, \beta)$-Gap Cubic MAX-IS with fixed rationals
$$\gamma = \frac{24B + c}{60B} < \frac{1}{2}, \qquad \beta = \frac{24B + c - \rho}{60B} \in (0, \gamma).$$

**Dyadic $\delta = 2^{-k}$, explicit constant gap $\varepsilon_0$, and $O(n \log n)$ encoding length.**
Given fixed rationals $0 < \beta < \gamma \le 1/2$, choose the smallest integer $k \ge 3$ such that $7 \cdot 2^{-k} \le \frac{\gamma - \beta}{2\gamma}$ and set the fixed **dyadic** constant $\delta := 2^{-k} \in (0, 1/8]$. Then
$$(1 - 6\delta)(1 - \delta)\gamma > (1 - 7\delta)\gamma \ge \frac{\gamma + \beta}{2} > \beta.$$
Define the fixed rational constants
$$u_{\mathrm{YES}} := 4 + \frac{\gamma + \beta}{2}C(\delta), \qquad u_{\mathrm{NO}} := 4 + \beta C(\delta), \qquad \varepsilon_0 := \frac{\frac{\gamma - \beta}{4}C(\delta)}{u_{\mathrm{YES}}} \in (0, 1),$$
so that $(1 - \varepsilon_0)u_{\mathrm{YES}} = 4 + \frac{\gamma + 3\beta}{4}C(\delta) > u_{\mathrm{NO}}$. Letting $I(K) := I_\eta(G(K))$ and $U := \eta u_{\mathrm{YES}} n$:
- On **YES** instances ($\alpha_{\mathrm{IS}}(K) \ge \gamma n$), Theorems 2 and 3 give $\mathrm{OPT}_{\mathrm{FE285}}(I(K)) \ge \eta(4n + (1-6\delta)(1-\delta)C(\delta)\gamma n) \ge U$.
- On **NO** instances ($\alpha_{\mathrm{IS}}(K) \le \beta n$), Theorems 2 and 4 give $\mathrm{OPT}_{\mathrm{FE285}}(I(K)) \le \eta u_{\mathrm{NO}} n < (1 - \varepsilon_0)U$.
(Thus a deterministic polynomial-time $(1 - \varepsilon_0)$-approximation to $\mathrm{OPT}$ decides an $\mathrm{NP}$-hard gap problem, implying $\mathrm{P} = \mathrm{NP}$.)

Because $\delta = 2^{-k}$ is a fixed constant, all weights and probabilities of $G(K)$ have $O(1)$ bit length, $W = \Theta(n)$, and $\eta = \frac{p_{\min}w_{\min}}{W + p_{\min}w_{\min}} = \Theta(1/n)$ has $O(\log n)$ bit length. Across $|V| = 10n$ vertices and $|E| = 12n$ edges, the binary encoding length of $I(K)$ is $O(n \log n)$.

**One-sided-error ($\mathrm{RP}$) decider via $T = \lceil \frac{4}{\gamma - \beta} \rceil$ runs and exact $k$-bit coin sampling.**
Given a polynomial-time policy-producing algorithm returning a feasible FE-285 policy $\pi$ with $\mathrm{Val}(\pi) \ge (1 - \varepsilon_0)\mathrm{OPT}_{\mathrm{FE285}}(I(K))$:
1. Convert $\pi$ online into the $\mathrm{QC}$ policy $\pi'$ via Theorem 2 ($O(1)$ per-step overhead), satisfying $\mathrm{QC}(\pi') \ge \frac{1}{\eta}\mathrm{Val}(\pi)$.
2. Simulate $T := \lceil \frac{4}{\gamma - \beta} \rceil$ independent runs of $\pi'$ on $G(K)$. Because $\delta = 2^{-k}$ is dyadic, every risky edge has presence probability $p = 1 - 2^{-k}$ and is sampled **exactly** (zero approximation error) using $k$ fair coin flips (fail iff all $k$ flips are $0$).
3. Extract $\mathcal{G}'_j$ in $O(n)$ time from each run $j \in \{1, \dots, T\}$, and **accept** iff $\max_{1 \le j \le T} |\mathcal{G}'_j| > \beta n$.

Analysis:
- **NO instances (zero false positives):** By Theorem 4, $\mathcal{G}'_j$ is deterministically an independent set of $K$ on every sample path, so $|\mathcal{G}'_j| \le \alpha_{\mathrm{IS}}(K) \le \beta n$ always. Thus single-run acceptance probability is $q = 0$, and the decider rejects with probability $1$.
- **YES instances:** Combining Theorem 4, Theorem 2, and the approximation guarantee gives
  $$4n + C(\delta)\mathbb{E}[|\mathcal{G}'|] \ge \mathrm{QC}(\pi') \ge \frac{1}{\eta}\mathrm{Val}(\pi) \ge (1 - \varepsilon_0)u_{\mathrm{YES}} n = \Big(4 + \frac{\gamma + 3\beta}{4}C(\delta)\Big)n,$$
  whence $\mathbb{E}[|\mathcal{G}'|] \ge \frac{\gamma + 3\beta}{4}n$. Since $0 \le |\mathcal{G}'| \le n$, writing $\mathbb{E}[|\mathcal{G}'|] \le qn + (1 - q)\beta n$ (Markov's inequality applied to $n - |\mathcal{G}'|$) yields single-run acceptance probability
  $$q := \Pr[|\mathcal{G}'| > \beta n] \ge \frac{\gamma - \beta}{4(1 - \beta)} \ge \frac{\gamma - \beta}{4}.$$
  Over $T = \lceil \frac{4}{\gamma - \beta} \rceil$ independent runs, the acceptance probability is
  $$1 - (1 - q)^T \ge 1 - e^{-qT} \ge 1 - e^{-1} > \frac{1}{2}.$$

Hence the algorithm is a polynomial-time $\mathrm{RP}$ decider for an $\mathrm{NP}$-hard problem, proving **$\mathrm{NP} = \mathrm{RP}$**.

---

## 6. Counterfactual Analysis: Replacing $w = \frac{2}{4 - \delta^3}$ with $w' = \frac{2}{4 - \delta^2}$

Let $G'(K)$ denote the perturbed graph with risky weight $w' := \frac{2}{4 - \delta^2} \in (\frac{1}{2}, 1)$ (for fixed $\delta \in (0, 1/4)$), keeping all vertices, edges, $p = 1 - \delta$, safe edge weights $1$, and Stages 1 and 3 unchanged. Define
$$C'(\delta) := w'(2 - \delta^4) - 1 = \frac{\delta^2(1 - 2\delta^2)}{4 - \delta^2} > 0, \qquad C'_3(\delta) := w'(2 - \delta^3) - 1 = \frac{\delta^2(1 - 2\delta)}{4 - \delta^2} > 0.$$

### What survives
1. **Stage 1 (Theorem 2):** Survives completely (with $\eta'$ computed from $w'_{\min} = w' > 0$ and $W' = 7n + 5nw'$). Theorem 2 holds for any positive rational weights $w_e \in \mathbb{Q}_{>0}$, so $\mathrm{OPT}_{\mathrm{FE285}}(I_{\eta'}(G'(K))) = \eta' \cdot \mathrm{OPT}_{\mathrm{QC}'}(G'(K))$ and the $O(1)$-overhead online conversion $\mathrm{Val}(\pi) \le \eta' \cdot \mathrm{QC}'(\pi')$ remain exact.
2. **Stage 2 completeness (Theorem 3):** Survives completely with $C(\delta)$ replaced by $C'(\delta) > 0$. On any independent set $S \subseteq V_K$, the exact same policy $\pi_S$ keeps $z_u + k_u \le 1$ on every sample path (matching all $3n$ bridges) and satisfies $\Pr[A_i] \ge 1 - 6\delta$, yielding
   $$\mathrm{QC}'(\pi_S) \ge 4n + (1 - 6\delta)(1 - \delta)C'(\delta)|S|.$$
3. **Pointwise sample-path charge decomposition (6):** Survives completely (with $Y_v := 1$ if $M_R \cap E(G_v) = \emptyset$ else $w'|M_R \cap E(G_v)|$, and $\widetilde{Y}_v := Y_v - 1 - D_v$), since the safe matching bound $\min(3, 4 - r_u) = 3 - \max(0, r_u - 1)$ and the identity $\sum_u \max(0, r_u - 1) = \sum_v D_v$ depend only on the graph structure and unit safe weights. Likewise, $\widetilde{Y}_v = 0$ on $\{\tau_v = \infty\}$, $\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le C'(\delta)$ on $\mathcal{G}_v$, and $\mathcal{G}'(\omega)$ remains an independent set.
4. **Subcase (i) of Theorem 4 (a $b$-edge succeeds at $\tau_v$):** Survives completely. Only $(a_v, x_v)$ remains for $a_v$, so
   $$\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le w'(2 - \delta) - 1 = \frac{\delta^2 - 2\delta}{4 - \delta^2} = -\frac{\delta(2 - \delta)}{4 - \delta^2} < 0$$
   (since $0 < \delta < 1/4 \implies 2 - \delta > 0$). (In Subcase (ii), $w' < 1$ also still implies $(w' - 1)\mathbf{1}[E_L] \le 0$ drops out pointwise.)

### Exactly what breaks in Theorem 4 Subcase (ii)
In Subcase (ii), $(a_v, x_v)$ succeeds at $\tau_v$ while at least one neighbor $u^* \in N_K(v)$ has $r_{u^*}(\tau_v - 1) \ge 1$, guaranteeing only $|U_v| \le 3$ unblocked $b$-edges (with $|U_v| = 3$ whenever **exactly one** neighbor of $v$ is loaded, leaving the private dummy and $2$ external out-ports unblocked). Under $w' = \frac{2}{4 - \delta^2}$, the threshold shifts from **4-vs-3** to **3-vs-2**:
- **For $3$ unblocked $b$-edges ($|U_v| = 3$):**
  $$w'(2 - \delta^3) - 1 = \frac{2(2 - \delta^3) - (4 - \delta^2)}{4 - \delta^2} = \frac{\delta^2(1 - 2\delta)}{4 - \delta^2} = C'_3(\delta) > 0 \quad (\text{strictly positive for } \delta \in (0, 1/4)).$$
- **For $2$ unblocked $b$-edges ($|U_v| = 2$):**
  $$w'(2 - \delta^2) - 1 = \frac{2(2 - \delta^2) - (4 - \delta^2)}{4 - \delta^2} = -\frac{\delta^2}{4 - \delta^2} < 0 \quad (\text{strictly negative}).$$

Thus the inequality $\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] < 0$ on $\mathcal{B}_v$ **breaks** whenever $|U_v| = 3$: a gadget with $1$ loaded neighbor still earns strictly positive expected net gain $C'_3(\delta) = \frac{1 - 2\delta}{1 - 2\delta^2}C'(\delta) = (1 - O(\delta))C'(\delta) > 0$.

### Why this destroys the YES/NO Cubic MAX-IS gap on actual cubic graphs (not merely as a proof artifact)
Every simple $3$-regular graph $K$ on $n$ vertices contains a subset $S \subseteq V_K$ of size **$|S| \ge n/2$** whose induced subgraph $K[S]$ has **maximum degree $\le 1$**:
- **General cubic graphs (via maximum cut):** Let $(A, B)$ be a maximum cut of $K$. Every vertex in $A$ has at most $1$ neighbor in $A$ (if it had $\ge 2$ neighbors in $A$ and $\le 1$ in $B$, moving it to $B$ would strictly increase the cut), and symmetrically every vertex in $B$ has at most $1$ neighbor in $B$. Taking the larger side $S \in \{A, B\}$ gives $|S| \ge n/2$ and $\Delta(K[S]) \le 1$.
- **Concrete extreme NO instance (disjoint copies of $K_4$):** Let $K$ be $n/4$ disjoint copies of $K_4$. Then $K$ is simple and $3$-regular with $\alpha_{\mathrm{IS}}(K) = n/4$ (a NO instance for every $\beta \ge 1/4$, including every Proposition 5 instance since $\beta = \frac{24B + c - \rho}{60B} > \frac{2}{5}$). Picking $2$ vertices from each $K_4$ yields $S$ with $|S| = n/2$ and $\Delta(K[S]) = 1$.

Now construct an explicit feasible $\mathrm{QC}$ policy $\pi_S$ on $G'(K)$ for any $S = \{v_1, \dots, v_s\}$ with $\Delta(K[S]) \le 1$ and $|S| \ge n/2$:
- For each $v_i \in S$, let $N_{\mathrm{ext}}(v_i) := N_K(v_i) \setminus S$ be its neighbors outside $S$. Note $|N_{\mathrm{ext}}(v_i)| = 3$ if $v_i$ is isolated in $K[S]$, and $|N_{\mathrm{ext}}(v_i)| = 2$ if $v_i$ is paired with a unique neighbor in $K[S]$.
- Process $v_1, \dots, v_s$ sequentially: if $k_u \ge 1$ for any $u \in N_{\mathrm{ext}}(v_i)$, skip $v_i$; otherwise (event $A_i$), query $(a_{v_i}, x_{v_i})$, and if it succeeds, query its private dummy $(b_{v_i}, d_{v_i})$ first and then sequentially its **external** out-port edges $\{(b_{v_i}, y_{v_i,\{v_i,u\}}) : u \in N_{\mathrm{ext}}(v_i)\}$ only if $(b_{v_i}, d_{v_i})$ fails—**never querying any internal out-port edge targeting $S$**. Finally, query a maximum matching of remaining safe edges.

Analysis of $\pi_S$:
1. **All $3n$ bridges still match deterministically ($z_u + k_u \le 1$ everywhere):** For $u \in S$, no out-port edge targeting $B_u$ is ever queried, so $k_u = 0$ and $z_u + k_u = z_u \le 1$. For $u \notin S$, $(a_u, x_u)$ is never queried ($z_u = 0$), and the skipping rule keeps $k_u \le 1$, so $z_u + k_u = k_u \le 1$.
2. **Expected net gain per vertex $v_i \in S$:**
   - If $v_i$ is **isolated** in $K[S]$: $|N_{\mathrm{ext}}(v_i)| = 3$ gives at most $3 \times 2 = 6$ earlier vertices $v_j \in S$ sharing an external neighbor, each querying an out-port with probability $\le (1 - \delta)\delta < \delta$, so $\Pr[A_i] \ge 1 - 6\delta$. It has $4$ risky $b$-edges (dummy $+ 3$ external out-ports), earning expected net gain at least
     $$(1 - 6\delta)(1 - \delta)C'(\delta) = (1 - 7\delta + 6\delta^2)C'(\delta) > (1 - 7\delta)C'(\delta).$$
   - If $v_i$ is **paired** in $K[S]$: $|N_{\mathrm{ext}}(v_i)| = 2$ gives at most $2 \times 2 = 4$ earlier vertices $v_j \in S$ sharing an external neighbor, so $\Pr[A_i] \ge 1 - 4\delta$. It has $3$ risky $b$-edges (dummy $+ 2$ external out-ports), earning expected net gain at least
     $$(1 - 4\delta)(1 - \delta)C'_3(\delta) = (1 - 4\delta)(1 - \delta)\frac{1 - 2\delta}{1 - 2\delta^2}C'(\delta) > (1 - 4\delta)(1 - \delta)(1 - 2\delta)C'(\delta) = \big(1 - 7\delta + 2\delta^2(7 - 4\delta)\big)C'(\delta) > (1 - 7\delta)C'(\delta).$$
   *(On disjoint copies of $K_4$, the second vertex in each $K_4$ shares external neighbors with only $1$ earlier vertex, giving $\Pr[A_1] = 1$, $\Pr[A_2] = 1 - \delta(1-\delta)(1-\delta^2) > 1 - \delta$, and an even stronger bound $\mathrm{QC}'(\pi_S) > 4n + \frac{1}{2}(1 - \delta)(1 - \frac{\delta}{2})C'_3(\delta)n$.)*
3. **Collapse of the YES/NO gap:** Summing over all $|S| \ge n/2$ vertices in $S$ plus $n$ baseline core edges and $3n$ matched bridges yields, for **every** simple cubic graph $K$ (including every NO instance with $\alpha_{\mathrm{IS}}(K) \le \beta n$, such as disjoint $K_4$'s):
   $$\mathrm{OPT}_{\mathrm{QC}'}(G'(K)) \ge \mathrm{QC}'(\pi_S) > 4n + \frac{1}{2}(1 - 7\delta)C'(\delta)n.$$
   Because Stage 3 has $\gamma \le \frac{1}{2}$ and chooses $\delta = 2^{-k}$ satisfying $7\delta \le \frac{\gamma - \beta}{2\gamma}$ (so $(1 - 7\delta)\gamma \ge \frac{\gamma + \beta}{2}$), we obtain
   $$\frac{1}{2}(1 - 7\delta) \ge \gamma(1 - 7\delta) \ge \frac{\gamma + \beta}{2} > \beta.$$
   Hence **every NO instance** satisfies
   $$\mathrm{OPT}_{\mathrm{QC}'}(G'(K)) > 4n + \frac{\gamma + \beta}{2}C'(\delta)n = u'_{\mathrm{YES}} n > u'_{\mathrm{NO}} n,$$
   and equivalently $\mathrm{OPT}_{\mathrm{FE285}}(I_{\eta'}(G'(K))) > \eta' u'_{\mathrm{YES}} n = U'$. Thus actual NO instances genuinely beat the YES completeness threshold $U'$ (and for any $\gamma < \frac{1}{2}(1 - 7\delta)$, such as Proposition 5's $\gamma \le \frac{73}{180}$, even beat $4n + \gamma C'(\delta)n$), completely destroying both the scalar YES/NO gap and the $\mathrm{RP}$ independent-set extraction test.

### What can be concluded about whether FE-285 admits a PTAS from this perturbed construction alone?
**Nothing (inconclusive).** From the perturbed construction alone, one can conclude **neither** that FE-285 lacks a PTAS **nor** that FE-285 admits a PTAS:
- The failure of the perturbed reduction only shows that $G'(K)$ with $w' = \frac{2}{4 - \delta^2}$ fails to prove APX-hardness of FE-285 via Cubic MAX-IS.
- A broken hardness reduction does not provide an algorithm or imply that a PTAS exists (and indeed FE-285 does not admit a PTAS, as established by the unperturbed $w = \frac{2}{4 - \delta^3}$ construction).
