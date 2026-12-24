# FE-285 · Marking Key (12 points)

Grading rubric for a blind reader's answers to [exercise.md](../exercise.md) based solely on [one-pager.md](../one-pager.md). Each of the 6 questions is worth **2 points** (**12 points total**); award partial credit of **1 point** only when the core mechanism is right but one material detail or calculation is missing or imprecise.

---

## Question 1 — Problem model, resolution, and complexity distinction *(2 pts)*

- **Full credit (2 pts):** Accurately states all four items:
  1. *Model:* finite undirected graph $G = (V, E)$, separate mutually independent finite-support rational prize $X_{e,i}$ (possibly negative) and nonnegative rational cost $c_{e,i}$ on each end of every edge (binary encoding); adaptive (possibly randomized) inspection of uninspected edge-ends; stopping with a (possibly empty) matching $M$ of edges with **both** ends inspected; payoff $\sum_{e \in M}(X_{e,1} + X_{e,2}) - \sum_{(e,i) \in Q} c_{e,i}$ (including inspections outside $M$), maximizing expected payoff $\mathrm{OPT}$.
  2. *Exact resolution & complexity distinction:* No PTAS (APX-hard, fixed rational $\varepsilon_0 \in (0, 1)$): a policy-producing PTAS with polynomial online execution time per history implies **$\mathrm{NP} = \mathrm{RP}$** (collapsing $\mathrm{PH}$ to $\Sigma_2^p$), whereas a deterministic $(1 - \varepsilon_0)$-approximation to scalar $\mathrm{OPT}$ implies **$\mathrm{P} = \mathrm{NP}$**.
  3. *Restricted subclass:* simple undirected graphs of maximum degree $5$, one-sided inspection ($c_{e,2} = 0$, $X_{e,2} \equiv 0$), and nonnegative two-point distributions ($X_{e,1} \in \{0, w_e\}$).
  4. *Intermediate theorem:* same APX-hardness for **free-order, unlimited-patience weighted Query-Commit Stochastic Matching**.
- **Partial credit (1 pt):** Correctly states the model and negative answer, but omits or blurs the $\mathrm{NP} = \mathrm{RP}$ vs. $\mathrm{P} = \mathrm{NP}$ distinction, or omits both the restricted subclass and the Query-Commit theorem.
- **No credit (0 pts):** Misstates the inspection/matching rules (e.g., forgetting both ends must be inspected, or forgetting unchosen inspection costs) or confuses PTAS with FPTAS / wrong complexity result.

---

## Question 2 — Stage 1 exact Query-Commit embedding *(2 pts)*

- **Full credit (2 pts):**
  1. *Construction & condition (1):* Orient each edge into $(e, 1), (e, 2)$; set $X_{e,1} = w_e$ w.p. $p_e$ (else $0$), $c_{e,1} = p_e w_e(1 - \eta)$, $X_{e,2} \equiv 0$, $c_{e,2} = 0$, with $\eta \in (0, 1)$ satisfying $\eta W \le (1 - \eta)p_{\min}w_{\min}$ (e.g., $\eta = \frac{p_{\min}w_{\min}}{W + p_{\min}w_{\min}}$).
  2. *Part 1 ($\mathrm{Val}(\tilde{\pi}_{\mathrm{QC}}) = \eta \cdot \mathrm{QC}(\pi_{\mathrm{QC}})$):* Writes $\mathrm{Pay}(\tilde{\pi}_{\mathrm{QC}}) = \eta \sum_{e \in M} X_{e,1} + \sum_{e \in Q_1}((1 - \eta)X_{e,1} - c_{e,1})$ and explains that each uninspected $(e_t, 1)$ is independent of prior history $\mathcal{H}_{t-1}$ with conditional mean $(1 - \eta)p_e w_e - c_{e,1} = 0$, so the martingale sum vanishes in expectation.
  3. *Part 2 ($\mathrm{Val}(\pi) \le \eta \cdot \mathrm{QC}(\pi')$):* Describes online $\pi'$ ignoring $(e, 2)$ (deterministic $0$, zero information), forwarding non-conflicting $(e, 1)$ queries, and stopping immediately at the first conflicting end-1 inspection $(\tau, e^*)$ adjacent to $e' \in M_\tau$ (outputting $M_\tau$). Shows $\mathrm{Pay}(\pi) \le \mathrm{Pay}(\tilde{\pi}')$ on $\{\tau = \infty\}$, writes/explains identity (2) on $\{\tau < \infty\}$, and bounds the three conditional terms given $\mathcal{F}_\tau^-$: $\le \eta W$, $= 0$ (sequential martingale), and $\le -(1 - \eta)p_{\min}w_{\min}$ (on $\{X_{e^*,1} = w_{e^*}\}$, matching $M^+(\pi)$ must drop at least one of $e^*, e'$), concluding $\eta W - (1 - \eta)p_{\min}w_{\min} \le 0$ by (1).
- **Partial credit (1 pt):** Correctly states $I_\eta$ and condition (1) and gets Part 1 right, but gives only a heuristic for Part 2 without the stopping-time conversion $(\tau, e^*)$, identity (2), or the discard penalty $\ge (1 - \eta)p_{\min}w_{\min}$.
- **No credit (0 pts):** Fails to state the cost $c_{e,1} = p_e w_e(1 - \eta)$ or condition (1), or assumes $\pi$ already obeys Query-Commit.

---

## Question 3 — Stage 2 graph $G(K)$ and completeness *(2 pts)*

- **Full credit (2 pts):**
  1. *Graph & parameters:* For cubic $K$ on $n$ vertices and $\delta \in (0, 1/4)$, gives $p = 1 - \delta$, $w = \frac{2}{4 - \delta^3} \in (1/2, 1)$, $C(\delta) = w(2 - \delta^4) - 1 = \frac{\delta^3(1 - 2\delta)}{4 - \delta^3} > 0$ (noting the sharp 4-vs-3 threshold $w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0 < C(\delta)$). Describes the $7$-vertex gadgets $G_v$ ($a_v, b_v, x_v, d_v$, three out-ports $y_{v,e}$; safe core $(a_v, b_v)$ weight $1$, risky $(a_v, x_v)$ and $4$ risky $b$-edges) and $3n$ directed bridge vertices $c_{u \to v}$ (two safe edges of weight $1$ to $y_{u,e}$ and $x_v$, forming $n$ vertex-disjoint bridge components $B_u$), with $|V| = 10n$, $|E| = 12n$ ($7n$ safe, $5n$ risky), simple, max degree $5$.
  2. *Completeness policy $\pi_S$ & bridge invariant:* Processes $S = \{v_1, \dots, v_s\}$ sequentially, skipping $v_i$ if any neighbor $u \in N_K(v_i)$ has $k_u \ge 1$, else querying $(a_{v_i}, x_{v_i})$ and on success querying **private dummy $(b_{v_i}, d_{v_i})$ first** before out-ports, then matching remaining safe edges. Verifies $z_u + k_u \le 1$ for every $u \in V_K$ ($u \in S \implies k_u = 0$ by independence; $u \notin S \implies z_u = 0$ and skipping forces $k_u \le 1$), so all $3n$ bridges match for weight $3n$.
  3. *Skip bound & value:* Each $v_i$ has at most $3 \times 2 = 6$ earlier distance-2 neighbors $v_j \in S$; querying $(b_{v_j}, d_{v_j})$ first ensures $v_j$ touches an out-port only if $(a_{v_j}, x_{v_j})$ succeeds and $(b_{v_j}, d_{v_j})$ fails (prob $\le (1 - \delta)\delta < \delta$), so $\Pr[A_i] \ge 1 - 6\delta$ by union bound, independence from $G_{v_i}$ yields $\mathrm{QC}(\pi_S) \ge 4n + (1 - 6\delta)(1 - \delta)C(\delta)|S|$.
- **Partial credit (1 pt):** Accurately describes $G(K)$ and $(p, w, C(\delta))$ OR the completeness bound, but misses either the zero-broken-bridge invariant ($z_u + k_u \le 1$) or the exact dummy-first / $6\delta$ union-bound mechanism.
- **No credit (0 pts):** Wrong graph structure/parameters or fails to explain why bridges do not break and why distance-2 interference is $O(\delta)$.

---

## Question 4 — Stage 2 soundness and sample-path independent-set extraction *(2 pts)*

- **Full credit (2 pts):** Covers all three parts accurately:
  1. *Pointwise charge decomposition:* Explains $|M_S \cap E(B_u)| \le \min(3, 4 - r_u) = 3 - \max(0, r_u - 1)$ (3 bridges vs. $4 - r_u$ surviving ports in $B_u \setminus V(M_R)$), defines $D_v$ charging penalty $1$ to whichever risky edge of $G_v$ (either $(a_v, x_v)$ or $(b_v, y_{v,\{v,u\}})$) succeeds into an already-occupied target $B_u$ ($r_u(t - 1) \ge 1$), explains $\sum_u \max(0, r_u - 1) = \sum_v D_v$ via unit increments from $0$, and notes that eq. (6) $w(M(\pi')) \le 4n + \sum_v \widetilde{Y}_v$ holds even under early safe queries because $M_S$ is always a safe matching in $G(K) \setminus V(M_R)$.
  2. *Deterministic IS property:* Defines $\tau_v$ (first risky success in $G_v$), $\mathcal{G}_v$ ($(a_v, x_v)$ succeeds at $\tau_v$ and $r_u(\tau_v - 1) = 0$ for all $u \in N_K(v)$), and $\mathcal{G}' = \{v : \mathcal{G}_v\}$. Proves that for $\{u, v\} \in E_K$, disjointness of risky edge sets implies $\tau_u \neq \tau_v$; WLOG $\tau_u \le \tau_v - 1$, so $\mathcal{G}_u \implies r_u(\tau_v - 1) \ge z_u(\tau_v - 1) \ge z_u(\tau_u) = 1$, contradicting $\mathcal{G}_v$.
  3. *Conditional bounds at $\tau_v$:* Shows $\widetilde{Y}_v = 0$ on $\{\tau_v = \infty\}$; $\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le (w - 1) + w(1 - \delta^4) = C(\delta)$ on $\mathcal{G}_v$; on $\mathcal{B}_v$ Subcase (i) ($b$-edge first) $\le w(2 - \delta) - 1 < -\frac{\delta^3}{4 - \delta^3} < 0$; on $\mathcal{B}_v$ Subcase (ii) ($u^* \in N_K(v)$ has $r_{u^*}(\tau_v - 1) \ge 1$) partitions $b$-edges into $U_v$ ($|U_v| \le 3$) and $L_v$, notes $E_U, E_L$ are mutually exclusive, $E_L \implies D_v \ge 1$ by monotonicity of $r_u$, giving pointwise $\widetilde{Y}_v \le (w - 1) + w\mathbf{1}[E_U] + (w - 1)\mathbf{1}[E_L]$, drops $(w - 1)\mathbf{1}[E_L] \le 0$ using $w < 1$, and bounds $\Pr[E_U \mid \mathcal{F}_{\tau_v}] \le 1 - \delta^3$, obtaining $\le w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0$. Concludes $\mathrm{QC}(\pi') \le 4n + C(\delta)\mathbb{E}[|\mathcal{G}'|] \le 4n + C(\delta)\alpha_{\mathrm{IS}}(K)$.
- **Partial credit (1 pt):** Gets two of the three parts right, or omits the $U_v \sqcup L_v$ monotonicity/pointwise-drop argument ($w < 1$) in Subcase (ii), or fails to charge $(a_v, x_v)$ in $D_v$.
- **No credit (0 pts):** Assumes an optimal/canonical policy order rather than bounding an arbitrary adaptive policy, or fails to prove $\mathcal{G}'(\omega)$ is deterministically an independent set.

---

## Question 5 — Cubic normalization, dyadic gap, and one-sided-error $\mathrm{RP}$ extraction *(2 pts)*

- **Full credit (2 pts):**
  1. *Proposition 5:* Sketches all four steps from $\mathrm{Gap\text{-}MAX\text{-}E3SAT}(B)$ ($B \ge 3$): $3m$-vertex literal conflict graph $H(\Phi)$ ($\alpha_{\mathrm{IS}} = \mathrm{MAX\text{-}SAT}(\Phi)$); vertex splitting ($v \mapsto v_1 - u - v_2$, $+2$ vertices, $+1$ to $\alpha_{\mathrm{IS}}$) to reduce degrees to $\{2, 3\}$; 5-vertex degree-2 padding gadget $P$ ($\alpha_{\mathrm{IS}}(P) = \alpha_{\mathrm{IS}}(P \setminus \{w\}) = 2$) to achieve $3$-regularity; and disjoint copies of $K_4$ $(4, 1)$, $K_{3,3}$ $(6, 3)$, and $3$-prism $(6, 2)$ normalizing to $|V_K| = 60Bm$ and $\alpha_{\mathrm{IS}}(K) = \mathrm{MAX\text{-}SAT}(\Phi) + 24Bm$ ($\gamma = \frac{24B + c}{60B}$, $\beta = \frac{24B + c - \rho}{60B}$).
  2. *Dyadic gap & encoding:* Explains choosing smallest $k \ge 3$ with $7 \cdot 2^{-k} \le \frac{\gamma - \beta}{2\gamma}$, $\delta = 2^{-k}$, so $(1 - 6\delta)(1 - \delta)\gamma > \frac{\gamma + \beta}{2} > \beta$; constant bit-length edge parameters and $\eta = \Theta(1/n)$ give $O(n \log n)$ binary length; defines $u_{\mathrm{YES}} = 4 + \frac{\gamma + \beta}{2}C(\delta)$, $u_{\mathrm{NO}} = 4 + \beta C(\delta)$, $\varepsilon_0 = \frac{\frac{\gamma - \beta}{4}C(\delta)}{u_{\mathrm{YES}}} \in (0, 1)$, with $(1 - \varepsilon_0)u_{\mathrm{YES}} = 4 + \frac{\gamma + 3\beta}{4}C(\delta) > u_{\mathrm{NO}}$.
  3. *$\mathrm{RP}$ extractor:* Simulating $T = \lceil \frac{4}{\gamma - \beta} \rceil$ independent runs of $\pi'$ uses exact $k$-bit coin flips per risky edge ($p = 1 - 2^{-k}$, zero rounding error) and accepts iff $\max_j |\mathcal{G}'_j| > \beta n$. On NO, $|\mathcal{G}'_j| \le \alpha_{\mathrm{IS}}(K) \le \beta n$ deterministically ($q = 0$, zero false positives). On YES, $\mathbb{E}[|\mathcal{G}'|] \ge \frac{\gamma + 3\beta}{4}n$ and $0 \le |\mathcal{G}'| \le n$ yield Markov bound $q \ge \frac{\gamma - \beta}{4(1 - \beta)} \ge \frac{\gamma - \beta}{4}$, so $1 - (1 - q)^T \ge 1 - e^{-1} > 1/2$, proving $\mathrm{NP} = \mathrm{RP}$.
- **Partial credit (1 pt):** Correctly explains either Proposition 5 OR the dyadic $\mathrm{RP}$ Markov amplification, but omits the other or misses why dyadic $\delta = 2^{-k}$ gives exact sampling / zero false positives.
- **No credit (0 pts):** Fails to connect $(1 - \varepsilon_0)\mathrm{OPT}$ to $\mathbb{E}[|\mathcal{G}'|]$ or gives a two-sided-error argument instead of one-sided $\mathrm{RP}$.

---

## Question 6 — Required counterfactual ($w \mapsto w' = \frac{2}{4 - \delta^2}$) *(2 pts)*

- **Full credit (2 pts):** Correctly identifies all three elements:
  1. *What survives:*
     - **Stage 1 (Theorem 2)** survives completely (adjusting $w_{\min} = w'$ and $W = 7n + 5nw'$ in condition (1)): $\mathrm{OPT}_{\mathrm{FE285}}(I_\eta) = \eta \cdot \mathrm{OPT}_{\mathrm{QC}}$ and online conversion $\mathrm{Val}(\pi) \le \eta \cdot \mathrm{QC}(\pi')$ still hold identically.
     - **Stage 2 Completeness (Theorem 3)** survives with $C'(\delta) := w'(2 - \delta^4) - 1 = \frac{\delta^2(1 - 2\delta^2)}{4 - \delta^2} > 0$.
     - **Stage 2 Pointwise decomposition (6)** ($\sum_u \max(0, r_u - 1) = \sum_v D_v$, $w(M(\pi')) \le 4n + \sum_v \widetilde{Y}_v$, and $(w' - 1)\mathbf{1}[E_L] \le 0$ since $w' \in (1/2, 1)$) and **Theorem 4 Subcase (i)** ($b$-edge first: $w'(2 - \delta) - 1 = -\frac{\delta(2 - \delta)}{4 - \delta^2} < 0$) both survive.
  2. *Exact breakdown in Theorem 4 Subcase (ii) AND genuine gap collapse:*
     - Computes the shifted threshold for $w' = \frac{2}{4 - \delta^2}$: with **$3$ unblocked $b$-edges**, $w'(2 - \delta^3) - 1 = +\frac{\delta^2(1 - 2\delta)}{4 - \delta^2} > 0$ (**strictly positive**!), whereas negative expected gain only occurs at **$\le 2$ unblocked $b$-edges**: $w'(2 - \delta^2) - 1 = -\frac{\delta^2}{4 - \delta^2} < 0$.
     - Thus Theorem 4 Subcase (ii) breaks whenever a vertex $v$ has exactly **one** occupied neighbor ($|U_v| = 3$): profitable activation no longer forbids adjacent vertices, breaking the independent-set property of $\mathcal{G}'$.
     - Shows the YES/NO Cubic MAX-IS gap genuinely collapses (not just the proof): any subset $S' \subseteq V_K$ inducing maximum degree $\le 1$ allows every $v \in S'$ to retain its private dummy plus $\ge 2$ out-ports into $V_K \setminus S'$ ($\ge 3$ unblocked $b$-edges), so running the dummy-first skipping policy over $S'$ (querying only $(b_v, d_v)$ and out-ports to $V_K \setminus S'$) breaks zero bridges and achieves $\mathrm{OPT}_{\mathrm{QC}} \ge 4n + (1 - 6\delta)(1 - \delta)\frac{\delta^2(1 - 2\delta)}{4 - \delta^2}|S'|$. **Every** $3$-regular graph $K$ has such a subset $S'$ with $|S'| \ge n/2$ (by taking a maximum cut $V_K = V_1 \sqcup V_2$, where every vertex has $\ge 2$ crossing edges hence internal degree $\le 1$—or concretely, on disjoint copies of $K_4$, $\alpha_{\mathrm{IS}} = n/4$ while picking one edge per $K_4$ gives $|S'| = n/2$). Because $\beta < \gamma \le 1/2$ and $\frac{\delta^2(1 - 2\delta)}{4 - \delta^2} = (1 - O(\delta))C'(\delta)$, NO instances achieve $\ge 4n + \frac{1}{2}(1 - O(\delta))C'(\delta)n$, matching or exceeding YES instances and destroying the separation.
  3. *Conclusion about a PTAS for FE-285:* **Nothing follows about whether FE-285 admits a PTAS** from this perturbed construction alone—a broken hardness reduction neither yields a PTAS nor contradicts the original APX-hardness proof with $w = \frac{2}{4 - \delta^3}$.
- **Partial credit (1 pt):** Computes $w'(2 - \delta^3) - 1 > 0 > w'(2 - \delta^2) - 1$ and identifies what survives vs. Subcase (ii) breaking, **but** either omits the explicit degree-$\le 1$ / size-$\ge n/2$ (or $K_4$-edge) demonstration that the YES/NO gap genuinely collapses, or draws an unwarranted conclusion about the existence of a PTAS.
- **No credit (0 pts):** Claims Stage 1 or Subcase (i) breaks, miscomputes the sign of $w'(2 - \delta^3) - 1$, or claims the perturbed reduction proves FE-285 has a PTAS.

---

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [Solution.lean](../lean/Solution.lean) · [decision.md](decision.md) · [scope.md](scope.md) · [prior.md](prior.md)
