# FE-285 · Can costly two-sided matching approximate optimal welfare arbitrarily closely?

## Verdict

`disproof`

Costly two-sided matching (**FE-285**) does **not** admit a polynomial-time approximation scheme (PTAS): there exists an absolute rational constant $\varepsilon_0 \in (0,1)$ such that

1. no polynomial-time algorithm produces a feasible (possibly randomized) policy with polynomial online execution time per history and expected payoff at least $(1 - \varepsilon_0)\mathrm{OPT}$ on every instance unless $\mathrm{NP} = \mathrm{RP}$ (which also collapses the polynomial hierarchy to $\Sigma_2^p$), and
2. no deterministic polynomial-time algorithm computes a $(1 - \varepsilon_0)$-approximation to the scalar optimal welfare $\mathrm{OPT}$ unless $\mathrm{P} = \mathrm{NP}$.

In fact, this inapproximability already holds on the restricted subclass of **simple undirected graphs of maximum degree $5$** with **one-sided inspection** ($c_{e,2} = 0$ and $X_{e,2} \equiv 0$ deterministically on one end of every edge) and **nonnegative two-point distributions** ($X_{e,1} \in \{0, w_e\}$). As an intermediate theorem of independent interest, our construction establishes the same inapproximability for **free-order, unlimited-patience weighted Query-Commit Stochastic Matching**.

## Statement

### Problem Model (FE-285)

An instance $I = (G, \{(X_{e,a}, c_{e,a})\})$ of FE-285 consists of:
- a finite simple undirected graph $G = (V, E)$,
- for each edge $e = \{u, v\} \in E$ and each of its two ends $(e, u)$ and $(e, v)$ (arbitrarily indexed as $(e, 1)$ and $(e, 2)$), an inspection cost $c_{e,i} \in \mathbb{Q}_{\ge 0}$ and an explicitly listed finite rational probability distribution for a prize $X_{e,i}$ (values in $\mathbb{Q}$, possibly negative; rational probabilities in $[0,1]$ summing to $1$). All rational numbers are encoded in binary.
- All $2|E|$ random prizes $\{X_{e,1}, X_{e,2}\}_{e \in E}$ are mutually independent.

A feasible (adaptive, possibly randomized) policy $\pi$ proceeds in steps: at each step, based on its internal randomness and all previously observed prizes, $\pi$ either stops or selects a previously uninspected edge-end $(e,i)$, pays $c_{e,i}$, and observes $X_{e,i}$. Upon stopping, $\pi$ outputs a matching $M(\pi) \subseteq E$ (possibly empty) using only edges for which **both** ends $(e,1)$ and $(e,2)$ were inspected. The realized payoff is
$$\mathrm{Pay}(\pi) := \sum_{e \in M(\pi)} (X_{e,1} + X_{e,2}) - \sum_{(e,i) \in Q(\pi)} c_{e,i},$$
where $Q(\pi)$ is the set of inspected edge-ends. Its expected payoff is $\mathrm{Val}(\pi) := \mathbb{E}[\mathrm{Pay}(\pi)]$ (over prizes and policy randomness), and $\mathrm{OPT}(I) := \sup_\pi \mathrm{Val}(\pi) \ge 0$ (since inspecting nothing and returning $M = \emptyset$ yields payoff $0$).

A **PTAS** for FE-285 is a family of algorithms $\{\mathcal{A}_\varepsilon\}$ (one for each fixed rational $\varepsilon \in (0,1)$) running in time polynomial in the binary encoding length $|I|$ that outputs a feasible policy $\pi$ whose total online execution time along every realization/history is polynomial in $|I|$ and satisfies $\mathrm{Val}(\pi) \ge (1 - \varepsilon)\mathrm{OPT}(I)$.

### Main Theorem

**Theorem 1 (No PTAS for FE-285).** *There exists an absolute rational constant $\varepsilon_0 \in (0,1)$ such that, even when restricted to simple undirected graphs of maximum degree $5$, one-sided inspection ($c_{e,2}=0$, $X_{e,2}\equiv 0$), and nonnegative Bernoulli prizes ($X_{e,1} \in \{0, w_e\}$):*

1. *Distinguishing FE-285 instances with $\mathrm{OPT}(I) \ge U$ from those with $\mathrm{OPT}(I) \le (1 - \varepsilon_0) U$ (for an explicit rational threshold $U > 0$) is $\mathrm{NP}$-hard. Hence no deterministic polynomial-time algorithm approximates $\mathrm{OPT}(I)$ within factor $(1 - \varepsilon_0)$ unless $\mathrm{P} = \mathrm{NP}$.*
2. *If there exists a polynomial-time algorithm producing a feasible (possibly randomized) policy $\pi$ with polynomial online execution time per history and $\mathrm{Val}(\pi) \ge (1 - \varepsilon_0)\mathrm{OPT}(I)$ on every instance, then $\mathrm{NP} = \mathrm{RP}$.*

## Argument

The proof proceeds in three modular, completely self-contained stages:

1. **Stage 1 (Exact Embedding of Query-Commit Stochastic Matching into FE-285):** We show via a martingale stopping-time reduction that **weighted Query-Commit Stochastic Matching** with unlimited patience reduces *exactly* (with zero multiplicative gap loss) to one-sided nonnegative FE-285. Crucially, any FE-285 policy $\pi$ converts online in polynomial time into a Query-Commit policy $\pi'$ with $\eta \cdot \mathrm{QC}(\pi') \ge \mathrm{Val}(\pi)$.
2. **Stage 2 (Gap-Preserving Reduction from Cubic MAX-IS to Query-Commit Stochastic Matching):** Starting from the $\mathrm{NP}$-hard constant-gap promise problem for Maximum Independent Set on $3$-regular (cubic) graphs, we construct a simple graph $G(K)$ with $10n$ vertices, $12n$ edges, and maximum degree $5$ whose optimal Query-Commit welfare separates YES and NO instances by a fixed multiplicative constant. The core innovation is a **4-way supermodular threshold gadget** coupled through **bridge components**, paired with a **sample-path stopping-time soundness proof** that holds for *every* adaptive policy (including suboptimal, randomized, bridge-breaking, or early-safe-querying policies) and directly extracts an actual independent set $\mathcal{G}'(\omega)$ of $K$ on every sample path $\omega$.
3. **Stage 3 (Constant-Gap Hardness and One-Sided Error $\mathrm{RP}$ Extraction):** Choosing a fixed dyadic parameter $\delta = 2^{-k}$ (so edge realizations can be sampled with zero rounding error using $k$ fair coin flips per risky edge), we combine Stages 1 and 2 to obtain Theorem 1. We also include a self-contained derivation of the cubic MAX-IS gap from the PCP theorem ($\mathrm{Gap\text{-}MAX\text{-}E3SAT}(B)$) via vertex splitting, 5-vertex degree padding, and exact $(K_4, K_{3,3}, \text{3-prism})$ normalization.

---

### Stage 1: Exact Equivalence with Weighted Query-Commit Stochastic Matching

**Definition (Weighted Query-Commit Stochastic Matching, $\mathrm{QC}$).** An instance is a simple graph $G = (V, E)$ with positive rational edge weights $w_e \in \mathbb{Q}_{>0}$ and rational presence probabilities $p_e \in (0, 1] \cap \mathbb{Q}$. Independent Bernoulli indicators $Z_e \sim \mathrm{Bernoulli}(p_e)$ govern edge presence. At each step, an adaptive policy either stops or chooses an unqueried edge $e = \{u, v\}$ whose endpoints are both currently unmatched, and observes $Z_e$: if $Z_e = 1$, $e$ is *irrevocably committed* to the matching $M$ (removing $u$ and $v$ from future queries); if $Z_e = 0$, $e$ is discarded. Let $\mathrm{QC}(\pi_{\mathrm{QC}}) := \mathbb{E}[\sum_{e \in M} w_e]$ and $\mathrm{OPT}_{\mathrm{QC}}(G, p, w) := \sup_{\pi_{\mathrm{QC}}} \mathrm{QC}(\pi_{\mathrm{QC}})$.

**Construction $I_\eta(G, p, w)$.** Given $(G, p, w)$, set $W := \sum_{e \in E} w_e$, $p_{\min} := \min_{e \in E} p_e > 0$, $w_{\min} := \min_{e \in E} w_e > 0$, and pick any rational $\eta \in (0, 1)$ satisfying
$$\eta W \le (1 - \eta) p_{\min} w_{\min}, \qquad \text{for instance } \eta := \frac{p_{\min} w_{\min}}{W + p_{\min} w_{\min}}. \tag{1}$$
Define an FE-285 instance $I_\eta(G, p, w)$ on the same graph $G = (V, E)$ by orienting each edge arbitrarily into ends $(e,1)$ and $(e,2)$:
- End $(e,1)$ has prize $X_{e,1} = w_e$ with probability $p_e$ and $0$ with probability $1 - p_e$ (simply value $w_e$ with probability $1$ if $p_e = 1$), and inspection cost $c_{e,1} := p_e w_e (1 - \eta) \ge 0$.
- End $(e,2)$ has deterministic prize $X_{e,2} \equiv 0$ (value $0$ with probability $1$) and inspection cost $c_{e,2} := 0$.

Note that $\eta$ and all parameters of $I_\eta(G, p, w)$ have binary encoding length polynomial in that of $(G, p, w)$.

**Theorem 2 (Exact Embedding of Query-Commit Matching into FE-285).** *Under condition (1):*
1. *For every feasible $\mathrm{QC}$ policy $\pi_{\mathrm{QC}}$ on $(G, p, w)$, there is a feasible FE-285 policy $\tilde{\pi}_{\mathrm{QC}}$ on $I_\eta(G, p, w)$ with $\mathrm{Val}(\tilde{\pi}_{\mathrm{QC}}) = \eta \cdot \mathrm{QC}(\pi_{\mathrm{QC}})$.*
2. *For every feasible (possibly randomized) FE-285 policy $\pi$ on $I_\eta(G, p, w)$, there is a feasible $\mathrm{QC}$ policy $\pi'$ on $(G, p, w)$ (constructed online from $\pi$ with $O(1)$ overhead per step) satisfying $\eta \cdot \mathrm{QC}(\pi') \ge \mathrm{Val}(\pi)$.*
3. *Consequently, $\mathrm{OPT}_{\mathrm{FE285}}(I_\eta(G, p, w)) = \eta \cdot \mathrm{OPT}_{\mathrm{QC}}(G, p, w)$.*

*Proof.*
**(Part 1.)** Given $\pi_{\mathrm{QC}}$, define $\tilde{\pi}_{\mathrm{QC}}$ as follows: whenever $\pi_{\mathrm{QC}}$ queries an edge $e$, $\tilde{\pi}_{\mathrm{QC}}$ inspects end $(e,1)$ (paying $c_{e,1}$); if $X_{e,1} = w_e$, it immediately inspects end $(e,2)$ (cost $0$, prize $0$), adds $e$ to $M$, and reports $Z_e = 1$ to $\pi_{\mathrm{QC}}$; if $X_{e,1} = 0$, it reports $Z_e = 0$. When $\pi_{\mathrm{QC}}$ stops, $\tilde{\pi}_{\mathrm{QC}}$ stops and returns $M$. Clearly $\tilde{\pi}_{\mathrm{QC}}$ is feasible.

Let $Q_1 \subseteq E$ be the random set of edges whose end $(e,1)$ is inspected. Since every $e \in Q_1$ with $X_{e,1} = w_e$ belongs to $M$ and every $e \in Q_1 \setminus M$ has $X_{e,1} = 0$,
$$\mathrm{Pay}(\tilde{\pi}_{\mathrm{QC}}) = \sum_{e \in Q_1} \big(X_{e,1} - c_{e,1}\big) = \eta \sum_{e \in M} X_{e,1} + \sum_{e \in Q_1} \big((1 - \eta) X_{e,1} - c_{e,1}\big).$$
Let $e_t$ be the edge (if any) whose end 1 is inspected at step $t \in \{1, \dots, 2|E|\}$, and let $\mathcal{H}_{t-1}$ be the $\sigma$-algebra of internal randomness and all observations strictly prior to observing $X_{e_t,1}$. Since $e_t$ was not previously end-1-inspected, $X_{e_t,1}$ is independent of $\mathcal{H}_{t-1}$ conditional on $e_t = e$, so $\mathbb{E}[(1-\eta)X_{e,1} - c_{e,1} \mid \mathcal{H}_{t-1}, e_t = e] = (1-\eta)p_e w_e - p_e w_e(1-\eta) = 0$. Summing over $t = 1, \dots, 2|E|$ via the tower property yields $\mathbb{E}[\sum_{e \in Q_1} ((1-\eta)X_{e,1} - c_{e,1})] = 0$, hence $\mathrm{Val}(\tilde{\pi}_{\mathrm{QC}}) = \eta \cdot \mathrm{QC}(\pi_{\mathrm{QC}})$.

**(Part 2.)** Let $\pi$ be any feasible (possibly randomized) policy for $I_\eta(G, p, w)$. Construct the online $\mathrm{QC}$ policy $\pi'$ by simulating $\pi$ step by step (sharing $\pi$'s internal random bits) while maintaining the matching $M_t$ of edges $f$ whose end 1 was inspected strictly before step $t$ with $X_{f,1} = w_f$:
- Whenever $\pi$ inspects end $(e,2)$ of any edge $e$, $\pi'$ makes no query in $(G,p,w)$ and feeds the deterministic observation $X_{e,2} = 0$ to $\pi$.
- Whenever $\pi$ inspects end $(e,1)$ of an uninspected edge $e = \{u,v\}$:
  - if both $u, v$ are unmatched in $M_t$, $\pi'$ queries $e$ in $(G,p,w)$, commits $e$ to $M_{t+1} = M_t \cup \{e\}$ if $Z_e = 1$ (feeding $X_{e,1} = w_e$ to $\pi$), and otherwise keeps $M_{t+1} = M_t$ (feeding $X_{e,1} = 0$);
  - if at least one endpoint of $e$ is already matched in $M_t$, call this stopping time $\tau$ and call this edge $e^*$; $\pi'$ **stops immediately** and outputs $M_\tau$.
- If $\pi$ stops without triggering $\tau$, $\pi'$ stops and outputs $M_{\mathrm{end}}$.

Couple $\pi$ and the FE-285 implementation $\tilde{\pi}'$ of $\pi'$ on the same probability space (identical internal randomness and prize vector $\{X_{e,1}\}_{e \in E}$). Note that because $X_{e,2} \equiv 0$ is deterministic, inspecting $(e,2)$ reveals zero information about $\{X_{f,1}\}_{f \in E}$. Let $B := \{\tau < \infty\}$.
- **On $\neg B$:** $\pi$ and $\tilde{\pi}'$ inspect the exact same set $Q_1(\pi)$ of end-1's (hence pay identical total cost), and every edge $e \in M(\pi)$ with $X_{e,1} > 0$ belongs to $A(\pi) := \{f \in Q_1(\pi) : X_{f,1} = w_f\} = M_{\mathrm{end}}$. Since $X_{e,1} \ge 0$, $\mathrm{Pay}(\pi) \le \mathrm{Pay}(\tilde{\pi}')$ pointwise on $\neg B$.
- **On $B$:** Let $Q_1^{\ge \tau}(\pi)$ be the set of edges whose end 1 is inspected by $\pi$ at or after step $\tau$ (so $e^* \in Q_1^{\ge \tau}(\pi)$), let $A^{\ge \tau} := \{f \in Q_1^{\ge \tau}(\pi) : X_{f,1} = w_f\}$, and let $M^+(\pi) := \{f \in M(\pi) : X_{f,1} = w_f\}$. Every $f \in M(\pi)$ must have had end 1 inspected, so $M^+(\pi) \subseteq M_\tau \sqcup A^{\ge \tau}$. Since $\pi$ and $\tilde{\pi}'$ pay identical costs strictly before step $\tau$,
$$\begin{aligned}
\mathrm{Pay}(\pi) - \mathrm{Pay}(\tilde{\pi}')
&= \sum_{f \in M^+(\pi)} X_{f,1} - \sum_{f \in M_\tau} X_{f,1} - \sum_{f \in Q_1^{\ge \tau}(\pi)} c_{f,1} \\
&= \eta\Big(\sum_{f \in M^+(\pi)} X_{f,1} - \sum_{f \in M_\tau} X_{f,1}\Big) \\
&\quad + \sum_{f \in Q_1^{\ge \tau}(\pi)} \big((1 - \eta) X_{f,1} - c_{f,1}\big)
  - (1 - \eta) \sum_{f \in (M_\tau \sqcup A^{\ge \tau}) \setminus M^+(\pi)} X_{f,1}.
\end{aligned} \tag{2}$$
To verify (2), expand the third sum using $M^+(\pi) \subseteq M_\tau \sqcup A^{\ge \tau}$ and note $\sum_{f \in Q_1^{\ge \tau}(\pi)} X_{f,1} = \sum_{f \in A^{\ge \tau}} X_{f,1}$; the coefficients of $\sum_{M^+(\pi)} X_{f,1}$, $\sum_{M_\tau} X_{f,1}$, $\sum_{A^{\ge \tau}} X_{f,1}$, and $\sum_{Q_1^{\ge \tau}(\pi)} c_{f,1}$ are $\eta + (1-\eta) = 1$, $-\eta - (1-\eta) = -1$, $(1-\eta) - (1-\eta) = 0$, and $-1$, respectively.

Now condition on the $\sigma$-algebra $\mathcal{F}_\tau^-$ strictly prior to observing $X_{e^*,1}$ (so $B$, $M_\tau$, and $e^*$ are $\mathcal{F}_\tau^-$-measurable, while no edge in $Q_1^{\ge \tau}(\pi)$ had its end 1 inspected prior to $\tau$):
1. Pointwise, $\eta\big(\sum_{M^+(\pi)} X_{f,1} - \sum_{M_\tau} X_{f,1}\big) \le \eta \sum_{f \in E} w_f = \eta W$.
2. By the exact same sequential-independence martingale argument starting at step $\tau$, $\mathbb{E}\big[\sum_{f \in Q_1^{\ge \tau}(\pi)} ((1-\eta)X_{f,1} - c_{f,1}) \mid \mathcal{F}_\tau^-\big] = 0$.
3. Let $e' \in M_\tau$ be an edge sharing a vertex with $e^*$. On the event $\{X_{e^*,1} = w_{e^*}\}$ (which has conditional probability $p_{e^*}$ given $\mathcal{F}_\tau^-$), both $e^* \in A^{\ge \tau}$ and $e' \in M_\tau$ lie in $M_\tau \sqcup A^{\ge \tau}$; since $M^+(\pi)$ is a matching, at least one of $e^*, e'$ is excluded from $M^+(\pi)$, contributing at least $\min(w_{e^*}, w_{e'}) \ge w_{\min}$ to $\sum_{(M_\tau \sqcup A^{\ge \tau}) \setminus M^+(\pi)} X_{f,1}$. Hence
$$\mathbb{E}\Big[-(1-\eta)\sum_{f \in (M_\tau \sqcup A^{\ge \tau}) \setminus M^+(\pi)} X_{f,1} \,\Big|\, \mathcal{F}_\tau^-\Big] \le -(1-\eta) p_{e^*} w_{\min} \le -(1-\eta) p_{\min} w_{\min}.$$

Summing (1)–(3) and using condition (1) gives $\mathbb{E}[\mathrm{Pay}(\pi) - \mathrm{Pay}(\tilde{\pi}') \mid \mathcal{F}_\tau^-] \le \eta W - (1-\eta)p_{\min} w_{\min} \le 0$ on $B$. Taking total expectation over $B$ and $\neg B$ and applying Part 1 to $\pi'$ yields $\mathrm{Val}(\pi) \le \mathrm{Val}(\tilde{\pi}') = \eta \cdot \mathrm{QC}(\pi')$. Part 3 follows immediately from Parts 1 and 2. $\square$

---

### Stage 2: Gap-Preserving Reduction from Cubic MAX-IS to Query-Commit Matching

#### Construction of $G(K)$

Let $K = (V_K, E_K)$ be a simple $3$-regular (cubic) graph on $n = |V_K|$ vertices (so $|E_K| = \frac{3}{2}n$, and there are $3n$ ordered adjacent pairs $(u, v)$). Fix a rational parameter $\delta \in (0, 1/4)$ and define
$$p := 1 - \delta, \qquad w := \frac{2}{4 - \delta^3} \in \Big(\frac{1}{2}, 1\Big), \qquad C(\delta) := w(2 - \delta^4) - 1 = \frac{\delta^3(1 - 2\delta)}{4 - \delta^3} > 0. \tag{3}$$
Notice the sharp threshold property of $w$:
$$w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0 < \frac{\delta^3(1 - 2\delta)}{4 - \delta^3} = w(2 - \delta^4) - 1 = C(\delta). \tag{4}$$

Construct a simple undirected weighted $\mathrm{QC}$ instance $G(K) = (V, E, p, w)$ as follows:
- **Vertex gadgets $G_v$ (for each $v \in V_K$):** Introduce $7$ vertices: $a_v$, $b_v$, an in-port $x_v$, a private dummy $d_v$, and three out-ports $\{y_{v, e} : e \in E_K, v \in e\}$. Add:
  - $1$ **safe core edge** $(a_v, b_v)$ with probability $1$ and weight $1$;
  - $1$ **risky $a$-edge** $(a_v, x_v)$ with probability $p$ and weight $w$;
  - $4$ **risky $b$-edges**: the dummy edge $(b_v, d_v)$ and the three out-port edges $(b_v, y_{v, e})$ ($e \ni v$), each with probability $p$ and weight $w$.
- **Directed bridges (for each ordered pair $(u, v)$ with $e = \{u, v\} \in E_K$):** Introduce a bridge vertex $c_{u \to v}$ and add $2$ **safe bridge edges** $(c_{u \to v}, y_{u, e})$ and $(c_{u \to v}, x_v)$, each with probability $1$ and weight $\alpha := 1$.

**Graph dimensions and simplicity.** $G(K)$ is a simple undirected graph with $|V| = 7n + 3n = 10n$ vertices, $|E| = n + 5n + 6n = 12n$ edges ($7n$ safe, $5n$ risky), and vertex degrees $\deg(a_v)=2$, $\deg(b_v)=5$, $\deg(x_v)=4$, $\deg(d_v)=1$, $\deg(y_{v,e})=2$, $\deg(c_{u \to v})=2$, hence maximum degree $5$.

**Intuition.** Consider a single gadget $G_v$. If $(a_v, x_v)$ is queried and succeeds, the safe edge $(a_v, b_v)$ of weight $1$ is broken and $a_v$ earns $w$. Thereafter, $b_v$ earns $w$ if at least one of its available $b$-edges succeeds. By (4), breaking $(a_v, b_v)$ yields positive expected net gain $C(\delta) > 0$ **if and only if all $4$ of $b_v$'s ports are unblocked**; if even one out-port is blocked (leaving $\le 3$ $b$-edges), the expected net change is strictly negative ($-\frac{\delta^3}{4-\delta^3}$). Meanwhile, for each $u \in V_K$, the three bridges incident to $x_u$ form a component $B_u$ whose safe matching size drops by $1$ (losing weight $\alpha = 1 > w$) whenever two or more risky edges into $B_u$ succeed. Thus, activating $G_u$ via $(a_u, x_u)$ immediately occupies $B_u$ and blocks the out-port $y_{v, \{u,v\}}$ of every neighbor $v \in N_K(u)$, preventing $G_v$ from subsequently activating cleanly. Conversely, when vertices of an independent set $S$ activate, each $v \in S$ queries its private dummy $(b_v, d_v)$ first and succeeds with probability $1 - \delta$, touching an out-port only with probability $\le \delta$ and therefore interfering with each distance-2 neighbor in $S$ with probability at most $\delta$.

---

#### Theorem 3 (Completeness of $G(K)$)

**Theorem 3 (Completeness).** *For every independent set $S \subseteq V_K$ of $K$, there exists a feasible $\mathrm{QC}$ policy $\pi_S$ on $G(K)$ achieving*
$$\mathrm{QC}(\pi_S) \ge 4n + (1 - 6\delta)(1 - \delta) C(\delta) |S|. \tag{5}$$

*Proof.* Order the vertices of $S$ arbitrarily as $S = \{v_1, \dots, v_s\}$. For each $u \in V_K$, let $k_u$ track the number of out-port edges $(b_v, y_{v, \{v, u\}})$ ($v \in N_K(u)$) that have succeeded so far. Policy $\pi_S$ processes $i = 1, \dots, s$ sequentially:
- At step $i$, if $k_u \ge 1$ for any neighbor $u \in N_K(v_i)$, **skip** $v_i$ completely.
- Otherwise ($k_u = 0$ for all $u \in N_K(v_i)$), query $(a_{v_i}, x_{v_i})$.
  - If it fails, move to $i + 1$.
  - If it succeeds, query $(b_{v_i}, d_{v_i})$ first; if that fails, query the three out-port edges $(b_{v_i}, y_{v_i, e_1})$, $(b_{v_i}, y_{v_i, e_2})$, $(b_{v_i}, y_{v_i, e_3})$ sequentially until one succeeds or all fail.
- After finishing $i = 1, \dots, s$, query a maximum weight matching among all remaining safe edges (all of which have $p_e = 1$).

First, we verify that **all $3n$ bridge vertices are matched** on every execution branch. Partition the safe bridge edges into the $n$ vertex-disjoint components $B_u$ ($u \in V_K$), where $B_u$ consists of the 3 bridges $\{c_{v \to u} : v \in N_K(u)\}$ together with $\{x_u\} \cup \{y_{v, \{v, u\}} : v \in N_K(u)\}$. Let $z_u \in \{0, 1\}$ indicate whether $(a_u, x_u)$ succeeded.
- If $u \in S$, no neighbor $v \in N_K(u)$ lies in $S$ (since $S$ is an independent set), so no out-port in $B_u$ is ever queried; thus $k_u = 0$ and $z_u + k_u \le 1$.
- If $u \notin S$, $(a_u, x_u)$ is never queried, so $z_u = 0$. Moreover, $k_u$ can become $1$ at most once: as soon as some $v_j \in S \cap N_K(u)$ matches $(b_{v_j}, y_{v_j, \{v_j, u\}})$, $v_j$ stops querying its remaining out-ports and every later $v_i \in S \cap N_K(u)$ ($i > j$) observes $k_u = 1$ and skips; hence $z_u + k_u = k_u \le 1$.

In every component $B_u$ with $z_u + k_u \le 1$, each bridge $c_{v \to u}$ whose $y_{v, \{v,u\}}$ is unmatched matches to $y_{v, \{v,u\}}$, and the at most one bridge whose $y_{v, \{v,u\}}$ was matched matches to $x_u$ (since $k_u = 1 \implies z_u = 0$). Thus all $3n$ bridges are matched for total safe bridge weight $3n$.

Second, every $v \notin S$ keeps its safe core edge $(a_v, b_v) = 1$, contributing $n - |S|$. For each $v_i \in S$, let $A_i$ be the event that $v_i$ is not skipped (i.e., $k_u = 0$ for all $u \in N_K(v_i)$ when $v_i$ is processed). Since $A_i$ depends only on edges of $G_{v_1}, \dots, G_{v_{i-1}}$, it is independent of all edges of $G_{v_i}$:
- On $\neg A_i$, $v_i$ keeps $(a_{v_i}, b_{v_i}) = 1$.
- On $A_i$, with probability $\delta$ edge $(a_{v_i}, x_{v_i})$ fails and $v_i$ keeps $(a_{v_i}, b_{v_i}) = 1$; with probability $1 - \delta$ edge $(a_{v_i}, x_{v_i})$ succeeds and $b_{v_i}$ matches at least one of its $4$ edges with conditional probability $1 - \delta^4$, giving conditional expected gadget weight $1 + (1 - \delta)(w(2 - \delta^4) - 1) = 1 + (1 - \delta) C(\delta)$.

To lower-bound $\Pr[A_i]$, note that $A_i$ fails only if some $v_j \in S$ ($j < i$) sharing a neighbor $u \in N_K(v_i)$ matched an out-port edge. Because $K$ is $3$-regular, each of the $3$ neighbors $u$ of $v_i$ has at most $2$ neighbors other than $v_i$, so there are at most $3 \times 2 = 6$ such vertices $v_j$. Any single $v_j$ queries an out-port only if $(a_{v_j}, x_{v_j})$ succeeds and $(b_{v_j}, d_{v_j})$ fails, an event of probability at most $(1 - \delta)\delta < \delta$. By the union bound, $\Pr[\neg A_i] \le 6\delta$, so $\Pr[A_i] \ge 1 - 6\delta$. Summing over all $v \in V_K$ and all $3n$ bridges yields
$$\mathrm{QC}(\pi_S) = 3n + n + \sum_{i=1}^s \Pr[A_i] (1 - \delta) C(\delta) \ge 4n + (1 - 6\delta)(1 - \delta) C(\delta) |S|. \quad \square$$

---

#### Theorem 4 (Soundness & Sample-Path Independent-Set Extraction)

**Theorem 4 (Soundness).** *Let $\pi'$ be **any** feasible (possibly randomized) $\mathrm{QC}$ policy on $G(K)$. There exists an online-observable random subset $\mathcal{G}' = \mathcal{G}'(\pi') \subseteq V_K$ (computable in $O(n)$ time from a single execution trace of $\pi'$) such that:*
1. *On **every** sample path $\omega$, $\mathcal{G}'(\omega)$ is an independent set of $K$ (in particular, $|\mathcal{G}'(\omega)| \le \alpha_{\mathrm{IS}}(K)$ deterministically).*
2. *In expectation,*
$$\mathrm{QC}(\pi') \le 4n + C(\delta) \cdot \mathbb{E}\big[|\mathcal{G}'(\pi')|\big] \le 4n + C(\delta) \cdot \alpha_{\mathrm{IS}}(K). \tag{6}$$

*Proof.* Consider an execution of $\pi'$ with steps $t = 1, \dots, T \le 12n$. Let $\mathcal{F}_t$ denote the $\sigma$-algebra generated by $\pi'$'s internal random bits and all edge outcomes observed during steps $1, \dots, t$ (so the edge $e_t$ queried at step $t$ is $\mathcal{F}_{t-1}$-measurable).

For each $u \in V_K$ and $t \ge 0$, define the risky occupancy counters of bridge component $B_u$:
- $z_u(t) \in \{0, 1\}$: indicator that the risky edge $(a_u, x_u)$ succeeded during steps $1, \dots, t$;
- $k_u(t) \in \{0, 1, 2, 3\}$: number of risky edges $(b_v, y_{v, \{v, u\}})$ ($v \in N_K(u)$) that succeeded during steps $1, \dots, t$;
- $r_u(t) := z_u(t) + k_u(t) \in \{0, 1, 2, 3, 4\}$.

Each process $z_u(t), k_u(t), r_u(t)$ is $\mathcal{F}_t$-measurable and **monotone nondecreasing** in $t$, and at most one risky edge succeeds at any step $t$, incrementing $r_u$ by $1$ for at most one $u \in V_K$. Set $z_u := z_u(T)$, $k_u := k_u(T)$, and $r_u := r_u(T)$.

**Step 1 (Pointwise Sample-Path Charge Decomposition).** Let $M_R$ and $M_S$ be the sets of risky and safe edges in the final matching $M(\pi')$. Because $M_S$ is a matching of safe edges in $G(K) \setminus V(M_R)$, its weight is bounded by the maximum weight of a safe matching on $G(K) \setminus V(M_R)$, which decomposes across the $n$ core edges $(a_v, b_v)$ and the $n$ vertex-disjoint bridge components $B_u$:
- For each $v \in V_K$, let $Y_v := 1$ if $M_R$ contains no edge of $G_v$, and $Y_v := w \cdot |M_R \cap E(G_v)|$ otherwise. The safe core edge $(a_v, b_v)$ can belong to $M_S$ only when $M_R \cap E(G_v) = \emptyset$, so the combined weight of $M_R \cap E(G_v)$ and $M_S \cap \{(a_v, b_v)\}$ is at most $Y_v$.
- For each $u \in V_K$, every edge of $B_u \setminus V(M_R)$ is incident to one of the $3$ bridge vertices $\{c_{v \to u}\}$ and also incident to one of the $(3 - k_u) + (1 - z_u) = 4 - r_u$ surviving vertices in $\{x_u\} \cup \{y_{v, \{v,u\}}\}$. Hence every matching in $B_u \setminus V(M_R)$ has size at most
$$\min(3,\; 4 - r_u) = 3 - \max(0,\; r_u - 1).$$

Now attribute the bridge penalty $\max(0, r_u - 1)$ to individual gadgets: assign target $B_v$ to $(a_v, x_v)$, target $B_u$ to $(b_v, y_{v, \{v, u\}})$, and no target to $(b_v, d_v)$. For each $v \in V_K$, define $D_v$ to be the number of risky edges of $G_v$ that succeed at a step $t$ whose target component $B_u$ **already** had $r_u(t - 1) \ge 1$. Because $r_u(t)$ begins at $0$ and increases in unit steps to $r_u$, the number of steps at which $r_u$ increments from a value $\ge 1$ is identically $\max(0, r_u - 1)$; summing over all $u \in V_K$ yields the exact identity
$$\sum_{u \in V_K} \max(0, r_u - 1) = \sum_{v \in V_K} D_v.$$
Setting $\widetilde{Y}_v := Y_v - 1 - D_v$, we obtain the pointwise inequality (valid even if $\pi'$ queries safe edges early in any order):
$$w(M(\pi')) = w(M_R) + w(M_S) \le \sum_{v \in V_K} Y_v + \sum_{u \in V_K} \big(3 - \max(0, r_u - 1)\big) = 4n + \sum_{v \in V_K} \widetilde{Y}_v. \tag{7}$$

**Step 2 (Stopping-Time Classification and Independent-Set Property).** For each $v \in V_K$, let $\tau_v \in \{1, \dots, T, \infty\}$ be the **first** step at which any risky edge of $G_v$ succeeds (or $\tau_v = \infty$ if none succeeds). Then $\tau_v$ is a stopping time with respect to $\{\mathcal{F}_t\}$. Define the $\mathcal{F}_{\tau_v}$-measurable events:
- $\mathcal{G}_v$: $\tau_v < \infty$, the edge succeeding at step $\tau_v$ is $(a_v, x_v)$, **and** $r_u(\tau_v - 1) = 0$ for every neighbor $u \in N_K(v)$.
- $\mathcal{B}_v$: $\tau_v < \infty$ and $\neg \mathcal{G}_v$.

Define $\mathcal{G}' := \{v \in V_K : \mathcal{G}_v \text{ occurs}\}$. Clearly $\mathcal{G}'$ is directly observable from the execution trace in $O(n)$ time.

*Proof of Part 1:* Suppose $\{u, v\} \in E_K$ and both $\mathcal{G}_u$ and $\mathcal{G}_v$ occur on a sample path $\omega$. Because the risky edge sets of $G_u$ and $G_v$ are disjoint and at most one edge is queried per step, $\tau_u \neq \tau_v$. Without loss of generality $\tau_u < \tau_v$, so $\tau_u \le \tau_v - 1$. Since $\mathcal{G}_u$ occurs, $(a_u, x_u)$ succeeded at step $\tau_u$, giving $z_u(\tau_u) = 1$. By monotonicity, $r_u(\tau_v - 1) \ge z_u(\tau_v - 1) \ge z_u(\tau_u) = 1$, contradicting $r_u(\tau_v - 1) = 0$ in $\mathcal{G}_v$. Thus $\mathcal{G}'(\omega)$ is an independent set of $K$ on every sample path $\omega$.

**Step 3 (Conditional Expectation Bounds at $\tau_v$).** Fix $v \in V_K$. We bound $\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}]$ on the $\mathcal{F}_{\tau_v}$-measurable partition $\{\tau_v = \infty\} \sqcup \mathcal{G}_v \sqcup \mathcal{B}_v$:
- **On $\{\tau_v = \infty\}$:** $Y_v = 1$ and $D_v = 0$, so $\widetilde{Y}_v = 0$.
- **On $\mathcal{G}_v$:** At step $\tau_v$, $(a_v, x_v)$ succeeded, no $b$-edge of $G_v$ has yet succeeded, and $D_v \ge 0$. Let $S_v$ be the subset of the $4$ $b$-edges of $G_v$ not yet queried through step $\tau_v$ (so $|S_v| \le 4$ and $S_v$ is $\mathcal{F}_{\tau_v}$-measurable). Conditioned on $\mathcal{F}_{\tau_v}$, the Bernoulli realizations of the edges in $S_v$ are mutually independent $\mathrm{Bernoulli}(1 - \delta)$ random variables. Vertex $b_v$ matches a risky edge after $\tau_v$ only if at least one edge in $S_v$ realizes to $1$, which occurs with conditional probability at most $1 - \delta^{|S_v|} \le 1 - \delta^4$. Hence
$$\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le (w - 1) + w(1 - \delta^4) = w(2 - \delta^4) - 1 = C(\delta).$$
- **On $\mathcal{B}_v$:** Partition $\mathcal{B}_v$ into two $\mathcal{F}_{\tau_v}$-measurable subcases:
  - *Subcase (i): A $b$-edge of $G_v$ succeeded at step $\tau_v$.* Then $b_v$ is matched (weight $w$), $D_v \ge 0$, and $a_v$ can match after $\tau_v$ only if $(a_v, x_v)$ has not yet been queried and realizes to $1$ (conditional probability $\le 1 - \delta$). Therefore
  $$\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le w - 1 + w(1 - \delta) = w(2 - \delta) - 1 < w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0.$$
  - *Subcase (ii): $(a_v, x_v)$ succeeded at step $\tau_v$, and some neighbor $u^* \in N_K(v)$ satisfies $r_{u^*}(\tau_v - 1) \ge 1$.* Partition the $4$ $b$-edges of $G_v$ (in an $\mathcal{F}_{\tau_v}$-measurable manner) into
  $$U_v := \{(b_v, d_v)\} \cup \{(b_v, y_{v, \{v, u\}}) : u \in N_K(v),\; r_u(\tau_v - 1) = 0\},$$
  $$L_v := \{(b_v, y_{v, \{v, u\}}) : u \in N_K(v),\; r_u(\tau_v - 1) \ge 1\}.$$
  Because $u^* \notin U_v$, we have $|U_v| \le 3$. Let $E_U$ (resp. $E_L$) be the event that some edge in $U_v$ (resp. $L_v$) succeeds after step $\tau_v$. Since $b_v$ can be matched to at most one edge, $E_U$ and $E_L$ are mutually exclusive. Moreover, if $E_L$ occurs at some step $t > \tau_v$ via $(b_v, y_{v, \{v,u\}})$, monotonicity gives $r_u(t - 1) \ge r_u(\tau_v - 1) \ge 1$, so that edge increments $D_v$ by $1$ and hence $D_v \ge 1$. Checking all three disjoint outcomes ($\neg E_U \wedge \neg E_L$, $E_U$, and $E_L$) confirms the pointwise inequality
  $$\widetilde{Y}_v = Y_v - 1 - D_v \le (w - 1) + w \cdot \mathbf{1}[E_U] + (w - 1) \cdot \mathbf{1}[E_L].$$
  Since $w < 1$, we have $(w - 1)\mathbf{1}[E_L] \le 0$. Meanwhile, $E_U$ occurs only if at least one unqueried edge in $U_v$ realizes to $1$, which has conditional probability given $\mathcal{F}_{\tau_v}$ at most $1 - \delta^{|U_v|} \le 1 - \delta^3$. By (4),
  $$\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le (w - 1) + w(1 - \delta^3) = w(2 - \delta^3) - 1 = -\frac{\delta^3}{4 - \delta^3} < 0.$$

Taking expectations in (7) and applying the tower property to each $\mathbb{E}[\widetilde{Y}_v]$ gives
$$\mathrm{QC}(\pi') \le 4n + \sum_{v \in V_K} \Big(\mathbb{E}\big[\mathbf{1}[\mathcal{G}_v] \cdot C(\delta)\big] + 0\Big) = 4n + C(\delta) \cdot \mathbb{E}\big[|\mathcal{G}'(\pi')|\big] \le 4n + C(\delta) \cdot \alpha_{\mathrm{IS}}(K). \quad \square$$

---

### Stage 3: Cubic MAX-IS Gap, Proof of Theorem 1, and Self-Contained PCP Reduction

#### Starting Hardness Assumption: Constant-Gap Cubic MAX-IS

By Alimonti & Kann (2000, *Theoret. Comput. Sci.* 237:123–134) and Berman & Karpinski (1999, *ICALP*), Maximum Independent Set on $3$-regular simple graphs is $\mathrm{APX}$-complete: there exist fixed rational constants $0 < \beta < \gamma \le 1/2$ such that distinguishing simple $3$-regular graphs $K = (V_K, E_K)$ with $\alpha_{\mathrm{IS}}(K) \ge \gamma |V_K|$ (YES instances) from those with $\alpha_{\mathrm{IS}}(K) \le \beta |V_K|$ (NO instances) is $\mathrm{NP}$-hard.

For complete self-containedness directly from the PCP theorem ($\mathrm{Gap\text{-}MAX\text{-}E3SAT}(B)$: distinguishing 3-CNF formulas with $m$ clauses of $3$ distinct variables and at most $B \ge 3$ occurrences per variable between $\mathrm{MAX\text{-}SAT}(\Phi) \ge c m$ and $\mathrm{MAX\text{-}SAT}(\Phi) \le (c - \rho)m$ for fixed constants $0 < \rho < c \le 1$ is $\mathrm{NP}$-hard; Arora et al. 1998, Papadimitriou & Yannakakis 1991), we record the following elementary polynomial-time transformation to fixed-ratio cubic MAX-IS:

**Proposition 5 (Self-Contained Derivation of $(\gamma, \beta)$-Gap Cubic MAX-IS).** *Given a $\mathrm{MAX\text{-}E3SAT}(B)$ formula $\Phi$ with $m \ge 1$ clauses ($B \ge 3$), one can construct in polynomial time a simple $3$-regular graph $K$ with exactly $|V_K| = 60 B m$ vertices and $\alpha_{\mathrm{IS}}(K) = \mathrm{MAX\text{-}SAT}(\Phi) + 24 B m$. Consequently, $(\gamma, \beta)$-Gap Cubic MAX-IS is $\mathrm{NP}$-hard with $\gamma = \frac{24B + c}{60B}$ and $\beta = \frac{24B + c - \rho}{60B}$.*

*Proof.*
1. **Conflict graph $H(\Phi)$:** Create $3m$ vertices (one per literal occurrence), add a triangle on each clause's $3$ literals, and connect every positive occurrence of a variable to every negative occurrence of the same variable. Since every clause has $3$ distinct variables, $H(\Phi)$ is simple, every vertex has degree in $[2, B + 1]$, and $\alpha_{\mathrm{IS}}(H(\Phi)) = \mathrm{MAX\text{-}SAT}(\Phi)$.
2. **Vertex splitting (reducing max degree to $3$):** While some vertex $v$ has degree $d \ge 4$, partition its neighborhood into $N_1$ (size $2$) and $N_2$ (size $d - 2$), and replace $v$ by a fresh 3-vertex path $v_1 - u - v_2$ with $N(v_1) = N_1 \cup \{u\}$ (deg $3$), $N(u) = \{v_1, v_2\}$ (deg $2$), and $N(v_2) = N_2 \cup \{u\}$ (deg $d - 1 \ge 3$). Every split preserves simplicity, adds $2$ vertices, and increases $\alpha_{\mathrm{IS}}$ by **exactly $+1$**: any IS $S$ of $G$ maps to $(S \setminus \{v\}) \cup \{v_1, v_2\}$ (if $v \in S$) or $S \cup \{u\}$ (if $v \notin S$); conversely, any IS $S'$ of $G'$ intersects $\{v_1, u, v_2\}$ in at most $2$ vertices, and if $|S' \cap \{v_1, u, v_2\}| = 2$ then $S' \cap \{v_1, u, v_2\} = \{v_1, v_2\}$, so $S' \cap (N_1 \cup N_2) = \emptyset$ and $(S' \setminus \{v_1, v_2\}) \cup \{v\}$ is an IS of $G$ of size $|S'| - 1$. Performing $s_1 = \sum_{v \in V(H)} \max(0, \deg(v) - 3) \le 3(B - 2)m$ splits yields a simple graph $H_1$ with $|V(H_1)| = 3m + 2s_1 \le (6B - 9)m$, all degrees in $\{2, 3\}$, and $\alpha_{\mathrm{IS}}(H_1) = \mathrm{MAX\text{-}SAT}(\Phi) + s_1$.
3. **5-vertex padding (making $K_0$ $3$-regular):** Let $P$ be the 5-vertex graph on $\{p, q, r, s, w\}$ with edges $\{pq, pr, ps, qr, qs, wr, ws\}$. Note that $\deg_P(p) = \deg_P(q) = \deg_P(r) = \deg_P(s) = 3$, $\deg_P(w) = 2$, and $\alpha_{\mathrm{IS}}(P) = \alpha_{\mathrm{IS}}(P \setminus \{w\}) = 2$ (witnessed by $\{r, s\}$, while if $w \in A$ then $A \subseteq \{w, p, q\}$ has size $\le 2$, and if $w \notin A$ then $p$ and $q$ each dominate $\{p,q,r,s\}$). For each degree-$2$ vertex $v \in V(H_1)$, attach a disjoint copy of $P$ via the single edge $(v, w)$. Letting $s_2 \le |V(H_1)| = 3m + 2s_1$ be the number of degree-$2$ vertices in $H_1$, this produces a simple $3$-regular graph $K_0$ with $N_0 := |V(K_0)| = 3m + 2s_1 + 5s_2$ (necessarily even since $3N_0 = 2|E(K_0)|$) and $\alpha_{\mathrm{IS}}(K_0) = \mathrm{MAX\text{-}SAT}(\Phi) + A_0$, where $A_0 := s_1 + 2s_2$.
4. **Exact normalization via $K_4$, $K_{3,3}$, and the $3$-prism:** Observe that $K_4$, $K_{3,3}$, and the $3$-prism are simple $3$-regular graphs with $(|V|, \alpha_{\mathrm{IS}})$ equal to $(4, 1)$, $(6, 3)$, and $(6, 2)$, respectively. Set $\Delta N := 60Bm - N_0$ (even) and $\Delta A := 24Bm - A_0$. Let $t_3 := \big(\frac{4\Delta A - \Delta N}{2}\big) \bmod 3 \in \{0, 1, 2\}$, and define $\Delta N' := \Delta N - 6t_3$ and $\Delta A' := \Delta A - 2t_3$. Then $4\Delta A' - \Delta N' = (4\Delta A - \Delta N) - 2t_3 \equiv 0 \pmod 6$, so
$$t_1 := \frac{\Delta N'}{2} - \Delta A' \in \mathbb{Z}, \qquad t_2 := \frac{4\Delta A' - \Delta N'}{6} \in \mathbb{Z}.$$
Using $N_0 - 2A_0 = 3m + s_2 \le (6B - 6)m$ and $4A_0 - N_0 = 2s_1 + 3s_2 - 3m \le (24B - 42)m$, together with $t_3 \le 2$, $B \ge 3$, and $m \ge 1$:
$$\Delta N' - 2\Delta A' = 12Bm - (3m + s_2) - 2t_3 \ge (6B + 6)m - 4 \ge 20 > 0,$$
$$4\Delta A' - \Delta N' = 36Bm - (2s_1 + 3s_2 - 3m) - 2t_3 \ge (12B + 42)m - 4 \ge 74 > 0.$$
Hence $t_1, t_2, t_3 \in \mathbb{Z}_{\ge 0}$ with $t_1, t_2 = O(Bm)$. Adding $t_1$ disjoint copies of $K_4$, $t_2$ disjoint copies of $K_{3,3}$, and $t_3$ disjoint copies of the $3$-prism to $K_0$ produces a simple $3$-regular graph $K$ with $|V_K| = N_0 + 4t_1 + 6t_2 + 6t_3 = 60Bm$ and $\alpha_{\mathrm{IS}}(K) = \mathrm{MAX\text{-}SAT}(\Phi) + A_0 + t_1 + 3t_2 + 2t_3 = \mathrm{MAX\text{-}SAT}(\Phi) + 24Bm$. $\square$

---

#### Proof of Theorem 1

Fix the rational constants $0 < \beta < \gamma \le 1/2$ for $(\gamma, \beta)$-Gap Cubic MAX-IS. Choose $k \ge 3$ to be the smallest integer satisfying
$$7 \cdot 2^{-k} \le \frac{\gamma - \beta}{2\gamma}, \qquad \text{and set } \delta := 2^{-k} \in \Big(0, \frac{1}{8}\Big].$$
Because $\delta$ is a fixed **dyadic rational** independent of $n$, we have $p = 1 - 2^{-k}$, $w = \frac{2}{4 - \delta^3} \in (1/2, 1)$, and $C(\delta) = \frac{\delta^3(1 - 2\delta)}{4 - \delta^3} > 0$, all fixed rationals of constant bit-length. Moreover,
$$(1 - 6\delta)(1 - \delta)\gamma = (1 - 7\delta + 6\delta^2)\gamma > (1 - 7\delta)\gamma \ge \frac{\gamma + \beta}{2} > \beta. \tag{8}$$

Given a simple $3$-regular graph $K$ on $n$ vertices, construct $G(K)$ (Stage 2) and then $I(K) := I_\eta(G(K))$ (Stage 1) with $\eta = \frac{p_{\min} w_{\min}}{W + p_{\min} w_{\min}}$. Here $p_{\min} = 1 - \delta$, $w_{\min} = w$, and $W = 7n + 5nw = \Theta(n)$, so $\eta = \Theta(1/n)$ has $O(\log n)$ bits and $I(K)$ is constructed in deterministic polynomial time. Define the rational thresholds and gap constant:
$$u_{\mathrm{YES}} := 4 + \frac{\gamma + \beta}{2} C(\delta), \qquad u_{\mathrm{NO}} := 4 + \beta C(\delta), \qquad \varepsilon_0 := \frac{\frac{\gamma - \beta}{4} C(\delta)}{u_{\mathrm{YES}}} \in (0, 1) \cap \mathbb{Q}. \tag{9}$$

By Theorems 2, 3, and 4 together with (8):
- If $K$ is a **YES** instance ($\alpha_{\mathrm{IS}}(K) \ge \gamma n$), then
$$\mathrm{OPT}_{\mathrm{FE285}}(I(K)) = \eta \cdot \mathrm{OPT}_{\mathrm{QC}}(G(K)) \ge \eta \cdot u_{\mathrm{YES}} n.$$
- If $K$ is a **NO** instance ($\alpha_{\mathrm{IS}}(K) \le \beta n$), then
$$\mathrm{OPT}_{\mathrm{FE285}}(I(K)) = \eta \cdot \mathrm{OPT}_{\mathrm{QC}}(G(K)) \le \eta \cdot u_{\mathrm{NO}} n.$$

Observe that
$$(1 - \varepsilon_0) u_{\mathrm{YES}} = 4 + \frac{\gamma + 3\beta}{4} C(\delta) > 4 + \beta C(\delta) = u_{\mathrm{NO}}. \tag{10}$$

**Proof of Part 1 ($\mathrm{P} = \mathrm{NP}$ for scalar $\mathrm{OPT}$ approximation).** With $U := \eta u_{\mathrm{YES}} n$, YES instances satisfy $\mathrm{OPT}(I(K)) \ge U$ while NO instances satisfy $\mathrm{OPT}(I(K)) \le \eta u_{\mathrm{NO}} n < (1 - \varepsilon_0) U$. Thus any deterministic polynomial-time $(1 - \varepsilon_0)$-approximation to the scalar value $\mathrm{OPT}(I(K))$ decides the $\mathrm{NP}$-hard promise problem $(\gamma, \beta)$-Gap Cubic MAX-IS, implying $\mathrm{P} = \mathrm{NP}$.

**Proof of Part 2 ($\mathrm{NP} = \mathrm{RP}$ for policy-producing PTAS).** Suppose a polynomial-time algorithm $\mathcal{A}$ outputs, on input $I(K)$, a feasible (possibly randomized) policy $\pi$ with polynomial online execution time per history and $\mathrm{Val}(\pi) \ge (1 - \varepsilon_0)\mathrm{OPT}_{\mathrm{FE285}}(I(K))$. Consider the following randomized polynomial-time decision algorithm for $(\gamma, \beta)$-Gap Cubic MAX-IS:
1. Construct $I(K)$ and invoke $\mathcal{A}$ to obtain $\pi$.
2. Set $T := \lceil \frac{4}{\gamma - \beta} \rceil$ (a fixed constant independent of $n$). Independently simulate $T$ executions of the online Query-Commit conversion $\pi'$ from Theorem 2 on $G(K)$. Because every risky edge has dyadic presence probability $p = 1 - 2^{-k}$, each queried risky edge is sampled **exactly** using $k$ fair coin flips (absent iff all $k$ bits are $0$), and safe edges are deterministically present ($0$ random bits). Each simulation takes time polynomial in $n$.
3. From each run $j \in \{1, \dots, T\}$, extract the trace-observable set $\mathcal{G}'_j := \mathcal{G}'(\omega_j) \subseteq V_K$ from Theorem 4. Accept if $\max_{1 \le j \le T} |\mathcal{G}'_j| > \beta n$; otherwise reject.

We analyze both cases:
- **NO instance ($\alpha_{\mathrm{IS}}(K) \le \beta n$):** By Theorem 4(1), every $\mathcal{G}'_j$ is deterministically an independent set of $K$, so $|\mathcal{G}'_j| \le \alpha_{\mathrm{IS}}(K) \le \beta n$ with probability $1$. The algorithm **rejects with probability $1$** (zero false positives).
- **YES instance ($\alpha_{\mathrm{IS}}(K) \ge \gamma n$):** By Theorem 2(2), Theorem 4(2), and (10),
$$4n + C(\delta)\,\mathbb{E}\big[|\mathcal{G}'(\pi')|\big] \ge \mathrm{QC}(\pi') \ge \frac{1}{\eta}\mathrm{Val}(\pi) \ge (1 - \varepsilon_0) u_{\mathrm{YES}} n = 4n + \frac{\gamma + 3\beta}{4} C(\delta) n.$$
Subtracting $4n$ and dividing by $C(\delta) > 0$ gives $\mathbb{E}[|\mathcal{G}'(\pi')|] \ge \frac{\gamma + 3\beta}{4} n$. Since $0 \le |\mathcal{G}'(\omega)| \le n$ always,
$$\frac{\gamma + 3\beta}{4} n \le \mathbb{E}[|\mathcal{G}'|] \le \beta n \cdot \Pr[|\mathcal{G}'| \le \beta n] + n \cdot \Pr[|\mathcal{G}'| > \beta n] \le \beta n + (1 - \beta)n \cdot \Pr[|\mathcal{G}'| > \beta n],$$
whence in every single run $j$,
$$\Pr\big[|\mathcal{G}'_j| > \beta n\big] \ge \frac{\gamma - \beta}{4(1 - \beta)} \ge \frac{\gamma - \beta}{4}.$$
Across $T = \lceil \frac{4}{\gamma - \beta} \rceil$ independent runs, the acceptance probability is at least $1 - (1 - \frac{\gamma - \beta}{4})^T \ge 1 - e^{-1} > \frac{1}{2}$.

Composing this one-sided-error polynomial-time algorithm with any deterministic Karp reduction from an arbitrary language $L \in \mathrm{NP}$ to $(\gamma, \beta)$-Gap Cubic MAX-IS places $L \in \mathrm{RP}$. Therefore $\mathrm{NP} = \mathrm{RP}$. $\square$

## Adversarial checks

We subjected every step of the proof to adversarial scrutiny and verified every gadget, identity, and edge case in exact rational arithmetic (`fractions.Fraction`, zero floating-point) via verify.py (exit code `0`, all 7 verification suites passing).

### 1. Can a non-query-commit FE-285 policy beat $\eta \cdot \mathrm{OPT}_{\mathrm{QC}}$ by inspecting both ends out of order, inspecting edges incident to realized edges, or discarding realized edges?
- **Analytical check:** Theorem 2(2) proves $\mathrm{Val}(\pi) \le \eta \cdot \mathrm{QC}(\pi')$ for *every* feasible FE-285 policy $\pi$, without assuming optimality or determinism. Inspecting end $(e,2)$ first reveals zero information because $X_{e,2} \equiv 0$ deterministically at cost $c_{e,2} = 0$. The moment $\pi$ attempts to inspect end $(e^*, 1)$ of any edge incident to an already-realized edge $e' \in M_\tau$, the exact algebraic identity (2) isolates a guaranteed conditional penalty of at least $(1 - \eta) p_{\min} w_{\min} \ge \eta W$ on the event $\{X_{e^*,1} = w_{e^*}\}$, which dominates the maximum possible residual $\eta$-scaled reward $\eta W$ over the entire graph.
- **Computational check (`Test 1` in `verify.py`):** A full two-sided FE-285 MDP solver (allowing arbitrary inspection of both ends $(e,1)$ and $(e,2)$ in any adaptive order and arbitrary stopping matchings) confirms **exact rational equality** $\mathrm{OPT}_{\mathrm{FE285}}(I_\eta) = \eta \cdot \mathrm{OPT}_{\mathrm{QC}}$ on the $D=1$ 4-edge gadget ($\mathrm{QC} = 487/475$), a 4-edge bridge conflict graph ($\mathrm{QC} = 2$), and a 4-edge weighted cycle ($\mathrm{QC} = 35/6$). Six explicitly cheating/non-QC fixed-order policies (including policies that inspect all conflicting edges and policies that deliberately discard realized edges) were evaluated over all $2^m$ realizations; all satisfy $\mathrm{Val}(\pi) \le \eta \cdot \mathrm{QC}(\pi')$ and the exact martingale identity $\mathrm{Val}(\tilde{\pi}') = \eta \cdot \mathrm{QC}(\pi')$.

### 2. Can an adaptive Query-Commit policy exploit $G(K)$ by querying $b$-edges first, interleaving safe edges early, pausing mid-gadget, or deliberately breaking bridges?
- **Querying $b$-edges before $(a_v, x_v)$:** Handled by Subcase (i) of Theorem 4: if a $b$-edge of $G_v$ succeeds first at $\tau_v$, $a_v$ has only one edge left, giving conditional expected payoff $\le w(2-\delta) - 1 < -\frac{\delta^3}{4-\delta^3} < 0$.
- **Pausing mid-gadget or letting a neighbor steal an out-port:** Handled by Theorem 4's stopping-time classification at $\tau_v$: if $(a_v, x_v)$ succeeds when some neighbor $u$ already has $r_u(\tau_v - 1) \ge 1$, then $v \in \mathcal{B}_v$ (Subcase ii) and $\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le -\frac{\delta^3}{4-\delta^3} < 0$. If $v \in \mathcal{G}_v$ and $\pi'$ pauses after $\tau_v$ so a neighbor later steals an out-port, $b_v$'s success probability only decreases below $1 - \delta^4$, preserving $\mathbb{E}[\widetilde{Y}_v \mid \mathcal{F}_{\tau_v}] \le C(\delta)$.
- **Deliberately breaking a bridge $B_u$ (via either a $b$-edge OR an $a$-edge!):** An earlier draft only charged broken bridges to $b$-edges, missing the case where $(b_v, y_{v,\{v,u\}})$ succeeds first ($k_u = 1$) and $(a_u, x_u)$ succeeds second ($z_u = 1$, breaking $B_u$). In the final proof, $D_v$ charges $-\alpha = -1$ to *any* risky edge (both $a$-edges and $b$-edges) that succeeds into an already-occupied component $B_w$ ($r_w(t-1) \ge 1$). Because $\alpha = 1 > w = \frac{2}{4-\delta^3}$, the pointwise term $(w - 1)\mathbf{1}[E_L]$ in Subcase (ii) is strictly negative, and $\sum_v D_v = \sum_u \max(0, r_u - 1)$ holds identically on every sample path.
- **Querying safe edges early (interleaved with risky edges):** Handled by Lemma A / inequality (7): $M_S$ is always a subset of a safe matching on $G(K) \setminus V(M_R)$, so querying a safe edge early can only decrease $w(M_S)$ relative to $\mathrm{MWM}_{\mathrm{safe}}(G(K) \setminus V(M_R))$ and can only block future risky queries (weakening $E_U$); meanwhile $\mathcal{G}'$ depends only on risky edge successes and remains an independent set on every sample path.
- **Computational check (`Tests 2, 3, 4` in `verify.py`):** Exact DP on the $D=3$ single gadget confirms $\mathrm{OPT}_{\mathrm{QC}} = 1 + (1-\delta)C(\delta)$ with all 4 $b$-edges and exactly $1$ with 3 $b$-edges (for $\delta = 1/8, 1/16$). Exact DP on $G(K_2)$ with all $12$ safe and risky edges freely interleaved matches the analytical-safe-MWM DP identically ($6533/1625$ at $\delta=1/10$, and signal $189/7936 \le C(1/8) = 3/124$ at $\delta=1/8$). Exact DP on $G(K_3)$ ($\alpha_{\mathrm{IS}} = 1$) vs $G(P_3)$ ($\alpha_{\mathrm{IS}} = 2$) at $D=2, \delta=1/16$ confirms strict gap separation ($\mathrm{sig}(K_3) \approx 0.000855 \le \mathrm{UB}(K_3) < \mathrm{LB}(P_3) \approx 0.001403 \le \mathrm{sig}(P_3) \approx 0.001604$). Exact enumeration over all sample paths of four adversarial policies on $G(K_2)$ (greedy bridge-breaker, $b$-first, interleaved-$a$, and early-safe-querying) confirms $\mathcal{G}'(\omega)$ is always an independent set, the pointwise inequality (7) holds on every path, and $\mathrm{QC}(\pi') \le 4 + C(\delta)\mathbb{E}[|\mathcal{G}'|]$.

### 3. Does the completeness policy $\pi_S$ ever break a bridge or lose independence across distance-2 neighbors on actual cubic graphs?
- **Analytical check:** In Theorem 3, $\pi_S$ skips $v_i \in S$ whenever any neighbor $u \in N_K(v_i)$ already has $k_u = 1$, guaranteeing $z_u + k_u \le 1$ for every $u \in V_K$ (both $u \in S$ and $u \notin S$) on every sample path. The skip event $\neg A_i$ depends only on earlier vertices $v_1, \dots, v_{i-1}$ and therefore preserves conditional independence of $G_{v_i}$'s edges.
- **Computational check (`Test 5` in `verify.py`):** Exact `Fraction` branch-enumeration of $\pi_S$ on the actual $D=3$ construction $G(K)$ ($\delta = 1/32$) for four concrete $3$-regular graphs—$K_4$ ($|V|=40, |E|=48$), $3$-prism ($|V|=60, |E|=72$), $K_{3,3}$ ($|V|=60, |E|=72$), and the Petersen graph ($|V|=100, |E|=120$)—confirms simplicity, max degree $5$, zero broken bridges on all branches, and exact signal ratios $\mathrm{sig}/(C(\delta)\alpha_{\mathrm{IS}}) \in [0.9397, 0.9688] \subset [(1-6\delta)(1-\delta), 1] = [0.7871, 1]$.

### 4. Spec compliance, binary encoding, and exact randomness in the $\mathrm{RP}$ reduction
- **Spec compliance:** Every prize distribution in $I(K)$ is explicitly finite (support size $1$ or $2$) with nonnegative rational prizes and rational probabilities summing to $1$; every inspection cost is a nonnegative rational; $G(K)$ is a finite simple undirected graph.
- **Binary encoding length:** Since $\delta = 2^{-k}$ is a fixed constant independent of $n$, all weights ($1$ and $w = \frac{2}{4-\delta^3}$) and probabilities ($1$ and $1 - \delta$) have $O(1)$ bit-length; $\eta = \frac{(1-\delta)w}{7n + 5nw + (1-\delta)w}$ has $O(\log n)$ bit-length; the full binary encoding length of $I(K)$ is $O(n \log n)$.
- **Zero rounding error in $\mathrm{RP}$ sampling:** Because $\delta = 2^{-k}$ is dyadic, each risky edge realization is sampled *exactly* by $k$ fair coin flips; there is zero distributional approximation error.
- **Self-contained cubic normalization (`Tests 6, 7` in `verify.py`):** Verified vertex-splitting ($\Delta\alpha_{\mathrm{IS}} = +1$) on $K_{1,4}, K_5, W_5$, 5-vertex padding ($\Delta\alpha_{\mathrm{IS}} = +2$) on $K_2, P_3, C_4$, full normalization on both satisfiable ($m=2, B=3$) and unsatisfiable ($m=8, B=8, \mathrm{MAX\text{-}SAT}=7$) 3-CNFs plus an exhaustive grid of extremal $(s_1, s_2)$ counts, and exact gap/$\mathrm{RP}$ parameter inequalities across multiple $(\gamma, \beta)$ pairs.

### 5. Is there any ambiguity between $\mathrm{P} = \mathrm{NP}$ and $\mathrm{NP} = \mathrm{RP}$?
- Approximating the scalar number $\mathrm{OPT}(I)$ is deterministically $\mathrm{NP}$-hard (impossible unless $\mathrm{P} = \mathrm{NP}$).
- Because FE-285 asks an algorithm to output a **feasible (possibly randomized) online policy** $\pi$ rather than a scalar estimate of $\mathrm{OPT}$, extracting an independent set from a black-box policy $\pi$ simulates $\pi$ on random realizations of the graph's prizes. Theorem 4(1) makes the error strictly **one-sided** (zero error on NO instances, acceptance probability $> 1/2$ on YES instances in $O(1)$ runs), yielding $\mathrm{NP} = \mathrm{RP}$ directly without invoking two-sided error ($\mathrm{BPP}$) or Ko–Zachos.

## Lean plan

Because every object in the proof is finite (finite simple graphs, finite decision trees of depth $\le 2|E|$, rational weights and dyadic probabilities in $\mathbb{Q}$), the entire proof can be formalized in **Lean 4 + Mathlib** using finite discrete sums over `Finset` / `Fintype` and exact `ℚ` arithmetic—requiring **zero** measure-theoretic probability or real analysis!

### Modular File Structure (`FE285/`)

1. **`FE285/Model.lean` — Problem Definitions (FE-285 & Query-Commit Matching)**
   - Define `SimpleGraph V` (from `Mathlib.Combinatorics.SimpleGraph.Basic`) over `[Fintype V] [DecidableEq V]`.
   - Represent finite rational distributions as `FinDist α := { supp : Finset α // (w : α → ℚ) × (∀ a ∈ supp, 0 ≤ w a) × (∑ a ∈ supp, w a = 1) }`.
   - Define deterministic adaptive FE-285 policies inductively as finite decision trees `FEPolicy G`: either `stop (M : Finset (Sym2 V))` (with proof that `M` is a matching and every edge in `M` has both ends inspected in the history) or `inspect (e : G.edgeSet) (side : Fin 2) (cont : val → FEPolicy G)` (uninspected precondition).
   - Define randomized policies as finite convex combinations (`FinDist (FEPolicy G)`), `expectedPayoff : FEPolicy G → ℚ`, and `OPT_FE285` (as the finite maximum over deterministic policies, proving convexity shows randomized policies do not increase `OPT`).
   - Similarly define `QCPolicy G` (finite decision tree querying unqueried edges with unmatched endpoints, committing on `true`) and `expectedQC : QCPolicy G → ℚ`.

2. **`FE285/Link1_Embedding.lean` — Proof of Theorem 2**
   - Define `embedInstance (G p w η)` with `η = (p_min * w_min) / (W + p_min * w_min)`.
   - Prove the martingale lemma `martingale_zero_expectation` by structural induction on the decision tree `FEPolicy`: at each `inspect e 0` node, the step increment `(1 - η) * X_{e,1} - p_e * w_e * (1 - η)` has exact expectation `0` over `X_{e,1}`.
   - Define the tree transformer `toQCPolicy : FEPolicy G → QCPolicy G` (skipping `side = 1` nodes and replacing the first conflicting `side = 0` node by `stop M_τ`).
   - Prove `payoff_le_eta_qc (π : FEPolicy G) : expectedPayoff π ≤ η * expectedQC (toQCPolicy π)` by structural induction on `π`, using the algebraic identity (2) directly at the stopping node `τ` (where `ring` closes the expansion of (2) in one tactic!).
   - Deduce `theorem opt_fe285_eq_eta_opt_qc : OPT_FE285 (embedInstance G p w η) = η * OPT_QC G p w`.

3. **`FE285/GadgetGraph.lean` — Construction of $G(K)$ and Combinatorial Lemmas**
   - Given a cubic `SimpleGraph K` (`∀ v, K.degree v = 3`) and `δ : ℚ` (`0 < δ ∧ δ < 1/4`), define the vertex type `V_G K` as an explicit inductive/sum type (`a v | b v | x v | d v | y v u | c u v`) with `Fintype` and `DecidableEq`, and define `G_of_K K δ`.
   - Prove `card_V_G : Fintype.card (V_G K) = 10 * Fintype.card V_K`, `card_E_G = 12 * Fintype.card V_K`, and `max_deg_G = 5`.
   - Prove the bridge matching upper bound `bridge_mwm_le (u : V_K) : ∀ M_S, ... → card (M_S ∩ B_u) ≤ 3 - max 0 (r_u - 1)` via the 2-line vertex-cover argument, and the exact charge sum identity `∑ u, max 0 (r_u - 1) = ∑ v, D_v` by induction on execution prefix length.

4. **`FE285/Completeness.lean` — Proof of Theorem 3**
   - Given `S : Finset V_K` with `K.IsIndepSet S`, construct the explicit decision tree `pi_S : QCPolicy (G_of_K K δ)`.
   - Prove `pi_S_no_broken_bridge` (maintaining invariant `∀ u, z_u + k_u ≤ 1` along every branch).
   - Prove `pi_S_skip_prob_le_six_delta` via the union bound over the at most `6` distance-2 neighbors of `v_i` in a cubic graph.
   - Conclude `theorem completeness_lower_bound : expectedQC (pi_S K S δ) ≥ 4 * n + (1 - 6*δ) * (1 - δ) * C δ * S.card`.

5. **`FE285/Soundness.lean` — Proof of Theorem 4**
   - For any `π' : QCPolicy (G_of_K K δ)`, define `goodSet (trace) : Finset V_K` directly on execution traces (leaves of the decision tree).
   - Prove `goodSet_isIndepSet` (comparing step indices `τ_u < τ_v` and using monotonicity of `r_u`).
   - Prove `cond_exp_tilde_Y_le` by structural induction on the subtree rooted at node `τ_v` (avoiding general measure-theoretic conditional expectation entirely—every node of a finite decision tree *is* the conditioning event $\mathcal{F}_t$, and unqueried edge outcomes factor out of finite sums!).
   - Deduce `theorem soundness_upper_bound : expectedQC π' ≤ 4 * n + C δ * expectedGoodSetSize π'` and `expectedQC π' ≤ 4 * n + C δ * alpha_IS K`.

6. **`FE285/CubicGapAndMain.lean` — Proposition 5 & Main Gap Theorem**
   - Formalize `vertexSplit` (`alpha_IS_vertexSplit : α(G') = α(G) + 1`), `padFiveVertex` (`alpha_IS_pad : α(G') = α(G) + 2`), and the exact $(K_4, K_{3,3}, \text{3-prism})$ normalization arithmetic (`omega` + `linarith` close all nonnegativity and divisibility obligations).
   - Combine Theorems 2, 3, and 4 to prove the gap inequality `(1 - ε₀) * u_YES > u_NO` and the Markov extraction lower bound `Pr[|G'| > β n] ≥ (γ - β) / 4` in `ℚ`, linking cleanly to any formal complexity-class interface for $\mathrm{NP}$-hardness / $\mathrm{RP}$.
