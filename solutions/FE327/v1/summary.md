# FE327 · Technical summary

**Problem.** Fix a constant integer $k \ge 3$. Given a finite state space $\Omega = \{1, \dots, n\}$, receiver action set $A = \{1, \dots, k\}$, explicit rational full-support prior $\mu \in \Delta(\Omega) \cap \mathbb{Q}_{>0}^n$, and binary-encoded rational utilities $u_S, u_R : \Omega \times A \to \mathbb{Q}$, let $V^*_{\mathrm{CT}}$ be the supremum expected sender payoff over all finite-message cheap-talk equilibria $(M, \sigma, \rho, \beta)$ obeying Bayes' rule, receiver optimality, and sender incentive compatibility. For fixed constant $k \ge 3$ (in particular $k = 3$), is computing $V^*_{\mathrm{CT}}$ (equivalently, deciding $V^*_{\mathrm{CT}} \ge \tau$) solvable in deterministic polynomial time, or $\mathrm{NP}$-hard already for some fixed $k \ge 3$?

## Exact theorems

We prove a **complete dichotomy** resolving the constant-action open question of Babichenko, Talgam-Cohen, Xu, and Zabarnyi (*Algorithmic Cheap Talk*, ACM EC 2024, `arXiv:2311.09011`): a sharp phase transition occurs right between $k = 3$ and $k = 4$, simultaneously in computational complexity ($\mathrm{P}$ vs. $\mathrm{NP}$-hard) and optimal message complexity ($\le 3$ vs. $\Omega(n)$).

| Receiver actions $k = \|A\|$ | Optimal message complexity $\|M\|$ | Complexity of computing $V^*_{\mathrm{CT}}$ | Reference |
| :---: | :---: | :---: | :--- |
| $k = 1, 2$ | $\le k$ | $\mathrm{P}$ (linear time) | Folklore; Babichenko et al. (EC 2024) |
| **$k = 3$** | **$\le 3$ (tight)** | **$\mathrm{P}$ ($O(n^3)$ decoupled LPs)** | **Theorems 1–2** |
| **$k \ge 4$** | **$\ge (n+1)/2$** | **$\mathrm{NP}$-hard (uniform prior, integer payoffs)** | **Theorem 3, Prop. 4, Cor. 5** |

Unconditionally formalized in Lean 4:
1. **3-message optimality & tightness for $k = 3$ (`FE327.three_message_reduction_k3`, `FE327.tightness_k3_four_states`):** Every finite-message equilibrium of a $3$-action game reduces to a $3$-message equilibrium with at least as large sender payoff (with exact attainment by compactness), and $3$ messages are strictly tight on a $4$-state uniform-prior integer-payoff game ($V^*_{\mathrm{babble}} = \frac{5}{2} < V^*_{\mathrm{pure}} = V^*_{|M|\le 2} = 5 < V^*_{|M|=3} = V^*_{\mathrm{CT}} = \frac{55}{6}$).
2. **Exact $O(n^3)$ decoupled `(LP1, LP2)` characterization for $k = 3$ (`FE327.k3Subproblems_card_le`, `FE327.lp_decoupling_iff_k3_exact`, `FE327.lp_decoupling_iff_k3`):** A threshold payoff $V$ is achievable by some finite-message equilibrium iff achieved by a feasible pair of decoupled LPs `LP1(G, A, S)` (in $q$, $\le 3n$ vars) and `LP2(G, A, S)` (in $x$, $\le 9$ vars) over at most $(1 + (2n + 1)^2 + (2n + 1)^3)\cdot 343 = O(n^3)$ cyclic breakpoint partitions and $7^3 = 343$ support triples, giving deterministic $\operatorname{poly}(n, L)$ time via rational LP solvers.
3. **Exact `Subset Sum` Karp reduction for all $k \ge 4$ (`FE327.subsetSum_completeness`, `FE327.subsetSum_soundness_gap`, `FE327.fe327_k_ge_4_reduction`):** Positive integer `Subset Sum` $(a_1, \dots, a_m; T)$ ($m \ge 3$) reduces in polynomial time to a $(2m + 1)$-state, $k$-action uniform-prior integer-payoff game attaining $\tau_{\mathrm{unif}} = \frac{3T - A}{2m + 1}$ on YES instances and bounded by $\tau_{\mathrm{unif}} - \frac{1}{2m + 1}$ on every equilibrium of NO instances.
4. **Linear message lower bound at $k = 4$ (`FE327.message_lower_bound_k4`):** Setting $a_i = 1, T = m$ ($m \ge 3$) yields a $(2m + 1)$-state, $4$-action uniform-prior integer-payoff game attaining $\frac{2m}{2m + 1}$ in which every optimal equilibrium uses $\ge m + 1 = \frac{n + 1}{2}$ distinct active receiver lotteries.

## Proof architecture

1. **Obedience cones & extreme-point reduction (Lemma 1).** Deleting off-path messages, merging duplicate lotteries via convexity of $C_S$, and collapsing non-extreme lotteries $x_{m_0} \notin V(P)$ into extreme points $x^* \in V(P)$ (via cone monotonicity $\operatorname{supp}(x^*) \subseteq \operatorname{supp}(x_{m_0}) \implies C_{\operatorname{supp}(x_{m_0})} \subseteq C_{\operatorname{supp}(x^*)}$) reduces any equilibrium without payoff loss to $V(P)$.
2. **2D support-function rank-3 collapse for $k = 3$ (Lemmas 2–3, Theorem 1).** Parameterizing a convex $r$-gon $P \subseteq \Delta_2$ ($r \ge 4$) by edge support distances $h \in \mathbb{R}^r$ with fixed outward normals preserves $y_m(h) \in P(h)$ and normal cones $N_P(y_m)$ whenever $\ell_e(h) \ge 0$ (Lemma 2). Maximizing affine sender payoff over compact $\mathcal{H} = \{h : \ell_e(h) \ge 0, x(y_m(h)) \in \Delta(S_m)\}$ at an extreme point $h^*$ collapses $P(h^*)$ to $r^* \le 3$ edges (Lemma 3), since each of $\Delta_2$'s three 1D edges contributes rank $\le 1$ (two vertices on a simplex edge collapse to one shift equation $\delta_{e^*} = 0$). Support intersection $\operatorname{supp}(x(z_j)) \subseteq \bigcap_{m \in B_j} S_m$ preserves receiver obedience under collapse.
3. **Cyclic breakpoint `(LP1, LP2)` decoupling for $k = 3$ (Theorem 2).** Grouping nonzero $c_\omega \in \mathbb{Q}^2$ into $D \le n$ algebraically sorted rays and enumerating cyclic breakpoints across $2D$ slots ($r = 1, 2, 3$, handling $\Omega_0$ and collinear/antipodal rays $m_u = 2$ uniformly) fixes each state's allowed messages $\mathcal{A}(\omega)$; enforcing indifference on $\mathcal{A}(\omega)$ makes $\Phi(x)$ independent of `LP1`'s belief split.
4. **3D parabolic guard pyramid for $k = 4$ (Theorem 3).** Place $v_i = (\frac{i}{N}, 0, \frac{i^2}{N}, 1 - \frac{i+i^2}{N})$ ($N = 4m^2$) in $\operatorname{relint}(F_2)$ on the 2D facet $F_2 = \{x_2 = 0\} \subset \Delta_3$, forming $B = \operatorname{conv}(e_2, v_1, \dots, v_m)$. Reward $M = 101(A + T) + 1$ pins all $m$ guards $\gamma_k$ to $e_2$ (Claim 1); guard IC confines every lottery to $B$ (Claim 2, $m \ge 3$); every $x_m \neq e_2$ has $\{1, 3, 4\} \subseteq \operatorname{supp}(x_m)$, forcing $q_m^\top(u_R(\cdot, 3) - u_R(\cdot, 1)) = 0$ (Claim 3); and summing over $M_{\neq 2}$ caps active items $S = \{i : B_i > -1\}$ by $\sum_{i \in S} a_i \le T$ via budget state $\rho_0$, giving sharp gap $\frac{1}{2m + 1}$ (Claim 4).
5. **Linear message bound & padding to $k \ge 4$ (Proposition 4, Corollary 5).** At $a_i = 1, T = m$, attaining $\frac{2m}{2m+1}$ forces $B_i = 0$ for all $i$, uniquely attained in $B$ at $v_i$, forcing $\{e_2, v_1, \dots, v_m\} \subseteq \{x_m\}$. Strictly dominated actions ($u_R(\omega, a) = -101 w_\omega$) extend hardness verbatim to every fixed $k \ge 5$.

## Honest follow-ups

- **Strong $\mathrm{NP}$-hardness vs. pseudo-polynomial time at $k = 4$:** Theorem 3 reduces from weakly $\mathrm{NP}$-complete `Subset Sum` with binary-encoded utilities of size $O(A m^2)$; whether $k = 4$ is strongly $\mathrm{NP}$-hard under unary encoding (or admits a pseudo-polynomial algorithm / FPTAS) remains open.
- **Tighter polynomial exponent for $k = 3$:** Incremental 2D ray-sweep updates may reduce the algorithm below $O(n^3)$ LP solves.

## Lean 4.36.0 verification

- **Artifact:** [Solution.lean](lean/Solution.lean) (`6,216` lines), Lean `4.36.0`.
- **Headline theorems:** `FE327.three_message_reduction_k3`, `FE327.tightness_k3_four_states`, `FE327.k3Subproblems_card_le`, `FE327.lp_decoupling_iff_k3_exact`, `FE327.lp_decoupling_iff_k3`, `FE327.subsetSum_completeness`, `FE327.subsetSum_soundness_gap`, `FE327.fe327_k_ge_4_reduction`, `FE327.message_lower_bound_k4`.
- **Kernel replay:** Passed two independent compilations and `leanchecker` replays (`replay_passed: true`; source SHA-256 `5dc143cf7164cd221b014ff820f12fae34493aba0201aa603d12aa37cc69854e`, `.olean` SHA-256 `6ff48461f534781051a322b04e008c90cfe7471394fdeacf3a09e4a43b9c94b6`; `51.71s + 8.76s` and `53.85s + 14.58s`).
- **Axioms & hygiene:** Strictly `[propext, Classical.choice, Quot.sound]` across all 9 theorems; zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, or custom macros (only benign `Elab.async false` and `linter.all false`).
- **Review status:** Mathematical/Python audit `verified` / `complete` / `novel`; independent Lean scope review `ACCEPT` ([scope review](review/scope.md)). **Human technical review pending.**

See [one-pager.md](one-pager.md) · [exercise.md](exercise.md) · [Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md)
