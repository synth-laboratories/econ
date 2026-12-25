# FE206 · Marking Key (12 points total)

Grading rubric for a blind reader answering [exercise.md](../exercise.md) from [one-pager.md](../one-pager.md) alone (without access to `manuscript.md` or [Solution.lean](../lean/Solution.lean)). Award **2**, **1**, or **0** points per question (12 points maximum).

---

## Question 1 — Model, Negative Resolution, Value-Hardness Distinction, and FPTAS Consistency (2 pts)

**Required elements:**
- **Model:** Single Bayesian receiver choosing among $n$ actions $A = \{0, \dots, n - 1\}$ with explicit finite type spaces $\Theta_i$, strictly positive binary-encoded rational marginals $p_i \in \Delta(\Theta_i)$, independent product prior $p(\theta) = \prod_i p_i(\theta_i)$, and type-encoded rational payoffs $(r_i(\theta_i), s_i(\theta_i))$. Exact persuasiveness requires $\mathbb{E}[r_i(\theta_i) \mid a = i] \ge \mathbb{E}[r_j(\theta_j) \mid a = i]$ for every positive-probability recommendation $i$ (equivalently $\sum_\theta p(\theta)\varphi_i(\theta)(r_i(\theta_i) - r_j(\theta_j)) \ge 0$ for all $i, j$); exact optimality maximizes ex ante expected sender payoff $V(\varphi) = \mathbb{E}[\sum_i \varphi_i s_i]$. A poly-time randomized on-the-fly sampler $\mathcal{A}(I, \theta)$ implements a single exact optimal persuasive policy $\varphi_i(\theta) = \Pr[\mathcal{A}(I, \theta) = i]$ across all profiles without needing to output $\mathrm{OPT}(I)$ or the reduced form.
- **Four sampler regimes & complexity collapses:** Disproof (`PP`-hard and `#P`-hard, even on $[0, 1]$-normalized payoffs and $\le 5$ types/action):
  1. Worst-case poly-time exact (single-stage or two-stage) $\implies \mathrm{P} = \mathrm{PP}$ (hence $\mathrm{P} = \mathrm{NP} = \mathrm{PH}$) and $\mathrm{FP} = \#\mathrm{P}$.
  2. Expected poly-time (Las Vegas) exact $\implies \mathrm{PP} \subseteq \mathrm{ZPP}$ (hence $\mathrm{PH} \subseteq \mathrm{BPP}$) and $\#\mathrm{P} \subseteq \mathrm{FZPP}$.
  3. Prior-average TV-close ($\le \frac{1}{32} - 1/q(|I|)$, even on random draws $\theta \sim p$) $\implies \mathrm{PP} \subseteq \mathrm{BPP}$ (hence $\mathrm{PH} \subseteq \mathrm{BPP}$) and $\#\mathrm{P} \subseteq \mathrm{FBPP}$.
  4. Weakly-polynomial $\mathrm{poly}(|I|, \log(1/\epsilon))$ bicriteria approximate $\implies \mathrm{PP} \subseteq \mathrm{BPP}$ and $\#\mathrm{P} \subseteq \mathrm{FBPP}$.
- **Distinction from value hardness & FPTAS consistency:** Hardness of computing scalar $\mathrm{OPT}(I)$ (Dughmi–Xu 2016/2019) does not imply hardness of implicit sampling (e.g., a fixed threshold policy can have `#P`-hard expected value while being sampleable in $O(k)$ time). Consistency with Dughmi–Xu's $\mathrm{poly}(|I|, 1/\epsilon)$ bicriteria FPTAS holds because the bicriteria threshold $\tau(k, A) = (64 \cdot 10^{16} k^2 A^5 (8k)^k)^{-1}$ is exponentially small in $k$, so a $\mathrm{poly}(|I|, 1/\epsilon)$ FPTAS takes exponential time at $\epsilon \sim \tau$, whereas $\log_2(1/\tau) = O(k\log k + \log A) = \mathrm{poly}(|I|)$ rules out $\mathrm{poly}(|I|, \log(1/\epsilon))$ runtimes.

**Scoring:**
- **2 pts:** Accurately states the model, distinguishes all four sampler regimes and their exact complexity collapses, explains why value hardness didn't already settle implicit sampling, and explains consistency with the $\mathrm{poly}(|I|, 1/\epsilon)$ FPTAS via the exponential decay of $\tau(k, A)$ vs. polynomial $\log(1/\tau)$.
- **1 pt:** Gets the model and disproof mostly right, but merges/omits one or more complexity regimes or omits either the value-vs-sampling distinction or the FPTAS consistency explanation.
- **0 pts:** Misstates the verdict, model, or complexity implications.

---

## Question 2 — Lemma 1 Completion, Lagrangian Dual, and Optimal-Face Pinning (2 pts)

**Required elements:**
- **Completion proving $\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}}$:** With $s_0 > 0$ and $s_j \equiv 0$ ($j \ge 1$), any full persuasive policy restricts to an $\text{(R-LP)}$-feasible $\varphi_0$ with identical objective, so $\mathrm{OPT}(I) \le \mathrm{OPT}_{\mathrm{red}}$. Conversely, given any feasible $\varphi_0$, raise $\tilde{\varphi}_0(\theta) = 1$ whenever $r_0(\theta_0) \ge \max_{j \ge 1} r_j(\theta_j)$ (non-decreasing objective since $s_0 > 0$; preserves $i = 0$ IC since $r_0 - r_j \ge 0$ on raised states), and whenever $\tilde{\varphi}_0(\theta) < 1$ route all remaining mass $1 - \tilde{\varphi}_0(\theta)$ deterministically to $j^*(\theta) \in \arg\max_{j \ge 1} r_j(\theta_j)$. Because $\tilde{\varphi}_0(\theta) < 1 \implies r_{j^*} > r_0$, every $i \ge 1$ recommended with positive mass satisfies $r_i(\theta_i) \ge r_\ell(\theta_\ell)$ pointwise for all $\ell \in A$, certifying full persuasiveness and proving $\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}}$ (and that every optimal full policy projects to an $\text{(R-LP)}$-optimal $\varphi^*_0$).
- **Lagrangian dual $\text{(D-LP)}$:** $\min_{\lambda \in \mathbb{R}_{\ge 0}^{n-1}} g(\lambda)$ with $g(\lambda) = \mathbb{E}_{\theta \sim p}[(w_0(\theta; \lambda))_+]$ and virtual value $w_0(\theta; \lambda) = s_0(\theta_0) + \sum_{j=1}^{n-1} \lambda_j(r_0(\theta_0) - r_j(\theta_j))$, satisfying strong duality $\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}} = g(\lambda^*)$.
- **Optimal-face pinning despite degeneracy:** Because $p(\theta) > 0$ at every profile, complementary slackness applies pointwise to *any* optimal dual $\lambda^*$ and *every* optimal persuasive policy $\varphi^*$: $w_0(\theta^*; \lambda^*) > 0 \implies \varphi^*_0(\theta^*) = 1$ and $w_0(\theta^*; \lambda^*) < 0 \implies \varphi^*_0(\theta^*) = 0$. Thus exhibiting a strict sign of $w_0(\theta^*; \lambda^*)$ for any single optimal dual $\lambda^*$ uniquely pins $\varphi^*_0(\theta^*) \in \{0, 1\}$ across the entire primal optimal face, regardless of primal or dual LP degeneracy.

**Scoring:**
- **2 pts:** Gives the exact raising + deterministic best-other-action completion with pointwise IC verification, writes $\text{(D-LP)}$ and $w_0(\theta; \lambda)$ accurately, and clearly explains why $p(\theta^*) > 0$ + complementary slackness pins $\varphi^*_0(\theta^*)$ across the entire optimal face despite degeneracy.
- **1 pt:** Gets the dual and complementary slackness right, but omits or blurs either the raising step / pointwise dominance of $j^*(\theta)$ in the completion or the degeneracy/optimal-face point.
- **0 pts:** Fails to explain the completion or Lagrangian duality.

---

## Question 3 — Construction, $M$-Independent Dual Bounds, and Dual Pinning (2 pts)

**Required elements:**
- **Construction & encoding:** $(k + 2)$-action instance $I(a_1, \dots, a_k; T, K)$ with action $0$ having $5$ types ($\mathrm{pin}, \mathrm{normal}_+, \mathrm{normal}_-, \mathrm{anchor}, \mathrm{probe}$ with marginals $\frac{1}{2}, \frac{1}{8}, \frac{1}{8}, \frac{1}{8}, \frac{1}{8}$), each action $j \in \{1, \dots, k\}$ having $5$ types $\{-2, -1, 0, 1, 2\}$ ($s_j \equiv 0$, marginals $q, 1-4q, q, q, q$ with $q = \frac{1}{8k}$, receiver payoffs $-10000kA, -100A, 1, 2, M/a_j$), and deterministic action $k+1$ ($r_{k+1} = -100A + \varepsilon, s_{k+1} = 0$). Probe profile $\theta^* = (\mathrm{probe}, -1, \dots, -1, 0)$ has $p(\theta^*) = \frac{1}{8}(1 - \frac{1}{2k})^k \ge \frac{1}{16}$ (by Bernoulli). Positive affine normalization ($D_s = M, D_r = M + 10000kA$) maps payoffs into $[0, 1] \cap \mathbb{Q}$ while leaving persuasive and optimal policies invariant, with binary encoding size $O(k(k\log k + L)) = \mathrm{poly}(k, L)$.
- **Lemma 2 ($M$-independent dual bounds):** The Slater policy $\varphi^{\mathrm{slater}}_0 = \mathbf{1}(\theta_0 \in \{\mathrm{pin}, \mathrm{normal}_+\} \wedge \theta_{-0} \in \mathcal{N})$ gives $\mathrm{slack}_{k+1} > 10 A$ and $\mathrm{slack}_j > 500 A$. At comparison dual $\bar{\lambda} = (a_1, \dots, a_k, 0)$, the $M$ terms cancel identically on $\{\mathrm{pin}, \mathcal{N}\}$ and single-type-$2$ pin states (and go negative on $\ge 2$ type-$2$ pin and non-pin type-$2$ states), yielding pointwise $\Delta(\theta) \le 10300 k A^2$; weak duality gives $\sum_{j=1}^k \lambda^*_j < 21 k A$ and $\lambda^*_{k+1} \le 1030 k A$, independent of $M$.
- **Lemma 3 (Dual pinning & non-pin type-$2$ kill):** On $C_j = \{\theta_0 = \mathrm{pin}, \theta_j = 2, \theta_\ell \neq 2\;\forall \ell \neq j\}$, $r_0(\mathrm{pin}) - r_{k+1} = 0$ eliminates $\lambda^*_{k+1}$, leaving $M(1 - \lambda^*_j/a_j)$ plus non-$M$ terms of magnitude $< E_{\mathrm{pin}} = 210000 k^2 A^2$ (with $E_{\mathrm{pin}}/M = \frac{21}{100000 A^2} < \frac{1}{1000}$).
  - *Lower bound:* $\lambda^*_j < a_j(1 - E_{\mathrm{pin}}/M)$ forces $\varphi^*_0 = 1$ on $C_j$, causing a $< -\frac{7M}{128kA}$ penalty on $\{\theta_j = 2\}$ that overwhelms $+10001kA$ and violates primal feasibility.
  - *Non-pin type-$2$ kill:* $\lambda^*_j > \frac{999}{1000}a_j$ gives a $-\frac{999}{1000}M$ term dominating all non-$M$ terms ($< 315000 k^2 A^2$), forcing $w_0 < 0$ and $\varphi^*_0 = 0$ whenever $\theta_0 \neq \mathrm{pin}$ and some $\theta_j = 2$.
  - *Upper bound:* $\lambda^*_j > a_j(1 + E_{\mathrm{pin}}/M)$ forces $\varphi^*_0 = 0$ on all $\{\theta_j = 2\}$ while $\varphi^*_0 = 1$ on $\{\mathrm{pin}, \mathcal{N}\}$, making constraint $j$ strictly slack ($> 440 A > 0$) and contradicting complementary slackness ($\lambda^*_j > 0$). Hence $|\lambda^*_j - a_j| \le \frac{21 a_j}{100000 A^2}$.

**Scoring:**
- **2 pts:** Covers the construction/normalization/encoding size, explains how $M$-cancellation at $\bar{\lambda}$ + Slater slacks give $M$-independent bounds in Lemma 2, and walks cleanly through all three steps of Lemma 3 on $C_j$.
- **1 pt:** Covers two of the three pieces well, or omits either $M$-cancellation in Lemma 2 or one of the two pinning directions / non-pin kill in Lemma 3.
- **0 pts:** Fails to explain the construction or how dual pinning works.

---

## Question 4 — Sharp Phase Transition of $\lambda^*_{k+1}$ at $\theta^*$ (2 pts)

**Required elements:**
- **Exact identities & tiny pinning errors:** Quotes/uses eqs. (2)–(4) for $\mathrm{normal}_+$, $\mathrm{normal}_-$, and $\theta^*$, noting the two pinning-error bounds from Lemma 3: $|\sum_j (a_j - \lambda^*_j)x_j| \le \frac{21}{100000 A} \le 0.00021$ and $(200 A + 2 - 2\varepsilon)|A - \sum_j \lambda^*_j| \le 0.04242$.
- **Role (i) — $\mathrm{normal}_+ / \mathrm{normal}_-$ cancellation & exact count extraction:** Because $r_0(\mathrm{normal}_\pm) - r_{k+1} = \pm(100 A + 1 - \varepsilon)$ with equal marginals $\frac{1}{8}$, the non-Boolean slack event $\mathcal{N} \setminus \{0, 1\}^k$ (probability $P_{\mathrm{slack}}$) has opposite signs and cancels identically, while on Boolean profiles $x \in \{0, 1\}^k$ the shifts $T + \frac{1}{2}$ vs. $T - \frac{1}{2}$ isolate $N_\le(T) - N_\le(T - 1) = N_=(a, T)$.
- **Role (ii) — $\mathrm{anchor}$ threshold offset:** Since $r_0(\mathrm{anchor}) - r_{k+1} = -B_{\mathrm{anchor}}$ with $P_{\mathrm{non2}} B_{\mathrm{anchor}} = (100 A + 1 - \varepsilon)P_{\mathrm{unit}}(K - \frac{1}{2})$ (and $\varphi^*_0 = 0$ outside $\mathcal{N}$, while $\varphi^*_0 = 1$ on $\mathcal{N}$ when $\lambda^*_{k+1} \le \frac{1}{500 A}$ since $w_0 > 36 A^2 - 1 > 0$), $\mathrm{anchor}$ contributes $-\frac{1}{8}(100 A + 1 - \varepsilon)P_{\mathrm{unit}}(K - \frac{1}{2})$ to $\mathbb{E}[\varphi^*_0(r_0 - r_{k+1})]$.
- **YES vs. NO phase transition:**
  - *YES ($N_=(a, T) \ge K$):* Assuming $\lambda^*_{k+1} > 0$ yields $\mathbb{E}[\varphi^*_0(r_0 - r_{k+1})] \ge \frac{1}{8}(100 A + 1 - \varepsilon)P_{\mathrm{unit}}(N_=(a, T) - K + \frac{1}{2}) - \frac{P_{\mathrm{unit}}}{8000} > 6 P_{\mathrm{unit}} > 0$, contradicting complementary slackness; hence $\lambda^*_{k+1} = 0$.
  - *NO ($N_=(a, T) \le K - 1$):* Assuming $\lambda^*_{k+1} \le \frac{1}{500 A}$ ($\implies \lambda^*_{k+1}(100 A + 1 - \varepsilon) \le 0.202$) yields $\mathbb{E}[\varphi^*_0(r_0 - r_{k+1})] \le \frac{1}{8}(100 A + 1 - \varepsilon)P_{\mathrm{unit}}(N_=(a, T) - K + \frac{1}{2}) \le -\frac{100 A}{16} P_{\mathrm{unit}} < 0$, contradicting primal feasibility; hence $\lambda^*_{k+1} > \frac{1}{500 A}$.
- **Role (iii) — Vanishing of $\lambda^*_1, \dots, \lambda^*_k$ at $\theta^*$:** At $\theta^* = (\mathrm{probe}, -1, \dots, -1, 0)$, $r_0(\mathrm{probe}) = -100 A = r_j(-1)$ for all $j \in \{1, \dots, k\}$, so every $\lambda^*_j(r_0 - r_j)$ vanishes identically, leaving $w_0(\theta^*; \lambda^*) = \varepsilon(\frac{1}{10000 A} - \lambda^*_{k+1})$, which equals $+\frac{\varepsilon}{10000 A} > 0$ on YES ($\varphi^*_0(\theta^*) = 1$) and $< -\frac{19\varepsilon}{10000 A} < -\frac{\varepsilon}{1000 A} < 0$ on NO ($\varphi^*_0(\theta^*) = 0$).

**Scoring:**
- **2 pts:** Clearly explains all three mechanisms (i), (ii), (iii) and both contradiction directions of Lemma 4 (YES $\implies \lambda^*_{k+1} = 0$; NO $\implies \lambda^*_{k+1} > \frac{1}{500 A}$) leading to the opposite signs of $w_0(\theta^*; \lambda^*)$.
- **1 pt:** Correctly sketches the phase transition, but omits one of the three mechanisms or leaves out how the YES/NO contradictions work.
- **0 pts:** Fails to explain the phase transition or how $\theta^*$ reads out $\lambda^*_{k+1}$.

---

## Question 5 — Parsimonious Reduction and TV / Bicriteria Separations (2 pts)

**Required elements:**
- **Lemma 5 (Carry-free base-$10$ parsimonious reduction):** Uses $v + c$ base-$10$ digit columns ($0, \dots, v - 1$ for variables; $v, \dots, v + c - 1$ for clauses) and $k = 2v + 2c$ positive integers: $t_i, f_i$ (digit $1$ in variable column $i - 1$ and in each clause column where $+i$, resp. $-i$, appears) and two clause slack integers $s_{r,1} = 10^{v+r}$, $s_{r,2} = 2 \cdot 10^{v+r}$, with target digit $1$ in variable columns and $4$ in clause columns. Max column sums are $2 < 10$ (variable) and $3 + 1 + 2 = 6 < 10$ (clause), preventing all carries; matching digit $1$ picks one of $\{t_i, f_i\}$ and matching digit $4$ via $\{1, 2\}$ has $0$ solutions for $t_r = 0$ and $1$ unique solution for each $t_r \in \{1, 2, 3\}$, giving an exact bijection $N_=(a, T) = \#\mathrm{SAT}(\phi)$.
- **Theorem 2 (TV separation):** From $|\hat{\varphi}_0(\theta^*) - \varphi^*_0(\theta^*)| \le d_{\mathrm{TV}}(\hat{\varphi}(\cdot \mid \theta^*), \varphi^*(\cdot \mid \theta^*))$, $p(\theta^*) \ge \frac{1}{16}$, and Markov's inequality at the single atom $\theta^*$, $\mathbb{E}[d_{\mathrm{TV}}] \le \frac{1}{32} - \delta \implies |\hat{\varphi}_0(\theta^*) - \varphi^*_0(\theta^*)| \le 16(\frac{1}{32} - \delta) = \frac{1}{2} - 16\delta$. With $\varphi^*_0(\theta^*) \in \{0, 1\}$, this separates $\hat{\varphi}_0(\theta^*) \ge \frac{1}{2} + 16\delta$ (YES) from $\le \frac{1}{2} - 16\delta$ (NO); majority voting over $O(q^2)$ queries (or random draws $\theta \sim p$, hitting $\theta^*$ w.p. $\ge \frac{1}{16}$) decides $\mathrm{PP}$ in $\mathrm{BPP}$ (and $\#\mathrm{P}$ in $\mathrm{FBPP}$ via binary search).
- **Theorem 3 (Bicriteria separation):** On $\tilde{I}$, $D_r/D_s < 2 \implies \sum_{j=1}^{k+1} \tilde{\lambda}^*_j < 2(21 k A + 1030 k A) = 2102 k A < 2104 k A$. For any $\tilde{\gamma}$-persuasive, $\tilde{\eta}$-optimal policy $\varphi$, subtracting $V_{\tilde{I}}(\varphi) \le \mathbb{E}[\varphi_0 \tilde{w}_0] + \tilde{\gamma}\sum_j \tilde{\lambda}^*_j$ from $\mathrm{OPT}(\tilde{I}) = \mathbb{E}[(\tilde{w}_0)_+]$ gives $\sum_\theta p(\theta)[(\tilde{w}_0)_+ - \varphi_0 \tilde{w}_0] \le \tilde{\eta} + 2104 k A \cdot \tilde{\gamma}$. Because every summand is nonnegative (as $\varphi_0 \in [0, 1]$), dropping all $\theta \neq \theta^*$ and dividing by $p(\theta^*)|\tilde{w}_0(\theta^*; \tilde{\lambda}^*)| \ge \frac{1}{16} \cdot \frac{\varepsilon}{10000 A M} = \frac{1}{16 \cdot 10^{16} k^2 A^5 (8k)^k}$ gives error $\le \frac{\tau(k, A)}{p(\theta^*)|\tilde{w}_0(\theta^*; \tilde{\lambda}^*)|} \le \frac{1}{4}$, hence $\varphi_0(\theta^*) \ge \frac{3}{4}$ (YES) vs. $\le \frac{1}{4}$ (NO).

**Scoring:**
- **2 pts:** Accurately reconstructs the carry-free base-$10$ bijection (including the $\{1, 2\}$ slacks and column-sum bounds $< 10$), derives the exact Markov TV separation $\frac{1}{2} \pm 16\delta$, and derives the nonnegative-summand Lagrangian slack bound yielding $\frac{3}{4}$ vs. $\frac{1}{4}$.
- **1 pt:** Gets two of the three components accurately, or omits key steps (such as nonnegativity of all Lagrangian summands or why zero carries hold).
- **0 pts:** Fails to explain the parsimonious reduction and the TV/bicriteria derivations.

---

## Question 6 — Required Counterfactual: Reducing $M = 10^9 k^2 A^4$ to $M' = 10^9 k^2 A^3$ (2 pts)

**Required elements (uniquely determined by [one-pager.md](../one-pager.md)):**
1. **What survives verbatim:**
   - Instance validity, $[0, 1]$-normalization ($s_i \le M'$, $r_i \in [-10000 k A, M']$, $D_r/D_s < 2$), polynomial encoding size, $p(\theta^*) \ge \frac{1}{16}$, and **Lemma 1** (exact reduction, strong duality, complementary slackness).
   - **Lemma 2** ($\sum_{j=1}^k \lambda^*_j < 21 k A$, $\lambda^*_{k+1} \le 1030 k A$) survives **completely unchanged** because both the Slater slacks and the comparison-dual bound $\Delta(\theta) \le 10300 k A^2$ are $M$-independent ($M'$ still cancels identically on $\{\mathrm{pin}, \mathcal{N}\}$ and single-type-$2$ pin states, and $M' = 10^9 k^2 A^3$ still easily dominates $10300 k A^2$ on $\ge 2$ type-$2$ pin and non-pin type-$2$ states).
   - **Lemma 3 (Steps 1–3)** still closes cleanly with $E_{\mathrm{pin}} = 210000 k^2 A^2$ and $E_{\mathrm{pin}}/M' = \frac{21}{100000 A} \le 0.00021 < \frac{1}{1000}$ (Step 1 gives $-\frac{7 M'}{128 k A} + 10001 k A = -\frac{7 \times 10^9}{128} k A^2 + 10001 k A < 0$; Step 2 gives $< 315000 k^2 A^2 - 0.999 \cdot 10^9 k^2 A^3 < 0$, so non-pin type-$2$ states are still killed; Step 3 still forces $\varphi^*_0 = 1$ on $\{\mathrm{pin}, \mathcal{N}\}$ and slack $> 440 A > 0$).
   - **Crucially, in Lemma 4, the $\mathrm{normal}_+$ Boolean separation STILL SURVIVES:** because eq. (2) has pinning error $|\sum_{j=1}^k (a_j - \lambda^*_j)x_j| \le \sum_{j=1}^k |\lambda^*_j - a_j| \le 0.00021 \ll \frac{1}{2}$ (and well within the Case-2 margin $0.5 - 0.202 = 0.298$), $\mathrm{normal}_+$ still cleanly separates $\sum a_j x_j \le T$ from $\sum a_j x_j \ge T + 1$. (The $\mathrm{anchor}$ positivity in Case 2 and identity (4) at $\theta^*$ also survive.)
2. **New dual pinning bound:**
   $$|\lambda^*_j - a_j| \le a_j \frac{E_{\mathrm{pin}}}{M'} = \frac{21 a_j}{100000 A}, \qquad\text{so}\qquad \sum_{j=1}^k |\lambda^*_j - a_j| \le \frac{21}{100000} = 0.00021$$
   (losing one factor of $1/A$ compared to $\frac{21}{100000 A}$).
3. **Exactly which term breaks and by what order of magnitude:**
   - **The $\mathrm{normal}_-$ pinning error term $(200 A + 2 - 2\varepsilon)(A - \sum_{j=1}^k \lambda^*_j)$ in eq. (3) breaks.**
   - With $M = 10^9 k^2 A^4$, this error was bounded by $202 A \cdot \frac{21}{100000 A} = 0.04242$ (constant, $< \frac{1}{4}$).
   - With $M' = 10^9 k^2 A^3$, the bound grows by a factor of $A$ to $202 A \cdot \frac{21}{100000} = 0.04242 A = \Theta(A)$. For $A \ge 12$ (and already exceeding the Case-2 margin $0.5 - 0.202 - 0.00021 \approx 0.298$ for $A \ge 8$; in the `3SAT` reduction $A$ grows exponentially up to $10^{v+c}$), this $\Theta(A)$ error completely swamps the $\pm \frac{1}{2}$ integer separation margin in $w_0(\mathrm{normal}_-, x; \lambda^*)$. Thus Lemma 4 can no longer certify the sign of $w_0(\mathrm{normal}_-, x; \lambda^*)$ on Boolean profiles $x \in \{0, 1\}^k$, breaking the exact count extraction $N_\le(T) - N_\le(T - 1) = N_=(a, T)$ and the sharp phase transition of $\lambda^*_{k+1}$.
4. **Conclusion about sampler existence:**
   - **Nothing** can be concluded about the existence or non-existence of an efficient on-the-fly optimal persuasion sampler (nor `PP`/`#P` hardness) from this modified $M' = 10^9 k^2 A^3$ proof attempt alone—the reduction's proof bound fails on $\mathrm{normal}_-$ (explaining why the fourth power $A^4$ in $M = 10^9 k^2 A^4$ is structurally required, even though restoring it costs only $O(\log A)$ bits).

**Scoring:**
- **2 pts:** Explicitly identifies that Lemmas 1, 2, 3 AND the **$\mathrm{normal}_+$** half of Lemma 4 survive, derives the exact new pinning bounds ($|\lambda^*_j - a_j| \le \frac{21 a_j}{100000 A}$ and $\sum |\lambda^*_j - a_j| \le 0.00021$), pinpoints the **$\mathrm{normal}_-$** term $(200 A + 2 - 2\varepsilon)(A - \sum \lambda^*_j)$ blowing up from $0.04242$ to $0.04242 A = \Theta(A)$ (swamping the $\pm \frac{1}{2}$ / $\approx 0.298$ margin for large $A$, exponential in `3SAT`), and concludes that nothing about sampler existence follows from this broken attempt alone.
- **1 pt:** Correctly identifies that losing a power of $A$ weakens dual pinning and breaks the $\mathrm{normal}_-$ error term in Lemma 4, but misses either that Lemma 2/3 AND $\mathrm{normal}_+$ still survive, the quantitative $\Theta(A)$ ($0.04242 A$) comparison against $\pm \frac{1}{2}$, or the careful conclusion that nothing about sampler existence is proved by the failed attempt alone.
- **0 pts:** Incorrectly claims Lemma 2 or $\mathrm{normal}_+$ breaks, claims the proof still works, or claims the breakdown proves an efficient sampler exists.

---

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [decision.md](decision.md) · [scope.md](scope.md) · [prior.md](prior.md)
