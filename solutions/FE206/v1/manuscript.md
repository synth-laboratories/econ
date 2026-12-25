# FE-206 · Efficient On-the-Fly Sampling of Optimal Persuasion

## 1. Problem Statement

We study the exact on-the-fly signaling (sampling) problem for single-receiver Bayesian persuasion with independent actions (Dughmi–Xu model, matching `specs/206.md`):

- **Environment.** A single Bayesian receiver chooses one action from $A = \{0, 1, \dots, n - 1\}$ (we index $n$ actions as $0, 1, \dots, n-1$). Each action $i \in A$ has a finite set of types $\Theta_i$ and an explicit rational marginal distribution $p_i \in \Delta(\Theta_i)$ with $p_i(\theta_i) \in \mathbb{Q}_{>0}$ and $\sum_{\theta_i \in \Theta_i} p_i(\theta_i) = 1$. Types are mutually independent across actions, so the state profile $\theta = (\theta_0, \dots, \theta_{n-1}) \in \Theta := \prod_{i=0}^{n-1} \Theta_i$ has product prior
  $$p(\theta) = \prod_{i=0}^{n-1} p_i(\theta_i).$$
  Each type $\theta_i \in \Theta_i$ explicitly encodes rational payoffs $(r_i(\theta_i), s_i(\theta_i)) \in \mathbb{Q}^2$, where $r_i(\theta_i)$ is the receiver's payoff and $s_i(\theta_i)$ is the sender's payoff when action $i$ is taken at profile $\theta$. All rational probabilities and payoffs are encoded in binary as reduced integer fractions.

- **Exact persuasion and optimality.** By the revelation principle, a signaling policy (direct recommendation scheme) is a map $\varphi : \Theta \to \Delta(A)$, writing $\varphi_i(\theta) = \varphi(i \mid \theta) \ge 0$ with $\sum_{i \in A} \varphi_i(\theta) = 1$ for all $\theta \in \Theta$. A policy $\varphi$ is **exactly persuasive** (obedient / Bayes-incentive compatible) if, for every recommended action $i \in A$ with positive ex ante probability $\sum_{\theta \in \Theta} p(\theta) \varphi_i(\theta) > 0$, following recommendation $i$ maximizes the receiver's conditional expected payoff:
  $$\mathbb{E}_{\theta \sim p}[r_i(\theta_i) \mid a = i] \ge \mathbb{E}_{\theta \sim p}[r_j(\theta_j) \mid a = i] \qquad \forall j \in A.$$
  Equivalently, $\varphi$ satisfies the $n(n-1)$ linear inequalities
  $$\sum_{\theta \in \Theta} p(\theta) \varphi_i(\theta) \bigl(r_i(\theta_i) - r_j(\theta_j)\bigr) \ge 0 \qquad \forall i, j \in A, \; i \neq j. \tag{IC}$$
  A persuasive policy $\varphi^*$ is **exactly optimal** if it maximizes the ex ante expected sender payoff
  $$V(\varphi) := \sum_{\theta \in \Theta} p(\theta) \sum_{i \in A} \varphi_i(\theta) s_i(\theta_i)$$
  over all exactly persuasive policies; denote the optimal value by $\mathrm{OPT}(I)$.

- **On-the-fly randomized implementation.** An *efficient on-the-fly sampler* is a polynomial-time randomized algorithm $\mathcal{A}$ taking as input an encoded instance $I = (\{(p_i(\theta_i), r_i(\theta_i), s_i(\theta_i))_{\theta_i \in \Theta_i}\}_{i \in A})$ and a realized type profile $\theta \in \Theta$, and outputting an action $a \in A$ in time $\mathrm{poly}(|I|)$ such that the conditional output distributions
  $$\varphi_i(\theta) := \Pr[\mathcal{A}(I, \theta) = i] \qquad (\theta \in \Theta, \; i \in A)$$
  define a single exact optimal persuasive policy $\varphi$ for $I$. The sampler may be implicit and need not compute or output $\mathrm{OPT}(I)$ or the interim reduced form.

  We also consider two natural relaxations of the randomized implementation convention:
  1. *Expected polynomial-time (Las Vegas)* exact samplers halting in expected time $\mathrm{poly}(|I|)$.
  2. *Two-stage randomized preprocessing*, where a poly-time setup draws random advice $r_0$ once per prior $I$ to define a policy $\varphi^{(r_0)}$ whose realized (or $r_0$-averaged) policy is exact optimal persuasive.
  3. *Prior-average TV-close* samplers $\mathcal{A}$ whose implemented policy $\hat{\varphi}$ satisfies $\mathbb{E}_{\theta \sim p}[d_{\mathrm{TV}}(\hat{\varphi}(\cdot \mid \theta), \varphi^*(\cdot \mid \theta))] \le \eta$ for some exact optimal persuasive policy $\varphi^*$.
  4. *Weakly-polynomial bicriteria approximate* samplers outputting a $\tilde{\gamma}$-persuasive, $\tilde{\eta}$-optimal policy in time $\mathrm{poly}(|I|, \log(1/\tilde{\eta}), \log(1/\tilde{\gamma}))$.

---

## 2. Verdict

**Verdict: `disproof` (conditional on standard complexity separations $\mathrm{P} \neq \mathrm{PP}$, $\mathrm{P} \neq \mathrm{NP}$, $\mathrm{FP} \neq \#\mathrm{P}$, $\mathrm{PP} \not\subseteq \mathrm{BPP}$).**

No polynomial-time on-the-fly sampler for exact optimal Bayesian persuasion with independent actions exists unless the counting hierarchy collapses ($\mathrm{P} = \mathrm{PP}$ and $\mathrm{FP} = \#\mathrm{P}$, hence $\mathrm{P} = \mathrm{NP} = \mathrm{PH}$).

While Dughmi and Xu (2016/2019) showed that computing the *ex ante objective value* $\mathrm{OPT}(I)$ is `#P`-hard, that left open whether an *implicit* on-the-fly sampler could bypass value computation and still implement an exact optimal persuasive policy in polynomial time. We resolve this negatively by constructing an explicit polynomial-time reduction from exact subset-sum counting (and hence directly from `3SAT`, `MAJ-3SAT`, `PP`, and `#P`) in which **every** exact optimal persuasive policy is uniquely pinned to recommend action $0$ with probability $1$ on YES instances and probability $0$ on NO instances at a single explicit profile $\theta^*$ of **constant ex ante probability** $p(\theta^*) \ge \frac{1}{16}$.

Because the gap in optimal dual variables is strictly bounded away from $0$ and the discriminating profile $\theta^*$ carries constant prior probability mass $\ge \frac{1}{16}$, the impossibility simultaneously rules out:
- worst-case polynomial-time exact samplers (implies $\mathrm{P} = \mathrm{PP}$ and $\mathrm{FP} = \#\mathrm{P}$ via a deterministic single-query Karp reduction),
- expected polynomial-time (Las Vegas) exact samplers (implies $\mathrm{PP} \subseteq \mathrm{ZPP}$ and $\#\mathrm{P} \subseteq \mathrm{FZPP}$),
- two-stage randomized-preprocessing exact samplers,
- prior-average TV-close samplers within TV distance $\frac{1}{32} - \frac{1}{\mathrm{poly}(|I|)}$ of any exact optimal policy, even when queried solely on random draws $\theta \sim p$ (implies $\mathrm{PP} \subseteq \mathrm{BPP}$, $\mathrm{PH} \subseteq \mathrm{BPP}$, and $\#\mathrm{P} \subseteq \mathrm{FBPP}$), and
- weakly-polynomial $\mathrm{poly}(|I|, \log(1/\epsilon))$-time $\epsilon$-optimal, $\epsilon$-persuasive samplers (matching Dughmi–Xu's $\mathrm{poly}(|I|, 1/\epsilon)$ bicriteria FPTAS tightly).

All results hold even when restricted to $[0, 1]$-normalized rational payoffs and a constant number ($5$) of types per action.

---

## 3. Main Theorems

**Theorem 1 (Exact On-the-Fly Sampling Implies $\mathrm{P} = \mathrm{PP}$ and $\mathrm{FP} = \#\mathrm{P}$).**
*There is a deterministic polynomial-time reduction mapping any positive integer instance $(a_1, \dots, a_k; T, K)$ with $a_j \ge 1$, $0 \le T \le \sum_{j=1}^k a_j$, and $1 \le K \le 2^k$ to an independent-actions Bayesian persuasion instance $I$ with $n = k + 2$ actions, at most $5$ types per action (or uniformly $5$ types per action), strictly positive rational marginals, and rational payoffs in $[0, 1]$, together with an explicit profile $\theta^* \in \Theta$ satisfying $p(\theta^*) = \frac{1}{8}(1 - \frac{1}{2k})^k \ge \frac{1}{16}$, such that for **every** exact optimal persuasive policy $\varphi^*$ of $I$:*
$$\varphi^*_0(\theta^*) = \begin{cases} 1 & \text{if } N_=(a, T) \ge K, \\ 0 & \text{if } N_=(a, T) \le K - 1, \end{cases}$$
*where $N_=(a, T) := \#\bigl\{x \in \{0, 1\}^k : \sum_{j=1}^k a_j x_j = T\bigr\}$. Consequently:*
1. *If there exists a worst-case polynomial-time (deterministic or finite-precision randomized, single-stage or two-stage) exact on-the-fly optimal persuasion sampler, then $\mathrm{P} = \mathrm{PP}$ (hence $\mathrm{P} = \mathrm{NP} = \mathrm{PH}$) and $\mathrm{FP} = \#\mathrm{P}$.*
2. *If there exists an expected polynomial-time (Las Vegas) exact on-the-fly optimal persuasion sampler, then $\mathrm{PP} \subseteq \mathrm{ZPP}$ (hence $\mathrm{PH} \subseteq \mathrm{BPP}$) and $\#\mathrm{P} \subseteq \mathrm{FZPP}$.*

**Theorem 2 (Prior-Average TV-Close Sampling Hardness).**
*Suppose there exists a polynomial-time randomized algorithm $\mathcal{A}$ that, on input $(I, \theta)$ (with $[0, 1]$-normalized rational payoffs and $5$ types per action), outputs an action $a \in A$ whose induced policy $\hat{\varphi}_I(\cdot \mid \theta)$ satisfies*
$$\mathbb{E}_{\theta \sim p_I}\Bigl[ d_{\mathrm{TV}}\bigl(\hat{\varphi}_I(\cdot \mid \theta), \; \varphi^*_I(\cdot \mid \theta)\bigr) \Bigr] \le \frac{1}{32} - \frac{1}{q(|I|)}$$
*for some exact optimal persuasive policy $\varphi^*_I$ and some polynomial $q$. Then $\mathrm{PP} \subseteq \mathrm{BPP}$ (hence $\mathrm{PH} \subseteq \mathrm{BPP}$ by Toda's theorem) and $\#\mathrm{P} \subseteq \mathrm{FBPP}$. The same conclusion holds even if $\mathcal{A}$ is only queried on profiles $\theta$ sampled independently from the prior $p_I$.*

**Theorem 3 (Tightness of $\mathrm{poly}(1/\epsilon)$ Dependence for Bicriteria Approximate Samplers).**
*In the $[0, 1]$-normalized instance $I$ of Theorem 1, let $A = \sum_{j=1}^k a_j$ and define*
$$\tau(k, A) := \frac{1}{64 \cdot 10^{16} k^2 A^5 (8k)^k}.$$
*Then every policy $\varphi$ of $I$ that is ex ante $\tilde{\gamma}$-persuasive (i.e., $\mathbb{E}[\varphi_i(r_i - r_j)] \ge -\tilde{\gamma}$ for all $i, j$) and $\tilde{\eta}$-optimal (i.e., $V(\varphi) \ge \mathrm{OPT}(I) - \tilde{\eta}$) with $\tilde{\eta} + 2104 k A \cdot \tilde{\gamma} \le \tau(k, A)$ satisfies*
$$\varphi_0(\theta^*) \ge \frac{3}{4} \quad \text{if } N_=(a, T) \ge K, \qquad\text{and}\qquad \varphi_0(\theta^*) \le \frac{1}{4} \quad \text{if } N_=(a, T) \le K - 1.$$
*Since $\log_2(1/\tau(k, A)) = O(k \log k + \log A) = \mathrm{poly}(|I|)$, any polynomial-time randomized sampler outputting an $\epsilon$-optimal, $\epsilon$-persuasive policy in time $\mathrm{poly}(|I|, \log(1/\epsilon))$ implies $\mathrm{PP} \subseteq \mathrm{BPP}$ and $\#\mathrm{P} \subseteq \mathrm{FBPP}$.*

---

## 4. Complete Proofs

### 4.1. Exact Reduction Lemma (Full $n$-Action Persuasion LP to Action-$0$ LP)

**Lemma 1 (Exact Reduction Lemma).**
*Consider an independent-actions persuasion instance with action set $A = \{0, 1, \dots, n-1\}$ satisfying $s_0(\theta_0) > 0$ for all $\theta_0 \in \Theta_0$ and $s_j(\theta_j) = 0$ for all $j \in \{1, \dots, n-1\}$ and all $\theta_j \in \Theta_j$. Consider the reduced linear program:*
$$\mathrm{OPT}_{\mathrm{red}} := \max_{\varphi_0 : \Theta \to [0, 1]} \mathbb{E}_{\theta \sim p}\bigl[s_0(\theta_0)\varphi_0(\theta)\bigr] \quad \text{s.t.} \quad \mathbb{E}_{\theta \sim p}\bigl[\varphi_0(\theta)\bigl(r_0(\theta_0) - r_j(\theta_j)\bigr)\bigr] \ge 0 \;\; \forall j \in \{1, \dots, n-1\}. \tag{R-LP}$$
*Then:*
1. *$\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}}$.*
2. *For every exact optimal persuasive policy $\varphi^* = (\varphi^*_0, \varphi^*_1, \dots, \varphi^*_{n-1})$ of the full persuasion problem, its coordinate $\varphi^*_0$ is an optimal solution of $\text{(R-LP)}$.*
3. *The Lagrangian dual of $\text{(R-LP)}$ is*
   $$\min_{\lambda \in \mathbb{R}_{\ge 0}^{n-1}} g(\lambda), \qquad g(\lambda) := \mathbb{E}_{\theta \sim p}\Bigl[\bigl(w_0(\theta; \lambda)\bigr)_+\Bigr], \tag{D-LP}$$
   *where $(z)_+ := \max(z, 0)$ and*
   $$w_0(\theta; \lambda) := s_0(\theta_0) + \sum_{j=1}^{n-1} \lambda_j \bigl(r_0(\theta_0) - r_j(\theta_j)\bigr).$$
   *Strong duality holds ($\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}} = g(\lambda^*)$ for an optimal $\lambda^* \in \mathbb{R}_{\ge 0}^{n-1}$). Moreover, for any optimal dual $\lambda^*$ and any exact optimal persuasive policy $\varphi^*$, complementary slackness holds for every $\theta \in \Theta$ (as $p(\theta) > 0$) and every $j \in \{1, \dots, n-1\}$:*
   - *$w_0(\theta; \lambda^*) > 0 \implies \varphi^*_0(\theta) = 1$,*
   - *$w_0(\theta; \lambda^*) < 0 \implies \varphi^*_0(\theta) = 0$,*
   - *$\lambda^*_j > 0 \implies \mathbb{E}_{\theta \sim p}\bigl[\varphi^*_0(\theta)(r_0(\theta_0) - r_j(\theta_j))\bigr] = 0$.*

*Proof.*
For any persuasive policy $\varphi = (\varphi_0, \dots, \varphi_{n-1})$, since $s_j \equiv 0$ for $j \ge 1$, its objective is $V(\varphi) = \mathbb{E}[s_0(\theta_0)\varphi_0(\theta)]$, and $\varphi_0 : \Theta \to [0, 1]$ satisfies the $n-1$ constraints of $\text{(R-LP)}$ (which are the $i = 0$ constraints of $\text{(IC)}$). Hence $\mathrm{OPT}(I) \le \mathrm{OPT}_{\mathrm{red}}$.

Conversely, let $\varphi_0 : \Theta \to [0, 1]$ be any feasible solution of $\text{(R-LP)}$. Define $\tilde{\varphi}_0 : \Theta \to [0, 1]$ by
$$\tilde{\varphi}_0(\theta) := \begin{cases} 1 & \text{if } r_0(\theta_0) \ge \max_{j \ge 1} r_j(\theta_j), \\ \varphi_0(\theta) & \text{otherwise.} \end{cases}$$
Because $\tilde{\varphi}_0(\theta) \ge \varphi_0(\theta)$ everywhere and $s_0(\theta_0) > 0$, we have $\mathbb{E}[s_0 \tilde{\varphi}_0] \ge \mathbb{E}[s_0 \varphi_0]$. Whenever $\tilde{\varphi}_0(\theta) > \varphi_0(\theta)$, we have $r_0(\theta_0) - r_j(\theta_j) \ge 0$ for every $j \ge 1$, so $\mathbb{E}[\tilde{\varphi}_0(r_0 - r_j)] \ge \mathbb{E}[\varphi_0(r_0 - r_j)] \ge 0$ for all $j \ge 1$. Now complete $\tilde{\varphi}_0$ to a full policy $\tilde{\varphi} = (\tilde{\varphi}_0, \dots, \tilde{\varphi}_{n-1})$ as follows: whenever $\tilde{\varphi}_0(\theta) < 1$, we necessarily have $\max_{j \ge 1} r_j(\theta_j) > r_0(\theta_0)$; select any deterministic $j^*(\theta) \in \arg\max_{j \ge 1} r_j(\theta_j)$ and set $\tilde{\varphi}_{j^*(\theta)}(\theta) = 1 - \tilde{\varphi}_0(\theta)$ and $\tilde{\varphi}_\ell(\theta) = 0$ for all $\ell \in \{1, \dots, n-1\} \setminus \{j^*(\theta)\}$. Then $\tilde{\varphi}(\theta) \in \Delta(A)$ for every $\theta$. For $i = 0$, the IC constraints are already verified. For any $i \ge 1$ and any $\theta$ with $\tilde{\varphi}_i(\theta) > 0$, we have $i = j^*(\theta)$, so $r_i(\theta_i) \ge r_\ell(\theta_\ell)$ holds pointwise for every $\ell \in A$; multiplying by $p(\theta)\tilde{\varphi}_i(\theta) \ge 0$ and summing over $\theta$ yields all IC constraints for $i \ge 1$. Thus $\tilde{\varphi}$ is exactly persuasive with $V(\tilde{\varphi}) = \mathbb{E}[s_0 \tilde{\varphi}_0] \ge \mathbb{E}[s_0 \varphi_0]$. This proves $\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}}$, and immediately implies part (2).

For part (3), $\text{(R-LP)}$ is a finite-dimensional LP on the compact feasible set (nonempty since $\varphi_0 \equiv 0$ is feasible). Introducing dual multipliers $\lambda_j \ge 0$ for the $n-1$ constraints $\mathbb{E}[\varphi_0(r_j - r_0)] \le 0$ and dual variables $p(\theta) u(\theta) \ge 0$ for the upper bounds $\varphi_0(\theta) \le 1$, the LP dual minimizes $\sum_{\theta \in \Theta} p(\theta) u(\theta)$ subject to $u(\theta) \ge 0$ and $u(\theta) \ge s_0(\theta_0) + \sum_{j=1}^{n-1} \lambda_j(r_0(\theta_0) - r_j(\theta_j)) = w_0(\theta; \lambda)$. Eliminating $u(\theta) = (w_0(\theta; \lambda))_+$ yields $\text{(D-LP)}$, and finite-dimensional LP strong duality gives both $\mathrm{OPT}_{\mathrm{red}} = g(\lambda^*)$ and the stated complementary slackness conditions (noting that $p(\theta) > 0$ for all $\theta \in \Theta$). $\square$

*(Remark: Setting $\alpha^*_{0,j} = \lambda^*_j$ and $\alpha^*_{i,j} = 0$ for all $i \ge 1$ also gives a direct dual optimum for the unreduced $n$-action persuasion LP, since $w_i(\theta; \alpha^*) = 0$ for $i \ge 1$, so $\mathbb{E}[\max_i w_i(\theta; \alpha^*)] = \mathbb{E}[(w_0(\theta; \lambda^*))_+] = g(\lambda^*) = \mathrm{OPT}(I)$.)*

---

### 4.2. The Explicit Persuasion Construction $I(a_1, \dots, a_k; T, K)$

Let $(a_1, \dots, a_k; T, K)$ be any integer input with $k \ge 1$, $a_j \in \mathbb{Z}_{\ge 1}$ for $j = 1, \dots, k$, $A := \sum_{j=1}^k a_j \ge 1$, $0 \le T \le A$, and $1 \le K \le 2^k$. Define the exact rational parameters:
$$q := \frac{1}{8k}, \qquad P_{\mathrm{unit}} := q^k = \frac{1}{(8k)^k}, \qquad P_{\mathrm{non2}} := (1 - q)^k = \left(\frac{8k - 1}{8k}\right)^k,$$
$$P_{\mathrm{slack}} := P_{\mathrm{non2}} - (2q)^k, \qquad \varepsilon := \frac{P_{\mathrm{unit}}}{1000} = \frac{1}{1000(8k)^k}, \qquad M := 10^9 k^2 A^4,$$
$$r_{k+1} := -100 A + \varepsilon, \qquad B_{\mathrm{anchor}} := (100 A + 1 - \varepsilon)\frac{P_{\mathrm{unit}}\bigl(K - \tfrac{1}{2}\bigr)}{P_{\mathrm{non2}}} = \frac{(100 A + 1 - \varepsilon)\bigl(K - \tfrac{1}{2}\bigr)}{(8k - 1)^k}.$$

We record two elementary bounds valid for all $k \ge 1$, $A \ge 1$, and $1 \le K \le 2^k$:
1. By Bernoulli's inequality,
   $$P_{\mathrm{non2}} = \left(1 - \frac{1}{8k}\right)^k \ge 1 - \frac{1}{8} = \frac{7}{8}, \qquad (1 - q)^{k-1} \ge P_{\mathrm{non2}} \ge \frac{7}{8},$$
   and similarly
   $$(1 - 4q)^k = \left(1 - \frac{1}{2k}\right)^k \ge 1 - \frac{1}{2} = \frac{1}{2}.$$
2. Since $0 < K - \frac{1}{2} < 2^k$ and $8k - 1 \ge 7$,
   $$0 < \frac{K - \tfrac{1}{2}}{(8k - 1)^k} < \left(\frac{2}{8k - 1}\right)^k \le \left(\frac{2}{7}\right)^k \le \frac{2}{7},$$
   and hence
   $$0 < B_{\mathrm{anchor}} < \frac{2}{7}(100 A + 1) \le \frac{202}{7} A < 30 A.$$
3. Also $0 < \varepsilon \le \frac{1}{8000}$.

We construct the $(k + 2)$-action instance $I = I(a_1, \dots, a_k; T, K)$ with actions $0, 1, \dots, k, k+1$:

- **Action $0$** has $5$ types $\Theta_0 = \{\mathrm{pin}, \mathrm{normal}_+, \mathrm{normal}_-, \mathrm{anchor}, \mathrm{probe}\}$:

  | Type $\theta_0$ | Marginal $p_0(\theta_0)$ | Receiver payoff $r_0(\theta_0)$ | Sender payoff $s_0(\theta_0)$ |
  | :--- | :---: | :---: | :---: |
  | $\mathrm{pin}$ | $\frac{1}{2}$ | $-100 A + \varepsilon$ | $M$ |
  | $\mathrm{normal}_+$ | $\frac{1}{8}$ | $1$ | $T + \frac{1}{2}$ |
  | $\mathrm{normal}_-$ | $\frac{1}{8}$ | $-200 A - 1 + 2\varepsilon$ | $(200 A + 2 - 2\varepsilon) A + T - \frac{1}{2}$ |
  | $\mathrm{anchor}$ | $\frac{1}{8}$ | $-100 A + \varepsilon - B_{\mathrm{anchor}}$ | $300 A^2$ |
  | $\mathrm{probe}$ | $\frac{1}{8}$ | $-100 A$ | $\frac{\varepsilon}{10000 A}$ |

- **Each action $j \in \{1, \dots, k\}$** has $5$ types $\Theta_j = \{-2, -1, 0, 1, 2\}$, all with sender payoff $s_j(\theta_j) = 0$:

  | Type $\theta_j$ | Marginal $p_j(\theta_j)$ | Receiver payoff $r_j(\theta_j)$ | Sender payoff $s_j(\theta_j)$ |
  | :--- | :---: | :---: | :---: |
  | $-2$ | $q = \frac{1}{8k}$ | $-10000 k A$ | $0$ |
  | $-1$ | $1 - 4q = 1 - \frac{1}{2k}$ | $-100 A$ | $0$ |
  | $0$ | $q = \frac{1}{8k}$ | $1$ | $0$ |
  | $1$ | $q = \frac{1}{8k}$ | $2$ | $0$ |
  | $2$ | $q = \frac{1}{8k}$ | $\frac{M}{a_j}$ | $0$ |

- **Action $k + 1$** has $1$ deterministic type $\Theta_{k+1} = \{0\}$ with $p_{k+1}(0) = 1$, $r_{k+1}(0) = r_{k+1} = -100 A + \varepsilon$, and $s_{k+1}(0) = 0$.
  *(Uniform $5$-type padding: if the model requires every action to have the same number of types, replace action $k+1$'s single type with $5$ identical types of probability $\frac{1}{5}$ each and identical payoffs $(r_{k+1}, 0)$; the distribution of payoffs is identical.)*

- **Distinguished probe profile.** Define
  $$\theta^* := (\mathrm{probe}, -1, -1, \dots, -1, 0) \in \Theta.$$
  Its ex ante probability under the product prior $p$ is
  $$p(\theta^*) = \frac{1}{8}(1 - 4q)^k = \frac{1}{8}\left(1 - \frac{1}{2k}\right)^k \ge \frac{1}{16}.$$

- **Validity and positivity.** All marginals are strictly positive rationals summing to $1$. Every sender payoff of action $0$ is strictly positive: in particular $s_0(\mathrm{normal}_+) = T + \frac{1}{2} \ge \frac{1}{2} > 0$, $s_0(\mathrm{normal}_-) \ge 202 A^2 - 2\varepsilon A - \frac{1}{2} > 200 > 0$, and $s_0(\mathrm{probe}) = \frac{\varepsilon}{10000 A} > 0$. Hence Lemma 1 applies directly to $I$.

- **Normalization to $[0, 1] \cap \mathbb{Q}$.** The sender payoffs lie in $[0, M]$ and the receiver payoffs lie in $[-10000 k A, M]$ (since $a_j \ge 1 \implies M/a_j \le M$, and $-10000 k A \le -10000 A < -200 A - 1$). Setting
  $$D_s := M, \qquad D_r := M + 10000 k A, \qquad \tilde{s}_i(\theta_i) := \frac{s_i(\theta_i)}{D_s}, \qquad \tilde{r}_i(\theta_i) := \frac{r_i(\theta_i) + 10000 k A}{D_r}$$
  maps all payoffs into $[0, 1] \cap \mathbb{Q}$. Because affine positive scaling of $s$ and affine positive shifting/scaling of $r$ leave every IC inequality $\text{(IC)}$ and the ranking of $V(\varphi)$ unchanged, the normalized instance $\tilde{I}$ has the **exact same set of persuasive policies and exact same set of optimal persuasive policies** as $I$. Its optimal dual variables satisfy $\tilde{\lambda}^*_j = \frac{D_r}{D_s} \lambda^*_j$ and its virtual value satisfies $\tilde{w}_0(\theta; \tilde{\lambda}^*) = \frac{1}{D_s} w_0(\theta; \lambda^*)$.

- **Polynomial encoding size and construction time.** Let $L := \sum_{j=1}^k \lceil \log_2(a_j + 1) \rceil$ be the binary input length of $(a_1, \dots, a_k)$, so $\log_2 A = O(L + \log k)$. Every rational probability and payoff in $I$ and $\tilde{I}$ has numerator and denominator of bit-length $O(k \log k + L)$ (in particular $(8k)^k$ and $(8k - 1)^k$ have $O(k \log k)$ bits and $M = 10^9 k^2 A^4$ has $O(L + \log k)$ bits). With $n = k + 2$ actions and at most $5$ types per action, the total encoding size is $|I|, |\tilde{I}| = O(k(k \log k + L)) = \mathrm{poly}(k, L)$, and both $(I, \theta^*)$ and $(\tilde{I}, \theta^*)$ are computable in deterministic $\mathrm{poly}(k, L)$ time.

---

### 4.3. Slater Feasibility and $M$-Independent A Priori Dual Bounds

Let $\theta_{-0} := (\theta_1, \dots, \theta_k)$ denote the vector of types of actions $1, \dots, k$, and write $\mathcal{N} := \{-2, -1, 0, 1\}^k$ for the event that no action $j \in \{1, \dots, k\}$ has type $2$. Notice $\Pr[\theta_{-0} \in \mathcal{N}] = (1 - q)^k = P_{\mathrm{non2}} \ge \frac{7}{8}$.

**Lemma 2 (Slater Slacks and A Priori Dual Bounds).**
*Every optimal dual vector $\lambda^* = (\lambda^*_1, \dots, \lambda^*_k, \lambda^*_{k+1}) \in \mathbb{R}_{\ge 0}^{k+1}$ of $\text{(D-LP)}$ for $I(a_1, \dots, a_k; T, K)$ satisfies*
$$\sum_{j=1}^k \lambda^*_j < 21 k A \qquad\text{and}\qquad \lambda^*_{k+1} \le 1030 k A.$$

*Proof.*
Define the primal policy $\varphi^{\mathrm{slater}}_0 : \Theta \to \{0, 1\}$ by $\varphi^{\mathrm{slater}}_0(\theta) = 1$ if $\theta_0 \in \{\mathrm{pin}, \mathrm{normal}_+\}$ and $\theta_{-0} \in \mathcal{N}$, and $0$ otherwise. We lower-bound its $k + 1$ IC slacks:

1. *Constraint $k + 1$:* Since $r_0(\mathrm{pin}) - r_{k+1} = 0$ and $r_0(\mathrm{normal}_+) - r_{k+1} = 100 A + 1 - \varepsilon > 100 A$,
   $$\mathrm{slack}_{k+1} := \mathbb{E}\bigl[\varphi^{\mathrm{slater}}_0(r_0 - r_{k+1})\bigr] = \frac{1}{8} P_{\mathrm{non2}} (100 A + 1 - \varepsilon) > \frac{1}{8} \cdot \frac{7}{8} \cdot 100 A = \frac{700}{64} A > 10 A.$$

2. *Constraint $j \in \{1, \dots, k\}$:* Conditioned on $\theta_{-j} \in \{-2, -1, 0, 1\}^{k-1}$ (which has probability $(1 - q)^{k-1} \ge \frac{7}{8}$), the expected values of $r_0 - r_j(\theta_j)$ over $\theta_j \in \{-2, -1, 0, 1\}$ are:
   - At $\theta_0 = \mathrm{pin}$:
     $$S_{\mathrm{pin}, j} := \sum_{t \in \{-2, -1, 0, 1\}} p_j(t)\bigl(r_0(\mathrm{pin}) - r_j(t)\bigr) = q(10000 k A - 300 A - 3) + (1 - q)\varepsilon$$
     $$= 1250 A - \frac{300 A + 3}{8k} + (1 - q)\varepsilon > 1250 A - 38 A = 1212 A,$$
     using $300 A + 3 \le 303 A < 304 A = 8 \cdot 38 A$ and $k \ge 1$.
   - At $\theta_0 = \mathrm{normal}_+$:
     $$S_{\mathrm{norm}+, j} := \sum_{t \in \{-2, -1, 0, 1\}} p_j(t)\bigl(1 - r_j(t)\bigr) = q(10000 k A + 1) + (1 - 4q)(100 A + 1) + q(0) + q(-1) > 0.$$
   Hence
   $$\mathrm{slack}_j := \mathbb{E}\bigl[\varphi^{\mathrm{slater}}_0(r_0 - r_j)\bigr] = (1 - q)^{k-1}\left(\frac{1}{2} S_{\mathrm{pin}, j} + \frac{1}{8} S_{\mathrm{norm}+, j}\right) > \frac{7}{8} \cdot \frac{1}{2} \cdot 1212 A = 530.25 A > 500 A.$$

In particular, $\varphi^{\mathrm{slater}}_0$ is primal feasible. By weak duality (maximizing the Lagrangian over $\varphi_0 \in [0, 1]^\Theta$ at $\lambda^*$):
$$g(\lambda^*) \ge \mathbb{E}\bigl[s_0 \varphi^{\mathrm{slater}}_0\bigr] + \sum_{j=1}^{k+1} \lambda^*_j \, \mathrm{slack}_j > \mathbb{E}\bigl[s_0 \varphi^{\mathrm{slater}}_0\bigr] + 500 A \sum_{j=1}^k \lambda^*_j + 10 A \, \lambda^*_{k+1}.$$

On the other hand, let $\bar{\lambda} := (a_1, \dots, a_k, 0) \in \mathbb{R}_{\ge 0}^{k+1}$. Since $\lambda^*$ minimizes $g$, $g(\lambda^*) \le g(\bar{\lambda})$. We bound $\Delta(\theta) := (w_0(\theta; \bar{\lambda}))_+ - s_0(\theta_0)\varphi^{\mathrm{slater}}_0(\theta)$ pointwise for every $\theta \in \Theta$:
- *$\theta_0 = \mathrm{pin}$, $\theta_{-0} \in \mathcal{N}$:* Here $\varphi^{\mathrm{slater}}_0(\theta) = 1$, $s_0(\mathrm{pin}) = M$, and $r_0(\mathrm{pin}) - r_j(\theta_j) \le -100 A + \varepsilon + 10000 k A < 10000 k A$ for every $j$. Thus $w_0(\theta; \bar{\lambda}) \le M + 10000 k A^2$, so $\Delta(\theta) \le 10000 k A^2$ (the $M$ terms cancel!).
- *$\theta_0 = \mathrm{pin}$, exactly one $j_0$ has $\theta_{j_0} = 2$:* Here $\varphi^{\mathrm{slater}}_0(\theta) = 0$, and $a_{j_0}(-M/a_{j_0}) = -M$ cancels $s_0(\mathrm{pin}) = M$:
  $$w_0(\theta; \bar{\lambda}) = a_{j_0}(-100 A + \varepsilon) + \sum_{\ell \neq j_0} a_\ell(-100 A + \varepsilon - r_\ell(\theta_\ell)) \le 10000 k A^2,$$
  so $\Delta(\theta) \le 10000 k A^2$.
- *$\theta_0 = \mathrm{pin}$, at least two indices $j_1 \neq j_2$ have $\theta_{j_1} = \theta_{j_2} = 2$:* Here $w_0(\theta; \bar{\lambda}) \le M - 2M + 10000 k A^2 < 0$, so $\Delta(\theta) = 0$.
- *$\theta_0 = \mathrm{normal}_+$, $\theta_{-0} \in \mathcal{N}$:* Here $\varphi^{\mathrm{slater}}_0(\theta) = 1$ and $1 - r_j(\theta_j) \le 10000 k A + 1$, so $w_0(\theta; \bar{\lambda}) - s_0(\mathrm{normal}_+) \le (10000 k A + 1)A \le 10001 k A^2$. Since $s_0(\mathrm{normal}_+) > 0$, $\Delta(\theta) \le 10001 k A^2$.
- *$\theta_0 = \mathrm{normal}_+$, some $j_0$ has $\theta_{j_0} = 2$:* Here $w_0(\theta; \bar{\lambda}) \le (T + \frac{1}{2}) + a_{j_0} - M + (10000 k A + 1)A < 0$, so $\Delta(\theta) = 0$.
- *$\theta_0 \in \{\mathrm{normal}_-, \mathrm{anchor}, \mathrm{probe}\}$:* For all three types, $r_0(\theta_0) \le -100 A + \varepsilon < 0$ and $s_0(\theta_0) \le 300 A^2$ (since $s_0(\mathrm{normal}_-) \le 202 A^2 + A \le 203 A^2$). If $\theta_{-0} \in \mathcal{N}$, then $r_0(\theta_0) - r_j(\theta_j) < 10000 k A$, so $w_0(\theta; \bar{\lambda}) < 300 A^2 + 10000 k A^2 \le 10300 k A^2$, giving $\Delta(\theta) \le 10300 k A^2$. If some $j_0$ has $\theta_{j_0} = 2$, then $r_0(\theta_0) - r_{j_0}(2) < -M/a_{j_0}$, so $w_0(\theta; \bar{\lambda}) < 300 A^2 + 10000 k A^2 - M < 0$, giving $\Delta(\theta) = 0$.

Taking expectations over $\theta \sim p$ yields
$$500 A \sum_{j=1}^k \lambda^*_j + 10 A \, \lambda^*_{k+1} < g(\lambda^*) - \mathbb{E}\bigl[s_0 \varphi^{\mathrm{slater}}_0\bigr] \le g(\bar{\lambda}) - \mathbb{E}\bigl[s_0 \varphi^{\mathrm{slater}}_0\bigr] = \mathbb{E}[\Delta(\theta)] \le 10300 k A^2.$$
Dividing by $500 A$ and $10 A$ gives $\sum_{j=1}^k \lambda^*_j < \frac{10300}{500} k A = 20.6 k A < 21 k A$ and $\lambda^*_{k+1} < 1030 k A$. $\square$

---

### 4.4. Pinning of the Dual Variables $\lambda^*_1, \dots, \lambda^*_k$

**Lemma 3 (Dual Pinning Lemma).**
*Let $\lambda^*$ be any optimal dual vector of $\text{(D-LP)}$ for $I(a_1, \dots, a_k; T, K)$. Then for every $j \in \{1, \dots, k\}$:*
$$\bigl|\lambda^*_j - a_j\bigr| \le \frac{21 a_j}{100000 A^2}, \qquad\text{and hence}\qquad \sum_{j=1}^k \bigl|\lambda^*_j - a_j\bigr| \le \frac{21}{100000 A}.$$
*Moreover, for every $\theta \in \Theta$ with $\theta_0 \in \{\mathrm{normal}_+, \mathrm{normal}_-, \mathrm{anchor}, \mathrm{probe}\}$ and $\theta_j = 2$ for at least one $j \in \{1, \dots, k\}$, we have $w_0(\theta; \lambda^*) < 0$ (and hence $\varphi^*_0(\theta) = 0$ in every optimal policy).*

*Proof.*
Let $\varphi^*_0$ be any optimal solution of $\text{(R-LP)}$, and define $E_{\mathrm{pin}} := 210000 k^2 A^2$. Note that
$$\frac{E_{\mathrm{pin}}}{M} = \frac{210000 k^2 A^2}{10^9 k^2 A^4} = \frac{21}{100000 A^2} \le \frac{21}{100000} < \frac{1}{1000}.$$

Consider for each $j \in \{1, \dots, k\}$ the event $C_j := \{\theta \in \Theta : \theta_0 = \mathrm{pin}, \; \theta_j = 2, \; \theta_\ell \in \{-2, -1, 0, 1\} \; \forall \ell \neq j\}$. For every $\theta \in C_j$, since $r_0(\mathrm{pin}) - r_{k+1} = 0$:
$$w_0(\theta; \lambda^*) = M\left(1 - \frac{\lambda^*_j}{a_j}\right) + \lambda^*_j(-100 A + \varepsilon) + \sum_{\ell \neq j} \lambda^*_\ell\bigl(-100 A + \varepsilon - r_\ell(\theta_\ell)\bigr).$$
Because $|-100 A + \varepsilon| < 100 A \le 10000 k A$ and $|-100 A + \varepsilon - r_\ell(t)| \le 10000 k A$ for every $t \in \{-2, -1, 0, 1\}$ (checking: $(10000 k - 100)A + \varepsilon < 10000 k A$, $\varepsilon < 10000 k A$, $100 A + 2 - \varepsilon \le 102 A < 10000 k A$), Lemma 2 implies that the sum of all non-$M$ terms has absolute value at most
$$10000 k A \sum_{\ell=1}^k \lambda^*_\ell < 10000 k A \cdot 21 k A = E_{\mathrm{pin}}. \tag{1}$$

*Step 1 (Lower bound $\lambda^*_j \ge a_j(1 - E_{\mathrm{pin}}/M)$ for all $j \in \{1, \dots, k\}$).*
Suppose for contradiction that $\lambda^*_j < a_j(1 - E_{\mathrm{pin}}/M)$ for some $j$. Then by (1), for every $\theta \in C_j$, $w_0(\theta; \lambda^*) > E_{\mathrm{pin}} - E_{\mathrm{pin}} = 0$, so complementary slackness forces $\varphi^*_0(\theta) = 1$ on all of $C_j$. For every $\theta$ with $\theta_j = 2$, $r_0(\theta_0) - r_j(2) \le 1 - M/a_j < 0$; hence restricting the $\theta_j = 2$ part of $\mathbb{E}[\varphi^*_0(r_0 - r_j)]$ to $C_j$ only increases it:
$$\mathbb{E}\bigl[\varphi^*_0(r_0 - r_j)\mathbf{1}(\theta_j = 2)\bigr] \le \Pr[C_j]\left(-100 A + \varepsilon - \frac{M}{a_j}\right) < -\frac{1}{2} q (1 - q)^{k-1} \frac{M}{A} \le -\frac{7 M}{128 k A}.$$
On $\theta_j \neq 2$, $r_0(\theta_0) - r_j(\theta_j) \le 1 - (-10000 k A) = 10000 k A + 1 \le 10001 k A$. Therefore
$$\mathbb{E}\bigl[\varphi^*_0(r_0 - r_j)\bigr] < -\frac{7 M}{128 k A} + 10001 k A = -\frac{7 \times 10^9}{128} k A^3 + 10001 k A < 0,$$
contradicting primal feasibility of $\varphi^*_0$. Thus $\lambda^*_j \ge a_j(1 - E_{\mathrm{pin}}/M) > \frac{999}{1000} a_j$ for all $j \in \{1, \dots, k\}$.

*Step 2 (Negativity of $w_0$ when $\theta_0 \neq \mathrm{pin}$ and some $\theta_j = 2$).*
Suppose $\theta_j = 2$ for at least one $j \in \{1, \dots, k\}$. By Step 1, $\lambda^*_j > \frac{999}{1000} a_j$, and for every $\ell \neq j$ with $\theta_\ell = 2$ we have $r_0(\theta_0) - r_\ell(2) \le 1 - M/a_\ell < 0$.
- If $\theta_0 = \mathrm{normal}_+$: using Lemma 2 and $1 - r_\ell(\theta_\ell) \le 10001 k A$ for $\theta_\ell \neq 2$,
  $$w_0(\theta; \lambda^*) \le (T + \tfrac{1}{2}) + \lambda^*_{k+1}(100 A + 1) + \lambda^*_j\left(1 - \frac{M}{a_j}\right) + \sum_{\ell \neq j, \, \theta_\ell \neq 2} \lambda^*_\ell (10001 k A)$$
  $$< 2 A + 1030 k A \cdot 101 A + 21 k A - \frac{999}{1000} M + 21 k A \cdot 10001 k A < 315000 k^2 A^2 - 9.99 \times 10^8 k^2 A^4 < 0.$$
- If $\theta_0 \in \{\mathrm{normal}_-, \mathrm{anchor}, \mathrm{probe}\}$: we have $r_0(\theta_0) - r_{k+1} < 0$, $r_0(\theta_0) < 0$, $s_0(\theta_0) \le 300 A^2$, and $r_0(\theta_0) - r_\ell(\theta_\ell) < 10000 k A$ for $\theta_\ell \neq 2$, so
  $$w_0(\theta; \lambda^*) < 300 A^2 - \frac{999}{1000} M + 210000 k^2 A^2 < 0.$$
This proves the final sentence of the lemma.

*Step 3 (Upper bound $\lambda^*_j \le a_j(1 + E_{\mathrm{pin}}/M)$ for all $j \in \{1, \dots, k\}$).*
Suppose for contradiction that $\lambda^*_j > a_j(1 + E_{\mathrm{pin}}/M)$ for some $j$. We first show $w_0(\theta; \lambda^*) < 0$ for every $\theta$ with $\theta_j = 2$:
- For $\theta_0 \neq \mathrm{pin}$, this holds by Step 2.
- For $\theta \in C_j$, by (1) we have $w_0(\theta; \lambda^*) < -E_{\mathrm{pin}} + E_{\mathrm{pin}} = 0$.
- For $\theta_0 = \mathrm{pin}$, $\theta_j = 2$, and at least one $\ell \neq j$ with $\theta_\ell = 2$: using $\lambda^*_j > a_j$, Step 1 ($\lambda^*_\ell > \frac{999}{1000} a_\ell$), and $r_0(\mathrm{pin}) - r_m(2) < 0$ for any other $m$ with $\theta_m = 2$,
  $$w_0(\theta; \lambda^*) < M - M - \frac{999}{1000} M + E_{\mathrm{pin}} = -\frac{999}{1000} M + 210000 k^2 A^2 < 0.$$
By complementary slackness, $\varphi^*_0(\theta) = 0$ for every $\theta$ with $\theta_j = 2$.

Now lower-bound $\mathbb{E}[\varphi^*_0(r_0 - r_j)]$:
- On $\{\theta_0 = \mathrm{pin}, \; \theta_{-0} \in \mathcal{N}\}$: for every $\ell$, $r_0(\mathrm{pin}) - r_\ell(\theta_\ell) \ge -100 A + \varepsilon - 2 > -102 A$, so by Lemma 2, $w_0(\theta; \lambda^*) > M - 102 A \cdot 21 k A > 0$, forcing $\varphi^*_0(\theta) = 1$. As computed in Lemma 2, the contribution of this event to $\mathbb{E}[\varphi^*_0(r_0 - r_j)]$ is $\frac{1}{2}(1 - q)^{k-1} S_{\mathrm{pin}, j} > 500 A$.
- On $\{\theta_0 = \mathrm{pin}, \; \theta_j \neq 2, \; \theta_{-0} \notin \mathcal{N}\}$: negative values of $r_0(\mathrm{pin}) - r_j(\theta_j)$ occur only when $\theta_j \in \{0, 1\}$ (probability $2q = \frac{1}{4k}$), where $r_0(\mathrm{pin}) - r_j(\theta_j) > -102 A$. Thus the contribution is at least $-\frac{1}{2} \cdot \frac{1}{4k} \cdot 102 A \ge -13 A$.
- On $\theta_0 = \mathrm{normal}_+$, $\theta_j \neq 2$: $r_0 - r_j \ge -1$, so contribution $\ge -\frac{1}{8}$.
- On $\theta_0 = \mathrm{normal}_-$, $\theta_j \neq 2$: $r_0 - r_j \ge -200 A - 3 \ge -203 A$, so contribution $\ge -\frac{203}{8} A > -26 A$.
- On $\theta_0 = \mathrm{anchor}$, $\theta_j \neq 2$: since $B_{\mathrm{anchor}} < 30 A$, $r_0 - r_j > -130 A - 2 \ge -132 A$, so contribution $\ge -\frac{132}{8} A = -16.5 A$.
- On $\theta_0 = \mathrm{probe}$, $\theta_j \neq 2$: negative values occur only when $\theta_j \in \{0, 1\}$ (probability $2q \le \frac{1}{4}$), where $r_0 - r_j \ge -102 A$, so contribution $\ge -\frac{1}{8} \cdot \frac{1}{4} \cdot 102 A > -4 A$.

Summing all regions gives
$$\mathbb{E}\bigl[\varphi^*_0(r_0 - r_j)\bigr] > 500 A - 13 A - \frac{1}{8} - 26 A - 16.5 A - 4 A = 440.5 A - \frac{1}{8} > 0.$$
Thus constraint $j$ is strictly slack, so complementary slackness implies $\lambda^*_j = 0$, contradicting $\lambda^*_j > a_j > 0$. Summing $|\lambda^*_j - a_j| \le \frac{21 a_j}{100000 A^2}$ over $j = 1, \dots, k$ completes the proof. $\square$

---

### 4.5. Sharp Phase Transition of $\lambda^*_{k+1}$ and Uniqueness of $\varphi^*_0(\theta^*)$

For any integer $t$, let $N_\le(t) := \#\{x \in \{0, 1\}^k : \sum_{j=1}^k a_j x_j \le t\}$, so that $N_=(a, T) = N_\le(T) - N_\le(T - 1)$ (including at $T = 0$, where $N_\le(-1) = 0$ and $N_\le(0) = 1 = N_=(a, 0)$).

First observe the algebraic identities for $w_0(\theta; \lambda^*)$ on $\theta_0 \in \{\mathrm{normal}_+, \mathrm{normal}_-, \mathrm{probe}\}$:
- For $\theta_0 = \mathrm{normal}_+$:
  $$w_0(\mathrm{normal}_+, \theta_{-0}; \lambda^*) = T + \frac{1}{2} + \lambda^*_{k+1}(100 A + 1 - \varepsilon) + \sum_{j=1}^k \lambda^*_j\bigl(1 - r_j(\theta_j)\bigr). \tag{2}$$
- For $\theta_0 = \mathrm{normal}_-$, using $r_0(\mathrm{normal}_-) - r_j(\theta_j) = -(200 A + 2 - 2\varepsilon) + (1 - r_j(\theta_j))$:
  $$w_0(\mathrm{normal}_-, \theta_{-0}; \lambda^*) = T - \frac{1}{2} - \lambda^*_{k+1}(100 A + 1 - \varepsilon) + (200 A + 2 - 2\varepsilon)\left(A - \sum_{j=1}^k \lambda^*_j\right) + \sum_{j=1}^k \lambda^*_j\bigl(1 - r_j(\theta_j)\bigr). \tag{3}$$
- At the distinguished probe profile $\theta^* = (\mathrm{probe}, -1, \dots, -1, 0)$, since $r_0(\mathrm{probe}) - r_j(-1) = -100 A - (-100 A) = 0$ for every $j \in \{1, \dots, k\}$ and $r_0(\mathrm{probe}) - r_{k+1} = -\varepsilon$:
  $$w_0(\theta^*; \lambda^*) = \frac{\varepsilon}{10000 A} - \lambda^*_{k+1}\varepsilon = \varepsilon\left(\frac{1}{10000 A} - \lambda^*_{k+1}\right). \tag{4}$$

By Lemma 3, the pinning error terms in (2) and (3) obey:
$$\left|\sum_{j=1}^k (a_j - \lambda^*_j) x_j\right| \le \frac{21}{100000 A} \le 0.00021 \quad (\forall x \in \{0, 1\}^k),$$
$$(200 A + 2 - 2\varepsilon)\left|A - \sum_{j=1}^k \lambda^*_j\right| \le 202 A \cdot \frac{21}{100000 A} = 0.04242.$$

**Lemma 4 (Sharp Phase Transition at $\theta^*$).**
*Let $\lambda^*$ be any optimal dual vector of $\text{(D-LP)}$ and $\varphi^*$ be any exact optimal persuasive policy of $I(a_1, \dots, a_k; T, K)$.*
1. *(Case YES: $N_=(a, T) \ge K$.) Then $\lambda^*_{k+1} = 0$, $w_0(\theta^*; \lambda^*) = +\frac{\varepsilon}{10000 A} > 0$, and $\varphi^*_0(\theta^*) = 1$.*
2. *(Case NO: $N_=(a, T) \le K - 1$.) Then $\lambda^*_{k+1} > \frac{1}{500 A}$, $w_0(\theta^*; \lambda^*) < -\frac{\varepsilon}{1000 A} < 0$, and $\varphi^*_0(\theta^*) = 0$.*

*Proof.*
Let $\varphi^*_0$ be the action-$0$ component of $\varphi^*$ (optimal for $\text{(R-LP)}$ by Lemma 1).

**Case 1: $N_=(a, T) \ge K$.**
Suppose for contradiction that $\lambda^*_{k+1} > 0$. We lower-bound each of the five $\theta_0$-contributions to $\mathbb{E}[\varphi^*_0(r_0 - r_{k+1})]$:
- *$\theta_0 = \mathrm{pin}$:* $r_0(\mathrm{pin}) - r_{k+1} = 0$, so contribution $= 0$.
- *$\theta_0 = \mathrm{normal}_+$:* Here $r_0 - r_{k+1} = 100 A + 1 - \varepsilon > 0$.
  - On $\theta_{-0} \in \mathcal{N} \setminus \{0, 1\}^k$, at least one $j_0$ has $\theta_{j_0} \in \{-2, -1\}$, giving $1 - r_{j_0}(\theta_{j_0}) \ge 100 A + 1$ while $1 - r_\ell(\theta_\ell) \ge -1$ for all $\ell \neq j_0$. By (2) and Lemma 3 ($\lambda^*_{j_0} > \frac{999}{1000}$, $\sum_\ell \lambda^*_\ell < A + 0.001$),
    $$w_0(\mathrm{normal}_+, \theta_{-0}; \lambda^*) \ge \frac{1}{2} + 0 + \frac{999}{1000}(100 A + 1) - (A + 0.001) > 98 A > 0,$$
    so $\varphi^*_0 = 1$.
  - On $\theta_{-0} = x \in \{0, 1\}^k$ with $\sum_{j=1}^k a_j x_j \le T$, since $\lambda^*_{k+1} > 0$, (2) gives
    $$w_0(\mathrm{normal}_+, x; \lambda^*) \ge \frac{1}{2} + 0 - 0.00021 > 0,$$
    so $\varphi^*_0 = 1$.
  - On all other states with $\theta_0 = \mathrm{normal}_+$, $\varphi^*_0 \ge 0$ and $r_0 - r_{k+1} > 0$.
  Thus the $\mathrm{normal}_+$ contribution is at least $\frac{1}{8}(100 A + 1 - \varepsilon)\bigl(P_{\mathrm{slack}} + P_{\mathrm{unit}} N_\le(T)\bigr)$.
- *$\theta_0 = \mathrm{normal}_-$:* Here $r_0 - r_{k+1} = -(100 A + 1 - \varepsilon) < 0$.
  - Whenever some $\theta_j = 2$, Lemma 3 gives $\varphi^*_0 = 0$.
  - On $\theta_{-0} = x \in \{0, 1\}^k$ with $\sum_{j=1}^k a_j x_j \ge T$, since $\lambda^*_{k+1} > 0$, (3) gives
    $$w_0(\mathrm{normal}_-, x; \lambda^*) \le -\frac{1}{2} - 0 + 0.04242 + 0.00021 < -0.45 < 0,$$
    so $\varphi^*_0 = 0$.
  - On all remaining states ($\mathcal{N} \setminus \{0, 1\}^k$ and $x \in \{0, 1\}^k$ with $\sum a_j x_j \le T - 1$), $\varphi^*_0 \le 1$ and $r_0 - r_{k+1} < 0$.
  Thus the $\mathrm{normal}_-$ contribution is at least $-\frac{1}{8}(100 A + 1 - \varepsilon)\bigl(P_{\mathrm{slack}} + P_{\mathrm{unit}} N_\le(T - 1)\bigr)$.
- *$\theta_0 = \mathrm{anchor}$:* Here $r_0 - r_{k+1} = -B_{\mathrm{anchor}} < 0$. By Lemma 3, $\varphi^*_0 = 0$ whenever some $\theta_j = 2$; on $\mathcal{N}$, $\varphi^*_0 \le 1$. Thus the $\mathrm{anchor}$ contribution is at least
  $$-\frac{1}{8} P_{\mathrm{non2}} B_{\mathrm{anchor}} = -\frac{1}{8}(100 A + 1 - \varepsilon) P_{\mathrm{unit}}\left(K - \frac{1}{2}\right).$$
- *$\theta_0 = \mathrm{probe}$:* Here $r_0 - r_{k+1} = -\varepsilon < 0$ and $\varphi^*_0 \le 1$, so the $\mathrm{probe}$ contribution is at least $-\frac{1}{8}\varepsilon = -\frac{P_{\mathrm{unit}}}{8000}$.

Summing all five bounds and using $N_\le(T) - N_\le(T - 1) = N_=(a, T) \ge K$:
$$\mathbb{E}\bigl[\varphi^*_0(r_0 - r_{k+1})\bigr] \ge \frac{1}{8}(100 A + 1 - \varepsilon) P_{\mathrm{unit}}\left(N_=(a, T) - K + \frac{1}{2}\right) - \frac{P_{\mathrm{unit}}}{8000}$$
$$\ge \frac{100 A}{16} P_{\mathrm{unit}} - \frac{P_{\mathrm{unit}}}{8000} > 6 P_{\mathrm{unit}} > 0.$$
Hence constraint $k+1$ is strictly slack, forcing $\lambda^*_{k+1} = 0$ by complementary slackness, a contradiction. Therefore $\lambda^*_{k+1} = 0$; by (4), $w_0(\theta^*; \lambda^*) = +\frac{\varepsilon}{10000 A} > 0$, so complementary slackness forces $\varphi^*_0(\theta^*) = 1$.

**Case 2: $N_=(a, T) \le K - 1$.**
Suppose for contradiction that $\lambda^*_{k+1} \le \frac{1}{500 A}$. Then $\lambda^*_{k+1}(100 A + 1 - \varepsilon) \le \frac{101 A}{500 A} = 0.202$. We upper-bound each of the five $\theta_0$-contributions to $\mathbb{E}[\varphi^*_0(r_0 - r_{k+1})]$:
- *$\theta_0 = \mathrm{pin}$:* contribution $= 0$.
- *$\theta_0 = \mathrm{normal}_+$:* Here $r_0 - r_{k+1} = 100 A + 1 - \varepsilon > 0$. By Lemma 3, $\varphi^*_0 = 0$ whenever some $\theta_j = 2$. On $x \in \{0, 1\}^k$ with $\sum a_j x_j \ge T + 1$, (2) gives
  $$w_0(\mathrm{normal}_+, x; \lambda^*) \le -\frac{1}{2} + 0.202 + 0.00021 < -0.29 < 0,$$
  so $\varphi^*_0 = 0$. On all remaining states ($\mathcal{N} \setminus \{0, 1\}^k$ and $x$ with $\sum a_j x_j \le T$), $\varphi^*_0 \le 1$, so the $\mathrm{normal}_+$ contribution is at most $\frac{1}{8}(100 A + 1 - \varepsilon)\bigl(P_{\mathrm{slack}} + P_{\mathrm{unit}} N_\le(T)\bigr)$.
- *$\theta_0 = \mathrm{normal}_-$:* Here $r_0 - r_{k+1} = -(100 A + 1 - \varepsilon) < 0$.
  - On $\theta_{-0} \in \mathcal{N} \setminus \{0, 1\}^k$, at least one $j_0$ has $\theta_{j_0} \in \{-2, -1\}$, so (3) gives
    $$w_0(\mathrm{normal}_-, \theta_{-0}; \lambda^*) \ge -\frac{1}{2} - 0.202 - 0.04242 + \frac{999}{1000}(100 A + 1) - (A + 0.001) > 97 A > 0,$$
    forcing $\varphi^*_0 = 1$.
  - On $x \in \{0, 1\}^k$ with $\sum a_j x_j \le T - 1$, (3) gives
    $$w_0(\mathrm{normal}_-, x; \lambda^*) \ge \frac{1}{2} - 0.202 - 0.04242 - 0.00021 > 0.25 > 0,$$
    forcing $\varphi^*_0 = 1$.
  - On all other states, $\varphi^*_0 \ge 0$ and $r_0 - r_{k+1} < 0$.
  Thus the $\mathrm{normal}_-$ contribution is at most $-\frac{1}{8}(100 A + 1 - \varepsilon)\bigl(P_{\mathrm{slack}} + P_{\mathrm{unit}} N_\le(T - 1)\bigr)$.
- *$\theta_0 = \mathrm{anchor}$:* Here $r_0 - r_{k+1} = -B_{\mathrm{anchor}} < 0$. On every $\theta_{-0} \in \mathcal{N}$, using $B_{\mathrm{anchor}} < 30 A$, $r_j(\theta_j) \le 2$, $\sum_{j=1}^k \lambda^*_j < 2 A$, and $\lambda^*_{k+1} B_{\mathrm{anchor}} < \frac{30 A}{500 A} < 1$:
  $$w_0(\mathrm{anchor}, \theta_{-0}; \lambda^*) = 300 A^2 - \lambda^*_{k+1} B_{\mathrm{anchor}} + \sum_{j=1}^k \lambda^*_j\bigl(-100 A + \varepsilon - B_{\mathrm{anchor}} - r_j(\theta_j)\bigr)$$
  $$> 300 A^2 - 1 - 2 A \cdot (132 A) = 36 A^2 - 1 > 0,$$
  forcing $\varphi^*_0 = 1$ on all of $\mathcal{N}$. Hence the $\mathrm{anchor}$ contribution is at most
  $$-\frac{1}{8} P_{\mathrm{non2}} B_{\mathrm{anchor}} = -\frac{1}{8}(100 A + 1 - \varepsilon) P_{\mathrm{unit}}\left(K - \frac{1}{2}\right).$$
- *$\theta_0 = \mathrm{probe}$:* Here $r_0 - r_{k+1} = -\varepsilon < 0$ and $\varphi^*_0 \ge 0$, so contribution $\le 0$.

Summing all five upper bounds and using $N_=(a, T) \le K - 1$:
$$\mathbb{E}\bigl[\varphi^*_0(r_0 - r_{k+1})\bigr] \le \frac{1}{8}(100 A + 1 - \varepsilon) P_{\mathrm{unit}}\left(N_=(a, T) - K + \frac{1}{2}\right) \le -\frac{100 A}{16} P_{\mathrm{unit}} < 0,$$
contradicting primal feasibility of $\varphi^*_0$. Therefore $\lambda^*_{k+1} > \frac{1}{500 A}$. Substituting into (4):
$$w_0(\theta^*; \lambda^*) = \varepsilon\left(\frac{1}{10000 A} - \lambda^*_{k+1}\right) < \varepsilon\left(\frac{1}{10000 A} - \frac{1}{500 A}\right) = -\frac{19\varepsilon}{10000 A} < -\frac{\varepsilon}{1000 A} < 0,$$
so complementary slackness forces $\varphi^*_0(\theta^*) = 0$. $\square$

---

### 4.6. Parsimonious Reduction from `PP`, `#P`, and `NP` to Exact Subset-Sum Threshold

**Lemma 5 (Parsimonious Reduction from `PP` / `#P` / `NP`).**
1. *For any strict $3$-CNF formula $\phi$ on $v \ge 1$ variables and $c \ge 1$ clauses (each clause having $3$ literals over $3$ distinct variables), there is a deterministic polynomial-time algorithm outputting positive integers $(a_1, \dots, a_k; T)$ with $k = 2v + 2c$, $\log_2(\max_j a_j) = O(v + c)$, and $1 \le T \le \sum_{j=1}^k a_j$ such that $N_=(a, T) = \#\mathrm{SAT}(\phi)$.*
2. *Every language $L \in \mathrm{PP}$ (and every $L \in \mathrm{NP}$) admits a deterministic polynomial-time Karp reduction mapping $w$ to $(a_1, \dots, a_k; T, K)$ with $1 \le K \le 2^k$ such that $w \in L \iff N_=(a, T) \ge K$. Moreover, computing $N_=(a, T)$ is `#P`-hard under polynomial-time Turing reductions.*

*Proof.*
For (1), encode each number in base $10$ with $v + c$ digit positions: columns $0, \dots, v - 1$ for variables $1, \dots, v$, and columns $v, \dots, v + c - 1$ for clauses $0, \dots, c - 1$.
- For each variable $i \in \{1, \dots, v\}$, create two integers $t_i, f_i$:
  $$t_i := 10^{i-1} + \sum_{r : +i \in C_r} 10^{v+r}, \qquad f_i := 10^{i-1} + \sum_{r : -i \in C_r} 10^{v+r}.$$
- For each clause $r \in \{0, \dots, c - 1\}$, create two distinct slack integers $s_{r,1} := 10^{v+r}$ and $s_{r,2} := 2 \cdot 10^{v+r}$.
- Set the target $T := \sum_{i=1}^v 10^{i-1} + \sum_{r=0}^{c-1} 4 \cdot 10^{v+r}$.

In each variable column, the sum of all $k$ integers is $1 + 1 = 2 < 10$; in each clause column, the sum of all $k$ integers is $3 + 1 + 2 = 6 < 10$. Hence no base-$10$ carries ever occur in any subset sum $\sum_{j=1}^k a_j x_j$, so $\sum_{j=1}^k a_j x_j = T$ holds if and only if every digit column matches $T$ individually. Matching variable column $i - 1$ (digit $1$) selects exactly one of $\{t_i, f_i\}$, bijectively encoding a truth assignment to $x_1, \dots, x_v$. For clause $r$ with $t_r \in \{0, 1, 2, 3\}$ satisfied literals under that assignment, matching clause column $v + r$ (digit $4$) requires choosing a subset of $\{1, 2\}$ summing to $4 - t_r$: this has $0$ solutions if $t_r = 0$, and **exactly $1$ unique solution** if $t_r \in \{1, 2, 3\}$ (namely $\{1, 2\}$ for $t_r = 1$, $\{2\}$ for $t_r = 2$, $\{1\}$ for $t_r = 3$). Thus the subset-sum solutions are in exact bijection with satisfying assignments of $\phi$, so $N_=(a, T) = \#\mathrm{SAT}(\phi)$.

For (2), let $L \in \mathrm{PP}$. By definition of $\mathrm{PP}$, there exists a polynomial-time nondeterministic Turing machine $M$ that on input $w$ makes exactly $m = m(|w|)$ binary nondeterministic choices along every computation path and satisfies $w \in L \iff \#\mathrm{acc}_M(w) \ge 2^{m-1} + 1$. By the parsimonious Cook–Levin / Tseitin reduction, in polynomial time we obtain a $3$-CNF formula $\phi_0$ on $v_0 \ge m$ variables with $\#\mathrm{SAT}(\phi_0) = \#\mathrm{acc}_M(w)$. Dropping tautological clauses and deduplicating repeated literals within each clause leaves $\#\mathrm{SAT}$ unchanged. Each remaining $2$-clause $(\ell_1 \lor \ell_2)$ is replaced by $(\ell_1 \lor \ell_2 \lor z) \land (\ell_1 \lor \ell_2 \lor \neg z)$ using a fresh variable $z$ (multiplying $\#\mathrm{SAT}$ by exactly $2$), and each $1$-clause $(\ell_1)$ is replaced by the $4$ clauses $(\ell_1 \lor \pm z_1 \lor \pm z_2)$ using two fresh variables $z_1, z_2$ (multiplying $\#\mathrm{SAT}$ by exactly $4$). (If no non-tautological clauses remain, the answer is trivially determined in polynomial time.) Letting $p$ be the total number of fresh padding variables, we obtain a strict $3$-CNF $\phi$ on $v = v_0 + p$ variables and $c \ge 1$ clauses with $\#\mathrm{SAT}(\phi) = 2^p \#\mathrm{acc}_M(w)$. Applying part (1) yields $(a_1, \dots, a_k; T)$ with $k = 2v + 2c \ge 2(m + p) + 2$ and $N_=(a, T) = 2^p \#\mathrm{acc}_M(w)$. Setting $K := 2^p(2^{m-1} + 1)$ satisfies $1 \le K \le 2^{m+p} < 2^k$ and $w \in L \iff N_=(a, T) \ge K$. (For $L \in \mathrm{NP}$, the same construction with $K = 1$ gives $w \in L \iff \#\mathrm{acc}_M(w) \ge 1 \iff N_=(a, T) \ge 1$; for any $f \in \#\mathrm{P}$, computing $N_=(a, T)$ and dividing by $2^p$ computes $f(w)$.) $\square$

---

### 4.7. Proofs of Theorems 1, 2, and 3

*Proof of Theorem 1.*
The first statement is established by Section 4.2 together with Lemmas 1 and 4 (for both $I$ and its $[0, 1]$-normalized version $\tilde{I}$, with or without $5$-type uniform padding of action $k+1$).

For consequence (1), let $\mathcal{A}$ be a worst-case polynomial-time randomized exact on-the-fly sampler. For any language $L \in \mathrm{PP}$, compose Lemma 5 with our construction to map $w \mapsto (\tilde{I}, \theta^*)$ in deterministic polynomial time.
- If $\mathcal{A}$ is a single-stage probabilistic Turing machine using at most $t(|\tilde{I}|)$ fair random bits, then $\Pr_r[\mathcal{A}(\tilde{I}, \theta^*; r) = 0] = \varphi^*_{\tilde{I}, 0}(\theta^*) \in \{0, 1\}$. Because the distribution over $r \in \{0, 1\}^{t(|\tilde{I}|)}$ is finite and uniform, probability $1$ implies $\mathcal{A}(\tilde{I}, \theta^*; r) = 0$ for **every** $r$, and probability $0$ implies $\mathcal{A}(\tilde{I}, \theta^*; r) \neq 0$ for **every** $r$. Evaluating $\mathcal{A}(\tilde{I}, \theta^*; 0^{t(|\tilde{I}|)})$ therefore decides $w \in L$ **deterministically** in polynomial time, giving $\mathrm{P} = \mathrm{PP}$ (hence $\mathrm{P} = \mathrm{NP} = \mathrm{PH}$ by Toda's theorem).
- If $\mathcal{A}$ uses two-stage randomized preprocessing (drawing setup randomness $r_0$ once per prior to output a circuit implementing $\varphi^{(r_0)}$, then sampling with per-query randomness $r_1$), whether optimality holds per realization $r_0$ or after averaging over $r_0$, Theorem 1 guarantees $\varphi^*_0(\theta^*) = \mathbf{1}(w \in L)$ for **every** optimal persuasive policy $\varphi^*$; hence $\Pr_{r_0, r_1}[\mathcal{A}(\tilde{I}, \theta^*; r_0, r_1) = 0] = \mathbf{1}(w \in L)$, so again fixing $(r_0, r_1) = (0, 0)$ decides $L$ deterministically in $\mathrm{P}$.
- To compute any $f \in \#\mathrm{P}$ deterministically in polynomial time ($\mathrm{FP} = \#\mathrm{P}$), map $w$ via Lemma 5 to $(a_1, \dots, a_k; T)$ with $N_=(a, T) = 2^p f(w) \in \{0, 1, \dots, 2^k\}$, perform binary search over $K \in \{1, \dots, 2^k\}$ ($k + 1$ queries to the deterministic decider for $N_=(a, T) \ge K$), and divide the exact count $N_=(a, T)$ by $2^p$.

For consequence (2), if $\mathcal{A}$ runs in expected time at most $T(|\tilde{I}|)$ and implements an exact optimal persuasive policy, run $\mathcal{A}(\tilde{I}, \theta^*)$ with a step budget of $2 T(|\tilde{I}|)$. By Markov's inequality it halts within the budget with probability at least $\frac{1}{2}$, and whenever it halts its output is $0$ with probability $1$ if $w \in L$ and $\neq 0$ with probability $1$ if $w \notin L$ (zero error). Thus $L \in \mathrm{ZPP}$, giving $\mathrm{PP} \subseteq \mathrm{ZPP}$ (and $\mathrm{PH} \subseteq \mathrm{P}^{\mathrm{PP}} \subseteq \mathrm{ZPP} \subseteq \mathrm{BPP}$), and binary search over $K$ computes $\#\mathrm{P}$ in $\mathrm{FZPP}$. $\square$

*Proof of Theorem 2.*
Let $\mathcal{A}$ implement $\hat{\varphi}_{\tilde{I}}$ with $\mathbb{E}_{\theta \sim p_{\tilde{I}}}[d_{\mathrm{TV}}(\hat{\varphi}_{\tilde{I}}(\cdot \mid \theta), \varphi^*_{\tilde{I}}(\cdot \mid \theta))] \le \frac{1}{32} - \frac{1}{q(|\tilde{I}|)}$ for some exact optimal persuasive policy $\varphi^*_{\tilde{I}}$. Since $p_{\tilde{I}}(\theta^*) \ge \frac{1}{16}$ and the total variation distance bounds $|\hat{\varphi}_{\tilde{I}, 0}(\theta^*) - \varphi^*_{\tilde{I}, 0}(\theta^*)| \le d_{\mathrm{TV}}(\hat{\varphi}_{\tilde{I}}(\cdot \mid \theta^*), \varphi^*_{\tilde{I}}(\cdot \mid \theta^*))$, Markov's inequality on the single atom $\theta^*$ yields
$$\bigl|\hat{\varphi}_{\tilde{I}, 0}(\theta^*) - \varphi^*_{\tilde{I}, 0}(\theta^*)\bigr| \le \frac{\mathbb{E}_{\theta \sim p_{\tilde{I}}}[d_{\mathrm{TV}}(\hat{\varphi}_{\tilde{I}}(\cdot \mid \theta), \varphi^*_{\tilde{I}}(\cdot \mid \theta))]}{p_{\tilde{I}}(\theta^*)} \le 16\left(\frac{1}{32} - \frac{1}{q(|\tilde{I}|)}\right) = \frac{1}{2} - \frac{16}{q(|\tilde{I}|)}.$$
By Theorem 1, $\varphi^*_{\tilde{I}, 0}(\theta^*) = 1$ when $N_=(a, T) \ge K$ and $0$ when $N_=(a, T) \le K - 1$. Therefore:
- If $N_=(a, T) \ge K$, then $\Pr[\mathcal{A}(\tilde{I}, \theta^*) = 0] \ge \frac{1}{2} + \frac{16}{q(|\tilde{I}|)}$.
- If $N_=(a, T) \le K - 1$, then $\Pr[\mathcal{A}(\tilde{I}, \theta^*) = 0] \le \frac{1}{2} - \frac{16}{q(|\tilde{I}|)}$.

Taking a majority vote over $O(q(|\tilde{I}|)^2)$ independent queries to $\mathcal{A}(\tilde{I}, \theta^*)$ decides $N_=(a, T) \ge K$ with error probability $\le \frac{1}{3}$ (and $\le 2^{-k}$ with $O(k \, q(|\tilde{I}|)^2)$ queries, enabling binary search for `#P` with exponentially small union-bound error). Moreover, because $p_{\tilde{I}}(\theta^*) \ge \frac{1}{16}$, even if $\mathcal{A}$ may only be queried on random profiles drawn from $p_{\tilde{I}}$, drawing $O(q(|\tilde{I}|)^2)$ independent profiles $\theta \sim p_{\tilde{I}}$ and taking the majority vote over the draws hitting $\theta = \theta^*$ achieves the same $\mathrm{BPP}$ decision with high probability. Hence $\mathrm{PP} \subseteq \mathrm{BPP}$, $\mathrm{PH} \subseteq \mathrm{BPP}$ (Toda's theorem), and $\#\mathrm{P} \subseteq \mathrm{FBPP}$. $\square$

*Proof of Theorem 3.*
Consider the $[0, 1]$-normalized instance $\tilde{I}$ with scaling constants $D_s = M$ and $D_r = M + 10000 k A$, so $\frac{D_r}{D_s} = 1 + \frac{10000 k A}{M} < 2$. Let $\lambda^*$ be any optimal dual of $\text{(D-LP)}$ for $I$, and set $\tilde{\lambda}^* := \frac{D_r}{D_s} \lambda^* \in \mathbb{R}_{\ge 0}^{k+1}$. By Lemma 2,
$$\sum_{j=1}^{k+1} \tilde{\lambda}^*_j < 2 \sum_{j=1}^{k+1} \lambda^*_j < 2(21 k A + 1030 k A) = 2102 k A < 2104 k A.$$
By Lemma 1 and affine invariance, $\mathrm{OPT}(\tilde{I}) = \mathbb{E}[(\tilde{w}_0(\theta; \tilde{\lambda}^*))_+]$, where
$$\tilde{w}_0(\theta; \tilde{\lambda}^*) = \tilde{s}_0(\theta_0) + \sum_{j=1}^{k+1} \tilde{\lambda}^*_j\bigl(\tilde{r}_0(\theta_0) - \tilde{r}_j(\theta_j)\bigr) = \frac{1}{D_s} w_0(\theta; \lambda^*).$$
Now let $\varphi = (\varphi_0, \dots, \varphi_{k+1})$ be **any** ex ante $\tilde{\gamma}$-persuasive, $\tilde{\eta}$-optimal policy for $\tilde{I}$. Because $\tilde{s}_j \equiv 0$ for $j \ge 1$, its objective is $V_{\tilde{I}}(\varphi) = \mathbb{E}[\tilde{s}_0(\theta_0) \varphi_0(\theta)]$, and $\mathbb{E}[\varphi_0(\tilde{r}_0 - \tilde{r}_j)] \ge -\tilde{\gamma}$ for every $j \in \{1, \dots, k+1\}$. Therefore:
$$V_{\tilde{I}}(\varphi) = \mathbb{E}\bigl[\varphi_0(\theta)\tilde{w}_0(\theta; \tilde{\lambda}^*)\bigr] - \sum_{j=1}^{k+1} \tilde{\lambda}^*_j \mathbb{E}\bigl[\varphi_0(\theta)(\tilde{r}_0(\theta_0) - \tilde{r}_j(\theta_j))\bigr] \le \mathbb{E}\bigl[\varphi_0(\theta)\tilde{w}_0(\theta; \tilde{\lambda}^*)\bigr] + \tilde{\gamma} \sum_{j=1}^{k+1} \tilde{\lambda}^*_j.$$
Subtracting from $\mathrm{OPT}(\tilde{I}) = \mathbb{E}[(\tilde{w}_0(\theta; \tilde{\lambda}^*))_+]$ and using $\mathrm{OPT}(\tilde{I}) - V_{\tilde{I}}(\varphi) \le \tilde{\eta}$ gives
$$\tilde{\eta} + 2104 k A \cdot \tilde{\gamma} \ge \sum_{\theta \in \Theta} p(\theta)\Bigl[\bigl(\tilde{w}_0(\theta; \tilde{\lambda}^*)\bigr)_+ - \varphi_0(\theta)\tilde{w}_0(\theta; \tilde{\lambda}^*)\Bigr].$$
Every summand on the right-hand side is non-negative because $\varphi_0(\theta) \in [0, 1]$ (if $\tilde{w}_0 \ge 0$, it equals $(1 - \varphi_0)\tilde{w}_0 \ge 0$; if $\tilde{w}_0 < 0$, it equals $\varphi_0 |\tilde{w}_0| \ge 0$). Retaining only the $\theta = \theta^*$ term yields
$$p(\theta^*) \cdot \Bigl[\bigl(\tilde{w}_0(\theta^*; \tilde{\lambda}^*)\bigr)_+ - \varphi_0(\theta^*)\tilde{w}_0(\theta^*; \tilde{\lambda}^*)\Bigr] \le \tilde{\eta} + 2104 k A \cdot \tilde{\gamma}.$$
By Lemma 4,
- In Case YES ($N_=(a, T) \ge K$): $\tilde{w}_0(\theta^*; \tilde{\lambda}^*) = +\frac{\varepsilon}{10000 A M} = \frac{1}{10^{16} k^2 A^5 (8k)^k} > 0$, so
  $$1 - \varphi_0(\theta^*) \le \frac{\tilde{\eta} + 2104 k A \cdot \tilde{\gamma}}{p(\theta^*) \cdot \tilde{w}_0(\theta^*; \tilde{\lambda}^*)} \le \frac{\tau(k, A)}{\frac{1}{16} \cdot \frac{1}{10^{16} k^2 A^5 (8k)^k}} = \frac{1}{4} \implies \varphi_0(\theta^*) \ge \frac{3}{4}.$$
- In Case NO ($N_=(a, T) \le K - 1$): $\tilde{w}_0(\theta^*; \tilde{\lambda}^*) < -\frac{\varepsilon}{1000 A M} < -\frac{1}{10^{16} k^2 A^5 (8k)^k} < 0$, so
  $$\varphi_0(\theta^*) \le \frac{\tilde{\eta} + 2104 k A \cdot \tilde{\gamma}}{p(\theta^*) \cdot |\tilde{w}_0(\theta^*; \tilde{\lambda}^*)|} \le \frac{1}{4}.$$
Setting $\epsilon := \frac{\tau(k, A)}{2105 k A}$ satisfies $\log_2(1/\epsilon) = O(k \log k + \log A) = \mathrm{poly}(|\tilde{I}|)$ and $\epsilon + 2104 k A \cdot \epsilon = \tau(k, A)$, so a $\mathrm{poly}(|\tilde{I}|, \log(1/\epsilon))$-time $\epsilon$-optimal, $\epsilon$-persuasive sampler decides $N_=(a, T) \ge K$ with probability $\ge \frac{3}{4}$ on a single call, implying $\mathrm{PP} \subseteq \mathrm{BPP}$ and $\#\mathrm{P} \subseteq \mathrm{FBPP}$. $\square$

---

## 5. Verification Summary

The self-contained exact-arithmetic verification script `verify.py` (Python 3 stdlib only, `fractions.Fraction`, zero floating-point checks) independently verifies every piece of the construction and proof:

1. **Parsimonious `3SAT -> Exact-Subset-Sum` reduction (Lemma 5):** Verified exact 1-to-1 bijection between satisfying assignments and subset-sum solutions across 5 distinct $3$-CNF test formulas (covering UNSAT, unique SAT, half-SAT, majority-SAT, and 7/8-SAT).
2. **Exact full-LP primal-dual certificates & lemma-by-lemma verification (Lemmas 1–4, Theorems 1–3):** Verified on a suite of 19 instances across $k \in \{1, 2, 3\}$ (up to $n = 5$ actions, $625$ states, $20$ full IC constraints, including all boundary cases $A = 1$, $T = 0$, $T = A$, $K = 1$, $K = 2^k$), plus $k = 4$ ($6$ actions, $3125$ states, $30$ full IC constraints). On every instance, `verify.py` computes an exact rational solution via bounded-variable revised simplex (Bland's rule), explicitly constructs the full $n$-action completion $\tilde{\varphi}$ and verifies all $n(n-1)$ full IC inequalities and zero primal-dual gap in the unreduced exponential persuasion LP, verifies exact invariance under $[0, 1]$-normalization and uniform $5$-type padding, and verifies every analytical bound (Slater slacks, a priori dual bounds, dual pinning $|\lambda^*_j - a_j| \le \frac{21 a_j}{100000 A^2}$, exact sign and margin of $w_0(\theta^*; \lambda^*)$, $p(\theta^*) \ge \frac{1}{16}$, and the normalized bicriteria gap).
3. **Direct unreduced full-LP optimal-face uniqueness check (independent of Lemma 1):** On $4$ YES/NO instances for $k = 1$ ($n = 3$ actions, $25$ states, $75$ primal variables, $31$ constraints, $[0, 1]$-normalized), `verify.py` directly solves the full unreduced persuasion LP via exact rational two-phase tableau simplex and then minimizes and maximizes $\varphi_0(\theta^*)$ over the entire optimal face, confirming $\min \varphi_0(\theta^*) = \max \varphi_0(\theta^*) = 1$ on YES instances and $0$ on NO instances.
4. **Large-scale encoding check:** Verified exact construction, polynomial bit-size, and $p(\theta^*) \ge \frac{1}{16}$ on $k = 200$ ($n = 202$ actions, $5$ types/action, $[0, 1]$-normalized; total encoding size $405{,}663$ bits).

**Execution result (`PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 verify.py`, exit code `0`, runtime `79.39s`):**
- Section 1: 5/5 `3SAT -> Exact-Subset-Sum` formulas verified (exact 1-to-1 bijection).
- Section 2: 19/19 instances across $k \in \{1, 2, 3\}$ ($25$ to $625$ states) verified with exact full-LP primal-dual certificates, $[0, 1]$-normalization, uniform $5$-type padding ($k \le 2$), and all intermediate lemma bounds.
- Section 3: 4/4 direct unreduced full-LP optimal-face uniqueness checks on $k = 1$ ($75$ variables, $31$ constraints) confirmed $\min \varphi_0(\theta^*) = \max \varphi_0(\theta^*) \in \{0, 1\}$.
- Section 4: 2/2 $k = 4$ instances (`a=[2, 3, 5, 7], T=10, K in {2, 3}`, $n = 6$ actions, $3{,}125$ states, $30$ full IC constraints, $p(\theta^*) = \frac{2401}{32768} \approx 0.0733$) verified with exact full-LP primal-dual certificates (`phi_0*(theta*) = 1` for $K = 2$ YES, `0` for $K = 3$ NO).
- Section 5: Large-scale $k = 200$ ($n = 202$ actions, $5$ types/action, $[0, 1]$-normalized) encoding check verified (`405663` total bits, $p(\theta^*) \ge \frac{1}{16}$).

---

## 6. Honest Scope and Open Gaps

1. **Conditional complexity assumptions (intrinsic to hardness results):** Like all complexity-theoretic impossibilities in algorithmic economics, Theorems 1–3 rule out polynomial-time exact (or weakly-polynomial approximate) on-the-fly persuasion samplers conditional on standard separations ($\mathrm{P} \neq \mathrm{PP}$, $\mathrm{P} \neq \mathrm{NP}$, $\mathrm{FP} \neq \#\mathrm{P}$ for exact samplers; $\mathrm{PP} \not\subseteq \mathrm{BPP}$ for randomized prior-average TV-close or weakly-polynomial bicriteria samplers). An unconditional disproof would separate $\mathrm{P}$ from $\mathrm{NP}$ and $\mathrm{PP}$.
2. **Binary vs. unary encoding (strong hardness open):** In accordance with `specs/206.md` ("explicit finite rational marginals ... Runtime is polynomial in the encoded input size"), all rational probabilities and payoffs in our reduction are binary-encoded rationals of bit-length $O(k \log k + \log A)$. Whether exact on-the-fly optimal persuasion remains hard under *unary* payoff/probability bounds (i.e., when every rational numerator and denominator is bounded by $\mathrm{poly}(n)$, ruling out pseudo-polynomial dynamic programming) is **not** resolved by our Subset-Sum-based reduction and remains an open frontier.
3. **Contrast with tractable regimes:** Our results sharply delineate the exact boundary between tractable and intractable independent-action Bayesian persuasion:
   - *I.I.D. actions* ($p_1 = \dots = p_n$ with identical payoff tables): polynomial-time exact persuasion is achievable (Dughmi–Xu 2016/2019).
   - *Independent non-identical actions with $1/\mathrm{poly}(n)$ bicriteria error*: polynomial-time $\mathrm{poly}(n, m, 1/\epsilon)$ bicriteria FPTAS exists (Dughmi–Xu 2016/2019).
   - *Independent non-identical actions with exact persuasion and optimality (FE-206)*, or even $\mathrm{poly}(|I|, \log(1/\epsilon))$ bicriteria approximation, or constant-TV approximation to an exact optimal policy: `PP`-hard and `#P`-hard (Theorems 1–3).
