# FE-206 Blind Reader Response

## 1. Problem Formulation, Negative Resolution Across Sampler Regimes, and Relation to Dughmi–Xu

### Problem formulation
- **Inputs:** An instance $I$ specifies a finite action set $A = \{0, 1, \dots, n - 1\}$ for a single Bayesian receiver. For each action $i \in A$, the input explicitly lists in binary a finite type space $\Theta_i$, a strictly positive rational marginal distribution $p_i \in \Delta(\Theta_i)$ (so $p_i(\theta_i) > 0$ for all $\theta_i \in \Theta_i$), and rational receiver and sender payoffs $(r_i(\theta_i), s_i(\theta_i)) \in \mathbb{Q}^2$ for each $\theta_i \in \Theta_i$. Types are mutually independent across actions, inducing the strictly positive product prior
  $$p(\theta) := \prod_{i=0}^{n-1} p_i(\theta_i) > 0 \qquad \text{on } \Theta := \prod_{i=0}^{n-1} \Theta_i.$$
  The input size $|I|$ is the binary encoding length of these per-action marginals and payoffs (polynomial in $n$, $\max_i |\Theta_i|$, and the rational bit-lengths, whereas $|\Theta|$ is exponential in $n$).
- **Exact persuasiveness (obedience):** Observing the realized profile $\theta \in \Theta$, the sender recommends an action according to a policy $\varphi : \Theta \to \Delta(A)$ ($\varphi_i(\theta) \ge 0$, $\sum_{i \in A} \varphi_i(\theta) = 1$). The policy $\varphi$ is **exactly persuasive** if, for every action $i \in A$ recommended with positive ex ante probability $\sum_{\theta \in \Theta} p(\theta)\varphi_i(\theta) > 0$, following recommendation $i$ maximizes the receiver's conditional expected payoff:
  $$\mathbb{E}\bigl[r_i(\theta_i) \mid a = i\bigr] \ge \mathbb{E}\bigl[r_j(\theta_j) \mid a = i\bigr] \qquad \forall j \in A.$$
  Clearing the positive denominator $\sum_{\theta} p(\theta)\varphi_i(\theta)$ (and noting that the inequality holds trivially as $0 \ge 0$ when $\sum_\theta p(\theta)\varphi_i(\theta) = 0$), this is equivalent to the $n(n-1)$ linear incentive-compatibility (IC) constraints
  $$\sum_{\theta \in \Theta} p(\theta)\varphi_i(\theta)\bigl(r_i(\theta_i) - r_j(\theta_j)\bigr) \ge 0 \qquad \forall i, j \in A.$$
- **Optimality criterion:** A persuasive policy $\varphi$ is **exactly optimal** if it maximizes the sender's ex ante expected payoff
  $$V(\varphi) := \sum_{\theta \in \Theta} p(\theta) \sum_{i \in A} \varphi_i(\theta) s_i(\theta_i)$$
  over all persuasive policies, achieving $V(\varphi) = \mathrm{OPT}(I)$.
- **On-the-fly randomized sampling convention:** A polynomial-time randomized on-the-fly sampler $\mathcal{A}(I, \theta)$ takes the prior description $I$ and a realized profile $\theta \in \Theta$ and outputs a random action in $A$ in time $\mathrm{poly}(|I|)$ (either directly in one stage or after a randomized preprocessing stage). Its conditional output distributions across all profiles,
  $$\varphi_i(\theta) := \Pr\bigl[\mathcal{A}(I, \theta) = i\bigr],$$
  must implement a **single** exact optimal persuasive policy $\varphi$ for each prior $I$, even implicitly without outputting $\mathrm{OPT}(I)$ or the reduced form.

### Exact negative resolution across all four sampler regimes
The answer to FE-206 is **No (disproof)**: exact on-the-fly optimal Bayesian persuasion with independent non-identical actions is **$\mathrm{PP}$-hard and $\#\mathrm{P}$-hard**, even restricted to $[0, 1]$-normalized rational payoffs and at most $5$ types per action (or uniformly $5$ types per action):
1. **Worst-case polynomial-time exact sampler** (deterministic or finite-precision randomized, single-stage or two-stage randomized preprocessing): implies **$\mathrm{P} = \mathrm{PP}$** (hence $\mathrm{P} = \mathrm{NP} = \mathrm{PH}$ by Toda's theorem) and **$\mathrm{FP} = \#\mathrm{P}$**.
2. **Expected polynomial-time (Las Vegas) exact sampler:** implies **$\mathrm{PP} \subseteq \mathrm{ZPP}$** (hence $\mathrm{PH} \subseteq \mathrm{BPP}$) and **$\#\mathrm{P} \subseteq \mathrm{FZPP}$** (via Markov cutoff at $2T$).
3. **Prior-average TV-close sampler:** any polynomial-time sampler whose implemented policy $\hat{\varphi}$ satisfies
   $$\mathbb{E}_{\theta \sim p}\bigl[d_{\mathrm{TV}}\bigl(\hat{\varphi}(\cdot \mid \theta), \varphi^*(\cdot \mid \theta)\bigr)\bigr] \le \frac{1}{32} - \frac{1}{q(|I|)}$$
   for some exact optimal policy $\varphi^*$ and polynomial $q$—even if queried solely on random prior draws $\theta \sim p$—implies **$\mathrm{PP} \subseteq \mathrm{BPP}$** (hence $\mathrm{PH} \subseteq \mathrm{BPP}$) and **$\#\mathrm{P} \subseteq \mathrm{FBPP}$**.
4. **Weakly-polynomial bicriteria approximate sampler:** any sampler implementing an ex ante $\epsilon$-persuasive, $\epsilon$-optimal policy in time $\mathrm{poly}(|I|, \log(1/\epsilon))$ implies **$\mathrm{PP} \subseteq \mathrm{BPP}$** and **$\#\mathrm{P} \subseteq \mathrm{FBPP}$**.

### Relation to Dughmi–Xu (STOC 2016 / SICOMP 2019)
- **Why `#P`-hardness of computing $\mathrm{OPT}(I)$ did not already settle implicit sampling:** Computing the *scalar ex ante value* $\mathrm{OPT}(I)$ requires aggregating payoffs over exponentially many profiles $\theta \in \Theta$, which can be `#P`-hard even when sampling an optimal action given $\theta$ is trivial. For example, a simple fixed threshold policy can be evaluated/sampled on the fly in $O(k)$ time per realized $\theta$, even while its ex ante expectation $\mathbb{E}_{\theta \sim p}[s(\theta)\varphi(\theta)]$ is `#P`-hard to compute. Settling implicit sampling therefore requires forcing the `#P`/`PP`-hard counting decision directly into the pointwise action probability $\varphi^*_0(\theta^*)$ on a distinguished profile $\theta^*$ simultaneously across all optimal policies.
- **Why FE-206 is completely consistent with Dughmi–Xu's $\mathrm{poly}(|I|, 1/\epsilon)$ bicriteria FPTAS:** In Theorem 3, the bicriteria separation threshold decays exponentially in $k$:
  $$\tau(k, A) = \frac{1}{64 \cdot 10^{16} k^2 A^5 (8k)^k} = \Theta\!\left(k^{-2} A^{-5} (8k)^{-k}\right),$$
  with $\epsilon = \frac{\tau(k, A)}{2105 k A}$. A $\mathrm{poly}(|I|, 1/\epsilon)$ bicriteria FPTAS takes $\mathrm{poly}(|I|, 1/\epsilon) = \Omega((8k)^k A^5)$ — i.e., **exponential time** — to reach accuracy $\epsilon \sim \tau$, so it cannot decide $\mathrm{PP}$ in polynomial time and is entirely consistent with FE-206. By contrast, $\log_2(1/\epsilon) = O(k\log k + \log A) = \mathrm{poly}(|I|)$, which is why a **weakly-polynomial** $\mathrm{poly}(|I|, \log(1/\epsilon))$ bicriteria sampler is impossible unless $\mathrm{PP} \subseteq \mathrm{BPP}$.

---

## 2. Action-$0$ LP Reduction, Lagrangian Dual, and Optimal-Face Pinning (Lemma 1)

### Setup and reduction to $\text{(R-LP)}$
Assume $s_0(\theta_0) > 0$ for all $\theta_0 \in \Theta_0$ and $s_j(\theta_j) = 0$ for all $j \in \{1, \dots, n - 1\}$ and $\theta_j \in \Theta_j$. Define the reduced action-$0$ linear program:
$$\mathrm{OPT}_{\mathrm{red}} := \max_{\varphi_0 : \Theta \to [0, 1]} \mathbb{E}_{\theta \sim p}\bigl[s_0(\theta_0)\varphi_0(\theta)\bigr] \quad\text{s.t.}\quad \mathbb{E}_{\theta \sim p}\bigl[\varphi_0(\theta)\bigl(r_0(\theta_0) - r_j(\theta_j)\bigr)\bigr] \ge 0 \;\;\forall j \in \{1, \dots, n - 1\}. \tag{R-LP}$$

- **$\mathrm{OPT}(I) \le \mathrm{OPT}_{\mathrm{red}}$:** For any full persuasive policy $\varphi : \Theta \to \Delta(A)$, since $s_j \equiv 0$ for $j \ge 1$, its sender utility is $V(\varphi) = \mathbb{E}_{\theta \sim p}[s_0(\theta_0)\varphi_0(\theta)]$, and its coordinate $\varphi_0 : \Theta \to [0, 1]$ satisfies the action-$0$ IC inequalities of $\text{(R-LP)}$. Hence $\mathrm{OPT}(I) \le \mathrm{OPT}_{\mathrm{red}}$.
- **Completion of any feasible $\varphi_0$ to a full exact persuasive policy $\tilde{\varphi}$ ($\mathrm{OPT}(I) \ge \mathrm{OPT}_{\mathrm{red}}$):** Given any $\text{(R-LP)}$-feasible $\varphi_0 : \Theta \to [0, 1]$:
  1. **Raise $\varphi_0$ on states where action $0$ is pointwise receiver-optimal:** Set
     $$\tilde{\varphi}_0(\theta) := \begin{cases} 1 & \text{if } r_0(\theta_0) \ge \max_{j \ge 1} r_j(\theta_j), \\ \varphi_0(\theta) & \text{otherwise.} \end{cases}$$
     - *No loss in sender utility:* Because $\tilde{\varphi}_0(\theta) \ge \varphi_0(\theta)$ pointwise and $s_0(\theta_0) > 0$ everywhere, $\mathbb{E}[s_0 \tilde{\varphi}_0] \ge \mathbb{E}[s_0 \varphi_0]$.
     - *Preservation of action-$0$ obedience:* Whenever $\tilde{\varphi}_0(\theta) > \varphi_0(\theta)$, we have $r_0(\theta_0) \ge \max_{j \ge 1} r_j(\theta_j)$, so $r_0(\theta_0) - r_j(\theta_j) \ge 0$ for all $j \ge 1$. Adding the nonnegative terms $p(\theta)(\tilde{\varphi}_0(\theta) - \varphi_0(\theta))(r_0(\theta_0) - r_j(\theta_j)) \ge 0$ preserves all $n - 1$ action-$0$ IC inequalities: $\mathbb{E}[\tilde{\varphi}_0(r_0 - r_j)] \ge \mathbb{E}[\varphi_0(r_0 - r_j)] \ge 0$.
  2. **Route all remaining mass deterministically to a best non-zero action:** For each $\theta \in \Theta$, select $j^*(\theta) \in \arg\max_{j \ge 1} r_j(\theta_j)$ and define
     $$\tilde{\varphi}_i(\theta) := \begin{cases} 1 - \tilde{\varphi}_0(\theta) & \text{if } i = j^*(\theta), \\ 0 & \text{if } i \in \{1, \dots, n - 1\} \setminus \{j^*(\theta)\}. \end{cases}$$
     - *Valid distribution:* Clearly $\tilde{\varphi}(\theta) \in \Delta(A)$ for every $\theta$.
     - *Obedience for every action $i \ge 1$:* If $\tilde{\varphi}_i(\theta) > 0$ for some $i \ge 1$, then necessarily $\tilde{\varphi}_0(\theta) < 1$ and $i = j^*(\theta)$. By Step 1, $\tilde{\varphi}_0(\theta) < 1$ implies $r_0(\theta_0) < \max_{j \ge 1} r_j(\theta_j) = r_i(\theta_i)$; combined with $r_i(\theta_i) = \max_{j \ge 1} r_j(\theta_j)$, this gives $r_i(\theta_i) \ge r_\ell(\theta_\ell)$ **pointwise** for every $\ell \in A$. Hence every summand $p(\theta)\tilde{\varphi}_i(\theta)(r_i(\theta_i) - r_\ell(\theta_\ell))$ is nonnegative, proving $\sum_{\theta} p(\theta)\tilde{\varphi}_i(\theta)(r_i(\theta_i) - r_\ell(\theta_\ell)) \ge 0$ for all $i \ge 1$ and $\ell \in A$.
     - *Sender payoff:* $V(\tilde{\varphi}) = \mathbb{E}[s_0 \tilde{\varphi}_0] \ge \mathbb{E}[s_0 \varphi_0]$.
  Taking the supremum over $\text{(R-LP)}$-feasible $\varphi_0$ proves $\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}}$. Consequently, **every** exact optimal full persuasive policy $\varphi^*$ satisfies $V(\varphi^*) = \mathbb{E}[s_0 \varphi^*_0] = \mathrm{OPT}_{\mathrm{red}}$ and its coordinate $\varphi^*_0$ is $\text{(R-LP)}$-optimal.

### Lagrangian dual $\text{(D-LP)}$ and virtual value
Assigning Lagrange multipliers $\lambda = (\lambda_1, \dots, \lambda_{n-1}) \in \mathbb{R}_{\ge 0}^{n-1}$ to the $n - 1$ constraints of $\text{(R-LP)}$, the Lagrangian is
$$\mathcal{L}(\varphi_0, \lambda) = \mathbb{E}_{\theta \sim p}\!\left[\varphi_0(\theta)\left(s_0(\theta_0) + \sum_{j=1}^{n-1} \lambda_j\bigl(r_0(\theta_0) - r_j(\theta_j)\bigr)\right)\right] = \mathbb{E}_{\theta \sim p}\bigl[\varphi_0(\theta)\, w_0(\theta; \lambda)\bigr],$$
where the **virtual value** is
$$w_0(\theta; \lambda) := s_0(\theta_0) + \sum_{j=1}^{n-1} \lambda_j\bigl(r_0(\theta_0) - r_j(\theta_j)\bigr).$$
Maximizing $\mathcal{L}(\varphi_0, \lambda)$ pointwise over $\varphi_0(\theta) \in [0, 1]$ yields the Lagrangian dual
$$\min_{\lambda \in \mathbb{R}_{\ge 0}^{n-1}} g(\lambda), \qquad g(\lambda) := \mathbb{E}_{\theta \sim p}\bigl[(w_0(\theta; \lambda))_+\bigr]. \tag{D-LP}$$

### Optimal-face pinning despite arbitrary LP degeneracy
Under Slater's condition and compact primal feasibility, strong duality $\mathrm{OPT}(I) = \mathrm{OPT}_{\mathrm{red}} = g(\lambda^*)$ holds for every optimal dual $\lambda^* \in \mathbb{R}_{\ge 0}^{n-1}$. For **any** exact optimal persuasive policy $\varphi^*$ (whose projection $\varphi^*_0$ is $\text{(R-LP)}$-optimal) and **any** optimal dual $\lambda^*$, the zero duality gap decomposes as a sum of nonnegative terms:
$$0 = g(\lambda^*) - \mathbb{E}_{\theta \sim p}\bigl[s_0(\theta_0)\varphi^*_0(\theta)\bigr] = \sum_{\theta \in \Theta} p(\theta)\Bigl[(w_0(\theta; \lambda^*))_+ - \varphi^*_0(\theta)\, w_0(\theta; \lambda^*)\Bigr] + \sum_{j=1}^{n-1} \lambda^*_j\, \mathbb{E}_{\theta \sim p}\!\bigl[\varphi^*_0(\theta)(r_0(\theta_0) - r_j(\theta_j))\bigr].$$
Indeed, for each $\theta \in \Theta$, $\varphi^*_0(\theta) \in [0, 1]$ implies $(w_0(\theta; \lambda^*))_+ - \varphi^*_0(\theta) w_0(\theta; \lambda^*) \ge 0$, and for each $j$, $\lambda^*_j \ge 0$ and $\text{(R-LP)}$-feasibility imply $\lambda^*_j \mathbb{E}[\varphi^*_0(r_0 - r_j)] \ge 0$. Hence **every** term in both sums must vanish:
1. $\lambda^*_j > 0 \implies \mathbb{E}[\varphi^*_0(r_0 - r_j)] = 0$.
2. For every $\theta \in \Theta$, $p(\theta)\bigl[(w_0(\theta; \lambda^*))_+ - \varphi^*_0(\theta) w_0(\theta; \lambda^*)\bigr] = 0$.

Because the prior is strictly positive everywhere ($p(\theta) > 0$ for all $\theta \in \Theta$), dividing by $p(\theta)$ enforces pointwise complementary slackness at **every** profile $\theta$:
$$w_0(\theta; \lambda^*) > 0 \implies (1 - \varphi^*_0(\theta)) w_0(\theta; \lambda^*) = 0 \implies \varphi^*_0(\theta) = 1,$$
$$w_0(\theta; \lambda^*) < 0 \implies -\varphi^*_0(\theta) w_0(\theta; \lambda^*) = 0 \implies \varphi^*_0(\theta) = 0.$$
Crucially, this identity applies simultaneously to **every** optimal primal policy $\varphi^*$ paired with the **same** fixed optimal dual $\lambda^*$. Therefore, even if the primal optimal face has high dimension (degeneracy on profiles with $w_0(\theta; \lambda^*) = 0$ or tie-breaking among non-zero actions) and even if the dual optimal set is non-unique, certifying a strict sign of $w_0(\theta^*; \lambda^*)$ for *any* optimal dual $\lambda^*$ uniquely pins $\varphi^*_0(\theta^*) \in \{0, 1\}$ identically across the **entire** primal optimal face.

---

## 3. The $(k + 2)$-Action Construction and Lemmas 2–3

### Construction $I(a_1, \dots, a_k; T, K)$, normalization, and encoding size
Given positive integers $a_1, \dots, a_k \ge 1$ ($k \ge 1$, $A := \sum_{j=1}^k a_j \ge 1$, binary input length $L := \sum_{j=1}^k \lceil \log_2(a_j + 1) \rceil$), $0 \le T \le A$, and $1 \le K \le 2^k$, let $N_=(a, T) := \#\{x \in \{0, 1\}^k : \sum_{j=1}^k a_j x_j = T\}$ and $N_\le(t) := \#\{x \in \{0, 1\}^k : \sum_{j=1}^k a_j x_j \le t\}$, so $N_=(a, T) = N_\le(T) - N_\le(T - 1)$. Set the exact rational parameters:
$$q := \frac{1}{8k}, \quad P_{\mathrm{unit}} := q^k = \frac{1}{(8k)^k}, \quad P_{\mathrm{non2}} := (1 - q)^k \ge \frac{7}{8}, \quad P_{\mathrm{slack}} := P_{\mathrm{non2}} - (2q)^k,$$
$$\varepsilon := \frac{P_{\mathrm{unit}}}{1000} \le \frac{1}{8000}, \quad M := 10^9 k^2 A^4, \quad r_{k+1} := -100 A + \varepsilon, \quad B_{\mathrm{anchor}} := (100 A + 1 - \varepsilon)\frac{P_{\mathrm{unit}}(K - \tfrac{1}{2})}{P_{\mathrm{non2}}} < 30 A,$$
where Bernoulli's inequality gives $(1 - q)^{k-1} \ge P_{\mathrm{non2}} \ge 1 - kq = \frac{7}{8}$ and $(1 - 4q)^k = (1 - \frac{1}{2k})^k \ge \frac{1}{2}$, and $\frac{P_{\mathrm{unit}}(K - 1/2)}{P_{\mathrm{non2}}} = \frac{K - 1/2}{(8k-1)^k} < (\frac{2}{7})^k \le \frac{2}{7}$ gives $0 < B_{\mathrm{anchor}} < \frac{202}{7} A < 30 A$.

Define $n = k + 2$ actions:
- **Action $0$** ($\Theta_0 = \{\mathrm{pin}, \mathrm{normal}_+, \mathrm{normal}_-, \mathrm{anchor}, \mathrm{probe}\}$, $5$ types):
  - $\mathrm{pin}$: $p_0 = \frac{1}{2}$, $r_0 = -100 A + \varepsilon$, $s_0 = M$;
  - $\mathrm{normal}_+$: $p_0 = \frac{1}{8}$, $r_0 = 1$, $s_0 = T + \frac{1}{2}$;
  - $\mathrm{normal}_-$: $p_0 = \frac{1}{8}$, $r_0 = -200 A - 1 + 2\varepsilon$, $s_0 = (200 A + 2 - 2\varepsilon)A + T - \frac{1}{2}$ (note $s_0 > 200$);
  - $\mathrm{anchor}$: $p_0 = \frac{1}{8}$, $r_0 = -100 A + \varepsilon - B_{\mathrm{anchor}}$, $s_0 = 300 A^2$;
  - $\mathrm{probe}$: $p_0 = \frac{1}{8}$, $r_0 = -100 A$, $s_0 = \frac{\varepsilon}{10000 A}$.
- **Actions $j \in \{1, \dots, k\}$** ($\Theta_j = \{-2, -1, 0, 1, 2\}$, $5$ types each, all $s_j \equiv 0$):
  - type $-2$: $p_j = q$, $r_j = -10000 k A$;
  - type $-1$: $p_j = 1 - 4q$, $r_j = -100 A$;
  - type $0$: $p_j = q$, $r_j = 1$;
  - type $1$: $p_j = q$, $r_j = 2$;
  - type $2$: $p_j = q$, $r_j = M / a_j$.
- **Action $k + 1$:** $1$ deterministic type $\{0\}$ with $p_{k+1}(0) = 1$, $r_{k+1}(0) = -100 A + \varepsilon$, $s_{k+1}(0) = 0$. (To obtain uniformly $5$ types per action, split action $k + 1$ into $5$ identical types of probability $\frac{1}{5}$; the probe profile becomes the $5$-profile event $\Theta^* = \{\mathrm{probe}\} \times \{-1\}^k \times \Theta_{k+1}$ with identical payoffs, virtual value, and aggregate probability $\ge \frac{1}{16}$.)

- **Probe profile $\theta^*$:** $\theta^* := (\mathrm{probe}, -1, \dots, -1, 0)$ has constant ex ante probability
  $$p(\theta^*) = \frac{1}{8}(1 - 4q)^k = \frac{1}{8}\!\left(1 - \frac{1}{2k}\right)^k \ge \frac{1}{16}.$$
- **$[0, 1]$-normalization:** Every $s_0 > 0$, $s_j \equiv 0$ ($j \ge 1$), $s_i \in [0, M]$, and $r_i \in [-10000 k A, M]$. The positive affine rescaling
  $$\tilde{s}_i := \frac{s_i}{D_s}, \qquad \tilde{r}_i := \frac{r_i + 10000 k A}{D_r}, \qquad D_s := M, \quad D_r := M + 10000 k A \quad \Bigl(1 < \frac{D_r}{D_s} < 2\Bigr)$$
  produces an instance $\tilde{I}$ with all payoffs in $[0, 1] \cap \mathbb{Q}$. Because positive affine rescaling of $r$ scales all IC constraints by $1/D_r > 0$ and scaling $s$ by $1/D_s > 0$ preserves objective ordering, $\tilde{I}$ has the **exact same** persuasive polytope and optimal policy face as $I$, with dual multipliers and virtual values scaling as $\tilde{\lambda}^* = \frac{D_r}{D_s}\lambda^*$ and $\tilde{w}_0 = \frac{1}{D_s} w_0$.
- **Polynomial binary encoding size:** All numerators and denominators (including $(8k)^k$, $(8k-1)^k$, $M$, $A$, $T$, $K$) have binary bit-length $O(k\log k + L)$ across at most $5(k + 2)$ total types, so $|I|, |\tilde{I}| = O(k(k\log k + L)) = \mathrm{poly}(k, L)$.

### Lemma 2: $M$-independent a priori dual bounds
Let $\mathcal{N} := \{-2, -1, 0, 1\}^k$ (the non-type-$2$ event, of probability $P_{\mathrm{non2}} \ge \frac{7}{8}$), and define the Slater policy $\varphi^{\mathrm{slater}}_0(\theta) := \mathbf{1}(\theta_0 \in \{\mathrm{pin}, \mathrm{normal}_+\} \wedge \theta_{-0} \in \mathcal{N})$.
1. **Strict primal slacks (independent of $M$):**
   - For action $k + 1$: $r_0(\mathrm{pin}) - r_{k+1} = 0$ and $r_0(\mathrm{normal}_+) - r_{k+1} = 100 A + 1 - \varepsilon$, so
     $$\mathrm{slack}_{k+1} = \frac{1}{8} P_{\mathrm{non2}}(100 A + 1 - \varepsilon) \ge \frac{7}{64}(100 A + 1 - \varepsilon) > 10 A.$$
   - For each $j \in \{1, \dots, k\}$: the coordinates $\ell \neq j$ lie in $\{-2, -1, 0, 1\}$ with probability $(1 - q)^{k-1} \ge \frac{7}{8}$, while coordinate $j$ contributes
     $$S_{\mathrm{pin}, j} = \sum_{t \in \{-2, -1, 0, 1\}} p_j(t)\bigl(r_0(\mathrm{pin}) - r_j(t)\bigr) = \frac{1}{8k}(10000 k A - 100 A + \varepsilon) + (1 - 4q)\varepsilon - \frac{1}{8k}(200 A + 3 - 2\varepsilon) > 1212 A,$$
     and $S_{\mathrm{norm}+, j} > S_{\mathrm{pin}, j} > 0$ (since $r_0(\mathrm{normal}_+) = 1 > r_0(\mathrm{pin})$). Hence
     $$\mathrm{slack}_j = (1 - q)^{k-1}\!\left(\frac{1}{2} S_{\mathrm{pin}, j} + \frac{1}{8} S_{\mathrm{norm}+, j}\right) > \frac{7}{16} \cdot 1212 A > 500 A.$$
   This also certifies Slater's condition, establishing strong duality for $\text{(R-LP)}$/$\text{(D-LP)}$.
2. **Comparison dual $\bar{\lambda} := (a_1, \dots, a_k, 0)$ and pointwise $M$-cancellation:** Evaluate $\Delta(\theta) := (w_0(\theta; \bar{\lambda}))_+ - s_0(\theta_0)\varphi^{\mathrm{slater}}_0(\theta)$ across all profiles:
   - On $\{\mathrm{pin}, \mathcal{N}\}$: $w_0(\theta; \bar{\lambda}) = M + \sum_{j=1}^k a_j(r_0(\mathrm{pin}) - r_j(\theta_j)) > 0$ and $s_0\varphi^{\mathrm{slater}}_0 = M$, so $M$ cancels identically, leaving $\Delta(\theta) = \sum_j a_j(r_0(\mathrm{pin}) - r_j(\theta_j)) \le 10000 k A^2$.
   - On single-type-$2$ $\mathrm{pin}$ states ($\theta_{j_0} = 2$, $\theta_\ell \neq 2$ for $\ell \neq j_0$): $s_0 - \bar{\lambda}_{j_0} r_{j_0}(2) = M - a_{j_0}(M/a_{j_0}) = 0$, so $M$ again cancels identically, leaving only non-$M$ terms ($\le 10000 k A^2$).
   - On $\mathrm{pin}$ states with $\ge 2$ type-$2$ coordinates: the $M$-part is $M - (\#\text{type-}2)M \le -M$, which overwhelms all non-$M$ terms, giving $w_0(\theta; \bar{\lambda}) < 0$ and $\Delta(\theta) = 0$.
   - On all non-$\mathrm{pin}$ states with $\ge 1$ type-$2$ coordinate: $s_0$ has no $M$ term while the type-$2$ coordinate contributes $-a_j(M/a_j) = -M$, again forcing $w_0(\theta; \bar{\lambda}) < 0$ and $\Delta(\theta) = 0$.
   - On non-$\mathrm{pin}$ states in $\mathcal{N}$: no $M$ terms occur at all.
   Consequently, $\Delta(\theta) \le 10300 k A^2$ pointwise, completely independently of $M$.
3. **Weak duality:** For any optimal dual $\lambda^* \in \mathbb{R}_{\ge 0}^{k+1}$, feasibility of $\varphi^{\mathrm{slater}}_0$ gives $g(\lambda^*) \ge \mathcal{L}(\varphi^{\mathrm{slater}}_0, \lambda^*) = \mathbb{E}[s_0 \varphi^{\mathrm{slater}}_0] + \sum_{j=1}^{k+1} \lambda^*_j \mathrm{slack}_j$, while dual optimality gives $g(\lambda^*) \le g(\bar{\lambda})$. Therefore:
   $$500 A \sum_{j=1}^k \lambda^*_j + 10 A \lambda^*_{k+1} \le g(\lambda^*) - \mathbb{E}\bigl[s_0 \varphi^{\mathrm{slater}}_0\bigr] \le g(\bar{\lambda}) - \mathbb{E}\bigl[s_0 \varphi^{\mathrm{slater}}_0\bigr] = \mathbb{E}[\Delta(\theta)] \le 10300 k A^2.$$
   Dividing by $500 A$ and $10 A$ yields the **$M$-independent bounds**
   $$\sum_{j=1}^k \lambda^*_j < 21 k A \qquad\text{and}\qquad \lambda^*_{k+1} \le 1030 k A.$$

### Lemma 3: Dual pinning and non-$\mathrm{pin}$ type-$2$ kill
Set $E_{\mathrm{pin}} := 210000 k^2 A^2$. With $M = 10^9 k^2 A^4$,
$$\frac{E_{\mathrm{pin}}}{M} = \frac{210000 k^2 A^2}{10^9 k^2 A^4} = \frac{21}{100000 A^2} < \frac{1}{1000}.$$
On the single-type-$2$ pin event $C_j := \{\theta : \theta_0 = \mathrm{pin},\; \theta_j = 2,\; \theta_\ell \neq 2 \;\forall \ell \neq j\}$ (which has probability $p(C_j) = \frac{1}{2}q(1-q)^{k-1} \ge \frac{7}{128 k}$), $r_0(\mathrm{pin}) - r_{k+1} = 0$ eliminates $\lambda^*_{k+1}$ identically, leaving
$$w_0(\theta; \lambda^*) = M\!\left(1 - \frac{\lambda^*_j}{a_j}\right) + \bigl(\text{non-}M\text{ terms}\bigr),$$
where by Lemma 2 the non-$M$ terms have total magnitude strictly less than $10000 k A \sum_{\ell=1}^k \lambda^*_\ell < 10000 k A \cdot 21 k A = E_{\mathrm{pin}}$. Three steps then pin $\lambda^*_j$:
1. **Lower bound ($\lambda^*_j \ge a_j(1 - E_{\mathrm{pin}}/M)$):** If $\lambda^*_j < a_j(1 - E_{\mathrm{pin}}/M)$, then $M(1 - \lambda^*_j/a_j) > E_{\mathrm{pin}}$, so $w_0(\theta; \lambda^*) > 0$ and complementary slackness forces $\varphi^*_0(\theta) = 1$ on all of $C_j$. Since $r_0(\theta_0) - r_j(2) < 0$ everywhere on $\{\theta_j = 2\}$, $C_j$ alone contributes $< -p(C_j)(M/a_j) \le -\frac{7 M}{128 k A}$ to $\mathbb{E}[\varphi^*_0(r_0 - r_j)]$, which swamps the $+10001 k A$ maximum possible positive contribution from $\{\theta_j \neq 2\}$ and violates primal feasibility. Thus $\lambda^*_j \ge a_j(1 - E_{\mathrm{pin}}/M) > \frac{999}{1000} a_j$.
2. **Non-$\mathrm{pin}$ type-$2$ kill:** For every profile $\theta$ with $\theta_0 \neq \mathrm{pin}$ and some $\theta_j = 2$, $s_0(\theta_0)$ has no $M$ term, whereas Step 1 gives a $-\lambda^*_j(M/a_j) < -\frac{999}{1000} M$ term that overwhelms all non-$M$ terms ($< 315000 k^2 A^2$ by Lemma 2). Thus $w_0(\theta; \lambda^*) < 0$, and complementary slackness forces $\varphi^*_0(\theta) = 0$.
3. **Upper bound ($\lambda^*_j \le a_j(1 + E_{\mathrm{pin}}/M)$):** If $\lambda^*_j > a_j(1 + E_{\mathrm{pin}}/M)$, then $\varphi^*_0(\theta) = 0$ on *every* state with $\theta_j = 2$: on non-$\mathrm{pin}$ states by Step 2, on $C_j$ because $M(1 - \lambda^*_j/a_j) < -E_{\mathrm{pin}}$ forces $w_0 < 0$, and on multi-type-$2$ $\mathrm{pin}$ states because Step 1 yields an $M$-coefficient $< 1 - 1 - \frac{999}{1000} = -\frac{999}{1000}$, forcing $w_0 < 0$. Meanwhile, on $\{\mathrm{pin}, \mathcal{N}\}$ there are no type-$2$ coordinates, so $w_0 > M - 2142 k A^2 > 0 \implies \varphi^*_0 = 1$, contributing $> 500 A$ to $\mathbb{E}[\varphi^*_0(r_0 - r_j)]$, while the remaining four $\theta_0$-types on $\mathcal{N}$ can subtract at most $(13 + \frac{1}{8} + 26 + 16.5 + 4) A$. Thus $\mathbb{E}[\varphi^*_0(r_0 - r_j)] > 440 A > 0$, contradicting complementary slackness since $\lambda^*_j > 0$.

Combining Steps 1 and 3 gives the dual pinning bounds
$$|\lambda^*_j - a_j| \le a_j \frac{E_{\mathrm{pin}}}{M} = \frac{21 a_j}{100000 A^2} \quad \forall j \in \{1, \dots, k\}, \qquad \sum_{j=1}^k |\lambda^*_j - a_j| \le \frac{21}{100000 A}.$$

---

## 4. Sharp Phase Transition of $\lambda^*_{k+1}$ at $\theta^*$ (Lemma 4)

### Exact virtual-value identities and mechanisms (i)–(iii)
Using $1 - r_j(x_j) = -x_j$ for Boolean vectors $x \in \{0, 1\}^k$ and $r_0(\mathrm{normal}_-) - r_j(\theta_j) = -(200 A + 2 - 2\varepsilon) + (1 - r_j(\theta_j))$, the virtual value satisfies:
$$w_0(\mathrm{normal}_+, \theta_{-0}; \lambda^*) = T + \tfrac{1}{2} + \lambda^*_{k+1}(100 A + 1 - \varepsilon) + \sum_{j=1}^k \lambda^*_j(1 - r_j(\theta_j)), \tag{2}$$
$$w_0(\mathrm{normal}_-, \theta_{-0}; \lambda^*) = T - \tfrac{1}{2} - \lambda^*_{k+1}(100 A + 1 - \varepsilon) + (200 A + 2 - 2\varepsilon)\!\left(A - \sum_{j=1}^k \lambda^*_j\right) + \sum_{j=1}^k \lambda^*_j(1 - r_j(\theta_j)), \tag{3}$$
$$w_0(\theta^*; \lambda^*) = \frac{\varepsilon}{10000 A} - \lambda^*_{k+1}\varepsilon = \varepsilon\!\left(\frac{1}{10000 A} - \lambda^*_{k+1}\right). \tag{4}$$
By Lemma 3, the two pinning-error terms on Boolean profiles $x \in \{0, 1\}^k$ are uniformly tiny:
$$\left|\sum_{j=1}^k (a_j - \lambda^*_j)x_j\right| \le \frac{21}{100000 A} \le 0.00021, \qquad (200 A + 2 - 2\varepsilon)\left|A - \sum_{j=1}^k \lambda^*_j\right| \le 202 A \cdot \frac{21}{100000 A} = 0.04242.$$

- **(i) Cancellation of $P_{\mathrm{slack}}$ and extraction of $N_\le(T) - N_\le(T - 1) = N_=(a, T)$:**
  Consider the contributions of all five $\theta_0$-regions to $\mathbb{E}[\varphi^*_0(r_0 - r_{k+1})]$. On $\mathrm{pin}$, $r_0 - r_{k+1} = 0$; on all non-$\mathrm{pin}$ states outside $\mathcal{N}$, $\varphi^*_0 = 0$ by Lemma 3 Step 2. On $\mathrm{normal}_+$ and $\mathrm{normal}_-$, the prior probabilities are both $\frac{1}{8}$ while $r_0 - r_{k+1} = \pm(100 A + 1 - \varepsilon)$ have **exact opposite signs**. Partitioning $\mathcal{N} = (\mathcal{N} \setminus \{0, 1\}^k) \sqcup \{0, 1\}^k$:
  - On the non-Boolean region $\mathcal{N} \setminus \{0, 1\}^k$ (total mass $P_{\mathrm{slack}} = P_{\mathrm{non2}} - (2q)^k$), at least one coordinate has $\theta_j \in \{-2, -1\}$, giving $1 - r_j(\theta_j) \ge 100 A + 1$ and forcing $\varphi^*_0(\mathrm{normal}_+, \theta_{-0}) = 1$ (for any $\lambda^*_{k+1} \ge 0$) and $\varphi^*_0(\mathrm{normal}_-, \theta_{-0}) = 1$ (whenever $\lambda^*_{k+1} \le \frac{1}{500 A}$). Thus the large $+P_{\mathrm{slack}}$ from $\mathrm{normal}_+$ and $-P_{\mathrm{slack}}$ from $\mathrm{normal}_-$ cancel identically (giving $\ge P_{\mathrm{slack}}(1 - 1) = 0$ in Case YES and $\le P_{\mathrm{slack}}(1 - 1) = 0$ in Case NO).
  - On the Boolean cube $\{0, 1\}^k$ (each $x$ having uniform probability $q^k = P_{\mathrm{unit}}$), the integer-offset half-step expressions $T + \frac{1}{2} - \sum a_j x_j$ in (2) and $T - \frac{1}{2} - \sum a_j x_j$ in (3) split at $T + \frac{1}{2}$ and $T - \frac{1}{2}$ respectively. Thus $\mathrm{normal}_+$ includes all $N_\le(T)$ vectors with $\sum a_j x_j \le T$ (and excludes $\sum a_j x_j \ge T + 1$), whereas $\mathrm{normal}_-$ includes all $N_\le(T - 1)$ vectors with $\sum a_j x_j \le T - 1$ (and excludes $\sum a_j x_j \ge T$). Because of the opposite signs $\pm(100 A + 1 - \varepsilon)$, their net Boolean contribution extracts $\frac{1}{8}(100 A + 1 - \varepsilon)P_{\mathrm{unit}}(N_\le(T) - N_\le(T - 1)) = \frac{1}{8}(100 A + 1 - \varepsilon)P_{\mathrm{unit}} N_=(a, T)$.
- **(ii) Exact threshold offset $-(K - \frac{1}{2})P_{\mathrm{unit}}$ from $\mathrm{anchor}$:**
  On $\mathrm{anchor}$ ($p_0 = \frac{1}{8}$), $r_0 - r_{k+1} = -B_{\mathrm{anchor}} < 0$ with $B_{\mathrm{anchor}} = (100 A + 1 - \varepsilon)\frac{P_{\mathrm{unit}}(K - \frac{1}{2})}{P_{\mathrm{non2}}}$. Since $\varphi^*_0 = 0$ outside $\mathcal{N}$ (Lemma 3 Step 2) and $\Pr[\theta_{-0} \in \mathcal{N}] = P_{\mathrm{non2}}$:
  - Always ($\varphi^*_0 \le 1$ on $\mathrm{anchor} \times \mathcal{N}$), $\mathrm{anchor}$ contributes at least $-\frac{1}{8} P_{\mathrm{non2}} B_{\mathrm{anchor}} = -\frac{1}{8}(100 A + 1 - \varepsilon) P_{\mathrm{unit}}(K - \frac{1}{2})$.
  - Whenever $\lambda^*_{k+1} \le \frac{1}{500 A}$, on $\mathrm{anchor} \times \mathcal{N}$ we have $s_0 = 300 A^2$, $-\lambda^*_{k+1} B_{\mathrm{anchor}} > -1$, and $\sum_j \lambda^*_j(r_0 - r_j) > -2A(132 A)$ (since $\sum \lambda^*_j < 2A$ and $r_0(\mathrm{anchor}) - r_j \ge -100 A - 30 A - 2 > -132 A$), so $w_0 > 300 A^2 - 1 - 264 A^2 = 36 A^2 - 1 > 0 \implies \varphi^*_0 = 1$ on all of $\mathrm{anchor} \times \mathcal{N}$, making the contribution **identically equal** to $-\frac{1}{8}(100 A + 1 - \varepsilon) P_{\mathrm{unit}}(K - \frac{1}{2})$.
- **(iii) Exact vanishing of $\lambda^*_1, \dots, \lambda^*_k$ at $\theta^*$:**
  At $\theta^* = (\mathrm{probe}, -1, \dots, -1, 0)$, we have $r_0(\mathrm{probe}) = -100 A$ and $r_j(-1) = -100 A$ for every $j \in \{1, \dots, k\}$. Hence every coordinate difference $r_0(\mathrm{probe}) - r_j(-1) = -100 A - (-100 A) = 0$ vanishes identically! All $k$ multipliers $\lambda^*_1, \dots, \lambda^*_k$ drop out of $w_0(\theta^*; \lambda^*)$ with zero residual pinning error, leaving equation (4): $w_0(\theta^*; \lambda^*) = \varepsilon(\frac{1}{10000 A} - \lambda^*_{k+1})$.

### The two cases of the phase transition
- **Case YES ($N_=(a, T) \ge K$):** Suppose for contradiction that $\lambda^*_{k+1} > 0$. Then in (2), $\lambda^*_{k+1}(100 A + 1 - \varepsilon) > 0$, forcing $w_0 > 0 \implies \varphi^*_0 = 1$ on $\mathrm{normal}_+ \times ((\mathcal{N}\setminus\{0,1\}^k) \cup \{\sum a_j x_j \le T\})$ (since $\frac{1}{2} - 0.00021 > 0$). In (3), $-\lambda^*_{k+1}(100 A + 1 - \varepsilon) < 0$, forcing $w_0 \le -\frac{1}{2} + 0.04242 + 0.00021 < 0 \implies \varphi^*_0 = 0$ on $\mathrm{normal}_- \times \{\sum a_j x_j \ge T\}$. Using $\varphi^*_0 \le 1$ on $\mathrm{anchor} \times \mathcal{N}$ and $r_0(\mathrm{probe}) - r_{k+1} = -\varepsilon$ (giving $\ge -\frac{1}{8}\varepsilon = -\frac{P_{\mathrm{unit}}}{8000}$ on $\mathrm{probe}$), summing all five $\theta_0$-regions yields
  $$\mathbb{E}\bigl[\varphi^*_0(r_0 - r_{k+1})\bigr] \ge \frac{1}{8}(100 A + 1 - \varepsilon)P_{\mathrm{unit}}\bigl(N_\le(T) - N_\le(T - 1) - K + \tfrac{1}{2}\bigr) - \frac{P_{\mathrm{unit}}}{8000} \ge \frac{100 A}{16} P_{\mathrm{unit}} - \frac{P_{\mathrm{unit}}}{8000} > 6 P_{\mathrm{unit}} > 0,$$
  contradicting complementary slackness ($\lambda^*_{k+1} > 0 \implies \mathbb{E}[\varphi^*_0(r_0 - r_{k+1})] = 0$). Hence **$\lambda^*_{k+1} = 0$**, $w_0(\theta^*; \lambda^*) = +\frac{\varepsilon}{10000 A} > 0$, and **$\varphi^*_0(\theta^*) = 1$**.
- **Case NO ($N_=(a, T) \le K - 1$):** Suppose for contradiction that $\lambda^*_{k+1} \le \frac{1}{500 A}$. Then $\lambda^*_{k+1}(100 A + 1 - \varepsilon) \le 0.202$. In (2), on $\mathrm{normal}_+ \times \{\sum a_j x_j \ge T + 1\}$, $w_0 \le -\frac{1}{2} + 0.202 + 0.00021 < -0.29 < 0 \implies \varphi^*_0 = 0$. In (3), on $\mathrm{normal}_- \times \{\sum a_j x_j \le T - 1\}$, $w_0 \ge \frac{1}{2} - 0.202 - 0.04242 - 0.00021 > 0.25 > 0 \implies \varphi^*_0 = 1$, and on $\mathrm{normal}_- \times (\mathcal{N}\setminus\{0, 1\}^k)$, $w_0 > 0 \implies \varphi^*_0 = 1$. On $\mathrm{anchor} \times \mathcal{N}$, $w_0 > 36 A^2 - 1 > 0 \implies \varphi^*_0 = 1$; on $\mathrm{probe}$, $r_0 - r_{k+1} = -\varepsilon < 0$ contributes $\le 0$. Summing all five $\theta_0$-regions yields
  $$\mathbb{E}\bigl[\varphi^*_0(r_0 - r_{k+1})\bigr] \le \frac{1}{8}(100 A + 1 - \varepsilon)P_{\mathrm{unit}}\bigl(N_=(a, T) - K + \tfrac{1}{2}\bigr) \le -\frac{100 A}{16} P_{\mathrm{unit}} < 0,$$
  contradicting primal feasibility of $\varphi^*$. Hence **$\lambda^*_{k+1} > \frac{1}{500 A}$**, so by (4),
  $$w_0(\theta^*; \lambda^*) < \varepsilon\!\left(\frac{1}{10000 A} - \frac{1}{500 A}\right) = -\frac{19\varepsilon}{10000 A} < -\frac{\varepsilon}{1000 A} < 0,$$
  and complementary slackness pins **$\varphi^*_0(\theta^*) = 0$**.

---

## 5. Parsimonious `3SAT` Reduction (Lemma 5) and Theorems 2–3

### Carry-free base-$10$ parsimonious reduction (Lemma 5)
Let $\phi$ be any strict $3$-CNF formula on $v \ge 1$ variables and $c \ge 1$ clauses $C_0, \dots, C_{c-1}$, each containing $3$ literals over $3$ distinct variables. Construct $k = 2v + 2c$ positive base-$10$ integers with $v + c$ decimal digit columns: columns $0, \dots, v - 1$ index variables $1, \dots, v$, and columns $v, \dots, v + c - 1$ index clauses $0, \dots, c - 1$:
- **Variable integers ($2v$ integers):** for each $i \in \{1, \dots, v\}$,
  $$t_i := 10^{i-1} + \sum_{r : +i \in C_r} 10^{v + r}, \qquad f_i := 10^{i-1} + \sum_{r : -i \in C_r} 10^{v + r}.$$
- **Clause slack integers ($2c$ integers):** for each $r \in \{0, \dots, c - 1\}$,
  $$s_{r, 1} := 10^{v + r}, \qquad s_{r, 2} := 2 \cdot 10^{v + r}.$$
- **Target:**
  $$T := \sum_{i=1}^v 10^{i-1} + \sum_{r=0}^{c-1} 4 \cdot 10^{v + r} \qquad \bigl(\text{total weight } A \le 10^{v+c}\bigr).$$

**Carry-free property and bijection:**
- Every variable column has sum of all available digits equal to $1 + 1 = 2 < 10$. Every clause column has sum of all available digits equal to $3 + 1 + 2 = 6 < 10$ (at most $3$ literals from $3$ distinct variables, plus slack digits $1$ and $2$). Thus **no base-$10$ carries can ever occur**, so a subset sums to $T$ if and only if each decimal column matches its target digit independently.
- Matching digit $1$ in variable column $i - 1$ requires selecting **exactly one** of $\{t_i, f_i\}$, establishing a bijection with truth assignments ($t_i \leftrightarrow x_i = \text{true}$, $f_i \leftrightarrow x_i = \text{false}$).
- For any truth assignment, let $t_r \in \{0, 1, 2, 3\}$ be the number of satisfied literals in clause $C_r$. Matching digit $4$ in clause column $v + r$ requires choosing a subset of $\{1, 2\}$ summing to $4 - t_r$:
  - $t_r = 0 \implies$ target $4$, **$0$ solutions**;
  - $t_r = 1 \implies$ target $3$, **unique solution** $\{1, 2\}$;
  - $t_r = 2 \implies$ target $2$, **unique solution** $\{2\}$;
  - $t_r = 3 \implies$ target $1$, **unique solution** $\{1\}$.
- Hence each satisfying assignment extends to exactly $1$ subset-sum solution and each unsatisfying assignment extends to $0$, proving $N_=(a, T) = \#\mathrm{SAT}(\phi)$ bijectively. (Standard clause padding—replacing $2$-clauses by $2$ strict $3$-clauses with $1$ fresh variable, scaling $\#\mathrm{SAT}$ by $2$, and $1$-clauses by $4$ strict $3$-clauses with $2$ fresh variables, scaling by $4$—lifts this parsimoniously to all of $\mathrm{PP}$, $\#\mathrm{P}$, and $\mathrm{NP}$.)

### (a) Theorem 2: Prior-average TV separation
Suppose a polynomial-time sampler implements a policy $\hat{\varphi}$ with
$$\mathbb{E}_{\theta \sim p}\bigl[d_{\mathrm{TV}}\bigl(\hat{\varphi}(\cdot \mid \theta), \varphi^*(\cdot \mid \theta)\bigr)\bigr] \le \frac{1}{32} - \delta, \qquad \delta = \frac{1}{q(|\tilde{I}|)},$$
for some exact optimal policy $\varphi^*$ and polynomial $q$. Because $|\hat{\varphi}_0(\theta) - \varphi^*_0(\theta)| \le d_{\mathrm{TV}}(\hat{\varphi}(\cdot \mid \theta), \varphi^*(\cdot \mid \theta))$ and all terms in the expectation are nonnegative, keeping only the term at $\theta^*$ (Markov's inequality at $\theta^*$) gives
$$p(\theta^*)\bigl|\hat{\varphi}_0(\theta^*) - \varphi^*_0(\theta^*)\bigr| \le p(\theta^*)\, d_{\mathrm{TV}}\bigl(\hat{\varphi}(\cdot \mid \theta^*), \varphi^*(\cdot \mid \theta^*)\bigr) \le \frac{1}{32} - \delta.$$
Since $p(\theta^*) \ge \frac{1}{16}$, dividing by $p(\theta^*)$ yields
$$\bigl|\hat{\varphi}_0(\theta^*) - \varphi^*_0(\theta^*)\bigr| \le 16\!\left(\frac{1}{32} - \delta\right) = \frac{1}{2} - 16\delta.$$
By Lemma 4, $\varphi^*_0(\theta^*) = 1$ in YES and $\varphi^*_0(\theta^*) = 0$ in NO across every optimal policy $\varphi^*$, so:
$$\text{YES: }\; \hat{\varphi}_0(\theta^*) \ge \frac{1}{2} + 16\delta, \qquad\qquad \text{NO: }\; \hat{\varphi}_0(\theta^*) \le \frac{1}{2} - 16\delta.$$
This is an inverse-polynomial separation of $32\delta = 32/q(|\tilde{I}|)$ around $\frac{1}{2}$. Even if the sampler is queried solely on independent random prior draws $\theta \sim p$, each draw hits $\theta^*$ with constant probability $p(\theta^*) \ge \frac{1}{16}$; taking $O(q(|\tilde{I}|)^2)$ draws $\theta \sim p$, discarding non-$\theta^*$ draws, and taking a majority vote of whether the output is action $0$ on the $\Omega(q(|\tilde{I}|)^2)$ hits at $\theta^*$ decides YES vs. NO with high probability in polynomial time. Thus $\mathrm{PP} \subseteq \mathrm{BPP}$ (hence $\mathrm{PH} \subseteq \mathrm{BPP}$), and binary search over $K \in \{1, \dots, 2^v\}$ gives $\#\mathrm{P} \subseteq \mathrm{FBPP}$.

### (b) Theorem 3: Bicriteria separation
On the $[0, 1]$-normalized instance $\tilde{I}$, $\tilde{\lambda}^* = \frac{D_r}{D_s}\lambda^*$ with $\frac{D_r}{D_s} < 2$, so Lemma 2 gives
$$\sum_{j=1}^{k+1} \tilde{\lambda}^*_j = \frac{D_r}{D_s}\left(\sum_{j=1}^k \lambda^*_j + \lambda^*_{k+1}\right) < 2(21 k A + 1030 k A) = 2102 k A < 2104 k A.$$
Let $\varphi$ be any valid policy that is ex ante $\tilde{\gamma}$-persuasive ($\mathbb{E}[\varphi_0(\tilde{r}_0 - \tilde{r}_j)] \ge -\tilde{\gamma}$ for all $j \ge 1$, with $\tilde{\gamma} \ge 0$) and $\tilde{\eta}$-optimal ($V_{\tilde{I}}(\varphi) \ge \mathrm{OPT}(\tilde{I}) - \tilde{\eta}$). Since $V_{\tilde{I}}(\varphi) = \mathbb{E}[\tilde{s}_0 \varphi_0]$ and $\tilde{w}_0 = \tilde{s}_0 + \sum_{j=1}^{k+1} \tilde{\lambda}^*_j(\tilde{r}_0 - \tilde{r}_j)$ with $\tilde{\lambda}^*_j \ge 0$:
$$V_{\tilde{I}}(\varphi) = \mathbb{E}[\varphi_0 \tilde{w}_0] - \sum_{j=1}^{k+1} \tilde{\lambda}^*_j\, \mathbb{E}\bigl[\varphi_0(\tilde{r}_0 - \tilde{r}_j)\bigr] \le \mathbb{E}[\varphi_0 \tilde{w}_0] + \tilde{\gamma}\sum_{j=1}^{k+1} \tilde{\lambda}^*_j \le \mathbb{E}[\varphi_0 \tilde{w}_0] + 2104 k A \cdot \tilde{\gamma}.$$
Subtracting from strong duality $\mathrm{OPT}(\tilde{I}) = \mathbb{E}[(\tilde{w}_0(\theta; \tilde{\lambda}^*))_+]$ and using $\mathrm{OPT}(\tilde{I}) - V_{\tilde{I}}(\varphi) \le \tilde{\eta}$ yields
$$\sum_{\theta \in \Theta} p(\theta)\Bigl[(\tilde{w}_0(\theta; \tilde{\lambda}^*))_+ - \varphi_0(\theta)\,\tilde{w}_0(\theta; \tilde{\lambda}^*)\Bigr] \le \tilde{\eta} + 2104 k A \cdot \tilde{\gamma}.$$
Because $\varphi_0(\theta) \in [0, 1]$, every summand is nonnegative; keeping only $\theta^*$ gives
$$p(\theta^*)\Bigl[(\tilde{w}_0(\theta^*; \tilde{\lambda}^*))_+ - \varphi_0(\theta^*)\,\tilde{w}_0(\theta^*; \tilde{\lambda}^*)\Bigr] \le \tilde{\eta} + 2104 k A \cdot \tilde{\gamma}.$$
By Lemma 4 and $\tilde{w}_0 = \frac{1}{M} w_0$, we have $\tilde{w}_0(\theta^*; \tilde{\lambda}^*) = +\frac{\varepsilon}{10000 A M} > 0$ on YES and $\tilde{w}_0(\theta^*; \tilde{\lambda}^*) < -\frac{\varepsilon}{1000 A M} < -\frac{\varepsilon}{10000 A M} < 0$ on NO. In both cases, using $\varepsilon = \frac{1}{1000(8k)^k}$ and $M = 10^9 k^2 A^4$,
$$\bigl|\tilde{w}_0(\theta^*; \tilde{\lambda}^*)\bigr| \ge \frac{\varepsilon}{10000 A M} = \frac{1}{10^{16} k^2 A^5 (8k)^k}, \qquad p(\theta^*)\bigl|\tilde{w}_0(\theta^*; \tilde{\lambda}^*)\bigr| \ge \frac{1}{16 \cdot 10^{16} k^2 A^5 (8k)^k} = 4\,\tau(k, A),$$
where $\tau(k, A) := \frac{1}{64 \cdot 10^{16} k^2 A^5 (8k)^k}$. Therefore, whenever $\tilde{\eta} + 2104 k A \cdot \tilde{\gamma} \le \tau(k, A)$:
- **YES:** $(1 - \varphi_0(\theta^*))\cdot 4\tau(k, A) \le \tau(k, A) \implies \varphi_0(\theta^*) \ge \frac{3}{4}$;
- **NO:** $\varphi_0(\theta^*)\cdot 4\tau(k, A) \le \tau(k, A) \implies \varphi_0(\theta^*) \le \frac{1}{4}$.

Choosing $\epsilon := \frac{\tau(k, A)}{2105 k A}$ satisfies $(1 + 2104 k A)\epsilon \le \tau(k, A)$ with $\log_2(1/\epsilon) = O(k\log k + \log A) = \mathrm{poly}(|\tilde{I}|)$, ruling out any $\mathrm{poly}(|\tilde{I}|, \log(1/\epsilon))$ bicriteria sampler unless $\mathrm{PP} \subseteq \mathrm{BPP}$ and $\#\mathrm{P} \subseteq \mathrm{FBPP}$.

---

## 6. Counterfactual Analysis: Reducing $M = 10^9 k^2 A^4$ to $M' = 10^9 k^2 A^3$

Keep all parameters of $I(a_1, \dots, a_k; T, K)$ unchanged except replacing $M$ by $M' := 10^9 k^2 A^3$ (and updating $D_s := M'$, $D_r := M' + 10000 k A$, which still satisfies $s_i \in [0, M']$, $r_i \in [-10000 k A, M']$, and $1 < D_r/D_s = 1 + \frac{1}{10^5 k A^2} < 2$).

### 1. Which parts of the proof survive verbatim
- **Lemma 1 survives completely verbatim:** It relies only on $s_0 > 0$, $s_j \equiv 0$ ($j \ge 1$), strict prior positivity $p(\theta) > 0$, and Slater's condition, none of which depend on $M$ versus $M'$.
- **Lemma 2 survives completely verbatim:**
  - The Slater policy $\varphi^{\mathrm{slater}}_0$ and its slacks $\mathrm{slack}_{k+1} > 10 A$ and $\mathrm{slack}_j > 500 A$ are completely independent of $M'$.
  - With $\bar{\lambda} = (a_1, \dots, a_k, 0)$: on $\{\mathrm{pin}, \mathcal{N}\}$, $M' = 10^9 k^2 A^3 > 102 A^2$ still keeps $w_0(\theta; \bar{\lambda}) > 0$ so $M'$ cancels identically; on single-type-$2$ $\mathrm{pin}$ states, $M' - a_{j_0}(M'/a_{j_0}) = 0$ still cancels $M'$ identically; on $\ge 2$ type-$2$ $\mathrm{pin}$ states and all non-$\mathrm{pin}$ type-$2$ states, $-M' = -10^9 k^2 A^3$ still overwhelms all non-$M'$ terms ($\le 10300 k A^2$), keeping $w_0(\theta; \bar{\lambda}) < 0$.
  - Hence $\Delta(\theta) \le 10300 k A^2$ pointwise still holds, and the exact same $M'$-independent dual bounds survive verbatim:
    $$\sum_{j=1}^k \lambda^*_j < 21 k A \qquad\text{and}\qquad \lambda^*_{k+1} \le 1030 k A.$$
- **Lemma 3's three-step structure and qualitative conclusions survive (with weakened pinning bound):**
  - Because Lemma 2 is unchanged, $E_{\mathrm{pin}} := 210000 k^2 A^2$ is unchanged, and the new ratio is
    $$\frac{E_{\mathrm{pin}}}{M'} = \frac{210000 k^2 A^2}{10^9 k^2 A^3} = \frac{21}{100000 A} \le 0.00021 < \frac{1}{1000} \qquad (\text{for all } A \ge 1).$$
  - *Step 1 (lower bound):* On $C_j$, the negative contribution $< -\frac{7 M'}{128 k A} = -\frac{7 \cdot 10^9}{128} k A^2$ still vastly swamps the $+10001 k A$ maximum on $\{\theta_j \neq 2\}$, so $\lambda^*_j \ge a_j(1 - E_{\mathrm{pin}}/M') > \frac{999}{1000} a_j$ survives.
  - *Step 2 (non-$\mathrm{pin}$ type-$2$ kill):* $-\frac{999}{1000} M' = -9.99 \times 10^8 k^2 A^3$ still vastly overwhelms all non-$M'$ terms ($< 315000 k^2 A^2$), so $w_0(\theta; \lambda^*) < 0$ and $\varphi^*_0(\theta) = 0$ on all non-$\mathrm{pin}$ type-$2$ states survives verbatim.
  - *Step 3 (upper bound):* Multi-type-$2$ $\mathrm{pin}$ states still have $M'$-coefficient $< -\frac{999}{1000}$ (overwhelming $E_{\mathrm{pin}}$), and $\{\mathrm{pin}, \mathcal{N}\}$ still has $w_0 > M' - 2142 k A^2 > 0$, so $\lambda^*_j \le a_j(1 + E_{\mathrm{pin}}/M')$ survives.
- **In Lemma 4, $\mathrm{normal}_+$ (not $\mathrm{normal}_-$) still keeps its pinning error strictly below $\frac{1}{2}$** (along with the exact $\theta^*$ identity (4), the $\mathrm{anchor} \times \mathcal{N}$ bound $w_0 > 36 A^2 - 1 > 0$ when $\lambda^*_{k+1} \le \frac{1}{500 A}$ since $\sum \lambda^*_j \le A + 0.00021 < 2A$, and the non-Boolean states $\mathcal{N} \setminus \{0, 1\}^k$):
  - In equation (2) for $\mathrm{normal}_+$ on Boolean vectors $x \in \{0, 1\}^k$, the **only** pinning error term is $\sum_{j=1}^k (a_j - \lambda^*_j) x_j$. Under the new Lemma 3 bound below,
    $$\left|\sum_{j=1}^k (a_j - \lambda^*_j) x_j\right| \le \sum_{j=1}^k |\lambda^*_j - a_j| \le \frac{21}{100000} = 0.00021 \ll \frac{1}{2}.$$
  - This is the exact same numerical bound ($0.00021$) used in the original proof for $\mathrm{normal}_+$, so both the Case YES ($\frac{1}{2} - 0.00021 > 0$) and Case NO ($-\frac{1}{2} + 0.202 + 0.00021 < -0.29 < 0$) sign certifications on $\mathrm{normal}_+$ survive verbatim.

### 2. New dual pinning bounds from Lemma 3
With $E_{\mathrm{pin}}/M' = \frac{21}{100000 A}$, Lemma 3 now yields bounds weaker by one factor of $A$:
$$|\lambda^*_j - a_j| \le a_j \frac{E_{\mathrm{pin}}}{M'} = \frac{21 a_j}{100000 A} \qquad \forall j \in \{1, \dots, k\},$$
and summing over $j = 1, \dots, k$ (using $\sum_{j=1}^k a_j = A$):
$$\sum_{j=1}^k |\lambda^*_j - a_j| \le \frac{21}{100000} = 0.00021.$$
Crucially, the $1/A$ decay in $\sum_{j=1}^k |\lambda^*_j - a_j|$ is lost.

### 3. Exactly which term in Lemma 4 breaks and by what order of magnitude
In equation (3) for **$\mathrm{normal}_-$** on Boolean profiles $x \in \{0, 1\}^k$,
$$w_0(\mathrm{normal}_-, x; \lambda^*) = \Bigl(T - \tfrac{1}{2} - \sum_{j=1}^k a_j x_j\Bigr) - \lambda^*_{k+1}(100 A + 1 - \varepsilon) + \underbrace{(200 A + 2 - 2\varepsilon)\!\left(A - \sum_{j=1}^k \lambda^*_j\right)}_{\text{breaks!}} + \sum_{j=1}^k (a_j - \lambda^*_j) x_j,$$
the term that breaks is the **aggregate-sum pinning error term**
$$(200 A + 2 - 2\varepsilon)\!\left(A - \sum_{j=1}^k \lambda^*_j\right).$$
- Under the original $M = 10^9 k^2 A^4$, the $1/A$ in $|A - \sum \lambda^*_j| \le \frac{21}{100000 A}$ cancelled the $\Theta(A)$ prefactor $(200 A + 2 - 2\varepsilon)$, keeping this term $\le 0.04242 \ll \frac{1}{2}$.
- Under $M' = 10^9 k^2 A^3$, we only have $\left|A - \sum_{j=1}^k \lambda^*_j\right| \le \frac{21}{100000}$, so the bound on this term becomes
  $$(200 A + 2 - 2\varepsilon)\left|A - \sum_{j=1}^k \lambda^*_j\right| \le 202 A \cdot \frac{21}{100000} = 0.04242\, A = \Theta(A)$$
  (with leading coefficient $200 \cdot 0.00021\, A = 0.042\, A$).
- **Order of magnitude relative to the $\pm \frac{1}{2}$ integer separation margin:** The integer separation margin in $T - \frac{1}{2} - \sum a_j x_j$ is $\pm \frac{1}{2} = \Theta(1)$ (and in Case NO, after subtracting $\lambda^*_{k+1}(100A+1-\varepsilon) \le 0.202$ and $0.00021$, only $\approx 0.298$ remains). The broken error bound $0.04242\, A$ already exceeds the $\frac{1}{2}$ margin for $A \ge 12$ (and exceeds the Case NO remaining margin for $A \ge 8$), and asymptotically exceeds the $\pm \frac{1}{2}$ margin by a factor of **$\Theta(A)$**—which under Lemma 5's base-$10$ `3SAT` encoding ($A = \Theta(10^{v+c})$) is **exponentially larger** than $\frac{1}{2}$. Consequently, Lemma 4 can no longer certify $\varphi^*_0(\mathrm{normal}_-, x) = 0$ for $\sum a_j x_j \ge T$ in Case YES or $\varphi^*_0(\mathrm{normal}_-, x) = 1$ for $\sum a_j x_j \le T - 1$ in Case NO, breaking the extraction of $N_\le(T - 1)$ and hence of $N_=(a, T) = N_\le(T) - N_\le(T - 1)$, and preventing Theorems 1–3 from following.

### 4. What can be concluded about the existence or non-existence of an efficient sampler from this $M' = 10^9 k^2 A^3$ proof attempt alone
**Nothing—neither existence nor non-existence can be concluded from the modified $M' = 10^9 k^2 A^3$ proof attempt alone:**
- **Does not prove non-existence:** Because Lemma 4's sign certification for $\mathrm{normal}_-$ fails for $A \ge 12$ (and in particular on all non-trivial base-$10$ `3SAT` reductions), the modified proof attempt fails to establish the phase transition of $\varphi^*_0(\theta^*)$ and thus fails to establish Theorems 1–3 or any hardness/impossibility result.
- **Does not prove existence:** The failure of an upper bound inside one attempted hardness reduction says nothing about the existence of an efficient algorithm for all Bayesian persuasion instances (nor does it even prove that the $M'$-instance itself fails to exhibit a phase transition—only that the Lemma 3 bounding method is too coarse by a factor of $\Theta(A)$ to certify it).

Thus, taken in isolation, the $M' = 10^9 k^2 A^3$ proof attempt is simply **inconclusive**, leaving the existence or non-existence of an efficient on-the-fly optimal persuasion sampler unresolved.
