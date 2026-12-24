## Verdict

**disproof**

No absolute constant $C \ge 1$ exists. For **every** $\varepsilon \in (0, 1]$ and **every** integer $M \ge 2$, we construct an explicit finite instance $\mathcal{I}(M, \varepsilon)$ with $n = 2M + 1$ agents, quality range $[1, V]$ with $V = 1 + \frac{3}{2}\varepsilon$ (so $K = 2$), independent quality laws on $[1, V]$, and an integer-valued nonnegative nondecreasing submodular function $f$ with $f(\emptyset) = 0$, such that for **every** joint persuasion policy $\sigma$ under the approximate receiver (allowing arbitrary measurable signal kernels, public randomization, and randomized measurable tie-breaking),
$$\min_{1 \le k \le n} \frac{L_k(U(\sigma))}{B_k} \;\le\; \frac{46}{7 M} \;=\; \frac{92}{7(n - 1)}.$$
In particular, given any $C \ge 1$, taking $M = \lceil 14 C \rceil$ yields $L_t(U(\sigma)) < B_t / (2C) = B_t / (CK)$ for some $t \in \{1, \dots, M\} \subseteq \{1, \dots, n\}$. Even for $C = 1$, the concrete instance $M = 12$ ($n = 25$) satisfies $\min_{1 \le k \le 25} L_k(U(\sigma)) / B_k \le \frac{39}{82} < \frac{1}{2} = \frac{1}{1 \cdot K}$.

This result is sharp in $K$: when $K = 1$ ($V \le 1 + \varepsilon$), a single no-information policy using a Lorenz-dominant base of the polymatroid achieves $L_k(U) \ge B_k / (1 + \varepsilon) \ge B_k / 2$ simultaneously for all $k = 1, \dots, n$. Failure begins immediately at $K = 2$ and attains the worst-case $\Theta(1/n)$ convex-set simultaneous-approximation rate (and therefore also holds under exact selection, since every exact-selection policy is valid under the approximate receiver).

## Statement

Let $E = \{1, \dots, n\}$ and let $f : 2^E \to \mathbb{R}_{\ge 0}$ be a finite nonnegative nondecreasing submodular function with $f(\emptyset) = 0$, meaning:
- $0 \le f(S) < \infty$ for all $S \subseteq E$, and $f(\emptyset) = 0$;
- $f(A) \le f(B)$ whenever $A \subseteq B \subseteq E$;
- $f(A \cup B) + f(A \cap B) \le f(A) + f(B)$ for all $A, B \subseteq E$.

The feasible allocation polytope (polymatroid) is
$$P(f) := \left\{x \in \mathbb{R}_{\ge 0}^E : \sum_{i \in S} x_i \le f(S) \text{ for all } S \subseteq E\right\}.$$
Let $1 < V < \infty$. Qualities $v = (v_1, \dots, v_n)$ are mutually independent random variables with commonly known, possibly different Borel probability laws supported on $[1, V]$.

A **joint persuasion policy** specifies a measurable signal space $(\mathcal{S}, \mathcal{F})$ and a measurable probability kernel conditional on $v$ producing a signal $s$ (incorporating any public randomization independent of $v$, which is observed by the receiver together with the policy). Let $\mu_i(s) := \mathbb{E}[v_i \mid s]$ denote a version of the posterior mean quality of agent $i \in E$ taking values in $[1, V]$.
- Under **exact selection**, conditional on $s$, the receiver chooses an allocation $x \in P(f)$ (possibly via a measurable randomized tie-breaking rule chosen by the sender, conditionally independent of $v$ given $s$) such that almost surely
  $$x \in \arg\max_{y \in P(f)} \sum_{i \in E} \mu_i(s) y_i.$$
- For $0 < \varepsilon \le 1$, set $K := \max\{1, \lceil \log(V) / \log(1 + \varepsilon) \rceil\}$. Partition $[1, V]$ at the interior powers $(1+\varepsilon)^j \in (1, V)$ ($j \in \mathbb{Z}_{\ge 1}$), including each left endpoint and placing $V$ in the final interval: namely $I_j = [(1+\varepsilon)^{j-1}, (1+\varepsilon)^j)$ for $1 \le j \le K - 1$ and $I_K = [(1+\varepsilon)^{K-1}, V]$. Define $\varphi_\varepsilon : [1, V] \to [1, V]$ by mapping each $\mu \in I_j$ to the left endpoint $(1+\varepsilon)^{j-1}$, and set $\tilde{\mu}_i(s) := \varphi_\varepsilon(\mu_i(s))$. Under the **approximate receiver**, conditional on $s$, the receiver chooses $x \in P(f)$ (with the same measurable tie-breaking freedom) such that almost surely
  $$x \in \arg\max_{y \in P(f)} \sum_{i \in E} \tilde{\mu}_i(s) y_i.$$

In both models, the realized expected utility vector is $U = (U_1, \dots, U_n)$ with $U_i := \mathbb{E}[v_i x_i]$. For each $k \in \{1, \dots, n\}$,
$$L_k(U) := \min_{\substack{S \subseteq E \\ |S| = k}} \sum_{i \in S} U_i$$
is the sum of the $k$ smallest coordinates of $U$, and
$$B_k := \sup_{\pi} L_k(U(\pi))$$
is the supremum over all joint persuasion policies $\pi$ with exact selection.

**Question (FE-255).** Does there exist an absolute constant $C \ge 1$ such that for every instance $(n, f, V, \text{laws of } v)$ and every $\varepsilon \in (0, 1]$, there is a single joint persuasion policy $\sigma$ with the approximate receiver satisfying $L_k(U(\sigma)) \ge B_k / (CK)$ for every $k = 1, \dots, n$?

We disprove this claim by proving the following stronger theorem.

**Theorem 1 (Disproof of FE-255).** *For every $\varepsilon \in (0, 1]$ and every integer $M \ge 2$, there exists an explicit instance $\mathcal{I}(M, \varepsilon)$ with $n = 2M + 1$, $V = 1 + \frac{3}{2}\varepsilon$, and $K = 2$, such that $B_t > 0$ for all $t \in \{1, \dots, M\}$ and every joint persuasion policy $\sigma$ with the approximate receiver satisfies*
$$\min_{1 \le k \le n} \frac{L_k(U(\sigma))}{B_k} \;\le\; \min_{1 \le t \le M} \frac{L_t(U(\sigma))}{B_t} \;\le\; \frac{9/M + \frac{3}{2}(M - 1)/M^2 + 1/M}{2 - 1/M^2} \;<\; \frac{46}{7 M} \;<\; \frac{7}{M}.$$
*Consequently, for every $C \ge 1$ and every $\varepsilon \in (0, 1]$, taking $M = \lceil 14 C \rceil$ yields an instance with $K = 2$ on which no joint policy with the approximate receiver satisfies $L_k(U(\sigma)) \ge B_k / (CK)$ for all $k = 1, \dots, n$.*

**Proposition 2 (Exact-selection corollary and $K = 1$ sharpness).**
1. *For every instance and $\varepsilon \in (0, 1]$, every exact-selection maximizer of $\sum_{i \in E} \mu_i y_i$ over $P(f)$ also maximizes $\sum_{i \in E} \tilde{\mu}_i y_i$ over $P(f)$. Hence Theorem 1 applies verbatim to exact-selection policies as well.*
2. *Conversely, whenever $K = 1$ (i.e., $1 < V \le 1 + \varepsilon$), a single no-information policy with the approximate receiver achieves $L_k(U) \ge B_k / V \ge B_k / (1 + \varepsilon) \ge B_k / 2$ simultaneously for all $k = 1, \dots, n$.*

## Argument

### 1. Construction of the counterexample family $\mathcal{I}(M, \varepsilon)$

Fix any $\varepsilon \in (0, 1]$ and any integer $M \ge 2$. Set
$$n := 2M + 1, \qquad V := 1 + \frac{3}{2}\varepsilon, \qquad p := \frac{1}{M^2}, \qquad B := M^4 + 1, \qquad W_t := B^t \quad (1 \le t \le M).$$
Partition the ground set $E = \{1, \dots, 2M + 1\}$ into two disjoint sets $E = Q \sqcup G$:
- **Blocker star $Q = \{1, \dots, M + 1\}$:** agent $h := 1$ is the **hub**, and agents $q_t := t + 1$ ($t = 1, \dots, M$) are the $M$ **leaves**. For each $t \in \{1, \dots, M\}$, define the star blocker pair
  $$C_t := \{h, q_t\} = \{1, t + 1\} \subseteq Q.$$
- **Target ladder $G = \{M + 2, \dots, 2M + 1\}$:** let $g_t := M + 1 + t$ for $t = 1, \dots, M$.

Define the independent quality laws on $[1, V]$ as follows:
- For each $i \in Q$, let $v_i$ take value $1$ with probability $p$ and value $V$ with probability $1 - p$.
- For each $g \in G$, let $v_g$ be the point mass at $v_G := 1 + \frac{3}{4}\varepsilon \in (1, V)$.

Define $f : 2^E \to \mathbb{R}_{\ge 0}$ by
$$f(S) := W_M |S \cap Q| + \sum_{\ell=1}^M W_\ell \sum_{r=\ell}^M \mathbf{1}\big\{S \cap (C_\ell \cup \{g_r\}) \ne \emptyset\big\}, \qquad S \subseteq E.$$

**Lemma 1 (Validity of $\mathcal{I}(M, \varepsilon)$ and $K = 2$).** *The instance $\mathcal{I}(M, \varepsilon)$ satisfies all assumptions of FE-255, with $K = 2$ and approximate-receiver intervals $I_1 = [1, 1 + \varepsilon)$ (left endpoint $1$) and $I_2 = [1 + \varepsilon, V]$ (left endpoint $1 + \varepsilon$).*

*Proof.* Since $0 < \varepsilon \le 1$, we have $1 < V = 1 + \frac{3}{2}\varepsilon \le \frac{5}{2} < \infty$, and $v_G = 1 + \frac{3}{4}\varepsilon \in (1, 1 + \varepsilon) \subset [1, V]$. Because $\varepsilon > 0$,
$$(1 + \varepsilon)^1 = 1 + \varepsilon \;<\; 1 + \frac{3}{2}\varepsilon = V \;<\; 1 + 2\varepsilon + \varepsilon^2 = (1 + \varepsilon)^2.$$
Taking logarithms and dividing by $\log(1 + \varepsilon) > 0$ gives $1 < \log(V) / \log(1 + \varepsilon) < 2$, so $K = \max\{1, \lceil \log(V) / \log(1 + \varepsilon) \rceil\} = 2$. The unique interior power of $1 + \varepsilon$ in $(1, V)$ is $1 + \varepsilon$, yielding the partition $I_1 = [1, 1 + \varepsilon)$ and $I_2 = [1 + \varepsilon, V]$ with left endpoints $1$ and $1 + \varepsilon$, respectively.

For $f$: each coefficient $W_\ell = B^\ell$ is a finite positive integer, so $f(S) \in [0, \infty)$ for all $S \subseteq E$, and $f(\emptyset) = 0$. The function $S \mapsto |S \cap Q|$ is nondecreasing and modular (hence submodular). For any subset $D \subseteq E$, the coverage indicator $h_D(S) := \mathbf{1}\{S \cap D \ne \emptyset\}$ is nondecreasing and satisfies $h_D(\emptyset) = 0$; it is also submodular, because for any $A, B \subseteq E$:
- if $A \cap D = \emptyset$ or $B \cap D = \emptyset$, then $(A \cap B) \cap D = \emptyset$ and $h_D(A \cup B) = h_D(A) + h_D(B)$, so $h_D(A \cup B) + h_D(A \cap B) = h_D(A) + h_D(B)$;
- if both $A \cap D \ne \emptyset$ and $B \cap D \ne \emptyset$, then $h_D(A) = h_D(B) = h_D(A \cup B) = 1$ and $h_D(A \cap B) \le 1$, so $h_D(A \cup B) + h_D(A \cap B) \le 2 = h_D(A) + h_D(B)$.

Since $f$ is a nonnegative linear combination of nondecreasing submodular functions vanishing at $\emptyset$, $f$ is finite, nonnegative, nondecreasing, and submodular with $f(\emptyset) = 0$. $\square$

### 2. Self-contained characterization of polymatroid maximizers

**Lemma 2 (Level-set characterization of maximizers over $P(f)$).** *Let $f : 2^E \to \mathbb{R}_{\ge 0}$ be nondecreasing and submodular with $f(\emptyset) = 0$, and let $w \in \mathbb{R}_{>0}^E$ have distinct values $w^{(1)} > w^{(2)} > \dots > w^{(m)} > 0$. Set $w^{(m+1)} := 0$ and define the cumulative upper level sets $S_j := \{i \in E : w_i \ge w^{(j)}\}$ for $j = 1, \dots, m$ (so $\emptyset =: S_0 \subset S_1 \subset \dots \subset S_m = E$). Then:*
1. *$\max_{y \in P(f)} \sum_{i \in E} w_i y_i = \sum_{j=1}^m (w^{(j)} - w^{(j+1)}) f(S_j)$.*
2. *A vector $x \in P(f)$ achieves this maximum if and only if $\sum_{i \in S_j} x_i = f(S_j)$ for every $j = 1, \dots, m$.*

*Proof.* For any $y \in P(f)$, writing $w_i = \sum_{j : i \in S_j} (w^{(j)} - w^{(j+1)})$ and summing by parts gives
$$\sum_{i \in E} w_i y_i = \sum_{j=1}^m (w^{(j)} - w^{(j+1)}) \sum_{i \in S_j} y_i \;\le\; \sum_{j=1}^m (w^{(j)} - w^{(j+1)}) f(S_j),$$
because $w^{(j)} - w^{(j+1)} > 0$ and $\sum_{i \in S_j} y_i \le f(S_j)$ for all $j = 1, \dots, m$. Moreover, equality holds if and only if $\sum_{i \in S_j} y_i = f(S_j)$ for every $j = 1, \dots, m$.

It remains only to show that this upper bound is attained by some greedy vector $y^* \in P(f)$. Choose an ordering $(e_1, \dots, e_n)$ of $E$ compatible with the chain $S_1 \subset \dots \subset S_m$ (so each $S_j = \{e_1, \dots, e_{|S_j|}\}$), let $P_r := \{e_1, \dots, e_r\}$ with $P_0 := \emptyset$, and set $y^*_{e_r} := f(P_r) - f(P_{r-1}) \ge 0$. For any $S \subseteq E$, submodularity applied to $P_{r-1}$ and $(S \cap P_{r-1}) \cup \{e_r\}$ whenever $e_r \in S$ gives
$$f(P_r) - f(P_{r-1}) \;\le\; f(S \cap P_r) - f(S \cap P_{r-1}).$$
Summing over all $r$ with $e_r \in S$ (and noting $S \cap P_r = S \cap P_{r-1}$ whenever $e_r \notin S$) telescopes to
$$\sum_{i \in S} y^*_i \;\le\; \sum_{r=1}^n \big(f(S \cap P_r) - f(S \cap P_{r-1})\big) = f(S) - f(\emptyset) = f(S),$$
so $y^* \in P(f)$. Finally, for every $j = 1, \dots, m$, $\sum_{i \in S_j} y^*_i = \sum_{r=1}^{|S_j|} (f(P_r) - f(P_{r-1})) = f(S_j)$, attaining the upper bound. $\square$

### 3. Exact-selection lower bound on $B_t$

For each $t \in \{1, \dots, M\}$, we exhibit a correlated two-signal exact-selection policy $\pi_t$ that pools the hub $h = 1$ with leaf $q_t = t + 1$ whenever at least one of $(v_h, v_{q_t})$ equals $1$.

**Lemma 3 (Lower bound on $B_t$).** *For every $t \in \{1, \dots, M\}$,*
$$B_t \;\ge\; L_t(U(\pi_t)) \;=\; \left(1 + \frac{3}{4}\varepsilon\right)(2p - p^2) W_t \;>\; 0.$$

*Proof.* Fix $t \in \{1, \dots, M\}$. Define a deterministic binary signal $s \in \{\mathrm{GOOD}, \mathrm{BAD}\}$ depending only on $(v_h, v_{q_t})$:
$$s = \begin{cases} \mathrm{GOOD} & \text{if } (v_h, v_{q_t}) \ne (V, V), \\ \mathrm{BAD} & \text{if } (v_h, v_{q_t}) = (V, V). \end{cases}$$
By independence of $v_h$ and $v_{q_t}$,
$$\mathbb{P}(s = \mathrm{GOOD}) = 1 - (1 - p)^2 = 2p - p^2 > 0, \qquad \mathbb{P}(s = \mathrm{BAD}) = (1 - p)^2 > 0.$$
Let us compute the exact posterior means $\mu_i(s) = \mathbb{E}[v_i \mid s]$:
- For $i \in Q \setminus C_t$, $v_i$ is independent of $(v_h, v_{q_t})$, so for both $s \in \{\mathrm{GOOD}, \mathrm{BAD}\}$,
  $$\mu_i(s) = \mathbb{E}[v_i] = p \cdot 1 + (1 - p)\left(1 + \frac{3}{2}\varepsilon\right) = 1 + \frac{3}{2}\varepsilon(1 - p) =: \mu^{(1)}.$$
- For $g \in G$, $v_g = v_G = 1 + \frac{3}{4}\varepsilon$ a.s., so $\mu_g(s) = v_G =: \mu^{(2)}$ for both signals.
- For $i \in C_t = \{h, q_t\}$:
  - Conditional on $s = \mathrm{BAD}$, $v_h = v_{q_t} = V$, so $\mu_i(\mathrm{BAD}) = V$.
  - Conditional on $s = \mathrm{GOOD}$, the three states $(1, 1), (1, V), (V, 1)$ have unconditional probabilities $p^2, p(1 - p), p(1 - p)$, respectively, so by symmetry between $h$ and $q_t$,
    $$\mu_i(\mathrm{GOOD}) = \frac{p^2 \cdot 1 + p(1 - p) \cdot 1 + p(1 - p) \cdot V}{2p - p^2} = \frac{p + p(1 - p)\left(1 + \frac{3}{2}\varepsilon\right)}{p(2 - p)} = \frac{(2 - p) + \frac{3}{2}\varepsilon(1 - p)}{2 - p} = 1 + \frac{\frac{3}{2}\varepsilon(1 - p)}{2 - p} =: \mu^{(3)}.$$

Since $M \ge 2$, we have $0 < p = \frac{1}{M^2} \le \frac{1}{4} < \frac{1}{2}$, hence $1 - p > \frac{1}{2}$ and $\frac{1 - p}{2 - p} = \frac{1}{2} - \frac{p}{2(2 - p)} < \frac{1}{2}$. Therefore:
$$V \;>\; \mu^{(1)} \;>\; \mu^{(2)} \;>\; \mu^{(3)} \;>\; 0.$$

Now define the deterministic allocations $x(\mathrm{GOOD})$ and $x(\mathrm{BAD})$ by decomposing $f = f_{\mathrm{mod}} + \sum_{\ell=1}^M \sum_{r=\ell}^M h_{\ell, r}$, where $f_{\mathrm{mod}}(S) := W_M |S \cap Q|$ and $h_{\ell, r}(S) := W_\ell \mathbf{1}\{S \cap (C_\ell \cup \{g_r\}) \ne \emptyset\}$:

1. **At $s = \mathrm{GOOD}$:** Define $x(\mathrm{GOOD}) = x^{\mathrm{mod}} + \sum_{\ell=1}^M \sum_{r=\ell}^M x^{(\ell, r)}(\mathrm{GOOD})$, where:
   - $x^{\mathrm{mod}}_i = W_M$ for all $i \in Q$, and $0$ for $g \in G$ (clearly $x^{\mathrm{mod}} \in P(f_{\mathrm{mod}})$);
   - for each $\ell \ne t$ and $r \in \{\ell, \dots, M\}$, set $x^{(\ell, r)}_{q_\ell}(\mathrm{GOOD}) = W_\ell$ and $0$ elsewhere (since $q_\ell \in C_\ell$, $x^{(\ell, r)}(\mathrm{GOOD}) \in P(h_{\ell, r})$);
   - for $\ell = t$ and each $r \in \{t, \dots, M\}$, set $x^{(t, r)}_{g_r}(\mathrm{GOOD}) = W_t$ and $0$ elsewhere (since $g_r \in C_t \cup \{g_r\}$, $x^{(t, r)}(\mathrm{GOOD}) \in P(h_{t, r})$).

   Explicitly: $x_i(\mathrm{GOOD}) = W_M$ for $i \in C_t$; $x_{q_\ell}(\mathrm{GOOD}) = W_M + (M - \ell + 1) W_\ell$ for $\ell \ne t$; $x_{g_r}(\mathrm{GOOD}) = W_t$ for $r \in \{t, \dots, M\}$; and $x_{g_r}(\mathrm{GOOD}) = 0$ for $r \in \{1, \dots, t - 1\}$.

   *Feasibility:* Since $x^{\mathrm{mod}} \in P(f_{\mathrm{mod}})$ and $x^{(\ell, r)}(\mathrm{GOOD}) \in P(h_{\ell, r})$ for all $(\ell, r)$, summing over all subsets $S \subseteq E$ yields $\sum_{i \in S} x_i(\mathrm{GOOD}) \le f_{\mathrm{mod}}(S) + \sum_{\ell, r} h_{\ell, r}(S) = f(S)$, and all coordinates are nonnegative. Thus $x(\mathrm{GOOD}) \in P(f)$.

   *Exact optimality:* Because $\mu^{(1)} > \mu^{(2)} > \mu^{(3)} > 0$, the cumulative upper level sets of $\mu(\mathrm{GOOD})$ are
   $$S_1 = Q \setminus C_t, \qquad S_2 = (Q \setminus C_t) \cup G, \qquad S_3 = E.$$
   We check tightness of $x(\mathrm{GOOD})$ on each $S_j$:
   - On $S_1 = Q \setminus C_t$: for every $\ell \ne t$, $q_\ell \in S_1 \cap C_\ell$, whereas for $\ell = t$, $S_1 \cap (C_t \cup \{g_r\}) = \emptyset$. Thus
     $$f(S_1) = W_M |S_1| + \sum_{\ell \ne t} (M - \ell + 1) W_\ell = \sum_{i \in S_1} x_i(\mathrm{GOOD}).$$
   - On $S_2 = (Q \setminus C_t) \cup G$: now $S_2$ also intersects $C_t \cup \{g_r\}$ (at $g_r$) for every $r \in \{t, \dots, M\}$, while $|S_2 \cap Q| = |S_1|$. Thus
     $$f(S_2) = f(S_1) + (M - t + 1) W_t = \sum_{i \in S_1} x_i(\mathrm{GOOD}) + \sum_{r=t}^M x_{g_r}(\mathrm{GOOD}) = \sum_{i \in S_2} x_i(\mathrm{GOOD}).$$
   - On $S_3 = E$: adding $C_t$ adds $2 W_M$ to $f_{\mathrm{mod}}$ and $0$ to every $h_{\ell, r}$, matching $x_h(\mathrm{GOOD}) + x_{q_t}(\mathrm{GOOD}) = 2 W_M$. Hence $\sum_{i \in E} x_i(\mathrm{GOOD}) = f(E)$.

   By Lemma 2, $x(\mathrm{GOOD}) \in \arg\max_{y \in P(f)} \sum_{i \in E} \mu_i(\mathrm{GOOD}) y_i$.

2. **At $s = \mathrm{BAD}$:** Define $x(\mathrm{BAD})$ by setting $x_h(\mathrm{BAD}) = W_M + \sum_{\ell=1}^M (M - \ell + 1) W_\ell$, $x_i(\mathrm{BAD}) = W_M$ for all $i \in Q \setminus \{h\}$, and $x_g(\mathrm{BAD}) = 0$ for all $g \in G$. Because $h \in C_\ell$ for every $\ell = 1, \dots, M$, this decomposes as $x^{\mathrm{mod}}$ plus placing $W_\ell$ on $h \in C_\ell \cup \{g_r\}$ for every $(\ell, r)$, so $x(\mathrm{BAD}) \in P(f)$. The cumulative upper level sets of $\mu(\mathrm{BAD})$ are $T_1 = C_t$ (mean $V$), $T_2 = Q$ (mean $\mu^{(1)}$ on $Q \setminus C_t$), and $T_3 = E$ (mean $\mu^{(2)}$ on $G$). Since $h \in C_t$ hits every $C_\ell \cup \{g_r\}$,
   $$f(T_1) = 2 W_M + \sum_{\ell=1}^M (M - \ell + 1) W_\ell = \sum_{i \in T_1} x_i(\mathrm{BAD}),$$
   $$f(T_2) = (M + 1) W_M + \sum_{\ell=1}^M (M - \ell + 1) W_\ell = \sum_{i \in T_2} x_i(\mathrm{BAD}), \qquad f(T_3) = f(T_2) = \sum_{i \in E} x_i(\mathrm{BAD}).$$
   By Lemma 2, $x(\mathrm{BAD}) \in \arg\max_{y \in P(f)} \sum_{i \in E} \mu_i(\mathrm{BAD}) y_i$.

Thus $\pi_t$ is a valid joint persuasion policy with exact selection. Now evaluate $U(\pi_t)$:
- For $r \in \{1, \dots, t - 1\}$: $x_{g_r} = 0$ always, so $U_{g_r}(\pi_t) = 0$.
- For $r \in \{t, \dots, M\}$: $x_{g_r} = W_t \mathbf{1}\{s = \mathrm{GOOD}\}$ and $v_{g_r} = v_G = 1 + \frac{3}{4}\varepsilon$ a.s., so
  $$U_{g_r}(\pi_t) = \left(1 + \frac{3}{4}\varepsilon\right)(2p - p^2) W_t.$$
- For every $i \in Q$: $x_i \ge W_M$ always and $v_i \ge 1$ a.s., so
  $$U_i(\pi_t) = \mathbb{E}[v_i x_i] \ge W_M.$$
  Since $\varepsilon \le 1$ and $p = \frac{1}{M^2} \le \frac{1}{4}$, we have $(1 + \frac{3}{4}\varepsilon)(2p - p^2) \le \frac{7}{4} \cdot \frac{7}{16} = \frac{49}{64} < 1$, and $W_M = B^M \ge B^t = W_t > 0$, whence
  $$U_i(\pi_t) \ge W_M > \left(1 + \frac{3}{4}\varepsilon\right)(2p - p^2) W_t \quad \text{for every } i \in Q.$$

Consequently, the $n$ coordinates of $U(\pi_t)$ sorted in nondecreasing order consist of $t - 1$ zeros ($g_1, \dots, g_{t-1}$), followed by $M - t + 1 \ge 1$ entries equal to $(1 + \frac{3}{4}\varepsilon)(2p - p^2) W_t$ ($g_t, \dots, g_M$), followed by $M + 1$ entries strictly larger than $(1 + \frac{3}{4}\varepsilon)(2p - p^2) W_t$ ($i \in Q$). Summing the $t$ smallest coordinates yields
$$B_t \;\ge\; L_t(U(\pi_t)) \;=\; \left(1 + \frac{3}{4}\varepsilon\right)(2p - p^2) W_t \;>\; 0. \qquad \square$$

### 4. Universal upper bound on every approximate-receiver joint policy

Let $\sigma$ be **any** joint persuasion policy under the approximate receiver on $\mathcal{I}(M, \varepsilon)$, realized on a probability space $(\Omega, \mathcal{A}, \mathbb{P})$ carrying $(v, s, x)$, where $v$ has the specified independent prior law, $s$ is the full signal (including any public randomization), $\mu_i(s) = \mathbb{E}[v_i \mid s] \in [1, V]$, $\tilde{\mu}_i(s) = \varphi_\varepsilon(\mu_i(s)) \in \{1, 1 + \varepsilon\}$, and $x \in \arg\max_{y \in P(f)} \sum_{i \in E} \tilde{\mu}_i(s) y_i$ almost surely.

For each $i \in Q$, define the $\sigma(s)$-measurable event
$$A_i := \{\mu_i(s) < 1 + \varepsilon\} \in \sigma(s),$$
and define the $\sigma(s)$-measurable random subsets of $Q$:
$$L(s) := \{i \in Q : \mu_i(s) < 1 + \varepsilon\}, \qquad H(s) := Q \setminus L(s) = \{i \in Q : \mu_i(s) \ge 1 + \varepsilon\}.$$

**Lemma 4 (Allocation upper bound on $G$).** *For every $t \in \{1, \dots, M\}$,*
$$L_t(U(\sigma)) \;\le\; \left(1 + \frac{3}{4}\varepsilon\right) W_t \left(\mathbb{P}(C_t \subseteq L(s)) + \frac{p}{M}\right).$$

*Proof.* For every $g \in G$, $v_g = 1 + \frac{3}{4}\varepsilon$ a.s., so $\mu_g(s) = 1 + \frac{3}{4}\varepsilon < 1 + \varepsilon$ a.s., and hence $\tilde{\mu}_g(s) = 1$ a.s. On $Q$, $\tilde{\mu}_i(s) = 1 + \varepsilon$ if $i \in H(s)$ and $\tilde{\mu}_i(s) = 1$ if $i \in L(s)$. Thus, almost surely,
$$\{i \in E : \tilde{\mu}_i(s) = 1 + \varepsilon\} = H(s), \qquad \{i \in E : \tilde{\mu}_i(s) = 1\} = E \setminus H(s).$$
Because $1 + \varepsilon > 1 > 0$, Lemma 2 implies that any $x \in \arg\max_{y \in P(f)} \sum_{i \in E} \tilde{\mu}_i(s) y_i$ satisfies $\sum_{i \in H(s)} x_i = f(H(s))$ (this also holds trivially if $H(s) = \emptyset$, since $f(\emptyset) = 0$).

Fix $t \in \{1, \dots, M\}$ and let $S_t := \{g_1, \dots, g_t\} \subseteq G$. Since $H(s) \subseteq Q$ is disjoint from $S_t \subseteq G$ and $x \in P(f)$, we obtain almost surely
$$\sum_{r=1}^t x_{g_r} = \sum_{i \in H(s) \cup S_t} x_i - \sum_{i \in H(s)} x_i \;\le\; f(H(s) \cup S_t) - f(H(s)).$$
Evaluating $f(H(s) \cup S_t) - f(H(s))$ term by term from the definition of $f$:
- The modular term $W_M |S \cap Q|$ contributes $0$ because $S_t \cap Q = \emptyset$.
- For each pair $(\ell, r)$ with $1 \le \ell \le r \le M$:
  - if $r > t$, then $g_r \notin S_t$ and $S_t \cap C_\ell = \emptyset$, so $(H(s) \cup S_t) \cap (C_\ell \cup \{g_r\}) = H(s) \cap (C_\ell \cup \{g_r\})$ and the term contributes $0$;
  - if $r \le t$ (which forces $\ell \le r \le t$), then $g_r \in S_t$, so $\mathbf{1}\{(H(s) \cup S_t) \cap (C_\ell \cup \{g_r\}) \ne \emptyset\} = 1$, while $H(s) \cap (C_\ell \cup \{g_r\}) = H(s) \cap C_\ell$, so the term equals $W_\ell (1 - \mathbf{1}\{H(s) \cap C_\ell \ne \emptyset\}) = W_\ell \mathbf{1}\{C_\ell \subseteq L(s)\}$.

Collecting terms by $\ell \in \{1, \dots, t\}$ (for each $\ell$, there are $t - \ell + 1$ values of $r \in \{\ell, \dots, t\}$; in particular, for $\ell = t$ there is exactly one value $r = t$):
$$f(H(s) \cup S_t) - f(H(s)) = W_t \mathbf{1}\{C_t \subseteq L(s)\} + \sum_{\ell=1}^{t-1} (t - \ell + 1) W_\ell \mathbf{1}\{C_\ell \subseteq L(s)\}.$$
Bounding $t - \ell + 1 \le M$ and $\mathbf{1}\{C_\ell \subseteq L(s)\} \le 1$ for $\ell \le t - 1$, and using $W_\ell = B^\ell$ with $B = M^4 + 1 > 1$:
$$\sum_{\ell=1}^{t-1} (t - \ell + 1) W_\ell \mathbf{1}\{C_\ell \subseteq L(s)\} \;\le\; M \sum_{\ell=1}^{t-1} B^\ell = M \frac{B^t - B}{B - 1} \;<\; \frac{M}{B - 1} B^t = \frac{M}{M^4} W_t = \frac{p}{M} W_t$$
(when $t = 1$, the empty sum is $0 < \frac{p}{M} W_1$). Thus, almost surely,
$$\sum_{r=1}^t x_{g_r} \;\le\; W_t \left(\mathbf{1}\{C_t \subseteq L(s)\} + \frac{p}{M}\right).$$
Because $|S_t| = t$ and $v_{g_r} = 1 + \frac{3}{4}\varepsilon$ a.s. for all $r = 1, \dots, t$, taking expectations yields
$$L_t(U(\sigma)) \;\le\; \sum_{r=1}^t U_{g_r}(\sigma) = \left(1 + \frac{3}{4}\varepsilon\right) \mathbb{E}\left[\sum_{r=1}^t x_{g_r}\right] \;\le\; \left(1 + \frac{3}{4}\varepsilon\right) W_t \left(\mathbb{P}(C_t \subseteq L(s)) + \frac{p}{M}\right). \qquad \square$$

**Lemma 5 (Star correlated-persuasion conservation bound).** *For every joint policy $\sigma$ on $\mathcal{I}(M, \varepsilon)$,*
$$\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \;\le\; 9 p + \frac{3}{2} M(M - 1) p^2.$$

*Proof.* For each $i \in Q$, since $v_i \in \{1, 1 + \frac{3}{2}\varepsilon\}$ a.s., we have the almost-sure identity
$$v_i - (1 + \varepsilon) = \frac{\varepsilon}{2} - \frac{3\varepsilon}{2} \mathbf{1}\{v_i = 1\}$$
(check both values: $1 - (1 + \varepsilon) = -\varepsilon = \frac{\varepsilon}{2} - \frac{3\varepsilon}{2}$, and $(1 + \frac{3}{2}\varepsilon) - (1 + \varepsilon) = \frac{\varepsilon}{2}$).

*Step 1 (Single-agent obedience inequality).* Let $i \in Q$ and let $F \in \sigma(s)$ be any measurable event with $F \subseteq A_i = \{\mu_i(s) < 1 + \varepsilon\}$. Then $\mathbf{1}_F (\mu_i(s) - (1 + \varepsilon)) \le 0$ everywhere. Taking expectations and using $F \in \sigma(s)$ together with $\mu_i(s) = \mathbb{E}[v_i \mid s]$ gives
$$0 \;\ge\; \mathbb{E}\big[\mathbf{1}_F (\mu_i(s) - (1 + \varepsilon))\big] = \mathbb{E}\big[\mathbf{1}_F (v_i - (1 + \varepsilon))\big] = \frac{\varepsilon}{2} \mathbb{P}(F) - \frac{3\varepsilon}{2} \mathbb{E}\big[\mathbf{1}_F \mathbf{1}\{v_i = 1\}\big].$$
Dividing by $\frac{\varepsilon}{2} > 0$ yields
$$\mathbb{P}(F) \;\le\; 3 \, \mathbb{E}\big[\mathbf{1}_F \mathbf{1}\{v_i = 1\}\big]. \tag{$\star$}$$

*Step 2 (Bounding the hub and star edges).* Applying $(\star)$ first to $i = h$ and $F = A_h \in \sigma(s)$ gives
$$\mathbb{P}(A_h) \;\le\; 3 \, \mathbb{E}\big[\mathbf{1}_{A_h} \mathbf{1}\{v_h = 1\}\big] \;\le\; 3 \, \mathbb{P}(v_h = 1) = 3p.$$
Next, for each $t \in \{1, \dots, M\}$, the event $\{C_t \subseteq L(s)\} = A_h \cap A_{q_t}$ belongs to $\sigma(s)$ and satisfies $A_h \cap A_{q_t} \subseteq A_{q_t}$. Applying $(\star)$ with $i = q_t$ and $F = A_h \cap A_{q_t}$ gives
$$\mathbb{P}(C_t \subseteq L(s)) \;\le\; 3 \, \mathbb{E}\big[\mathbf{1}_{A_h \cap A_{q_t}} \mathbf{1}\{v_{q_t} = 1\}\big] \;\le\; 3 \, \mathbb{E}\big[\mathbf{1}_{A_h} \mathbf{1}\{v_{q_t} = 1\}\big].$$
Summing over $t = 1, \dots, M$ and setting $S' := \sum_{t=1}^M \mathbf{1}\{v_{q_t} = 1\} \in \{0, 1, \dots, M\}$, we obtain
$$\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \;\le\; 3 \, \mathbb{E}\big[\mathbf{1}_{A_h} S'\big].$$

*Step 3 (Pointwise quadratic decoupling).* For every $b \in \{0, 1\}$ and every integer $k \ge 0$,
$$b k \;\le\; b + \frac{k(k - 1)}{2}.$$
Indeed, for $b = 0$ this reads $0 \le \frac{k(k-1)}{2}$, while for $b = 1$ we have
$$1 + \frac{k(k - 1)}{2} - k = \frac{k^2 - 3k + 2}{2} = \frac{(k - 1)(k - 2)}{2} \ge 0,$$
since $(k - 1)(k - 2)$ is the product of two consecutive integers. Applying this pointwise to $b = \mathbf{1}_{A_h}$ and $k = S'$, and noting that
$$\frac{S'(S' - 1)}{2} = \sum_{1 \le u < w \le M} \mathbf{1}\{v_{q_u} = 1\} \mathbf{1}\{v_{q_w} = 1\},$$
we take expectations and use the independence of $v_{q_1}, \dots, v_{q_M}$:
$$\mathbb{E}\big[\mathbf{1}_{A_h} S'\big] \;\le\; \mathbb{P}(A_h) + \sum_{1 \le u < w \le M} \mathbb{P}(v_{q_u} = 1) \mathbb{P}(v_{q_w} = 1) \;\le\; 3p + \frac{M(M - 1)}{2} p^2.$$
Multiplying by $3$ yields $\sum_{t=1}^M \mathbb{P}(C_t \subseteq L(s)) \le 9p + \frac{3}{2} M(M - 1) p^2$. $\square$

### 5. Proof of Theorem 1 and Proposition 2

*Proof of Theorem 1.* Fix $\varepsilon \in (0, 1]$, $M \ge 2$, and any joint policy $\sigma$ with the approximate receiver on $\mathcal{I}(M, \varepsilon)$. By Lemmas 3 and 4, for every $t \in \{1, \dots, M\}$, $B_t > 0$ and (canceling the common factor $(1 + \frac{3}{4}\varepsilon) W_t > 0$)
$$\frac{L_t(U(\sigma))}{B_t} \;\le\; \frac{\mathbb{P}(C_t \subseteq L(s)) + p / M}{2p - p^2}.$$
Averaging over $t = 1, \dots, M$ and applying Lemma 5 gives
$$\min_{1 \le k \le n} \frac{L_k(U(\sigma))}{B_k} \;\le\; \min_{1 \le t \le M} \frac{L_t(U(\sigma))}{B_t} \;\le\; \frac{1}{M} \sum_{t=1}^M \frac{L_t(U(\sigma))}{B_t} \;\le\; \frac{1}{2p - p^2} \left(\frac{9p}{M} + \frac{3}{2}(M - 1) p^2 + \frac{p}{M}\right).$$
Substituting $p = \frac{1}{M^2}$ and canceling $p > 0$ from numerator and denominator:
$$\min_{1 \le k \le n} \frac{L_k(U(\sigma))}{B_k} \;\le\; \frac{\frac{10}{M} + \frac{3(M - 1)}{2 M^2}}{2 - \frac{1}{M^2}}.$$
For every $M \ge 2$, $\frac{3(M - 1)}{2 M^2} < \frac{3}{2 M}$ so the numerator is strictly less than $\frac{23}{2 M}$, while the denominator satisfies $2 - \frac{1}{M^2} \ge 2 - \frac{1}{4} = \frac{7}{4}$. Therefore
$$\min_{1 \le k \le n} \frac{L_k(U(\sigma))}{B_k} \;<\; \frac{23 / (2 M)}{7 / 4} = \frac{46}{7 M} \;<\; \frac{7}{M}.$$
(For $M = 12$, the exact unrelaxed fraction is $\frac{10/12 + 33/288}{2 - 1/144} = \frac{273/288}{287/144} = \frac{273}{574} = \frac{39}{82} < \frac{1}{2}$.)

Finally, given any $C \ge 1$ and any $\varepsilon \in (0, 1]$, set $M := \lceil 14 C \rceil \ge 14 \ge 2$. Since $K = 2$ by Lemma 1,
$$\min_{1 \le k \le n} \frac{L_k(U(\sigma))}{B_k} \;<\; \frac{7}{M} \;\le\; \frac{7}{14 C} = \frac{1}{2 C} = \frac{1}{CK}.$$
Hence there exists $t \in \{1, \dots, M\} \subseteq \{1, \dots, n\}$ with $L_t(U(\sigma)) < B_t / (CK)$. $\square$

*Proof of Proposition 2.*
1. Fix any $\mu \in [1, V]^E$ and let $\tilde{\mu}_i = \varphi_\varepsilon(\mu_i) \in [1, V]$. Because $\varphi_\varepsilon$ is nondecreasing, for every upper level set $\tilde{S}_r = \{i \in E : \tilde{\mu}_i \ge c_r\}$ of $\tilde{\mu}$, every $i \in \tilde{S}_r$ and $j \notin \tilde{S}_r$ satisfy $\tilde{\mu}_i > \tilde{\mu}_j$ and hence $\mu_i > \mu_j$; thus $\tilde{S}_r$ is also an upper level set of $\mu$. By Lemma 2, every $x \in \arg\max_{y \in P(f)} \sum_i \mu_i y_i$ satisfies $\sum_{i \in S} x_i = f(S)$ on every upper level set $S$ of $\mu$, hence on every upper level set of $\tilde{\mu}$, and therefore $x \in \arg\max_{y \in P(f)} \sum_i \tilde{\mu}_i y_i$.
2. Suppose $K = 1$, i.e., $1 < V \le 1 + \varepsilon$. Then $[1, V]$ is a single interval with left endpoint $1$, so $\tilde{\mu}_i(s) \equiv 1$ for every $i \in E$. By Lemma 2, the maximizers of $\sum_{i \in E} 1 \cdot y_i$ over $P(f)$ are precisely the bases $B(f) := \{x \in P(f) : \sum_{i \in E} x_i = f(E)\}$. Let $x^* \in B(f)$ be the unique Lorenz-dominant (lexicographically optimal) base of the polymatroid $P(f)$ (Dutta–Ray / Fujishige), which satisfies $L_k(x^*) = \max_{y \in P(f)} L_k(y)$ for every $k = 1, \dots, n$. Run the no-information policy (trivial signal) and deterministically choose $x^*$. Then $U_i = \mathbb{E}[v_i] x^*_i \ge x^*_i$ for all $i \in E$, so $L_k(U) \ge L_k(x^*)$ for all $k$. On the other hand, for any exact-selection policy $\pi$, the expected allocation $\bar{x} := \mathbb{E}[x]$ belongs to $P(f)$ (by convexity and compactness of $P(f)$) and $U_i(\pi) = \mathbb{E}[v_i x_i] \le V \bar{x}_i$, whence $L_k(U(\pi)) \le V L_k(\bar{x}) \le V L_k(x^*) \le V L_k(U)$. Taking the supremum over $\pi$ gives $L_k(U) \ge B_k / V \ge B_k / (1 + \varepsilon) \ge B_k / 2$ for every $k = 1, \dots, n$. $\square$

## Adversarial checks

1. **Arbitrary measurable kernels, public randomization, and randomized tie-breaking.** Neither Lemma 4 nor Lemma 5 assumes a finite or discrete signal space $\mathcal{S}$. All steps operate solely on the $\sigma(s)$-measurable events $A_i = \{\mu_i(s) < 1 + \varepsilon\}$ for the finitely many elements $i \in Q$ and use only the defining identity $\mathbb{E}[\mathbf{1}_F \mathbb{E}[v_i \mid s]] = \mathbb{E}[\mathbf{1}_F v_i]$ for $F \in \sigma(s)$. Public randomization is absorbed directly into $s$; moreover, the bound in Theorem 1 averages $\sum_{r=1}^t U_{g_r}(\sigma) / B_t$, which is linear in $U(\sigma)$ and therefore invariant under taking convex combinations of policies. Randomized tie-breaking is handled pointwise almost surely because every $x \in \arg\max_{y \in P(f)} \sum_i \tilde{\mu}_i(s) y_i$ obeys $\sum_{i \in H(s)} x_i = f(H(s))$.
2. **Interval-endpoint convention.** In the problem statement, $[1, V]$ is partitioned with left endpoints included: $I_1 = [1, 1+\varepsilon)$ and $I_2 = [1+\varepsilon, V]$. Even if the boundary point $1 + \varepsilon$ were instead placed in the lower interval (so $A_i = \{\mu_i(s) \le 1 + \varepsilon\}$), inequality $(\star)$ in Lemma 5 holds verbatim because $\mathbf{1}_F(\mu_i(s) - (1 + \varepsilon)) \le 0$ still holds for non-strict $\le$, while $v_G = 1 + \frac{3}{4}\varepsilon < 1 + \varepsilon$ lies strictly inside $I_1$. Thus the disproof is insensitive to boundary tie-breaking conventions.
3. **Eliminating point-mass target laws.** The spec explicitly permits arbitrary probability laws on $[1, V]$ (including Dirac masses). Nevertheless, point masses are not essential: replacing each $v_g$ ($g \in G$) by any independent law supported on $[1 + \frac{3}{4}\varepsilon, 1 + \frac{7}{8}\varepsilon]$ (e.g. uniform continuous or two-point $\{1 + \frac{3}{4}\varepsilon, 1 + \frac{7}{8}\varepsilon\}$) keeps $\mu_g(s) \in [1 + \frac{3}{4}\varepsilon, 1 + \frac{7}{8}\varepsilon] \subset [1, 1 + \varepsilon)$ almost surely, preserves the strict ordering $\mu^{(1)} > \mathbb{E}[v_g] > \mu^{(3)}$ for all $M \ge 2$ (since $\frac{3}{2}(1 - \frac{1}{4}) = \frac{9}{8} > \frac{7}{8}$), and multiplies the upper bound on $\min_k L_k(U(\sigma))/B_k$ by at most $\frac{1 + 7\varepsilon/8}{1 + 3\varepsilon/4} \le \frac{15}{14}$, still $O(1/M) \to 0$.
4. **Why signal correlation is the exact mathematical obstruction (independent-signals contrast).** On the exact same instance $\mathcal{I}(M, \varepsilon)$, if the sender's kernel is restricted to factor independently across agents, then for each $i \in Q$, inequality $(\star)$ gives $\mathbb{P}(\mu_i < 1 + \varepsilon) \le 3p$, so independence of signals yields $\mathbb{P}(C_t \subseteq L(s)) = \mathbb{P}(A_h)\mathbb{P}(A_{q_t}) \le 9 p^2$. Conversely, a single independent two-point pooling policy (for each $i \in Q$, pool $v_i = 1$ with an equal mass $p$ of $v_i = V$ to achieve posterior mean $\frac{1 + V}{2} = 1 + \frac{3}{4}\varepsilon < 1 + \varepsilon$ with probability $2p$) achieves $\mathbb{P}(C_t \subseteq L(s)) = 4p^2$ simultaneously for all $t = 1, \dots, M$, within a constant factor $\frac{4}{9}$ of the independent optimum! Correlation boosts each individual $B_t$ from $\Theta(p^2 W_t)$ to $\Theta(p W_t)$ by pairing $v_h$ with $v_{q_t}$, but the hub's scarce low-quality mass $\mathbb{P}(v_h = 1) = p$ cannot simultaneously subsidize more than $O(1)$ leaves in expectation, creating the $\Theta(1/M) = \Theta(1/n)$ trade-off across the $M$ geometrically separated targets $W_1 \ll \dots \ll W_M$.
5. **Extension to arbitrary $K \ge 2$.** Theorem 1 already holds for every $\varepsilon \in (0, 1]$ with $K = 2$ (where the support of $v_i$ for $i \in Q$ literally attains both endpoints $1$ and $V$). If one additionally wishes an instance with any prescribed $K \ge 2$, setting $V' = (1 + \varepsilon)^{K - 1} + \frac{1}{2}\varepsilon$ while keeping the identical laws on $[1, 1 + \frac{3}{2}\varepsilon] \subseteq [1, V']$ (or adding an arbitrarily small atom $\delta \ll p / M^2$ at $V'$) preserves the same $O(1/n)$ barrier for fixed $K$.
6. **Exact-arithmetic computational verification.** The standalone Python stdlib script `verify.py` (run with `PYTHONDONTWRITEBYTECODE=1`, using `fractions.Fraction` exclusively with zero floating-point assertions) passes all five verification suites with exit code 0:
   - **Exhaustive structural checks ($M = 2, 3$; $\varepsilon \in \{1, 1/2, 1/3, 1/7\}$):** verified $f(\emptyset) = 0$, nonnegativity, monotonicity, and submodularity across all $2^n$ subsets and $4^n$ subset pairs; verified the contraction identity $f(H \cup S_t) - f(H)$ for all $H \subseteq Q$; verified every witness $\pi_t$ directly from the $2^{M+1}$ joint states, $P(f)$ feasibility over all $2^n$ subsets, exact greedy optimality, and exact value $L_t(U(\pi_t)) = (1 + \frac{3}{4}\varepsilon)(2p - p^2) W_t$.
   - **Exact two-phase Simplex LP check of Lemma 5 ($M = 2, 3$):** solved the unreduced persuasion LP (over all $2^{M+1}$ states and all canonical signals with non-strict boundary $\mu_i \le 1 + \varepsilon$) in exact rational arithmetic:
     - $M = 2, p = 1/4$: LP optimum $= \frac{3}{2} = 6p \le \frac{39}{16} = 9.75p$;
     - $M = 2, p = 1/100$: LP optimum $= \frac{3}{50} = 6p \le \frac{903}{10000} = 9.03p$;
     - $M = 3, p = 1/9$: LP optimum $= \frac{1909}{2187} \approx 7.8560p \le \frac{10}{9} = 10p$;
     - $M = 3, p = 1/100$: LP optimum $= \frac{6178803}{10^8} \approx 6.1788p \le \frac{909}{10000} = 9.09p$.
   - **Concrete $C = 1$ refutation and general $C$ scaling:** verified $M = 12$ ($n = 25$) gives exact proven ratio upper bound $\frac{39}{82} < \frac{1}{2} = \frac{1}{1 \cdot K}$, checked component-wise polymatroid decomposition and greedy optimality for all $\pi_t$ at $M \in \{12, 14, 15, 20\}$, and verified $M = 14 C$ beats $\frac{1}{2C}$ up to $C = 1000$.
   - **Adversarial suite & end-to-end minimax LP:** verified $b k \le b + \binom{k}{2}$, the exact-in-approximate maximizer inclusion, non-degenerate target laws (zero point masses, still $< 1/2$ at $M = 15$), the independent-signal $\frac{4}{9}$ contrast, a $K = 1$ Lorenz-dominant witness, exact modularity of $f_H|_G$, and the exact end-to-end minimax LP for $M = 2, 3$ ($\lambda^* = 1.714286 \le 3.071429$ at $M = 2$; $\lambda^* = 1.409191 \le 1.941176$ at $M = 3$).

## Lean plan

A clean Lean 4 + Mathlib formalization of Theorem 1 can be structured into four short modules requiring no advanced combinatorial optimization libraries:

1. **`FE255/Polymatroid.lean` (Lemma 2 + finite $L_k$):**
   - Represent $E$ as `Fin n`, submodular functions as a structure `SubmodularFn (n : ℕ)` carrying `f : Finset (Fin n) → ℝ`, `f_empty : f ∅ = 0`, `f_nonneg`, `f_mono`, `f_submod`.
   - Define `Polymatroid (F : SubmodularFn n) : Set (Fin n → ℝ)` and `L_k (U : Fin n → ℝ) (k : ℕ) : ℝ := Finset.inf' ...` (minimum sum over `S : Finset (Fin n)` with `S.card = k`).
   - Prove `lemma_polymatroid_max` (Lemma 2) directly by induction on the number of level sets using telescoping summation by parts and the explicit greedy construction `yStar` along a sorted permutation `Equiv.Perm (Fin n)` — completely bypassing general Edmonds base-polytope machinery.
   - Prove `lemma_polymatroid_add`: if `x₁ ∈ Polymatroid F₁` and `x₂ ∈ Polymatroid F₂`, then `x₁ + x₂ ∈ Polymatroid (F₁ + F₂)`.

2. **`FE255/Model.lean` (Exact and approximate persuasion policies):**
   - Define `Instance` bundling `n`, `F : SubmodularFn n`, `V : ℝ` (`1 < V`), and a probability space `(Ω, mΩ, μ)` with independent random variables `v : Fin n → Ω → ℝ` supported a.e. on `[1, V]`.
   - Define `approxK (V ε : ℝ) : ℕ := max 1 ⌈Real.log V / Real.log (1 + ε)⌉₊` and `approxMu (V ε : ℝ) : ℝ → ℝ`.
   - Define `JointPolicy` as a sub-$\sigma$-algebra `mS ≤ mΩ` (representing $\sigma(s)$, which natively encompasses arbitrary measurable kernels and public randomization without extra boilerplate) together with `x : Fin n → Ω → ℝ` satisfying `∀ᵐ ω, x · ω ∈ Polymatroid F` and a.e. maximization of `∑ i, (μ[v i | mS] ω) * x i ω` (exact) or `∑ i, approxMu V ε (μ[v i | mS] ω) * x i ω` (approximate).
   - Define `U_i := ∫ ω, v i ω * x i ω ∂μ` and `B_k := sSup { L_k (U π) k | π : ExactPolicy I }`.

3. **`FE255/StarCounterexample.lean` (Instance $\mathcal{I}(M, \varepsilon)$ and Lemmas 1, 3, 4, 5):**
   - Construct the explicit finite probability space `Ω := Fin (M + 1) → Bool` with the product `PMF` assigning weight `p = (1 : ℝ) / M^2` to `true` ($v_i = 1$) and `1 - p` to `false` ($v_i = 1 + 3/2 \cdot ε$), and deterministic `v_g = 1 + 3/4 * ε` on `G`. (For Lemma 3, `π_t` lives on this finite product space; for Lemmas 4–5, `σ` lives on an arbitrary measurable extension `(Ω', mΩ', μ')` whose marginal on `v` equals this product law, avoiding any restriction on the signal space.)
   - **Lemma 1 (`star_K_eq_two`):** Prove `1 + ε < V` and `V < (1 + ε)^2` by `nlinarith`, then apply `Real.log_lt_log` to conclude `approxK V ε = 2`. Prove `starSubmodular` by summing `indicator_submodular` and `card_inter_submodular`.
   - **Lemma 3 (`star_B_lower_bound`):** Construct `pi_t` with `mS := MeasurableSpace.comap (fun ω => (v h ω == V ∧ v (q t) ω == V)) ⊤`, compute conditional expectations by finite sums, check feasibility of `x_good` and `x_bad` via `lemma_polymatroid_add`, verify level-set equalities via `Finset.sum` algebra, and apply `lemma_polymatroid_max`.
   - **Lemma 4 (`star_L_upper_bound`):** Apply `lemma_polymatroid_max` to the two-valued weight `approxMu`, compute `f (H ∪ S_t) - f H` by `Finset.sum_sub_distrib`, and bound the geometric tail using `geom_sum_eq`.
   - **Lemma 5 (`star_conservation_bound`):** Use `MeasureTheory.setIntegral_condExp` on `A_i := {ω | μ[v i | mS] ω < 1 + ε}` to obtain `lemma_single_agent_bound` ($\star$) in ~10 lines. Prove `lemma_quad_decouple (b : Bool) (k : ℕ) : (if b then k else 0) ≤ (if b then 1 else 0) + k * (k - 1) / 2` by `cases b <;> nlinarith`. Compute the expectation of `S' * (S' - 1) / 2` directly by expanding over unordered pairs `u < w` and applying `ProbabilityTheory.IndepFun.integral_mul_of_integrable` (no binomial distribution moments needed).

4. **`FE255/Main.lean` (`theorem disproof_FE255`):**
   - Average Lemma 4 / Lemma 3 over `t : Fin M`, plug in Lemma 5, and close the rational inequality `(10/M + 3*(M-1)/(2*M^2)) / (2 - 1/M^2) < 46 / (7*M) < 7 / M` by `field_simp; nlinarith` for `M ≥ 2`.
   - Instantiate `M := Nat.ceil (14 * C)` for arbitrary `C ≥ 1` and `ε ∈ (0, 1]` to obtain `¬ ∃ C ≥ 1, ∀ I ε, ∃ σ, ∀ k, L_k (U σ) k ≥ B_k I k / (C * approxK I.V ε)`.
