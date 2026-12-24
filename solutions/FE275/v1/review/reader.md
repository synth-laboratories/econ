# Comprehension check

**12/12 on the assessed page, including 2/2 on the required counterfactual (PASS).** This is an automated check. Human review remains pending.

An independent blind grader evaluated the [response](reader-response.md) against the [one-pager](../one-pager.md), all six [questions](../exercise.md), and the frozen [marking key](marking-key.md). No proof, prior work, hints, conversation history, or external files were accessed. The check tests whether the response accurately reconstructs the explanation and handles the required counterfactual; it does not measure human comprehension.

## Assessment record

- FE275 blind grading · 12/12 · Counterfactual 2/2 · Pass

## Recorded reasoning for each mark

1. **2/2** States the stage payoffs ($C$ costs $c$ and gives opponent $b$ with $b > c > 0$; $D$ transfers nothing), independent flips at rate $u \in (0, 1/2)$ giving $\tilde r_u = (1 - 2u)r + u$, and both partner conditions with nominal $p$ held fixed: $\lim_{u \downarrow 0} \pi_u(p, p) = b - c$ and $\pi_\varepsilon(p, p) \ge \pi_\varepsilon(q, p)$ for every nominal memory-$n$ deviation $q$, explicitly including strategies conditioning on both players' last $n$ realized action pairs.

2. **2/2** Substitutes $g_j = b a_j - c d_j$ to derive $a_j - g_j/b = (c/b)d_j$ and simplifies the candidate family to $\bigl(\frac{c}{b}\sum_{j=1}^n \lambda_j d_j + 1 - c/b - 2\varepsilon\bigr)/(1 - 2\varepsilon)$, noting it is reactive-$n$ and affine in $(d_1, \dots, d_n)$ with zero $(d_1, d_2)$ cross-difference. Computes $p(1,1,0) - p(1,0,0) - p(0,1,0) + p(0,0,0) = 1 - 3/4 - 1/2 + 1/2 = 1/4 \ne 0$ to exclude the counterexample from the candidate family.

3. **2/2** Notes $p$ depends only on $(d_1, d_2, d_3)$ and tabulates $f(d) = d_1 + d_3 + d_1 d_2 - d_2 d_3 \in \{0, 1, 2\}$ across all eight triples in $\{0, 1\}^3$, verifying $p \in \{1/2, 3/4, 1\} \subset [0, 1]$. Writes $\tilde p_{1/4}(d) = \frac{1}{2} + \frac{1}{8}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ and applies stationarity under $\mu_{1/4}(q, p)$—valid for any nominal memory-$3$ deviation $q$ regardless of self-history dependence—to cancel the coboundary $\mathbb{E}[X_{t-1}X_{t-2}] = \mathbb{E}[X_{t-2}X_{t-3}]$ and equate $\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = \mathbb{E}[X_t]$, yielding $\mathbb{E}[Y_t] = \frac{1}{2} + \frac{1}{4}\mathbb{E}[X_t]$ and $\pi_{1/4}(q, p) = 4\mathbb{E}[Y_t] - \mathbb{E}[X_t] = 2 = \pi_{1/4}(p, p)$.

4. **2/2** Uses $h(x, y) = x_1 + \frac{1}{2}x_2 + \frac{1}{2}x_3 - \frac{1}{2}x_2 x_3$ to verify $r(s, q(s)) + \mathbb{E}[h(S') \mid s, q(s)] - h(s) = 2$ pointwise at every state $s = (x, y)$ and choice $q(s) \in [0, 1]$, showing that $\tilde a = \tilde q_{1/4}(s)$ cancels between $-\tilde a$ and next-state $x_1' = X'$ and that the slot shift $(x_1', x_2', x_3') = (X', x_1, x_2)$ gives $\mathbb{E}[h(S') \mid s, q(s)] = \tilde a + \frac{1}{2}x_1 + \frac{1}{2}x_2 - \frac{1}{2}x_1 x_2$, cancelling every state-dependent term. Takes expectations under the finite-state stationary distribution $\mu_{1/4}(q, p)$ so $\mathbb{E}[h(S')] - \mathbb{E}[h(S)] = 0$, leaving $\pi_{1/4}(q, p) = 2$.

5. **2/2** Cites swap invariance of $\mu_u(p, p)$ to obtain $s(u) = \mathbb{E}[X_t] = \mathbb{E}[Y_t]$ and $\pi_u(p, p) = (b - c)s(u) = 3s(u)$. Substitutes $\tilde p_u(d) = \frac{1}{2} + \frac{1-2u}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ with nominal $p$ fixed, applies stationary cancellation to get $s(u) = \frac{1}{2} + \frac{1-2u}{2}s(u)$, solves $s(u) = 1/(1 + 2u)$, and verifies $\lim_{u \downarrow 0} \pi_u(p, p) = \lim_{u \downarrow 0} 3/(1 + 2u) = 3 = b - c$.

6. **2/2** Separates all three parts cleanly: (i) confirms validity ($p_1 \in \{0, 1/2, 1\} \subset [0, 1]$ from $f \in \{0, 1, 2\}$), reactivity in $(d_1, d_2, d_3)$, non-membership in the candidate affine family via cross-difference $p_1(1,1,0) - p_1(1,0,0) - p_1(0,1,0) + p_1(0,0,0) = 1 - 1/2 - 0 + 0 = 1/2 \ne 0$, and payoff equalization at $\varepsilon = 1/4$ via $\tilde p_{1,1/4}(d) = \frac{1}{4} + \frac{1}{4}f(d)$, giving $\mathbb{E}[Y_t] = \frac{1}{4} + \frac{1}{2}\mathbb{E}[X_t]$ and $\pi_{1/4}(q, p_1) = 4\mathbb{E}[Y_t] - 2\mathbb{E}[X_t] = 1 = \pi_{1/4}(p_1, p_1)$ for every nominal memory-$3$ deviation $q$ (with an accurate optional rescaled potential $h_1(x, y) = 2x_1 + x_2 + x_3 - x_2 x_3$); (ii) derives $\tilde p_{1,u}(d) = u + \frac{1-2u}{2}f(d)$, $s_1(u) = u + (1 - 2u)s_1(u)$, $2u\,s_1(u) = u$, hence $s_1(u) = 1/2$ (since $u > 0$) and $\pi_u(p_1, p_1) = 2s_1(u) = 1$ for all $u \in (0, 1/2)$, so $\lim_{u \downarrow 0} \pi_u(p_1, p_1) = 1 \ne 2 = b - c$ fails the partner limit; (iii) concludes correctly that $p_1$ is not a partner at $(4, 2, 1/4)$ and that $p_1$ alone neither proves nor rules out the existence of another reactive-$3$ partner at $(4, 2, 1/4)$.

The page, exercise, and marking key are mutually consistent.

## Version

- One-pager · `6cd823f81e38faf617c27d31601266fc11faede9bf8c9c0016bb467d5171c2a9`
- Assessment · `a160eb05f36196978ecb066ce599de9c10018850cb7276de84b8602977175d88`
- Marking key · `53b5509afe4f6ce17757fd5af15ee3b63a1dab833be9faeb3148127a17aea23a`
- Response · `3712876a1276dc17f9d834bb45a5c80a051cc1484ee3548ee1afaa0473029748`
