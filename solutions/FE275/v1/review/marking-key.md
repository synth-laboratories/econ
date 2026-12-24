# FE275 · Marking key

Six questions, 2 points each (**12 points total**). Award partial credit (1 point) only when the core mechanism is right and a minor step is missing or slipped.

## Q1 · Game, deviations, and partner definition (2 points)

- **2/2:** States stage payoffs ($C$ costs $c$ and gives opponent $b$ with $b > c > 0$; $D$ transfers nothing), independent flips at rate $u \in (0, 1/2)$ yielding $\tilde r_u = (1 - 2u)r + u$, and both partner conditions holding the nominal rule $p$ fixed: (i) $\lim_{u \downarrow 0} \pi_u(p, p) = b - c$ and (ii) $\pi_\varepsilon(p, p) \ge \pi_\varepsilon(q, p)$ for every nominal memory-$n$ strategy $q$, explicitly including deviations that condition on both players' last $n$ realized actions.
- **1/2:** Correctly states payoffs, error rule, and both partner conditions, but omits either that nominal $p$ is held fixed as $u \downarrow 0$ or that deviations $q$ may use both players' histories.
- **0/2:** Misstates the payoffs, error model, or partner conditions (e.g., treats $q$ as restricted to reactive-$n$ rules or lets $p$ vary with $u$).

## Q2 · Candidate affine family and cross-difference obstruction (2 points)

- **2/2:** Uses $g_j = b a_j - c d_j$ to simplify $a_j - g_j/b = (c/b)d_j$, obtaining $p(h) = \bigl(\frac{c}{b}\sum_{j=1}^n \lambda_j d_j + 1 - c/b - 2\varepsilon\bigr)/(1 - 2\varepsilon)$, which is reactive-$n$ and affine in $(d_1, \dots, d_n)$ (hence zero cross-difference in $(d_1, d_2)$). Computes the counterexample's cross-difference $p(1,1,0) - p(1,0,0) - p(0,1,0) + p(0,0,0) = 1 - 3/4 - 1/2 + 1/2 = 1/4 \ne 0$ to exclude it from the candidate family.
- **1/2:** Correctly simplifies the family to an affine function of $(d_1, \dots, d_n)$ or correctly computes the nonzero cross-difference $1/4$, but misses or miscalculates the other.
- **0/2:** Fails to show $a_j - g_j/b = (c/b)d_j$ and fails to give a valid non-membership proof.

## Q3 · Validity and stationary coboundary cancellation (2 points)

- **2/2:** Notes $p$ depends only on $(d_1, d_2, d_3)$ and $d_1 + d_3 + d_1 d_2 - d_2 d_3 \in \{0, 1, 2\}$ on $\{0, 1\}^3$, so $p \in \{1/2, 3/4, 1\} \subset [0, 1]$. Writes $\tilde p_{1/4}(d) = \frac{1}{2} + \frac{1}{8}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ and applies stationarity under $\mu_{1/4}(q, p)$ ($\mathbb E[X_{t-1}] = \mathbb E[X_{t-3}] = \mathbb E[X_t]$ and $\mathbb E[X_{t-1}X_{t-2}] = \mathbb E[X_{t-2}X_{t-3}]$), valid for any nominal memory-$3$ $q$ regardless of self-history dependence, yielding $\mathbb E[Y_t] = \frac{1}{2} + \frac{1}{4}\mathbb E[X_t]$ and $\pi_{1/4}(q, p) = 4\mathbb E[Y_t] - \mathbb E[X_t] = 2 = \pi_{1/4}(p, p)$.
- **1/2:** Correctly verifies validity and invokes coboundary cancellation, but misses either the explicit effective probability $\tilde p_{1/4}$ / payoff calculation or why cancellation holds for two-player-history deviations $q$.
- **0/2:** Fails to check probability bounds or misapplies the cancellation to non-stationary/reactive-only processes.

## Q4 · Bellman potential certificate (2 points)

- **2/2:** Uses $h(x, y) = x_1 + \frac{1}{2}x_2 + \frac{1}{2}x_3 - \frac{1}{2}x_2 x_3$ to verify the pointwise identity $r(s, q(s)) + \mathbb E[h(S') \mid s, q(s)] - h(s) = 2$ at every state $s = (x, y)$: the effective action $\tilde a = \tilde q_{1/4}(s)$ cancels between the stage cost $-\tilde a$ and expected next-state $x_1$, while $(x_1, x_2)$ shift into slots $(2, 3)$ so $\mathbb E[h(S') \mid s, q(s)] = \tilde a + \frac{1}{2}x_1 + \frac{1}{2}x_2 - \frac{1}{2}x_1 x_2$, cancelling all state-dependent terms in $r(s, q(s)) - h(s)$. Explains that taking expectation under the stationary distribution $\mu_{1/4}(q, p)$ cancels $\mathbb E[h(S')] - \mathbb E[h(S)] = 0$, leaving $\pi_{1/4}(q, p) = 2$.
- **1/2:** Correctly checks either the pointwise cancellation of $\tilde a$ and state terms or the stationary telescoping $\mathbb E[h(S')] = \mathbb E[h(S)]$, leaving the other incomplete.
- **0/2:** Fails to connect the potential identity to $\pi_{1/4}(q, p) = 2$.

## Q5 · Self-play payoff and vanishing-noise limit (2 points)

- **2/2:** Cites player-swap invariance of $\mu_u(p, p)$ to obtain $\mathbb E[X_t] = \mathbb E[Y_t] = s(u)$ and $\pi_u(p, p) = (b - c)s(u) = 3s(u)$. Substitutes $\tilde p_u(d) = \frac{1}{2} + \frac{1-2u}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ with nominal $p$ fixed, cancels $\mathbb E[X_{t-1}X_{t-2}] = \mathbb E[X_{t-2}X_{t-3}]$ and equates $\mathbb E[X_{t-1}] = \mathbb E[X_{t-3}] = s(u)$ to get $s(u) = \frac{1}{2} + \frac{1-2u}{2}s(u)$, solves $s(u) = 1/(1 + 2u)$, and concludes $\lim_{u \downarrow 0} \pi_u(p, p) = \lim_{u \downarrow 0} 3/(1 + 2u) = 3 = b - c$.
- **1/2:** Gets $s(u) = 1/(1 + 2u)$ and the limit $3$, but omits player-swap symmetry or the stationary cancellation step.
- **0/2:** Fails to derive $s(u) = 1/(1 + 2u)$ or evaluates the limit incorrectly (e.g., lets $\varepsilon \to 0$ by changing $p$).

## Q6 · Required counterfactual ($c = 2$, $p_1$) (2 points)

- **2/2:** Correctly separates all three parts:
  1. **Surviving properties:** $p_1$ is reactive-$3$ and valid ($p_1 \in \{0, 1/2, 1\} \subset [0, 1]$ since $d_1 + d_3 + d_1 d_2 - d_2 d_3 \in \{0, 1, 2\}$); it is outside the candidate affine family (cross-difference $p_1(1,1,0) - p_1(1,0,0) - p_1(0,1,0) + p_1(0,0,0) = 1 - 1/2 - 0 + 0 = 1/2 \ne 0$); and payoff equalization at $\varepsilon = 1/4$ survives ($\tilde p_{1,1/4}(d) = \frac{1}{4} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ gives $\mathbb E[Y_t] = \frac{1}{4} + \frac{1}{2}\mathbb E[X_t]$ and $\pi_{1/4}(q, p_1) = 4\mathbb E[Y_t] - 2\mathbb E[X_t] = 1 = \pi_{1/4}(p_1, p_1)$ for every nominal memory-$3$ deviation $q$).
  2. **Failing condition & derivation:** For every $u \in (0, 1/2)$, $\tilde p_{1,u}(d) = u + \frac{1-2u}{2}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$, so swap symmetry and stationary cancellation yield $s(u) = u + (1 - 2u)s(u)$, i.e., $2u\,s(u) = u$, hence $s(u) = 1/2$ (since $u > 0$) and $\pi_u(p_1, p_1) = (4 - 2) \cdot \frac{1}{2} = 1$. Therefore $\lim_{u \downarrow 0} \pi_u(p_1, p_1) = 1 \ne 2 = b - c$, so the partner limit fails.
  3. **Valid conclusion:** $p_1$ is not a partner at $(4, 2, 1/4)$, and ruling out $p_1$ alone does not determine whether some other reactive-$3$ partner exists at $(4, 2, 1/4)$.
- **1/2:** Correctly identifies that $p_1$ equalizes at $1$ and fails the vanishing-noise limit with $s(u) = 1/2$, $\pi_u(p_1, p_1) = 1 < 2$, but either omits one surviving check (e.g., cross-difference $1/2 \ne 0$ or validity) or overclaims that $p_1$'s failure alone rules out all reactive-$3$ partners at $(4, 2, 1/4)$.
- **0/2:** Fails to derive $s(u) = 1/2$ / $\pi_u(p_1, p_1) = 1$, or claims $p_1$ is a partner at $(4, 2, 1/4)$.
