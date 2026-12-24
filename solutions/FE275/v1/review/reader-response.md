# FE275 Blind Reader Comprehension Response

## 1. Game specification and partner definition

- **Stage payoffs:** In each round, two players simultaneously choose $C$ (indicator $1$) or $D$ (indicator $0$). Realized $C$ costs the focal player $c$ and grants the opponent benefit $b$, with $b > c > 0$; realized $D$ transfers nothing. For realized actions $(X_t, Y_t) \in \{0, 1\}^2$ (focal player's action $X_t$, opponent's action $Y_t$), the focal player's stage payoff is $b Y_t - c X_t$:
  - $(C, C) \mapsto b - c$,
  - $(C, D) \mapsto -c$,
  - $(D, C) \mapsto b$,
  - $(D, D) \mapsto 0$.
  (Consistently, the opponent's payoff $j$ rounds ago is $g_j = b a_j - c d_j$, where $a_j, d_j \in \{0,1\}$ denote cooperation $j$ rounds ago by the focal player and opponent, respectively.)
- **Implementation error rule:** Each player's intended action flips independently with error probability $u \in (0, 1/2)$, and both players observe both realized actions. Thus an intended cooperation probability $r \in [0, 1]$ becomes the effective cooperation probability
  $$\tilde r_u = (1 - 2u) r + u.$$
  (For any pair $(q, p)$ of nominal memory-$n$ rules and $u \in (0, 1/2)$, this induces a unique stationary distribution $\mu_u(q, p)$ and expected payoff $\pi_u(q, p) = b\mathbb{E}[Y_t] - c\mathbb{E}[X_t]$ for $q$ against $p$.)
- **Admissible deviations:** Every nominal memory-$n$ strategy $q$ mapping both players' last $n$ realized action pairs to an intended-$C$ probability in $[0, 1]$—explicitly including deviations that condition on both players' histories, not only reactive-$n$ deviations.
- **Partner conditions at fixed memory $n \ge 1$ and error $\varepsilon \in (0, 1/2)$:** A valid reactive-$n$ rule $p$ (mapping only $(d_1, \dots, d_n) \in \{0,1\}^n$ to $[0,1]$) is a partner at $\varepsilon$ if:
  1. **Zero-noise efficiency:** $\lim_{u \downarrow 0} \pi_u(p, p) = b - c$, **holding the nominal rule $p$ fixed** (along with the game parameters $n, b, c$) as the implementation error $u$ decreases to $0$.
  2. **No profitable deviation at $\varepsilon$:** $\pi_\varepsilon(p, p) \ge \pi_\varepsilon(q, p)$ for every nominal memory-$n$ deviation $q$ (including deviations using both players' last $n$ realized action pairs).

## 2. Candidate family simplification and separating algebraic feature

The candidate family consists of valid rules ($p(h) \in [0, 1]$ for all histories $h$) of the form
$$p(h) = \frac{\sum_{j=1}^n \lambda_j (a_j - g_j / b) + 1 - c/b - 2\varepsilon}{1 - 2\varepsilon}, \qquad \lambda_j \ge 0,\quad \sum_{j=1}^n \lambda_j = 1.$$
Substituting $g_j = b a_j - c d_j$ cancels $a_j$:
$$a_j - \frac{g_j}{b} = a_j - \frac{b a_j - c d_j}{b} = \frac{c}{b} d_j.$$
Hence every candidate rule depends only on opponent actions $(d_1, \dots, d_n)$ and simplifies to
$$p(d_1, \dots, d_n) = \frac{\frac{c}{b}\sum_{j=1}^n \lambda_j d_j + 1 - c/b - 2\varepsilon}{1 - 2\varepsilon} = \frac{1 - c/b - 2\varepsilon}{1 - 2\varepsilon} + \frac{c}{b(1 - 2\varepsilon)}\sum_{j=1}^n \lambda_j d_j.$$

**Separating algebraic feature:** Every member of the candidate family is **affine** in $(d_1, \dots, d_n)$, so it has no interaction terms and its cross-difference in $(d_1, d_2)$ vanishes identically:
$$p(1, 1, d_3, \dots, d_n) - p(1, 0, d_3, \dots, d_n) - p(0, 1, d_3, \dots, d_n) + p(0, 0, d_3, \dots, d_n) = 0.$$
By contrast, the counterexample contains the nonlinear interaction terms $\frac{1}{4}(d_1 d_2 - d_2 d_3)$, and its $(d_1, d_2)$ cross-difference at $d_3 = 0$ is nonzero:
$$p(1,1,0) - p(1,0,0) - p(0,1,0) + p(0,0,0) = 1 - \frac{3}{4} - \frac{1}{2} + \frac{1}{2} = \frac{1}{4} \ne 0.$$

## 3. Validity and coboundary cancellation for the counterexample

At $n = 3$, $b = 4$, $c = 1$, $\varepsilon = 1/4$, the counterexample is
$$p(d_1, d_2, d_3) = \frac{1}{2} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3).$$

- **Valid reactive-$3$ strategy:** It depends only on the opponent's last $3$ realized actions $(d_1, d_2, d_3) \in \{0, 1\}^3$ (not on own past actions), so it is reactive-$3$. Evaluating $f(d) = d_1 + d_3 + d_1 d_2 - d_2 d_3$ on all eight triples in $\{0, 1\}^3$:

  | $(d_1, d_2, d_3)$ | $f(d)$ | $p(d)$ |
  | --- | ---: | ---: |
  | $(0, 0, 0)$ | $0$ | $1/2$ |
  | $(0, 0, 1)$ | $1$ | $3/4$ |
  | $(0, 1, 0)$ | $0$ | $1/2$ |
  | $(0, 1, 1)$ | $0$ | $1/2$ |
  | $(1, 0, 0)$ | $1$ | $3/4$ |
  | $(1, 0, 1)$ | $2$ | $1$ |
  | $(1, 1, 0)$ | $2$ | $1$ |
  | $(1, 1, 1)$ | $2$ | $1$ |

  Since $f(d) \in \{0, 1, 2\}$, we have $p(d) \in \{1/2, 3/4, 1\} \subset [0, 1]$ on all eight inputs, so $p$ is a valid reactive-$3$ rule.

- **Why the nonlinear term drops out at $\varepsilon = 1/4$:** Here $1 - 2\varepsilon = 1/2$, so $p$'s effective cooperation probability is
  $$\tilde p_{1/4}(d_1, d_2, d_3) = \frac{1}{2} p(d_1, d_2, d_3) + \frac{1}{4} = \frac{1}{2} + \frac{1}{8}(d_1 + d_3 + d_1 d_2 - d_2 d_3).$$
  When any nominal memory-$3$ deviation $q$ (possibly using both players' histories) plays against $p$, let $X_t$ be $q$'s realized action and $Y_t$ be $p$'s realized action. Then $p$ sees $(d_1, d_2, d_3) = (X_{t-1}, X_{t-2}, X_{t-3})$, so by iterated expectations under the unique stationary distribution $\mu_{1/4}(q, p)$,
  $$\mathbb{E}[Y_t] = \frac{1}{2} + \frac{1}{8}\Big(\mathbb{E}[X_{t-1}] + \mathbb{E}[X_{t-3}] + \mathbb{E}[X_{t-1} X_{t-2}] - \mathbb{E}[X_{t-2} X_{t-3}]\Big).$$
  The nonlinear term $X_{t-1} X_{t-2} - X_{t-2} X_{t-3}$ is a discrete-time coboundary (the one-step difference $\phi_t - \phi_{t-1}$ with $\phi_t = X_{t-1} X_{t-2}$). By stationarity of $\mu_{1/4}(q, p)$—regardless of how $q$ chooses actions—the joint distribution of $(X_{t-1}, X_{t-2})$ matches that of $(X_{t-2}, X_{t-3})$, so $\mathbb{E}[X_{t-1} X_{t-2}] = \mathbb{E}[X_{t-2} X_{t-3}]$ and the nonlinear term cancels in expectation. Stationarity also gives $\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = \mathbb{E}[X_t]$, yielding
  $$\mathbb{E}[Y_t] = \frac{1}{2} + \frac{1}{4}\mathbb{E}[X_t],$$
  and therefore
  $$\pi_{1/4}(q, p) = 4\mathbb{E}[Y_t] - \mathbb{E}[X_t] = 4\left(\frac{1}{2} + \frac{1}{4}\mathbb{E}[X_t]\right) - \mathbb{E}[X_t] = 2 = \pi_{1/4}(p, p).$$

## 4. Bellman potential certification

Write the state as $s = (x, y)$ with $x = (x_1, x_2, x_3)$ and $y = (y_1, y_2, y_3)$ recording the last $3$ realized actions of $q$ and $p$, respectively, and let $S' = (x', y')$ be the next state after current realized actions $(X', Y')$. Past actions shift by one slot: $(x_1', x_2', x_3') = (X', x_1, x_2)$ (and $y'$ shifts similarly).

Take the Bellman potential
$$h(x, y) = x_1 + \frac{1}{2} x_2 + \frac{1}{2} x_3 - \frac{1}{2} x_2 x_3.$$
For any state $s$ and any intended probability $q(s) \in [0, 1]$, let $\tilde a = \tilde q_{1/4}(s) = \mathbb{E}[X' \mid s, q(s)]$ be $q$'s effective cooperation probability at $\varepsilon = 1/4$. Then:
- Expected stage payoff to $q$ (with $b = 4, c = 1$):
  $$r(s, q(s)) = 4\tilde p_{1/4}(x) - \tilde a = 2 + \frac{1}{2} x_1 + \frac{1}{2} x_3 + \frac{1}{2} x_1 x_2 - \frac{1}{2} x_2 x_3 - \tilde a.$$
- Expected next-state potential:
  $$\mathbb{E}[h(S') \mid s, q(s)] = \mathbb{E}\left[X' + \frac{1}{2} x_1 + \frac{1}{2} x_2 - \frac{1}{2} x_1 x_2 \,\middle|\, s, q(s)\right] = \tilde a + \frac{1}{2} x_1 + \frac{1}{2} x_2 - \frac{1}{2} x_1 x_2.$$
- Combining with $-h(s) = -x_1 - \frac{1}{2} x_2 - \frac{1}{2} x_3 + \frac{1}{2} x_2 x_3$:
  $$\begin{aligned}
  r(s, q(s)) + \mathbb{E}[h(S') \mid s, q(s)] - h(s)
  &= 2 + (-\tilde a + \tilde a) + \left(\frac{1}{2} + \frac{1}{2} - 1\right) x_1 + \left(\frac{1}{2} - \frac{1}{2}\right) x_2 \\
  &\quad + \left(\frac{1}{2} - \frac{1}{2}\right) x_3 + \left(\frac{1}{2} - \frac{1}{2}\right) x_1 x_2 + \left(-\frac{1}{2} + \frac{1}{2}\right) x_2 x_3 = 2.
  \end{aligned}$$
The effective action $\tilde a$ cancels directly between $q$'s stage cost $-\tilde a$ and next-state entry $x_1' = X'$, while every state term cancels identically after the one-slot shift. This holds pointwise at every state $s$ and for every choice $q(s) \in [0, 1]$ (including history-dependent ones involving $y$).

**Why the potential terms vanish in expectation:** Take expectations of the pointwise identity with respect to $S \sim \mu_{1/4}(q, p)$ (all terms are finite since the state space is finite). By the law of total expectation, $\mathbb{E}_{S \sim \mu_{1/4}(q,p)}[\mathbb{E}[h(S') \mid S, q(S)]] = \mathbb{E}[h(S')]$. By stationarity of $\mu_{1/4}(q, p)$, $S'$ has the same distribution as $S$, so $\mathbb{E}[h(S')] = \mathbb{E}[h(S)]$ and the difference $\mathbb{E}[h(S')] - \mathbb{E}[h(S)]$ equals $0$. Thus
$$\pi_{1/4}(q, p) = \mathbb{E}_{S \sim \mu_{1/4}(q,p)}[r(S, q(S))] = 2$$
for every nominal memory-$3$ deviation $q$ (including $q = p$).

## 5. Self-play payoff $\pi_u(p, p)$ and zero-noise limit

Hold nominal $p$ fixed and let $u \in (0, 1/2)$. Its effective cooperation probability is
$$\tilde p_u(d) = (1 - 2u)\left[\frac{1}{2} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)\right] + u = \frac{1}{2} + \frac{1 - 2u}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3).$$

- **Symmetry used:** Under self-play $(p, p)$, the unique stationary distribution $\mu_u(p, p)$ is **swap-invariant** (exchanging the two players leaves the distribution unchanged). Hence both players share a single stationary cooperation rate $s(u) = \mathbb{E}[X_t] = \mathbb{E}[Y_t]$, giving
  $$\pi_u(p, p) = b\mathbb{E}[Y_t] - c\mathbb{E}[X_t] = (b - c) s(u) = 3 s(u).$$
- **Derivation of $s(u)$ and $\pi_u(p, p)$:** Applying iterated expectations to $Y_t$ with $d = (X_{t-1}, X_{t-2}, X_{t-3})$ and using stationarity ($\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = \mathbb{E}[X_t] = s(u)$ and $\mathbb{E}[X_{t-1} X_{t-2}] = \mathbb{E}[X_{t-2} X_{t-3}]$):
  $$s(u) = \mathbb{E}[Y_t] = \frac{1}{2} + \frac{1 - 2u}{4}\big(2 s(u)\big) = \frac{1}{2} + \frac{1 - 2u}{2} s(u).$$
  Solving for $s(u)$:
  $$s(u)\left(1 - \frac{1 - 2u}{2}\right) = \frac{1}{2} \implies \frac{1 + 2u}{2} s(u) = \frac{1}{2} \implies s(u) = \frac{1}{1 + 2u}.$$
  Therefore, for all $u \in (0, 1/2)$,
  $$\pi_u(p, p) = 3 s(u) = \frac{3}{1 + 2u}.$$
- **Verification of the partner limit:** Holding nominal $p$ fixed,
  $$\lim_{u \downarrow 0} \pi_u(p, p) = \lim_{u \downarrow 0} \frac{3}{1 + 2u} = 3 = b - c.$$
  Together with $\pi_{1/4}(p, p) = 2 = \pi_{1/4}(q, p)$ for all nominal memory-$3$ deviations $q$, $p$ satisfies both partner conditions at $\varepsilon = 1/4$.

## 6. Counterfactual: $n = 3$, $b = 4$, $c = 2$, $\varepsilon = 1/4$, and $p_1(d_1, d_2, d_3) = \frac{1}{2}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$

### Properties that survive

1. **Validity:** From the table of $f(d) = d_1 + d_3 + d_1 d_2 - d_2 d_3 \in \{0, 1, 2\}$ over all eight triples in $\{0, 1\}^3$ (Question 3), $p_1(d) = \frac{1}{2} f(d)$ takes values in $\{0, 1/2, 1\} \subset [0, 1]$. **Survives.**
2. **Reactivity:** $p_1$ depends solely on $(d_1, d_2, d_3)$ and not on the focal player's own past actions, so it is reactive-$3$. **Survives.**
3. **Non-membership in the candidate affine family:** Every member of the candidate family is affine in $(d_1, d_2, d_3)$ and thus has zero cross-difference in $(d_1, d_2)$. For $p_1$, at $d_3 = 0$,
   $$p_1(1, 1, 0) - p_1(1, 0, 0) - p_1(0, 1, 0) + p_1(0, 0, 0) = 1 - \frac{1}{2} - 0 + 0 = \frac{1}{2} \ne 0.$$
   Hence $p_1$ lies outside the candidate affine family. **Survives.**
4. **Payoff equalization against all nominal memory-$3$ deviations at $\varepsilon = 1/4$:** Since $1 - 2\varepsilon = 1/2$,
   $$\tilde p_{1, 1/4}(d) = \frac{1}{2} p_1(d) + \frac{1}{4} = \frac{1}{4} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3).$$
   For any nominal memory-$3$ deviation $q$ (including deviations using both players' histories), under the unique stationary distribution $\mu_{1/4}(q, p_1)$, stationarity gives $\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = \mathbb{E}[X_t]$ and $\mathbb{E}[X_{t-1} X_{t-2}] = \mathbb{E}[X_{t-2} X_{t-3}]$ (the coboundary cancels). Thus
   $$\mathbb{E}[Y_t] = \frac{1}{4} + \frac{1}{4}\big(2\mathbb{E}[X_t]\big) = \frac{1}{4} + \frac{1}{2}\mathbb{E}[X_t],$$
   and with $b = 4$, $c = 2$,
   $$\pi_{1/4}(q, p_1) = 4\mathbb{E}[Y_t] - 2\mathbb{E}[X_t] = 4\left(\frac{1}{4} + \frac{1}{2}\mathbb{E}[X_t]\right) - 2\mathbb{E}[X_t] = 1 = \pi_{1/4}(p_1, p_1).$$
   (Equivalently, the rescaled Bellman potential $h_1(x, y) = 2x_1 + x_2 + x_3 - x_2 x_3$ satisfies $r_1(s, q(s)) + \mathbb{E}[h_1(S') \mid s, q(s)] - h_1(s) = 1$ pointwise at every state $s$ and choice $q(s)$, and the $h_1$-terms cancel in expectation under stationarity.) **Survives**—so the non-exploitability partner condition $\pi_{1/4}(p_1, p_1) \ge \pi_{1/4}(q, p_1)$ still holds (with equality at $1$).

### Partner condition that fails and derivation of $\pi_u(p_1, p_1)$

The **zero-noise cooperation limit** condition $\lim_{u \downarrow 0} \pi_u(p_1, p_1) = b - c$ fails.

Holding nominal $p_1$ fixed, for any $u \in (0, 1/2)$,
$$\tilde p_{1, u}(d) = (1 - 2u) p_1(d) + u = u + \frac{1 - 2u}{2}(d_1 + d_3 + d_1 d_2 - d_2 d_3).$$
Under self-play $(p_1, p_1)$, swap invariance of the unique stationary distribution $\mu_u(p_1, p_1)$ gives a common cooperation rate $s_1(u) = \mathbb{E}[X_t] = \mathbb{E}[Y_t]$, so $\pi_u(p_1, p_1) = (b - c) s_1(u) = (4 - 2) s_1(u) = 2 s_1(u)$. Taking expectations of $\tilde p_{1, u}(X_{t-1}, X_{t-2}, X_{t-3})$ and applying stationary cancellation ($\mathbb{E}[X_{t-1}] = \mathbb{E}[X_{t-3}] = s_1(u)$ and $\mathbb{E}[X_{t-1} X_{t-2}] = \mathbb{E}[X_{t-2} X_{t-3}]$) gives
$$s_1(u) = u + \frac{1 - 2u}{2}\big(2 s_1(u)\big) = u + (1 - 2u) s_1(u).$$
Rearranging yields
$$2u \, s_1(u) = u.$$
Because $u \in (0, 1/2)$ implies $u > 0$, dividing by $2u$ gives $s_1(u) = 1/2$ for all $u \in (0, 1/2)$. Therefore,
$$\pi_u(p_1, p_1) = 2 s_1(u) = 1 \qquad \text{for all } u \in (0, 1/2),$$
and consequently
$$\lim_{u \downarrow 0} \pi_u(p_1, p_1) = 1 \ne 2 = b - c.$$
Thus $p_1$ is **not** a partner at $(4, 2, 1/4)$ (and therefore does not serve as a counterexample to the universal claim about partners at those parameters).

### Conclusion from $p_1$ alone about existence of a reactive-$3$ partner at $(4, 2, 1/4)$

**Nothing can be concluded either way from $p_1$ alone.** Establishing that one specific rule $p_1$ fails the partner limit condition proves only that $p_1$ itself is not a partner at $(4, 2, 1/4)$. It neither exhibits a reactive-$3$ partner (existence) nor rules out the possibility that some other valid reactive-$3$ rule satisfies both partner conditions at $(4, 2, 1/4)$ (non-existence).
