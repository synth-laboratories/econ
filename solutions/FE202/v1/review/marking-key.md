# FE202 · Marking key (12 points total)

This rubric grades a blind reader’s answers to [exercise.md](../exercise.md) based solely on [one-pager.md](../one-pager.md). Award 0, 0.5, 1, 1.5, or 2 points per question according to the itemized criteria below.

---

## Question 1 · Model, ZBS benchmark, and headline separation (2 pts)

**Model answer:**
- **Channel & $C_{\mathrm{sym}}$ (0.5 pt):** Deterministic memoryless two-way channel with $X_1, X_2 \in \{0, 1\}$ and shared output $Y_1 = Y_2 = Y = X_1 X_2$; independent equiprobable messages $M_1, M_2$; causal adaptive encoders $X_{i,t} = f_{i,t}(M_i, Y^{t-1})$; fixed blocklength $n$ with vanishing joint error $P_e^{(n)} = \Pr(\hat{M}_1 \neq M_1 \text{ or } \hat{M}_2 \neq M_2) \to 0$; equal rates $R$ in bits per use; $C_{\mathrm{sym}}$ is the supremum of achievable symmetric rates.
- **Exact $R_{\mathrm{ZBS}}^*$ (0.5 pt):** Supremum over finite $U$ and conditionally independent $X_1 \sim \mathrm{Bern}(a_u)$, $X_2 \sim \mathrm{Bern}(b_u)$ given $U = u$, with auxiliary bit $B \in \{0, 1\}$ satisfying $\Pr(B = 0 \mid 0, 0, u) = \frac{a_u(1-b_u)}{a_u(1-b_u) + b_u(1-a_u)}$ ($0$ when $0/0$), $B = 1$ deterministically on $(0, 1)$, and $B = 0$ deterministically on $(1, 0)$ and $(1, 1)$, maximizing $\min\{I(X_1; Y, B \mid X_2, U),\, I(X_2; Y, B \mid X_1, U),\, I(X_1; Y \mid X_2),\, I(X_2; Y \mid X_1)\}$ in bits.
- **Resolution & certified chain (0.5 pt):** Strict inequality $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$; `FE202.fe202_main` certifies $C_{\mathrm{sym}} \le \frac{63914}{100000} = 0.63914 < 0.64628315 = \frac{64628315}{100000000} \le R_{\mathrm{ZBS}}^*$, giving a separation margin $R_{\mathrm{ZBS}}^* - C_{\mathrm{sym}} > 0.007143$ bits per use.
- **Open gap (0.5 pt):** The exact value of $C_{\mathrm{sym}}$ remains open between known achievable rates ($\approx 0.63056$–$0.63072$ bits from Schalkwijk’s schemes) and the new upper bound $0.6391393$ (or $0.63914$) bits.

**Partial-credit guidance:** Deduct 0.5 pt if the $B$ law (or $0/0 \mapsto 0$ convention) is omitted/wrong, or if the exact rational thresholds / margin are missing, or if the reader conflates resolving $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ with determining the exact value of $C_{\mathrm{sym}}$.

---

## Question 2 · Cartesian-product independence and tower identities (2 pts)

**Model answer:**
- **Definitions (0.5 pt):** $Z_{1,t} := (X_2^{t-1}, Y^{t-1})$, $Z_{2,t} := (X_1^{t-1}, Y^{t-1})$, $W_t := (X_1^{t-1}, X_2^{t-1})$, and $A_t := \Pr(X_{1,t} = 1 \mid Z_{2,t})$, $B_t := \Pr(X_{2,t} = 1 \mid Z_{1,t})$.
- **Exact rectangle fiber for Lemma 4.1 (0.75 pt):** By induction on $s = 1, \dots, t-1$, $(m_1, m_2)$ produces $(x_2^{t-1}, y^{t-1})$ iff $m_1 \in \mathcal{A}_1 = \{m_1 : \forall s < t,\; f_{1,s}(m_1, y^{s-1}) x_{2,s} = y_s\}$ and $m_2 \in \mathcal{A}_2 = \{m_2 : \forall s < t,\; f_{2,s}(m_2, y^{s-1}) = x_{2,s}\}$. Even when $x_{2,s} = 0, y_s = 0$ (making $f_{1,s}(m_1, y^{s-1}) \cdot 0 = 0$ vacuous on $m_1$), the conditions decouple into a pure Cartesian product $\mathcal{A}_1 \times \mathcal{A}_2$, so uniform $(M_1, M_2)$ restricts to $\mathrm{Unif}(\mathcal{A}_1) \otimes \mathrm{Unif}(\mathcal{A}_2)$, proving $M_1 \perp M_2 \mid Z_{1,t}$ (and symmetrically $Z_{2,t}$; similarly $W_t$ fixes $Y^{t-1}$ and yields $\mathcal{B}_1 \times \mathcal{A}_2$).
- **Lemma 4.2 conditional probability & tower step (0.75 pt):** Since $Y^{t-1}$ is determined by $W_t$, $\sigma(W_t) = \sigma(Z_{2,t}, X_2^{t-1})$. Because $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ is a function of $(M_1, Z_{2,t})$ and $X_2^{t-1}$ is a function of $(M_2, Z_{2,t})$, $M_1 \perp M_2 \mid Z_{2,t}$ implies $X_{1,t} \perp X_2^{t-1} \mid Z_{2,t}$, so $\Pr(X_{1,t} = 1 \mid W_t) = \Pr(X_{1,t} = 1 \mid Z_{2,t}) = A_t$. Then because $Z_{1,t}$ is a deterministic function of $W_t$, the tower property gives $\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}[\Pr(X_{1,t} = 1 \mid W_t) \mid Z_{1,t}] = \mathbb{E}[A_t \mid Z_{1,t}]$.

**Partial-credit guidance:** Deduct 0.5 pt if the $x_{2,s} = y_s = 0$ case is glossed over without verifying the Cartesian-product factorization, or if $\sigma(W_t) = \sigma(Z_{2,t}, X_2^{t-1})$ / $X_{1,t} \perp X_2^{t-1} \mid Z_{2,t}$ is omitted from the tower derivation.

---

## Question 3 · Coupled output/input-entropy bounds and symmetrization (2 pts)

**Model answer:**
- **Fano setup & output-entropy bound (0.75 pt):** For $P_e^{(n)} \le 1/2$, Fano’s inequality with $R_n \le 4$ gives $n(R_n - \delta_n) \le I(M_1; Y^n \mid M_2), I(M_2; Y^n \mid M_1)$ with $\delta_n \to 0$. Since $Y^n$ is deterministic given $(M_1, M_2)$, $I(M_1; Y^n \mid M_2) = \sum_{t=1}^n H(Y_t \mid M_2, X_{2,t}, Z_{1,t}) = \sum_{t=1}^n H(Y_t \mid X_{2,t}, Z_{1,t})$ via $X_{1,t} \perp (M_2, X_{2,t}) \mid Z_{1,t}$. Given $Z_{1,t}$, $Y_t = 0$ if $X_{2,t} = 0$ and $Y_t = X_{1,t} \sim \mathrm{Bern}(\mathbb{E}[A_t \mid Z_{1,t}])$ if $X_{2,t} = 1$ (prob $B_t$), giving $\sum_t \mathbb{E}[B_t h(\mathbb{E}[A_t \mid Z_{1,t}])]$. Since $B_t \ge 0$ is $Z_{1,t}$-measurable and $h$ is concave, conditional Jensen yields $\le \sum_t \mathbb{E}[B_t h(\mathbb{E}[A_t \mid B_t])]$.
- **Causal input-entropy bound using the exact same $B_t$ (0.75 pt):** $I(M_2; Y^n \mid M_1) + H(X_2^n \mid M_1, Y^n) = H(X_2^n, Y^n \mid M_1) = \sum_{t=1}^n H(X_{2,t}, Y_t \mid M_1, Z_{1,t}) = \sum_{t=1}^n H(X_{2,t} \mid M_1, Z_{1,t})$ (since $(M_1, Y^{t-1}, X_{2,t})$ fixes $Y_t$) $= \sum_{t=1}^n H(X_{2,t} \mid Z_{1,t})$ (by $X_{2,t} \perp M_1 \mid Z_{1,t}$) $= \sum_{t=1}^n \mathbb{E}[h(B_t)]$. Dropping $H(X_2^n \mid M_1, Y^n) \ge 0$ bounds $I(M_2; Y^n \mid M_1)$ by the **same** $B_t = \Pr(X_{2,t}=1 \mid Z_{1,t})$ that weights $h(\mathbb{E}[A_t \mid B_t])$ in the opposite direction.
- **Time-sharing & terminal symmetrization (0.5 pt):** Introduce independent $T \sim \mathrm{Unif}\{1, \dots, n\}$ and $S \sim \mathrm{Bern}(1/2)$ and set $(A, B) := (A_T, B_T)$ if $S = 0$ else $(B_T, A_T)$, so $(A, B) \in \mathcal{S}$ satisfies $(A, B) \stackrel{d}{=} (B, A)$. Averaging over $(T, S)$ yields $R_n - \delta_n \le \mathbb{E}[h(B)]$ and (applying conditional Jensen once more to drop $(T, S)$ from $\mathbb{E}[A \mid B, T, S]$) $R_n - \delta_n \le \mathbb{E}[B h(\mathbb{E}[A \mid B])]$; taking $n \to \infty$ gives $C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^*$.

**Partial-credit guidance:** Deduct 0.5 pt if either conditional Jensen step (dropping $Z_{1,t} \to B_t$ or dropping $(T, S)$) is omitted, or if the chain-rule identity explaining why $B_t$ is identical across both bounds is missing.

---

## Question 4 · Lagrange duality and closed form of $E_\lambda(b, c)$ (2 pts)

**Model answer:**
- **Dual derivation (1.0 pt):** For any $(A, B) \in \mathcal{S}$, $\lambda \in [0, 1]$, and bounded $c : [0, 1] \to \mathbb{R}$:
  1. $\min\{\mathbb{E}[h(B)], \mathbb{E}[B h(\mathbb{E}[A \mid B])]\} \le \lambda \mathbb{E}[h(B)] + (1-\lambda)\mathbb{E}[B h(\mathbb{E}[A \mid B])]$;
  2. Add the zero-mean tower identity $\mathbb{E}[c(B)(A - \mathbb{E}[A \mid B])] = \mathbb{E}[c(B)\,\mathbb{E}[A - \mathbb{E}[A \mid B] \mid B]] = 0$, decoupling $A$ from $\hat{a} = \mathbb{E}[A \mid B]$;
  3. Bound $(1-\lambda)B h(\hat{a}) - c(B)\hat{a} \le E_\lambda(B, c(B)) := \sup_{\hat{a} \in [0, 1]}((1-\lambda)B h(\hat{a}) - c(B)\hat{a})$, giving $\le \mathbb{E}[\Phi_{\lambda, c}(A, B)]$;
  4. Use symmetry $(A, B) \stackrel{d}{=} (B, A)$ to write $\mathbb{E}[\Phi_{\lambda, c}(A, B)] = \mathbb{E}[\frac{1}{2}(\Phi_{\lambda, c}(A, B) + \Phi_{\lambda, c}(B, A))] \le \sup_{[0, 1]^2} S_{\lambda, c}(a, b)$.
- **Closed form of $E_\lambda(b, c)$ (1.0 pt):**
  - At $b = 0$ (or $w = (1-\lambda)b = 0$): $\sup_{\hat{a} \in [0, 1]}(-c\hat{a}) = \max(0, -c)$.
  - For $w = (1-\lambda)b > 0$: $\phi(\hat{a}) = w h(\hat{a}) - c\hat{a}$ is strictly concave with $\phi'(\hat{a}) = w\log_2\frac{1-\hat{a}}{\hat{a}} - c = 0$ uniquely at $\hat{a}^* = (1 + 2^{c/w})^{-1} \in (0, 1)$. Substituting yields $E_\lambda(b, c) = -w\log_2(1 - \hat{a}^*) = w\log_2(1 + 2^{-c/w})$ (for $c \ge 0$), and factoring out $2^{-c/w}$ inside the log gives the equivalent form $-c + w\log_2(1 + 2^{c/w})$ (used for $c < 0$).

**Partial-credit guidance:** Deduct 0.5 pt if the zero-mean tower identity or symmetry $(A, B) \stackrel{d}{=} (B, A)$ is omitted, or if the $b = 0$ / negative-$c$ closed form is omitted or contains sign errors.

---

## Question 5 · 4-parameter certificate, convexity-chord verification, and witnesses (2 pts)

**Model answer:**
- **Algebraic splitting & bilinear remainder (0.5 pt):** By symmetry it suffices to certify $T = \{0 \le a \le b \le 1\}$. On $[a_L, a_U] \times [b_L, b_U]$ with midpoint $(a_M, b_M)$ and half-widths $(h_a, h_b)$, splitting $c(b)a = c(b)a_M + c(b_M)a - c(b_M)a_M + (c(b) - c(b_M))(a - a_M)$ (and mirror for $c(a)b$) separates $2S_{\lambda_0, c}(a, b)$ into two 1D brackets plus constants and bilinear remainder bounded by $\Delta c_b h_a + \Delta c_a h_b$.
- **Convexity-chord sign & convex 1D envelope $\Psi(t)$ (0.75 pt):** Parameterizing $b(t) = (1-t)b_L + t b_U$ ($t \in [0, 1]$), convexity of $c$ ($c_2 = \frac{503}{400} > 0$) gives $c(b(t)) = c_{\mathrm{lin}}(t) - \varepsilon(t)$ where $0 \le \varepsilon(t) = c_2 t(1-t)(b_U - b_L)^2 \le \delta_q := \frac{c_2}{4}(b_U - b_L)^2$. Inside $E_{\lambda_0}(b, c(b)) + c(b)a_M = \sup_{\hat{a} \in [0, 1]}((1-\lambda_0)b h(\hat{a}) + c_{\mathrm{lin}}(t)(a_M - \hat{a}) + \varepsilon(t)(\hat{a} - a_M))$, because $\varepsilon(t) \ge 0$, $\hat{a} \le 1$, and $1 - a_M \ge 0$, we have $\varepsilon(t)(\hat{a} - a_M) \le \delta_q(1 - a_M)$ for **every** $\hat{a} \in [0, 1]$ (including $\hat{a} < a_M$). Replacing $\lambda_0 h(b)$ by an affine tangent (interior) or constant monotonicity bound (at $0$ or $1$) leaves $\Psi(t)$ convex on $[0, 1]$ (since $E_{\lambda_0}(b(t), c_{\mathrm{lin}}(t))$ is a pointwise sup of affine functions of $t$), so $\max_{[0,1]} \Psi(t) = \max(\Psi(0), \Psi(1))$. Summing over an exhaustive dyadic cover of $T$ certifies $S_{\lambda_0, c} \le 0.639139302037 < 0.63914$.
- **Witnesses $U^*$ and 3-level symmetric pair (0.75 pt):** Evaluating all four ZBS mutual informations at the explicit 3-point rational configuration $U^*$ certifies $R_{\mathrm{ZBS}}^* \ge 0.646283152424 > 0.64628315$, completing the strict separation $C_{\mathrm{sym}} \le 0.63914 < 0.64628315 \le R_{\mathrm{ZBS}}^*$. Meanwhile, the explicit 3-level symmetric pair on $\{u_0, u_1, u_2\} \approx \{0.0147, 0.6891, 0.9752\}$ (mass $0.6561$ on $(u_1, u_1)$ and $0.3439$ on smoothed L-shape atoms $(u_0, u_2), (u_2, u_0), (u_2, u_2)$) witnesses $R_{\mathrm{sym\text{-}pair}}^* \ge 0.639082780447 > 0.6390827$, showing the 4-parameter quadratic dual is within $5.7 \times 10^{-5}$ bits of $R_{\mathrm{sym\text{-}pair}}^*$.

**Partial-credit guidance:** Deduct 0.5 pt if the sign verification of $\varepsilon(t)(\hat{a} - a_M) \le \delta_q(1 - a_M)$ or the convexity argument for $\Psi(t)$ is missing, or if either witness’s role is omitted.

---

## Question 6 · Required counterfactual: dropping the causal input-entropy bound ($\lambda = 0$) (2 pts)

**Model answer:**
- **(a) Surviving converse steps (0.5 pt):** Fano’s inequality, Lemmas 4.1, 4.2, and 4.3(1) (the output-entropy bound), time-sharing $T$, terminal symmetrization $S$ yielding $(A, B) \in \mathcal{S}$, conditional Jensen, and Theorem 2’s Lagrange duality at $\lambda = 0$ all survive verbatim. Therefore $C_{\mathrm{sym}} \le R_{\mathrm{out}}^* := \sup_{(A, B) \in \mathcal{S}} \mathbb{E}[B\, h(\mathbb{E}[A \mid B])]$ remains a **valid** outer bound on $C_{\mathrm{sym}}$ (since dropping one constraint from the $\min$ only enlarges the supremum: $R_{\mathrm{sym\text{-}pair}}^* \le R_{\mathrm{out}}^*$).
- **(b) Exact value $R_{\mathrm{out}}^* = \log_2 \phi = \log_2\frac{1+\sqrt{5}}{2} \approx 0.69424$ bits (1.0 pt):**
  - *Lower bound (0.5 pt):* Dropping $\mathbb{E}[h(B)]$ lets $(A, B)$ concentrate on the zero-entropy boundary $\{0, 1\}^2$ where $\mathbb{E}[h(B)] = 0$. Put mass $p \in [0, 1/2]$ on $(0, 1)$, mass $p$ on $(1, 0)$, and mass $1 - 2p$ on $(1, 1)$ (symmetric in $(A, B)$). Then $B = 0$ contributes $0$, while given $B = 1$ (prob $1 - p$), $\mathbb{E}[A \mid B = 1] = \frac{1 - 2p}{1 - p} = 1 - \frac{p}{1 - p}$, yielding
    $$\mathbb{E}\big[B\, h(\mathbb{E}[A \mid B])\big] = (1 - p)\, h\!\left(\frac{p}{1 - p}\right).$$
    (Already $p = \frac{1}{3}$ yields $\frac{2}{3} h(\frac{1}{2}) = \frac{2}{3} \approx 0.6667 > R_{\mathrm{ZBS}}^*$.) Setting $u = \frac{p}{1 - p}$ maximizes $\frac{h(u)}{1 + u}$ uniquely at $(1 - u)^2 = u$, i.e., $u = \frac{3 - \sqrt{5}}{2} = \phi^{-2}$, $p = \frac{5 - \sqrt{5}}{10} = \frac{1}{2 + \phi}$, attaining **$\log_2 \phi = \log_2\frac{1 + \sqrt{5}}{2} \approx 0.69424$ bits** (Shannon’s 1961 outer bound).
  - *Matching upper bound (0.5 pt):* Either of two clean proofs earns full credit:
    1. *Via Theorem 2’s dual at $\lambda = 0$:* Take constant $c(b) \equiv -K$ with $K := \log_2 \phi > 0$. Then $\Phi_{0, -K}(a, b) = -Ka + E_0(b, -K)$, so $S_{0, -K}(a, b) = g(a) + g(b)$ separates with $g(u) := \frac{1}{2}(E_0(u, -K) - Ku)$. Since $E_0(u, -K) = \sup_{\hat{a} \in [0, 1]}(u h(\hat{a}) + K\hat{a})$ is convex in $u$, $g$ is convex on $[0, 1]$ and attains its maximum at $\{0, 1\}$. Directly from the closed form of $E_0$: $g(0) = \frac{1}{2}\max(0, K) = \frac{1}{2}K$, and $g(1) = \frac{1}{2}(K + \log_2(1 + 2^{-K}) - K) = \frac{1}{2}\log_2(1 + \phi^{-1}) = \frac{1}{2}\log_2 \phi = \frac{1}{2}K$. Hence $S_{0, -K}(a, b) \le K = \log_2\phi$ everywhere on $[0, 1]^2$, proving $R_{\mathrm{out}}^* \le \log_2\phi$.
    2. *Via perspective concavity:* Let $\mu = \mathbb{E}[B] = \mathbb{E}[A]$ and $q = \mathbb{E}[AB]$. Concavity of $x h(y/x)$ gives $\mathbb{E}[B h(\mathbb{E}[A \mid B])] \le \mu h(q/\mu)$. Since $A, B \in [0, 1]$, $(1 - A)(1 - B) \ge 0 \implies q \ge 2\mu - 1$. If $\mu \le \frac{2}{3}$, $\mu h(q/\mu) \le \frac{2}{3} < \log_2\phi$; if $\mu > \frac{2}{3}$, $q/\mu \ge 2 - 1/\mu > \frac{1}{2}$ so monotonicity of $h$ on $[\frac{1}{2}, 1]$ gives $\mu h(q/\mu) \le \mu h((1-\mu)/\mu) \le \max_{p \in [0, 1/3]} (1 - p) h(p/(1-p)) = \log_2\phi$.
- **(c) Consequence for FE-202 (0.5 pt):** Because $R_{\mathrm{out}}^* = \log_2\phi \approx 0.69424 > 0.64628315 \le R_{\mathrm{ZBS}}^*$ and every $\lambda = 0$ dual satisfies $\sup_{[0,1]^2} S_{0, c} \ge R_{\mathrm{out}}^*$, **no** dual multiplier $c : [0, 1] \to \mathbb{R}$ with $\lambda = 0$ can certify any bound below $\log_2\phi$, so the separation $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ fails completely. From this $\lambda = 0$ bound alone, one recovers only Shannon’s 1961 outer bound $C_{\mathrm{sym}} \le \log_2\phi \approx 0.69424$ and can neither prove nor refute $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$—showing that coupling the *same* $B_t$ into the causal input-entropy bound ($\lambda > 0$) is indispensable.

**Partial-credit guidance:**
- Award 1.5/2 pts if (a) and (c) are completely right and (b) gives an explicit boundary counterexample exceeding $R_{\mathrm{ZBS}}^*$ (e.g., $p = 1/3 \implies 2/3 \approx 0.6667 > R_{\mathrm{ZBS}}^*$, noting $\mathbb{E}[h(B)] = 0$) without computing or proving the exact supremum $\log_2\phi \approx 0.69424$.
- Deduct 0.5 pt if the reader claims that dropping $\mathbb{E}[h(B)]$ refutes $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ or invalidates $C_{\mathrm{sym}} \le R_{\mathrm{out}}^*$.

---

See [one-pager.md](../one-pager.md) · [summary.md](../summary.md) · [exercise.md](../exercise.md) · [Lean formalization](../lean/Solution.lean) · [decision.md](decision.md) · [scope.md](scope.md) · [prior.md](prior.md)
