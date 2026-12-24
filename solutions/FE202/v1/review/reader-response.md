# Blind Reader Response — FE202 (`Symmetric capacity of Blackwell’s binary multiplying channel`)

Throughout, all logarithms are base $2$ (bits), with $0 \log_2 0 = 0$ and binary entropy $h(p) := -p \log_2 p - (1-p)\log_2(1-p)$ for $p \in [0, 1]$.

---

## 1. Problem Setup, Benchmark $R_{\mathrm{ZBS}}^*$, and Resolution of FE-202

**Blackwell’s binary multiplying channel (BMC).** A deterministic, memoryless two-way channel with binary inputs $X_1, X_2 \in \{0, 1\}$ and common output $Y_1 = Y_2 = Y = X_1 X_2$ at each channel use.

**Operational symmetric capacity $C_{\mathrm{sym}}$.** Terminals $1$ and $2$ hold independent equiprobable messages $M_1, M_2$ (uniform on $\{1, \dots, |\mathcal{M}_1|\} \times \{1, \dots, |\mathcal{M}_2|\}$, written $\{1, \dots, M_1\} \times \{1, \dots, M_2\}$ in the one-pager) and transmit over a fixed blocklength $n$ via causal adaptive encoders
$$X_{1,t} = f_{1,t}(M_1, Y^{t-1}), \qquad X_{2,t} = f_{2,t}(M_2, Y^{t-1}), \qquad t \in \{1, \dots, n\}.$$
(Deterministic codes cover randomized encoder/decoder variants because independent private randomness cannot reduce the minimum joint error over realizations.) Each terminal decodes the other's message with joint decoding error probability
$$P_e^{(n)} = \Pr(\hat{M}_1 \neq M_1 \text{ or } \hat{M}_2 \neq M_2).$$
With symmetric rate $R_n := \min\!\left(\frac{1}{n}\log_2 |\mathcal{M}_1|,\, \frac{1}{n}\log_2 |\mathcal{M}_2|\right)$ bits per channel use, $C_{\mathrm{sym}}$ is the operational symmetric capacity: the supremum of equal rates $R$ bits per use in both directions achievable with vanishing joint decoding error $P_e^{(n)} \to 0$ as $n \to \infty$.

**Exact ZBS / Hekstra–Willems benchmark $R_{\mathrm{ZBS}}^*$.** Take the supremum over all finite-alphabet random variables $U$, conditionally independent inputs $X_1 \sim \mathrm{Bern}(a_u)$ and $X_2 \sim \mathrm{Bern}(b_u)$ given $U = u$ (with $Y = X_1 X_2$), and auxiliary bit $B \in \{0, 1\}$ whose conditional distribution given $(X_1, X_2, U) = (x_1, x_2, u)$ is:
- on $(0, 0)$:
  $$\Pr(B = 0 \mid 0, 0, u) = p_0^{\mathrm{ZBS}}(a_u, b_u) := \begin{cases} \dfrac{a_u(1 - b_u)}{a_u(1 - b_u) + b_u(1 - a_u)}, & a_u(1 - b_u) + b_u(1 - a_u) > 0, \\[6pt] 0, & \text{otherwise} \end{cases}$$
  (with $\Pr(B = 1 \mid 0, 0, u) = 1 - p_0^{\mathrm{ZBS}}(a_u, b_u)$; under the $0/0$ convention where $a_u(1-b_u) + b_u(1-a_u) = 0$, i.e. $(a_u, b_u) \in \{(0, 0), (1, 1)\}$, this sets $\Pr(B = 0 \mid 0, 0, u) = 0$ and $\Pr(B = 1 \mid 0, 0, u) = 1$);
- on $(0, 1)$: deterministically $B = 1$, i.e. $\Pr(B = 1 \mid 0, 1, u) = 1$, $\Pr(B = 0 \mid 0, 1, u) = 0$;
- on $(1, 0)$: deterministically $B = 0$, i.e. $\Pr(B = 0 \mid 1, 0, u) = 1$, $\Pr(B = 1 \mid 1, 0, u) = 0$;
- on $(1, 1)$: deterministically $B = 0$, i.e. $\Pr(B = 0 \mid 1, 1, u) = 1$, $\Pr(B = 1 \mid 1, 1, u) = 0$.

Then $R_{\mathrm{ZBS}}^*$ is the supremum (in bits) of
$$\min\!\Big\{ I(X_1; Y, B \mid X_2, U),\; I(X_2; Y, B \mid X_1, U),\; I(X_1; Y \mid X_2),\; I(X_2; Y \mid X_1) \Big\}.$$

**Resolution of FE-202.**
- **Answer:** **Strictly smaller ($C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$, proved)**, settling the tightness question for the Zhang–Berger–Schalkwijk (1986) / Hekstra–Willems (1989) outer bound ($R_{\mathrm{ZBS}}^* \approx 0.64628315$ bits, which had improved upon Shannon’s 1961 outer bound $\log_2 \frac{1+\sqrt{5}}{2} \approx 0.69424$ bits).
- **Certified rational chain in `FE202.fe202_main`:**
  $$C_{\mathrm{sym}} \;\le\; \frac{63914}{100000} \;<\; \frac{64628315}{100000000} \;\le\; R_{\mathrm{ZBS}}^* \quad \text{and hence} \quad C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*.$$
  Together with the intermediate symmetric-pair converse bound $R_{\mathrm{sym\text{-}pair}}^*$ (and `R_ZBS_star_gt`), the full certified rational chain is
  $$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;\le\; \frac{63914}{100000} = 0.63914 \;<\; 0.64628315 = \frac{64628315}{100000000} \;\le\; R_{\mathrm{ZBS}}^*,$$
  with auxiliary exact-rational enclosures $R_{\mathrm{sym\text{-}pair}}^* \in [0.639082780447,\, 0.639139302037]$ and $R_{\mathrm{ZBS}}^* \in [0.646283152424,\, 0.646283963857]$.
- **Separation margin:**
  $$R_{\mathrm{ZBS}}^* - C_{\mathrm{sym}} \;>\; \frac{64628315}{100000000} - \frac{63914}{100000} \;=\; 0.00714315 \;>\; 0.007143 \text{ bits per channel use}.$$
- **What remains open:** The exact value of $C_{\mathrm{sym}}$ remains open between Schalkwijk’s adaptive achievable rates ($\approx 0.63056$–$0.63072$ bits, surpassing Shannon’s inner bound $\max_p p h(p) \approx 0.61695$ bits) and the new upper bound $0.6391393$ bits (certified $\le 0.63914$ bits).

---

## 2. Past-History Variables, Conditional Independence (Lemma 4.1), and Tower Identities (Lemma 4.2)

**Definitions.** For each $t \in \{1, \dots, n\}$, define the past-history variables
$$Z_{1,t} := (X_2^{t-1}, Y^{t-1}), \qquad Z_{2,t} := (X_1^{t-1}, Y^{t-1}), \qquad W_t := (X_1^{t-1}, X_2^{t-1}),$$
and the $[0, 1]$-valued conditional input probabilities
$$A_t := \Pr(X_{1,t} = 1 \mid Z_{2,t}), \qquad B_t := \Pr(X_{2,t} = 1 \mid Z_{1,t}).$$

**Exact conditional independence $M_1 \perp M_2 \mid Z_{1,t}$ (Lemma 4.1).** Fix a deterministic causal adaptive code and any realization $(x_2^{t-1}, y^{t-1})$ of $Z_{1,t}$ with positive probability. By induction on $s = 1, \dots, t-1$, a message pair $(m_1, m_2)$ produces $(X_2^{t-1}, Y^{t-1}) = (x_2^{t-1}, y^{t-1})$ if and only if for every $s < t$, given the already-fixed output prefix $y^{s-1}$, both
$$f_{2,s}(m_2, y^{s-1}) = x_{2,s} \qquad \text{and} \qquad f_{1,s}(m_1, y^{s-1})\, x_{2,s} = y_s.$$
Thus the fiber $\{(m_1, m_2) : Z_{1,t}(m_1, m_2) = (x_2^{t-1}, y^{t-1})\}$ is the exact Cartesian rectangle $\mathcal{A}_1 \times \mathcal{A}_2$, where
$$\mathcal{A}_1 := \{m_1 : \forall s < t,\; f_{1,s}(m_1, y^{s-1})\, x_{2,s} = y_s\}, \qquad \mathcal{A}_2 := \{m_2 : \forall s < t,\; f_{2,s}(m_2, y^{s-1}) = x_{2,s}\}.$$
*Handling steps where $x_{2,s} = 0$ and $y_s = 0$:* At any such step, the equation $f_{1,s}(m_1, y^{s-1}) \cdot 0 = 0$ is vacuous for $m_1$ (it holds for every $m_1$ without restricting $m_1$), while $f_{2,s}(m_2, y^{s-1}) = 0$ restricts only $m_2$. Crucially, even when $x_{2,s} = 0$ and $y_s = 0$, no coupling constraint between $m_1$ and $m_2$ is introduced, so the fiber remains an exact Cartesian product $\mathcal{A}_1 \times \mathcal{A}_2$. Because $(M_1, M_2)$ is uniform on the product message set, conditioning on $(M_1, M_2) \in \mathcal{A}_1 \times \mathcal{A}_2$ restricts the law to the product distribution $\mathrm{Unif}(\mathcal{A}_1) \otimes \mathrm{Unif}(\mathcal{A}_2)$, proving $M_1 \perp M_2 \mid Z_{1,t}$.

Swapping $1 \leftrightarrow 2$ yields $M_1 \perp M_2 \mid Z_{2,t}$. Moreover, $W_t = (X_1^{t-1}, X_2^{t-1})$ deterministically determines $Y^{t-1}$ (via $Y_s = X_{1,s} X_{2,s}$), so its fiber is $\mathcal{B}_1 \times \mathcal{A}_2$ with $\mathcal{B}_1 := \{m_1 : \forall s < t,\; f_{1,s}(m_1, y^{s-1}) = x_{1,s}\}$, giving $M_1 \perp M_2 \mid W_t$.

**Proof of Lemma 4.2 ($\Pr(X_{1,t} = 1 \mid W_t) = A_t$ and $\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}[A_t \mid Z_{1,t}]$).**
1. Because $Y^{t-1}$ is $W_t$-measurable ($Y_s = X_{1,s} X_{2,s}$ for $s < t$), the information in $W_t = (X_1^{t-1}, X_2^{t-1})$ is identical to $(Z_{2,t}, X_2^{t-1}) = (X_1^{t-1}, Y^{t-1}, X_2^{t-1})$.
2. By causality, $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ is a deterministic function of $(M_1, Z_{2,t})$, while $X_2^{t-1}$ is a deterministic function of $(M_2, Y^{t-2})$ and hence of $(M_2, Z_{2,t})$.
3. By Lemma 4.1, $M_1 \perp M_2 \mid Z_{2,t}$, which implies $X_{1,t} \perp X_2^{t-1} \mid Z_{2,t}$. Dropping the conditionally independent variable $X_2^{t-1}$ gives, almost surely,
   $$\Pr(X_{1,t} = 1 \mid W_t) = \Pr(X_{1,t} = 1 \mid Z_{2,t}, X_2^{t-1}) = \Pr(X_{1,t} = 1 \mid Z_{2,t}) = A_t.$$
4. Since $Z_{1,t} = (X_2^{t-1}, Y^{t-1})$ is a deterministic function of $W_t$, the tower property of conditional expectation yields, almost surely,
   $$\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}\big[\Pr(X_{1,t} = 1 \mid W_t) \mid Z_{1,t}\big] = \mathbb{E}[A_t \mid Z_{1,t}].$$
(By symmetry, $\Pr(X_{2,t} = 1 \mid W_t) = B_t$ and $\Pr(X_{2,t} = 1 \mid Z_{2,t}) = \mathbb{E}[B_t \mid Z_{2,t}]$ almost surely.)

---

## 3. Single-Letter Bounds (Lemma 4.3), Time-Sharing, and Terminal Symmetrization

**Fano’s inequality.** Fix a blocklength-$n$ deterministic adaptive code with symmetric rate $R_n = \min(R_{1,n}, R_{2,n})$ (where $R_{i,n} = \frac{1}{n}\log_2 |\mathcal{M}_i|$) and $P_e^{(n)} \le \frac{1}{2}$. Because $M_1 \perp M_2$, Fano’s inequality for decoding $M_1$ from $(M_2, Y^n)$ gives
$$H(M_1 \mid M_2, Y^n) \le h(P_e^{(n)}) + n R_{1,n} P_e^{(n)}, \qquad I(M_1; Y^n \mid M_2) = n R_{1,n} - H(M_1 \mid M_2, Y^n).$$
Since $Y^n \in \{0, 1\}^n$ implies $I(M_1; Y^n \mid M_2) \le H(Y^n) \le n$ and $h(P_e^{(n)}) \le 1$, we obtain $n R_{1,n}(1 - P_e^{(n)}) \le n + 1$, whence $R_{1,n} \le \frac{1 + 1/n}{1 - P_e^{(n)}} \le 4$ (and symmetrically $R_{2,n} \le 4$, so $R_n \le 4$). Setting $\delta_n := \frac{h(P_e^{(n)})}{n} + 4 P_e^{(n)} \to 0$ (as $P_e^{(n)} \to 0$) yields both
$$n(R_n - \delta_n) \le I(M_1; Y^n \mid M_2) \qquad \text{and} \qquad n(R_n - \delta_n) \le I(M_2; Y^n \mid M_1).$$

**Output-entropy bound (Lemma 4.3(1)).** Since $Y^n$ is deterministic given $(M_1, M_2)$, $H(Y^n \mid M_1, M_2) = 0$. Applying the chain rule and noting that $(X_2^{t-1}, X_{2,t})$ are deterministic functions of $(M_2, Y^{t-1})$ gives
$$I(M_1; Y^n \mid M_2) = H(Y^n \mid M_2) = \sum_{t=1}^n H(Y_t \mid M_2, Y^{t-1}) = \sum_{t=1}^n H(Y_t \mid M_2, X_{2,t}, Z_{1,t}).$$
Because $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ is a function of $(M_1, Z_{1,t})$ and $(M_2, X_{2,t})$ is a function of $(M_2, Z_{1,t})$, Lemma 4.1 ($M_1 \perp M_2 \mid Z_{1,t}$) implies $X_{1,t} \perp (M_2, X_{2,t}) \mid Z_{1,t}$. Since $Y_t = X_{1,t} X_{2,t}$, $Y_t$ is conditionally independent of $M_2$ given $(X_{2,t}, Z_{1,t})$, so
$$H(Y_t \mid M_2, X_{2,t}, Z_{1,t}) = H(Y_t \mid X_{2,t}, Z_{1,t}).$$
Conditioned on $Z_{1,t}$:
- if $X_{2,t} = 0$, then $Y_t = 0$ deterministically (entropy $0$);
- if $X_{2,t} = 1$ (which occurs with conditional probability $\Pr(X_{2,t} = 1 \mid Z_{1,t}) = B_t$), then $Y_t = X_{1,t}$, and by $X_{1,t} \perp X_{2,t} \mid Z_{1,t}$ together with Lemma 4.2, $Y_t \sim \mathrm{Bern}(\Pr(X_{1,t} = 1 \mid Z_{1,t})) = \mathrm{Bern}(\mathbb{E}[A_t \mid Z_{1,t}])$, contributing entropy $h(\mathbb{E}[A_t \mid Z_{1,t}])$.

Therefore $H(Y_t \mid X_{2,t}, Z_{1,t}) = \mathbb{E}[B_t\, h(\mathbb{E}[A_t \mid Z_{1,t}])]$. Now apply **conditional Jensen’s inequality (first use)**: since $B_t \ge 0$ is $Z_{1,t}$-measurable (so $\sigma(B_t) \subseteq \sigma(Z_{1,t})$) and $h$ is concave on $[0, 1]$,
$$\mathbb{E}\Big[B_t\, h\big(\mathbb{E}[A_t \mid Z_{1,t}]\big)\Big] = \mathbb{E}\Big[B_t\, \mathbb{E}\big[h(\mathbb{E}[A_t \mid Z_{1,t}]) \mid B_t\big]\Big] \le \mathbb{E}\Big[B_t\, h\big(\mathbb{E}[\mathbb{E}[A_t \mid Z_{1,t}] \mid B_t]\big)\Big] = \mathbb{E}\Big[B_t\, h\big(\mathbb{E}[A_t \mid B_t]\big)\Big].$$
Summing over $t = 1, \dots, n$ yields Lemma 4.3(1):
$$I(M_1; Y^n \mid M_2) = \sum_{t=1}^n \mathbb{E}\Big[B_t\, h\big(\mathbb{E}[A_t \mid Z_{1,t}]\big)\Big] \le \sum_{t=1}^n \mathbb{E}\Big[B_t\, h\big(\mathbb{E}[A_t \mid B_t]\big)\Big].$$

**Causal input-entropy bound (Lemma 4.3(2)).** Expand $H(X_2^n, Y^n \mid M_1)$ in two ways:
1. By the chain rule separating $Y^n$ and $X_2^n$, using $H(Y^n \mid M_1, M_2) = 0$:
   $$H(X_2^n, Y^n \mid M_1) = H(Y^n \mid M_1) + H(X_2^n \mid M_1, Y^n) = I(M_2; Y^n \mid M_1) + H(X_2^n \mid M_1, Y^n).$$
2. By the chain rule across $t = 1, \dots, n$, noting $(X_2^{t-1}, Y^{t-1}) = Z_{1,t}$:
   $$H(X_2^n, Y^n \mid M_1) = \sum_{t=1}^n H(X_{2,t}, Y_t \mid M_1, Z_{1,t}) = \sum_{t=1}^n H(X_{2,t} \mid M_1, Z_{1,t}) = \sum_{t=1}^n H(X_{2,t} \mid Z_{1,t}) = \sum_{t=1}^n \mathbb{E}[h(B_t)].$$
   Here the second equality holds because $(M_1, Y^{t-1}, X_{2,t})$ deterministically fixes $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ and hence $Y_t = X_{1,t} X_{2,t}$; the third equality holds because $X_{2,t} = f_{2,t}(M_2, Y^{t-1})$ is a function of $(M_2, Z_{1,t})$, so Lemma 4.1 gives $X_{2,t} \perp M_1 \mid Z_{1,t}$; and the final equality uses $X_{2,t} \mid Z_{1,t} \sim \mathrm{Bern}(B_t)$.

Dropping $H(X_2^n \mid M_1, Y^n) \ge 0$ (which is in fact $\le H(M_2 \mid M_1, Y^n) \le n\delta_n$, making the bound nearly tight) yields Lemma 4.3(2):
$$I(M_2; Y^n \mid M_1) \le \sum_{t=1}^n \mathbb{E}[h(B_t)].$$

**Why the exact same variable $B_t$ governs both bounds.** Both derivations isolate the **same** past-history conditioning variable $Z_{1,t} = (X_2^{t-1}, Y^{t-1})$ and apply the same independence $M_1 \perp M_2 \mid Z_{1,t}$:
- in direction $1 \to 2$ ($I(M_1; Y^n \mid M_2)$), $X_{2,t}$ opens the channel with conditional probability $\Pr(X_{2,t} = 1 \mid Z_{1,t}) = B_t$, weighting $h(\mathbb{E}[A_t \mid Z_{1,t}])$;
- in direction $2 \to 1$ ($I(M_2; Y^n \mid M_1)$), expanding $H(X_2^n, Y^n \mid M_1)$ causally yields $H(X_{2,t} \mid M_1, Z_{1,t}) = H(X_{2,t} \mid Z_{1,t}) = \mathbb{E}[h(B_t)]$.
Swapping $1 \leftrightarrow 2$ yields the mirror bounds $I(M_2; Y^n \mid M_1) \le \sum_{t=1}^n \mathbb{E}[A_t\, h(\mathbb{E}[B_t \mid A_t])]$ and $I(M_1; Y^n \mid M_2) \le \sum_{t=1}^n \mathbb{E}[h(A_t)]$.

**Time-sharing $T$ and terminal symmetrization $S$ yielding $C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^*$.** Draw independent $T \sim \mathrm{Unif}\{1, \dots, n\}$ and $S \sim \mathrm{Bern}(1/2)$ (independent of the messages) and set
$$(A, B) := \begin{cases} (A_T, B_T), & S = 0, \\ (B_T, A_T), & S = 1. \end{cases}$$
Then $(A, B)$ has finite support in $[0, 1]^2$ and satisfies $(A, B) \stackrel{d}{=} (B, A)$, so $(A, B) \in \mathcal{S} := \{(A, B) \text{ finite-support on } [0, 1]^2 : (A, B) \stackrel{d}{=} (B, A)\}$. Averaging Lemma 4.3 and its mirror bound over both directions and $t \in \{1, \dots, n\}$ gives:
1. Input-entropy bound:
   $$R_n - \delta_n \le \frac{1}{2n}\big(I(M_2; Y^n \mid M_1) + I(M_1; Y^n \mid M_2)\big) \le \frac{1}{2n}\sum_{t=1}^n \big(\mathbb{E}[h(B_t)] + \mathbb{E}[h(A_t)]\big) = \mathbb{E}[h(B)].$$
2. Output-entropy bound (using **conditional Jensen’s inequality a second time** to drop $(T, S)$, since $B \ge 0$ and $h$ is concave):
   $$\begin{aligned}
   R_n - \delta_n
   &\le \frac{1}{2n}\big(I(M_1; Y^n \mid M_2) + I(M_2; Y^n \mid M_1)\big) \\
   &\le \frac{1}{2n}\sum_{t=1}^n \Big(\mathbb{E}\big[B_t\, h(\mathbb{E}[A_t \mid B_t])\big] + \mathbb{E}\big[A_t\, h(\mathbb{E}[B_t \mid A_t])\big]\Big) \\
   &= \mathbb{E}\Big[B\, h\big(\mathbb{E}[A \mid B, T, S]\big)\Big]
   \;\le\; \mathbb{E}\Big[B\, h\big(\mathbb{E}[A \mid B]\big)\Big].
   \end{aligned}$$
Hence $R_n - \delta_n \le \min\{\mathbb{E}[h(B)],\, \mathbb{E}[B\, h(\mathbb{E}[A \mid B])]\} \le R_{\mathrm{sym\text{-}pair}}^*$. Letting $n \to \infty$ (with $\delta_n \to 0$) over any sequence of codes achieving rate $R$ proves $R \le R_{\mathrm{sym\text{-}pair}}^*$, so $C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^*$.

---

## 4. Lagrange Dual Upper Bound (Theorem 2) and Closed Form of $E_\lambda(b, c)$

**Derivation of the dual upper bound.** Fix any $(A, B) \in \mathcal{S}$, $\lambda \in [0, 1]$, and bounded function $c : [0, 1] \to \mathbb{R}$, and write $\hat{A} := \mathbb{E}[A \mid B] \in [0, 1]$.
1. *Scalarizing the minimum:* Since $\lambda \in [0, 1]$, $\min(x, y) \le \lambda x + (1-\lambda)y$, giving
   $$\min\Big\{\mathbb{E}[h(B)],\; \mathbb{E}[B\, h(\hat{A})]\Big\} \le \lambda\,\mathbb{E}[h(B)] + (1-\lambda)\,\mathbb{E}[B\, h(\hat{A})].$$
2. *Role of the zero-mean tower identity $\mathbb{E}[c(B)(A - \mathbb{E}[A \mid B])] = 0$:* Because $c(B)$ is $B$-measurable, the tower property yields $\mathbb{E}[c(B)(A - \hat{A})] = \mathbb{E}[c(B)\,\mathbb{E}[A - \hat{A} \mid B]] = 0$. Adding this zero-mean term decouples the conditional expectation $\hat{A} = \mathbb{E}[A \mid B]$ from the joint law of $(A, B)$ by introducing a linear coupling $+c(B)A$ while penalizing $\hat{A}$ by $-c(B)\hat{A}$:
   $$\lambda\,\mathbb{E}[h(B)] + (1-\lambda)\,\mathbb{E}[B\, h(\hat{A})] = \mathbb{E}\Big[\lambda h(B) + c(B) A + \big((1-\lambda) B\, h(\hat{A}) - c(B)\hat{A}\big)\Big].$$
3. *Pointwise maximization over $\hat{a} \in [0, 1]$:* Setting $E_\lambda(b, c) := \sup_{\hat{a} \in [0, 1]} ((1-\lambda)b\, h(\hat{a}) - c\hat{a})$ and $\Phi_{\lambda, c}(a, b) := \lambda h(b) + c(b)a + E_\lambda(b, c(b))$, since $\hat{A} \in [0, 1]$ a.s., we obtain
   $$\min\Big\{\mathbb{E}[h(B)],\; \mathbb{E}[B\, h(\hat{A})]\Big\} \le \mathbb{E}\big[\Phi_{\lambda, c}(A, B)\big].$$
4. *Role of symmetry $(A, B) \stackrel{d}{=} (B, A)$:* Since $(A, B) \in \mathcal{S}$ satisfies $(A, B) \stackrel{d}{=} (B, A)$, $\mathbb{E}[\Phi_{\lambda, c}(A, B)] = \mathbb{E}[\Phi_{\lambda, c}(B, A)]$. Averaging the two enforces symmetry in the pointwise bound (preventing asymmetric choices of $(a, b)$ from inflating $\Phi_{\lambda, c}(a, b)$ independently of $(b, a)$):
   $$\mathbb{E}\big[\Phi_{\lambda, c}(A, B)\big] = \mathbb{E}\!\left[\frac{\Phi_{\lambda, c}(A, B) + \Phi_{\lambda, c}(B, A)}{2}\right] = \mathbb{E}\big[S_{\lambda, c}(A, B)\big] \le \sup_{(a, b) \in [0, 1]^2} \frac{\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a)}{2}.$$
Taking the supremum over all $(A, B) \in \mathcal{S}$ gives $R_{\mathrm{sym\text{-}pair}}^* \le \sup_{(a, b) \in [0, 1]^2} \frac{1}{2}(\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a))$.

**Closed form of $E_\lambda(b, c) = \sup_{\hat{a} \in [0, 1]} (w\, h(\hat{a}) - c\hat{a})$ where $w := (1-\lambda)b \ge 0$.**
- **Case $b = 0$ (more generally, $w = (1-\lambda)b = 0$):** The objective reduces to $-c\hat{a}$ on $\hat{a} \in [0, 1]$, which attains its maximum at $\hat{a} = 0$ if $c \ge 0$ (value $0$) and at $\hat{a} = 1$ if $c < 0$ (value $-c$). Hence
  $$E_\lambda(0, c) = \max(0, -c).$$
- **Case $w = (1-\lambda)b > 0$:** Let $g(\hat{a}) := w\, h(\hat{a}) - c\hat{a}$. On $(0, 1)$,
  $$g'(\hat{a}) = w \log_2\!\left(\frac{1-\hat{a}}{\hat{a}}\right) - c, \qquad g''(\hat{a}) = -\frac{w}{\ln 2}\!\left(\frac{1}{\hat{a}} + \frac{1}{1-\hat{a}}\right) < 0,$$
  with $g'(\hat{a}) \to +\infty$ as $\hat{a} \to 0^+$ and $g'(\hat{a}) \to -\infty$ as $\hat{a} \to 1^-$. Thus $g$ is strictly concave on $[0, 1]$ and attains its unique maximum at the interior stationary point $\hat{a}^* \in (0, 1)$ satisfying
  $$\frac{1-\hat{a}^*}{\hat{a}^*} = 2^{c/w} \iff \hat{a}^* = \frac{1}{1 + 2^{c/w}}, \qquad 1 - \hat{a}^* = \frac{2^{c/w}}{1 + 2^{c/w}}.$$
  Substituting $\log_2 \hat{a}^* = -\log_2(1 + 2^{c/w})$ and $\log_2(1-\hat{a}^*) = \frac{c}{w} - \log_2(1 + 2^{c/w})$ gives
  $$\begin{aligned}
  E_\lambda(b, c) = w h(\hat{a}^*) - c\hat{a}^*
  &= w\Big[\hat{a}^*\log_2(1 + 2^{c/w}) + (1-\hat{a}^*)\Big(\log_2(1 + 2^{c/w}) - \frac{c}{w}\Big)\Big] - c\hat{a}^* \\
  &= -c + w\log_2\!\big(1 + 2^{c/w}\big).
  \end{aligned}$$
  Factoring $2^{c/w}$ from $(1 + 2^{c/w}) = 2^{c/w}(1 + 2^{-c/w})$ yields the equivalent form
  $$E_\lambda(b, c) = -c + w\Big(\frac{c}{w} + \log_2\!\big(1 + 2^{-c/w}\big)\Big) = w\log_2\!\big(1 + 2^{-c/w}\big).$$
  Both representations are algebraically identical for all $w > 0, c \in \mathbb{R}$, with each naturally adapted to its sign regime:
  - for $c \ge 0$: $E_\lambda(b, c) = w\log_2(1 + 2^{-c/w})$ keeps the exponent $-c/w \le 0$ (so $2^{-c/w} \in (0, 1]$ and $E_\lambda(b, c) \to 0$ as $w \to 0^+$);
  - for $c < 0$: $E_\lambda(b, c) = -c + w\log_2(1 + 2^{c/w})$ keeps the exponent $c/w < 0$ (so $2^{c/w} \in (0, 1)$ and $E_\lambda(b, c) \to -c$ as $w \to 0^+$).

---

## 5. Dyadic Convex-Envelope Certificate (Theorem 3), Strict Separation (Theorem 1), and Near-Tightness (Theorem 4)

Fix the 4-parameter rational certificate
$$\lambda_0 = \frac{103}{1250}, \qquad c(u) = c_0 + c_1 u + c_2 u^2 = -\frac{279}{5000} - \frac{18389}{10000}\, u + \frac{503}{400}\, u^2 \qquad \left(c_2 = \frac{503}{400} > 0\right).$$
By symmetry $S_{\lambda_0, c}(a, b) = S_{\lambda_0, c}(b, a)$, it suffices to prove $S_{\lambda_0, c}(a, b) \le \frac{63914}{100000}$ on the triangle $T := \{0 \le a \le b \le 1\}$.

**Algebraic splitting on a dyadic box $[a_L, a_U] \times [b_L, b_U]$.** Let $(a_M, b_M) := (\frac{a_L + a_U}{2}, \frac{b_L + b_U}{2})$ and $(h_a, h_b) := (\frac{a_U - a_L}{2}, \frac{b_U - b_L}{2})$. Using the exact identities
$$c(b)a = c(b)a_M + c(b_M)a - c(b_M)a_M + \big(c(b) - c(b_M)\big)(a - a_M),$$
$$c(a)b = c(a)b_M + c(a_M)b - c(a_M)b_M + \big(c(a) - c(a_M)\big)(b - b_M),$$
we rewrite $2 S_{\lambda_0, c}(a, b) = \Phi_{\lambda_0, c}(a, b) + \Phi_{\lambda_0, c}(b, a)$ as
$$\begin{aligned}
2 S_{\lambda_0, c}(a, b)
&= \Big[\lambda_0 h(b) + E_{\lambda_0}(b, c(b)) + c(b)a_M + c(a_M)b\Big]
 + \Big[\lambda_0 h(a) + E_{\lambda_0}(a, c(a)) + c(a)b_M + c(b_M)a\Big] \\
&\quad - c(b_M)a_M - c(a_M)b_M + \big(c(b) - c(b_M)\big)(a - a_M) + \big(c(a) - c(a_M)\big)(b - b_M).
\end{aligned}$$
Since $|a - a_M| \le h_a$ and $|b - b_M| \le h_b$, the bilinear remainder satisfies
$$\big|(c(b) - c(b_M))(a - a_M)\big| + \big|(c(a) - c(a_M))(b - b_M)\big| \le \Delta c_b\, h_a + \Delta c_a\, h_b,$$
where $\Delta c_b \ge \sup_{[b_L, b_U]} |c(b) - c(b_M)|$ and $\Delta c_a \ge \sup_{[a_L, a_U]} |c(a) - c(a_M)|$. This decouples the problem into two symmetric 1D brackets.

**Convexity of $c$ ($c_2 > 0$) and verification of the chord-deficit bound.** On $[b_L, b_U]$, parameterize $b(t) := (1-t)b_L + t b_U$ ($t \in [0, 1]$) and form the linear chord $c_{\mathrm{lin}}(t) := (1-t)c(b_L) + t c(b_U)$. Because $c(u) = c_0 + c_1 u + c_2 u^2$ is quadratic, its affine part matches $c_{\mathrm{lin}}(t)$ identically, leaving the exact chord deficit
$$c_{\mathrm{lin}}(t) - c(b(t)) = c_2\Big[(1-t)b_L^2 + t b_U^2 - \big((1-t)b_L + t b_U\big)^2\Big] = c_2\, t(1-t)(b_U - b_L)^2 =: \varepsilon(t),$$
so $c(b(t)) = c_{\mathrm{lin}}(t) - \varepsilon(t)$. Because $c_2 = \frac{503}{400} > 0$ and $0 \le t(1-t) \le \frac{1}{4}$ for $t \in [0, 1]$, we have
$$0 \le \varepsilon(t) \le \delta_q := \frac{c_2}{4}(b_U - b_L)^2.$$
Substituting $c(b(t)) = c_{\mathrm{lin}}(t) - \varepsilon(t)$ into $E_{\lambda_0}(b, c(b)) + c(b)a_M$ gives
$$\begin{aligned}
E_{\lambda_0}(b(t), c(b(t))) + c(b(t))a_M
&= \sup_{\hat{a} \in [0, 1]} \Big((1-\lambda_0)b(t)\, h(\hat{a}) + c(b(t))(a_M - \hat{a})\Big) \\
&= \sup_{\hat{a} \in [0, 1]} \Big((1-\lambda_0)b(t)\, h(\hat{a}) + c_{\mathrm{lin}}(t)(a_M - \hat{a}) + \varepsilon(t)(\hat{a} - a_M)\Big).
\end{aligned}$$
*Explicit verification of $\varepsilon(t)(\hat{a} - a_M) \le \delta_q(1 - a_M)$ for all $\hat{a} \in [0, 1]$:*
- Since $c_2 > 0$, $t(1-t) \ge 0$, and $(b_U - b_L)^2 \ge 0$, we have $\varepsilon(t) \ge 0$.
- For every $\hat{a} \in [0, 1]$, $\hat{a} \le 1$, so $\hat{a} - a_M \le 1 - a_M$. Multiplying by $\varepsilon(t) \ge 0$ preserves the inequality: $\varepsilon(t)(\hat{a} - a_M) \le \varepsilon(t)(1 - a_M)$.
- Because $[a_L, a_U] \subseteq [0, 1]$, the midpoint satisfies $a_M \in [0, 1]$, hence $1 - a_M \ge 0$. Combining $1 - a_M \ge 0$ with $\varepsilon(t) \le \delta_q$ yields $\varepsilon(t)(1 - a_M) \le \delta_q(1 - a_M)$.
(In particular, when $\hat{a} < a_M$ the left-hand side is $\le 0 \le \delta_q(1 - a_M)$, so the bound holds uniformly over all $\hat{a} \in [0, 1]$.)

Taking the supremum over $\hat{a} \in [0, 1]$ yields
$$E_{\lambda_0}(b(t), c(b(t))) + c(b(t))a_M \le E_{\lambda_0}\big(b(t), c_{\mathrm{lin}}(t)\big) + c_{\mathrm{lin}}(t)a_M + \delta_q(1 - a_M).$$

**Reduction to endpoints of convex 1D envelopes $\Psi(t)$.** Upper-bound $\lambda_0 h(b(t))$ on $[b_L, b_U]$ by an affine function $L_h(t)$: a rational tangent line on interior boxes (valid by concavity of $h$), or a monotonicity constant when $b_L = 0$ or $b_U = 1$. Define
$$\Psi(t) := L_h(t) + E_{\lambda_0}\big(b(t), c_{\mathrm{lin}}(t)\big) + c_{\mathrm{lin}}(t)a_M + c(a_M)b(t) + \delta_q(1 - a_M).$$
For each fixed $\hat{a} \in [0, 1]$, $(1-\lambda_0)b(t)\, h(\hat{a}) - c_{\mathrm{lin}}(t)\hat{a}$ is affine in $t$, so its pointwise supremum $E_{\lambda_0}(b(t), c_{\mathrm{lin}}(t))$ is **convex** in $t$. Adding the remaining affine and constant terms keeps $\Psi(t)$ convex on $[0, 1]$, so its maximum over $[0, 1]$ is attained at the endpoints $t \in \{0, 1\}$. Applying the symmetric 1D envelope to $a \in [a_L, a_U]$ reduces certifying the entire box to rational endpoint evaluations. An exhaustive dyadic cover of $T$ (755 leaf boxes with exact $T$-area $1/2$ in exact rational Python; kernel-checked dyadic tree in Lean via `rfl`) certifies $S_{\lambda_0, c}(a, b) \le 0.639139302037 < \frac{63914}{100000}$.

**Strict separation via $U^*$ (Theorem 1) and near-tightness via the 3-level pair (Theorem 4).**
- *Strict separation (Theorem 1):* Because $R_{\mathrm{ZBS}}^*$ is a supremum over finite-alphabet configurations $U$, evaluating the explicit 3-point rational configuration $U^* \in \{0, 1, 2\}$ with
  $$\big(p(0), a_0, b_0\big) = \left(\tfrac{67126714}{10^8},\, \tfrac{71026371}{10^8},\, \tfrac{71026371}{10^8}\right),\quad \big(p(1), a_1, b_1\big) = \left(\tfrac{16436643}{10^8},\, \tfrac{39817867}{10^8},\, \tfrac{96850754}{10^8}\right),\quad \big(p(2), a_2, b_2\big) = \big(p(1), b_1, a_1\big)$$
  yields $I(X_i; Y, B \mid X_j, U^*) \ge 0.646283152424$ and $I(X_i; Y \mid X_j) \ge 0.646283154201$ for both $i \neq j$, certifying the lower bound $R_{\mathrm{ZBS}}^* > \frac{64628315}{10^8}$ (with complementary exact-rational verification over 548 dyadic boxes certifying $R_{\mathrm{ZBS}}^* \le 0.646283963857 < 0.646284$). Combining this lower bound with Theorem 3 ($C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^* \le \frac{63914}{10^5}$) strictly separates $C_{\mathrm{sym}}$ below $R_{\mathrm{ZBS}}^*$ by more than $0.007143$ bits per channel use.
- *Near-tightness (Theorem 4):* Because $R_{\mathrm{sym\text{-}pair}}^*$ is a supremum over $(A, B) \in \mathcal{S}$, the explicit 3-level rational symmetric pair on
  $$\{u_0, u_1, u_2\} = \left\{\frac{14651630}{10^9},\; \frac{689093567}{10^9},\; \frac{975203192}{10^9}\right\}$$
  with mass $0.6561$ on $(u_1, u_1)$ and mass $0.3439$ on the smoothed L-shape atoms $(u_0, u_2), (u_2, u_0), (u_2, u_2)$ witnesses $R_{\mathrm{sym\text{-}pair}}^* \ge 0.639082780447 > 0.6390827$. This lies within $5.7 \times 10^{-5}$ bits of the 4-parameter dual upper bound $0.639139302037$, proving the 4-parameter quadratic dual is nearly tight for $R_{\mathrm{sym\text{-}pair}}^*$. Geometrically, $\mathbb{E}[h(B)] \ge R$ prevents boundary collapse to $\{0, 1\}^2$ (where $h(0) = h(1) = 0$) and pulls the L-shape atoms strictly inward; indeed, Theorem 3 implies that any $(A, B) \in \mathcal{S}$ with $\mathbb{E}[B\, h(\mathbb{E}[A \mid B])] \ge 0.64628315$ must violate input entropy with $\mathbb{E}[h(B)] \le 0.5596 < 0.6463$.

---

## 6. Counterfactual: Dropping the Causal Input-Entropy Bound ($\lambda = 0$)

### (a) Surviving converse components and validity of $C_{\mathrm{sym}} \le R_{\mathrm{out}}^*$

- **What survives:** Fano’s inequality ($n(R_n - \delta_n) \le I(M_1; Y^n \mid M_2)$ and $n(R_n - \delta_n) \le I(M_2; Y^n \mid M_1)$ with $\delta_n \to 0$), Lemma 4.1 ($M_1 \perp M_2 \mid Z_{1,t}, Z_{2,t}, W_t$), Lemma 4.2 ($\Pr(X_{1,t} = 1 \mid W_t) = A_t$ and $\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}[A_t \mid Z_{1,t}]$), Lemma 4.3(1) (the output-entropy bound and its $1 \leftrightarrow 2$ mirror), time-sharing $T \sim \mathrm{Unif}\{1, \dots, n\}$, terminal symmetrization $S \sim \mathrm{Bern}(1/2)$ giving $(A, B) \in \mathcal{S}$, the second conditional Jensen step dropping $(T, S)$, and Theorem 2’s Lagrange duality specialized to $\lambda = 0$:
  $$R_{\mathrm{out}}^* := \sup_{(A, B) \in \mathcal{S}} \mathbb{E}\big[B\, h(\mathbb{E}[A \mid B])\big] \le \sup_{(a, b) \in [0, 1]^2} S_{0, c}(a, b), \qquad \Phi_{0, c}(a, b) = c(b)a + E_0(b, c(b)).$$
  Only Lemma 4.3(2) ($\mathbb{E}[h(B)] \ge R_n - \delta_n$) and the $\lambda > 0$ dual weight are dropped.
- **Does $C_{\mathrm{sym}} \le R_{\mathrm{out}}^*$ still hold?** **Yes.** Dropping one constraint from $\min\{\mathbb{E}[h(B)],\, \mathbb{E}[B\, h(\mathbb{E}[A \mid B])]\}$ only relaxes the upper bound:
  $$C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^* \le R_{\mathrm{out}}^*.$$
  Directly, every blocklength-$n$ code with $P_e^{(n)} \le \frac{1}{2}$ satisfies $R_n - \delta_n \le \mathbb{E}[B\, h(\mathbb{E}[A \mid B])] \le R_{\mathrm{out}}^*$, and letting $n \to \infty$ gives $C_{\mathrm{sym}} \le R_{\mathrm{out}}^*$.

### (b) Exact value of $R_{\mathrm{out}}^*$

Let $\phi := \frac{1 + \sqrt{5}}{2}$ be the golden ratio (satisfying $\phi^2 = \phi + 1$, $\phi^{-1} = \frac{\sqrt{5}-1}{2}$, $\phi^{-2} = \frac{3-\sqrt{5}}{2}$, and $1 + \phi^{-1} = \phi$). We prove:
$$R_{\mathrm{out}}^* = \log_2 \phi = \log_2\!\left(\frac{1 + \sqrt{5}}{2}\right) \approx 0.6942419\text{ bits}$$
(precisely Shannon’s 1961 outer bound).

**Explicit lower bound via a symmetric distribution on $\{0, 1\}^2$.** Define the 3-atom L-shape distribution $(A^*, B^*) \in \mathcal{S}$ supported on $\{(0, 1), (1, 0), (1, 1)\} \subset \{0, 1\}^2$ by
$$\Pr(A^* = 0, B^* = 1) = \Pr(A^* = 1, B^* = 0) = \frac{5 - \sqrt{5}}{10}, \qquad \Pr(A^* = 1, B^* = 1) = \frac{\sqrt{5}}{5}, \qquad \Pr(A^* = 0, B^* = 0) = 0.$$
These weights are positive, symmetric, and sum to $2 \cdot \frac{5 - \sqrt{5}}{10} + \frac{2\sqrt{5}}{10} = 1$, so $(A^*, B^*) \in \mathcal{S}$. Its marginal and conditional expectation on $B^* = 1$ are
$$p^* := \Pr(B^* = 1) = \frac{5 - \sqrt{5}}{10} + \frac{2\sqrt{5}}{10} = \frac{5 + \sqrt{5}}{10}, \qquad \mathbb{E}[A^* \mid B^* = 1] = \frac{\sqrt{5}/5}{(5 + \sqrt{5})/10} = \frac{2\sqrt{5}}{5 + \sqrt{5}} = \frac{\sqrt{5} - 1}{2} = \phi^{-1},$$
with $1 - \mathbb{E}[A^* \mid B^* = 1] = \frac{3 - \sqrt{5}}{2} = \phi^{-2}$. Hence
$$h(\phi^{-1}) = -\phi^{-1}\log_2(\phi^{-1}) - \phi^{-2}\log_2(\phi^{-2}) = (\phi^{-1} + 2\phi^{-2})\log_2 \phi = (1 + \phi^{-2})\log_2 \phi = \frac{5 - \sqrt{5}}{2}\log_2 \phi.$$
Since $B^* = 0$ contributes $0$, we obtain
$$\mathbb{E}\big[B^*\, h(\mathbb{E}[A^* \mid B^*])\big] = p^*\, h(\phi^{-1}) = \frac{5 + \sqrt{5}}{10} \cdot \frac{5 - \sqrt{5}}{2}\log_2 \phi = \frac{20}{20}\log_2 \phi = \log_2 \phi.$$
Thus $R_{\mathrm{out}}^* \ge \log_2 \frac{1+\sqrt{5}}{2}$.

*What happens to $\mathbb{E}[h(B^*)]$:* Because $B^* \in \{0, 1\}$ almost surely and $h(0) = h(1) = 0$, we have $\mathbb{E}[h(B^*)] = 0$. Dropping Lemma 4.3(2) allows total boundary collapse to $\{0, 1\}^2$, driving the input entropy to zero.

**Matching upper bound (via Theorem 2’s dual at $\lambda = 0$).** Take $\lambda = 0$ and the constant multiplier $c(b) \equiv -K$ with $K := \log_2 \phi > 0$ (so $2^{-K} = \phi^{-1}$ and $1 + 2^{-K} = 1 + \phi^{-1} = \phi = 2^K$, i.e. $\log_2(1 + 2^{-K}) = K$). Then $\Phi_{0, -K}(a, b) = -Ka + E_0(b, -K)$, and symmetrizing decouples $a$ and $b$ completely:
$$S_{0, -K}(a, b) = \frac{(-Ka + E_0(b, -K)) + (-Kb + E_0(a, -K))}{2} = \frac{g(a) + g(b)}{2},$$
where
$$g(u) := E_0(u, -K) - K u = \sup_{\hat{a} \in [0, 1]} \Big(u\big(h(\hat{a}) - K\big) + K\hat{a}\Big), \qquad u \in [0, 1].$$
For every fixed $\hat{a} \in [0, 1]$, $u \mapsto u(h(\hat{a}) - K) + K\hat{a}$ is affine in $u$, so $g$ is **convex** on $[0, 1]$ and achieves its maximum at the endpoints $u \in \{0, 1\}$. Using the closed forms from Question 4:
- $g(0) = E_0(0, -K) - 0 = \max(0, K) = K = \log_2 \phi$;
- $g(1) = E_0(1, -K) - K = \big(K + \log_2(1 + 2^{-K})\big) - K = \log_2(1 + 2^{-K}) = K = \log_2 \phi$.

Hence $g(u) \le \log_2 \phi$ for all $u \in [0, 1]$, so $S_{0, -K}(a, b) = \frac{g(a) + g(b)}{2} \le \log_2 \phi$ for all $(a, b) \in [0, 1]^2$. By Theorem 2, $R_{\mathrm{out}}^* \le \log_2 \phi$.

*(Alternative upper bound via perspective concavity and $AB \ge A + B - 1$.)* For any $(A, B) \in \mathcal{S}$, let $p := \mathbb{E}[B] = \mathbb{E}[A] \in [0, 1]$ and $q := \mathbb{E}[AB]$. If $p \le \frac{2}{3}$, then $\mathbb{E}[B\, h(\mathbb{E}[A \mid B])] \le \mathbb{E}[B] = p \le \frac{2}{3} < \log_2 \phi$ (since $\phi^3 = 2\phi + 1 = 2 + \sqrt{5} > 4$). If $p \in (\frac{2}{3}, 1]$, concavity of the perspective function $x h(y/x)$ (equivalently Jensen’s inequality under the tilted measure $d\mathbb{Q} = \frac{B}{p}\, d\mathbb{P}$) gives
$$\mathbb{E}\big[B\, h(\mathbb{E}[A \mid B])\big] \le p\, h\!\left(\frac{\mathbb{E}[B\,\mathbb{E}[A \mid B]]}{p}\right) = p\, h\!\left(\frac{q}{p}\right).$$
Because $A, B \in [0, 1]$, $(1 - A)(1 - B) \ge 0 \implies AB \ge A + B - 1$, so taking expectations gives $q \ge 2p - 1$ and hence $\frac{q}{p} \ge \frac{2p - 1}{p} = 2 - \frac{1}{p} > \frac{1}{2}$ (as $p > \frac{2}{3}$). Since $h$ is decreasing on $[\frac{1}{2}, 1]$,
$$p\, h\!\left(\frac{q}{p}\right) \le p\, h\!\left(\frac{2p - 1}{p}\right) = p\, h\!\left(\frac{1 - p}{p}\right) =: f(p).$$
Differentiating gives $f'(p) = \log_2 \frac{p(1 - p)}{(2p - 1)^2}$, which has the unique root $p^* = \frac{5 + \sqrt{5}}{10} \in (\frac{2}{3}, 1)$ (from $5p^2 - 5p + 1 = 0$), with $f'(p) > 0$ on $(\frac{2}{3}, p^*)$ and $f'(p) < 0$ on $(p^*, 1)$. Thus $f(p) \le f(p^*) = \log_2 \phi$.

Combining the matching lower and upper bounds establishes $R_{\mathrm{out}}^* = \log_2 \frac{1 + \sqrt{5}}{2}$.

### (c) Impossibility of certifying $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ at $\lambda = 0$

- **Can any dual multiplier $c : [0, 1] \to \mathbb{R}$ with $\lambda = 0$ certify $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$?** **No.** By weak duality (Theorem 2 at $\lambda = 0$), every bounded multiplier $c : [0, 1] \to \mathbb{R}$ satisfies
  $$\sup_{(a, b) \in [0, 1]^2} S_{0, c}(a, b) \;\ge\; R_{\mathrm{out}}^* \;=\; \log_2\!\left(\frac{1 + \sqrt{5}}{2}\right) \;\approx\; 0.6942419\text{ bits},$$
  whereas $R_{\mathrm{ZBS}}^* \le 0.646283963857 < 0.646284 < \log_2 \frac{1 + \sqrt{5}}{2}$. (Concretely, the witness $(A^*, B^*) \in \mathcal{S}$ forces $\sup_{[0, 1]^2} S_{0, c} \ge \mathbb{E}[S_{0, c}(A^*, B^*)] \ge \log_2 \phi$ for every $c$.) Therefore no choice of $c$ with $\lambda = 0$ can ever produce an upper bound below $\log_2 \frac{1+\sqrt{5}}{2}$, let alone below $R_{\mathrm{ZBS}}^*$.
- **What can be concluded about $C_{\mathrm{sym}}$ versus $R_{\mathrm{ZBS}}^*$ from the $\lambda = 0$ bound alone?** **Nothing.** The $\lambda = 0$ bound yields only $C_{\mathrm{sym}} \le \log_2 \frac{1+\sqrt{5}}{2} \approx 0.69424$ bits (Shannon’s 1961 outer bound), which lies strictly *above* $R_{\mathrm{ZBS}}^* \approx 0.64628315$ bits (by nearly $0.048$ bits). Consequently, the $\lambda = 0$ bound alone cannot prove $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ (nor even $C_{\mathrm{sym}} \le R_{\mathrm{ZBS}}^*$), and cannot distinguish whether $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ or $C_{\mathrm{sym}} = R_{\mathrm{ZBS}}^*$. The causal input-entropy constraint $\mathbb{E}[h(B)] \ge R$ of Lemma 4.3(2)—and hence $\lambda > 0$ in the dual—is indispensable to rule out boundary collapse and separate $C_{\mathrm{sym}}$ strictly below $R_{\mathrm{ZBS}}^*$.
