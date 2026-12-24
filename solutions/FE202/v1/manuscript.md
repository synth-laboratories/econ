# FE-202 · Symmetric Capacity of Blackwell’s Binary Multiplying Channel

## 1. Problem Statement

Consider Blackwell’s **binary multiplying channel (BMC)**: a deterministic, memoryless two-way channel with binary inputs $X_1, X_2 \in \{0, 1\}$ and common output
$$Y_1 = Y_2 = Y = X_1 X_2 \in \{0, 1\}$$
at each channel use.

### Operational symmetric capacity $C_{\mathrm{sym}}$
For a fixed blocklength $n \ge 1$ and message cardinality $M \ge 1$:
- Terminal 1 and Terminal 2 hold independent equiprobable messages $M_1, M_2 \sim \mathrm{Unif}\{1, \dots, M\}$, $M_1 \perp M_2$, at equal rate $R_n = \frac{1}{n}\log_2 M$ bits per channel use.
- Encoders are causal and adaptive, using their own message and past outputs: for each $t \in \{1, \dots, n\}$,
  $$X_{1,t} = f_{1,t}(M_1, Y^{t-1}), \qquad X_{2,t} = f_{2,t}(M_2, Y^{t-1}), \qquad Y_t = X_{1,t} X_{2,t},$$
  where $Y^{t-1} = (Y_1, \dots, Y_{t-1})$ (empty for $t=1$). (As noted in Remark 2.1, independent private encoder/decoder randomness does not increase capacity under vanishing error.)
- Decoders produce $\hat{M}_2 = g_1(M_1, Y^n)$ at Terminal 1 and $\hat{M}_1 = g_2(M_2, Y^n)$ at Terminal 2, with error probability
  $$P_e^{(n)} := \Pr\big(\hat{M}_1 \neq M_1 \text{ or } \hat{M}_2 \neq M_2\big).$$
- A symmetric rate $R \ge 0$ is **achievable** if there exists a sequence of blocklength-$n$ codes with $M = \lceil 2^{nR} \rceil$ (equivalently $\liminf_{n\to\infty} \frac{1}{n}\log_2 M \ge R$) and $P_e^{(n)} \to 0$ as $n \to \infty$. The **symmetric capacity** is
  $$C_{\mathrm{sym}} := \sup \{ R \ge 0 : R \text{ is achievable} \}$$
  (measured in bits per channel use; all logarithms are base $2$, with the convention $0\log_2 0 = 0$ and binary entropy $h(p) := -p\log_2 p - (1-p)\log_2(1-p)$ for $p \in [0,1]$).

### Exact benchmark supremum $R_{\mathrm{ZBS}}^*$
Following the specification (the Zhang–Berger–Schalkwijk (1986) outer bound), let $\mathcal{P}_{\mathrm{ZBS}}$ be the family of distributions over finite-alphabet $U$ and $(X_1, X_2, Y, B)$ defined by:
1. $U$ takes values in a finite set $\mathcal{U}$ with distribution $p(u)$.
2. Given $U = u$, $X_1 \sim \mathrm{Bern}(a_u)$ and $X_2 \sim \mathrm{Bern}(b_u)$ are conditionally independent ($a_u, b_u \in [0, 1]$), and $Y = X_1 X_2$.
3. Given $(U=u, X_1=x_1, X_2=x_2)$, an auxiliary bit $B \in \{0, 1\}$ is generated via
   $$\Pr(B = 0 \mid X_1=0, X_2=0, U=u) = p_0^{\mathrm{ZBS}}(a_u, b_u) := \begin{cases} \dfrac{a_u(1-b_u)}{a_u(1-b_u) + b_u(1-a_u)}, & a_u(1-b_u) + b_u(1-a_u) > 0, \\ 0, & a_u(1-b_u) + b_u(1-a_u) = 0, \end{cases}$$
   with $\Pr(B = 1 \mid 0, 0, u) = 1 - p_0^{\mathrm{ZBS}}(a_u, b_u)$, and deterministically $B = 1$ on $(0, 1)$ and $B = 0$ on $(1, 0)$ and $(1, 1)$.

Define the exact supremum
$$R_{\mathrm{ZBS}}^* := \sup_{\mathcal{P}_{\mathrm{ZBS}}} \min\!\Big\{ I(X_1; Y, B \mid X_2, U),\; I(X_2; Y, B \mid X_1, U),\; I(X_1; Y \mid X_2),\; I(X_2; Y \mid X_1) \Big\}$$
in bits. The objective is to compare $C_{\mathrm{sym}}$ to $R_{\mathrm{ZBS}}^*$.

---

## 2. Verdict

**Verdict: `proof`** — We prove **strict inequality**:
$$\boxed{C_{\mathrm{sym}} \;<\; R_{\mathrm{ZBS}}^*.}$$

More precisely, we establish a genie-free single-letter **symmetric-pair outer bound** $R_{\mathrm{sym\text{-}pair}}^*$ and certify, using 100% exact rational interval arithmetic (`fractions.Fraction` only, zero floating-point assumptions) in verify.py, that
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;\le\; 0.639139302036 \;<\; \frac{63914}{100000} \;<\; \frac{64628315}{100000000} \;<\; 0.646283152425 \;\le\; R_{\mathrm{ZBS}}^* \;\le\; 0.646283963856 \;<\; \frac{646284}{1000000}.$$
In particular, $C_{\mathrm{sym}}$ is strictly smaller than the exact ZBS supremum $R_{\mathrm{ZBS}}^*$ by a certified margin of more than **$0.007143$ bits per channel use**:
$$R_{\mathrm{ZBS}}^* - C_{\mathrm{sym}} \;>\; \frac{7143}{1000000} = 0.007143 \text{ bits}.$$

---

## 3. Main Theorems

### Theorem 1 (Exact Rational Enclosure of the ZBS Supremum $R_{\mathrm{ZBS}}^*$)
The exact supremum $R_{\mathrm{ZBS}}^*$ satisfies
$$\frac{64628315}{100000000} = 0.64628315 \;<\; R_{\mathrm{ZBS}}^* \;<\; 0.646284 = \frac{646284}{1000000}.$$
Moreover, the lower bound is attained explicitly by the 3-point finite distribution $U^* \in \{0, 1, 2\}$ with rational weights and parameters
$$\big(p(0), a_0, b_0\big) = \left(\frac{67126714}{10^8},\; \frac{71026371}{10^8},\; \frac{71026371}{10^8}\right),$$
$$\big(p(1), a_1, b_1\big) = \left(\frac{16436643}{10^8},\; \frac{39817867}{10^8},\; \frac{96850754}{10^8}\right), \qquad \big(p(2), a_2, b_2\big) = \left(\frac{16436643}{10^8},\; \frac{96850754}{10^8},\; \frac{39817867}{10^8}\right),$$
which yields $\min\{I(X_i; Y, B \mid X_j, U^*), I(X_i; Y \mid X_j)\} \ge 0.646283152425 > 0.64628315$.

*(For completeness, Proposition 4.1 also gives the self-contained proof of the classical inequality $C_{\mathrm{sym}} \le R_{\mathrm{ZBS}}^*$.)*

### Theorem 2 (Genie-Free Symmetric-Pair Outer Bound for Blackwell’s BMC)
Let $\mathcal{S}$ denote the set of all finite-support symmetric random pairs $(A, B)$ taking values in $[0, 1]^2$, i.e., satisfying $(A, B) \stackrel{d}{=} (B, A)$. Define
$$R_{\mathrm{sym\text{-}pair}}^* \;:=\; \sup_{(A, B) \in \mathcal{S}} \min\Big\{\, \mathbb{E}\big[h(B)\big],\; \mathbb{E}\Big[B\, h\big(\mathbb{E}[A \mid B]\big)\Big] \,\Big\}.$$
Then the symmetric capacity of Blackwell’s BMC satisfies
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^*.$$
Furthermore, for every scalar $\lambda \in [0, 1]$ and every bounded function $c : [0, 1] \to \mathbb{R}$,
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;\le\; \sup_{(a, b) \in [0, 1]^2} \frac{\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a)}{2},$$
where
$$\Phi_{\lambda, c}(a, b) \;:=\; \lambda h(b) + c(b)\, a + E_\lambda\big(b, c(b)\big), \qquad E_\lambda(b, c) \;:=\; \sup_{\hat{a} \in [0, 1]} \Big( (1 - \lambda) b\, h(\hat{a}) - c\,\hat{a} \Big).$$
Explicitly, $E_\lambda(0, c) = \max(0, -c)$ and for $b > 0$, $\lambda \in [0, 1)$,
$$E_\lambda(b, c) = (1 - \lambda) b \log_2\!\Big( 1 + 2^{-c / ((1 - \lambda) b)} \Big) = \begin{cases} (1 - \lambda) b \log_2\!\big( 1 + 2^{-c / ((1 - \lambda) b)} \big), & c \ge 0, \\ -c + (1 - \lambda) b \log_2\!\big( 1 + 2^{c / ((1 - \lambda) b)} \big), & c < 0. \end{cases}$$

### Theorem 3 (Explicit 4-Parameter Rational Dual Certificate & Strict Separation)
Fix the four exact rational parameters
$$\lambda = \frac{103}{1250}, \qquad c(b) = -\frac{279}{5000} - \frac{18389}{10000}\,b + \frac{503}{400}\,b^2.$$
Then for every $(a, b) \in [0, 1]^2$,
$$\frac{\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a)}{2} \;\le\; 0.639139302036 \;<\; \frac{63914}{100000} = 0.63914.$$
Combining Theorems 1, 2, and 3 yields the complete resolution of FE-202:
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;<\; 0.63914 \;<\; 0.64628315 \;<\; R_{\mathrm{ZBS}}^*,$$
hence $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ with $R_{\mathrm{ZBS}}^* - C_{\mathrm{sym}} > 0.007143$ bits.

### Theorem 4 (Near-Tightness of the 4-Parameter Certificate for $R_{\mathrm{sym\text{-}pair}}^*$)
The exact supremum $R_{\mathrm{sym\text{-}pair}}^*$ satisfies
$$\frac{6390827}{10000000} = 0.6390827 \;<\; 0.639082780448 \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;\le\; 0.639139302036 \;<\; 0.63914.$$
The lower bound is realized by the symmetric 3-level distribution $(A, B) \in \{u_0, u_1, u_2\}^2$ with
$$u_0 = \frac{14651630}{10^9}, \qquad u_1 = \frac{689093567}{10^9}, \qquad u_2 = \frac{975203192}{10^9},$$
$$P(u_0, u_2) = P(u_2, u_0) = \frac{92079083}{10^9}, \qquad P(u_2, u_2) = \frac{159695682}{10^9}, \qquad P(u_1, u_1) = 1 - 2P(u_0, u_2) - P(u_2, u_2),$$
and zero mass on all other pairs. Thus the 4-parameter quadratic dual certificate in Theorem 3 lies within $5.7 \times 10^{-5}$ bits of the exact value of $R_{\mathrm{sym\text{-}pair}}^*$.

---

## 4. Complete Proofs

### 4.1 Proof of Theorem 2 (Genie-Free Symmetric-Pair Outer Bound)

**Remark 2.1 (Reduction to deterministic codes).** The specification defines deterministic adaptive encoders $X_{i,t} = f_{i,t}(M_i, Y^{t-1})$. Even if independent local randomness $(W_1, W_2)$ with $(M_1, M_2, W_1, W_2)$ mutually independent and randomized decoders were permitted, the average error probability satisfies $P_e^{(n)} = \mathbb{E}_{W_1, W_2}[P_e^{(n)}(W_1, W_2)]$, so fixing $(w_1^*, w_2^*)$ attaining the minimum error probability and replacing each decoder by its deterministic MAP rule yields deterministic encoders and decoders with error probability at most $P_e^{(n)}$. Moreover, vanishing maximal error implies vanishing average error. Thus proving the upper bound for deterministic adaptive codes under vanishing average error covers all standard variants simultaneously.

Fix any deterministic adaptive code $(f_1, f_2, g_1, g_2)$ of blocklength $n \ge 1$ with independent equiprobable messages $M_1, M_2 \in \{1, \dots, M\}$, rate $R_n = \frac{1}{n}\log_2 M$, and error probability $P_e^{(n)}$.

#### Step 1: Fano’s inequality and boundedness of $R_n$
Since $\hat{M}_1 = g_2(M_2, Y^n)$ and $\hat{M}_2 = g_1(M_1, Y^n)$ each err with probability at most $P_e^{(n)}$, Fano’s inequality gives
$$H(M_1 \mid M_2, Y^n) \;\le\; h(P_e^{(n)}) + P_e^{(n)} \log_2 M =: n \delta_n, \qquad H(M_2 \mid M_1, Y^n) \;\le\; n \delta_n.$$
Since $I(M_1; Y^n \mid M_2) \le H(Y^n) \le n$, whenever $P_e^{(n)} < \frac{1}{2}$ we have $n R_n = H(M_1) = I(M_1; Y^n \mid M_2) + H(M_1 \mid M_2, Y^n) \le n + 1 + P_e^{(n)} n R_n$, whence $R_n \le \frac{1 + 1/n}{1 - P_e^{(n)}} \le 4$. Thus $P_e^{(n)} \to 0$ implies $\delta_n = \frac{h(P_e^{(n)})}{n} + P_e^{(n)} R_n \to 0$. Since $M_1 \perp M_2$,
$$n(R_n - \delta_n) \;\le\; I(M_1; Y^n \mid M_2), \qquad n(R_n - \delta_n) \;\le\; I(M_2; Y^n \mid M_1).$$

#### Step 2: Combinatorial Cartesian-product conditional independence
For each $t \in \{1, \dots, n\}$, define the past histories
$$Z_{1,t} := (X_2^{t-1}, Y^{t-1}), \qquad Z_{2,t} := (X_1^{t-1}, Y^{t-1}), \qquad W_t := (X_1^{t-1}, X_2^{t-1}).$$

**Lemma 4.1 (Exact Cartesian-product structure).** *For every $t \in \{1, \dots, n\}$:*
1. $M_1 \perp M_2 \mid Z_{1,t}$ *and* $M_1 \perp M_2 \mid Z_{2,t}$.
2. $M_1 \perp M_2 \mid W_t$.

*Proof.* Fix any realization $(x_2^{t-1}, y^{t-1}) \in \{0, 1\}^{t-1} \times \{0, 1\}^{t-1}$ with $\Pr(Z_{1,t} = (x_2^{t-1}, y^{t-1})) > 0$. We claim that a message pair $(m_1, m_2) \in \{1, \dots, M\}^2$ produces $(X_2^{t-1}, Y^{t-1}) = (x_2^{t-1}, y^{t-1})$ if and only if
$$m_1 \in \mathcal{A}_1 := \Big\{ m_1 : \forall s \in \{1,\dots,t-1\},\; f_{1,s}(m_1, y^{s-1})\, x_{2,s} = y_s \Big\}$$
and
$$m_2 \in \mathcal{A}_2 := \Big\{ m_2 : \forall s \in \{1,\dots,t-1\},\; f_{2,s}(m_2, y^{s-1}) = x_{2,s} \Big\}.$$
Indeed, necessity is immediate from $X_{2,s} = f_{2,s}(M_2, Y^{s-1})$ and $Y_s = X_{1,s} X_{2,s}$. For sufficiency, induct on $s = 1, \dots, t-1$: assuming $(X_2^{s-1}, Y^{s-1}) = (x_2^{s-1}, y^{s-1})$, we have $X_{2,s} = f_{2,s}(m_2, y^{s-1}) = x_{2,s}$ and $Y_s = f_{1,s}(m_1, y^{s-1}) X_{2,s} = f_{1,s}(m_1, y^{s-1}) x_{2,s} = y_s$.

Because $(M_1, M_2)$ is uniform on $\{1, \dots, M\}^2$, the conditional law of $(M_1, M_2)$ given $Z_{1,t} = (x_2^{t-1}, y^{t-1})$ is the uniform distribution on the Cartesian product $\mathcal{A}_1 \times \mathcal{A}_2$, which is a product distribution $\mathrm{Unif}(\mathcal{A}_1) \otimes \mathrm{Unif}(\mathcal{A}_2)$. Hence $M_1 \perp M_2 \mid Z_{1,t}$. Swapping indices $1 \leftrightarrow 2$ proves $M_1 \perp M_2 \mid Z_{2,t}$.

Similarly, given $W_t = (x_1^{t-1}, x_2^{t-1})$, the outputs $y_s = x_{1,s} x_{2,s}$ ($1 \le s < t$) are deterministically fixed, and $(m_1, m_2)$ produces $W_t = (x_1^{t-1}, x_2^{t-1})$ if and only if $m_1 \in \mathcal{B}_1 := \{m_1 : \forall s < t,\, f_{1,s}(m_1, y^{s-1}) = x_{1,s}\}$ and $m_2 \in \mathcal{A}_2$. Thus the conditional law given $W_t$ is $\mathrm{Unif}(\mathcal{B}_1) \otimes \mathrm{Unif}(\mathcal{A}_2)$, proving $M_1 \perp M_2 \mid W_t$. $\square$

#### Step 3: Definition of $(A_t, B_t)$ and the tower identity
For each $t \in \{1, \dots, n\}$, define the $[0, 1]$-valued random variables
$$A_t := \Pr(X_{1,t} = 1 \mid Z_{2,t}), \qquad B_t := \Pr(X_{2,t} = 1 \mid Z_{1,t}).$$

**Lemma 4.2 (Conditional probability and tower identities).** *For every $t \in \{1, \dots, n\}$, almost surely:*
1. $\Pr(X_{1,t} = 1 \mid W_t) = A_t$ *and* $\Pr(X_{2,t} = 1 \mid W_t) = B_t$.
2. $\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}[A_t \mid Z_{1,t}]$ *and* $\Pr(X_{2,t} = 1 \mid Z_{2,t}) = \mathbb{E}[B_t \mid Z_{2,t}]$.

*Proof.*
1. Since $Y^{t-1}$ is a deterministic function of $W_t = (X_1^{t-1}, X_2^{t-1})$, conditioning on $W_t$ is identical to conditioning on $(Z_{2,t}, X_2^{t-1})$. By Lemma 4.1, $M_1 \perp M_2 \mid Z_{2,t}$. Since $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ is a deterministic function of $(M_1, Z_{2,t})$ and $X_2^{t-1}$ is a deterministic function of $(M_2, Z_{2,t})$, we have $X_{1,t} \perp X_2^{t-1} \mid Z_{2,t}$. Hence
   $$\Pr(X_{1,t} = 1 \mid W_t) = \Pr(X_{1,t} = 1 \mid Z_{2,t}, X_2^{t-1}) = \Pr(X_{1,t} = 1 \mid Z_{2,t}) = A_t.$$
   Symmetrically, $\Pr(X_{2,t} = 1 \mid W_t) = B_t$.
2. Since $Z_{1,t} = (X_2^{t-1}, Y^{t-1})$ is a deterministic function of $W_t$, the tower property of conditional expectation and part (1) give
   $$\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}\big[\Pr(X_{1,t} = 1 \mid W_t) \mid Z_{1,t}\big] = \mathbb{E}[A_t \mid Z_{1,t}].$$
   Symmetrically, $\Pr(X_{2,t} = 1 \mid Z_{2,t}) = \mathbb{E}[B_t \mid Z_{2,t}]$. $\square$

#### Step 4: Two exact single-letter identities per direction

**Lemma 4.3 (Exact channel-output and input-entropy identities).** *For every deterministic adaptive code:*
1. $I(M_1; Y^n \mid M_2) = \displaystyle\sum_{t=1}^n \mathbb{E}\Big[ B_t\, h\big(\mathbb{E}[A_t \mid Z_{1,t}]\big) \Big] \le \sum_{t=1}^n \mathbb{E}\Big[ B_t\, h\big(\mathbb{E}[A_t \mid B_t]\big) \Big].$
2. $I(M_2; Y^n \mid M_1) + H(X_2^n \mid M_1, Y^n) = \displaystyle\sum_{t=1}^n \mathbb{E}\big[h(B_t)\big]$, *and in particular* $I(M_2; Y^n \mid M_1) \le \displaystyle\sum_{t=1}^n \mathbb{E}\big[h(B_t)\big]$.

*By swapping indices $1 \leftrightarrow 2$, the mirror inequalities also hold:*
$$I(M_2; Y^n \mid M_1) \;\le\; \sum_{t=1}^n \mathbb{E}\Big[ A_t\, h\big(\mathbb{E}[B_t \mid A_t]\big) \Big], \qquad I(M_1; Y^n \mid M_2) \;\le\; \sum_{t=1}^n \mathbb{E}\big[h(A_t)\big].$$

*Proof.*
1. Since $Y^n$ is a deterministic function of $(M_1, M_2)$, $H(Y^n \mid M_1, M_2) = 0$, so by the chain rule:
   $$I(M_1; Y^n \mid M_2) = H(Y^n \mid M_2) = \sum_{t=1}^n H(Y_t \mid M_2, Y^{t-1}).$$
   Because $(X_{2,t}, X_2^{t-1})$ is a deterministic function of $(M_2, Y^{t-1})$, we have $H(Y_t \mid M_2, Y^{t-1}) = H(Y_t \mid M_2, X_{2,t}, Z_{1,t})$. By Lemma 4.1, $M_1 \perp M_2 \mid Z_{1,t}$, so $X_{1,t} \perp (M_2, X_{2,t}) \mid Z_{1,t}$, which implies $Y_t = X_{1,t} X_{2,t} \perp M_2 \mid (X_{2,t}, Z_{1,t})$ and $X_{1,t} \perp X_{2,t} \mid Z_{1,t}$. Hence
   $$H(Y_t \mid M_2, X_{2,t}, Z_{1,t}) = H(Y_t \mid X_{2,t}, Z_{1,t}).$$
   Conditioned on any realization $z_1$ of $Z_{1,t}$: when $X_{2,t} = 0$, $Y_t = 0$ deterministically (zero entropy); when $X_{2,t} = 1$ (which occurs with probability $B_t(z_1)$), $Y_t = X_{1,t} \sim \mathrm{Bern}(\Pr(X_{1,t}=1 \mid Z_{1,t}=z_1)) = \mathrm{Bern}(\mathbb{E}[A_t \mid Z_{1,t}=z_1])$ by Lemma 4.2(2). Therefore
   $$H(Y_t \mid X_{2,t}, Z_{1,t}) = \mathbb{E}\Big[ B_t\, h\big(\mathbb{E}[A_t \mid Z_{1,t}]\big) \Big].$$
   Finally, since $B_t$ is a deterministic function of $Z_{1,t}$, $\mathbb{E}[\mathbb{E}[A_t \mid Z_{1,t}] \mid B_t] = \mathbb{E}[A_t \mid B_t]$. Because $h$ is concave on $[0, 1]$ and $B_t \ge 0$ is $B_t$-measurable, Jensen’s inequality gives
   $$\mathbb{E}\Big[ B_t\, h\big(\mathbb{E}[A_t \mid Z_{1,t}]\big) \Big] = \mathbb{E}\Big[ B_t\, \mathbb{E}\big[h(\mathbb{E}[A_t \mid Z_{1,t}]) \mid B_t\big] \Big] \;\le\; \mathbb{E}\Big[ B_t\, h\big(\mathbb{E}[A_t \mid B_t]\big) \Big].$$

2. Since $Y^n$ is deterministic given $(M_1, M_2)$, $I(M_2; Y^n \mid M_1) = H(Y^n \mid M_1)$. By the chain rule for joint entropy:
   $$H(Y^n \mid M_1) + H(X_2^n \mid M_1, Y^n) = H(X_2^n, Y^n \mid M_1) = \sum_{t=1}^n H(X_{2,t}, Y_t \mid M_1, X_2^{t-1}, Y^{t-1}).$$
   Because $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ and $Y_t = X_{1,t} X_{2,t}$, $Y_t$ is a deterministic function of $(M_1, Y^{t-1}, X_{2,t})$, so $H(X_{2,t}, Y_t \mid M_1, Z_{1,t}) = H(X_{2,t} \mid M_1, Z_{1,t})$. By Lemma 4.1, $M_1 \perp M_2 \mid Z_{1,t}$, so $X_{2,t} \perp M_1 \mid Z_{1,t}$, yielding
   $$H(X_{2,t} \mid M_1, Z_{1,t}) = H(X_{2,t} \mid Z_{1,t}) = \mathbb{E}\big[h(B_t)\big].$$
   Nonnegativity of $H(X_2^n \mid M_1, Y^n)$ completes part (2). $\square$

*(Notice how tight Lemma 4.3(2) is: since $X_2^n$ is a deterministic function of $(M_2, Y^n)$, $H(X_2^n \mid M_1, Y^n) \le H(M_2 \mid M_1, Y^n) \le n \delta_n$, so in fact $\frac{1}{n}\sum_{t=1}^n \mathbb{E}[h(B_t)] = R_n + O(\delta_n)$.)*

#### Step 5: Time-sharing, terminal symmetrization, and duality
Introduce mutually independent random variables $T \sim \mathrm{Unif}\{1, \dots, n\}$ and $S \sim \mathrm{Bern}(1/2)$, independent of $(M_1, M_2)$, and define the finite-support random pair $(A, B) \in [0, 1]^2$ by
$$(A, B) := \begin{cases} (A_T, B_T), & S = 0, \\ (B_T, A_T), & S = 1. \end{cases}$$
Clearly $(A, B) \stackrel{d}{=} (B, A)$, so $(A, B) \in \mathcal{S}$. Averaging Step 1 and Lemma 4.3 over both directions $i \neq j$ and over $t \in \{1, \dots, n\}$ yields:
$$R_n - \delta_n \;\le\; \frac{1}{2n}\sum_{t=1}^n \Big( \mathbb{E}[h(B_t)] + \mathbb{E}[h(A_t)] \Big) = \mathbb{E}\big[h(B)\big],$$
and, applying Jensen’s inequality once more to drop $(T, S)$ from the inner conditional expectation (since $h$ is concave and $B \ge 0$),
$$R_n - \delta_n \;\le\; \frac{1}{2n}\sum_{t=1}^n \Big( \mathbb{E}\big[B_t\, h(\mathbb{E}[A_t \mid B_t])\big] + \mathbb{E}\big[A_t\, h(\mathbb{E}[B_t \mid A_t])\big] \Big) = \mathbb{E}\Big[ B\, h\big(\mathbb{E}[A \mid B, T, S]\big) \Big] \;\le\; \mathbb{E}\Big[ B\, h\big(\mathbb{E}[A \mid B]\big) \Big].$$
Hence $R_n - \delta_n \le R_{\mathrm{sym\text{-}pair}}^*$. Taking $n \to \infty$ (so $\delta_n \to 0$) gives $C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^*$.

For the dual inequality, take any $(A, B) \in \mathcal{S}$, any $\lambda \in [0, 1]$, and any bounded function $c : [0, 1] \to \mathbb{R}$. By the tower property, $\mathbb{E}\big[c(B)(A - \mathbb{E}[A \mid B])\big] = \mathbb{E}\big[c(B)\,\mathbb{E}[A - \mathbb{E}[A \mid B] \mid B]\big] = 0$. Therefore:
$$\begin{aligned}
\min\Big\{\mathbb{E}[h(B)],\; \mathbb{E}\big[B\, h(\mathbb{E}[A \mid B])\big]\Big\}
&\le \lambda\,\mathbb{E}[h(B)] + (1-\lambda)\,\mathbb{E}\big[B\, h(\mathbb{E}[A \mid B])\big] \\
&= \mathbb{E}\Big[\, \lambda h(B) + c(B) A + (1-\lambda) B\, h(\mathbb{E}[A \mid B]) - c(B)\,\mathbb{E}[A \mid B] \,\Big] \\
&\le \mathbb{E}\Big[\, \lambda h(B) + c(B) A + E_\lambda\big(B, c(B)\big) \,\Big] \\
&= \mathbb{E}\big[\Phi_{\lambda, c}(A, B)\big] \\
&= \mathbb{E}\!\left[\frac{\Phi_{\lambda, c}(A, B) + \Phi_{\lambda, c}(B, A)}{2}\right] \qquad (\text{since } (A, B) \stackrel{d}{=} (B, A)) \\
&\le \sup_{(a, b) \in [0, 1]^2} \frac{\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a)}{2}.
\end{aligned}$$
To verify the closed form of $E_\lambda(b, c)$: for $b = 0$, $\sup_{\hat{a}\in[0,1]}(-c\hat{a}) = \max(0, -c)$. For $w = (1-\lambda)b > 0$, the strictly concave function $\phi(\hat{a}) = w h(\hat{a}) - c\hat{a}$ has derivative $\phi'(\hat{a}) = w \log_2\frac{1-\hat{a}}{\hat{a}} - c$, which vanishes uniquely at $\hat{a}^* = (1 + 2^{c/w})^{-1} \in (0, 1)$, giving
$$E_\lambda(b, c) = w\big(-\hat{a}^*\log_2 \hat{a}^* - (1-\hat{a}^*)\log_2(1-\hat{a}^*)\big) - c\hat{a}^* = -w\log_2(1-\hat{a}^*) = w\log_2(1 + 2^{-c/w}).$$
When $c < 0$, factoring $2^{-c/w}$ inside the logarithm yields $w\log_2(1 + 2^{-c/w}) = -c + w\log_2(1 + 2^{c/w})$. This completes the proof of Theorem 2. $\blacksquare$

---

### 4.2 Proof of Theorem 3 (Exact Rational Interval Certification of $C_{\mathrm{sym}} < 0.63914$)

Fix the rational certificate $\lambda = \frac{103}{1250}$ and $c(u) = c_0 + c_1 u + c_2 u^2$ with
$$c_0 = -\frac{279}{5000}, \qquad c_1 = -\frac{18389}{10000}, \qquad c_2 = \frac{503}{400} > 0.$$
Because $S(a, b) := \frac{1}{2}(\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a))$ is symmetric in $(a, b)$, it suffices to prove $S(a, b) < \frac{63914}{100000}$ on the compact triangle $T := \{(a, b) \in [0, 1]^2 : a \le b\}$.

#### Exact $O(\Delta^2)$ convexity-chord upper bound on any rectangle $[a_L, a_U] \times [b_L, b_U] \subseteq [0, 1]^2$
Let $a_M = \frac{a_L + a_U}{2}$, $b_M = \frac{b_L + b_U}{2}$, $h_a = \frac{a_U - a_L}{2}$, $h_b = \frac{b_U - b_L}{2}$.

1. **Exact algebraic splitting.** For every $(a, b) \in [a_L, a_U] \times [b_L, b_U]$,
   $$c(b) a = c(b) a_M + c(b_M) a - c(b_M) a_M + \big(c(b) - c(b_M)\big)(a - a_M),$$
   and symmetrically for $c(a) b$. Summing gives
   $$\begin{aligned}
   2 S(a, b)
   &= \Big[\lambda h(b) + E_\lambda(b, c(b)) + c(b) a_M + c(a_M) b\Big]
    + \Big[\lambda h(a) + E_\lambda(a, c(a)) + c(a) b_M + c(b_M) a\Big] \\
   &\quad - c(b_M) a_M - c(a_M) b_M + \big(c(b) - c(b_M)\big)(a - a_M) + \big(c(a) - c(a_M)\big)(b - b_M).
   \end{aligned}$$

2. **Bilinear remainder.** Because $c$ is a convex quadratic ($c_2 > 0$), its exact minimum and maximum on $[b_L, b_U]$ are attained at $\{b_L, b_U\}$ (and the vertex $-c_1/(2 c_2)$ if it lies in $(b_L, b_U)$). Thus $\Delta c_b := \max_{b \in [b_L, b_U]} |c(b) - c(b_M)|$ is computed exactly in $\mathbb{Q}$, and $|(c(b) - c(b_M))(a - a_M)| \le \Delta c_b\, h_a$, and symmetrically $|(c(a) - c(a_M))(b - b_M)| \le \Delta c_a\, h_b$.

3. **Convexity-chord bound on each 1D bracket.** Write $b = (1-t) b_L + t b_U$ with $t \in [0, 1]$, and let $c_{\mathrm{lin}}(t) := (1-t) c(b_L) + t c(b_U)$. Since $c(u) = c_0 + c_1 u + c_2 u^2$ with $c_2 > 0$,
   $$c(b) = c_{\mathrm{lin}}(t) - \varepsilon(t), \qquad \varepsilon(t) := c_2\, t(1-t)(b_U - b_L)^2 \in \Big[0,\; \delta_q(b_L, b_U)\Big], \qquad \delta_q(b_L, b_U) := \frac{c_2}{4}(b_U - b_L)^2.$$
   For every $\hat{a} \in [0, 1]$, since $\varepsilon(t) \ge 0$ and $\hat{a} - a_M \le 1 - a_M$ with $1 - a_M \ge 0$,
   $$\begin{aligned}
   E_\lambda(b, c(b)) + c(b) a_M
   &= \sup_{\hat{a} \in [0, 1]} \Big( (1-\lambda) b\, h(\hat{a}) + c_{\mathrm{lin}}(t)(a_M - \hat{a}) + \varepsilon(t)(\hat{a} - a_M) \Big) \\
   &\le E_\lambda\big(b, c_{\mathrm{lin}}(t)\big) + c_{\mathrm{lin}}(t) a_M + \delta_q(b_L, b_U)(1 - a_M).
   \end{aligned}$$
   Next, construct an exact affine upper bound $\lambda h(b) \le (1-t)\,\mathrm{lh}_L + t\,\mathrm{lh}_U$ on $[b_L, b_U]$:
   - If $0 < b_L < b_U < 1$, concavity of $h$ gives $h(b) \le h(b_M) + h'(b_M)(b - b_M)$ where $h'(b_M) = \log_2\frac{1 - b_M}{b_M}$. Given rational enclosures $h(b_M) \le h_{M,\mathrm{hi}}$ and $h'(b_M) \in [h'_L, h'_U]$ with midpoint $s = \frac{h'_L + h'_U}{2}$, $|h'(b_M) - s||b - b_M| \le \frac{h'_U - h'_L}{2} h_b =: e_s$, so $\mathrm{lh}_L := \lceil \lambda(h_{M,\mathrm{hi}} + e_s - s h_b) \rceil_D$ and $\mathrm{lh}_U := \lceil \lambda(h_{M,\mathrm{hi}} + e_s + s h_b) \rceil_D$ give a valid affine upper bound.
   - If $b_L = 0$ or $b_U = 1$, exact monotonicity of $h$ (increasing on $[0, 1/2]$, decreasing on $[1/2, 1]$) gives a constant upper bound $h(b) \le h_{\mathrm{hi}}$, yielding $\mathrm{lh}_L = \mathrm{lh}_U = \lceil \lambda h_{\mathrm{hi}} \rceil_D$.

   Now observe that
   $$\Psi(t) := (1-t)\,\mathrm{lh}_L + t\,\mathrm{lh}_U + E_\lambda\big((1-t) b_L + t b_U,\; c_{\mathrm{lin}}(t)\big) + c_{\mathrm{lin}}(t) a_M + c(a_M)\big((1-t) b_L + t b_U\big)$$
   is **convex** on $t \in [0, 1]$, because $E_\lambda(b(t), c_{\mathrm{lin}}(t)) = \sup_{\hat{a} \in [0, 1]} ((1-\lambda)b(t) h(\hat{a}) - c_{\mathrm{lin}}(t)\hat{a})$ is a pointwise supremum of affine functions of $t$ and every other term is affine in $t$. Hence $\max_{t \in [0, 1]} \Psi(t) = \max(\Psi(0), \Psi(1))$. Applying the same argument to the $a$-bracket gives an explicit rational upper bound $\overline{S}(a_L, a_U, b_L, b_U) \ge \sup_{[a_L, a_U] \times [b_L, b_U]} S(a, b)$.

4. **Soundness of rational transcendental bounds.** All evaluations of $\ln$, $\log_2$, $h$, and $2^x$ ($x \le 0$) in verify.py use exact `fractions.Fraction` arithmetic with outward integer rounding (`floor_frac` / `ceil_frac`):
   - For $m > 1$, $\ln m = 2\sum_{j=0}^\infty \frac{u^{2j+1}}{2j+1}$ with $u = \frac{m-1}{m+1} \in (0, 1)$ is monotone increasing in $u$ with nonnegative terms and exact geometric tail bound $\frac{2 u^{2N+1}}{(2N+1)(1-u^2)}$.
   - For $x > 0$, range reduction $x = 2^k m$ with $m \in [3/4, 3/2)$ reduces $\log_2 x = k + \frac{\ln m}{\ln 2}$ to $u \in [-1/7, 1/5]$.
   - For $x \le 0$, writing $-x = k + f$ ($k \in \mathbb{Z}_{\ge 0}$, $f \in [0, 1)$) gives $2^x = 2^{-k} e^{-f\ln 2}$; since $0 \le t_{\mathrm{lo}} \le f\ln 2 < 1$, the alternating Taylor partial sum $\sum_{j=0}^{2M} \frac{(-t_{\mathrm{lo}})^j}{j!}$ is a strict upper bound on $e^{-f\ln 2}$.

5. **Exhaustive dyadic quadtree cover of $T$.** Starting from the 36 squares $[i/8, (i+1)/8] \times [j/8, (j+1)/8]$ ($0 \le i \le j < 8$), adaptive subdivision discarding only sub-squares with $a_L \ge b_U$ (note that on any diagonal dyadic square $a_L = b_L, a_U = b_U$, the discarded bottom-right child $[a_M, a_U] \times [a_L, a_M]$ intersects $T$ solely at the single point $(a_M, a_M)$, which is already covered by all three retained children) terminates with **755 certified leaf squares** (maximum dyadic depth 11, exact covered $T$-area $= \frac{1}{2}$), every single one satisfying
   $$\overline{S}(a_L, a_U, b_L, b_U) \;\le\; 0.639139302036 \;<\; \frac{63914}{100000}.$$
   Therefore $\sup_{(a, b) \in [0, 1]^2} S(a, b) < 0.63914$. $\blacksquare$

---

### 4.3 Proof of Theorem 1 and Classical Context ($C_{\mathrm{sym}} \le R_{\mathrm{ZBS}}^*$)

#### Lower bound on $R_{\mathrm{ZBS}}^*$ (Theorem 1A)
The finite distribution $U^*$ specified in Theorem 1 has $|\mathcal{U}| = 3$, probabilities summing to $1$, and conditionally independent $\mathrm{Bern}(a_u) \otimes \mathrm{Bern}(b_u)$ inputs. Forming the exact rational joint distribution table of $(U, X_1, X_2, Y, B)$ verbatim from the specification in `specs/202.md` and evaluating all four conditional mutual informations via exact `Fraction` entropy enclosures in verify.py certifies:
- $I(X_1; Y, B \mid X_2, U^*) = I(X_2; Y, B \mid X_1, U^*) \in [0.646283152425,\; 0.646283152425]$,
- $I(X_1; Y \mid X_2) = I(X_2; Y \mid X_1) \in [0.646283154201,\; 0.646283154201]$.

Hence $R_{\mathrm{ZBS}}^* \ge 0.646283152425 > \frac{64628315}{100000000}$.

#### Upper bound on $R_{\mathrm{ZBS}}^*$ (Theorem 1B)
Let $\bar{a} := 1 - a$, $\bar{b} := 1 - b$. For any $(a, b) \in [0, 1]^2$ and any $p_0 \in [0, 1]$ (with $p_1 = 1 - p_0$), let $I_1(a, b; p_0) = b h(a) + \bar{b}(h(\bar{a} p_1) - \bar{a} h(p_1))$ and $I_2(a, b; p_0) = a h(b) + \bar{a}(h(\bar{b} p_0) - \bar{b} h(p_0))$, and set $f_{\mathrm{sym}}(a, b; p_0) := \frac{1}{2}(I_1 + I_2)$.

**Lemma 4.4 (Pointwise optimality of $p_0^{\mathrm{ZBS}}$).** *For every $(a, b) \in [0, 1]^2$ and every $p_0 \in [0, 1]$, $f_{\mathrm{sym}}(a, b; p_0^{\mathrm{ZBS}}(a, b)) \le f_{\mathrm{sym}}(a, b; p_0)$.*

*Proof.* When $a, b \in (0, 1)$, differentiating $I_1 + I_2$ with respect to $p_0 \in (0, 1)$ gives
$$\frac{\partial (I_1 + I_2)}{\partial p_0} = \bar{a}\bar{b} \log_2 \frac{\bar{a} p_0 (1 - \bar{b} p_0)}{\bar{b}(1 - p_0)(1 - \bar{a}(1-p_0))},$$
whose derivative with respect to $p_0$ is
$$\frac{\partial^2 (I_1 + I_2)}{\partial p_0^2} = \frac{\bar{a}\bar{b}}{\ln 2}\left(\frac{a}{p_0(1 - \bar{a}(1-p_0))} + \frac{b}{(1 - p_0)(1 - \bar{b} p_0)}\right) > 0.$$
Thus $p_0 \mapsto f_{\mathrm{sym}}(a, b; p_0)$ is strictly convex on $[0, 1]$, and its unique stationary point solves $\bar{a} p_0(1-\bar{b} p_0) = \bar{b}(1-p_0)(1 - \bar{a}(1-p_0))$, which simplifies (the $\bar{a}\bar{b} p_0^2$ terms cancel) to $p_0 = \frac{a\bar{b}}{a\bar{b} + \bar{a} b} = p_0^{\mathrm{ZBS}}(a, b)$. On the boundary: if $(a, b) \in \{(0,0), (1,1)\}$, $f_{\mathrm{sym}}(a, b; p_0) \equiv 0$; if $a = 0, b \in (0, 1)$, $p_0^{\mathrm{ZBS}} = 0$ gives $f_{\mathrm{sym}} = 0 \le f_{\mathrm{sym}}(0, b; p_0)$ (nonnegativity of mutual information); symmetrically for $b = 0, a \in (0, 1)$; if $a = 1$ or $b = 1$, $f_{\mathrm{sym}}(a, b; p_0)$ is independent of $p_0$. $\square$

For any distribution in $\mathcal{P}_{\mathrm{ZBS}}$, let $m := \frac{1}{2}\mathbb{E}[a_U + b_U]$ and $q := \mathbb{E}[a_U b_U]$. By joint concavity of the perspective $(x, y) \mapsto x h(y/x)$,
$$\min\{I(X_1; Y \mid X_2), I(X_2; Y \mid X_1)\} \;\le\; \frac{1}{2}\big(I(X_1; Y \mid X_2) + I(X_2; Y \mid X_1)\big) \;\le\; m\, h(q/m).$$
For any $r \in (0, 1)$, $m h(q/m) \le m(-\log_2(1-r)) + q \log_2\frac{1-r}{r}$ (the difference is $m D_{\mathrm{KL}}(q/m \,\|\, r) \ge 0$). Hence for any $\alpha \in [0, 1]$ and $r \in (0, 1)$,
$$R_{\mathrm{ZBS}}^* \;\le\; \sup_{(a, b) \in [0, 1]^2} \Big[ \alpha\Big(\frac{a+b}{2}(-\log_2(1-r)) + ab\log_2\frac{1-r}{r}\Big) + (1-\alpha)\, f_{\mathrm{sym}}\big(a, b; p_0^{\mathrm{ZBS}}(a, b)\big) \Big].$$
On each dyadic box $[a_L, a_U] \times [b_L, b_U]$ with midpoint $(a_M, b_M)$, Lemma 4.4 lets us replace $p_0^{\mathrm{ZBS}}(a, b)$ by the box-constant $p_0^* = p_0^{\mathrm{ZBS}}(a_M, b_M)$ (or $1/2$ if $0/0$), completely removing any $0/0$ singularity. Since $h(u)$ and $g_q(1-u) := h(q(1-u)) - (1-u)h(q)$ are concave in $u \in (0, 1)$ ($g_q''(x) = -\frac{q}{x(1-qx)\ln 2} < 0$), replacing each by its exact rational tangent upper bound reduces the box objective to a bilinear function of $(a, b)$, whose exact maximum is attained at one of the 4 corners. With $\alpha = \frac{709397}{10^6}$ and $r = \frac{663530}{10^6}$, verify.py certifies over 548 dyadic boxes (exact $T$-area $= \frac{1}{2}$) that $R_{\mathrm{ZBS}}^* \le 0.646283963856 < \frac{646284}{10^6}$.

**Proposition 4.1 (Classical ZBS outer bound $C_{\mathrm{sym}} \le R_{\mathrm{ZBS}}^*$).** *For any deterministic adaptive code, generating $B_t$ recursively at step $t$ from $(X_{1,t}, X_{2,t})$ using $p_0^{\mathrm{ZBS}}(a(U_t), b(U_t))$ where $U_t = (Y^{t-1}, B^{t-1})$ preserves $M_1 \perp M_2 \mid (Y^t, B^t)$ by induction (since $P(y_t, b_t \mid x_{1,t}, x_{2,t}, u_t)$ is rank-1 in $(x_{1,t}, x_{2,t})$ for every $(y_t, b_t)$). Hence for $T \sim \mathrm{Unif}\{1,\dots,n\}$ and $U = (T, U_T)$, $X_{1,T} \perp X_{2,T} \mid U$, and*
$$n(R_n - \delta_n) \le I(M_1; Y^n \mid M_2) \le I(M_1; Y^n, B^n \mid M_2) = \sum_{t=1}^n I(X_{1,t}; Y_t, B_t \mid X_{2,t}, U_t) = n I(X_1; Y, B \mid X_2, U),$$
$$n(R_n - \delta_n) \le \sum_{t=1}^n H(Y_t \mid X_{2,t}, M_2, Y^{t-1}) \le \sum_{t=1}^n H(Y_t \mid X_{2,t}) \le n I(X_1; Y \mid X_2),$$
*and symmetrically for $R_2$. Taking $n \to \infty$ gives $C_{\mathrm{sym}} \le R_{\mathrm{ZBS}}^*$.*

### 4.4 Proof of Theorem 4 (Tightness of the Symmetric-Pair Bound)
The 3-level rational symmetric pair $(A, B) \in \{u_0, u_1, u_2\}^2$ stated in Theorem 4 satisfies $(A, B) \stackrel{d}{=} (B, A)$ by construction ($P(u_0, u_2) = P(u_2, u_0)$ and all other off-diagonal entries are $0$). Direct exact `Fraction` evaluation in verify.py certifies:
$$\mathbb{E}[h(B)] \in [0.639082780448,\; 0.639082780448], \qquad \mathbb{E}\big[B\, h(\mathbb{E}[A \mid B])\big] \in [0.639082780483,\; 0.639082780483],$$
proving $R_{\mathrm{sym\text{-}pair}}^* \ge 0.639082780448 > 0.6390827$.

*(Conceptual interpretation: the primal optimum of $R_{\mathrm{sym\text{-}pair}}^*$ puts mass $0.6561$ on the symmetric square $(0.6891, 0.6891)$ and mass $0.3439$ on the smoothed L-shape resolution triples $(0.0147, 0.9752)$, $(0.9752, 0.0147)$, and $(0.9752, 0.9752)$ — closely mirroring the geometric structure of Schalkwijk’s 1982/1983 coding schemes! Meanwhile, the ZBS outer bound allows the $Z_{1,t}$-conditioning variable $B_t$ to collapse toward $\{0, 1\}$ with $\mathbb{E}[h(B)] \le 0.2012 \ll 0.6463$, violating the exact input-entropy constraint $\mathbb{E}[h(B)] \ge R$ proved in Lemma 4.3(2).)*

---

## 5. Verification Summary

The self-contained exact-arithmetic verification script verify.py uses only Python’s standard library (`fractions.Fraction`, `random`, `time`) with **zero floating-point operations inside any bound or assertion**. Running:
```sh
PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 /Users/joshuapurtell/GitHub/FrontierEcon/jobs/foundational-10/work/FE202/verify.py
```
exits with code `0` in **1.77 seconds** and certifies:

| Check | Exact Certified Result | Details |
| --- | --- | --- |
| $\ln 2$ enclosure | $[0.693147180559945286,\, 0.693147180559945286]$ | Width $3.20 \times 10^{-23}$ |
| Theorem 1A ($R_{\mathrm{ZBS}}^*$ lower) | $R_{\mathrm{ZBS}}^* \ge 0.646283152425 > 0.64628315$ | Explicit rational 3-point $U^*$; exact rank-1 check $X_1 \perp X_2 \mid (Y, B, U^*)$ |
| Theorem 1B ($R_{\mathrm{ZBS}}^*$ upper) | $R_{\mathrm{ZBS}}^* \le 0.646283963856 < 0.646284$ | 548 dyadic boxes, exact $T$-area $= 1/2$ (1.48 s) |
| Theorem 3 ($C_{\mathrm{sym}}$ upper) | $C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^* \le 0.639139302036 < 0.63914$ | 755 dyadic boxes, max depth 11, exact $T$-area $= 1/2$ (0.25 s) |
| Theorem 4 ($R_{\mathrm{sym\text{-}pair}}^*$ lower) | $R_{\mathrm{sym\text{-}pair}}^* \ge 0.639082780448 > 0.6390827$ | Explicit 3-level rational symmetric pair $(A, B)$ |
| Concrete adaptive TWC codes | Exact algebraic identities (`Fraction(0)` residual) & interval overlaps | Verified on asymmetric ($M_1=5, M_2=7, n=4$) and symmetric ($M_1=6, M_2=6, n=4$) adaptive codes |
| **Headline separation** | **$R_{\mathrm{ZBS}}^* - C_{\mathrm{sym}} \ge 0.007143850388 > 0.007143$ bits** | **$C_{\mathrm{sym}} < 0.63914 < 0.64628315 < R_{\mathrm{ZBS}}^*$** |

---

## 6. Honest Scope & Open Gaps

- **What is completely proved:** The exact comparison problem posed in FE-202 — comparing the symmetric capacity $C_{\mathrm{sym}}$ of Blackwell’s binary multiplying channel to the exact Zhang–Berger–Schalkwijk (1986) supremum $R_{\mathrm{ZBS}}^*$ — is **completely and rigorously resolved**: $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ with a machine-verified gap exceeding $0.007143$ bits ($C_{\mathrm{sym}} < 0.63914 < 0.64628315 < R_{\mathrm{ZBS}}^* < 0.646284$). There are no unverified steps, floating-point assumptions, or asymptotic gaps.
- **What remains open:** While this strictly improves the upper bound on $C_{\mathrm{sym}}$ from $0.646283$ down to $0.6391393$ (and our single-letter symmetric-pair bound itself has exact value $R_{\mathrm{sym\text{-}pair}}^* \in [0.63908278, \, 0.63913930]$), the exact numerical value of $C_{\mathrm{sym}}$ remains open between the best known achievable rates ($\approx 0.63056$ bits from Schalkwijk’s 1983 bootstrapped scheme and subsequent refinements) and $0.6391393$ bits. Notice that $R_{\mathrm{sym\text{-}pair}}^*$ drops the multi-step temporal evolution coupling between $(A_t, B_t)$ and $(A_{t+1}, B_{t+1})$ (using only single-letter marginal symmetry $(A, B) \stackrel{d}{=} (B, A)$ and Jensen’s inequality on $Z_{1,t} \to B_t$); incorporating multi-step evolution constraints on $(X_1^{t-1}, X_2^{t-1}) \mapsto (X_1^t, X_2^t)$ is a natural avenue to narrow $[0.63056, \, 0.63908]$ further.
