# Symmetric capacity of Blackwell’s binary multiplying channel

**Question.** Consider Blackwell’s binary multiplying channel (BMC): a deterministic, memoryless two-way channel with binary inputs $X_1, X_2 \in \{0, 1\}$ and common output $Y_1 = Y_2 = Y = X_1 X_2$ at each channel use. Terminals 1 and 2 hold independent equiprobable messages $M_1, M_2$ and use causal adaptive encoders $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ and $X_{2,t} = f_{2,t}(M_2, Y^{t-1})$ over a fixed blocklength $n$ with vanishing joint decoding error $P_e^{(n)} = \Pr(\hat{M}_1 \neq M_1 \text{ or } \hat{M}_2 \neq M_2) \to 0$ at equal rates $R$ bits per use in both directions; let $C_{\mathrm{sym}}$ be the resulting operational symmetric capacity. For the exact benchmark outer bound $R_{\mathrm{ZBS}}^*$ (Zhang–Berger–Schalkwijk 1986; Hekstra–Willems 1989), take the supremum over all finite-alphabet $U$, conditionally independent inputs $X_1 \sim \mathrm{Bern}(a_u)$, $X_2 \sim \mathrm{Bern}(b_u)$ given $U = u$, and auxiliary bit $B \in \{0, 1\}$ with
$$\Pr(B = 0 \mid 0, 0, u) = p_0^{\mathrm{ZBS}}(a_u, b_u) := \begin{cases} \dfrac{a_u(1-b_u)}{a_u(1-b_u) + b_u(1-a_u)}, & a_u(1-b_u) + b_u(1-a_u) > 0, \\ 0, & \text{otherwise,} \end{cases}$$
and deterministically $B = 1$ on $(0, 1)$ and $B = 0$ on $(1, 0)$ and $(1, 1)$, maximizing
$$\min\!\Big\{ I(X_1; Y, B \mid X_2, U),\; I(X_2; Y, B \mid X_1, U),\; I(X_1; Y \mid X_2),\; I(X_2; Y \mid X_1) \Big\}$$
in bits. How does $C_{\mathrm{sym}}$ compare to $R_{\mathrm{ZBS}}^*$?

**Answer: Strictly smaller ($C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$, proof).** A genie-free single-letter **symmetric-pair converse** paired with an explicit 4-parameter rational dual certificate proves the certified rational chain
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;\le\; \frac{63914}{100000} = 0.63914 \;<\; 0.64628315 = \frac{64628315}{100000000} \;\le\; R_{\mathrm{ZBS}}^*,$$
separating $C_{\mathrm{sym}}$ strictly below $R_{\mathrm{ZBS}}^*$ by more than **$0.007143$ bits per channel use** (with auxiliary exact-rational enclosures $R_{\mathrm{sym\text{-}pair}}^* \in [0.639082780447,\, 0.639139302037]$ and $R_{\mathrm{ZBS}}^* \in [0.646283152424,\, 0.646283963857]$).

This resolves the long-standing tightness question on the Zhang–Berger–Schalkwijk (1986) / Hekstra–Willems (1989) dependence-balance outer bound ($R_{\mathrm{ZBS}}^* \approx 0.64628315$), which had improved upon Shannon’s (1961) outer bound $\log_2\frac{1+\sqrt{5}}{2} \approx 0.69424$ bits. The exact value of $C_{\mathrm{sym}}$ itself remains open between Schalkwijk’s adaptive achievable rates ($\approx 0.63056$–$0.63072$ bits, surpassing Shannon’s inner bound $\max_p p h(p) \approx 0.61695$ bits) and our new upper bound $0.6391393$ bits.

## Proof architecture

Throughout, all logarithms are base $2$ (bits), with $0\log_2 0 = 0$ and binary entropy $h(p) := -p\log_2 p - (1-p)\log_2(1-p)$. Fix any blocklength-$n$ deterministic adaptive code with messages $M_1, M_2$ uniform on $\{1, \dots, M_1\} \times \{1, \dots, M_2\}$, symmetric rate $R_n := \min(\frac{1}{n}\log_2 M_1, \frac{1}{n}\log_2 M_2)$, and joint error $P_e^{(n)} \le \frac{1}{2}$ (independent private encoder/decoder randomness cannot reduce the minimum joint error over realizations, so deterministic codes cover randomized variants).

**1. Exact Cartesian-product independence and tower identities (Lemmas 4.1–4.2).** For each $t \in \{1, \dots, n\}$, define the past-history variables
$$Z_{1,t} := (X_2^{t-1}, Y^{t-1}), \qquad Z_{2,t} := (X_1^{t-1}, Y^{t-1}), \qquad W_t := (X_1^{t-1}, X_2^{t-1}).$$
*Lemma 4.1:* $M_1 \perp M_2 \mid Z_{1,t}$, $M_1 \perp M_2 \mid Z_{2,t}$, and $M_1 \perp M_2 \mid W_t$. Indeed, by induction on $s = 1, \dots, t-1$, a message pair $(m_1, m_2)$ generates $(X_2^{t-1}, Y^{t-1}) = (x_2^{t-1}, y^{t-1})$ if and only if
$$m_1 \in \mathcal{A}_1 := \{m_1 : \forall s < t,\; f_{1,s}(m_1, y^{s-1})\, x_{2,s} = y_s\}, \qquad m_2 \in \mathcal{A}_2 := \{m_2 : \forall s < t,\; f_{2,s}(m_2, y^{s-1}) = x_{2,s}\}.$$
Crucially, even when $x_{2,s} = 0$ and $y_s = 0$ (making the $m_1$ equation vacuous at step $s$), the fiber remains an exact Cartesian rectangle $\mathcal{A}_1 \times \mathcal{A}_2$; hence uniform $(M_1, M_2)$ restricts to the product law $\mathrm{Unif}(\mathcal{A}_1) \otimes \mathrm{Unif}(\mathcal{A}_2)$. Swapping $1 \leftrightarrow 2$ yields $M_1 \perp M_2 \mid Z_{2,t}$, and because $W_t$ deterministically determines $Y^{t-1}$, its fiber is $\mathcal{B}_1 \times \mathcal{A}_2$, giving $M_1 \perp M_2 \mid W_t$.

Now define the $[0, 1]$-valued conditional input probabilities
$$A_t := \Pr(X_{1,t} = 1 \mid Z_{2,t}), \qquad B_t := \Pr(X_{2,t} = 1 \mid Z_{1,t}).$$
*Lemma 4.2:* Almost surely, $\Pr(X_{1,t} = 1 \mid W_t) = A_t$, $\Pr(X_{2,t} = 1 \mid W_t) = B_t$, $\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}[A_t \mid Z_{1,t}]$, and $\Pr(X_{2,t} = 1 \mid Z_{2,t}) = \mathbb{E}[B_t \mid Z_{2,t}]$. Because $Y^{t-1}$ is $W_t$-measurable, conditioning on $W_t$ is identical to conditioning on $(Z_{2,t}, X_2^{t-1})$. Since $X_{1,t} = f_{1,t}(M_1, Y^{t-1})$ is a function of $(M_1, Z_{2,t})$ and $X_2^{t-1}$ is a function of $(M_2, Z_{2,t})$, Lemma 4.1 implies $X_{1,t} \perp X_2^{t-1} \mid Z_{2,t}$, so $\Pr(X_{1,t} = 1 \mid W_t) = \Pr(X_{1,t} = 1 \mid Z_{2,t}) = A_t$. Since $Z_{1,t}$ is a deterministic function of $W_t$, the tower property then gives $\Pr(X_{1,t} = 1 \mid Z_{1,t}) = \mathbb{E}[\Pr(X_{1,t} = 1 \mid W_t) \mid Z_{1,t}] = \mathbb{E}[A_t \mid Z_{1,t}]$.

**2. Coupled output-entropy and causal input-entropy bounds (Lemma 4.3).** By Fano’s inequality (with $P_e^{(n)} \le \frac{1}{2}$ and $I(M_1; Y^n \mid M_2) \le H(Y^n) \le n$ implying $R_n \le \frac{1 + 1/n}{1 - P_e^{(n)}} \le 4$), setting $\delta_n := \frac{h(P_e^{(n)})}{n} + 4 P_e^{(n)} \to 0$ gives $n(R_n - \delta_n) \le I(M_1; Y^n \mid M_2)$ and $n(R_n - \delta_n) \le I(M_2; Y^n \mid M_1)$. Because $Y^n$ is deterministic given $(M_1, M_2)$, we derive two single-letter bounds governed by the **exact same** variable $B_t$:
- *Output-entropy bound (Lemma 4.3(1)):* By the chain rule and determinism of $(X_{2,t}, X_2^{t-1})$ given $(M_2, Y^{t-1})$,
  $$I(M_1; Y^n \mid M_2) = H(Y^n \mid M_2) = \sum_{t=1}^n H(Y_t \mid M_2, X_{2,t}, Z_{1,t}) = \sum_{t=1}^n H(Y_t \mid X_{2,t}, Z_{1,t}),$$
  where Lemma 4.1 gives $X_{1,t} \perp (M_2, X_{2,t}) \mid Z_{1,t}$. Conditioned on $Z_{1,t}$, $Y_t = 0$ deterministically if $X_{2,t} = 0$, whereas if $X_{2,t} = 1$ (probability $B_t$), $Y_t = X_{1,t} \sim \mathrm{Bern}(\mathbb{E}[A_t \mid Z_{1,t}])$ by Lemma 4.2. Hence $H(Y_t \mid X_{2,t}, Z_{1,t}) = \mathbb{E}[B_t\, h(\mathbb{E}[A_t \mid Z_{1,t}])]$. Since $B_t \ge 0$ is $Z_{1,t}$-measurable and $h$ is concave, conditional Jensen yields
  $$I(M_1; Y^n \mid M_2) = \sum_{t=1}^n \mathbb{E}\Big[B_t\, h\big(\mathbb{E}[A_t \mid Z_{1,t}]\big)\Big] \;\le\; \sum_{t=1}^n \mathbb{E}\Big[B_t\, h\big(\mathbb{E}[A_t \mid B_t]\big)\Big].$$
- *Causal input-entropy bound (Lemma 4.3(2)):* Expanding $H(X_2^n, Y^n \mid M_1)$ two ways gives
  $$I(M_2; Y^n \mid M_1) + H(X_2^n \mid M_1, Y^n) = \sum_{t=1}^n H(X_{2,t}, Y_t \mid M_1, Z_{1,t}) = \sum_{t=1}^n H(X_{2,t} \mid M_1, Z_{1,t}) = \sum_{t=1}^n \mathbb{E}\big[h(B_t)\big],$$
  because $(M_1, Y^{t-1}, X_{2,t})$ fixes $Y_t = X_{1,t} X_{2,t}$ and Lemma 4.1 gives $X_{2,t} \perp M_1 \mid Z_{1,t}$. Dropping $H(X_2^n \mid M_1, Y^n) \ge 0$ yields $I(M_2; Y^n \mid M_1) \le \sum_{t=1}^n \mathbb{E}[h(B_t)]$ (and in fact $H(X_2^n \mid M_1, Y^n) \le H(M_2 \mid M_1, Y^n) \le n\delta_n$, making this nearly exact). Swapping $1 \leftrightarrow 2$ gives the mirror bounds in $A_t$.

**3. Time-sharing, terminal symmetrization, and Lagrange duality (Theorem 2).** Draw independent $T \sim \mathrm{Unif}\{1, \dots, n\}$ and $S \sim \mathrm{Bern}(1/2)$ and define the finite-support symmetric random pair $(A, B) \in [0, 1]^2$ by $(A, B) := (A_T, B_T)$ if $S = 0$ and $(B_T, A_T)$ if $S = 1$. Clearly $(A, B) \in \mathcal{S} := \{(A, B) \text{ finite-support on } [0, 1]^2 : (A, B) \stackrel{d}{=} (B, A)\}$. Averaging Lemma 4.3 over both directions and $t$, and applying conditional Jensen once more to drop $(T, S)$ from $\mathbb{E}[A \mid B, T, S]$, yields $R_n - \delta_n \le \min\{\mathbb{E}[h(B)],\, \mathbb{E}[B\, h(\mathbb{E}[A \mid B])]\}$. Letting $n \to \infty$ proves
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;:=\; \sup_{(A, B) \in \mathcal{S}} \min\Big\{\, \mathbb{E}\big[h(B)\big],\; \mathbb{E}\Big[B\, h\big(\mathbb{E}[A \mid B]\big)\Big] \,\Big\}.$$
For any scalar $\lambda \in [0, 1]$ and any bounded multiplier $c : [0, 1] \to \mathbb{R}$, use $\min(x, y) \le \lambda x + (1-\lambda) y$, add the zero-mean tower identity $\mathbb{E}[c(B)(A - \mathbb{E}[A \mid B])] = 0$, upper-bound $(1-\lambda)B h(\hat{a}) - c(B)\hat{a}$ by its pointwise supremum $E_\lambda(B, c(B)) := \sup_{\hat{a} \in [0, 1]}((1-\lambda)B h(\hat{a}) - c(B)\hat{a})$, and symmetrize using $(A, B) \stackrel{d}{=} (B, A)$:
$$C_{\mathrm{sym}} \;\le\; R_{\mathrm{sym\text{-}pair}}^* \;\le\; \sup_{(a, b) \in [0, 1]^2} S_{\lambda, c}(a, b), \qquad S_{\lambda, c}(a, b) := \frac{\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a)}{2},$$
where $\Phi_{\lambda, c}(a, b) := \lambda h(b) + c(b)\, a + E_\lambda(b, c(b))$. Explicitly, $E_\lambda(0, c) = \max(0, -c)$, while for $w = (1-\lambda)b > 0$, setting $\frac{d}{d\hat{a}}(w h(\hat{a}) - c\hat{a}) = w\log_2\frac{1-\hat{a}}{\hat{a}} - c = 0$ gives the unique maximizer $\hat{a}^* = (1 + 2^{c/w})^{-1}$ and closed form
$$E_\lambda(b, c) \;=\; w \log_2\!\big(1 + 2^{-c/w}\big) \;=\; -c + w\log_2\!\big(1 + 2^{c/w}\big).$$

**4. Explicit 4-parameter rational dual certificate & near-tightness (Theorems 3–4).** Fix exact rational parameters
$$\lambda_0 = \frac{103}{1250}, \qquad c(u) = c_0 + c_1 u + c_2 u^2 = -\frac{279}{5000} - \frac{18389}{10000}\, u + \frac{503}{400}\, u^2 \qquad \left(c_2 = \frac{503}{400} > 0\right).$$
By symmetry of $S_{\lambda_0, c}$, it suffices to prove $S_{\lambda_0, c}(a, b) \le \frac{63914}{100000}$ on the triangle $T := \{0 \le a \le b \le 1\}$. On any dyadic box $[a_L, a_U] \times [b_L, b_U]$ with midpoint $(a_M, b_M)$ and half-widths $(h_a, h_b)$, exact algebraic splitting $c(b)a = c(b)a_M + c(b_M)a - c(b_M)a_M + (c(b) - c(b_M))(a - a_M)$ (and symmetrically for $c(a)b$) isolates the bilinear remainder $|(c(b)-c(b_M))(a-a_M)| + |(c(a)-c(a_M))(b-b_M)| \le \Delta c_b h_a + \Delta c_a h_b$ into two 1D brackets. Writing $b(t) = (1-t)b_L + t b_U$ ($t \in [0, 1]$) and $c_{\mathrm{lin}}(t) := (1-t)c(b_L) + t c(b_U)$, convexity of $c$ ($c_2 > 0$) gives $c(b(t)) = c_{\mathrm{lin}}(t) - \varepsilon(t)$ with $0 \le \varepsilon(t) = c_2 t(1-t)(b_U - b_L)^2 \le \delta_q := \frac{c_2}{4}(b_U - b_L)^2$. Because $\varepsilon(t) \ge 0$ and $\hat{a} - a_M \le 1 - a_M$ for every $\hat{a} \in [0, 1]$,
$$E_{\lambda_0}(b, c(b)) + c(b)a_M = \sup_{\hat{a} \in [0, 1]}\!\Big((1-\lambda_0)b\, h(\hat{a}) + c_{\mathrm{lin}}(t)(a_M - \hat{a}) + \varepsilon(t)(\hat{a} - a_M)\Big) \le E_{\lambda_0}\big(b, c_{\mathrm{lin}}(t)\big) + c_{\mathrm{lin}}(t)a_M + \delta_q(1 - a_M).$$
Bounding $\lambda_0 h(b)$ above on $[b_L, b_U]$ by a rational tangent line (on interior boxes, by concavity of $h$) or monotonicity constant (when $b_L = 0$ or $b_U = 1$) turns the 1D upper envelope $\Psi(t)$ into a **convex** function of $t \in [0, 1]$ (since $E_{\lambda_0}(b(t), c_{\mathrm{lin}}(t))$ is a pointwise supremum of affine functions of $t$), whose maximum is attained at the endpoints $t \in \{0, 1\}$. An exhaustive dyadic cover of $T$ (755 leaf boxes with exact $T$-area $1/2$ in exact rational Python; kernel-checked dyadic tree in Lean) certifies $S_{\lambda_0, c}(a, b) \le 0.639139302037 < \frac{63914}{100000}$.

*Near-tightness (Theorem 4):* An explicit 3-level rational symmetric pair on $\{u_0, u_1, u_2\} = \{\frac{14651630}{10^9}, \frac{689093567}{10^9}, \frac{975203192}{10^9}\}$ putting mass $0.6561$ on $(u_1, u_1)$ and mass $0.3439$ on the smoothed L-shape atoms $(u_0, u_2), (u_2, u_0), (u_2, u_2)$ witnesses $R_{\mathrm{sym\text{-}pair}}^* \ge 0.639082780447 > 0.6390827$ (within $5.7 \times 10^{-5}$ bits of the 4-parameter dual bound). Intuitively, $\mathbb{E}[h(B)] \ge R$ prevents boundary collapse to $\{0, 1\}^2$ (where $h(0) = h(1) = 0$), pulling the L-shape atoms strictly inward; indeed, Theorem 3 implies that any $(A, B) \in \mathcal{S}$ attaining $\mathbb{E}[B h(\mathbb{E}[A \mid B])] \ge 0.64628315$ must violate input entropy with $\mathbb{E}[h(B)] \le 0.5596 < 0.6463$.

**5. Explicit ZBS lower bound & strict separation (Theorem 1).** The 3-point rational configuration $U^* \in \{0, 1, 2\}$ with
$$\big(p(0), a_0, b_0\big) = \left(\tfrac{67126714}{10^8},\, \tfrac{71026371}{10^8},\, \tfrac{71026371}{10^8}\right),\quad \big(p(1), a_1, b_1\big) = \left(\tfrac{16436643}{10^8},\, \tfrac{39817867}{10^8},\, \tfrac{96850754}{10^8}\right),\quad \big(p(2), a_2, b_2\big) = \big(p(1), b_1, a_1\big)$$
achieves $I(X_i; Y, B \mid X_j, U^*) \ge 0.646283152424$ and $I(X_i; Y \mid X_j) \ge 0.646283154201$ for both $i \neq j$, proving $R_{\mathrm{ZBS}}^* > \frac{64628315}{10^8}$. (Complementary exact-rational Python verification using pointwise optimality of $p_0^{\mathrm{ZBS}}$ and perspective concavity over 548 dyadic boxes further certifies $R_{\mathrm{ZBS}}^* \le 0.646283963857 < 0.646284$.) Combining Theorems 1–3 yields $C_{\mathrm{sym}} \le 0.63914 < 0.64628315 \le R_{\mathrm{ZBS}}^*$, hence $R_{\mathrm{ZBS}}^* - C_{\mathrm{sym}} > 0.007143$ bits.

## Lean 4 formalization

Formalized in 4,900 lines of Lean `4.36.0` (standard axioms `[propext, Classical.choice, Quot.sound]` only, double `leanchecker` replay passed, independent scope review `ACCEPT`, zero `native_decide` or escape hatches). Every operational definition (`BMCCode`, causal `yPrefix`, `codeDist`, `errorProb`, `symRate`, `C_sym`) and ZBS definition (`ZBSConfig`, `zbsP0`, `zbsBProb`, `zbsJoint`, `zbsObj`, `R_ZBS_star`) uses base-2 bits (`log2`, `negMulLog2`, `h`) and matches the specification verbatim; all rational transcendental and dyadic-tree certificate checks (`ln2_lo_check`, `ln2_hi_check`, eight `zbsWitness` checks, `hTree_ok`, `eTree_ok`, `tree_ok`) are discharged by pure kernel definitional equality (`rfl`). Key theorems:
```lean
theorem C_sym_le_R_sym_pair_star : C_sym ≤ R_sym_pair_star

theorem R_sym_pair_star_le_dual (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ → ℝ) (M : ℝ)
    (hM : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, S_sym lam c a b ≤ M) :
    R_sym_pair_star ≤ M

theorem R_ZBS_star_gt : (64628315 : ℝ) / 100000000 < R_ZBS_star

theorem C_sym_le_bound : C_sym ≤ (63914 : ℝ) / 100000

theorem fe202_main :
    C_sym ≤ (63914 : ℝ) / 100000 ∧
    (63914 : ℝ) / 100000 < (64628315 : ℝ) / 100000000 ∧
    (64628315 : ℝ) / 100000000 ≤ R_ZBS_star ∧
    C_sym < R_ZBS_star
```

[Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md) · Human review pending
