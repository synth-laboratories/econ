# FE202 · Technical summary

**Problem.** Compare the operational symmetric capacity $C_{\mathrm{sym}}$ of Blackwell’s binary multiplying channel (BMC: deterministic memoryless two-way channel with binary inputs $X_1, X_2 \in \{0, 1\}$, shared output $Y_1 = Y_2 = Y = X_1 X_2$, independent equiprobable messages, causal adaptive encoders $X_{i,t} = f_{i,t}(M_i, Y^{t-1})$, fixed blocklength $n$, vanishing joint error $P_e^{(n)} \to 0$, equal rates in bits) to the exact Zhang–Berger–Schalkwijk (1986) / Hekstra–Willems (1989) dependence-balance supremum
$$R_{\mathrm{ZBS}}^* := \sup_{\mathcal{P}_{\mathrm{ZBS}}} \min\!\Big\{ I(X_1; Y, B \mid X_2, U),\; I(X_2; Y, B \mid X_1, U),\; I(X_1; Y \mid X_2),\; I(X_2; Y \mid X_1) \Big\},$$
taken over finite $U$, conditionally independent $\mathrm{Bern}(a_u) \otimes \mathrm{Bern}(b_u)$ inputs given $U = u$, and auxiliary bit $B \in \{0, 1\}$ with $\Pr(B = 0 \mid 0, 0, u) = \frac{a_u(1-b_u)}{a_u(1-b_u)+b_u(1-a_u)}$ ($0$ for $0/0$) and deterministic $B = 1$ on $(0, 1)$, $B = 0$ on $(1, 0)$ and $(1, 1)$.

## Exact theorem

We prove **strict inequality**, $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$, by a certified margin exceeding **$0.007143$ bits per channel use**. Unconditionally formalized in Lean 4 (`FE202.fe202_main`):
$$C_{\mathrm{sym}} \;\le\; \frac{63914}{100000} \;<\; \frac{64628315}{100000000} \;\le\; R_{\mathrm{ZBS}}^* \qquad\text{and}\qquad C_{\mathrm{sym}} \;<\; R_{\mathrm{ZBS}}^*.$$
Auxiliary pure-rational Python verification (`verify.py`, using `fractions.Fraction` with zero floating-point operations) further encloses both single-letter benchmarks:
$$R_{\mathrm{sym\text{-}pair}}^* \in \big[0.639082780447,\; 0.639139302037\big], \qquad R_{\mathrm{ZBS}}^* \in \big[0.646283152424,\; 0.646283963857\big].$$

## Proof architecture

1. **Genie-free symmetric-pair converse (`C_sym_le_R_sym_pair_star`).** For any blocklength-$n$ adaptive code and past histories $Z_{1,t} = (X_2^{t-1}, Y^{t-1})$, $Z_{2,t} = (X_1^{t-1}, Y^{t-1})$, $W_t = (X_1^{t-1}, X_2^{t-1})$, induction on $s < t$ shows that every fiber of $Z_{1,t}$, $Z_{2,t}$, or $W_t$ is an exact Cartesian rectangle in $\{1,\dots,M_1\} \times \{1,\dots,M_2\}$, giving exact conditional independence $M_1 \perp M_2 \mid Z_{1,t}, Z_{2,t}, W_t$ (Lemma 4.1). Defining $A_t := \Pr(X_{1,t} = 1 \mid Z_{2,t})$ and $B_t := \Pr(X_{2,t} = 1 \mid Z_{1,t})$ yields $\Pr(X_{1,t}=1 \mid W_t) = A_t$ and the tower identity $\Pr(X_{1,t}=1 \mid Z_{1,t}) = \mathbb{E}[A_t \mid Z_{1,t}]$ (Lemma 4.2). Using Fano’s inequality and the chain rule, both directional mutual informations are bounded via the **same** $B_t$ (Lemma 4.3):
   $$I(M_1; Y^n \mid M_2) \le \sum_{t=1}^n \mathbb{E}\big[B_t\, h(\mathbb{E}[A_t \mid B_t])\big], \qquad I(M_2; Y^n \mid M_1) \le \sum_{t=1}^n \mathbb{E}\big[h(B_t)\big],$$
   together with their $1 \leftrightarrow 2$ mirrors. Time-sharing over $T \sim \mathrm{Unif}\{1,\dots,n\}$, terminal symmetrization via $S \sim \mathrm{Bern}(1/2)$, and conditional Jensen yield $C_{\mathrm{sym}} \le R_{\mathrm{sym\text{-}pair}}^* := \sup_{(A, B) \in \mathcal{S}} \min\{\mathbb{E}[h(B)],\, \mathbb{E}[B\, h(\mathbb{E}[A \mid B])]\}$, where $\mathcal{S}$ denotes finite-support symmetric pairs $(A, B) \stackrel{d}{=} (B, A)$ on $[0, 1]^2$.
2. **Lagrange duality and 4-parameter rational certificate (`R_sym_pair_star_le_dual`, `theorem_3_dual_bound`, `C_sym_le_bound`).** For any $\lambda \in [0, 1]$ and bounded $c : [0, 1] \to \mathbb{R}$, combining the two constraints with weights $(\lambda, 1-\lambda)$, adding $\mathbb{E}[c(B)(A - \mathbb{E}[A \mid B])] = 0$, taking $E_\lambda(b, c) := \sup_{\hat{a} \in [0, 1]}((1-\lambda)b h(\hat{a}) - c\hat{a})$, and symmetrizing gives $R_{\mathrm{sym\text{-}pair}}^* \le \sup_{[0,1]^2} S_{\lambda, c}(a, b)$ with $S_{\lambda, c}(a, b) = \frac{1}{2}(\Phi_{\lambda, c}(a, b) + \Phi_{\lambda, c}(b, a))$ and $\Phi_{\lambda, c}(a, b) = \lambda h(b) + c(b)a + E_\lambda(b, c(b))$. Fixing $\lambda_0 = \frac{103}{1250}$ and $c(u) = -\frac{279}{5000} - \frac{18389}{10000}u + \frac{503}{400}u^2$ ($c_2 > 0$), exact algebraic splitting and quadratic convexity reduce every dyadic box in $\{0 \le a \le b \le 1\}$ to endpoint checks of convex 1D envelopes, certifying $S_{\lambda_0, c}(a, b) \le \frac{63914}{100000}$ over an exhaustive dyadic cover.
3. **Explicit 3-point rational ZBS witness (`R_ZBS_star_gt`).** Evaluating all four conditional mutual informations at the explicit symmetric 3-point rational distribution $U^* \in \{0, 1, 2\}$ (atom $(0.71026371, 0.71026371)$ of weight $0.67126714$ and mirror pair $(0.39817867, 0.96850754)$ of weight $0.16436643$ each) certifies $R_{\mathrm{ZBS}}^* > \frac{64628315}{10^8}$.

## Lean 4.36.0 verification

- **Artifact:** [Solution.lean](lean/Solution.lean) (`4,900` lines), Lean `4.36.0`.
- **Headline theorem:** `FE202.fe202_main` (unconditional, zero extra hypotheses).
- **Kernel replay:** Passed two independent compilations and `leanchecker` replays (`replay_passed: true`; source SHA-256 `adf29c1655113626aff482f9ba9b054ba265d109134bd1301a99797d54f6a11e`, `.olean` SHA-256 `0fbd89bb4db687b286d0da2cbaee55a4865b003e35ee3b5e6be60b656f29dd81`).
- **Axioms & hygiene:** Only `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, or `set_option`. All rational transcendental and dyadic-tree checks are discharged by pure kernel `rfl`.
- **Independent review status:** Adversarial Math+Python review `verified` / `complete` / `high`; independent Lean fidelity & scope review `ACCEPT` with zero issues ([scope review](review/scope.md)). **Human technical review pending.**

## Open gap

While FE-202 completely resolves $C_{\mathrm{sym}} < R_{\mathrm{ZBS}}^*$ and tightens the best upper bound on $C_{\mathrm{sym}}$ from $0.646283$ down to $0.6391393$ bits (with $R_{\mathrm{sym\text{-}pair}}^*$ pinned within $5.7 \times 10^{-5}$ bits), the exact numerical value of $C_{\mathrm{sym}}$ remains open in $[0.63072,\, 0.6391393]$, as $R_{\mathrm{sym\text{-}pair}}^*$ relaxes multi-step temporal coupling between $(A_t, B_t)$ and $(A_{t+1}, B_{t+1})$.

See [one-pager.md](one-pager.md) · [exercise.md](exercise.md) · [Lean formalization](lean/Solution.lean) · [Review decision](review/decision.md) · [Scope review](review/scope.md) · [Prior work](review/prior.md)
