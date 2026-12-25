# FE-326 · Complete Classification of Zero Value of Commitment in General Non-Normal Evidence Games

## 1. Problem Statement

We study the exact necessary and sufficient combinatorial and order-theoretic conditions on a finite verifiable-disclosure (evidence) structure $(\Theta, E, M)$ for commitment to have zero value in single-sender, single-receiver evidence games, matching specs/326.md:

- **Environment.** Let $\Theta$ be a finite nonempty type space equipped with a full-support prior $\mu \in \Delta^\circ(\Theta) := \{\mu \in \Delta(\Theta) : \mu(\theta) > 0 \;\forall \theta \in \Theta\}$. Let $E$ be a finite set of verifiable messages, and let $M : \Theta \rightrightarrows E$ be a correspondence with nonempty values $M(\theta) \subseteq E$ for every $\theta \in \Theta$. For each $m \in E$, denote its feasible type support by $M^{-1}(m) := \{\theta \in \Theta : m \in M(\theta)\}$. Any message $m \in E$ with $M^{-1}(m) = \emptyset$ cannot be sent by any type under commitment or in any Perfect Bayesian Equilibrium; without loss of generality, we replace $E$ by the effective message set $E_{\mathrm{eff}} := \bigcup_{\theta \in \Theta} M(\theta) = \{m \in E : M^{-1}(m) \neq \emptyset\}$ (keeping $E = E_{\mathrm{eff}}$ below). Let $G_M = (\Theta, E, \mathcal{I}_M)$ be the bipartite incidence graph with edge set $\mathcal{I}_M := \{(\theta, m) \in \Theta \times E : m \in M(\theta)\}$.

- **Actions and preferences.** Let $A$ be a finite or compact convex set of receiver actions, and let $u_S, u_R : \Theta \times A \to \mathbb{R}$ be continuous utility functions (extended linearly to $\Delta(A)$, the set of Borel probability measures on $A$).

- **Commitment value $V_{\mathrm{commit}}$.** Under commitment, the receiver chooses a decision rule $g : E \to \Delta(A)$ before observing the message, and each type $\theta \in \Theta$ selects a message $\sigma(\theta) \in \arg\max_{m \in M(\theta)} \mathbb{E}_{a \sim g(m)}[u_S(\theta, a)]$ (equivalently, $\sigma : \Theta \to \Delta(E)$ supported on best-response messages in $M(\theta)$). Define
  $$V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) := \sup_{(g, \sigma) \in \mathcal{C}} \sum_{\theta \in \Theta} \mu(\theta) \sum_{m \in M(\theta)} \sigma(m \mid \theta) \, \mathbb{E}_{a \sim g(m)}\bigl[u_R(\theta, a)\bigr],$$
  where $\mathcal{C}$ is the set of pairs $(g, \sigma)$ such that $\sigma$ is a sender best response to $g$.

- **No-commitment PBE value $V_{\mathrm{PBE}}$.** A Perfect Bayesian Equilibrium $(\sigma, g, \beta)$ consists of a sender strategy $\sigma : \Theta \to \Delta(E)$ with $\mathrm{supp}(\sigma(\cdot \mid \theta)) \subseteq M(\theta)$ for all $\theta \in \Theta$, a receiver strategy $g : E \to \Delta(A)$, and a belief system $\beta : E \to \Delta(\Theta)$ with $\mathrm{supp}(\beta(\cdot \mid m)) \subseteq M^{-1}(m)$ for every $m \in E$, such that:
  1. *(Bayes' rule on-path)* whenever $p_\sigma(m) := \sum_{\theta \in \Theta} \mu(\theta)\sigma(m \mid \theta) > 0$, $\beta(\theta \mid m) = \frac{\mu(\theta)\sigma(m \mid \theta)}{p_\sigma(m)}$ for all $\theta \in \Theta$;
  2. *(Receiver sequential rationality)* for every $m \in E$, $g(m) \in \arg\max_{\nu \in \Delta(A)} \sum_{\theta \in \Theta} \beta(\theta \mid m) \mathbb{E}_{a \sim \nu}[u_R(\theta, a)]$;
  3. *(Sender sequential rationality)* for every $\theta \in \Theta$, $\mathrm{supp}(\sigma(\cdot \mid \theta)) \subseteq \arg\max_{m \in M(\theta)} \mathbb{E}_{a \sim g(m)}[u_S(\theta, a)]$.

  Define $V_{\mathrm{PBE}}(\Theta, \mu, M, u_S, u_R)$ as the supremum of the receiver's expected payoff over all PBEs $(\sigma, g, \beta)$. Clearly $V_{\mathrm{PBE}} \le V_{\mathrm{commit}}$ always.

- **Normality and combinatorial conditions.** Recall that $(\Theta, E, M)$ is *normal* if for every $\theta \in \Theta$ there exists $m^*_\theta \in M(\theta)$ such that $m^*_\theta \in M(\theta') \implies M(\theta) \subseteq M(\theta')$, equivalently $M^{-1}(m^*_\theta) = \bigcap_{m \in M(\theta)} M^{-1}(m)$. We define two strictly stronger, purely graph-theoretic conditions on the connected components $\{C = (\Theta_C, E_C)\}$ of the bipartite incidence graph $G_M$:
  - **$\mathsf{(C_{\mathrm{SI}})}$ (Component-Wise Full Verifiability or Single Message):** Every connected component $C = (\Theta_C, E_C)$ of $G_M$ satisfies either $|E_C| = 1$, or for every $\theta \in \Theta_C$ there exists a singleton-support (fully revealing) message $m_\theta \in M(\theta)$ with $M^{-1}(m_\theta) = \{\theta\}$.
  - **$\mathsf{(C_{\mathrm{all}})}$ (Component-Wise Triviality):** Every connected component $C = (\Theta_C, E_C)$ of $G_M$ satisfies either $|\Theta_C| = 1$ or $|E_C| = 1$.

  These satisfy the strict inclusion chain
  $$\mathsf{(C_{\mathrm{all}})} \;\subsetneq\; \mathsf{(C_{\mathrm{SI}})} \;\subsetneq\; \mathrm{Normal} \;\subsetneq\; \mathsf{(U)} := \{\text{all finite } (\Theta, E, M)\},$$
  with exact non-isomorphic deduplicated counts $(2, 3, 4, 4)$ for $|\Theta| = 2$ and $(3, 10, 22, 34)$ for $|\Theta| = 3$.

---

## 2. Verdict

**Verdict: `proof` (Complete Three-Regime Characterization Theorem resolving `FE-326`).**

We completely resolve `FE-326` by establishing an **exact three-regime trichotomy** governing $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ across the full preference hierarchy of single-sender, single-receiver verifiable-disclosure games. Contrary to the informal expectation—extrapolated from Hart–Kremer–Perry (2017) and multi-agent Ben-Porath–Dekel–Lipman (2019)—that some intermediate lattice- or order-theoretic relaxation of normality should characterize zero value of commitment in single-sender games, **normality is neither necessary in Regime I nor sufficient in Regimes II and III**:

1. **Regime I (Unconditional Equivalence — $\mathsf{(U)}$):** Whenever sender preferences are affine-equivalent along a single scalar index $\phi : A \to \mathbb{R}$ with *arbitrary bidirectional* state-dependent signs $u_S(\theta, a) = s(\theta)\phi(a) + c(\theta)$ ($s(\theta) \in \mathbb{R}$, allowing $s(\theta) > 0, < 0, = 0$) and receiver utilities are common-section concave in $\phi$ (class $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$, which includes **every** binary-action game $|A| = 2$ with completely arbitrary $(u_S, u_R)$ and all 1D concave-receiver models of Glazer–Rubinstein 2004, 2006; Sher 2011; and Hart–Kremer–Perry 2017), **$V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ holds for EVERY finite evidence structure $(\Theta, E, M)$, normal or non-normal.** Normality is completely unnecessary once mixed sender strategies are allowed.
2. **Regime II (State-Independent / Common-Ordinal Beyond 1D Concavity — Exact Condition $\mathsf{(C_{\mathrm{SI}})}$):** Relaxing **any single one** of the three pillars of Regime I while preserving a common ordinal sender ranking over deterministic actions—specifically:
   - multidimensional compact convex $A \subseteq \mathbb{R}^d$ ($d \ge 2$) with state-independent linear $u_S(a) = c \cdot a$ and strictly concave quadratic $u_R(\theta, a) = -\|a - v(\theta)\|^2$ ($\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$);
   - multi-project binary approval $A = \{0, 1, 2\}$ with $u_S = (0, 1, 1)$ and $u_R(\theta, 0) = 0$ ($\mathcal{U}_{\mathrm{multi\text{-}proj}}$);
   - 1D $A = [0, 1]$ with linear $u_S(a) = a$ and strictly monotone (strictly quasiconcave, non-concave) $u_R(\theta, a)$ ($\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$);
   - 1D $A = [0, 1]$ with strictly increasing concave state-dependent $u_S(\theta, a)$ (heterogeneous risk aversion) and concave $u_R(\theta, a)$ ($\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$); or
   - general finite $|A| \ge 3$ with state-independent $u_S(a)$ and arbitrary $u_R(\theta, a)$ ($\mathcal{U}_{\mathrm{SI}}$)—
   immediately collapses the exact necessary and sufficient condition to **$\mathsf{(C_{\mathrm{SI}})}$**! Even the 2-type normal Dye structure $M(\theta_1) = \{e_1, e_0\}, M(\theta_2) = \{e_0\}$ and 2-message cheap talk $M(\theta_1) = M(\theta_2) = \{e_1, e_2\}$ fail $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ in all five classes.
3. **Regime III (General State-Dependent / Single-Peaked Preferences — Exact Condition $\mathsf{(C_{\mathrm{all}})}$):** For general continuous $(u_S, u_R)$ with $|A| \ge 3$ ($\mathcal{U}_{\mathrm{all}}$) or 1D quadratic-bias preferences $u_R(\theta, a) = -(a - v(\theta))^2$, $u_S(\theta, a) = -(a - b(\theta))^2$ on $A = [0, 1]$ ($\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$), the exact necessary and sufficient condition collapses further to **$\mathsf{(C_{\mathrm{all}})}$**: every connected component has $|\Theta_C| = 1$ or $|E_C| = 1$. Even 2-type normal full disclosure $M(\theta_1) = \{e_1, e_0\}, M(\theta_2) = \{e_2, e_0\}$ fails $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.
4. **Prior-Quantifier Invariance:** In both Regimes II and III, every necessity construction works for **every** full-support prior $\mu \in \Delta^\circ(\Theta)$; consequently, quantifying over $\forall \mu \in \Delta^\circ(\Theta)$ and quantifying over $\exists \mu \in \Delta^\circ(\Theta)$ yield the exact same combinatorial conditions $\mathsf{(C_{\mathrm{SI}})}$ and $\mathsf{(C_{\mathrm{all}})}$.
5. **Role of Sender Mixing and Pure-Strategy PBE (Proposition 4):** Finally, we clarify the genuine role of normality and graph structure in Regime I: even on a 4-type **normal** evidence structure containing a grand no-evidence message ($\mathcal{F} = \{\{0\}, \{0,1\}, \{0,2\}, \{0,1,2,3\}\}$), pure-strategy sender PBEs strictly underperform commitment ($V_{\mathrm{pure\text{-}PBE}} = 0 < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$), whereas **laminar** evidence structures always admit a constructive pure-strategy PBE achieving $V_{\mathrm{commit}}$ in binary acceptance.

All theorems, structural obstructions, exact rational PBE witnesses on non-normal structures, and strict separation gadgets are verified with exact rational arithmetic (`fractions.Fraction`) across 2,152 test cases in verify.py (exit code 0).

---

## 3. Main Theorems

### Summary of the Three-Regime Trichotomy

| Regime | Preference Class $\mathcal{U}$ | Exact N&S Condition on $(\Theta, E, M)$ | Quantifier Invariance ($\forall\mu \iff \exists\mu$) | Status of Normality |
| :--- | :--- | :--- | :---: | :--- |
| **I** | $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ (incl. all $|A|=2$ with arbitrary $u_S, u_R$; 1D concave $u_R$ with bidirectional $u_S(\theta, a) = s(\theta)a + c(\theta)$) | **$\mathsf{(U)}$** (all finite $(\Theta, E, M)$) | Yes (trivial) | Not necessary |
| **II** | $\mathcal{U}_{\mathrm{SI}}$, $\mathcal{U}_{\mathrm{multi\text{-}proj}}$, $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$, $\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$, $\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$ | **$\mathsf{(C_{\mathrm{SI}})}$** ($\forall C$: $|E_C| = 1$ or every $\theta \in \Theta_C$ has a singleton message) | Yes | Not sufficient |
| **III** | $\mathcal{U}_{\mathrm{all}}$ ($|A| \ge 3$), $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ ($A = [0,1]$) | **$\mathsf{(C_{\mathrm{all}})}$** ($\forall C$: $|\Theta_C| = 1$ or $|E_C| = 1$) | Yes | Not sufficient |

---

### Theorem 1 (Regime I: Unconditional Zero Value of Commitment Beyond Normality and State-Independence)

Define $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ as the class of finite or compact convex action spaces $A$ and continuous utilities $u_S, u_R : \Theta \times A \to \mathbb{R}$ for which there exist a continuous scalar index $\phi : A \to \mathbb{R}$ with convex image hull $I := [\underline{\phi}, \overline{\phi}] = \mathrm{conv}(\phi(A))$, constants $s(\theta), c(\theta) \in \mathbb{R}$, continuous concave functions $h_\theta : I \to \mathbb{R}$, and a measurable section $\gamma : I \to \Delta(A)$ such that:
1. *(Affine-equivalent, possibly bidirectional state-dependent sender)* $u_S(\theta, a) = s(\theta)\phi(a) + c(\theta)$ for all $\theta \in \Theta$ and $a \in A$;
2. *(Common-section representation)* $\mathbb{E}_{a \sim \gamma(x)}[\phi(a)] = x$ and $\mathbb{E}_{a \sim \gamma(x)}[u_R(\theta, a)] = h_\theta(x)$ for all $x \in I$ and $\theta \in \Theta$;
3. *(Concave upper bound)* $u_R(\theta, a) \le h_\theta(\phi(a))$ for all $\theta \in \Theta$ and $a \in A$.

*Then for **every** finite evidence structure $(\Theta, E, M)$ (normal or non-normal), **every** full-support prior $\mu \in \Delta^\circ(\Theta)$, and **every** $(A, u_S, u_R) \in \mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$, there exists a Perfect Bayesian Equilibrium $(\sigma, g, \beta)$ achieving $V_{\mathrm{commit}}$; in particular,*
$$V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) = V_{\mathrm{PBE}}(\Theta, \mu, M, u_S, u_R).$$

**Corollary 1.1 (Universal Equivalence for All Binary-Action Games and Bidirectional 1D Concave Games).**
1. *For every binary action space $|A| = 2$, every finite $(\Theta, E, M)$, every $\mu \in \Delta^\circ(\Theta)$, and **every** pair of (possibly state-dependent) utilities $u_S, u_R : \Theta \times A \to \mathbb{R}$, $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.*
2. *For every compact interval $A = [\underline{a}, \overline{a}] \subseteq \mathbb{R}$, every finite $(\Theta, E, M)$, every $\mu \in \Delta^\circ(\Theta)$, every linear state-dependent sender utility $u_S(\theta, a) = s(\theta)a + c(\theta)$ ($s(\theta) \in \mathbb{R}$), and every family of continuous concave receiver utilities $u_R(\theta, \cdot)$, $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.*
3. *For every finite action space $A = \{a_0, \dots, a_K\}$ with strictly increasing index values $\phi(a_0) < \dots < \phi(a_K)$, sender utility $u_S(\theta, a) = s(\theta)\phi(a) + c(\theta)$, and receiver utilities $u_R(\theta, a_k)$ concave in $\phi(a_k)$ (non-increasing discrete slopes in $k$ for each $\theta$), $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ for every $(\Theta, E, M)$.*

---

### Theorem 2 (Regime II: Exact Characterization $\mathsf{(C_{\mathrm{SI}})}$ for State-Independent and Common-Ordinal Classes Beyond 1D Concavity)

Consider the following five preference classes:
1. **$\mathcal{U}_{\mathrm{SI}}$:** Finite $|A| \ge 3$, arbitrary state-independent $u_S : A \to \mathbb{R}$, arbitrary $u_R : \Theta \times A \to \mathbb{R}$.
2. **$\mathcal{U}_{\mathrm{multi\text{-}proj}}$:** Multi-project binary approval $A = \{0, 1, 2\}$, $u_S(0) = 0$, $u_S(1) = u_S(2) = 1$, $u_R(\theta, 0) = 0$, arbitrary $u_R(\theta, 1), u_R(\theta, 2) \in \mathbb{R}$.
3. **$\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$:** Compact convex $A \subseteq \mathbb{R}^d$ ($d \ge 2$), state-independent linear $u_S(a) = c \cdot a$ ($c \neq 0$), strictly concave quadratic $u_R(\theta, a) = -\|a - v(\theta)\|_2^2$.
4. **$\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$:** Compact interval $A = [0, 1]$, state-independent linear $u_S(a) = a$, continuous strictly monotone (hence strictly quasiconcave) $u_R(\theta, \cdot) : [0, 1] \to \mathbb{R}$.
5. **$\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$:** Compact interval $A = [0, 1]$, state-dependent continuous strictly increasing concave $u_S(\theta, \cdot) : [0, 1] \to \mathbb{R}$, continuous concave $u_R(\theta, \cdot) : [0, 1] \to \mathbb{R}$.

*For any choice of $\mathcal{U}$ from (1)–(5) and any finite evidence structure $(\Theta, E, M)$, the following are equivalent:*
- **(i)** *$V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) = V_{\mathrm{PBE}}(\Theta, \mu, M, u_S, u_R)$ for all $\mu \in \Delta^\circ(\Theta)$ and all $(u_S, u_R) \in \mathcal{U}$.*
- **(ii)** *There exists $\mu \in \Delta^\circ(\Theta)$ such that $V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) = V_{\mathrm{PBE}}(\Theta, \mu, M, u_S, u_R)$ for all $(u_S, u_R) \in \mathcal{U}$.*
- **(iii)** *$(\Theta, E, M)$ satisfies **$\mathsf{(C_{\mathrm{SI}})}$**: every connected component $C = (\Theta_C, E_C)$ of $G_M$ satisfies either $|E_C| = 1$, or for every $\theta \in \Theta_C$ there exists $m_\theta \in M(\theta)$ with $M^{-1}(m_\theta) = \{\theta\}$.*

*(Remark on best-response-only action sets: Even if one further restricts $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$ to $A = \mathrm{conv}\{v(\theta) : \theta \in \Theta\}$ so that every action $a \in A$ is a receiver best response to some belief in $\Delta(\Theta)$, commitment still strictly beats PBE on normal structures as small as the 3-type normal Dye structure $\mathcal{F} = \{\{0\}, \{1\}, \{0, 1, 2\}\}$; see Section 4.4.)*

---

### Theorem 3 (Regime III: Exact Characterization $\mathsf{(C_{\mathrm{all}})}$ for General State-Dependent and Quadratic-Bias Classes)

Consider either of the following two preference classes:
1. **$\mathcal{U}_{\mathrm{all}}$:** Finite $|A| \ge 3$ (or compact convex $A$ with $|A| \ge 3$), arbitrary continuous $u_S, u_R : \Theta \times A \to \mathbb{R}$.
2. **$\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$:** Compact interval $A = [0, 1]$, quadratic receiver loss $u_R(\theta, a) = -(a - v(\theta))^2$ and quadratic ideal-point sender loss $u_S(\theta, a) = -(a - b(\theta))^2$ ($v(\theta), b(\theta) \in [0, 1]$).

*For either choice of $\mathcal{U}$ and any finite evidence structure $(\Theta, E, M)$, the following are equivalent:*
- **(i)** *$V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) = V_{\mathrm{PBE}}(\Theta, \mu, M, u_S, u_R)$ for all $\mu \in \Delta^\circ(\Theta)$ and all $(u_S, u_R) \in \mathcal{U}$.*
- **(ii)** *There exists $\mu \in \Delta^\circ(\Theta)$ such that $V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) = V_{\mathrm{PBE}}(\Theta, \mu, M, u_S, u_R)$ for all $(u_S, u_R) \in \mathcal{U}$.*
- **(iii)** *$(\Theta, E, M)$ satisfies **$\mathsf{(C_{\mathrm{all}})}$**: every connected component $C = (\Theta_C, E_C)$ of $G_M$ satisfies $|\Theta_C| = 1$ or $|E_C| = 1$.*

---

### Proposition 4 (Pure-Sender PBE vs. Mixed PBE in Regime I: Normality vs. Laminarity)

Let $V_{\mathrm{pure\text{-}PBE}}$ denote the supremum of receiver expected payoffs over Perfect Bayesian Equilibria with *deterministic* sender strategies $\sigma : \Theta \to E$ (with $V_{\mathrm{pure\text{-}PBE}} := -\infty$ if none exists), in the binary-acceptance class $A = \{0, 1\}$, $u_S(\theta, a) = a$, $u_R(\theta, a) = a v(\theta)$.
1. *(Normality is insufficient even with a grand message)* On the 3-type normal structure $\mathcal{F}_3 = \{\{0\}, \{0, 1\}, \{0, 2\}\}$ with $\mu = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$ and $v = (-30, \frac{33}{2}, \frac{33}{2})$, no pure-sender PBE exists ($V_{\mathrm{pure\text{-}PBE}} = -\infty < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$). On the 4-type normal structure with a grand message $\mathcal{F}_4 = \{\{0\}, \{0, 1\}, \{0, 2\}, \{0, 1, 2, 3\}\}$ with $\mu = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$ and $v = (-40, 22, 22, -40)$, pure-sender PBEs exist yet $V_{\mathrm{pure\text{-}PBE}} = 0 < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.
2. *(Laminarity is sufficient)* If $(\Theta, E, M)$ is *laminar*—for all $m, m' \in E$, $M^{-1}(m) \cap M^{-1}(m') \in \{\emptyset, M^{-1}(m), M^{-1}(m')\}$—then for every $\mu \in \Delta^\circ(\Theta)$ and every $v \in \mathbb{R}^\Theta$, there exists an explicit pure-sender PBE achieving $V_{\mathrm{commit}}$, so $V_{\mathrm{pure\text{-}PBE}} = V_{\mathrm{commit}}$.

---

## 4. Complete Proofs

### 4.1. Proof of Theorem 1 and Corollary 1.1 (Regime I)

#### Step 0: Reduction from $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ to the 1D Compact-Interval Problem

Let $(A, u_S, u_R) \in \mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ with scalar index $\phi : A \to \mathbb{R}$, hull $I = [\underline{\phi}, \overline{\phi}]$, concave functions $h_\theta : I \to \mathbb{R}$, and section $\gamma : I \to \Delta(A)$. Define the auxiliary 1D compact-interval game on action set $I$ with $\tilde{u}_S(\theta, x) := s(\theta) x + c(\theta)$ and $\tilde{u}_R(\theta, x) := h_\theta(x)$.

- *Commitment reduction:* For any $(g, \sigma) \in \mathcal{C}$ of the original game, set $x(m) := \mathbb{E}_{a \sim g(m)}[\phi(a)] \in I$. By condition (1), $\mathbb{E}_{a \sim g(m)}[u_S(\theta, a)] = s(\theta) x(m) + c(\theta) = \tilde{u}_S(\theta, x(m))$, so $\sigma$ is a sender best response to the deterministic rule $\delta_{x(\cdot)}$ in the auxiliary game. By condition (3) and Jensen's inequality on concave $h_\theta$,
  $$\mathbb{E}_{a \sim g(m)}[u_R(\theta, a)] \le \mathbb{E}_{a \sim g(m)}[h_\theta(\phi(a))] \le h_\theta\bigl(\mathbb{E}_{a \sim g(m)}[\phi(a)]\bigr) = \tilde{u}_R(\theta, x(m)).$$
  Conversely, any deterministic rule $x : E \to I$ lifts to $g(m) := \gamma(x(m))$ with identical sender and receiver payoffs by condition (2). Thus $V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) = \tilde{V}_{\mathrm{commit}}(\Theta, \mu, M, \tilde{u}_S, \tilde{u}_R)$, and the latter is achieved over deterministic rules $x : E \to I$.

- *PBE lifting:* Suppose $(\sigma, \delta_{x^*(\cdot)}, \beta)$ is a PBE of the auxiliary 1D game achieving $\tilde{V}_{\mathrm{commit}}$. Set $g(m) := \gamma(x^*(m)) \in \Delta(A)$ for every $m \in E$. By (1) and (2), $\mathbb{E}_{a \sim g(m)}[u_S(\theta, a)] = \tilde{u}_S(\theta, x^*(m))$, so $\sigma$ is sender-optimal. For any $m \in E$ and any $\nu \in \Delta(A)$ with $\bar{x} := \mathbb{E}_{a \sim \nu}[\phi(a)] \in I$, condition (3), Jensen's inequality, sequential rationality of $x^*(m)$ in the auxiliary game, and condition (2) give
  $$\sum_{\theta \in \Theta} \beta(\theta \mid m)\,\mathbb{E}_{a \sim \nu}[u_R(\theta, a)] \le \sum_{\theta \in \Theta} \beta(\theta \mid m)\,h_\theta(\bar{x}) \le \sum_{\theta \in \Theta} \beta(\theta \mid m)\,h_\theta(x^*(m)) = \sum_{\theta \in \Theta} \beta(\theta \mid m)\,\mathbb{E}_{a \sim g(m)}[u_R(\theta, a)].$$
  Hence $(\sigma, g, \beta)$ is a PBE of the original game with expected receiver payoff $\tilde{V}_{\mathrm{commit}} = V_{\mathrm{commit}}$.

It therefore suffices to prove the theorem for a compact interval $A = [\underline{a}, \overline{a}] \subseteq \mathbb{R}$, $u_S(\theta, a) = s(\theta) a + c(\theta)$, and continuous concave $u_R(\theta, \cdot) : [\underline{a}, \overline{a}] \to \mathbb{R}$. If $\underline{a} = \overline{a}$, the claim is trivial; assume $\underline{a} < \overline{a}$.

#### Step 1: Existence of a Deterministic Commitment Optimum

Partition $\Theta$ into $\Theta_+ := \{\theta : s(\theta) > 0\}$, $\Theta_- := \{\theta : s(\theta) < 0\}$, and $\Theta_0 := \{\theta : s(\theta) = 0\}$. For any deterministic rule $a \in [\underline{a}, \overline{a}]^E$, every sender best response yields action $\max_{m \in M(\theta)} a(m)$ for $\theta \in \Theta_+$ and $\min_{m \in M(\theta)} a(m)$ for $\theta \in \Theta_-$, while every $m \in M(\theta)$ is a sender best response for $\theta \in \Theta_0$. Thus the highest receiver payoff achievable under $a$ is
$$F(a) := \sum_{\theta \in \Theta_+} \mu(\theta)\,u_R\Bigl(\theta, \max_{m \in M(\theta)} a(m)\Bigr) + \sum_{\theta \in \Theta_-} \mu(\theta)\,u_R\Bigl(\theta, \min_{m \in M(\theta)} a(m)\Bigr) + \sum_{\theta \in \Theta_0} \mu(\theta) \max_{m \in M(\theta)} u_R(\theta, a(m)).$$
Because $u_R(\theta, \cdot)$ is continuous on $[\underline{a}, \overline{a}]$, $F$ is continuous on the compact cube $[\underline{a}, \overline{a}]^E$ and attains its global maximum $V_{\mathrm{commit}} = F(a^*)$ at some $a^* \in [\underline{a}, \overline{a}]^E$.

#### Step 2: Clamping $a^*$ into the Credible Range

For each $\theta \in \Theta$, continuity and concavity of $u_R(\theta, \cdot)$ imply that $P(\theta) := \arg\max_{x \in [\underline{a}, \overline{a}]} u_R(\theta, x) = [\underline{p}(\theta), \overline{p}(\theta)]$ is a nonempty compact interval; $u_R(\theta, \cdot)$ is non-decreasing on $[\underline{a}, \underline{p}(\theta)]$ and non-increasing on $[\overline{p}(\theta), \overline{a}]$. For each $m \in E$, define the credible range
$$\underline{r}(m) := \min_{\theta \in M^{-1}(m)} \underline{p}(\theta), \qquad \overline{r}(m) := \max_{\theta \in M^{-1}(m)} \overline{p}(\theta).$$

**Lemma 1.1 (Credible-Range Realizability).** *For every $m \in E$ and every $c \in [\underline{r}(m), \overline{r}(m)]$, there exists $\beta \in \Delta(M^{-1}(m))$ such that $c \in \arg\max_{x \in [\underline{a}, \overline{a}]} \sum_{\theta \in M^{-1}(m)} \beta(\theta) u_R(\theta, x)$.*

*Proof.* Let $\theta_{\min}, \theta_{\max} \in M^{-1}(m)$ attain $\underline{p}(\theta_{\min}) = \underline{r}(m)$ and $\overline{p}(\theta_{\max}) = \overline{r}(m)$. If $c \in P(\theta_{\min})$, take $\beta = \delta_{\theta_{\min}}$; if $c \in P(\theta_{\max})$, take $\beta = \delta_{\theta_{\max}}$. Otherwise $\underline{a} \le \overline{p}(\theta_{\min}) < c < \underline{p}(\theta_{\max}) \le \overline{a}$, so $c$ is strictly interior to $[\underline{a}, \overline{a}]$. Since $u_R(\theta_{\min}, \cdot)$ is concave and $c > \overline{p}(\theta_{\min})$, its left derivative satisfies $D^- u_R(\theta_{\min}, c) < 0$ (otherwise concavity would imply $u_R(\theta_{\min}, c) \ge u_R(\theta_{\min}, \overline{p}(\theta_{\min}))$, contradicting the definition of $\overline{p}$), so every subgradient $d_1 \in \partial u_R(\theta_{\min}, c) = [D^+ u_R(\theta_{\min}, c), D^- u_R(\theta_{\min}, c)]$ is strictly negative. Symmetrically, every $d_2 \in \partial u_R(\theta_{\max}, c)$ is strictly positive. Setting $\lambda := \frac{-d_1}{d_2 - d_1} \in (0, 1)$ and $\beta := (1 - \lambda)\delta_{\theta_{\min}} + \lambda \delta_{\theta_{\max}} \in \Delta(M^{-1}(m))$ yields $(1 - \lambda) d_1 + \lambda d_2 = 0 \in \partial \bigl((1 - \lambda) u_R(\theta_{\min}, \cdot) + \lambda u_R(\theta_{\max}, \cdot)\bigr)(c)$, so concavity implies $c$ is a global maximizer. $\square$

**Lemma 1.2 (Clamping Preserves Global Optimality).** *Replacing $a^*(m)$ sequentially by $\tilde{a}(m) := \min(\overline{r}(m), \max(\underline{r}(m), a^*(m)))$ for each $m \in E$ yields a global maximizer $\tilde{a}$ of $F$ satisfying $\tilde{a}(m) \in [\underline{r}(m), \overline{r}(m)]$ for all $m \in E$.*

*Proof.* Consider clamping a single message $m_0 \in E$. If $a(m_0) < \underline{r}(m_0)$, we raise $a(m_0)$ to $\underline{r}(m_0)$. Any $\theta \notin M^{-1}(m_0)$ is unaffected. For any $\theta \in M^{-1}(m_0)$, we have $\underline{p}(\theta) \ge \underline{r}(m_0) > a(m_0)$, so $u_R(\theta, \cdot)$ is non-decreasing on $[\underline{a}, \underline{r}(m_0)]$:
- If $\theta \in \Theta_+$, $\max_{m \in M(\theta)} a(m)$ either stays unchanged (if $\ge \underline{r}(m_0)$) or rises to $\underline{r}(m_0) \le \underline{p}(\theta)$, weakly increasing $u_R(\theta, \cdot)$.
- If $\theta \in \Theta_-$, $\min_{m \in M(\theta)} a(m)$ either stays unchanged (if some other $m \in M(\theta)$ has $a(m) \le a(m_0)$) or rises from $a(m_0)$ to $\min(\underline{r}(m_0), \min_{m \neq m_0} a(m)) \in (a(m_0), \underline{r}(m_0)]$, again weakly increasing $u_R(\theta, \cdot)$.
- If $\theta \in \Theta_0$, $u_R(\theta, \underline{r}(m_0)) \ge u_R(\theta, a(m_0))$, so $\max_{m \in M(\theta)} u_R(\theta, a(m))$ weakly increases.

Symmetrically, if $a(m_0) > \overline{r}(m_0)$, lowering $a(m_0)$ to $\overline{r}(m_0)$ weakly increases every $\theta$'s contribution because every $\theta \in M^{-1}(m_0)$ has $\overline{p}(\theta) \le \overline{r}(m_0)$ and $u_R(\theta, \cdot)$ is non-increasing on $[\overline{r}(m_0), \overline{a}]$. Applying this clamping message by message yields $F(\tilde{a}) \ge F(a^*) = V_{\mathrm{commit}}$. $\square$

#### Step 3: Level-Set Subdifferential / Hyperplane Separation Construction of $\sigma$

Replace $a^*$ by the clamped global maximizer $\tilde{a}$ from Lemma 1.2 (still denoted $a^*$). For each $\theta \in \Theta_0$, fix one message $m_0(\theta) \in \arg\max_{m \in M(\theta)} u_R(\theta, a^*(m))$. Define for each $\theta \in \Theta$:
$$q^*(\theta) := \begin{cases} \max_{m \in M(\theta)} a^*(m) & \theta \in \Theta_+, \\ \min_{m \in M(\theta)} a^*(m) & \theta \in \Theta_-, \\ a^*(m_0(\theta)) & \theta \in \Theta_0, \end{cases} \qquad M^*(\theta) := \begin{cases} \{m \in M(\theta) : a^*(m) = q^*(\theta)\} & \theta \in \Theta_+ \cup \Theta_-, \\ \{m_0(\theta)\} & \theta \in \Theta_0. \end{cases}$$

For each distinct level $c \in a^*(E)$, set $E_c := \{m \in E : a^*(m) = c\}$ and $\Theta_c := \{\theta \in \Theta : q^*(\theta) = c\}$. Then $\{\Theta_c\}$ partitions $\Theta$, and every $\theta \in \Theta_c$ has $\emptyset \neq M^*(\theta) \subseteq E_c$. Fix a level $c \in a^*(E)$ with $\Theta_c \neq \emptyset$. For any vector $y \in \mathbb{R}^{E_c}$ and $\varepsilon > 0$ small enough that $c \pm \varepsilon y_m$ does not cross any other level $c' \neq c$ of $a^*$, perturbing $a^*$ on $E_c$ affects only types in $\Theta_c$ (for $\theta \notin \Theta_c$, $q^*(\theta)$ is unchanged if $\theta \in \Theta_+ \cup \Theta_-$, and keeping $\theta \in \Theta_0$ at $m_0(\theta) \notin E_c$ keeps its action unchanged).

**Case 3a (Interior level $\underline{a} < c < \overline{a}$).**
For each $\theta \in \Theta_c$, the subdifferential $I_\theta(c) := \partial u_R(\theta, c) = [D^+ u_R(\theta, c), D^- u_R(\theta, c)]$ is a nonempty compact interval in $\mathbb{R}$, and for any scalar $z \in \mathbb{R}$, the right directional derivative of $t \mapsto u_R(\theta, c + t z)$ at $t = 0^+$ is
$$\lim_{t \to 0^+} \frac{u_R(\theta, c + t z) - u_R(\theta, c)}{t} = \min_{d \in I_\theta(c)} (d z).$$
Define the set $K_c \subseteq \mathbb{R}^{E_c}$ of achievable message-wise subgradient totals:
$$K_c := \left\{ \left(\sum_{\theta \in \Theta_c : m \in M^*(\theta)} \mu(\theta)\,w(\theta, m)\right)_{m \in E_c} : \begin{array}{l} \sigma(\cdot \mid \theta) \in \Delta(M^*(\theta)) \;\;\forall \theta \in \Theta_c, \\ w(\theta, m) \in \sigma(m \mid \theta)\,I_\theta(c) \;\;\forall \theta \in \Theta_c, m \in M^*(\theta) \end{array} \right\}.$$
Because each $\{(\sigma(\cdot \mid \theta), w(\theta, \cdot))\}$ is compact and convex, $K_c$ is compact and convex. We claim $0 \in K_c$. By the Separating Hyperplane Theorem, $0 \in K_c$ holds if and only if for every $y \in \mathbb{R}^{E_c}$,
$$\max_{v \in K_c} \langle y, v \rangle = \sum_{\theta \in \Theta_c} \mu(\theta) \max_{m \in M^*(\theta)} \max_{d \in I_\theta(c)} (d\,y_m) \ge 0. \tag{S}$$
Fix $y \in \mathbb{R}^{E_c}$ and consider the feasible perturbation $a_\varepsilon(m) := c - \varepsilon y_m$ for $m \in E_c$ and $a_\varepsilon(m) := a^*(m)$ for $m \notin E_c$ ($\varepsilon > 0$ small). Keeping each $\theta \in \Theta_0$ assigned to $m_0(\theta)$ (a valid sender best response), the induced action changes for $\theta \in \Theta_c$ are:
- $\theta \in \Theta_c \cap \Theta_+$: $q_\varepsilon(\theta) = c + \varepsilon \max_{m \in M^*(\theta)} (-y_m) = c - \varepsilon \min_{m \in M^*(\theta)} y_m$;
- $\theta \in \Theta_c \cap \Theta_-$: $q_\varepsilon(\theta) = c + \varepsilon \min_{m \in M^*(\theta)} (-y_m) = c - \varepsilon \max_{m \in M^*(\theta)} y_m$;
- $\theta \in \Theta_c \cap \Theta_0$: $q_\varepsilon(\theta) = c - \varepsilon y_{m_0(\theta)}$.

By global optimality of $a^*$, the right derivative of the receiver payoff at $\varepsilon = 0^+$ is $\le 0$. Using $\min_{d \in I_\theta(c)}(-d z) = -\max_{d \in I_\theta(c)}(d z)$ and negating both sides yields
$$\sum_{\theta \in \Theta_c \cap \Theta_+} \mu(\theta) \max_{d \in I_\theta(c)} \Bigl(d \min_{m \in M^*(\theta)} y_m\Bigr) + \sum_{\theta \in \Theta_c \cap \Theta_-} \mu(\theta) \max_{d \in I_\theta(c)} \Bigl(d \max_{m \in M^*(\theta)} y_m\Bigr) + \sum_{\theta \in \Theta_c \cap \Theta_0} \mu(\theta) \max_{d \in I_\theta(c)} \bigl(d\,y_{m_0(\theta)}\bigr) \ge 0.$$
Now observe that for every $\theta \in \Theta_c$ and every $d \in I_\theta(c)$:
- if $d \ge 0$, then $d \min_m y_m \le d \max_m y_m = \max_{m \in M^*(\theta)} (d y_m)$;
- if $d < 0$, then $d \max_m y_m \le d \min_m y_m = \max_{m \in M^*(\theta)} (d y_m)$.

Thus every term in the displayed inequality is bounded above by $\mu(\theta) \max_{d \in I_\theta(c)} \max_{m \in M^*(\theta)} (d y_m) = \mu(\theta) \max_{m \in M^*(\theta)} \max_{d \in I_\theta(c)} (d y_m)$. Summing over $\theta \in \Theta_c$ establishes $\text{(S)}$, hence $0 \in K_c$. Picking $(\sigma, w)$ witnessing $0 \in K_c$: for every $m \in E_c$ with $p_\sigma(m) > 0$, setting $d_{\theta, m} := w(\theta, m)/\sigma(m \mid \theta) \in \partial u_R(\theta, c)$ whenever $\sigma(m \mid \theta) > 0$ gives
$$0 = \sum_{\theta \in \Theta_c : \sigma(m \mid \theta) > 0} \beta(\theta \mid m)\,d_{\theta, m} \in \partial\left(\sum_{\theta \in \Theta} \beta(\theta \mid m)\,u_R(\theta, \cdot)\right)(c),$$
so by concavity, $c$ maximizes expected receiver utility on $[\underline{a}, \overline{a}]$ under $\beta(\cdot \mid m)$.

**Case 3b (Lower boundary $c = \underline{a}$).**
First, for every $\theta \in \Theta_{\underline{a}}$, the right derivative $d_\theta := D^+ u_R(\theta, \underline{a})$ is finite: concavity bounds $u_R(\theta, \underline{a} + \varepsilon) - u_R(\theta, \underline{a}) \ge \varepsilon \frac{u_R(\theta, \overline{a}) - u_R(\theta, \underline{a})}{\overline{a} - \underline{a}} > -\infty$ for all $\theta \in \Theta_{\underline{a}}$, so if some $\theta_1 \in \Theta_{\underline{a}}$ had $D^+ u_R(\theta_1, \underline{a}) = +\infty$, raising $a^*(m)$ to $\underline{a} + \varepsilon$ uniformly on all $m \in E_{\underline{a}}$ would strictly increase $F$, contradicting optimality of $a^*$.

We need $\sigma(\cdot \mid \theta) \in \Delta(M^*(\theta))$ ($\theta \in \Theta_{\underline{a}}$) such that $\sum_{\theta \in \Theta_{\underline{a}} : m \in M^*(\theta)} \mu(\theta) d_\theta \sigma(m \mid \theta) \le 0$ for every $m \in E_{\underline{a}}$ (which guarantees $D^+(\sum_\theta \beta(\theta \mid m) u_R(\theta, \cdot))(\underline{a}) \le 0$, hence global optimality of $\underline{a}$ on $[\underline{a}, \overline{a}]$ for every on-path $m \in E_{\underline{a}}$). By Farkas' Lemma, this linear system is feasible if and only if for every $y \in \mathbb{R}_{\ge 0}^{E_{\underline{a}}}$,
$$\sum_{\theta \in \Theta_{\underline{a}}} \mu(\theta) \min_{m \in M^*(\theta)} (d_\theta y_m) \le 0.$$
Testing the feasible perturbation $a_\varepsilon(m) = \underline{a} + \varepsilon y_m$ ($m \in E_{\underline{a}}$, $y \ge 0$) gives, by optimality of $a^*$,
$$\sum_{\theta \in \Theta_{\underline{a}} \cap \Theta_+} \mu(\theta) d_\theta \max_{m \in M^*(\theta)} y_m + \sum_{\theta \in \Theta_{\underline{a}} \cap \Theta_-} \mu(\theta) d_\theta \min_{m \in M^*(\theta)} y_m + \sum_{\theta \in \Theta_{\underline{a}} \cap \Theta_0} \mu(\theta) d_\theta y_{m_0(\theta)} \le 0.$$
Since $\min_m (d_\theta y_m) = d_\theta \min_m y_m \le d_\theta \max_m y_m$ when $d_\theta \ge 0$, and $\min_m (d_\theta y_m) = d_\theta \max_m y_m \le d_\theta \min_m y_m$ when $d_\theta < 0$, each term of the Farkas sum is $\le$ the corresponding term of the optimality inequality, which is $\le 0$.

**Case 3c (Upper boundary $c = \overline{a}$).**
Symmetrically (replacing $a$ by $-a$), $D^- u_R(\theta, \overline{a}) > -\infty$ for all $\theta \in \Theta_{\overline{a}}$, and Farkas' Lemma produces $\sigma(\cdot \mid \theta) \in \Delta(M^*(\theta))$ with $\sum_\theta \mu(\theta) D^- u_R(\theta, \overline{a}) \sigma(m \mid \theta) \ge 0$ for all $m \in E_{\overline{a}}$, making $\overline{a}$ globally optimal on $[\underline{a}, \overline{a}]$ for every on-path $m \in E_{\overline{a}}$.

#### Step 4: Assembling the PBE

Combine the strategies $\sigma(\cdot \mid \theta) \in \Delta(M^*(\theta))$ across all levels $c$, and set $g(m) := \delta_{a^*(m)}$ for every $m \in E$. For on-path messages ($p_\sigma(m) > 0$), define $\beta(\cdot \mid m)$ by Bayes' rule; Step 3 guarantees receiver optimality of $a^*(m)$. For off-path messages ($p_\sigma(m) = 0$), Lemma 1.2 gives $a^*(m) \in [\underline{r}(m), \overline{r}(m)]$, so Lemma 1.1 provides a belief $\beta(\cdot \mid m) \in \Delta(M^{-1}(m))$ under which $a^*(m)$ is receiver-optimal. By definition of $M^*(\theta)$, every type $\theta$ best-responds with payoff $u_R(\theta, q^*(\theta))$, yielding expected receiver payoff $F(a^*) = V_{\mathrm{commit}}$. This completes the proof of Theorem 1. $\square$

*Proof of Corollary 1.1.*
1. For $A = \{a_0, a_1\}$, take $\phi(a_0) = 0, \phi(a_1) = 1$, $I = [0, 1]$, $s(\theta) = u_S(\theta, a_1) - u_S(\theta, a_0)$, $c(\theta) = u_S(\theta, a_0)$, $\gamma(x) = (1 - x)\delta_{a_0} + x\delta_{a_1}$, and $h_\theta(x) = (1 - x) u_R(\theta, a_0) + x u_R(\theta, a_1)$, which is affine (hence concave). Conditions (1)–(3) hold with equality.
2. For $A = [\underline{a}, \overline{a}]$, take $\phi(a) = a$, $\gamma(x) = \delta_x$, and $h_\theta = u_R(\theta, \cdot)$.
3. For finite $A = \{a_0, \dots, a_K\}$ with $\phi(a_0) < \dots < \phi(a_K)$ and non-increasing discrete slopes of $u_R(\theta, a_k)$ in $\phi(a_k)$, take $h_\theta$ to be the concave piecewise-linear interpolation of $\{(\phi(a_k), u_R(\theta, a_k))\}_{k=0}^K$ and $\gamma(x)$ the unique convex combination of the adjacent pair $\{a_{k-1}, a_k\}$ straddling $x$ with $\mathbb{E}_{\gamma(x)}[\phi(a)] = x$. Conditions (1)–(3) hold directly. $\square$

---

### 4.2. The Structural Obstruction Lemma for $\neg\mathsf{(C_{\mathrm{SI}})}$

The necessity proofs for all five classes of Theorem 2 (and Case 1 of Theorem 3) rest on a single elementary graph-theoretic dichotomy.

**Lemma 2.1 (Structural Obstruction Lemma).**
*Suppose a finite evidence structure $(\Theta, E, M)$ (with $M(\theta) \neq \emptyset$ for all $\theta \in \Theta$ and $M^{-1}(m) \neq \emptyset$ for all $m \in E$) violates $\mathsf{(C_{\mathrm{SI}})}$. Then there exist a distinguished type $\theta_0 \in \Theta$, a nonempty proper subset $S_0 \subsetneq \Theta$ containing $\theta_0$, and a nonempty proper subset $E_0 \subsetneq E$ with $E_0 \subseteq M(\theta_0)$ such that:*
1. *(Commitment separability)* *For every $\theta \in S_0$, $M(\theta) \cap E_0 \neq \emptyset$; and for every $\theta \in \Theta \setminus S_0$, $M(\theta) \setminus E_0 \neq \emptyset$.*
2. *(Universal leakage on $M(\theta_0)$)* *Every $\theta \in S_0$ satisfies $M(\theta) = M(\theta_0)$; and for **every** $m \in M(\theta_0)$, there exists $\theta_1 \in \Theta \setminus S_0$ such that $m \in M(\theta_1)$.*

*Proof.* Since $(\Theta, E, M)$ violates $\mathsf{(C_{\mathrm{SI}})}$, there is a connected component $C = (\Theta_C, E_C)$ of $G_M$ with $|E_C| \ge 2$ such that $\Theta_{\mathrm{ns}} := \{\theta \in \Theta_C : \forall m \in M(\theta), \; |M^{-1}(m)| \ge 2\}$ is nonempty. Choose $\theta_0 \in \Theta_{\mathrm{ns}}$ with **inclusion-minimal** $M(\theta_0)$ among all types in $\Theta_{\mathrm{ns}}$, and define its clone class $K_0 := \{\theta \in \Theta : M(\theta) = M(\theta_0)\}$.

First, we claim that **every $\theta \in \Theta \setminus K_0$ satisfies $M(\theta) \setminus M(\theta_0) \neq \emptyset$.** Indeed, if $M(\theta) \subseteq M(\theta_0)$ for some $\theta \notin K_0$, then $M(\theta) \neq \emptyset$ implies $\theta \in \Theta_C$; every $m \in M(\theta)$ contains both $\theta$ and $\theta_0 \neq \theta$, so $|M^{-1}(m)| \ge 2$ and hence $\theta \in \Theta_{\mathrm{ns}}$; by inclusion-minimality of $M(\theta_0)$ in $\Theta_{\mathrm{ns}}$, we obtain $M(\theta) = M(\theta_0)$, contradicting $\theta \notin K_0$.

We split into two exhaustive cases:
- **Case 1:** *For every $m \in M(\theta_0)$, $M^{-1}(m) \not\subseteq K_0$.*
  Set $S_0 := K_0$ and $E_0 := M(\theta_0)$. Clearly $\theta_0 \in S_0$, and since $M^{-1}(m) \not\subseteq K_0$ for any $m \in M(\theta_0)$, $S_0 \subsetneq \Theta$. Moreover, picking any $\theta \in \Theta \setminus K_0$ gives a message in $M(\theta) \setminus M(\theta_0)$, so $E_0 \subsetneq E$. Property (1) holds because every $\theta \in S_0$ has $M(\theta) = E_0 \neq \emptyset$ and every $\theta \notin S_0$ has $M(\theta) \setminus E_0 \neq \emptyset$. Property (2) holds directly by the Case 1 hypothesis.
- **Case 2:** *There exists $m_1 \in M(\theta_0)$ with $M^{-1}(m_1) \subseteq K_0$.*
  Because $\theta_0 \in \Theta_{\mathrm{ns}}$, $|M^{-1}(m_1)| \ge 2$, so $|K_0| \ge 2$. Furthermore, $|M(\theta_0)| \ge 2$: if $M(\theta_0) = \{m_1\}$, then every $\theta \in K_0$ would have $M(\theta) = \{m_1\}$ and $M^{-1}(m_1) \subseteq K_0$, making $(K_0, \{m_1\})$ a connected component with $|E_C| = 1$, contradicting $|E_C| \ge 2$. Pick $m_2 \in M(\theta_0) \setminus \{m_1\}$ and set $S_0 := \{\theta_0\}$ and $E_0 := \{m_1\}$. Then $\emptyset \neq S_0 \subsetneq K_0 \subseteq \Theta$ and $\emptyset \neq E_0 \subsetneq M(\theta_0) \subseteq E$. For Property (1), $\theta_0$ has $m_1 \in E_0$; every clone $\theta \in K_0 \setminus \{\theta_0\}$ has $m_2 \in M(\theta) \setminus E_0$; and every $\theta \notin K_0$ has a message outside $M(\theta_0) \supseteq E_0$. For Property (2), picking any clone $\theta_1 \in K_0 \setminus \{\theta_0\} \subseteq \Theta \setminus S_0$ gives $M(\theta_1) = M(\theta_0)$, so $\theta_1 \in M^{-1}(m) \cap (\Theta \setminus S_0)$ for every $m \in M(\theta_0)$. $\square$

**Consequence for every PBE (Averaging Principle).**
Fix any full-support prior $\mu \in \Delta^\circ(\Theta)$ and define
$$\mu(S_0) := \sum_{\theta \in S_0} \mu(\theta) > 0, \qquad \mu_{\min} := \min_{\theta \in \Theta \setminus S_0} \mu(\theta) > 0, \qquad \delta := \frac{\mu(S_0)}{|M(\theta_0)|} \in (0, 1).$$
In **any** PBE $(\sigma, g, \beta)$, because every $\theta \in S_0$ has $M(\theta) = M(\theta_0)$, all prior mass $\mu(S_0)$ is distributed over $M(\theta_0)$, so by averaging there exists a message $m^* \in M(\theta_0)$ receiving mass $\sum_{\theta \in S_0} \mu(\theta)\sigma(m^* \mid \theta) \ge \delta > 0$. Since $p_\sigma(m^*) \le 1$, Bayes' rule gives
$$\beta(S_0 \mid m^*) := \sum_{\theta \in S_0} \beta(\theta \mid m^*) = \frac{\sum_{\theta \in S_0} \mu(\theta)\sigma(m^* \mid \theta)}{p_\sigma(m^*)} \ge \delta. \tag{A}$$
By Property (2) of Lemma 2.1, there exists at least one type $\theta_1 \in \Theta \setminus S_0$ with $m^* \in M(\theta_1)$ (and $\mu(\theta_1) \ge \mu_{\min}$).

---

### 4.3. Proof of Theorem 2 (Regime II)

#### Sufficiency: (iii) $\implies$ (i)

Suppose $(\Theta, E, M)$ satisfies $\mathsf{(C_{\mathrm{SI}})}$, and fix any $\mu \in \Delta^\circ(\Theta)$ and any $(u_S, u_R) \in \mathcal{U}$ from classes (1)–(5). Because types and messages in distinct connected components of $G_M$ do not interact, both $V_{\mathrm{commit}}$ and $V_{\mathrm{PBE}}$ decompose additively across components $C = (\Theta_C, E_C)$. Fix a component $C$:
- If $|E_C| = 1$ (say $E_C = \{m\}$), every $\theta \in \Theta_C$ sends $m$ with probability $1$ in both commitment and PBE; hence both values equal $\max_{a \in A} \sum_{\theta \in \Theta_C} \mu(\theta) u_R(\theta, a)$.
- Otherwise, every $\theta \in \Theta_C$ has a singleton message $m_\theta \in M(\theta)$ with $M^{-1}(m_\theta) = \{\theta\}$. For each $\theta \in \Theta_C$, choose a deterministic receiver-optimal action $a^*_\theta \in \arg\max_{a \in A} u_R(\theta, a)$ (which exists by continuity of $u_R$ on compact $A$). Define a PBE on $C$ by having each $\theta \in \Theta_C$ send $m_\theta$ with probability $1$, setting $g(m_\theta) = \delta_{a^*_\theta}$ and $\beta(\cdot \mid m_\theta) = \delta_\theta$ (Bayes-consistent and sequentially rational). For every off-path message $m \in E_C \setminus \{m_\theta : \theta \in \Theta_C\}$:
  - In classes (1)–(4), $u_S(\theta, a) = u_S(a)$ is state-independent; pick $\theta_m \in \arg\min_{\theta \in M^{-1}(m)} u_S(a^*_\theta)$ and set $\beta(\cdot \mid m) = \delta_{\theta_m}$, $g(m) = \delta_{a^*_{\theta_m}}$. Then for every $\theta \in M^{-1}(m)$, $u_S(g(m)) = u_S(a^*_{\theta_m}) \le u_S(a^*_\theta) = u_S(g(m_\theta))$.
  - In class (5) ($\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$), every $u_S(\theta, \cdot)$ is strictly increasing on $[0, 1]$; pick $\theta_m \in \arg\min_{\theta \in M^{-1}(m)} a^*_\theta$ and set $\beta(\cdot \mid m) = \delta_{\theta_m}$, $g(m) = \delta_{a^*_{\theta_m}}$. Then for every $\theta \in M^{-1}(m)$, $a^*_{\theta_m} \le a^*_\theta$ implies $u_S(\theta, a^*_{\theta_m}) \le u_S(\theta, a^*_\theta)$.

  In all five classes, every $\theta \in \Theta_C$ best-responds by sending $m_\theta$, achieving the unconstrained first-best $\sum_{\theta \in \Theta_C} \mu(\theta) \max_{a \in A} u_R(\theta, a) \ge V_{\mathrm{commit}}|_C$.

#### Necessity: (ii) $\implies$ (iii)

Suppose $(\Theta, E, M)$ fails $\mathsf{(C_{\mathrm{SI}})}$, and fix an **arbitrary** full-support prior $\mu \in \Delta^\circ(\Theta)$. Apply Lemma 2.1 to obtain $(\theta_0, S_0, E_0)$ with $\delta = \mu(S_0)/|M(\theta_0)| > 0$ and $\mu_{\min} = \min_{\theta \notin S_0} \mu(\theta) > 0$. We construct an explicit $(u_S, u_R) \in \mathcal{U}$ with $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$ for each of the five classes:

1. **Class $\mathcal{U}_{\mathrm{SI}}$ ($A = \{a_0, a_1, a_2\}$, $u_S = (0, 0, 1)$).**
   Set $K := \frac{2}{\delta} + 1$ and $L := \frac{\mu(S_0)}{\mu_{\min}} + 1$. Define $u_R$ by:
   - $\theta \in S_0$: $u_R(\theta, a_0) = KL - 1$, $u_R(\theta, a_1) = 0$, $u_R(\theta, a_2) = KL$.
   - $\theta \notin S_0$: $u_R(\theta, a_0) = -1$, $u_R(\theta, a_1) = L$, $u_R(\theta, a_2) = 0$.

   *Commitment:* Commit to $g(m) = \delta_{a_0}$ for $m \in E_0$ and $g(m) = \delta_{a_1}$ for $m \notin E_0$. Since $u_S(a_0) = u_S(a_1) = 0$, every type is indifferent over all messages; by Property (1) of Lemma 2.1, types in $S_0$ can send messages in $E_0$ and types outside $S_0$ can send messages outside $E_0$, yielding $V_{\mathrm{commit}} \ge \mu(S_0)(KL - 1) + (1 - \mu(S_0))L$.

   *PBE:* Because $u_R(\theta, a_2) > u_R(\theta, a_0)$ for every $\theta \in \Theta$, $a_0$ is strictly dominated and receives probability $0$ on every message in every PBE. By $\text{(A)}$, at message $m^* \in M(\theta_0)$ we have $\beta := \beta(S_0 \mid m^*) \ge \delta$, so $\mathbb{E}[u_R(\theta, a_2) \mid m^*] = \beta KL \ge \delta KL > 2L > (1 - \beta) L = \mathbb{E}[u_R(\theta, a_1) \mid m^*]$. Thus $g(m^*) = \delta_{a_2}$ ($u_S = 1$). Since $m^* \in M(\theta_1)$ for some $\theta_1 \notin S_0$, $\theta_1$ must earn $u_S = 1$ in PBE, forcing every message sent by $\theta_1$ to play $a_2$ with probability $1$ (giving $u_R(\theta_1, a_2) = 0$). Bounding every other type by its maximum utility gives
   $$V_{\mathrm{PBE}} \le \mu(S_0) KL + \bigl(1 - \mu(S_0) - \mu(\theta_1)\bigr) L \le \mu(S_0) KL + \bigl(1 - \mu(S_0) - \mu_{\min}\bigr) L,$$
   hence $V_{\mathrm{commit}} - V_{\mathrm{PBE}} \ge \mu_{\min} L - \mu(S_0) = \mu_{\min} > 0$. (For any fixed finite $|A| > 3$, pad every additional action $a \in A \setminus \{a_0, a_1, a_2\}$ as a strictly dominated copy of $a_0$ with $u_S(a) = 0$ and $u_R(\theta, a) = u_R(\theta, a_0)$.)

2. **Class $\mathcal{U}_{\mathrm{multi\text{-}proj}}$ ($A = \{0, 1, 2\}$, $u_S = (0, 1, 1)$, $u_R(\theta, 0) = 0$).**
   Set $M_2 := \frac{1 - \mu(S_0)}{\mu_{\min}} + 1$ and $K_2 := \frac{2 M_2}{\delta}$. Define $(v_1(\theta), v_2(\theta)) = (u_R(\theta, 1), u_R(\theta, 2))$ by $(-M_2, K_2)$ for $\theta \in S_0$ and $(-1, -M_2)$ for $\theta \notin S_0$.

   *Commitment:* Set $g(m) = \delta_2$ for $m \in E_0$ and $g(m) = \delta_1$ for $m \notin E_0$ (both yield $u_S = 1$). By Property (1), $V_{\mathrm{commit}} \ge \mu(S_0) K_2 - (1 - \mu(S_0))$.

   *PBE:* Action $1$ is strictly dominated by action $0$ ($-M_2 < 0$ and $-1 < 0$), so receiver puts probability $0$ on action $1$ everywhere. At $m^*$, $\beta := \beta(S_0 \mid m^*) \ge \delta$ gives $\mathbb{E}[u_R(\theta, 2) \mid m^*] = \beta K_2 - (1 - \beta) M_2 \ge 2M_2 - M_2 = M_2 > 0$, forcing $g(m^*) = \delta_2$ ($u_S = 1$). Therefore $\theta_1 \notin S_0$ earns $u_S = 1$, forcing $g(m) = \delta_2$ on every message sent by $\theta_1$ (giving $u_R(\theta_1, 2) = -M_2$). Every $\theta \in S_0$ earns at most $K_2$ and every $\theta \notin S_0 \cup \{\theta_1\}$ earns at most $0$, so
   $$V_{\mathrm{PBE}} \le \mu(S_0) K_2 - \mu(\theta_1) M_2 \le \mu(S_0) K_2 - \mu_{\min} M_2,$$
   yielding $V_{\mathrm{commit}} - V_{\mathrm{PBE}} \ge \mu_{\min} M_2 - (1 - \mu(S_0)) = \mu_{\min} > 0$.

3. **Class $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$ ($A = [-2L, 2L]^2 \times \{0\}^{d-2} \subset \mathbb{R}^d$, $u_S(a) = a_1 + a_2$, $u_R(\theta, a) = -\|a - v(\theta)\|_2^2$).**
   Choose $L > \frac{1}{8 \delta \sqrt{\mu_{\min}}}$ (e.g., $L := \frac{1}{\delta \mu_{\min}} + 1$). Set $v(\theta) := (\frac{1}{2} + L, \frac{1}{2} - L, 0, \dots, 0)$ (sum $1$) for $\theta \in S_0$ and $v(\theta) := (-L, L, 0, \dots, 0)$ (sum $0$) for $\theta \notin S_0$.

   *Commitment:* Commit to $g(m) = \delta_{(\frac{1}{4} + L, \frac{1}{4} - L, 0, \dots, 0)}$ for $m \in E_0$ and $g(m) = \delta_{(\frac{1}{4} - L, \frac{1}{4} + L, 0, \dots, 0)}$ for $m \notin E_0$. Both actions lie in $A$, both yield $u_S = \frac{1}{2}$, and both lie at squared Euclidean distance $(\frac{1}{4})^2 + (\frac{1}{4})^2 = \frac{1}{8}$ from their assigned targets. By Property (1), $V_{\mathrm{commit}} \ge -\frac{1}{8}$.

   *PBE:* By strict concavity of $u_R(\theta, \cdot)$, every receiver best response at belief $\beta(\cdot \mid m)$ is deterministic and equals $a(m) = \mathbb{E}[v(\theta) \mid m] = \beta(S_0 \mid m) v_{\mathrm{in}} + (1 - \beta(S_0 \mid m)) v_{\mathrm{out}}$, which has sender utility $u_S(a(m)) = \beta(S_0 \mid m)$. By $\text{(A)}$, $u_S(a(m^*)) = \beta(S_0 \mid m^*) \ge \delta$, so every message $m$ sent with positive probability by $\theta_1 \notin S_0$ satisfies $\beta(S_0 \mid m) = u_S(a(m)) \ge \delta$, incurring squared error $\|a(m) - v_{\mathrm{out}}\|_2^2 = \beta(S_0 \mid m)^2 \|v_{\mathrm{in}} - v_{\mathrm{out}}\|_2^2 \ge \delta^2 (\frac{1}{2} + 8L^2) > 8\delta^2 L^2$ on $\theta_1$. Since squared errors are nonnegative on all types,
   $$V_{\mathrm{PBE}} \le -\mu(\theta_1) \cdot 8 \delta^2 L^2 \le -8 \mu_{\min} \delta^2 L^2 < -\frac{1}{8} \le V_{\mathrm{commit}}.$$
   (By homogeneity of $-\|a - v(\theta)\|_2^2$ and linearity of $u_S(a) = c \cdot a$, rotating so $c$ aligns with $e_1 + e_2$ and rescaling both $a$ and $v(\theta)$ by a small positive factor immediately embeds the exact same separation into any *fixed* full-dimensional compact convex $A \subseteq \mathbb{R}^d$, $d \ge 2$, and any fixed nonzero $c \in \mathbb{R}^d$.)

4. **Class $\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$ ($A = [0, 1]$, $u_S(a) = a$, strictly monotone continuous $u_R(\theta, \cdot)$).**
   Set $K_4 := \frac{4}{\delta}$, $\varepsilon := \min\!\bigl(\frac{1}{4}, \frac{\mu_{\min}}{4|M(\theta_0)| + 2}\bigr)$, and $\eta := \varepsilon^2 \in (0, \varepsilon)$. Define two continuous strictly monotone (hence strictly quasiconcave) piecewise-linear utilities on $[0, 1]$:
   - For $\theta \in S_0$ (strictly increasing, convex):
     $$u_R(\theta, a) = g_4(a) := K_4 \cdot \begin{cases} \frac{1}{2} a & 0 \le a \le 1 - \eta, \\ \frac{1 - \eta}{2} + \frac{1 + \eta}{2\eta}\bigl(a - (1 - \eta)\bigr) & 1 - \eta \le a \le 1. \end{cases}$$
   - For $\theta \notin S_0$ (strictly decreasing, concave):
     $$u_R(\theta, a) = f_4(a) := \begin{cases} 1 - \varepsilon a & 0 \le a \le 1 - \varepsilon, \\ \frac{1 - \varepsilon + \varepsilon^2}{\varepsilon}(1 - a) & 1 - \varepsilon \le a \le 1. \end{cases}$$

   *Commitment:* Commit to $g(m) = (1 - \varepsilon)\delta_1 + \varepsilon\delta_0$ for $m \in E_0$ and $g(m) = \delta_{1 - \varepsilon}$ for $m \notin E_0$. Both yield $\mathbb{E}[u_S] = 1 - \varepsilon$. Since $g_4(0) = 0, g_4(1) = K_4$ and $f_4(1 - \varepsilon) = 1 - \varepsilon + \varepsilon^2 > 1 - \varepsilon$, Property (1) gives
   $$V_{\mathrm{commit}} \ge \mu(S_0)(1 - \varepsilon) K_4 + (1 - \mu(S_0))(1 - \varepsilon).$$

   *PBE:* For any belief with $\beta := \beta(S_0 \mid m^*) \ge \delta$, $\psi_\beta(a) := \beta g_4(a) + (1 - \beta) f_4(a)$ is piecewise affine with breakpoints $\{0, 1 - \varepsilon, 1 - \eta, 1\}$. Since $\beta K_4 \ge \delta K_4 = 4$:
   - $\psi_\beta(0) = 1 - \beta \le 1 < \beta K_4 = \psi_\beta(1)$;
   - $\psi_\beta(1 - \varepsilon) \le \frac{\beta K_4}{2} + 1 < \beta K_4$;
   - $\psi_\beta(1 - \eta) \le \frac{\beta K_4}{2} + (1 - \beta)\frac{1 - \varepsilon + \varepsilon^2}{\varepsilon}\varepsilon^2 \le \frac{\beta K_4}{2} + \varepsilon < \beta K_4$.

   Hence $a = 1$ is the unique global maximizer of $\psi_\beta$ on $[0, 1]$, so $g(m^*) = \delta_1$ ($u_S = 1$). Consequently $\theta_1 \notin S_0$ earns $u_S = 1$, forcing $g(m) = \delta_1$ on every message sent by $\theta_1$ (yielding $f_4(1) = 0$). Bounding every $\theta \in S_0$ by $K_4$ and every $\theta \notin S_0 \cup \{\theta_1\}$ by $f_4(0) = 1$ yields
   $$V_{\mathrm{PBE}} \le \mu(S_0) K_4 + \bigl(1 - \mu(S_0) - \mu_{\min}\bigr).$$
   Since $\mu(S_0) K_4 = 4|M(\theta_0)|$, we obtain
   $$V_{\mathrm{commit}} - V_{\mathrm{PBE}} \ge \mu_{\min} - \varepsilon\bigl(4|M(\theta_0)| + 1 - \mu(S_0)\bigr) > \mu_{\min} - \frac{\mu_{\min}}{4|M(\theta_0)| + 2}(4|M(\theta_0)| + 1) > 0.$$
   *(Note: Any sufficiently close $C^\infty$ strictly monotone approximation to $g_4, f_4$ preserves the strict inequality.)*

5. **Class $\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$ ($A = [0, 1]$, strictly increasing concave $u_S(\theta, \cdot)$, concave $u_R(\theta, \cdot)$).**
   Set $K_5 := \frac{2}{\delta}$, $p := 1 - \frac{\mu_{\min}}{4 \mu(S_0) K_5} = 1 - \frac{\mu_{\min}}{8|M(\theta_0)|} \in (0, 1)$, and $x := \min\!\bigl(\frac{p}{2}, \frac{\mu_{\min}}{4}\bigr) \in (0, p)$ (note $(1 - \mu(S_0)) x^2 \le \frac{\mu_{\min}}{4}$). Define:
   - For $\theta \in S_0$: $u_S(\theta, a) = a$ (linear, strictly increasing, concave) and $u_R(\theta, a) = K_5 a$ (linear, concave).
   - For $\theta \notin S_0$: $u_R(\theta, a) = -a^2$ (strictly concave) and
     $$u_S(\theta, a) := \begin{cases} \frac{p}{x} a & 0 \le a \le x, \\ p + \frac{1 - p}{1 - x}(a - x) & x \le a \le 1, \end{cases}$$
     which is continuous, strictly increasing, and concave since $\frac{p}{x} > 1 > \frac{1 - p}{1 - x} > 0$.

   *Commitment:* Commit to $g(m) = p \delta_1 + (1 - p)\delta_0$ for $m \in E_0$ and $g(m) = \delta_x$ for $m \notin E_0$. For $\theta \in S_0$, $E_0$ yields $p > x$, so $S_0$ strictly prefers $E_0$; for $\theta \notin S_0$, both $E_0$ and $E \setminus E_0$ yield $u_S = p$, so by Property (1) types outside $S_0$ can send messages outside $E_0$. Hence
   $$V_{\mathrm{commit}} \ge \mu(S_0) K_5 p - (1 - \mu(S_0)) x^2 \ge \mu(S_0) K_5 - \frac{\mu_{\min}}{4} - \frac{\mu_{\min}}{4} = \mu(S_0) K_5 - \frac{\mu_{\min}}{2}.$$

   *PBE:* At $m^*$, $\beta := \beta(S_0 \mid m^*) \ge \delta$, and the concave objective $\beta K_5 a - (1 - \beta) a^2$ has derivative $\beta K_5 - 2(1 - \beta) a \ge \delta K_5 - 2(1 - \delta) = 2\delta > 0$ on $[0, 1]$, so $g(m^*) = \delta_1$ uniquely ($u_S(\theta_1, 1) = 1$). Since $u_S(\theta_1, \cdot)$ is strictly increasing, $\theta_1$ can only send messages with $g(m) = \delta_1$, giving $u_R(\theta_1, 1) = -1$. Every $\theta \in S_0$ earns at most $K_5$ and every $\theta \notin S_0 \cup \{\theta_1\}$ earns at most $0$, so
   $$V_{\mathrm{PBE}} \le \mu(S_0) K_5 - \mu(\theta_1) \le \mu(S_0) K_5 - \mu_{\min} < V_{\mathrm{commit}}.$$

This completes the proof of Theorem 2. $\square$

---

### 4.4. Remark on Best-Response-Only Action Sets ($A = \mathrm{conv}\{v(\theta)\}$)

One might ask whether the necessity of $\mathsf{(C_{\mathrm{SI}})}$ in $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$ relies on commitment using actions outside $\mathrm{conv}\{v(\theta) : \theta \in \Theta\}$ (i.e., never-best-responses). It does **not** once $|\Theta| \ge 3$. On the 3-type normal Dye structure $\mathcal{F} = \{\{0\}, \{1\}, \{0, 1, 2\}\}$ with $\mu = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$, $u_S(a) = a_1 + a_2$, $v(0) = (1, -1)$ (sum $0$), $v(1) = (-1, 1)$ (sum $0$), $v(2) = (0, 1)$ (sum $1$), and $A := \mathrm{conv}\{v(0), v(1), v(2)\}$ (every action in $A$ is a receiver best response to some belief in $\Delta(\Theta)$):
- In every PBE, $a(\{0\}) = v(0)$ (sum $0$), $a(\{1\}) = v(1)$ (sum $0$), and type $2$ forces $\beta(2 \mid \{0, 1, 2\}) > 0 \implies u_S(a(\{0, 1, 2\})) > 0$, luring all types to pool on $\{0, 1, 2\}$ with $a_{\mathrm{pool}} = (0, \frac{1}{3})$ and $V_{\mathrm{PBE}} = -\frac{14}{9}$.
- Under commitment, the actions $a(\{0\}) = \frac{1}{2}v(0) + \frac{1}{2}v(2) = (\frac{1}{2}, 0)$, $a(\{1\}) = \frac{1}{2}v(1) + \frac{1}{2}v(2) = (-\frac{1}{2}, 1)$, and $a(\{0, 1, 2\}) = \frac{1}{4}v(0) + \frac{1}{4}v(1) + \frac{1}{2}v(2) = (0, \frac{1}{2})$ all lie strictly in $A$ with equal sender utility $\frac{1}{2}$, separating all three types and giving $V_{\mathrm{commit}} \ge -\frac{7}{12} > -\frac{14}{9} = V_{\mathrm{PBE}}$.

---

### 4.5. Proof of Theorem 3 (Regime III)

#### Sufficiency: (iii) $\implies$ (i)

Decompose $G_M$ into connected components $C = (\Theta_C, E_C)$. If $|E_C| = 1$, every type in $\Theta_C$ has a single message and $V_{\mathrm{commit}}|_C = V_{\mathrm{PBE}}|_C$. If $|\Theta_C| = 1$ (say $\Theta_C = \{\theta\}$), then $M^{-1}(m) = \{\theta\}$ for every $m \in E_C$, so setting $\beta(\cdot \mid m) = \delta_\theta$ and $g(m) = \delta_{a^*_\theta}$ ($a^*_\theta \in \arg\max_{a \in A} u_R(\theta, a)$) achieves first-best in PBE for arbitrary $(u_S, u_R)$.

#### Necessity: (ii) $\implies$ (iii)

Suppose $(\Theta, E, M)$ violates $\mathsf{(C_{\mathrm{all}})}$, and fix an **arbitrary** $\mu \in \Delta^\circ(\Theta)$. We consider two cases depending on whether $(\Theta, E, M)$ satisfies $\mathsf{(C_{\mathrm{SI}})}$.

**Case 1: $(\Theta, E, M)$ violates $\mathsf{(C_{\mathrm{SI}})}$.**
- For $\mathcal{U}_{\mathrm{all}}$: for finite $|A| \ge 3$, since $\mathcal{U}_{\mathrm{SI}} \subseteq \mathcal{U}_{\mathrm{all}}$, Theorem 2(1) already yields $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$; for any fixed compact convex $A$ with $|A| \ge 3$, pick two distinct points in $A$, compose the $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ construction below with any continuous affine surjection $\psi : A \to [0, 1]$ (equivalently, orthogonal projection onto a line segment in $A$), and note that both commitment and PBE values are preserved.
- For $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$: let $(\theta_0, S_0, E_0)$ be given by Lemma 2.1, with $\delta = \mu(S_0)/|M(\theta_0)|$ and $\mu_{\min} = \min_{\theta \notin S_0} \mu(\theta)$. Set $\eta := \min\!\bigl(\frac{\delta}{5}, \frac{\mu_{\min}}{4}\bigr) \in (0, \frac{\delta}{4})$. Define on $A = [0, 1]$:
  - $\theta \in S_0$: $v(\theta) = 1$, $b(\theta) = 1$;
  - $\theta \notin S_0$: $v(\theta) = 0$, $b(\theta) = \frac{1}{2} + \eta$.

  *Commitment:* Set $g(m) = \delta_1$ for $m \in E_0$ and $g(m) = \delta_{2\eta}$ for $m \notin E_0$. Types in $S_0$ uniquely prefer $a = 1$. Types outside $S_0$ satisfy $|1 - (\frac{1}{2} + \eta)| = \frac{1}{2} - \eta = |2\eta - (\frac{1}{2} + \eta)|$, so by Property (1) they can send messages outside $E_0$. Hence
  $$-V_{\mathrm{commit}} \le (1 - \mu(S_0)) \cdot (2\eta)^2 \le 4\eta^2.$$

  *PBE:* In any PBE, receiver best responses are deterministic $a(m) = \beta(S_0 \mid m) \in [0, 1]$. At $m^* \in M(\theta_0)$, $a(m^*) = \beta(S_0 \mid m^*) \in [\delta, 1]$. Since $\eta < \frac{\delta}{4}$, $\bigl|a(m^*) - (\frac{1}{2} + \eta)\bigr| \le \max\!\bigl(\frac{1}{2} + \eta - \delta, \frac{1}{2} - \eta\bigr) = \frac{1}{2} - \eta$. Because $m^* \in M(\theta_1)$ for some $\theta_1 \notin S_0$, every message $m$ sent with positive probability by $\theta_1$ must satisfy $\bigl|a(m) - (\frac{1}{2} + \eta)\bigr| \le \frac{1}{2} - \eta$, hence $a(m) \ge 2\eta$. On any on-path message $m$, letting $p_0(m) := \sum_{\theta \in S_0} \mu(\theta)\sigma(m \mid \theta)$ and $p_1(m) := \sum_{\theta \notin S_0} \mu(\theta)\sigma(m \mid \theta)$, we have $a(m) = \frac{p_0(m)}{p_0(m) + p_1(m)}$, so $p_0(m)(1 - a(m)) = p_1(m) a(m)$ and the total receiver squared error on message $m$ simplifies identically to
  $$p_0(m)(1 - a(m))^2 + p_1(m) a(m)^2 = p_1(m) a(m)(1 - a(m)) + p_1(m) a(m)^2 = p_1(m) a(m).$$
  Summing over all messages $m$ sent with positive probability by $\theta_1$ (using $p_1(m) \ge \mu(\theta_1)\sigma(m \mid \theta_1)$ and $a(m) \ge 2\eta$) yields
  $$-V_{\mathrm{PBE}} \ge \sum_{m : \sigma(m \mid \theta_1) > 0} p_1(m) a(m) \ge \mu(\theta_1) \cdot 2\eta \ge 2\mu_{\min}\eta > 4\eta^2 \ge -V_{\mathrm{commit}},$$
  since $\eta \le \frac{\mu_{\min}}{4} < \frac{\mu_{\min}}{2}$.

**Case 2: $(\Theta, E, M)$ satisfies $\mathsf{(C_{\mathrm{SI}})}$ but violates $\mathsf{(C_{\mathrm{all}})}$.**
There exists a connected component $C = (\Theta_C, E_C)$ with $|\Theta_C| \ge 2$ and $|E_C| \ge 2$. Since $C$ satisfies $\mathsf{(C_{\mathrm{SI}})}$, every $\theta \in \Theta_C$ has a singleton message $m_\theta \in M(\theta)$ with $M^{-1}(m_\theta) = \{\theta\}$. Because $C$ is connected and $|\Theta_C| \ge 2$, there exists a shared message $m_0 \in E_C$ containing two distinct types $\theta_1, \theta_2 \in M^{-1}(m_0)$.

- **For $\mathcal{U}_{\mathrm{all}}$ ($A = \{a_1, a_2, a_3\}$):** Define
  - $\theta_1$: $u_R(\theta_1, \cdot) = \bigl(\frac{10}{\mu(\theta_1)}, 0, -\frac{1}{100}\bigr)$, $u_S(\theta_1, \cdot) = (0, 1, -10)$;
  - $\theta_2$: $u_R(\theta_2, \cdot) = \bigl(0, \frac{10}{\mu(\theta_2)}, -\frac{1}{100}\bigr)$, $u_S(\theta_2, \cdot) = (1, 0, -10)$;
  - $\theta \notin \{\theta_1, \theta_2\}$: $u_R(\theta, \cdot) = (0, 0, -\frac{1}{100})$, $u_S(\theta, \cdot) = (0, 0, -10)$.

  *Commitment:* Set $g(m_{\theta_1}) = \delta_{a_1}$, $g(m_{\theta_2}) = \delta_{a_2}$, and $g(m) = \delta_{a_3}$ for all $m \notin \{m_{\theta_1}, m_{\theta_2}\}$. Since $M^{-1}(m_{\theta_i}) = \{\theta_i\}$ and $0 > -10$, $\theta_1$ sends $m_{\theta_1}$ and $\theta_2$ sends $m_{\theta_2}$, giving $V_{\mathrm{commit}} \ge 10 + 10 - \frac{1}{100} = 19.99$.

  *PBE:* Action $a_3$ is strictly dominated by both $a_1$ and $a_2$ for every $\theta \in \Theta$, so every receiver strategy in any PBE is supported on $\{a_1, a_2\}$. On $m_0 \in M(\theta_1) \cap M(\theta_2)$, write $g(m_0) = p \delta_{a_1} + (1 - p) \delta_{a_2}$; then the equilibrium sender payoffs $U_1, U_2$ of $\theta_1, \theta_2$ satisfy
  $$U_1 + U_2 \ge u_S(\theta_1, g(m_0)) + u_S(\theta_2, g(m_0)) = (1 - p) + p = 1.$$
  On $\{a_1, a_2\}$, $u_R(\theta_i, g) = \frac{10}{\mu(\theta_i)}(1 - u_S(\theta_i, g))$ for $i \in \{1, 2\}$ and $u_R(\theta, g) = 0$ for $\theta \notin \{\theta_1, \theta_2\}$, so
  $$V_{\mathrm{PBE}} = 10(1 - U_1) + 10(1 - U_2) = 10\bigl(2 - (U_1 + U_2)\bigr) \le 10 < 19.99 \le V_{\mathrm{commit}}.$$
  (For any fixed finite $|A| > 3$, pad every additional action as a strictly dominated copy of $a_3$; for any fixed compact convex $A$ with $|A| \ge 3$, apply the $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ construction below composed with a continuous affine surjection $\psi : A \to [0, 1]$.)

- **For $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ ($A = [0, 1]$):** Define $v(\theta_1) = \frac{2}{5}, b(\theta_1) = \frac{3}{5}$; $v(\theta_2) = \frac{3}{5}, b(\theta_2) = \frac{2}{5}$; and $v(\theta) = b(\theta) = \frac{1}{2}$ for all $\theta \notin \{\theta_1, \theta_2\}$.

  *Commitment:* On every singleton message $m_\theta$ ($\theta \in \Theta_C$), set $g(m_\theta) = \delta_{v(\theta)}$; on every non-singleton message $m \in E_C$, set $g(m) = \delta_0$; and on every message $m \in E \setminus E_C$, set $g(m) = \delta_{\frac{1}{2}}$ (since $v(\theta) = b(\theta) = \frac{1}{2}$ for all $\theta \notin \{\theta_1, \theta_2\}$). Because $|v(\theta) - b(\theta)| \le \frac{1}{5} < \frac{2}{5} \le |0 - b(\theta)|$ for every $\theta \in \Theta_C$, every $\theta \in \Theta_C$ strictly prefers $m_\theta$ and every $\theta \notin \Theta_C$ receives $\frac{1}{2} = v(\theta)$, giving $V_{\mathrm{commit}} = 0$.

  *PBE:* Since $v(\theta) \in [\frac{2}{5}, \frac{3}{5}]$ for every $\theta \in \Theta$, every receiver best response in any PBE is deterministic with $a(m) = \mathbb{E}[v(\theta) \mid m] \in [\frac{2}{5}, \frac{3}{5}]$. Let $a_0 := a(m_0) \in [\frac{2}{5}, \frac{3}{5}]$. Because $m_0 \in M(\theta_1) \cap M(\theta_2)$ and $a(m) \in [\frac{2}{5}, \frac{3}{5}]$ for all $m$, every message $m$ sent by $\theta_1$ ($b(\theta_1) = \frac{3}{5}$) must satisfy $a(m) \ge a_0$ (hence $a(m) - v(\theta_1) \ge a_0 - \frac{2}{5}$), and every message $m$ sent by $\theta_2$ ($b(\theta_2) = \frac{2}{5}$) must satisfy $a(m) \le a_0$ (hence $v(\theta_2) - a(m) \ge \frac{3}{5} - a_0$). Therefore
  $$-V_{\mathrm{PBE}} \ge \mu(\theta_1)\Bigl(a_0 - \frac{2}{5}\Bigr)^2 + \mu(\theta_2)\Bigl(\frac{3}{5} - a_0\Bigr)^2 \ge \min_{x \in [\frac{2}{5}, \frac{3}{5}]} \left[\mu(\theta_1)\Bigl(x - \frac{2}{5}\Bigr)^2 + \mu(\theta_2)\Bigl(\frac{3}{5} - x\Bigr)^2\right] = \frac{1}{25}\frac{\mu(\theta_1)\mu(\theta_2)}{\mu(\theta_1) + \mu(\theta_2)} > 0 = -V_{\mathrm{commit}}.$$

This completes the proof of Theorem 3. $\square$

---

### 4.6. Proof of Proposition 4 (Pure-Sender PBE vs. Mixed PBE in Regime I)

1. *(Failure on normal structures)* Write $w(\theta) := \mu(\theta) v(\theta)$.
   - On the 3-type normal structure $\mathcal{F}_3 = \{\{0\}, \{0, 1\}, \{0, 2\}\}$ (normal because $M^{-1}(\{0\}) = \{0\}$, $M^{-1}(\{0, 1\}) = \{0, 1\}$, $M^{-1}(\{0, 2\}) = \{0, 2\}$) with $w = (-10, \frac{11}{2}, \frac{11}{2})$, accepting $S^* = \{\{0, 1\}, \{0, 2\}\}$ achieves $V_{\mathrm{commit}} = -10 + \frac{11}{2} + \frac{11}{2} = 1$, which is achieved by the mixed PBE where type $0$ splits $\frac{1}{2}, \frac{1}{2}$ between $\{0, 1\}$ and $\{0, 2\}$ (each posterior sum is $+\frac{1}{2} > 0$). In any pure-sender strategy $\sigma$, type $1$ must send $\{0, 1\}$ and type $2$ must send $\{0, 2\}$. If type $0$ sends $\{0, 1\}$, then $\{0, 1\}$ has sum $-\frac{9}{2} < 0$ (rejected, $p = 0$) while $\{0, 2\}$ has sum $+\frac{11}{2} > 0$ (accepted, $p = 1$), so type $0$ strictly deviates to $\{0, 2\}$. Symmetrically, type $0$ cannot send $\{0, 2\}$. If type $0$ sends $\{0\}$, $\{0\}$ is rejected ($-10 < 0$) while both $\{0, 1\}$ and $\{0, 2\}$ are accepted ($+\frac{11}{2} > 0$), so type $0$ deviates. Hence no pure-sender PBE exists.
   - On the 4-type normal structure with grand message $\mathcal{F}_4 = \{\{0\}, \{0, 1\}, \{0, 2\}, \{0, 1, 2, 3\}\}$ with $w = (-10, \frac{11}{2}, \frac{11}{2}, -10)$, accepting $S^* = \{\{0, 1\}, \{0, 2\}\}$ yields $V_{\mathrm{commit}} = V_{\mathrm{PBE}} = 1$ (type $0$ mixes $\frac{1}{2}, \frac{1}{2}$; type $3$ sends $\{0, 1, 2, 3\}$, rejected). Observe that no nonempty subset of $w = (-10, \frac{11}{2}, \frac{11}{2}, -10)$ sums to $0$, so in **any** pure-sender PBE (allowing arbitrary mixed receiver strategies $p : E \to [0, 1]$), every on-path message $m$ has strictly positive or strictly negative total weight and therefore deterministic receiver best response $p(m) \in \{0, 1\}$; meanwhile any off-path $p(m) > 0$ only tightens sender IC. Let $S := \{m \in E : p(m) = 1\}$ be the accepted set (and notice that no type can earn $p \in (0, 1)$ on-path). If $\{0, 1, 2, 3\} \in S$, every type earns $1$ on-path so total receiver payoff is $-9 < 0$ (impossible since every on-path message in PBE has nonnegative expected receiver payoff); if $\{0, 1\} \in S$ and $\{0, 2\} \in S$, the same argument as above shows type $0$ cannot choose purely between $\{0, 1\}$ and $\{0, 2\}$ without making its chosen message negative; if only one of $\{0, 1\}, \{0, 2\}$ is in $S$, type $0$ must send it, giving sum $-\frac{9}{2} < 0$, impossible. Hence every on-path message is rejected ($p(m) = 0$) in every pure-sender PBE (for instance, all types send $\{0, 1, 2, 3\}$, sum $-9 < 0$), giving $V_{\mathrm{pure\text{-}PBE}} = 0 < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.

2. *(Sufficiency of laminarity)* Let $(\Theta, E, M)$ be laminar and let $S^* \subseteq E$ maximize $\sum_{\theta \in T(S)} w(\theta)$ where $T(S) := \bigcup_{m \in S} M^{-1}(m)$ and $T^* := T(S^*)$. Replace $S^*$ by $S_{\mathrm{acc}} := \{m \in E : M^{-1}(m) \subseteq T^*\}$ (which leaves $T(S_{\mathrm{acc}}) = T^*$ unchanged). Let $\mathcal{M}_{\mathrm{in}} \subseteq S_{\mathrm{acc}}$ consist of one message for each inclusion-maximal set in $\{M^{-1}(m) : m \in S_{\mathrm{acc}}\}$. By laminarity, the supports $\{M^{-1}(m)\}_{m \in \mathcal{M}_{\mathrm{in}}}$ are pairwise disjoint and partition $T^*$. Moreover, for each $m \in \mathcal{M}_{\mathrm{in}}$, removing $\{m' \in S_{\mathrm{acc}} : M^{-1}(m') \subseteq M^{-1}(m)\}$ from $S_{\mathrm{acc}}$ removes exactly $M^{-1}(m)$ from $T^*$; by optimality of $S^*$, $w(M^{-1}(m)) \ge 0$.

   Similarly, for every $m \in E \setminus S_{\mathrm{acc}}$, let $R(m) := M^{-1}(m) \setminus T^* \neq \emptyset$. Because $\mathcal{F}$ is laminar, $\{R(m) : m \in E \setminus S_{\mathrm{acc}}\}$ is also laminar: if $R(m) \cap R(m') \neq \emptyset$, then $M^{-1}(m) \cap M^{-1}(m') \neq \emptyset$, so $M^{-1}(m)$ and $M^{-1}(m')$ are nested, hence $R(m)$ and $R(m')$ are nested. Let $\mathcal{M}_{\mathrm{out}} \subseteq E \setminus S_{\mathrm{acc}}$ select one message for each inclusion-maximal set in $\{R(m) : m \in E \setminus S_{\mathrm{acc}}\}$. Then $\{R(m)\}_{m \in \mathcal{M}_{\mathrm{out}}}$ are pairwise disjoint and partition $\Theta \setminus T^*$. For each $m \in \mathcal{M}_{\mathrm{out}}$, adding $m$ to $S_{\mathrm{acc}}$ expands $T^*$ by precisely $R(m)$; by optimality of $S^*$, $w(R(m)) \le 0$.

   Define the pure sender strategy $\sigma$ by assigning each $\theta \in T^*$ to the unique $m \in \mathcal{M}_{\mathrm{in}}$ with $\theta \in M^{-1}(m)$, and each $\theta \in \Theta \setminus T^*$ to the unique $m \in \mathcal{M}_{\mathrm{out}}$ with $\theta \in R(m)$. Set $p(m) = 1$ for $m \in S_{\mathrm{acc}}$ and $p(m) = 0$ for $m \notin S_{\mathrm{acc}}$. Every on-path $m \in \mathcal{M}_{\mathrm{in}}$ has weight $w(M^{-1}(m)) \ge 0$, and every on-path $m \in \mathcal{M}_{\mathrm{out}}$ has weight $w(R(m)) \le 0$. For off-path $m \in S_{\mathrm{acc}}$, if $\max_{\theta \in M^{-1}(m)} w(\theta) < 0$ we can simply set $p(m) = 0$ (no type in $T^*$ sends $m$ and all types in $M^{-1}(m)$ already receive $1$ via $\mathcal{M}_{\mathrm{in}}$); similarly, for off-path $m \notin S_{\mathrm{acc}}$, if $\min_{\theta \in M^{-1}(m)} w(\theta) > 0$ then adding $m$ to $S_{\mathrm{acc}}$ would add only strictly positive types, contradicting optimality of $S^*$. Thus $(\sigma, p, \beta)$ is a pure-sender PBE achieving $V_{\mathrm{commit}}$. $\square$

---

## 5. Exact Computational Verification Receipts

All results above were independently verified with exact rational arithmetic (`fractions.Fraction`) via verify.py (run under `/Users/joshuapurtell/.local/share/mise/installs/python/3.12/bin/python3`, exit code `0`):

- **Exact combinatorial hierarchy counts:**
  - $|\Theta| = 2$: $4$ total non-isomorphic covering deduplicated structures ($4$ Normal, $4$ Laminar, $3$ satisfying $\mathsf{(C_{\mathrm{SI}})}$, $2$ satisfying $\mathsf{(C_{\mathrm{all}})}$).
  - $|\Theta| = 3$: $34$ total non-isomorphic covering deduplicated structures ($22$ Normal, $14$ Laminar, $10$ satisfying $\mathsf{(C_{\mathrm{SI}})}$, $3$ satisfying $\mathsf{(C_{\mathrm{all}})}$), verifying $\mathsf{(C_{\mathrm{all}})} \subsetneq \mathsf{(C_{\mathrm{SI}})} \subsetneq \mathrm{Normal} \subsetneq \mathsf{(U)}$.
- **Theorem 1 (Regime I exact rational PBE witnesses on non-normal structures):**
  - `432/432` exact rational PBEs verified across all $12$ non-normal $|\Theta| = 3$ structures for bidirectional binary acceptance ($s(\theta) \in \{-1, 0, +1\}$).
  - `216/216` exact rational PBEs verified across all $12$ non-normal $|\Theta| = 3$ structures for 1D quadratic loss with bidirectional linear sender ($s(\theta) \in \{-1, 0, +1\}$), reconstructed via exact rational PAV isotonic regression and `sympy` exact rational linear algebra.
  - `60/60` exact rational PBEs verified on non-normal $|\Theta| \in \{4, 5\}$ structures ($C_4$, $K_4$-edges, 3-uniform hypergraph on $4$ vertices, 3-leaf star, $C_5$).
  - Non-smooth kinked concave $u_R$ (interior kink $c = \frac{1}{2}$) and boundary optimum ($c = 0$) verified exactly in `fractions.Fraction`.
- **Theorem 2 (Regime II exact characterization $\mathsf{(C_{\mathrm{SI}})}$):**
  - `410/410` exact rational strict gaps $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$ verified across all five preference classes ($\mathcal{U}_{\mathrm{SI}}$, $\mathcal{U}_{\mathrm{multi\text{-}proj}}$, $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$, $\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$, $\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$), all non-$\mathsf{(C_{\mathrm{SI}})}$ structures on $|\Theta| = 2, 3$, five rich $|\Theta| \in \{4, 5\}$ structures (including normal non-$\mathsf{(C_{\mathrm{SI}})}$ and clone structures), and duplicate-message cheap-talk structures, under multiple non-uniform full-support rational priors.
  - `39/39` exact first-best / component-wise rational PBEs verified across all $\mathsf{(C_{\mathrm{SI}})}$ structures on $|\Theta| = 2, 3$.
- **Theorem 3 (Regime III exact characterization $\mathsf{(C_{\mathrm{all}})}$):**
  - `99/99` exact rational strict gaps verified for both $\mathcal{U}_{\mathrm{all}}$ and $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ across all non-$\mathsf{(C_{\mathrm{all}})}$ structures on $|\Theta| = 2, 3$ and multiple non-uniform priors.
- **Proposition 4 (Pure-sender PBE vs. mixed PBE):**
  - Exact separation on normal $\mathcal{F}_3$ ($V_{\mathrm{pure\text{-}PBE}} = -\infty < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$) and normal + grand-message $\mathcal{F}_4$ ($V_{\mathrm{pure\text{-}PBE}} = 0 < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$).
  - `896/896` exact constructive pure-sender PBEs verified across all $14$ laminar $|\Theta| = 3$ structures.

---

## 6. Scope, Literature Context, and Open Directions

- **Relation to prior literature.** Glazer and Rubinstein (2004, 2006) established zero value of commitment in binary persuasion games with state-independent senders, and Sher (2011, *Games and Economic Behavior* 71(2), 409–419) identified concavity of $u_R$ in state-independent $u_S$ as the driving condition. Theorem 1 extends Sher's theorem to *bidirectional state-dependent* affine-index sender preferences ($s(\theta) \in \mathbb{R}$, including $s(\theta) = 0$) and all binary-action games ($|A| = 2$) with arbitrary $(u_S, u_R)$, without requiring normality. Hart, Kremer, and Perry (2017) introduced *truth-leaning* equilibria under normality for 1D evidence games; our trichotomy shows that in single-sender games with unrestricted PBE, normality is neither needed in Regime I nor sufficient in Regimes II–III (where commitment's extra power comes from separating types across payoff-equivalent actions, burning utility on dominated actions, exploiting non-concavity/risk-aversion differences, or deterring deviations via off-path actions outside the best-response correspondence).
- **Open directions beyond `FE-326`'s single-sender scope:**
  1. *Multi-sender evidence games ($N \ge 2$ senders):* In multi-agent allocation mechanisms with independent private evidence (Ben-Porath, Dekel, and Lipman 2019), cross-agent coupling creates a genuinely distinct strategic channel where normality of individual evidence correspondences matters even for linear allocation utilities; characterizing non-normal multi-sender correspondences remains open.
  2. *Exact hypergraph characterization of pure-sender PBE in Regime I:* Proposition 4 shows that laminarity is sufficient and normality (even with a grand message) is insufficient for $V_{\mathrm{pure\text{-}PBE}} = V_{\mathrm{commit}}$ in binary acceptance. However, certain non-laminar structures (such as the 3-uniform complete hypergraph on $4$ types) still satisfy $V_{\mathrm{pure\text{-}PBE}} = V_{\mathrm{commit}}$ because any non-message union contains no essential negative type; a complete forbidden-subhypergraph characterization of pure-sender PBE equivalence in Regime I remains an attractive combinatorial question.
  3. *Instance-level (fixed-utility) equivalence:* Theorems 1–3 characterize universal equivalence across a preference class $\mathcal{U}$ as a function of $(\Theta, E, M)$. For a single fixed preference profile $(u_S, u_R) \in \mathcal{U} \setminus \mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$, characterizing the subset of priors $\mu$ where $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ depends on the specific payoff geometry rather than solely on $G_M$.
