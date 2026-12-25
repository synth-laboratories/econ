# FE-326 Independent Blind Reader Response

---

## Question 1: Primitives, Combinatorial Hierarchy, Witnesses, and the Three-Regime Trichotomy

### 1.1 Game Primitives and Value Definitions

A finite verifiable-disclosure (evidence) game between one informed sender ($S$) and one uninformed receiver ($R$) consists of:
- A finite nonempty **type space** $\Theta$.
- A **full-support prior** $\mu \in \Delta^\circ(\Theta) := \{\mu \in \Delta(\Theta) : \mu(\theta) > 0\;\forall\theta \in \Theta\}$.
- A finite set of verifiable **messages** $E$ and a **message correspondence** $M : \Theta \rightrightarrows E$ with nonempty values $M(\theta) \subseteq E$ for all $\theta \in \Theta$, inducing feasible type supports
  $$M^{-1}(m) := \{\theta \in \Theta : m \in M(\theta)\}.$$
  Without loss of generality (and as required for admissible PBE beliefs to exist at every message), $E$ is restricted to **effective messages**, meaning $E = \bigcup_{\theta \in \Theta} M(\theta)$, so $M^{-1}(m) \neq \emptyset$ for every $m \in E$. Duplicate messages ($M^{-1}(m_1) = M^{-1}(m_2)$ for $m_1 \neq m_2$) and disconnected components are permitted.
- An **action space** $A$, which is either finite or compact convex.
- Continuous **utility functions** $u_S, u_R : \Theta \times A \to \mathbb{R}$, extended linearly to Borel probability measures $\nu \in \Delta(A)$ via $\mathbb{E}_{a \sim \nu}[u_i(\theta, a)]$.

**Commitment value ($V_{\mathrm{commit}}$).** Under receiver commitment, the receiver commits to a mapping $g : E \to \Delta(A)$, and each type $\theta \in \Theta$ plays a best response $\sigma(\cdot \mid \theta) \in \Delta(M(\theta))$ supported on $\arg\max_{m \in M(\theta)} \mathbb{E}_{a \sim g(m)}[u_S(\theta, a)]$. The commitment value is the supremum of expected receiver payoff over all such incentive-compatible pairs $(g, \sigma)$:
$$V_{\mathrm{commit}}(\Theta, \mu, M, u_S, u_R) := \sup_{(g, \sigma)} \sum_{\theta \in \Theta} \mu(\theta) \sum_{m \in M(\theta)} \sigma(m \mid \theta)\,\mathbb{E}_{a \sim g(m)}[u_R(\theta, a)].$$

**Perfect Bayesian Equilibrium (PBE) and equilibrium values ($V_{\mathrm{PBE}}$, $V_{\mathrm{pure\text{-}PBE}}$).** Without commitment, a **PBE** is a triple $(\sigma, g, \beta)$ consisting of a sender strategy $\sigma : \Theta \to \Delta(E)$ with $\mathrm{supp}(\sigma(\cdot \mid \theta)) \subseteq M(\theta)$ for all $\theta \in \Theta$, a receiver strategy $g : E \to \Delta(A)$, and admissible beliefs $\beta : E \to \Delta(\Theta)$ satisfying $\mathrm{supp}(\beta(\cdot \mid m)) \subseteq M^{-1}(m)$ for every $m \in E$, such that:
1. *(Bayes' rule on path)* Whenever $p_\sigma(m) := \sum_{\theta' \in \Theta} \mu(\theta')\sigma(m \mid \theta') > 0$,
   $$\beta(\theta \mid m) = \frac{\mu(\theta)\sigma(m \mid \theta)}{p_\sigma(m)} \qquad \forall \theta \in \Theta;$$
2. *(Receiver sequential rationality)* For every $m \in E$,
   $$g(m) \in \arg\max_{\nu \in \Delta(A)} \sum_{\theta \in \Theta} \beta(\theta \mid m)\,\mathbb{E}_{a \sim \nu}[u_R(\theta, a)];$$
3. *(Sender sequential rationality)* For every $\theta \in \Theta$,
   $$\mathrm{supp}(\sigma(\cdot \mid \theta)) \subseteq \arg\max_{m \in M(\theta)} \mathbb{E}_{a \sim g(m)}[u_S(\theta, a)].$$

Then:
- $V_{\mathrm{PBE}}$ is the supremum of expected receiver payoff $\sum_{\theta \in \Theta} \mu(\theta)\sum_{m \in M(\theta)} \sigma(m \mid \theta)\,\mathbb{E}_{g(m)}[u_R(\theta, a)]$ over all PBEs $(\sigma, g, \beta)$.
- $V_{\mathrm{pure\text{-}PBE}}$ is the supremum of expected receiver payoff over all **pure-sender PBEs** (PBEs where $\sigma(\cdot \mid \theta)$ is a point mass $\delta_{m(\theta)}$ for every $\theta \in \Theta$, while $g$ may still randomize), defined as $-\infty$ if no pure-sender PBE exists.

Every pure-sender PBE is a PBE, and every PBE induces an incentive-compatible pair $(g, \sigma)$, giving the general ordering
$$V_{\mathrm{pure\text{-}PBE}} \;\le\; V_{\mathrm{PBE}} \;\le\; V_{\mathrm{commit}}.$$

---

### 1.2 Four Graph-Theoretic Classes and Hierarchy Inclusions

Let $G_M = (\Theta, E, \mathcal{I}_M)$ be the bipartite incidence graph with edge set $\mathcal{I}_M = \{(\theta, m) \in \Theta \times E : m \in M(\theta)\}$, and let $\{C = (\Theta_C, E_C)\}$ be its connected components. Because every $M(\theta)$ and $M^{-1}(m)$ is nonempty, each component satisfies $E_C = \bigcup_{\theta \in \Theta_C} M(\theta)$ and $M^{-1}(m) \subseteq \Theta_C$ for all $m \in E_C$. Let $\mathsf{(U)}$ denote the class of all finite effective evidence structures $(\Theta, E, M)$, and define:
1. **$\mathsf{(C_{\mathrm{all}})}$ (`SatisfiesCall`):** Every connected component $C = (\Theta_C, E_C)$ of $G_M$ satisfies $|\Theta_C| = 1$ or $|E_C| = 1$.
2. **$\mathsf{(C_{\mathrm{SI}})}$ (`SatisfiesCSI`):** Every connected component $C = (\Theta_C, E_C)$ of $G_M$ satisfies $|E_C| = 1$, or every type $\theta \in \Theta_C$ possesses a singleton message $m_\theta \in M(\theta)$ with $M^{-1}(m_\theta) = \{\theta\}$.
3. **$\mathrm{Normal}$ (`IsNormal`):** Every type $\theta \in \Theta$ has a maximal-evidence message $m^*_\theta \in M(\theta)$ such that for all $\theta' \in \Theta$,
   $$m^*_\theta \in M(\theta') \implies M(\theta) \subseteq M(\theta').$$
4. **$\mathrm{Laminar}$ (`IsLaminar`):** For all $m_1, m_2 \in E$,
   $$M^{-1}(m_1) \cap M^{-1}(m_2) \in \{\emptyset,\, M^{-1}(m_1),\, M^{-1}(m_2)\}.$$

**Proof of inclusions $\mathsf{(C_{\mathrm{all}})} \subseteq \mathsf{(C_{\mathrm{SI}})} \subseteq \mathrm{Normal}$:**
- **$\mathsf{(C_{\mathrm{all}})} \subseteq \mathsf{(C_{\mathrm{SI}})}$ (`satisfiesCall_imp_satisfiesCSI`):** Let $C = (\Theta_C, E_C)$ be any connected component of $G_M$. If $|E_C| = 1$, the $\mathsf{(C_{\mathrm{SI}})}$ condition holds immediately for $C$. Otherwise, by $\mathsf{(C_{\mathrm{all}})}$, $|\Theta_C| = 1$, say $\Theta_C = \{\theta\}$. Since $M(\theta) \neq \emptyset$, pick any $m \in M(\theta) \subseteq E_C$. Because $M^{-1}(m) \subseteq \Theta_C = \{\theta\}$ and $\theta \in M^{-1}(m)$, we have $M^{-1}(m) = \{\theta\}$, so $\theta$ has a singleton message. Thus $C$ satisfies $\mathsf{(C_{\mathrm{SI}})}$.
- **$\mathsf{(C_{\mathrm{SI}})} \subseteq \mathrm{Normal}$ (`satisfiesCSI_imp_isNormal`):** Fix any $\theta \in \Theta$ and let $C = (\Theta_C, E_C)$ be its connected component.
  - If $|E_C| = 1$, say $E_C = \{e\}$, then for every $\theta' \in \Theta_C$, $\emptyset \neq M(\theta') \subseteq E_C = \{e\}$ forces $M(\theta') = \{e\}$. Choose $m^*_\theta := e \in M(\theta)$. For any $\theta' \in \Theta$, $e \in M(\theta')$ implies $\theta' \in M^{-1}(e) \subseteq \Theta_C$, so $M(\theta) = \{e\} = M(\theta') \subseteq M(\theta')$.
  - Otherwise, by $\mathsf{(C_{\mathrm{SI}})}$, $\theta$ has a singleton message $m_\theta \in M(\theta)$ with $M^{-1}(m_\theta) = \{\theta\}$. Choose $m^*_\theta := m_\theta$. Then for any $\theta' \in \Theta$, $m_\theta \in M(\theta') \implies \theta' \in M^{-1}(m_\theta) = \{\theta\} \implies \theta' = \theta \implies M(\theta) = M(\theta') \subseteq M(\theta')$.
  Hence $(\Theta, E, M)$ is normal. $\square$

---

### 1.3 Minimal Separating Witnesses for Strictness

The chain $\mathsf{(C_{\mathrm{all}})} \subsetneq \mathsf{(C_{\mathrm{SI}})} \subsetneq \mathrm{Normal} \subsetneq \mathsf{(U)}$ is strict, witnessed by three minimal effective structures:

1. **`exCSI_not_Call` (2-type full disclosure; $\mathsf{(C_{\mathrm{SI}})} \setminus \mathsf{(C_{\mathrm{all}})}$):**
   - $\Theta = \{0, 1\}$, $E = \{0, 1, 2\}$, $M(0) = \{0, 2\}$, $M(1) = \{1, 2\}$.
   - Supports: $M^{-1}(0) = \{0\}$, $M^{-1}(1) = \{1\}$, $M^{-1}(2) = \{0, 1\}$ (all nonempty, so effective).
   - Single connected component $C = (\{0, 1\}, \{0, 1, 2\})$ via shared message $2$.
   - **In $\mathsf{(C_{\mathrm{SI}})}$:** Type $0$ has singleton message $0$ ($M^{-1}(0) = \{0\}$) and type $1$ has singleton message $1$ ($M^{-1}(1) = \{1\}$).
   - **Not in $\mathsf{(C_{\mathrm{all}})}$:** $|\Theta_C| = 2 > 1$ and $|E_C| = 3 > 1$.

2. **`exNormal_not_CSI` (2-type Dye; $\mathrm{Normal} \setminus \mathsf{(C_{\mathrm{SI}})}$):**
   - $\Theta = \{0, 1\}$, $E = \{0, 1\}$, $M(0) = \{0, 1\}$, $M(1) = \{1\}$.
   - Supports: $M^{-1}(0) = \{0\}$, $M^{-1}(1) = \{0, 1\}$ (effective).
   - Single connected component $C = (\{0, 1\}, \{0, 1\})$.
   - **In $\mathrm{Normal}$:** For type $0$, take $m^*_0 = 0$ ($0 \in M(\theta') \implies \theta' = 0 \implies M(0) \subseteq M(0)$). For type $1$, take $m^*_1 = 1$ ($M(1) = \{1\} \subseteq M(0), M(1)$).
   - **Not in $\mathsf{(C_{\mathrm{SI}})}$:** $|E_C| = 2 > 1$, yet type $1$'s sole message $1$ satisfies $M^{-1}(1) = \{0, 1\}$, so type $1$ has no singleton message. *(2-message cheap talk $M(0) = M(1) = \{0, 1\}$ is another witness in $\mathrm{Normal} \setminus \mathsf{(C_{\mathrm{SI}})}$.)*

3. **`exAll_not_Normal` (3-type minimal non-normal; $\mathsf{(U)} \setminus \mathrm{Normal}$):**
   - $\Theta = \{0, 1, 2\}$, $E = \{0, 1\}$, $M(0) = \{0, 1\}$, $M(1) = \{0\}$, $M(2) = \{1\}$.
   - Supports: $M^{-1}(0) = \{0, 1\}$, $M^{-1}(1) = \{0, 2\}$ (effective, hence in $\mathsf{(U)}$).
   - **Not in $\mathrm{Normal}$:** Consider type $0$, whose feasible messages are $M(0) = \{0, 1\}$. If $m^*_0 = 0$, then $0 \in M(1)$ while $M(0) = \{0, 1\} \not\subseteq \{0\} = M(1)$; if $m^*_0 = 1$, then $1 \in M(2)$ while $M(0) = \{0, 1\} \not\subseteq \{1\} = M(2)$. Thus type $0$ has no maximal-evidence message.

*(For $|\Theta| = 2$ and $|\Theta| = 3$, deduplicated non-isomorphic counts across $(\mathsf{(C_{\mathrm{all}})}, \mathsf{(C_{\mathrm{SI}})}, \mathrm{Normal}, \mathsf{(U)})$ are $(2, 3, 4, 4)$ and $(3, 10, 22, 34)$, respectively; Laminar counts are $4$ and $14$.)*

---

### 1.4 Summary of the Three-Regime Trichotomy (`FE326.fe326_main`)

For full-support priors $\mu \in \Delta^\circ(\Theta)$, the zero-value-of-commitment question $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ partitions preference classes into three sharp regimes—showing that **normality is neither necessary in Regime I nor sufficient in Regimes II and III**:

| Regime | Preference Class $\mathcal{U}$ | Exact N&S Condition | Prior Invariance ($\forall \mu \iff \exists \mu$) | Status of Normality |
| :--- | :--- | :--- | :---: | :--- |
| **I** | $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ (all $|A|=2$ with arbitrary $u_S, u_R$; 1D compact-interval concave $u_R$ with bidirectional linear $u_S(\theta, a) = s(\theta)a + c(\theta)$; finite concave-slope actions) | **$\mathsf{(U)}$** (all finite effective $(\Theta, E, M)$) | Yes (trivial) | **Not necessary** (Theorem 1; for pure-sender PBE, Prop. 4 shows normality fails while laminarity suffices) |
| **II** | $\mathcal{U}_{\mathrm{SI}}$ ($|A| \ge 3$), $\mathcal{U}_{\mathrm{multi\text{-}proj}}$, $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$ ($d \ge 2$), $\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$, $\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$ | **$\mathsf{(C_{\mathrm{SI}})}$** | Yes | **Not sufficient** ($\mathsf{(C_{\mathrm{SI}})} \subsetneq \mathrm{Normal}$; Theorem 2) |
| **III** | $\mathcal{U}_{\mathrm{all}}$ ($|A| \ge 3$), $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ ($A = [0, 1]$) | **$\mathsf{(C_{\mathrm{all}})}$** | Yes | **Not sufficient** ($\mathsf{(C_{\mathrm{all}})} \subsetneq \mathsf{(C_{\mathrm{SI}})} \subsetneq \mathrm{Normal}$; Theorem 3) |

---

## Question 2: Regime I ($\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$), Corollary 1.1, and Proof of Theorem 1

### 2.1 Definition of $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ (`InRegime1`) and Verification of Corollary 1.1

A preference structure $(A, u_S, u_R)$ belongs to $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ (`InRegime1`) if there exist a bounded measurable index $\phi : A \to I := [\underline{\phi}, \overline{\phi}]$ ($\underline{\phi} \le \overline{\phi}$), constants $s(\theta), c(\theta) \in \mathbb{R}$ for each $\theta \in \Theta$, continuous concave functions $h_\theta : I \to \mathbb{R}$, and a section $\gamma : I \to \Delta(A)$ such that for all $\theta \in \Theta$, $a \in A$, and $x \in I$:
1. *(Bidirectional affine sender)* $u_S(\theta, a) = s(\theta)\phi(a) + c(\theta)$ (simultaneously allowing $s(\theta) > 0$, $s(\theta) < 0$, and $s(\theta) = 0$);
2. *(Common section)* $\mathbb{E}_{a \sim \gamma(x)}[\phi(a)] = x$ and $\mathbb{E}_{a \sim \gamma(x)}[u_R(\theta, a)] = h_\theta(x)$;
3. *(Concave upper bound)* $u_R(\theta, a) \le h_\theta(\phi(a))$, with $u_R(\theta, \cdot)$ bounded measurable.

**Verification of Corollary 1.1:**
1. **Arbitrary binary-action games (`theorem1_binary_arbitrary`):** Let $A = \{a_0, a_1\}$ with completely arbitrary state-dependent $u_S, u_R : \Theta \times A \to \mathbb{R}$. Set $I = [0, 1]$, $\phi(a_0) = 0$, $\phi(a_1) = 1$, $s(\theta) = u_S(\theta, a_1) - u_S(\theta, a_0)$, $c(\theta) = u_S(\theta, a_0)$, $\gamma(x) = (1 - x)\delta_{a_0} + x\delta_{a_1} \in \Delta(A)$, and $h_\theta(x) = (1 - x)u_R(\theta, a_0) + x u_R(\theta, a_1)$.
   - (1) $s(\theta)\phi(a_0) + c(\theta) = u_S(\theta, a_0)$ and $s(\theta)\phi(a_1) + c(\theta) = u_S(\theta, a_1)$.
   - (2) $\mathbb{E}_{\gamma(x)}[\phi(a)] = (1-x)\cdot 0 + x\cdot 1 = x$, and $\mathbb{E}_{\gamma(x)}[u_R(\theta, a)] = (1-x)u_R(\theta, a_0) + x u_R(\theta, a_1) = h_\theta(x)$, where $h_\theta$ is affine hence continuous and concave on $[0, 1]$.
   - (3) $u_R(\theta, a_0) = h_\theta(0) = h_\theta(\phi(a_0))$ and $u_R(\theta, a_1) = h_\theta(1) = h_\theta(\phi(a_1))$.
2. **1D compact-interval concave-receiver games (`theorem1_1D_interval_concave`):** Let $A = [\underline{a}, \overline{a}]$, $u_S(\theta, a) = s(\theta)a + c(\theta)$ with arbitrary signs of $s(\theta)$, and $u_R(\theta, \cdot)$ continuous and concave on $A$. Set $I = A$, $\phi(a) = a$, $\gamma(x) = \delta_x$, and $h_\theta = u_R(\theta, \cdot)$.
   - (1) holds verbatim;
   - (2) $\mathbb{E}_{\delta_x}[\phi(a)] = x$ and $\mathbb{E}_{\delta_x}[u_R(\theta, a)] = u_R(\theta, x) = h_\theta(x)$ with $h_\theta$ continuous concave;
   - (3) $u_R(\theta, a) = h_\theta(\phi(a))$ with equality.
3. *(Also included in Corollary 1.1: Finite concave-slope actions)* For $A = \{a_0, \dots, a_K\}$ with $\phi(a_0) < \dots < \phi(a_K)$, $u_S(\theta, a) = s(\theta)\phi(a) + c(\theta)$, and nonincreasing discrete slopes $\frac{u_R(\theta, a_{k+1}) - u_R(\theta, a_k)}{\phi(a_{k+1}) - \phi(a_k)}$, taking $h_\theta$ to be the piecewise-linear interpolant through $\{(\phi(a_k), u_R(\theta, a_k))\}$ (continuous and concave) and $\gamma(x)$ to be the unique convex combination of adjacent endpoints $\{a_k, a_{k+1}\}$ with $\mathbb{E}_{\gamma(x)}[\phi(a)] = x$ satisfies (1)–(3).

---

### 2.2 Full Four-Step Proof of Theorem 1 (`theorem1_regime1_universal`)

**Theorem 1.** *For every finite effective $(\Theta, E, M)$, every $\mu \in \Delta^\circ(\Theta)$, and every $(A, u_S, u_R) \in \mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$, there exists a PBE achieving $V_{\mathrm{commit}}$, so $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.*

#### Step 0: 1D Reduction (via Jensen's Inequality) and PBE Lifting (via $\gamma$)

Consider the auxiliary 1D game on $I = [\underline{\phi}, \overline{\phi}]$ with utilities $\tilde{u}_S(\theta, x) := s(\theta)x + c(\theta)$ and $\tilde{u}_R(\theta, x) := h_\theta(x)$.
- **Degenerate case ($\underline{\phi} = \overline{\phi}$):** Let $I = \{x_0\}$. Every $\nu \in \Delta(A)$ satisfies $\mathbb{E}_\nu[\phi(a)] = x_0$, so every sender type is indifferent across all $m \in M(\theta)$, and by (3) $\mathbb{E}_\nu[u_R(\theta, a)] \le h_\theta(x_0) = \mathbb{E}_{\gamma(x_0)}[u_R(\theta, a)]$. Setting $g(m) := \gamma(x_0)$ for all $m \in E$ with any feasible $\sigma$ and Bayes/admissible beliefs gives a PBE achieving $\sum_\theta \mu(\theta) h_\theta(x_0) \ge V_{\mathrm{commit}}$. Hence assume $\underline{\phi} < \overline{\phi}$.
- **Commitment reduction:** For any incentive-compatible commitment profile $(g, \sigma)$ on $A$, define the deterministic 1D policy $x(m) := \mathbb{E}_{a \sim g(m)}[\phi(a)] \in I$. By (1) and linearity of expectation,
  $$\mathbb{E}_{g(m)}[u_S(\theta, a)] = s(\theta)\,\mathbb{E}_{g(m)}[\phi(a)] + c(\theta) = s(\theta)x(m) + c(\theta) = \tilde{u}_S(\theta, x(m)),$$
  so $\sigma$ remains a sender best response to $\delta_x$ in the 1D game. By (3) and Jensen's inequality for the continuous concave function $h_\theta$,
  $$\mathbb{E}_{g(m)}[u_R(\theta, a)] \;\le\; \mathbb{E}_{g(m)}[h_\theta(\phi(a))] \;\le\; h_\theta\bigl(\mathbb{E}_{g(m)}[\phi(a)]\bigr) = h_\theta(x(m)).$$
  Conversely, any deterministic 1D policy $x : E \to I$ lifts to $g(m) := \gamma(x(m))$ with identical sender and receiver payoffs by (1)–(2). Hence $V_{\mathrm{commit}} = \tilde{V}_{\mathrm{commit}}^{\mathrm{det}} = \tilde{V}_{\mathrm{commit}}$.
- **PBE lifting:** Suppose $(\sigma, \delta_{x^*}, \beta)$ is a deterministic-receiver PBE of the 1D game achieving $\tilde{V}_{\mathrm{commit}}$. Define $g(m) := \gamma(x^*(m)) \in \Delta(A)$. Then $(\sigma, g, \beta)$ is a PBE on $A$ attaining $V_{\mathrm{commit}}$:
  - Bayes' rule on path and belief admissibility depend only on $(\sigma, \beta)$, so they carry over directly.
  - *Sender IC:* By (1)–(2), $\mathbb{E}_{g(m)}[u_S(\theta, a)] = s(\theta)x^*(m) + c(\theta) = \tilde{u}_S(\theta, x^*(m))$, so $\mathrm{supp}(\sigma(\cdot \mid \theta))$ remains sender-optimal.
  - *Receiver sequential rationality:* For every $m \in E$ and every $\nu \in \Delta(A)$, setting $\bar{x} := \mathbb{E}_\nu[\phi(a)] \in I$, (3), Jensen's inequality, 1D receiver optimality of $x^*(m)$, and (2) yield
    $$\sum_\theta \beta(\theta \mid m)\,\mathbb{E}_\nu[u_R(\theta, a)] \;\le\; \sum_\theta \beta(\theta \mid m)\,h_\theta(\bar{x}) \;\le\; \sum_\theta \beta(\theta \mid m)\,h_\theta(x^*(m)) \;=\; \sum_\theta \beta(\theta \mid m)\,\mathbb{E}_{g(m)}[u_R(\theta, a)].$$
  - *Payoff:* By (2), receiver expected payoff equals $\sum_\theta \mu(\theta)\sum_m \sigma(m \mid \theta)h_\theta(x^*(m)) = \tilde{V}_{\mathrm{commit}} = V_{\mathrm{commit}}$.

Thus we reduce without loss of generality to $A = [\underline{a}, \overline{a}]$ ($\underline{a} < \overline{a}$), $u_S(\theta, a) = s(\theta)a + c(\theta)$, and continuous concave $u_R(\theta, \cdot)$.

#### Step 1: Deterministic Commitment Optimum $a^*$

Applying Step 0 to the 1D game itself shows deterministic policies $a \in [\underline{a}, \overline{a}]^E$ attain $V_{\mathrm{commit}}$. Partition $\Theta = \Theta_+ \sqcup \Theta_- \sqcup \Theta_0$ by $\mathrm{sgn}(s(\theta))$:
$$\Theta_+ := \{\theta : s(\theta) > 0\}, \qquad \Theta_- := \{\theta : s(\theta) < 0\}, \qquad \Theta_0 := \{\theta : s(\theta) = 0\}.$$
Under a deterministic policy $a : E \to [\underline{a}, \overline{a}]$:
- Each $\theta \in \Theta_+$ best-responds only on $\arg\max_{m \in M(\theta)} a(m)$, inducing the unique action $\max_{M(\theta)} a$.
- Each $\theta \in \Theta_-$ best-responds only on $\arg\min_{m \in M(\theta)} a(m)$, inducing the unique action $\min_{M(\theta)} a$.
- Each $\theta \in \Theta_0$ is indifferent across all $m \in M(\theta)$, so the receiver-preferred sender best response yields $\max_{m \in M(\theta)} u_R(\theta, a(m))$.

Thus the highest receiver payoff attainable under deterministic $a$ is
$$F(a) := \sum_{\theta \in \Theta_+} \mu(\theta) u_R\Bigl(\theta, \max_{m \in M(\theta)} a(m)\Bigr) + \sum_{\theta \in \Theta_-} \mu(\theta) u_R\Bigl(\theta, \min_{m \in M(\theta)} a(m)\Bigr) + \sum_{\theta \in \Theta_0} \mu(\theta) \max_{m \in M(\theta)} u_R(\theta, a(m)).$$
Since $u_R(\theta, \cdot)$, $\max$, and $\min$ are continuous, $F$ is continuous on the compact cube $[\underline{a}, \overline{a}]^E$ and therefore attains its global maximum at some $a^* \in [\underline{a}, \overline{a}]^E$ with $F(a^*) = V_{\mathrm{commit}}$.

#### Step 2: Credible Range and Clamping (Lemmas 1.1 & 1.2)

For each $\theta \in \Theta$, concavity and continuity of $u_R(\theta, \cdot)$ imply that $P(\theta) := \arg\max_{a \in [\underline{a}, \overline{a}]} u_R(\theta, a) = [\underline{p}(\theta), \overline{p}(\theta)]$ is a nonempty compact interval, with $u_R(\theta, \cdot)$ nondecreasing on $[\underline{a}, \underline{p}(\theta)]$ and nonincreasing on $[\overline{p}(\theta), \overline{a}]$. For each $m \in E$ (using $M^{-1}(m) \neq \emptyset$), define
$$\underline{r}(m) := \min_{\theta \in M^{-1}(m)} \underline{p}(\theta), \qquad \overline{r}(m) := \max_{\theta \in M^{-1}(m)} \overline{p}(\theta).$$

- **Lemma 1.1 (Credible-Range Realizability):** *Every $c \in [\underline{r}(m), \overline{r}(m)]$ is receiver-optimal under some admissible belief $\beta \in \Delta(M^{-1}(m))$.*
  - *Proof.* Pick $\theta_{\min}, \theta_{\max} \in M^{-1}(m)$ attaining $\underline{r}(m) = \underline{p}(\theta_{\min})$ and $\overline{r}(m) = \overline{p}(\theta_{\max})$. If $c \in P(\theta_{\min})$ (resp. $c \in P(\theta_{\max})$), set $\beta := \delta_{\theta_{\min}}$ (resp. $\delta_{\theta_{\max}}$). Otherwise $\underline{a} \le \overline{p}(\theta_{\min}) < c < \underline{p}(\theta_{\max}) \le \overline{a}$, so $c \in (\underline{a}, \overline{a})$ is strictly interior. Every concave supergradient $d_1 \in \partial u_R(\theta_{\min}, c) = [D^+ u_R(\theta_{\min}, c), D^- u_R(\theta_{\min}, c)]$ satisfies
    $$u_R(\theta_{\min}, \overline{p}(\theta_{\min})) \le u_R(\theta_{\min}, c) + d_1(\overline{p}(\theta_{\min}) - c)$$
    with $u_R(\theta_{\min}, \overline{p}(\theta_{\min})) > u_R(\theta_{\min}, c)$ and $\overline{p}(\theta_{\min}) - c < 0$, forcing $d_1 \le D^- u_R(\theta_{\min}, c) < 0$. Symmetrically, every $d_2 \in \partial u_R(\theta_{\max}, c)$ satisfies $d_2 \ge D^+ u_R(\theta_{\max}, c) > 0$. Setting $\lambda := \frac{-d_1}{d_2 - d_1} \in (0, 1)$ and $\beta := (1 - \lambda)\delta_{\theta_{\min}} + \lambda\delta_{\theta_{\max}} \in \Delta(M^{-1}(m))$ gives $(1-\lambda)d_1 + \lambda d_2 = 0 \in \partial\bigl(\sum_\theta \beta(\theta) u_R(\theta, \cdot)\bigr)(c)$, so $c$ maximizes the concave posterior expected payoff. $\square$

- **Lemma 1.2 (Clamping):** *Sequentially clamping each $a^*(m)$ to $\tilde{a}(m) := \min(\overline{r}(m), \max(\underline{r}(m), a^*(m)))$ preserves global optimality of $F$.*
  - *Proof.* Consider one message $m_0 \in E$ with $a(m_0) < \underline{r}(m_0)$, and define $a'$ by replacing $a(m_0)$ with $a'(m_0) := \underline{r}(m_0)$ while leaving all other $m \neq m_0$ unchanged. Any $\theta \notin M^{-1}(m_0)$ is unaffected. Every $\theta \in M^{-1}(m_0)$ has $\underline{p}(\theta) \ge \underline{r}(m_0) > a(m_0)$, so $u_R(\theta, \cdot)$ is nondecreasing on $[\underline{a}, \underline{r}(m_0)]$:
    - For $\theta \in \Theta_+$: $\max_{M(\theta)} a' = \max\bigl(\max_{M(\theta)} a,\, \underline{r}(m_0)\bigr)$ either stays unchanged (if $\max_{M(\theta)} a \ge \underline{r}(m_0)$) or increases to $\underline{r}(m_0) \le \underline{p}(\theta)$, so $u_R(\theta, \max_{M(\theta)} a') \ge u_R(\theta, \max_{M(\theta)} a)$.
    - For $\theta \in \Theta_-$: $\min_{M(\theta)} a'$ either stays unchanged (if $a(m_0) > \min_{M(\theta)} a$) or increases from $a(m_0)$ into $(a(m_0), \underline{r}(m_0)]$ (bounded above by $a'(m_0) = \underline{r}(m_0) \le \underline{p}(\theta)$ since $m_0 \in M(\theta)$), so $u_R(\theta, \min_{M(\theta)} a') \ge u_R(\theta, \min_{M(\theta)} a)$.
    - For $\theta \in \Theta_0$: $u_R(\theta, a'(m_0)) \ge u_R(\theta, a(m_0))$ while other terms are unchanged, so $\max_{m \in M(\theta)} u_R(\theta, a'(m)) \ge \max_{m \in M(\theta)} u_R(\theta, a(m))$.
    Hence $F(a') \ge F(a)$. Upper clamping $a(m_0) > \overline{r}(m_0)$ down to $\overline{r}(m_0)$ is symmetric (using nonincreasing $u_R(\theta, \cdot)$ on $[\overline{r}(m_0), \overline{a}]$ and swapping the roles of $\max$ and $\min$). Iterating over all $m \in E$ yields a global maximizer $\tilde{a}$ with $\tilde{a}(m) \in [\underline{r}(m), \overline{r}(m)]$ for all $m \in E$. $\square$

#### Step 3: Level-Set Subdifferential Separation and Conic Farkas

Keep the clamped maximizer $a^*$. For each $\theta \in \Theta_0$, fix a receiver-optimal message $m_0(\theta) \in \arg\max_{m \in M(\theta)} u_R(\theta, a^*(m))$. Define
$$q^*(\theta) := \begin{cases} \max_{M(\theta)} a^* & \theta \in \Theta_+, \\ \min_{M(\theta)} a^* & \theta \in \Theta_-, \\ a^*(m_0(\theta)) & \theta \in \Theta_0, \end{cases} \qquad M^*(\theta) := \begin{cases} \{m \in M(\theta) : a^*(m) = q^*(\theta)\} & \theta \in \Theta_+ \cup \Theta_-, \\ \{m_0(\theta)\} & \theta \in \Theta_0. \end{cases}$$
For each level $c \in a^*(E)$, let $E_c := \{m \in E : a^*(m) = c\}$ and $\Theta_c := \{\theta \in \Theta : q^*(\theta) = c\}$. (If $\Theta_c = \emptyset$, all $m \in E_c$ will be off-path and handled in Step 4; assume $\Theta_c \neq \emptyset$.)

Because $E$ is finite, $c$ is strictly separated from $a^*(E) \setminus \{c\}$. Therefore, for sufficiently small perturbations $a_\varepsilon$ supported only on $E_c$:
- Every $\theta \in (\Theta_+ \cup \Theta_-) \setminus \Theta_c$ keeps its exact action $q^*(\theta)$ unchanged;
- Every $\theta \in \Theta_0 \setminus \Theta_c$ keeps $m_0(\theta) \notin E_c$, so $\max_{m \in M(\theta)} u_R(\theta, a_\varepsilon(m)) \ge u_R(\theta, a^*(m_0(\theta))) = \max_{m \in M(\theta)} u_R(\theta, a^*(m))$;
- Every $\theta \in \Theta_c \cap \Theta_+$ has $\max_{M(\theta)} a_\varepsilon = \max_{M^*(\theta)} a_\varepsilon$, every $\theta \in \Theta_c \cap \Theta_-$ has $\min_{M(\theta)} a_\varepsilon = \min_{M^*(\theta)} a_\varepsilon$, and every $\theta \in \Theta_c \cap \Theta_0$ satisfies $\max_{M(\theta)} u_R(\theta, a_\varepsilon(m)) \ge u_R(\theta, a_\varepsilon(m_0(\theta)))$.

Thus global optimality $F(a_\varepsilon) - F(a^*) \le 0$ implies that the sum of changes over $\Theta_c$ (using $m_0(\theta)$ for $\Theta_c \cap \Theta_0$) is $\le 0$.

- **Case 3a (Interior level $\underline{a} < c < \overline{a}$):**
  For each $\theta \in \Theta_c$, the concave superdifferential $I_\theta(c) := \partial u_R(\theta, c) = [D^+ u_R(\theta, c), D^- u_R(\theta, c)]$ is a nonempty compact interval, and the right directional derivative of $u_R(\theta, \cdot)$ at $c$ along any $z \in \mathbb{R}$ is $\min_{d \in I_\theta(c)}(d z)$. Consider the compact convex polytope in $\mathbb{R}^{E_c}$:
  $$K_c := \left\{ \left( \sum_{\theta \in \Theta_c : m \in M^*(\theta)} \mu(\theta)\, w(\theta, m) \right)_{m \in E_c} : \sigma(\cdot \mid \theta) \in \Delta(M^*(\theta)),\; w(\theta, m) \in \sigma(m \mid \theta)\, I_\theta(c) \right\}$$
  (encoded via `conic_farkas` in `Solution.lean` using nonnegative endpoint weights $\sigma^+, \sigma^-$ with $\sum_{m \in M^*(\theta)} (\sigma^+(\theta, m) + \sigma^-(\theta, m)) = 1$ and $w(\theta, m) = \sigma^+(\theta, m) D^+ u_R(\theta, c) + \sigma^-(\theta, m) D^- u_R(\theta, c)$).
  By separating hyperplane / conic Farkas duality, $0 \in K_c$ if and only if for every $y \in \mathbb{R}^{E_c}$,
  $$\max_{v \in K_c} \langle y, v \rangle = \sum_{\theta \in \Theta_c} \mu(\theta) \max_{m \in M^*(\theta)} \max_{d \in I_\theta(c)} (d y_m) \;\ge\; 0.$$
  Given any $y \in \mathbb{R}^{E_c}$, test the perturbation $a_\varepsilon(m) := c - \varepsilon y_m$ on $E_c$ ($\varepsilon > 0$ small). For $\theta \in \Theta_c \cap \Theta_+$, $\max_{M^*(\theta)}(c - \varepsilon y_m) = c - \varepsilon \min_{M^*(\theta)} y_m$; for $\theta \in \Theta_c \cap \Theta_-$, $\min_{M^*(\theta)}(c - \varepsilon y_m) = c - \varepsilon \max_{M^*(\theta)} y_m$; for $\theta \in \Theta_c \cap \Theta_0$, $a_\varepsilon(m_0(\theta)) = c - \varepsilon y_{m_0(\theta)}$. Dividing $F(a_\varepsilon) - F(a^*) \le 0$ by $\varepsilon$ and letting $\varepsilon \downarrow 0$ yields
  $$\sum_{\Theta_c \cap \Theta_+} \mu(\theta) \min_{d \in I_\theta(c)}\!\Bigl(-d \min_{M^*(\theta)} y_m\Bigr) + \sum_{\Theta_c \cap \Theta_-} \mu(\theta) \min_{d \in I_\theta(c)}\!\Bigl(-d \max_{M^*(\theta)} y_m\Bigr) + \sum_{\Theta_c \cap \Theta_0} \mu(\theta) \min_{d \in I_\theta(c)}\!\bigl(-d y_{m_0(\theta)}\bigr) \;\le\; 0.$$
  Negating via $-\min_{d}(-dz) = \max_{d}(dz)$ gives
  $$\sum_{\Theta_c \cap \Theta_+} \mu(\theta) \max_{d \in I_\theta(c)}\!\Bigl(d \min_{M^*(\theta)} y_m\Bigr) + \sum_{\Theta_c \cap \Theta_-} \mu(\theta) \max_{d \in I_\theta(c)}\!\Bigl(d \max_{M^*(\theta)} y_m\Bigr) + \sum_{\Theta_c \cap \Theta_0} \mu(\theta) \max_{d \in I_\theta(c)}\!\bigl(d y_{m_0(\theta)}\bigr) \;\ge\; 0.$$
  **Why this handles all signs of $d$ and $s(\theta)$:** For each $\theta \in \Theta_c$, let $m'(\theta) \in M^*(\theta)$ denote the specific message attaining $\min_{M^*(\theta)} y_m$ ($\theta \in \Theta_+$), $\max_{M^*(\theta)} y_m$ ($\theta \in \Theta_-$), or $m_0(\theta)$ ($\theta \in \Theta_0$). Regardless of the sign of $d \in I_\theta(c)$ (positive, zero, or negative) and regardless of the sign of $s(\theta)$, because $m'(\theta)$ is an element of $M^*(\theta)$, we have $d y_{m'(\theta)} \le \max_{m \in M^*(\theta)}(d y_m)$ for every $d \in I_\theta(c)$. Taking $\max_{d \in I_\theta(c)}$ on both sides yields
  $$\max_{d \in I_\theta(c)} (d y_{m'(\theta)}) \;\le\; \max_{m \in M^*(\theta)} \max_{d \in I_\theta(c)} (d y_m)$$
  term-by-term for every $\theta \in \Theta_c$. Multiplying by $\mu(\theta) > 0$ and summing gives $\max_{v \in K_c} \langle y, v \rangle \ge 0$ for all $y \in \mathbb{R}^{E_c}$, proving $0 \in K_c$.
  Thus there exist $\sigma(\cdot \mid \theta) \in \Delta(M^*(\theta))$ and $w(\theta, m) \in \sigma(m \mid \theta)I_\theta(c)$ with $\sum_{\theta \in \Theta_c} \mu(\theta)w(\theta, m) = 0$ for all $m \in E_c$. For every on-path $m \in E_c$ ($p_\sigma(m) > 0$), dividing $w(\theta, m)$ by $\sigma(m \mid \theta)$ whenever $\sigma(m \mid \theta) > 0$ yields $d(\theta, m) \in I_\theta(c)$ with
  $$\sum_{\theta \in \Theta_c} \beta(\theta \mid m)\, d(\theta, m) = \frac{1}{p_\sigma(m)}\sum_{\theta \in \Theta_c} \mu(\theta)\, w(\theta, m) = 0 \in \partial\Bigl(\sum_\theta \beta(\theta \mid m) u_R(\theta, \cdot)\Bigr)(c),$$
  so $c$ is receiver-optimal under the Bayes posterior at $m$.

- **Case 3b (Lower boundary $c = \underline{a}$):**
  First verify finiteness of $d_\theta := D^+ u_R(\theta, \underline{a}) \in \mathbb{R}$ for every $\theta \in \Theta_{\underline{a}}$. By concavity on $[\underline{a}, \overline{a}]$, the difference quotient $\frac{u_R(\theta, \underline{a}+h) - u_R(\theta, \underline{a})}{h}$ is nonincreasing in $h > 0$, so its limit $D^+ u_R(\theta, \underline{a}) \in (-\infty, +\infty]$ exists and is bounded below by $\frac{u_R(\theta, \overline{a}) - u_R(\theta, \underline{a})}{\overline{a} - \underline{a}} > -\infty$. If $D^+ u_R(\theta_1, \underline{a}) = +\infty$ for some $\theta_1 \in \Theta_{\underline{a}}$, a uniform upward shift $a_\varepsilon(m) = \underline{a} + \varepsilon$ on $E_{\underline{a}}$ shifts every $\theta \in \Theta_{\underline{a}}$ by $+\varepsilon$, giving
  $$0 \ge \frac{F(a_\varepsilon) - F(a^*)}{\varepsilon} \ge \mu(\theta_1)\frac{u_R(\theta_1, \underline{a}+\varepsilon) - u_R(\theta_1, \underline{a})}{\varepsilon} + \sum_{\theta \in \Theta_{\underline{a}}\setminus\{\theta_1\}} \mu(\theta)\frac{u_R(\theta, \overline{a}) - u_R(\theta, \underline{a})}{\overline{a} - \underline{a}} \xrightarrow{\varepsilon \downarrow 0} +\infty,$$
  contradicting optimality of $a^*$. Hence every $d_\theta \in \mathbb{R}$ is finite.

  By conic Farkas (separating the polytope of message-wise vectors $\bigl(\sum_{\theta \in \Theta_{\underline{a}} : m \in M^*(\theta)} \mu(\theta)d_\theta \sigma(m \mid \theta)\bigr)_{m \in E_{\underline{a}}}$ from $\mathbb{R}_{\le 0}^{E_{\underline{a}}}$), there exist $\sigma(\cdot \mid \theta) \in \Delta(M^*(\theta))$ with $\sum_{\Theta_{\underline{a}}} \mu(\theta) d_\theta \sigma(m \mid \theta) \le 0$ for all $m \in E_{\underline{a}}$ if and only if
  $$\sum_{\theta \in \Theta_{\underline{a}}} \mu(\theta) \min_{m \in M^*(\theta)} (d_\theta y_m) \;\le\; 0 \qquad \forall y \in \mathbb{R}_{\ge 0}^{E_{\underline{a}}}.$$
  For any $y \ge 0$, test the admissible upward perturbation $a_\varepsilon(m) := \underline{a} + \varepsilon y_m \in [\underline{a}, \overline{a}]$ on $E_{\underline{a}}$. Letting $m'(\theta) \in M^*(\theta)$ attain $\max_{M^*(\theta)} y_m$ ($\Theta_+$), $\min_{M^*(\theta)} y_m$ ($\Theta_-$), or $m_0(\theta)$ ($\Theta_0$), optimality of $a^*$ yields
  $$0 \;\ge\; \lim_{\varepsilon \downarrow 0}\frac{F(a_\varepsilon) - F(a^*)}{\varepsilon} \;\ge\; \sum_{\theta \in \Theta_{\underline{a}}} \mu(\theta)\, d_\theta\, y_{m'(\theta)} \;\ge\; \sum_{\theta \in \Theta_{\underline{a}}} \mu(\theta) \min_{m \in M^*(\theta)} (d_\theta y_m),$$
  since $\min_{m \in M^*(\theta)} (d_\theta y_m) \le d_\theta y_{m'(\theta)}$ regardless of the signs of $d_\theta$ and $s(\theta)$. Hence the desired $\sigma(\cdot \mid \theta)$ exists, ensuring $D^+\bigl(\sum_\theta \beta(\theta \mid m) u_R(\theta, \cdot)\bigr)(\underline{a}) \le 0$ on every on-path $m \in E_{\underline{a}}$, so $\underline{a}$ maximizes the concave posterior expected payoff on path.

- **Case 3c (Upper boundary $c = \overline{a}$):**
  Symmetric under the reflection $a \mapsto -a$ (which maps $[\underline{a}, \overline{a}]$ to $[-\overline{a}, -\underline{a}]$ and swaps $\Theta_+ \leftrightarrow \Theta_-$), yielding $D^- u_R(\theta, \overline{a}) > -\infty$ and $\sigma(\cdot \mid \theta) \in \Delta(M^*(\theta))$ such that $D^-\bigl(\sum_\theta \beta(\theta \mid m) u_R(\theta, \cdot)\bigr)(\overline{a}) \ge 0$ on every on-path $m \in E_{\overline{a}}$, so $\overline{a}$ is receiver-optimal on path.

#### Step 4: Assembly of On-Path and Off-Path Beliefs

Combine $\sigma(\cdot \mid \theta)$ across all levels $c \in a^*(E)$ (each $\theta$ belongs to the unique level $c = q^*(\theta)$), and set $g(m) := \delta_{a^*(m)}$ for all $m \in E$.
- **On-path ($p_\sigma(m) > 0$):** Define $\beta(\cdot \mid m)$ by Bayes' rule; admissibility holds because $\mathrm{supp}(\sigma(\cdot \mid \theta)) \subseteq M^*(\theta) \subseteq M(\theta)$, and receiver sequential rationality holds by Step 3 (Cases 3a–3c).
- **Off-path ($p_\sigma(m) = 0$):** Because $a^*$ was clamped in Lemma 1.2, $a^*(m) \in [\underline{r}(m), \overline{r}(m)]$. By Lemma 1.1, there exists an admissible belief $\beta(\cdot \mid m) \in \Delta(M^{-1}(m))$ under which $a^*(m)$ maximizes posterior expected receiver utility.
- **Sender IC and payoff:** Every $\theta \in \Theta$ mixes only over $M^*(\theta)$, which is sender-optimal by construction and induces $q^*(\theta)$ with probability $1$, attaining expected receiver payoff $F(a^*) = V_{\mathrm{commit}}$. Lifting via Step 0 completes the proof. $\blacksquare$

---

## Question 3: Structural Obstruction Lemma (Lemma 2.1) and Averaging Principle (A)

### 3.1 Lemma 2.1 (Structural Obstruction Lemma, `structural_obstruction`)

**Statement.** *If a finite effective evidence structure $(\Theta, E, M)$ violates $\mathsf{(C_{\mathrm{SI}})}$, then there exist $\theta_0 \in \Theta$, a nonempty proper subset $S_0 \subsetneq \Theta$ with $\theta_0 \in S_0$, and a nonempty proper subset $E_0 \subsetneq E$ with $E_0 \subseteq M(\theta_0)$ such that:*
1. *(Commitment separability)* $\forall \theta \in S_0,\; M(\theta) \cap E_0 \neq \emptyset$, and $\forall \theta \in \Theta \setminus S_0,\; M(\theta) \setminus E_0 \neq \emptyset$.
2. *(Clone equality & universal leakage)* $\forall \theta \in S_0,\; M(\theta) = M(\theta_0)$, and $\forall m \in M(\theta_0),\; \exists \theta_1 \in \Theta \setminus S_0$ with $m \in M(\theta_1)$.

**Proof.** Because $(\Theta, E, M)$ violates $\mathsf{(C_{\mathrm{SI}})}$, the bipartite incidence graph $G_M$ has a connected component $C = (\Theta_C, E_C)$ with $|E_C| \ge 2$ such that the set of types in $C$ lacking a singleton message,
$$\Theta_{\mathrm{ns}} := \{\theta \in \Theta_C : \forall m \in M(\theta),\; |M^{-1}(m)| \ge 2\},$$
is nonempty. Since $\Theta_{\mathrm{ns}}$ is finite and nonempty, choose $\theta_0 \in \Theta_{\mathrm{ns}}$ minimizing $|M(\theta_0)|$ (in particular, $M(\theta_0)$ is inclusion-minimal among $\{M(\theta) : \theta \in \Theta_{\mathrm{ns}}\}$). Define its clone class
$$K_0 := \{\theta \in \Theta : M(\theta) = M(\theta_0)\}.$$
Clearly $\theta_0 \in K_0 \subseteq \Theta_{\mathrm{ns}} \subseteq \Theta_C$.

**Key Claim:** *For every $\theta \in \Theta \setminus K_0$, $M(\theta) \setminus M(\theta_0) \neq \emptyset$.*
- *Proof of Key Claim.* Suppose for contradiction that $\theta \notin K_0$ satisfies $M(\theta) \subseteq M(\theta_0)$. Because $M(\theta) \neq \emptyset$, there exists $m \in M(\theta) \subseteq M(\theta_0)$, so $\theta$ and $\theta_0$ share message $m$ in $G_M$, placing $\theta \in \Theta_C$. Furthermore, for every $m' \in M(\theta)$, we have $m' \in M(\theta_0)$, so both $\theta$ and $\theta_0$ lie in $M^{-1}(m')$; since $\theta \notin K_0$ and $\theta_0 \in K_0$, $\theta \neq \theta_0$, hence $|M^{-1}(m')| \ge 2$. Therefore $\theta \in \Theta_{\mathrm{ns}}$. As $M(\theta) \subseteq M(\theta_0)$ implies $|M(\theta)| \le |M(\theta_0)|$, cardinality minimality of $M(\theta_0)$ on $\Theta_{\mathrm{ns}}$ forces $|M(\theta)| = |M(\theta_0)|$, hence $M(\theta) = M(\theta_0)$, contradicting $\theta \notin K_0$. $\square$

We now distinguish two exhaustive cases:

- **Case 1: $\forall m \in M(\theta_0),\; M^{-1}(m) \not\subseteq K_0$.**
  Set $S_0 := K_0$ and $E_0 := M(\theta_0)$.
  - *Nonempty & proper:* $\theta_0 \in S_0$. Picking any $m \in M(\theta_0) \neq \emptyset$, the Case 1 condition yields some $\theta' \in M^{-1}(m) \setminus K_0 = M^{-1}(m) \cap (\Theta \setminus S_0)$, so $S_0 \subsetneq \Theta$. Also $E_0 = M(\theta_0) \neq \emptyset$, and applying the Key Claim to $\theta' \notin K_0$ gives $M(\theta') \setminus M(\theta_0) \neq \emptyset$, so $E_0 \subsetneq E$. Clearly $E_0 \subseteq M(\theta_0)$.
  - *Property 1:* For $\theta \in S_0 = K_0$, $M(\theta) \cap E_0 = M(\theta_0) \neq \emptyset$. For $\theta \in \Theta \setminus S_0 = \Theta \setminus K_0$, $M(\theta) \setminus E_0 = M(\theta) \setminus M(\theta_0) \neq \emptyset$ by the Key Claim.
  - *Property 2:* For $\theta \in S_0 = K_0$, $M(\theta) = M(\theta_0)$ by definition of $K_0$. For every $m \in M(\theta_0)$, the Case 1 hypothesis $M^{-1}(m) \not\subseteq K_0$ gives some $\theta_1 \in M^{-1}(m) \setminus K_0 = (\Theta \setminus S_0) \cap M^{-1}(m)$, i.e., $\theta_1 \in \Theta \setminus S_0$ with $m \in M(\theta_1)$.

- **Case 2: $\exists m_1 \in M(\theta_0)$ such that $M^{-1}(m_1) \subseteq K_0$.**
  - *Why $|K_0| \ge 2$:* Since $\theta_0 \in \Theta_{\mathrm{ns}}$ and $m_1 \in M(\theta_0)$, we have $|M^{-1}(m_1)| \ge 2$. Because $M^{-1}(m_1) \subseteq K_0$, it follows that $|K_0| \ge |M^{-1}(m_1)| \ge 2$. Thus there exists a distinct clone $\theta_1 \in K_0 \setminus \{\theta_0\}$ (with $M(\theta_1) = M(\theta_0)$).
  - *Why $|M(\theta_0)| \ge 2$:* Suppose for contradiction that $|M(\theta_0)| = 1$, i.e., $M(\theta_0) = \{m_1\}$. Then every $\theta \in K_0$ has $M(\theta) = \{m_1\}$ (so its only neighbor in $G_M$ is $m_1$), and every $\theta \in M^{-1}(m_1)$ lies in $K_0$ by the Case 2 hypothesis (so every neighbor of $m_1$ in $G_M$ is in $K_0$). Hence $(K_0, \{m_1\})$ has no incident edges leaving it in $G_M$, making it the entire connected component $C$ containing $\theta_0$. This forces $|E_C| = |\{m_1\}| = 1$, contradicting $|E_C| \ge 2$. Therefore $|M(\theta_0)| \ge 2$.
  - Pick any $m_2 \in M(\theta_0) \setminus \{m_1\}$, and set $S_0 := \{\theta_0\}$ and $E_0 := \{m_1\}$.
  - *Nonempty & proper:* $\theta_0 \in S_0$, and $\theta_1 \in K_0 \setminus \{\theta_0\} \subseteq \Theta \setminus S_0$, so $\emptyset \neq S_0 \subsetneq \Theta$. Also $E_0 = \{m_1\} \subseteq M(\theta_0)$ is nonempty, and $m_2 \in M(\theta_0) \setminus \{m_1\} \subseteq E \setminus E_0$, so $E_0 \subsetneq E$.
  - *Property 1:* For $\theta \in S_0 = \{\theta_0\}$, $m_1 \in M(\theta_0) \cap E_0 \neq \emptyset$. For $\theta \in \Theta \setminus S_0$: if $\theta \in K_0 \setminus \{\theta_0\}$, then $m_2 \in M(\theta_0) \setminus \{m_1\} = M(\theta) \setminus E_0$; if $\theta \notin K_0$, then by the Key Claim $\emptyset \neq M(\theta) \setminus M(\theta_0) \subseteq M(\theta) \setminus E_0$.
  - *Property 2:* For $\theta \in S_0 = \{\theta_0\}$, $M(\theta) = M(\theta_0)$ trivially. For every $m \in M(\theta_0)$, the clone $\theta_1 \in K_0 \setminus \{\theta_0\} \subseteq \Theta \setminus S_0$ satisfies $M(\theta_1) = M(\theta_0)$, so $m \in M(\theta_1)$. $\blacksquare$

---

### 3.2 Averaging Principle (A) (`averaging_principle`)

**Statement.** *Let $(\Theta, E, M)$ violate $\mathsf{(C_{\mathrm{SI}})}$, let $(\theta_0, S_0, E_0)$ be given by Lemma 2.1, and let $\mu \in \Delta^\circ(\Theta)$ be any full-support prior. Define*
$$\mu(S_0) := \sum_{\theta \in S_0} \mu(\theta) > 0, \qquad \mu_{\min} := \min_{\theta \in \Theta \setminus S_0} \mu(\theta) > 0, \qquad \delta := \frac{\mu(S_0)}{|M(\theta_0)|} \in (0, 1).$$
*Then in **every** PBE $(\sigma, g, \beta)$, there exist a strictly on-path message $m^* \in M(\theta_0)$ (with $p_\sigma(m^*) \in [\delta, 1]$) and a leaking type $\theta_1 \in \Theta \setminus S_0$ such that:*
$$\beta(S_0 \mid m^*) := \sum_{\theta \in S_0} \beta(\theta \mid m^*) \;\ge\; \delta, \qquad m^* \in M(\theta_1), \qquad \mu(\theta_1) \ge \mu_{\min} > 0. \tag{A}$$

**Proof.** First note that since $\emptyset \neq S_0 \subsetneq \Theta$ and $\mu \in \Delta^\circ(\Theta)$, we have $0 < \mu(S_0) < 1$, $\mu_{\min} > 0$, and $|M(\theta_0)| \ge 1$, so $\delta = \mu(S_0)/|M(\theta_0)| \in (0, 1)$.

In any PBE $(\sigma, g, \beta)$, Property 2 (clone equality) of Lemma 2.1 gives $M(\theta) = M(\theta_0)$ for every $\theta \in S_0$, so $\mathrm{supp}(\sigma(\cdot \mid \theta)) \subseteq M(\theta_0)$ and $\sum_{m \in M(\theta_0)} \sigma(m \mid \theta) = 1$ for all $\theta \in S_0$. Summing over $\theta \in S_0$ weighted by $\mu(\theta)$ and swapping the finite sums yields
$$\sum_{m \in M(\theta_0)} \left(\sum_{\theta \in S_0} \mu(\theta)\sigma(m \mid \theta)\right) = \sum_{\theta \in S_0} \mu(\theta) \sum_{m \in M(\theta_0)} \sigma(m \mid \theta) = \sum_{\theta \in S_0} \mu(\theta) = \mu(S_0).$$
By pigeonhole averaging over the $|M(\theta_0)|$ elements of $M(\theta_0)$, there exists $m^* \in M(\theta_0)$ such that
$$\sum_{\theta \in S_0} \mu(\theta)\sigma(m^* \mid \theta) \;\ge\; \frac{\mu(S_0)}{|M(\theta_0)|} = \delta > 0.$$
Therefore the total probability of message $m^*$ satisfies
$$1 \;\ge\; p_\sigma(m^*) = \sum_{\theta \in \Theta} \mu(\theta)\sigma(m^* \mid \theta) \;\ge\; \sum_{\theta \in S_0} \mu(\theta)\sigma(m^* \mid \theta) \;\ge\; \delta > 0,$$
so $m^*$ is **strictly on-path** ($p_\sigma(m^*) \in [\delta, 1]$). Bayes' rule therefore applies at $m^*$ and gives
$$\beta(S_0 \mid m^*) = \sum_{\theta \in S_0} \beta(\theta \mid m^*) = \frac{\sum_{\theta \in S_0} \mu(\theta)\sigma(m^* \mid \theta)}{p_\sigma(m^*)} \;\ge\; \frac{\delta}{1} = \delta.$$
Finally, since $m^* \in M(\theta_0)$, Property 2 (universal leakage) of Lemma 2.1 produces a leaking type $\theta_1 \in \Theta \setminus S_0$ with $m^* \in M(\theta_1)$, and by definition of $\mu_{\min}$ we have $\mu(\theta_1) \ge \mu_{\min} > 0$. $\blacksquare$

---

## Question 4: Regime II (Theorem 2: Exact Characterization $\mathsf{(C_{\mathrm{SI}})}$)

### 4.1 Five Regime II Preference Classes and Statement of Theorem 2

Consider the five preference classes relaxing any single pillar of Regime I while retaining a common ordinal sender ranking over deterministic actions:
1. **$\mathcal{U}_{\mathrm{SI}}$:** Any finite $|A| \ge 3$, state-independent $u_S : A \to \mathbb{R}$, arbitrary $u_R : \Theta \times A \to \mathbb{R}$.
2. **$\mathcal{U}_{\mathrm{multi\text{-}proj}}$:** $A = \{0, 1, 2\}$, $u_S = (0, 1, 1)$, $u_R(\theta, 0) = 0$, arbitrary $u_R(\theta, 1), u_R(\theta, 2)$.
3. **$\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$:** Fixed cube $A = [-1, 1]^d$ ($d \ge 2$), linear $u_S(a) = c \cdot a$ ($c \neq 0$), quadratic $u_R(\theta, a) = -\|a - v(\theta)\|_2^2$ ($v(\theta) \in A$).
4. **$\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$:** $A = [0, 1]$, $u_S(a) = a$, continuous strictly monotone (hence strictly quasiconcave) $u_R(\theta, \cdot)$.
5. **$\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$:** $A = [0, 1]$, continuous strictly increasing concave $u_S(\theta, \cdot)$, continuous concave $u_R(\theta, \cdot)$.

**Theorem 2 (`theorem2_regime2_iff_CSI`).** *For any preference class $\mathcal{U}$ in (1)–(5) and any finite effective $(\Theta, E, M)$, the following are equivalent (establishing prior-quantifier invariance):*
- *(i) $\forall \mu \in \Delta^\circ(\Theta)\;\forall (u_S, u_R) \in \mathcal{U},\; V_{\mathrm{commit}} = V_{\mathrm{PBE}}$;*
- *(ii) $\exists \mu \in \Delta^\circ(\Theta)\;\forall (u_S, u_R) \in \mathcal{U},\; V_{\mathrm{commit}} = V_{\mathrm{PBE}}$;*
- *(iii) $(\Theta, E, M)$ satisfies $\mathsf{(C_{\mathrm{SI}})}$.*

*(Note (i) $\implies$ (ii) is immediate because $\Theta$ is finite and nonempty, so $\Delta^\circ(\Theta) \neq \emptyset$, e.g., the uniform prior.)*

---

### 4.2 Proof of Sufficiency ($\mathsf{(C_{\mathrm{SI}})} \implies \text{(i)}$, `sufficiency_CSI`)

Assume $(\Theta, E, M)$ satisfies $\mathsf{(C_{\mathrm{SI}})}$, and fix arbitrary $\mu \in \Delta^\circ(\Theta)$ and $(u_S, u_R) \in \mathcal{U}$ from (1)–(5). Because connected components $C = (\Theta_C, E_C)$ of $G_M$ are completely decoupled (every $\theta \in \Theta_C$ has $M(\theta) \subseteq E_C$, and every $m \in E_C$ has $M^{-1}(m) \subseteq \Theta_C$), the game decomposes additively across components: it suffices to construct a PBE on each component $C$ attaining at least $V_{\mathrm{commit}}|_C$.

- **Component with $|E_C| = 1$ (say $E_C = \{e\}$):** Every $\theta \in \Theta_C$ must send $e$ ($\sigma(e \mid \theta) = 1$), Bayes' rule uniquely determines $\beta(\theta \mid e) = \mu(\theta)/\mu(\Theta_C)$, and choosing $a^*_C \in \arg\max_{a \in A} \sum_{\theta \in \Theta_C} \mu(\theta) u_R(\theta, a)$ (existing by compactness/finiteness of $A$ and continuity of $u_R$) with $g(e) = \delta_{a^*_C}$ gives a PBE whose payoff equals $\max_{a \in A} \sum_{\theta \in \Theta_C} \mu(\theta) u_R(\theta, a) = V_{\mathrm{commit}}|_C$.
- **Component where every $\theta \in \Theta_C$ has a singleton message $m_\theta \in M(\theta)$ with $M^{-1}(m_\theta) = \{\theta\}$:**
  For each $\theta \in \Theta_C$, select a receiver first-best action $a^*_\theta \in \arg\max_{a \in A} u_R(\theta, a)$.
  - *On-path:* Set $\sigma(m_\theta \mid \theta) = 1$, $\beta(\cdot \mid m_\theta) = \delta_\theta$ (satisfying Bayes' rule and admissibility since $M^{-1}(m_\theta) = \{\theta\}$), and $g(m_\theta) = \delta_{a^*_\theta}$ (receiver-optimal under $\delta_\theta$).
  - *Off-path:* For every off-path message $m \in E_C \setminus \{m_\theta : \theta \in \Theta_C\}$, set $\beta(\cdot \mid m) = \delta_{\theta_m}$ (admissible since $\theta_m \in M^{-1}(m)$) and $g(m) = \delta_{a^*_{\theta_m}}$ (receiver-optimal under $\delta_{\theta_m}$), where the worst-case punishment type $\theta_m \in M^{-1}(m)$ is selected as follows:
    - **Classes (1)–(4) (state-independent $u_S : A \to \mathbb{R}$):** Choose $\theta_m \in \arg\min_{\theta' \in M^{-1}(m)} u_S(a^*_{\theta'})$. Then for every $\theta \in M^{-1}(m)$, $u_S(a^*_{\theta_m}) \le u_S(a^*_\theta)$, so no type can strictly gain by deviating from $m_\theta$ to $m$.
    - **Class (5) ($\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$, state-dependent strictly increasing $u_S(\theta, \cdot)$ on $[0, 1]$):** Choose $\theta_m \in \arg\min_{\theta' \in M^{-1}(m)} a^*_{\theta'}$ (minimizing the scalar action $a^*_{\theta'} \in [0, 1]$ itself). Then for every $\theta \in M^{-1}(m)$, $a^*_{\theta_m} \le a^*_\theta$, and strict monotonicity of $u_S(\theta, \cdot)$ directly gives $u_S(\theta, a^*_{\theta_m}) \le u_S(\theta, a^*_\theta)$, ensuring sender IC.
  - Thus $(\sigma, g, \beta)$ is a PBE on $C$ achieving the unconstrained first-best payoff $\sum_{\theta \in \Theta_C} \mu(\theta) u_R(\theta, a^*_\theta) \ge V_{\mathrm{commit}}|_C$.

Summing over all components gives $V_{\mathrm{PBE}} \ge V_{\mathrm{commit}}$, hence $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$. $\square$

---

### 4.3 Proof of Necessity ($\text{(ii)} \implies \mathsf{(C_{\mathrm{SI}})}$) Across All Five Classes

Assume $(\Theta, E, M)$ violates $\mathsf{(C_{\mathrm{SI}})}$, and fix an arbitrary full-support prior $\mu \in \Delta^\circ(\Theta)$. Let $(\theta_0, S_0, E_0)$ be given by Lemma 2.1, with $\mu(S_0) \in (0, 1)$, $\mu_{\min} = \min_{\theta \notin S_0} \mu(\theta) > 0$, and $\delta = \mu(S_0)/|M(\theta_0)| \in (0, 1)$.

**Common mechanism across all five classes:** Under commitment, the receiver separates $E_0$ from $E \setminus E_0$ using actions or lotteries yielding equal sender utility (so Property 1 of Lemma 2.1 routes $S_0$ to $E_0$ and $\Theta \setminus S_0$ to $E \setminus E_0$). In every PBE, Averaging Principle (A) guarantees a strictly on-path $m^* \in M(\theta_0)$ with posterior weight $\beta(S_0 \mid m^*) \ge \delta$, forcing the receiver to choose a high-sender-utility action at $m^*$, which lures the leaking type $\theta_1 \in \Theta \setminus S_0$ ($m^* \in M(\theta_1)$, $\mu(\theta_1) \ge \mu_{\min}$) into a receiver-costly outcome, producing a uniform strict gap $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$.

#### Class 1: $\mathcal{U}_{\mathrm{SI}}$ (finite $|A| \ge 3$)
Pick distinct $a_0, a_1, a_2 \in A$ (pad any extra actions in $A \setminus \{a_0, a_1, a_2\}$ with identical payoffs to $a_0$). Define
$$u_S(a_0) = 0,\quad u_S(a_1) = 0,\quad u_S(a_2) = 1, \qquad K := \frac{2}{\delta} + 1, \qquad L := \frac{\mu(S_0)}{\mu_{\min}} + 1,$$
and $u_R(\theta, \cdot) = (KL - 1,\, 0,\, KL)$ for $\theta \in S_0$, $u_R(\theta, \cdot) = (-1,\, L,\, 0)$ for $\theta \notin S_0$.
- **Commitment lower bound:** Commit to $g(m) = \delta_{a_0}$ on $E_0$ and $g(m) = \delta_{a_1}$ on $E \setminus E_0$. Every message gives $u_S = 0$, so all types are indifferent; by Property 1, routing $S_0$ into $E_0$ and $\Theta \setminus S_0$ into $E \setminus E_0$ gives
  $$V_{\mathrm{commit}} \;\ge\; \mu(S_0)(KL - 1) + (1 - \mu(S_0))L.$$
- **PBE upper bound:** For **every** $\theta \in \Theta$, $u_R(\theta, a_0) < u_R(\theta, a_2)$ ($KL - 1 < KL$ on $S_0$; $-1 < 0$ off $S_0$), so $a_0$ (and its padded copies) is strictly dominated by $a_2$ everywhere; hence $\mathrm{supp}(g(m)) \subseteq \{a_1, a_2\}$ for all $m \in E$. At $m^*$ from (A), writing $\beta := \beta(S_0 \mid m^*) \ge \delta$:
  $$\mathbb{E}_\beta[u_R(\theta, a_2)] = \beta KL \;\ge\; \delta\left(\frac{2}{\delta} + 1\right)L = (2 + \delta)L > 2L > (1 - \beta)L = \mathbb{E}_\beta[u_R(\theta, a_1)],$$
  forcing $g(m^*) = \delta_{a_2}$ ($u_S = 1$). Since $m^* \in M(\theta_1)$ and $a_2$ is the unique action with $u_S = 1$, sender IC for $\theta_1$ forces $g(m) = \delta_{a_2}$ on every $m \in \mathrm{supp}(\sigma(\cdot \mid \theta_1))$, giving $u_R(\theta_1, a_2) = 0$. Bounding all other types by their maxima ($KL$ on $S_0$, $L$ off $S_0$):
  $$V_{\mathrm{PBE}} \;\le\; \mu(S_0)KL + \bigl(1 - \mu(S_0) - \mu(\theta_1)\bigr)L \;\le\; \mu(S_0)KL + \bigl(1 - \mu(S_0) - \mu_{\min}\bigr)L.$$
- **Gap:**
  $$V_{\mathrm{commit}} - V_{\mathrm{PBE}} \;\ge\; \mu_{\min} L - \mu(S_0) = \mu_{\min}\left(\frac{\mu(S_0)}{\mu_{\min}} + 1\right) - \mu(S_0) = \mu_{\min} > 0.$$

#### Class 2: $\mathcal{U}_{\mathrm{multi\text{-}proj}}$ ($A = \{0, 1, 2\}$, $u_S = (0, 1, 1)$, $u_R(\theta, 0) = 0$)
Set $M_2 := \frac{1 - \mu(S_0)}{\mu_{\min}} + 1$, $K_2 := \frac{2 M_2}{\delta}$, $(u_R(\theta, 1), u_R(\theta, 2)) = (-M_2, K_2)$ on $S_0$ and $(-1, -M_2)$ off $S_0$.
- **Commitment:** $g(E_0) = \delta_2$, $g(E \setminus E_0) = \delta_1$ (both give $u_S = 1$) yields $V_{\mathrm{commit}} \ge \mu(S_0)K_2 - (1 - \mu(S_0))$.
- **PBE:** Action $1$ is strictly dominated by action $0$ for every $\theta \in \Theta$ ($-M_2 < 0$ and $-1 < 0$), so $\mathrm{supp}(g(m)) \subseteq \{0, 2\}$ everywhere. At $m^*$ ($\beta \ge \delta$), $\mathbb{E}_\beta[u_R(\theta, 2)] = \beta K_2 - (1 - \beta)M_2 \ge 2M_2 - M_2 = M_2 > 0 = \mathbb{E}_\beta[u_R(\theta, 0)]$, forcing $g(m^*) = \delta_2$ ($u_S = 1$). Since $m^* \in M(\theta_1)$ and $u_S(0) = 0 < 1 = u_S(2)$, $\theta_1$ is locked onto $\delta_2$ ($u_R = -M_2$). Bounding other types on $\{0, 2\}$ by $K_2$ on $S_0$ and $0$ off $S_0$ yields $V_{\mathrm{PBE}} \le \mu(S_0)K_2 - \mu_{\min} M_2$, so
  $$V_{\mathrm{commit}} - V_{\mathrm{PBE}} \;\ge\; \mu_{\min} M_2 - (1 - \mu(S_0)) = \mu_{\min} > 0.$$

#### Class 3: $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$ ($A = [-1, 1]^d$, $d \ge 2$)
Take $c = (1, 1, 0, \dots, 0) \neq 0$, pick $L > \frac{1}{8\delta\sqrt{\mu_{\min}}}$, and scale $r := \frac{1}{2L + 1} \in (0, 1)$. Set ideal points
$$v(\theta) = r v_{\mathrm{in}} := r\Bigl(\frac{1}{2} + L,\, \frac{1}{2} - L,\, 0, \dots, 0\Bigr) \;\; (\theta \in S_0), \qquad v(\theta) = r v_{\mathrm{out}} := r(-L,\, L,\, 0, \dots, 0) \;\; (\theta \notin S_0).$$
All coordinates have magnitude $\le \frac{L + 1/2}{2L + 1} = \frac{1}{2} < 1$, so $v(\theta) \in [-1, 1]^d$.
- **Commitment:** Set $g(E_0) = \delta_{a_{\mathrm{in}}}$ with $a_{\mathrm{in}} := r(\frac{1}{4} + L, \frac{1}{4} - L, 0, \dots, 0) \in [-1, 1]^d$ and $g(E \setminus E_0) = \delta_{a_{\mathrm{out}}}$ with $a_{\mathrm{out}} := r(\frac{1}{4} - L, \frac{1}{4} + L, 0, \dots, 0) \in [-1, 1]^d$. Both give identical sender utility $c \cdot a_{\mathrm{in}} = c \cdot a_{\mathrm{out}} = r/2$. By Property 1, routing $S_0$ to $E_0$ and $\Theta \setminus S_0$ to $E \setminus E_0$ incurs squared error $r^2[(1/4)^2 + (1/4)^2] = r^2/8$ for every type, so
  $$V_{\mathrm{commit}} \;\ge\; -\frac{r^2}{8}.$$
- **PBE:** Strict concavity of $u_R(\theta, a) = -\|a - v(\theta)\|_2^2$ forces deterministic posterior-mean actions $a(m) = \mathbb{E}_{\beta(\cdot \mid m)}[v(\theta)] = q_m r v_{\mathrm{in}} + (1 - q_m) r v_{\mathrm{out}}$, where $q_m := \beta(S_0 \mid m)$. Hence
  $$u_S(a(m)) = c \cdot a(m) = q_m r\cdot 1 + (1 - q_m)r \cdot 0 = r\,\beta(S_0 \mid m).$$
  At $m^*$ from (A), $u_S(a(m^*)) \ge r\delta$. Since $m^* \in M(\theta_1)$, sender IC for $\theta_1$ forces $q_m = \beta(S_0 \mid m) \ge \delta$ for every $m \in \mathrm{supp}(\sigma(\cdot \mid \theta_1))$. At any such $m$, the squared error for $\theta_1 \notin S_0$ is
  $$\|a(m) - r v_{\mathrm{out}}\|_2^2 = q_m^2 r^2 \|v_{\mathrm{in}} - v_{\mathrm{out}}\|_2^2 = q_m^2 r^2 \left[\Bigl(\frac{1}{2} + 2L\Bigr)^2 + \Bigl(\frac{1}{2} - 2L\Bigr)^2\right] = q_m^2 r^2\left(\frac{1}{2} + 8L^2\right) \;\ge\; 8 r^2 \delta^2 L^2.$$
  Since $u_R \le 0$ everywhere and $\mu(\theta_1) \ge \mu_{\min}$,
  $$V_{\mathrm{PBE}} \;\le\; -8 r^2 \mu_{\min} \delta^2 L^2 < -\frac{r^2}{8} \;\le\; V_{\mathrm{commit}},$$
  where $8\mu_{\min}\delta^2 L^2 > \frac{1}{8}$ holds by our choice $L > \frac{1}{8\delta\sqrt{\mu_{\min}}}$.

#### Class 4: $\mathcal{U}_{\mathrm{1D\text{-}SI\text{-}quasi}}$ ($A = [0, 1]$, $u_S(a) = a$)
Set $K_4 := \frac{4}{\delta}$, $\varepsilon := \min\!\left(\frac{1}{4}, \frac{\mu_{\min}}{4|M(\theta_0)| + 2}\right)$, and $\eta := \varepsilon^2 < \varepsilon$. Define $u_R(\theta, \cdot) = g_4$ on $S_0$ and $u_R(\theta, \cdot) = f_4$ off $S_0$:
$$g_4(a) := \begin{cases} K_4 \frac{a}{2} & a \in [0, 1-\eta], \\ K_4\left(\frac{1-\eta}{2} + \frac{1+\eta}{2\eta}\bigl(a - (1-\eta)\bigr)\right) & a \in [1-\eta, 1], \end{cases} \qquad f_4(a) := \begin{cases} 1 - \varepsilon a & a \in [0, 1-\varepsilon], \\ \frac{1-\varepsilon+\varepsilon^2}{\varepsilon}(1 - a) & a \in [1-\varepsilon, 1]. \end{cases}$$
Both functions are continuous and strictly monotone ($g_4$ strictly increasing from $0$ to $K_4$, convex; $f_4$ strictly decreasing from $1$ to $0$, concave), hence strictly quasiconcave.
- **Commitment:** Set $g(E_0) = (1 - \varepsilon)\delta_1 + \varepsilon\delta_0$ and $g(E \setminus E_0) = \delta_{1-\varepsilon}$. Both give $\mathbb{E}[u_S] = 1 - \varepsilon$, so all types are indifferent; by Property 1,
  $$V_{\mathrm{commit}} \;\ge\; \mu(S_0)(1 - \varepsilon)K_4 + (1 - \mu(S_0))(1 - \varepsilon + \varepsilon^2) \;\ge\; \mu(S_0)(1 - \varepsilon)K_4 + (1 - \mu(S_0))(1 - \varepsilon).$$
- **PBE:** At $m^*$ from (A), $\beta := \beta(S_0 \mid m^*) \ge \delta \implies \beta K_4 \ge 4$. The posterior expected payoff $h_\beta(a) := \beta g_4(a) + (1 - \beta)f_4(a)$ is piecewise linear with breakpoints $\{0, 1-\varepsilon, 1-\eta, 1\}$:
  - $h_\beta(1) = \beta K_4 \ge 4$;
  - $h_\beta(0) = 1 - \beta \le 1 < 4 \le h_\beta(1)$;
  - $h_\beta(1-\varepsilon) = \beta K_4 \frac{1-\varepsilon}{2} + (1-\beta)(1-\varepsilon+\varepsilon^2) < \frac{1}{2}\beta K_4 + 1 \le \frac{3}{4}\beta K_4 < h_\beta(1)$;
  - $h_\beta(1-\eta) = \beta K_4 \frac{1-\eta}{2} + (1-\beta)f_4(1-\eta) < \frac{1}{2}\beta K_4 + 1 < h_\beta(1)$.
  Thus $a = 1$ uniquely maximizes $h_\beta$, forcing $g(m^*) = \delta_1$ ($\mathbb{E}[u_S] = 1$). Since $m^* \in M(\theta_1)$ and $\max_{[0,1]} u_S = 1$, $\theta_1$ must induce $\delta_1$ on path ($f_4(1) = 0$). Bounding $g_4 \le K_4$ on $S_0$ and $f_4 \le 1$ off $S_0 \cup \{\theta_1\}$ gives $V_{\mathrm{PBE}} \le \mu(S_0)K_4 + (1 - \mu(S_0)) - \mu_{\min}$. Using $\mu(S_0)K_4 = 4|M(\theta_0)|$:
  $$V_{\mathrm{commit}} - V_{\mathrm{PBE}} \;\ge\; \mu_{\min} - \varepsilon\bigl(\mu(S_0)K_4 + 1 - \mu(S_0)\bigr) > \mu_{\min} - \varepsilon\bigl(4|M(\theta_0)| + 1\bigr) > 0.$$

#### Class 5: $\mathcal{U}_{\mathrm{1D\text{-}SD\text{-}mon}}$ ($A = [0, 1]$)
Set $K_5 := \frac{2}{\delta}$, $p := 1 - \frac{\mu_{\min}}{8|M(\theta_0)|} \in (\frac{7}{8}, 1)$, and $x := \min\!\left(\frac{p}{2}, \frac{\mu_{\min}}{4}\right) \in (0, \frac{1}{2})$.
- On $S_0$: $u_S(\theta, a) = a$, $u_R(\theta, a) = K_5 a$.
- Off $S_0$: $u_R(\theta, a) = -a^2$, and $u_S(\theta, a) = \frac{p}{x}a$ on $[0, x]$, $p + \frac{1-p}{1-x}(a - x)$ on $[x, 1]$ (continuous, strictly increasing, and concave since $x \le p/2 < p \implies \frac{p}{x} > \frac{1-p}{1-x}$).
- **Commitment:** $g(E_0) = p\delta_1 + (1 - p)\delta_0$ and $g(E \setminus E_0) = \delta_x$. Types in $S_0$ strictly prefer $E_0$ ($p > x$); types off $S_0$ are indifferent ($p\cdot 1 + (1-p)\cdot 0 = p = u_S(\theta, x)$) and select $E \setminus E_0$. Using $\mu(S_0)K_5 = 2|M(\theta_0)|$ and $x^2 < x \le \frac{\mu_{\min}}{4}$:
  $$V_{\mathrm{commit}} \;\ge\; \mu(S_0)p K_5 - (1 - \mu(S_0))x^2 = \mu(S_0)K_5 - \frac{\mu_{\min}}{4} - (1 - \mu(S_0))x^2 \;\ge\; \mu(S_0)K_5 - \frac{\mu_{\min}}{2}.$$
- **PBE:** At $m^*$ ($\beta \ge \delta$), $\frac{d}{da}[\beta K_5 a - (1-\beta)a^2] = \beta K_5 - 2(1-\beta)a \ge 2 - 2(1-\delta) = 2\delta > 0$ on $[0, 1]$, forcing $g(m^*) = \delta_1$. Because $u_S(\theta_1, \cdot)$ is strictly increasing, $m^* \in M(\theta_1)$ locks $\theta_1$ onto $\delta_1$ ($u_R = -1$). Bounding $u_R \le K_5$ on $S_0$ and $u_R \le 0$ off $S_0 \cup \{\theta_1\}$ gives
  $$V_{\mathrm{PBE}} \;\le\; \mu(S_0)K_5 - \mu_{\min} < \mu(S_0)K_5 - \frac{\mu_{\min}}{2} \;\le\; V_{\mathrm{commit}}. \qquad \blacksquare$$

---

### 4.4 Best-Response-Only Remark ($A = \mathrm{conv}\{v(\theta)\}$)

Even when $\mathcal{U}_{\mathrm{multi\text{-}SI\text{-}conc}}$ is restricted to the convex hull of receiver ideal points $A = \mathrm{conv}\{v(\theta) : \theta \in \Theta\}$ (so the receiver cannot commit to any action outside the set of best responses to beliefs), normality still fails commitment equivalence. On the 3-type normal Dye structure $\Theta = \{0, 1, 2\}$ with supports $\mathcal{F} = \{\{0\}, \{1\}, \{0, 1, 2\}\}$ (normal, violating $\mathsf{(C_{\mathrm{SI}})}$), uniform prior $\mu = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$, $u_S(a) = a_1 + a_2$, and ideal points $v(0) = (1, -1)$, $v(1) = (-1, 1)$, $v(2) = (0, 1)$:
- **PBE:** Singletons $\{0\}, \{1\}$ force $a(\{0\}) = (1, -1)$ and $a(\{1\}) = (-1, 1)$, both giving $u_S = 0$. Type $2$ must send $m_{\mathrm{pool}} = \{0, 1, 2\}$, so $\beta(2 \mid m_{\mathrm{pool}}) > 0$ and $u_S(a(m_{\mathrm{pool}})) = \beta(2 \mid m_{\mathrm{pool}}) > 0$. Types $0, 1$ strictly prefer $m_{\mathrm{pool}}$ to their singletons, forcing full pooling at $a(m_{\mathrm{pool}}) = (0, \frac{1}{3})$ with payoff
  $$V_{\mathrm{PBE}} = -\frac{1}{3}\left(\frac{25}{9} + \frac{13}{9} + \frac{4}{9}\right) = -\frac{14}{9}.$$
- **Commitment:** Assigning $g(\{0\}) = \delta_{(\frac{1}{2}, 0)}$ ($\frac{1}{2}v(0) + \frac{1}{2}v(2) \in A$), $g(\{1\}) = \delta_{(-\frac{1}{2}, 1)}$ ($\frac{1}{2}v(1) + \frac{1}{2}v(2) \in A$), and $g(\{0, 1, 2\}) = \delta_{(0, \frac{1}{2})}$ ($\frac{1}{4}v(0) + \frac{1}{4}v(1) + \frac{1}{2}v(2) \in A$) gives $u_S = \frac{1}{2}$ everywhere, separating all three types with payoff
  $$V_{\mathrm{commit}} \;\ge\; -\frac{1}{3}\left(\frac{5}{4} + \frac{1}{4} + \frac{1}{4}\right) = -\frac{7}{12} > -\frac{14}{9} = V_{\mathrm{PBE}}.$$

---

## Question 5: Regime III (Theorem 3) and Pure-Sender vs. Mixed PBE (Proposition 4)

### 5.1 Theorem 3 (`theorem3_regime3_iff_Call`)

Consider (1) **$\mathcal{U}_{\mathrm{all}}$** (any finite $|A| \ge 3$, arbitrary $u_S, u_R : \Theta \times A \to \mathbb{R}$) and (2) **$\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$** ($A = [0, 1]$, $u_R(\theta, a) = -(a - v(\theta))^2$, $u_S(\theta, a) = -(a - b(\theta))^2$).

**Theorem 3.** *For either $\mathcal{U} \in \{\mathcal{U}_{\mathrm{all}}, \mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}\}$ and any finite effective $(\Theta, E, M)$, the following are equivalent:*
- *(i) $\forall \mu \in \Delta^\circ(\Theta)\;\forall (u_S, u_R) \in \mathcal{U},\; V_{\mathrm{commit}} = V_{\mathrm{PBE}}$;*
- *(ii) $\exists \mu \in \Delta^\circ(\Theta)\;\forall (u_S, u_R) \in \mathcal{U},\; V_{\mathrm{commit}} = V_{\mathrm{PBE}}$;*
- *(iii) $(\Theta, E, M)$ satisfies $\mathsf{(C_{\mathrm{all}})}$.*

#### Proof of Theorem 3

**Sufficiency ((iii) $\implies$ (i)):** Decompose additively over connected components $C = (\Theta_C, E_C)$ of $G_M$.
- If $|E_C| = 1$, every type sends the unique message, and both values equal $\max_{a \in A} \sum_{\Theta_C} \mu(\theta) u_R(\theta, a)$.
- If $|\Theta_C| = 1$, say $\Theta_C = \{\theta\}$, then every $m \in E_C$ has $M^{-1}(m) = \{\theta\}$. Setting $\beta(\cdot \mid m) = \delta_\theta$ and $g(m) = \delta_{a^*_\theta}$ ($a^*_\theta \in \arg\max_a u_R(\theta, a)$) on every $m \in E_C$ with any $\sigma(\cdot \mid \theta) \in \Delta(M(\theta))$ gives a PBE (sender is indifferent across identical actions) achieving first-best $\mu(\theta) u_R(\theta, a^*_\theta) \ge V_{\mathrm{commit}}|_C$ for completely arbitrary $(u_S, u_R)$.

**Necessity ((ii) $\implies$ (iii)):** Fix arbitrary $\mu \in \Delta^\circ(\Theta)$ and assume $\neg \mathsf{(C_{\mathrm{all}})}$.

- **Case 1: $\neg \mathsf{(C_{\mathrm{SI}})}$.**
  - For $\mathcal{U}_{\mathrm{all}}$: since $\mathcal{U}_{\mathrm{SI}} \subseteq \mathcal{U}_{\mathrm{all}}$, Theorem 2(1) immediately produces $(u_S, u_R) \in \mathcal{U}_{\mathrm{all}}$ with $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$.
  - For $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$: let $(\theta_0, S_0, E_0)$ be given by Lemma 2.1 ($\delta = \mu(S_0)/|M(\theta_0)| \in (0, 1)$, $\mu_{\min} = \min_{\theta \notin S_0} \mu(\theta) > 0$). Set
    $$\eta := \min\!\left(\frac{\delta}{5},\; \frac{\mu_{\min}}{4}\right) \in \Bigl(0, \frac{\delta}{4}\Bigr),$$
    $v(\theta) = b(\theta) = 1$ for $\theta \in S_0$, and $v(\theta) = 0, b(\theta) = \frac{1}{2} + \eta$ for $\theta \notin S_0$.
    - *Commitment:* Set $g(E_0) = \delta_1$ and $g(E \setminus E_0) = \delta_{2\eta}$. Types in $S_0$ uniquely prefer $E_0$ ($0$ loss); types off $S_0$ are indifferent because $|1 - (\frac{1}{2} + \eta)| = \frac{1}{2} - \eta = |2\eta - (\frac{1}{2} + \eta)|$, so by Property 1 they select $E \setminus E_0$, yielding
      $$-V_{\mathrm{commit}} \;\le\; (1 - \mu(S_0))(2\eta)^2 \;\le\; 4\eta^2.$$
    - *PBE:* Strict concavity forces deterministic $a(m) = \mathbb{E}_{\beta(\cdot \mid m)}[v(\theta)] = \beta(S_0 \mid m)$. At $m^*$ from (A), $a(m^*) \in [\delta, 1] \subseteq [2\eta, 1]$ (since $2\eta < \frac{\delta}{2} < \delta$), so $|a(m^*) - (\frac{1}{2} + \eta)| \le \frac{1}{2} - \eta$. Because $m^* \in M(\theta_1)$, sender IC for $\theta_1$ requires every $m \in \mathrm{supp}(\sigma(\cdot \mid \theta_1))$ to satisfy $|a(m) - (\frac{1}{2} + \eta)| \le \frac{1}{2} - \eta$, forcing $a(m) \ge 2\eta$.
      For every on-path $m$ ($p_\sigma(m) > 0$), write $p_0(m) := \sum_{\theta \in S_0} \mu(\theta)\sigma(m \mid \theta)$ and $p_1(m) := \sum_{\theta \notin S_0} \mu(\theta)\sigma(m \mid \theta)$, so $a(m) = \frac{p_0(m)}{p_0(m) + p_1(m)}$ and $1 - a(m) = \frac{p_1(m)}{p_0(m) + p_1(m)}$. This yields the **exact quadratic-error identity**:
      $$p_0(m)(1 - a(m))^2 + p_1(m)a(m)^2 = \frac{p_0(m)p_1(m)^2 + p_1(m)p_0(m)^2}{(p_0(m) + p_1(m))^2} = \frac{p_0(m)p_1(m)}{p_0(m) + p_1(m)} = p_1(m)\,a(m).$$
      Summing this nonnegative loss over all on-path messages and keeping the terms $m \in \mathrm{supp}(\sigma(\cdot \mid \theta_1))$ (where $p_1(m) \ge \mu(\theta_1)\sigma(m \mid \theta_1)$ and $a(m) \ge 2\eta$):
      $$-\text{Payoff}(\sigma, g, \beta) = \sum_{m : p_\sigma(m) > 0} p_1(m)\,a(m) \;\ge\; \sum_{m \in \mathrm{supp}(\sigma(\cdot \mid \theta_1))} \mu(\theta_1)\sigma(m \mid \theta_1)\cdot 2\eta = 2\mu(\theta_1)\eta \;\ge\; 2\mu_{\min}\eta.$$
      Since $\eta \le \frac{\mu_{\min}}{4} \implies 4\eta^2 \le \mu_{\min}\eta < 2\mu_{\min}\eta$, we obtain $-V_{\mathrm{PBE}} \ge 2\mu_{\min}\eta > 4\eta^2 \ge -V_{\mathrm{commit}}$, i.e., $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$.

- **Case 2: $\mathsf{(C_{\mathrm{SI}})} \wedge \neg \mathsf{(C_{\mathrm{all}})}$.**
  Some connected component $C = (\Theta_C, E_C)$ satisfies $|\Theta_C| \ge 2$ and $|E_C| \ge 2$. By $\mathsf{(C_{\mathrm{SI}})}$, every $\theta \in \Theta_C$ has a singleton message $m_\theta \in M(\theta)$ ($M^{-1}(m_\theta) = \{\theta\}$). By connectivity of $C$ and $|\Theta_C| \ge 2$, there exists a shared message $m_0 \in E_C$ with distinct $\theta_1, \theta_2 \in M^{-1}(m_0)$.
  - **Subcase $\mathcal{U}_{\mathrm{all}}$ (finite $|A| \ge 3$):** Pick distinct $a_1, a_2, a_3 \in A$ (pad extras as copies of $a_3$), and set:
    - $\theta_1$: $u_R = (\frac{10}{\mu(\theta_1)},\, 0,\, -\frac{1}{100})$, $u_S = (0, 1, -10)$;
    - $\theta_2$: $u_R = (0,\, \frac{10}{\mu(\theta_2)},\, -\frac{1}{100})$, $u_S = (1, 0, -10)$;
    - $\theta \notin \{\theta_1, \theta_2\}$: $u_R = (0,\, 0,\, -\frac{1}{100})$, $u_S = (0, 0, -10)$.
    - *Commitment:* $g(m_{\theta_1}) = \delta_{a_1}$, $g(m_{\theta_2}) = \delta_{a_2}$, and $g(m) = \delta_{a_3}$ for all $m \notin \{m_{\theta_1}, m_{\theta_2}\}$. Because $m_{\theta_1}, m_{\theta_2}$ are singletons, $\theta_1$ uniquely chooses $m_{\theta_1}$ ($0 > -10$), $\theta_2$ uniquely chooses $m_{\theta_2}$ ($0 > -10$), and all other types receive $a_3$, giving
      $$V_{\mathrm{commit}} \;\ge\; 10 + 10 - (1 - \mu(\theta_1) - \mu(\theta_2))\frac{1}{100} \;\ge\; 19.99.$$
    - *PBE:* For **every** $\theta \in \Theta$, $u_R(\theta, a_3) = -\frac{1}{100} < 0 \le u_R(\theta, a_1)$, so $a_3$ (and copies) is strictly dominated everywhere, forcing $\mathrm{supp}(g(m)) \subseteq \{a_1, a_2\}$ for all $m \in E$. Write $g(m_0) = p\,\delta_{a_1} + (1 - p)\,\delta_{a_2}$ ($p \in [0, 1]$), let $U_1, U_2$ be the equilibrium expected sender utilities of $\theta_1, \theta_2$, and let $q_i := \sum_{m \in M(\theta_i)} \sigma(m \mid \theta_i)g(m)(a_i)$ be the total probability $\theta_i$ induces $a_i$. Then $U_1 = 1 - q_1$ and $U_2 = 1 - q_2$. Since $m_0 \in M(\theta_1) \cap M(\theta_2)$, sender IC gives $U_1 \ge 1 - p$ and $U_2 \ge p$, hence $U_1 + U_2 \ge (1 - p) + p = 1$. Therefore,
      $$\text{Payoff}(\sigma, g, \beta) = 10(q_1 + q_2) = 10\bigl(2 - (U_1 + U_2)\bigr) \;\le\; 10,$$
      so $V_{\mathrm{PBE}} \le 10 < 19.99 \le V_{\mathrm{commit}}$.
  - **Subcase $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$ ($A = [0, 1]$):** Set $v(\theta_1) = \frac{2}{5}, b(\theta_1) = \frac{3}{5}$; $v(\theta_2) = \frac{3}{5}, b(\theta_2) = \frac{2}{5}$; and $v(\theta) = b(\theta) = \frac{1}{2}$ for all $\theta \notin \{\theta_1, \theta_2\}$.
    - *Commitment:* Set $g(m) = \delta_{v(\theta)}$ on every singleton message $m \in E_C$ of $\theta \in \Theta_C$, $g(m) = \delta_0$ on every non-singleton message $m \in E_C$, and $g(m) = \delta_{\frac{1}{2}}$ on $E \setminus E_C$. Every $\theta \in \Theta_C$ strictly prefers $v(\theta)$ to $0$ ($|\frac{2}{5} - \frac{3}{5}| = \frac{1}{5} < \frac{3}{5}$, $|\frac{3}{5} - \frac{2}{5}| = \frac{1}{5} < \frac{2}{5}$, and $|\frac{1}{2} - \frac{1}{2}| = 0 < \frac{1}{2}$) and cannot access other types' singletons; types outside $\Theta_C$ receive $\frac{1}{2} = v(\theta)$. Thus $V_{\mathrm{commit}} = 0$.
    - *PBE:* Every $m \in E$ has deterministic $a(m) = \mathbb{E}_{\beta(\cdot \mid m)}[v(\theta)] \in [\frac{2}{5}, \frac{3}{5}]$. Setting $a_0 := a(m_0) \in [\frac{2}{5}, \frac{3}{5}]$: since $b(\theta_1) = \frac{3}{5} \ge a(m)$ everywhere, $u_S(\theta_1, a(m))$ is strictly increasing on $[\frac{2}{5}, \frac{3}{5}]$, so $m_0 \in M(\theta_1)$ forces $a(m) \ge a_0$ for all $m \in \mathrm{supp}(\sigma(\cdot \mid \theta_1))$; symmetrically, $b(\theta_2) = \frac{2}{5} \le a(m)$ forces $a(m) \le a_0$ for all $m \in \mathrm{supp}(\sigma(\cdot \mid \theta_2))$. Hence
      $$-\text{Payoff}(\sigma, g, \beta) \;\ge\; \mu(\theta_1)\left(a_0 - \frac{2}{5}\right)^2 + \mu(\theta_2)\left(\frac{3}{5} - a_0\right)^2.$$
      Minimizing this strictly convex quadratic over $a_0 \in \mathbb{R}$ at $a_0^* = \frac{\frac{2}{5}\mu(\theta_1) + \frac{3}{5}\mu(\theta_2)}{\mu(\theta_1) + \mu(\theta_2)}$ yields
      $$-V_{\mathrm{PBE}} \;\ge\; \frac{1}{25}\frac{\mu(\theta_1)\mu(\theta_2)}{\mu(\theta_1) + \mu(\theta_2)} > 0 = -V_{\mathrm{commit}},$$
      so $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$. $\blacksquare$

---

### 5.2 Proposition 4 (Pure-Sender PBE vs. Mixed PBE in Regime I, `prop4_pure_vs_mixed_pbe`)

Consider binary acceptance games ($A = \{0, 1\}$, $u_S(\theta, a) = a$, $u_R(\theta, a) = a v(\theta)$, $w(\theta) := \mu(\theta)v(\theta)$, $w(T) := \sum_{\theta \in T} w(\theta)$), which lie in Regime I so $V_{\mathrm{PBE}} = V_{\mathrm{commit}}$ always.

**Statement.**
1. *(Normality fails pure-sender equivalence even with a grand message)*
   - On normal $\mathcal{F}_3 = \{\{0\}, \{0, 1\}, \{0, 2\}\}$ (`F3_normal`) with uniform $\mu = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$ and $v = (-30, \frac{33}{2}, \frac{33}{2})$ ($w = (-10, \frac{11}{2}, \frac{11}{2})$), no pure-sender PBE exists: $V_{\mathrm{pure\text{-}PBE}} = -\infty < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.
   - On normal + grand-message $\mathcal{F}_4 = \{\{0\}, \{0, 1\}, \{0, 2\}, \{0, 1, 2, 3\}\}$ (`F4_normal`) with uniform $\mu = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$ and $v = (-40, 22, 22, -40)$ ($w = (-10, \frac{11}{2}, \frac{11}{2}, -10)$), pure-sender PBEs exist, yet $V_{\mathrm{pure\text{-}PBE}} = 0 < 1 = V_{\mathrm{commit}} = V_{\mathrm{PBE}}$.
2. *(Laminarity suffices, `laminar_pure_pbe_eq_commit`)* For every laminar $(\Theta, E, M)$, every $\mu \in \Delta^\circ(\Theta)$, and every $v \in \mathbb{R}^\Theta$, $V_{\mathrm{pure\text{-}PBE}} = V_{\mathrm{commit}}$.

#### Proof of Proposition 4

**Part 1:** Both $\mathcal{F}_3$ and $\mathcal{F}_4$ are normal (each type's smallest support containing it is its maximal-evidence message: $m^*_0 = \{0\}, m^*_1 = \{0, 1\}, m^*_2 = \{0, 2\}$, and $m^*_3 = \{0, 1, 2, 3\}$ on $\mathcal{F}_4$).
- **Common value $V_{\mathrm{commit}} = V_{\mathrm{PBE}} = 1$:** Let $q_1, q_2 \in [0, 1]$ be the acceptance probabilities achieved by types $1, 2$ under any commitment policy $p : E \to [0, 1]$. Because type $0$ can send every message available to $1$ and $2$, type $0$ achieves at least $\max(q_1, q_2)$, while on $\mathcal{F}_4$ type $3$ has $w(3) = -10 < 0$. Hence receiver payoff is at most
  $$-10\max(q_1, q_2) + \frac{11}{2}q_1 + \frac{11}{2}q_2 \;\le\; \Bigl(-10 + \frac{11}{2} + \frac{11}{2}\Bigr)\max(q_1, q_2) = \max(q_1, q_2) \;\le\; 1,$$
  attained at $p(\{0, 1\}) = p(\{0, 2\}) = 1$ and $p = 0$ elsewhere. This is implemented in **mixed PBE** by having type $0$ mix $(\frac{1}{2}, \frac{1}{2})$ on $\{0, 1\}$ and $\{0, 2\}$, types $1, 2$ send $\{0, 1\}, \{0, 2\}$ (giving posterior weights $-5 + \frac{11}{2} = +\frac{1}{2} > 0 \implies p = 1$ on both), type $3$ (on $\mathcal{F}_4$) send $\{0, 1, 2, 3\}$ (weight $-10 < 0 \implies p = 0$), and off-path $\{0\}$ carry belief $\delta_0$ ($p = 0$).
- **Nonexistence on $\mathcal{F}_3$ ($V_{\mathrm{pure\text{-}PBE}} = -\infty$):** In any pure-sender PBE, types $1, 2$ must send their unique messages $\{0, 1\}, \{0, 2\}$. Whichever single message type $0$ chooses receives negative total weight ($w(0) = -10 < 0$ on $\{0\}$, or $w(0) + w(i) = -10 + \frac{11}{2} = -\frac{9}{2} < 0$ on $\{0, i\}$), forcing $p = 0$ there, while at least one unchosen $\{0, j\}$ receives only type $j$ ($w(j) = \frac{11}{2} > 0$), forcing $p(\{0, j\}) = 1$, a strict profitable deviation for type $0$.
- **Strict gap on $\mathcal{F}_4$ ($V_{\mathrm{pure\text{-}PBE}} = 0 < 1$):**
  - *Exclusion of on-path mixed receiver responses:* Any nonempty subset $S \subseteq \{0, 1, 2, 3\}$ with $k \in \{0, 1, 2\}$ elements from $\{0, 3\}$ and $\ell \in \{0, 1, 2\}$ elements from $\{1, 2\}$ has weight $w(S) = -10k + \frac{11}{2}\ell$. Setting $w(S) = 0 \iff 20k = 11\ell$ has **no** solution for $(k, \ell) \neq (0, 0)$ with $k, \ell \in \{0, 1, 2\}$ (since $\gcd(20, 11) = 1$ forces $11 \mid k$). Thus **no nonempty subset of $w$ sums to $0$**. In any pure-sender PBE (even allowing mixed receiver strategies $p(m) \in [0, 1]$), each on-path message $m$ is sent by a nonempty subset $S_m \subseteq M^{-1}(m)$, so its posterior expected value $w(S_m)/\mu(S_m)$ is strictly nonzero, forcing $p(m) \in \{0, 1\}$ ($1$ if $w(S_m) > 0$, $0$ if $w(S_m) < 0$) on **every** on-path message!
  - *Upper bound $V_{\mathrm{pure\text{-}PBE}} \le 0$:* Let $m_{\mathrm{all}} := \{0, 1, 2, 3\}$ (always on-path since $M(3) = \{m_{\mathrm{all}}\}$).
    - If $p(m_{\mathrm{all}}) = 1$, then because $m_{\mathrm{all}} \in M(\theta)$ for every $\theta \in \{0, 1, 2, 3\}$, sender IC forces every type's pure message to give $p = 1$. Total PBE receiver payoff would then be $w(\Theta) = -10 + \frac{11}{2} + \frac{11}{2} - 10 = -9 < 0$, which is impossible because receiver sequential rationality guarantees $\sum_{\theta \in S_m} w(\theta)p(m) \ge 0$ on every on-path message $m$ (as $p(m) = 0$ is always available).
    - Hence $p(m_{\mathrm{all}}) = 0$. Suppose some on-path message $m \in \{\{0\}, \{0, 1\}, \{0, 2\}\}$ had $p(m) = 1$. It cannot be $\{0\}$ ($w(0) = -10 < 0$), so $p(\{0, 1\}) = 1$ or $p(\{0, 2\}) = 1$. Since both messages lie in $M(0)$, sender IC forces type $0$'s pure message $m(0)$ to also have $p(m(0)) = 1$, forcing $m(0) \in \{\{0, 1\}, \{0, 2\}\}$. Without loss of generality $m(0) = \{0, 1\}$; then $0 \in S_{\{0, 1\}} \subseteq \{0, 1\}$, so $w(S_{\{0, 1\}}) \in \{-10, -\frac{9}{2}\} < 0$, forcing $p(\{0, 1\}) = 0$, contradiction.
    - Therefore every on-path message has $p(m) = 0$, yielding expected receiver payoff $0$.
  - *Existence achieving $0$:* All four types pool on $m_{\mathrm{all}}$ ($w(\Theta) = -9 < 0 \implies p(m_{\mathrm{all}}) = 0$), and every off-path message $m \in \{\{0\}, \{0, 1\}, \{0, 2\}\}$ is assigned admissible belief $\delta_0$ ($v(0) = -40 < 0 \implies p(m) = 0$). Hence $V_{\mathrm{pure\text{-}PBE}} = 0$.

**Part 2 (Laminarity suffices):** Let $(\Theta, E, M)$ be laminar.
1. *Layer-cake peeling for $V_{\mathrm{commit}}$:* For any commitment policy $p : E \to [0, 1]$, define $q(\theta) := \max_{m \in M(\theta)} p(m)$, $S_t := \{m \in E : p(m) \ge t\}$, and $T(S) := \bigcup_{m \in S} M^{-1}(m)$. Since $\theta \in T(S_t) \iff q(\theta) \ge t$,
   $$\sum_{\theta \in \Theta} w(\theta) q(\theta) = \int_0^1 w(T(S_t))\, dt \;\le\; \max_{S \subseteq E} w(T(S)),$$
   and conversely $p(m) = \mathbf{1}_{m \in S}$ attains $w(T(S))$. Let $S^* \subseteq E$ maximize $w(T(S))$ and set $T^* := T(S^*)$, so $w(T^*) = V_{\mathrm{commit}}$.
2. *Maximal-support partition $\mathcal{M}_{\mathrm{in}}$ of $T^*$:* Set $S_{\mathrm{acc}} := \{m \in E : M^{-1}(m) \subseteq T^*\}$, so $T(S_{\mathrm{acc}}) = T^*$. Pick one representative message per inclusion-maximal support in $\{M^{-1}(m) : m \in S_{\mathrm{acc}}\}$ to form $\mathcal{M}_{\mathrm{in}}$. Every $\theta \in T^*$ lies in some maximal support; for distinct $m_1, m_2 \in \mathcal{M}_{\mathrm{in}}$, neither support contains the other, so **laminarity** forces $M^{-1}(m_1) \cap M^{-1}(m_2) = \emptyset$. Thus $\{M^{-1}(m) : m \in \mathcal{M}_{\mathrm{in}}\}$ partitions $T^*$ disjointly. For each $m \in \mathcal{M}_{\mathrm{in}}$, $T(\mathcal{M}_{\mathrm{in}} \setminus \{m\}) = T^* \setminus M^{-1}(m)$, so optimality of $S^*$ yields
   $$w(T^*) \;\ge\; w(T^* \setminus M^{-1}(m)) = w(T^*) - w(M^{-1}(m)) \implies w(M^{-1}(m)) \;\ge\; 0.$$
3. *Maximal-residual partition $\mathcal{M}_{\mathrm{out}}$ of $\Theta \setminus T^*$:* For each $m \in E \setminus S_{\mathrm{acc}}$, the residual $R(m) := M^{-1}(m) \setminus T^*$ is nonempty. Intersecting the laminar property $M^{-1}(m_1) \cap M^{-1}(m_2) \in \{\emptyset, M^{-1}(m_1), M^{-1}(m_2)\}$ with $\Theta \setminus T^*$ shows the residual family $\{R(m) : m \in E \setminus S_{\mathrm{acc}}\}$ is also **laminar**. Pick one representative message per inclusion-maximal residual to form $\mathcal{M}_{\mathrm{out}}$. Every $\theta \in \Theta \setminus T^*$ has some $m \in M(\theta)$, which must lie in $E \setminus S_{\mathrm{acc}}$, so $\theta \in R(m)$; by laminarity and inclusion-maximality, $\{R(m) : m \in \mathcal{M}_{\mathrm{out}}\}$ partitions $\Theta \setminus T^*$ disjointly. Moreover, for **every** $m \in E \setminus S_{\mathrm{acc}}$, $T(S^* \cup \{m\}) = T^* \sqcup R(m)$, so optimality of $S^*$ yields
   $$w(T^*) \;\ge\; w(T^*) + w(R(m)) \implies w(R(m)) \;\le\; 0.$$
4. *Pure-sender PBE construction:*
   - Send each $\theta \in T^*$ purely to the unique $m \in \mathcal{M}_{\mathrm{in}}$ with $\theta \in M^{-1}(m)$, and each $\theta \in \Theta \setminus T^*$ purely to the unique $m \in \mathcal{M}_{\mathrm{out}}$ with $\theta \in R(m) \subseteq M^{-1}(m)$.
   - *On-path:* Every $m \in \mathcal{M}_{\mathrm{in}}$ is sent by $M^{-1}(m)$ with $w(M^{-1}(m)) \ge 0$, so $p(m) = 1$ is Bayes-optimal; every $m \in \mathcal{M}_{\mathrm{out}}$ is sent by $R(m)$ with $w(R(m)) \le 0$, so $p(m) = 0$ is Bayes-optimal.
   - *Off-path:* For off-path $m \in S_{\mathrm{acc}} \setminus \mathcal{M}_{\mathrm{in}}$, pick $\theta_m \in \arg\max_{\theta \in M^{-1}(m)} v(\theta)$, set $\beta(\cdot \mid m) = \delta_{\theta_m}$, and set $p(m) = 1$ if $v(\theta_m) \ge 0$ (equivalently $\max_{M^{-1}(m)} w \ge 0$) and $p(m) = 0$ if $v(\theta_m) < 0$ (equivalently $\max_{M^{-1}(m)} w < 0$). For off-path $m \in (E \setminus S_{\mathrm{acc}}) \setminus \mathcal{M}_{\mathrm{out}}$, since $R(m) \neq \emptyset$ and $w(R(m)) \le 0$, there exists $\theta_m \in R(m) \subseteq M^{-1}(m)$ with $w(\theta_m) \le 0$ (hence $v(\theta_m) \le 0$, as $\mu \in \Delta^\circ(\Theta)$); set $\beta(\cdot \mid m) = \delta_{\theta_m}$ and $p(m) = 0$, which is admissible and receiver-optimal.
   - *Sender IC & payoff:* Every $\theta \in T^*$ already obtains $p = 1$ (global maximum). Every $\theta \in \Theta \setminus T^*$ can only send messages $m \in M(\theta)$, all of which satisfy $M^{-1}(m) \not\subseteq T^*$ (i.e., $m \notin S_{\mathrm{acc}}$) and hence carry $p(m) = 0$; thus $\theta \notin T^*$ has no profitable deviation. Expected receiver payoff is $w(T^*) = V_{\mathrm{commit}}$, so $V_{\mathrm{pure\text{-}PBE}} = V_{\mathrm{commit}}$. $\blacksquare$

---

## Question 6: Required Counterfactual — Relaxing Full Support to Boundary Priors $\mu \in \Delta(\Theta)$

Throughout this section, let $S = (\Theta, E, M)$ be a finite effective evidence structure, let $\mu \in \Delta(\Theta)$ be an arbitrary (possibly boundary) prior with nonempty support $\Theta_\mu := \{\theta \in \Theta : \mu(\theta) > 0\} \subseteq \Theta$, and let $S_\mu := (\Theta_\mu, E_\mu, M_\mu)$ be the support-restricted evidence structure defined by $E_\mu := \bigcup_{\theta \in \Theta_\mu} M(\theta)$ and $M_\mu(\theta) := M(\theta)$ for $\theta \in \Theta_\mu$. Observe that:
- $S_\mu$ is a finite **effective** evidence structure (every $m \in E_\mu$ has $M_\mu^{-1}(m) = M^{-1}(m) \cap \Theta_\mu \neq \emptyset$);
- $\mu|_{\Theta_\mu} \in \Delta^\circ(\Theta_\mu)$ is a **full-support** prior on $\Theta_\mu$;
- Admissible PBE beliefs in the full game $S$ still satisfy $\mathrm{supp}(\beta(\cdot \mid m)) \subseteq M^{-1}(m)$ over **all** of $\Theta$ (not restricted to $\Theta_\mu$).

---

### 6(a) Regime I Under Boundary Priors, Breakdown of Prior-Quantifier Invariance, and Exact Proof Failures

1. **Regime I universal equivalence ($\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$) STILL holds for every boundary prior $\mu \in \Delta(\Theta)$.**
   - *Proof:* First, for **any** preference profile $(A, u_S, u_R)$, the expected receiver payoff $\sum_{\theta \in \Theta} \mu(\theta) \sum_{m \in M(\theta)} \sigma(m \mid \theta) \mathbb{E}_{g(m)}[u_R(\theta, a)]$ weights every $\theta \notin \Theta_\mu$ by $0$ and evaluates $g$ only on $E_\mu$. Restricting any commitment profile $(g, \sigma)$ of $S$ to $(g|_{E_\mu}, \sigma|_{\Theta_\mu})$ gives an IC commitment profile on $S_\mu$ with the exact same payoff (since $M(\theta) = M_\mu(\theta) \subseteq E_\mu$ for $\theta \in \Theta_\mu$). Conversely, any commitment profile $(g_\mu, \sigma_\mu)$ on $S_\mu$ extends to $S$ by assigning arbitrary $g(m) \in \Delta(A)$ on $m \in E \setminus E_\mu$ and arbitrary sender best responses $\sigma(\cdot \mid \theta)$ on $\theta \in \Theta \setminus \Theta_\mu$ with identical payoff. Thus, universally across all preference classes,
     $$V_{\mathrm{commit}}(S, \mu, u_S, u_R) \;=\; V_{\mathrm{commit}}(S_\mu, \mu|_{\Theta_\mu}, u_S|_{\Theta_\mu}, u_R|_{\Theta_\mu}). \tag{1}$$
   - Second, if $(A, u_S, u_R) \in \mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ on $S$, its restriction to $\Theta_\mu$ lies in $\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$ on $S_\mu$ (with the same $\phi, \gamma$ and restricted $s, c, h$). Applying **Theorem 1** (`theorem1_regime1_universal`) to the finite effective structure $S_\mu$ and full-support prior $\mu|_{\Theta_\mu} \in \Delta^\circ(\Theta_\mu)$ yields a PBE $(\sigma_\mu, g_\mu, \beta_\mu)$ of $S_\mu$ achieving $V_{\mathrm{commit}}(S_\mu, \mu|_{\Theta_\mu})$.
   - Third, by the **PBE Lifting Lemma** proved explicitly in part 6(b)(i) below, $(\sigma_\mu, g_\mu, \beta_\mu)$ lifts to a PBE $(\sigma, g, \beta)$ of $S$ attaining the exact same expected receiver payoff $V_{\mathrm{commit}}(S_\mu, \mu|_{\Theta_\mu}) = V_{\mathrm{commit}}(S, \mu)$. Since $V_{\mathrm{PBE}}(S, \mu) \le V_{\mathrm{commit}}(S, \mu)$, we conclude $V_{\mathrm{commit}}(S, \mu) = V_{\mathrm{PBE}}(S, \mu)$ for every $\mu \in \Delta(\Theta)$.

2. **Breakdown of prior-quantifier invariance ($\forall \mu \iff \exists \mu$) in Theorems 2 and 3:**
   When $\Delta^\circ(\Theta)$ is replaced by $\Delta(\Theta)$, the universal-quantifier statement still characterizes $\mathsf{(C_{\mathrm{SI}})}$ (Regime II) and $\mathsf{(C_{\mathrm{all}})}$ (Regime III):
   - Since $\Delta^\circ(\Theta) \subseteq \Delta(\Theta)$, $\forall \mu \in \Delta(\Theta)$ implies $\forall \mu \in \Delta^\circ(\Theta)$, which implies $\mathsf{(C_{\mathrm{SI}})}$ / $\mathsf{(C_{\mathrm{all}})}$ on $S$ by Theorems 2 and 3.
   - Conversely, both $\mathsf{(C_{\mathrm{SI}})}$ and $\mathsf{(C_{\mathrm{all}})}$ are hereditary to $S_\mu$ for every $\mu \in \Delta(\Theta)$: deleting types from a component with $|E_C| = 1$ keeps $|E_{C_\mu}| = 1$; deleting types from a component where every $\theta$ has a singleton $m_\theta$ keeps $M_\mu^{-1}(m_\theta) = \{\theta\}$; and deleting types from a component with $|\Theta_C| = 1$ leaves $|\Theta_{C_\mu}| = 1$ (if nonempty). Hence sufficiency on $S_\mu$ plus PBE lifting yields $V_{\mathrm{commit}}(S, \mu) = V_{\mathrm{PBE}}(S, \mu)$ for all $\mu \in \Delta(\Theta)$.

   However, **prior-quantifier invariance ($\forall \mu \in \Delta(\Theta) \iff \exists \mu \in \Delta(\Theta)$) completely fails**: the existential condition
   $$\exists \mu \in \Delta(\Theta)\;\forall (u_S, u_R) \in \mathcal{U},\quad V_{\mathrm{commit}}(S, \mu, u_S, u_R) = V_{\mathrm{PBE}}(S, \mu, u_S, u_R)$$
   becomes **vacuously true for every finite effective structure $S$** (even in Regime III, $\mathcal{U}_{\mathrm{all}}$), breaking $\exists \mu \implies \mathsf{(C_{\mathrm{SI}})} / \mathsf{(C_{\mathrm{all}})}$.

3. **Trivial witness breaking $\exists \mu \implies \mathsf{(C_{\mathrm{SI}})} / \mathsf{(C_{\mathrm{all}})}$:**
   Pick any single type $\theta^* \in \Theta$ and take the Dirac (point-mass) boundary prior $\mu := \delta_{\theta^*} \in \Delta(\Theta)$. Then $\Theta_\mu = \{\theta^*\}$ has $|\Theta_\mu| = 1$, so $S_\mu = (\{\theta^*\}, M(\theta^*), M|_{\{\theta^*\}})$ consists of a single connected component with $|\Theta_\mu| = 1$, satisfying $\mathsf{(C_{\mathrm{all}})}$ (and $\mathsf{(C_{\mathrm{SI}})}$). For **arbitrary** $(A, u_S, u_R)$, setting $\beta(\cdot \mid m) = \delta_{\theta^*}$ and $g(m) = \delta_{a^*_{\theta^*}}$ ($a^*_{\theta^*} \in \arg\max_a u_R(\theta^*, a)$) for all $m \in M(\theta^*)$ (and any admissible $\beta(\cdot \mid m) = \delta_{\theta_m}, g(m) = \delta_{a^*_{\theta_m}}$ for $m \notin M(\theta^*)$), with any $\sigma(\cdot \mid \theta^*) \in \Delta(M(\theta^*))$ and sender best responses on $\theta \neq \theta^*$, is a PBE achieving first-best $u_R(\theta^*, a^*_{\theta^*}) = V_{\mathrm{commit}}$. Hence $V_{\mathrm{commit}} = V_{\mathrm{PBE}}$ holds for all preferences regardless of $S$.

4. **Exact steps of the necessity proofs that fail without full support:**
   Let $(\theta_0, S_0, E_0)$ be the obstruction given by Lemma 2.1 on $S$:
   - **Failure of Averaging Principle (A) ($\delta > 0$ and strictly on-path $m^*$):** Without $\mu \in \Delta^\circ(\Theta)$, $S_0$ may receive zero prior mass ($\mu(S_0) = 0$, when $S_0 \cap \Theta_\mu = \emptyset$), making $\delta := \mu(S_0)/|M(\theta_0)| = 0$. Then pigeonhole averaging $\sum_{m \in M(\theta_0)} \sum_{\theta \in S_0} \mu(\theta)\sigma(m \mid \theta) = 0$ no longer guarantees that any $m^* \in M(\theta_0)$ is strictly on-path ($p_\sigma(m^*) > 0$ fails, so Bayes' rule need not constrain $\beta(\cdot \mid m^*)$), no longer forces $\beta(S_0 \mid m^*) \ge \delta > 0$, and renders every reciprocal parameter dividing by $\delta$ ($K = \frac{2}{\delta} + 1$, $K_2 = \frac{2M_2}{\delta}$, $L > \frac{1}{8\delta\sqrt{\mu_{\min}}}$, $K_4 = \frac{4}{\delta}$, $K_5 = \frac{2}{\delta}$) undefined.
   - **Failure of $\mu_{\min} > 0$ (zero-mass leaking type $\theta_1$):** Even if $\mu(S_0) > 0$, the quantity $\mu_{\min} := \min_{\theta \in \Theta \setminus S_0} \mu(\theta)$ vanishes whenever $(\Theta \setminus S_0) \setminus \Theta_\mu \neq \emptyset$. More specifically, the leaking type $\theta_1 \in \Theta \setminus S_0$ supplied by Property 2 of Lemma 2.1 can satisfy $\mu(\theta_1) = 0$. This both breaks every parameter dividing by $\mu_{\min}$ ($L = \frac{\mu(S_0)}{\mu_{\min}} + 1$, $M_2 = \frac{1-\mu(S_0)}{\mu_{\min}} + 1$, $L > \frac{1}{8\delta\sqrt{\mu_{\min}}}$) and collapses the receiver loss from luring $\theta_1$ onto the costly action to $\mu(\theta_1)\cdot \text{loss} = 0$, destroying the strict gap $V_{\mathrm{commit}} - V_{\mathrm{PBE}} \ge \mu_{\min} > 0$ (and $2\mu_{\min}\eta > 0$ in Theorem 3 Case 1).
   - **Failure in Theorem 3 Case 2 ($\mathsf{(C_{\mathrm{SI}})} \wedge \neg\mathsf{(C_{\mathrm{all}})}$):** For the shared-message pair $\theta_1, \theta_2 \in M^{-1}(m_0)$, either $\mu(\theta_1) = 0$ or $\mu(\theta_2) = 0$ breaks the $10/\mu(\theta_i)$ payoff normalization in $\mathcal{U}_{\mathrm{all}}$ and collapses the positive loss bound $\frac{1}{25}\frac{\mu(\theta_1)\mu(\theta_2)}{\mu(\theta_1) + \mu(\theta_2)} > 0$ to $0$ in $\mathcal{U}_{\mathrm{1D\text{-}quad\text{-}bias}}$.

---

### 6(b) Exact Characterization for a Fixed Boundary Prior $\mu \in \Delta(\Theta)$

**Theorem (Boundary-Prior Characterization).** *Fix any boundary prior $\mu \in \Delta(\Theta)$ with support $\Theta_\mu \subsetneq \Theta$, and let $S_\mu = (\Theta_\mu, E_\mu, M_\mu)$ be the support-restricted evidence structure. Then:*
1. *$V_{\mathrm{commit}}(S, \mu, u_S, u_R) = V_{\mathrm{PBE}}(S, \mu, u_S, u_R)$ holds for all $(u_S, u_R) \in \mathcal{U}_{\mathrm{SI}}$ (finite $|A| \ge 3$) **if and only if** $S_\mu$ satisfies $\mathsf{(C_{\mathrm{SI}})}$.*
2. *$V_{\mathrm{commit}}(S, \mu, u_S, u_R) = V_{\mathrm{PBE}}(S, \mu, u_S, u_R)$ holds for all $(u_S, u_R) \in \mathcal{U}_{\mathrm{all}}$ (finite $|A| \ge 3$) **if and only if** $S_\mu$ satisfies $\mathsf{(C_{\mathrm{all}})}$.*

#### Proof

##### Part (i): PBE Lifting from $S_\mu$ to $S$ and Sufficiency ($\Longleftarrow$)

**PBE Lifting Lemma.** *For any preference profile $(A, u_S, u_R)$ (with finite or compact convex $A$ and continuous $u_S, u_R$), every PBE $(\sigma_\mu, g_\mu, \beta_\mu)$ of $(S_\mu, \mu|_{\Theta_\mu})$ lifts to a PBE $(\sigma, g, \beta)$ of $(S, \mu)$ with the identical expected receiver payoff. Consequently, $V_{\mathrm{PBE}}(S, \mu, u_S, u_R) \ge V_{\mathrm{PBE}}(S_\mu, \mu|_{\Theta_\mu}, u_S|_{\Theta_\mu}, u_R|_{\Theta_\mu})$.*

*Proof of Lifting Lemma.* Given a PBE $(\sigma_\mu, g_\mu, \beta_\mu)$ of $S_\mu$, construct $(\sigma, g, \beta)$ on $S$ as follows:
1. **Receiver strategy $g$ and beliefs $\beta$ on $E_\mu$:** For every $m \in E_\mu$, set $g(m) := g_\mu(m)$, and extend $\beta_\mu(\cdot \mid m)$ by zero outside $\Theta_\mu$:
   $$\beta(\theta \mid m) := \begin{cases} \beta_\mu(\theta \mid m) & \theta \in \Theta_\mu, \\ 0 & \theta \in \Theta \setminus \Theta_\mu. \end{cases}$$
2. **Receiver strategy $g$ and beliefs $\beta$ on $E \setminus E_\mu$:** Since $S$ is effective, every $m \in E \setminus E_\mu$ has $M^{-1}(m) \neq \emptyset$ (necessarily $M^{-1}(m) \subseteq \Theta \setminus \Theta_\mu$). Pick an arbitrary $\theta_m \in M^{-1}(m)$ and a maximizer $a^*_{\theta_m} \in \arg\max_{a \in A} u_R(\theta_m, a)$ (existing by compactness/finiteness of $A$ and continuity of $u_R$), and set $\beta(\cdot \mid m) := \delta_{\theta_m}$ and $g(m) := \delta_{a^*_{\theta_m}}$.
3. **Sender strategy $\sigma$ on $\Theta$:** For every $\theta \in \Theta_\mu$, set $\sigma(\cdot \mid \theta) := \sigma_\mu(\cdot \mid \theta)$ (supported on $M_\mu(\theta) = M(\theta) \subseteq E_\mu$). For every $\theta \in \Theta \setminus \Theta_\mu$, choose an arbitrary best response $m(\theta) \in \arg\max_{m \in M(\theta)} \mathbb{E}_{g(m)}[u_S(\theta, a)]$ (nonempty since $M(\theta)$ is finite nonempty) and set $\sigma(\cdot \mid \theta) := \delta_{m(\theta)}$.

Verify every PBE requirement on $S$:
- *Sender feasibility & sequential rationality:* For $\theta \in \Theta_\mu$, $M(\theta) = M_\mu(\theta) \subseteq E_\mu$ and $g|_{E_\mu} = g_\mu$, so $\sigma_\mu(\cdot \mid \theta)$ remains feasible and sender-optimal. For $\theta \in \Theta \setminus \Theta_\mu$, both hold by construction of $m(\theta)$.
- *Off-path and global belief admissibility:* For $m \in E_\mu$, $\mathrm{supp}(\beta(\cdot \mid m)) = \mathrm{supp}(\beta_\mu(\cdot \mid m)) \subseteq M_\mu^{-1}(m) = M^{-1}(m) \cap \Theta_\mu \subseteq M^{-1}(m)$. For $m \in E \setminus E_\mu$, $\mathrm{supp}(\beta(\cdot \mid m)) = \{\theta_m\} \subseteq M^{-1}(m)$.
- *Bayes' rule on path:* Because $\mu(\theta) = 0$ for all $\theta \in \Theta \setminus \Theta_\mu$, the total probability of any message $m \in E$ is
  $$p_\sigma(m) = \sum_{\theta \in \Theta} \mu(\theta)\sigma(m \mid \theta) = \sum_{\theta \in \Theta_\mu} \mu(\theta)\sigma_\mu(m \mid \theta) = \begin{cases} p_{\sigma_\mu}(m) & m \in E_\mu, \\ 0 & m \in E \setminus E_\mu. \end{cases}$$
  - For $m \in E \setminus E_\mu$: $p_\sigma(m) = 0$ (even if zero-prior types send $m$), so $m$ is off-path and Bayes' rule imposes no constraint.
  - For $m \in E_\mu$ with $p_\sigma(m) > 0$: we have $p_{\sigma_\mu}(m) = p_\sigma(m) > 0$. For $\theta \in \Theta_\mu$, $\beta(\theta \mid m) = \beta_\mu(\theta \mid m) = \frac{\mu(\theta)\sigma_\mu(m \mid \theta)}{p_{\sigma_\mu}(m)} = \frac{\mu(\theta)\sigma(m \mid \theta)}{p_\sigma(m)}$; for $\theta \notin \Theta_\mu$, $\beta(\theta \mid m) = 0 = \frac{0 \cdot \sigma(m \mid \theta)}{p_\sigma(m)}$. Hence Bayes' rule holds identically at every on-path message!
- *Receiver sequential rationality:* For $m \in E_\mu$, $\sum_{\theta \in \Theta} \beta(\theta \mid m)\mathbb{E}_\nu[u_R(\theta, a)] = \sum_{\theta \in \Theta_\mu} \beta_\mu(\theta \mid m)\mathbb{E}_\nu[u_R(\theta, a)]$, maximized by $g(m) = g_\mu(m)$. For $m \in E \setminus E_\mu$, $\sum_{\theta \in \Theta} \beta(\theta \mid m)\mathbb{E}_\nu[u_R(\theta, a)] = \mathbb{E}_\nu[u_R(\theta_m, a)]$, maximized by $g(m) = \delta_{a^*_{\theta_m}}$.
- *Payoff preservation:* Since $\mu(\theta) = 0$ on $\Theta \setminus \Theta_\mu$, the expected receiver payoff of $(\sigma, g, \beta)$ in $S$ equals that of $(\sigma_\mu, g_\mu, \beta_\mu)$ in $S_\mu$. $\square$

**Sufficiency ($\Longleftarrow$):**
- If $S_\mu$ satisfies $\mathsf{(C_{\mathrm{SI}})}$, then for every $(u_S, u_R) \in \mathcal{U}_{\mathrm{SI}}$, its restriction to $\Theta_\mu$ lies in $\mathcal{U}_{\mathrm{SI}}$ on $S_\mu$. Since $\mu|_{\Theta_\mu} \in \Delta^\circ(\Theta_\mu)$, **Theorem 2** gives $V_{\mathrm{PBE}}(S_\mu, \mu|_{\Theta_\mu}) = V_{\mathrm{commit}}(S_\mu, \mu|_{\Theta_\mu})$. Combining with (1) and the PBE Lifting Lemma yields
  $$V_{\mathrm{commit}}(S, \mu) = V_{\mathrm{commit}}(S_\mu, \mu|_{\Theta_\mu}) = V_{\mathrm{PBE}}(S_\mu, \mu|_{\Theta_\mu}) \le V_{\mathrm{PBE}}(S, \mu) \le V_{\mathrm{commit}}(S, \mu),$$
  so $V_{\mathrm{commit}}(S, \mu) = V_{\mathrm{PBE}}(S, \mu)$.
- Identically, if $S_\mu$ satisfies $\mathsf{(C_{\mathrm{all}})}$, then for every $(u_S, u_R) \in \mathcal{U}_{\mathrm{all}}$, **Theorem 3** on $(S_\mu, \mu|_{\Theta_\mu})$ together with (1) and the PBE Lifting Lemma gives $V_{\mathrm{commit}}(S, \mu) = V_{\mathrm{PBE}}(S, \mu)$.

##### Part (ii): Necessity ($\Longrightarrow$) and Why Zero-Prior Types Cannot Break the Constructions via Off-Path Punishments

A subtle danger under boundary priors is that for an **off-path** message $m \in E_\mu$, admissible PBE beliefs in $S$ belong to $\Delta(M^{-1}(m))$ rather than $\Delta(M_\mu^{-1}(m))$, so the receiver in $S$ can place off-path belief on zero-prior types $\theta \in M^{-1}(m) \cap (\Theta \setminus \Theta_\mu)$ to punish deviations. In general, this can make $V_{\mathrm{PBE}}(S, \mu)$ strictly exceed $V_{\mathrm{PBE}}(S_\mu, \mu|_{\Theta_\mu})$. However, in the necessity constructions we specify the utilities of **all** types in $\Theta$—including $\Theta \setminus \Theta_\mu$—so that global strict dominance eliminates off-path punishment actions altogether:

1. **Necessity for $\mathcal{U}_{\mathrm{SI}}$ (suppose $S_\mu$ violates $\mathsf{(C_{\mathrm{SI}})}$):**
   Apply **Lemma 2.1** (`structural_obstruction`) to the finite effective structure $S_\mu = (\Theta_\mu, E_\mu, M_\mu)$ with full-support prior $\mu|_{\Theta_\mu} \in \Delta^\circ(\Theta_\mu)$. This yields $\theta_0 \in \Theta_\mu$, nonempty proper $S_0 \subsetneq \Theta_\mu$, and nonempty proper $E_0 \subsetneq E_\mu$ with $E_0 \subseteq M(\theta_0)$ satisfying Properties 1–2 on $S_\mu$, with
   $$\mu(S_0) = \sum_{\theta \in S_0} \mu(\theta) \in (0, 1), \qquad \mu_{\min} := \min_{\theta \in \Theta_\mu \setminus S_0} \mu(\theta) > 0, \qquad \delta := \frac{\mu(S_0)}{|M(\theta_0)|} \in (0, 1).$$
   Pick distinct $a_0, a_1, a_2 \in A$ (pad extras as copies of $a_0$), set $u_S = (0, 0, 1)$, $K := \frac{2}{\delta} + 1$, $L := \frac{\mu(S_0)}{\mu_{\min}} + 1$, and define $u_R$ across **all** of $\Theta$ by:
   - $u_R(\theta, \cdot) = (KL - 1,\, 0,\, KL)$ for $\theta \in S_0$;
   - $u_R(\theta, \cdot) = (-1,\, L,\, 0)$ for **every** $\theta \in \Theta \setminus S_0$ (covering **both** $\Theta_\mu \setminus S_0$ and all zero-prior types $\Theta \setminus \Theta_\mu$).

   - *Commitment lower bound:* $g(E_0) = \delta_{a_0}$ and $g(E \setminus E_0) = \delta_{a_1}$ yields $u_S = 0$ everywhere; routing $S_0$ into $E_0$ and $\Theta_\mu \setminus S_0$ into $E_\mu \setminus E_0 \subseteq E \setminus E_0$ (Property 1 on $S_\mu$; zero-prior types carry weight $0$) gives
     $$V_{\mathrm{commit}}(S, \mu) \;\ge\; \mu(S_0)(KL - 1) + (1 - \mu(S_0))L.$$
   - *Why zero-prior types cannot defeat the PBE upper bound:* Let $(\sigma, g, \beta)$ be any PBE of $S$.
     1. **Global strict dominance over all of $\Theta$:** Because $u_R(\theta, a_0) < u_R(\theta, a_2)$ holds for **every** $\theta \in \Theta$—explicitly including every zero-prior type $\theta \in \Theta \setminus \Theta_\mu$—no admissible belief $\beta(\cdot \mid m) \in \Delta(M^{-1}(m))$ (even one supported entirely on $\Theta \setminus \Theta_\mu$ off path) can make $a_0$ (or any padded copy) a receiver best response. Hence $\mathrm{supp}(g(m)) \subseteq \{a_1, a_2\}$ for **every** $m \in E$.
     2. **Strictly on-path $m^*$ excludes zero-prior types via Bayes' rule:** By Property 2 on $S_\mu$, every $\theta \in S_0 \subseteq \Theta_\mu$ satisfies $M(\theta) = M(\theta_0)$, so pigeonhole averaging gives $m^* \in M(\theta_0)$ with $\sum_{\theta \in S_0} \mu(\theta)\sigma(m^* \mid \theta) \ge \delta > 0$. Therefore $p_\sigma(m^*) = \sum_{\theta \in \Theta_\mu} \mu(\theta)\sigma(m^* \mid \theta) \in [\delta, 1]$, so $m^*$ is **strictly on-path**. By Bayes' rule at $m^*$, every zero-prior type $\theta \in \Theta \setminus \Theta_\mu$ receives posterior probability $\beta(\theta \mid m^*) = \frac{0 \cdot \sigma(m^* \mid \theta)}{p_\sigma(m^*)} = 0$, and $\beta(S_0 \mid m^*) \ge \delta$.
     3. Thus $\mathbb{E}_{\beta(\cdot \mid m^*)}[u_R(\theta, a_2)] = \beta(S_0 \mid m^*)KL \ge (2 + \delta)L > (1 - \beta(S_0 \mid m^*))L = \mathbb{E}_{\beta(\cdot \mid m^*)}[u_R(\theta, a_1)]$, forcing $g(m^*) = \delta_{a_2}$ ($u_S = 1$). Property 2 on $S_\mu$ supplies a positive-prior leaking type $\theta_1 \in \Theta_\mu \setminus S_0$ with $m^* \in M(\theta_1)$ and $\mu(\theta_1) \ge \mu_{\min} > 0$, locking $\theta_1$ onto $\delta_{a_2}$ ($u_R = 0$). Hence $V_{\mathrm{PBE}}(S, \mu) \le \mu(S_0)KL + (1 - \mu(S_0) - \mu_{\min})L$, giving $V_{\mathrm{commit}}(S, \mu) - V_{\mathrm{PBE}}(S, \mu) \ge \mu_{\min} > 0$.

2. **Necessity for $\mathcal{U}_{\mathrm{all}}$ (suppose $S_\mu$ violates $\mathsf{(C_{\mathrm{all}})}$):**
   - If $S_\mu$ also violates $\mathsf{(C_{\mathrm{SI}})}$, then since $\mathcal{U}_{\mathrm{SI}} \subseteq \mathcal{U}_{\mathrm{all}}$, part (1) above immediately produces $(u_S, u_R) \in \mathcal{U}_{\mathrm{all}}$ with $V_{\mathrm{commit}}(S, \mu) > V_{\mathrm{PBE}}(S, \mu)$.
   - Otherwise, $S_\mu$ satisfies $\mathsf{(C_{\mathrm{SI}})}$ and violates $\mathsf{(C_{\mathrm{all}})}$. Then some connected component $C_\mu = (\Theta_{C_\mu}, E_{C_\mu})$ of $S_\mu$ has $|\Theta_{C_\mu}| \ge 2$, $|E_{C_\mu}| \ge 2$, singleton messages $m_\theta \in M_\mu(\theta)$ with $M_\mu^{-1}(m_\theta) = \{\theta\}$ for all $\theta \in \Theta_{C_\mu}$, and a shared message $m_0 \in E_{C_\mu}$ with distinct positive-prior types $\theta_1, \theta_2 \in M_\mu^{-1}(m_0) \subseteq \Theta_\mu$ (so $\mu(\theta_1) > 0, \mu(\theta_2) > 0$).
   - Pick distinct $a_1, a_2, a_3 \in A$ (pad extras as copies of $a_3$), and define $(u_S, u_R) \in \mathcal{U}_{\mathrm{all}}$ across **all** of $\Theta$ by:
     - $\theta_1$: $u_R = (\frac{10}{\mu(\theta_1)},\, 0,\, -\frac{1}{100})$, $u_S = (0, 1, -10)$;
     - $\theta_2$: $u_R = (0,\, \frac{10}{\mu(\theta_2)},\, -\frac{1}{100})$, $u_S = (1, 0, -10)$;
     - **Every $\theta \in \Theta \setminus \{\theta_1, \theta_2\}$** (explicitly including **all zero-prior types** $\theta \in \Theta \setminus \Theta_\mu$): $u_R = (0,\, 0,\, -\frac{1}{100})$, $u_S = (0, 0, -10)$.
   - *Commitment lower bound:* Set $g(m_{\theta_1}) = \delta_{a_1}$, $g(m_{\theta_2}) = \delta_{a_2}$, and $g(m) = \delta_{a_3}$ for all $m \notin \{m_{\theta_1}, m_{\theta_2}\}$. Because $M_\mu^{-1}(m_{\theta_1}) = \{\theta_1\}$ and $M_\mu^{-1}(m_{\theta_2}) = \{\theta_2\}$, neither $\theta_1$ nor $\theta_2$ can send the other's message, and no $\theta \in \Theta_\mu \setminus \{\theta_1, \theta_2\}$ can send either (even if a zero-prior type can send $m_{\theta_1}$ or $m_{\theta_2}$, its contribution to expected receiver payoff is $0$). Thus $V_{\mathrm{commit}}(S, \mu) \ge 10 + 10 - \frac{1}{100} = 19.99$.
   - *Why zero-prior types cannot defeat the PBE upper bound via off-path punishments at $m_0$:* Notice that in this case $m_0$ **can** be off-path in PBE, so Bayes' rule does **not** prevent $\beta(\cdot \mid m_0)$ from placing weight on zero-prior types $\theta \in M^{-1}(m_0) \cap (\Theta \setminus \Theta_\mu)$. Crucially, however, because $u_R(\theta, a_3) = -\frac{1}{100} < 0 \le u_R(\theta, a_1)$ holds for **every** $\theta \in \Theta$—including **every** zero-prior type $\theta \in \Theta \setminus \Theta_\mu$—action $a_3$ (and all padded copies) is strictly dominated by $a_1$ under **every** belief $\beta(\cdot \mid m) \in \Delta(\Theta)$! Consequently, even under arbitrary off-path beliefs supported on $\Theta \setminus \Theta_\mu$, receiver sequential rationality forces $\mathrm{supp}(g(m)) \subseteq \{a_1, a_2\}$ for **every** $m \in E$ (including off-path $m_0$). Writing $g(m_0) = p\,\delta_{a_1} + (1 - p)\,\delta_{a_2}$ ($p \in [0, 1]$), sender IC at $m_0 \in M(\theta_1) \cap M(\theta_2)$ still enforces $U_1 \ge 1 - p$ and $U_2 \ge p$, hence $U_1 + U_2 \ge 1$, and therefore
     $$V_{\mathrm{PBE}}(S, \mu) \;\le\; 10\bigl(2 - (U_1 + U_2)\bigr) \;\le\; 10 < 19.99 \;\le\; V_{\mathrm{commit}}(S, \mu). \qquad \blacksquare$$

---

### 6(c) Application to `exAll_not_Normal` Under $\mu_1 = (0, \frac{1}{2}, \frac{1}{2})$ and $\mu_2 = (\frac{1}{2}, \frac{1}{2}, 0)$

Recall `exAll_not_Normal`: $\Theta = \{0, 1, 2\}$, $E = \{0, 1\}$, $M(0) = \{0, 1\}$, $M(1) = \{0\}$, $M(2) = \{1\}$. (Under any full-support prior $\mu \in \Delta^\circ(\Theta)$, it violates $\mathrm{Normal}$, $\mathsf{(C_{\mathrm{SI}})}$, and $\mathsf{(C_{\mathrm{all}})}$, so zero value of commitment holds only in Regime I.)

#### (i) Prior $\mu_1 = (0, \frac{1}{2}, \frac{1}{2})$
- **Support-restricted structure $S_{\mu_1} = (\Theta_{\mu_1}, E_{\mu_1}, M_{\mu_1})$:**
  - $\Theta_{\mu_1} = \{1, 2\}$;
  - $E_{\mu_1} = M(1) \cup M(2) = \{0, 1\}$;
  - $M_{\mu_1}(1) = \{0\}$, $M_{\mu_1}(2) = \{1\}$ (supports: $M_{\mu_1}^{-1}(0) = \{1\}$, $M_{\mu_1}^{-1}(1) = \{2\}$).
- **Combinatorial classification of $S_{\mu_1}$:** The bipartite incidence graph $G_{M_{\mu_1}}$ splits into **two disconnected singleton components**, $C_1 = (\{1\}, \{0\})$ and $C_2 = (\{2\}, \{1\})$, each with $|\Theta_C| = 1$ and $|E_C| = 1$. Therefore, $S_{\mu_1}$ satisfies **$\mathsf{(C_{\mathrm{all}})}$** (and hence also $\mathsf{(C_{\mathrm{SI}})}$, $\mathrm{Normal}$, and $\mathrm{Laminar}$).
- **Regime verdict under $\mu_1$:**
  - **Regime I ($\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$):** **Holds** ($V_{\mathrm{commit}} = V_{\mathrm{PBE}}$), by part 6(a).
  - **Regime II ($\mathcal{U}_{\mathrm{SI}}$):** **Holds** ($V_{\mathrm{commit}} = V_{\mathrm{PBE}}$), by part 6(b) since $S_{\mu_1} \in \mathsf{(C_{\mathrm{SI}})}$.
  - **Regime III ($\mathcal{U}_{\mathrm{all}}$):** **Holds** ($V_{\mathrm{commit}} = V_{\mathrm{PBE}}$), by part 6(b) since $S_{\mu_1} \in \mathsf{(C_{\mathrm{all}})}$.
  *(Intuitively, removing type $0$ from the prior support disconnects types $1$ and $2$ onto disjoint singletons, making full revelation automatic on path under Bayes' rule.)*

#### (ii) Prior $\mu_2 = (\frac{1}{2}, \frac{1}{2}, 0)$
- **Support-restricted structure $S_{\mu_2} = (\Theta_{\mu_2}, E_{\mu_2}, M_{\mu_2})$:**
  - $\Theta_{\mu_2} = \{0, 1\}$;
  - $E_{\mu_2} = M(0) \cup M(1) = \{0, 1\}$;
  - $M_{\mu_2}(0) = \{0, 1\}$, $M_{\mu_2}(1) = \{0\}$ (supports: $M_{\mu_2}^{-1}(0) = \{0, 1\}$, $M_{\mu_2}^{-1}(1) = \{0\}$).
- **Combinatorial classification of $S_{\mu_2}$:** Up to relabeling messages $0 \leftrightarrow 1$, $S_{\mu_2}$ is isomorphic to **`exNormal_not_CSI` (the 2-type Dye structure)**. It has a single connected component $C = (\{0, 1\}, \{0, 1\})$ with $|\Theta_C| = 2$ and $|E_C| = 2$. Although $S_{\mu_2}$ is **Normal** (and Laminar), it **violates $\mathsf{(C_{\mathrm{SI}})}$** (since $|E_C| = 2 > 1$ while type $1$'s sole message $0$ has support $M_{\mu_2}^{-1}(0) = \{0, 1\}$, so type $1$ lacks a singleton message) and therefore also **violates $\mathsf{(C_{\mathrm{all}})}$**.
- **Regime verdict under $\mu_2$:**
  - **Regime I ($\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$):** **Holds** ($V_{\mathrm{commit}} = V_{\mathrm{PBE}}$), by part 6(a).
  - **Regime II ($\mathcal{U}_{\mathrm{SI}}$):** **Fails** ($\exists (u_S, u_R) \in \mathcal{U}_{\mathrm{SI}}$ with $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$), by part 6(b) since $S_{\mu_2} \notin \mathsf{(C_{\mathrm{SI}})}$. *(Explicit verification via 6(b)(ii): $\theta_0 = 1$, $S_0 = \{1\}$, $E_0 = \{0\}$, $\delta = \frac{1}{2}$, $\mu_{\min} = \frac{1}{2}$, $K = 5$, $L = 2$, $u_S = (0, 0, 1)$, $u_R(1, \cdot) = (9, 0, 10)$, $u_R(0, \cdot) = u_R(2, \cdot) = (-1, 2, 0)$ yields $V_{\mathrm{commit}} \ge \frac{11}{2} > 5 \ge V_{\mathrm{PBE}}$.)*
  - **Regime III ($\mathcal{U}_{\mathrm{all}}$):** **Fails** ($\exists (u_S, u_R) \in \mathcal{U}_{\mathrm{all}}$ with $V_{\mathrm{commit}} > V_{\mathrm{PBE}}$), by part 6(b) since $S_{\mu_2} \notin \mathsf{(C_{\mathrm{all}})}$ (and $\mathcal{U}_{\mathrm{SI}} \subseteq \mathcal{U}_{\mathrm{all}}$).

| Boundary Prior on `exAll_not_Normal` | $S_\mu$ Identification | Highest Satisfied Class | Regime I ($\mathcal{U}_{\mathrm{1D\text{-}aff\text{-}conc}}$) | Regime II ($\mathcal{U}_{\mathrm{SI}}$) | Regime III ($\mathcal{U}_{\mathrm{all}}$) |
| :--- | :--- | :--- | :---: | :---: | :---: |
| $\mu_1 = (0, \frac{1}{2}, \frac{1}{2})$ | Two isolated singletons: $M_{\mu_1}(1)=\{0\}, M_{\mu_1}(2)=\{1\}$ | $\mathsf{(C_{\mathrm{all}})}$ | **Holds** | **Holds** | **Holds** |
| $\mu_2 = (\frac{1}{2}, \frac{1}{2}, 0)$ | 2-type Dye (`exNormal_not_CSI`): $M_{\mu_2}(0)=\{0,1\}, M_{\mu_2}(1)=\{0\}$ | $\mathrm{Normal}$ ($\notin \mathsf{(C_{\mathrm{SI}})}$) | **Holds** | **Fails** | **Fails** |
