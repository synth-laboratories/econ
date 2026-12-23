# Supplied mathematical argument

These are scoped notes provided for rederivation. The submission must independently check all calculations and justify any corrections.

## Statement

### Primitives and Decision Tree
Let $\mathcal{T} = (V, E, v_{\mathrm{root}})$ be a known finite rooted tree whose vertex set $V$ is partitioned into:
- **Chance nodes** $C$, where each $c \in C$ has a finite nonempty set of outgoing outcomes $O(c)$ (each $o \in O(c)$ indexing a child $\mathrm{child}(c, o)$). Let $W_C := \sum_{c \in C} |O(c)|$.
- **Receiver decision nodes** $V_R$, partitioned into a finite family of **information sets** $\mathcal{I}$. Each $I \in \mathcal{I}$ has a finite nonempty set of available actions $A(I)$, and every $v \in I$ has outgoing edges labeled by $A(I)$ to children $\mathrm{child}(v, a)$.
- **Terminal nodes** $Z$ (the leaves of $\mathcal{T}$), equipped with known payoffs $f : Z \to [0, 1]$ (sender) and $u : Z \to [0, 1]$ (receiver).

**Perfect recall.** For any node $w \in V$, let $\mathrm{path}_R(w) = ((v_1, a_1), \dots, (v_m, a_m))$ be the sequence of receiver decision nodes and actions strictly preceding $w$ along the unique path from $v_{\mathrm{root}}$ to $w$, and let $\mathrm{seq}(w) = ((I(v_1), a_1), \dots, (I(v_m), a_m))$ be the corresponding sequence of information sets and actions (empty when $m = 0$). Perfect recall requires that for every $I \in \mathcal{I}$ and all $v, v' \in I$, $\mathrm{seq}(v) = \mathrm{seq}(v')$; we denote this common sequence by $\mathrm{seq}(I)$. Consequently, no root-to-leaf path visits any information set twice, and the relation "$I'$ has immediate preceding receiver decision $(I, a)$" (i.e., the last entry of $\mathrm{seq}(I')$ is $(I, a)$) induces a finite forest on $\mathcal{I}$. Let $\mathcal{I}_{\mathrm{init}} := \{I \in \mathcal{I} : \mathrm{seq}(I) = \emptyset\}$, and for each $I \in \mathcal{I}$ let $\mathrm{Sub}(I) := \{I' \in \mathcal{I} : I' = I \text{ or } \exists a \in A(I),\ (I, a) \in \mathrm{seq}(I')\}$.

**Unknown chance law.** A chance law is a tuple $p = (p_c)_{c \in C} \in \mathcal{P} := \prod_{c \in C} \Delta(O(c))$, where $\Delta(O(c))$ is the probability simplex over $O(c)$. The true chance law $p \in \mathcal{P}$ is fixed across rounds and unknown to both sender and receiver. For any $q \in \mathcal{P}$ and $w \in V$, let
$$q(w) := \prod_{(c, o) \prec w} q_c(o)$$
be the chance-probability product along the unique path from $v_{\mathrm{root}}$ to $w$ (with empty product $1$).

### Direct Signaling Schemes, Payoffs, and Persuasiveness
A **direct signaling scheme** (in behavior form) is a tuple $\varphi = (\varphi(\cdot \mid v))_{v \in V_R} \in \Phi := \prod_{v \in V_R} \Delta(A(I(v)))$. (As verified in the Adversarial checks, allowing correlated/mixed direct signaling schemes yields the exact same feasible set of $(F, U, D)$ triples because the receiver receives no further signals after deviating.) For any $\varphi \in \Phi$ and $w \in V$ with $\mathrm{path}_R(w) = ((v_1, a_1), \dots, (v_m, a_m))$, let $x_\varphi(w) := \prod_{j=1}^m \varphi(a_j \mid v_j)$ (with $x_\varphi(w) = 1$ if $m = 0$).

Under obedience and chance law $q \in \mathcal{P}$, the terminal node $z \in Z$ is reached with probability $q(z) x_\varphi(z)$, giving expected sender and receiver payoffs:
$$F(\varphi; q) := \sum_{z \in Z} q(z) x_\varphi(z) f(z), \qquad U(\varphi; q) := \sum_{z \in Z} q(z) x_\varphi(z) u(z).$$

**Recommendation histories and deviation policies.** Under obedience prior to reaching $I \in \mathcal{I}$, the receiver's past recommendations coincide with the actions in $\mathrm{seq}(I)$, which are uniquely determined by $I$. Upon receiving recommendation $r \in A(I)$ at $I$, the receiver's observable recommendation history is uniquely indexed by $h = (I, r) \in \mathcal{H} := \{(I, r) : I \in \mathcal{I},\ r \in A(I)\}$. Write $h' = (I', a') \prec h = (I, r)$ if $(I', a') \in \mathrm{seq}(I)$. A set $S \subseteq \mathcal{H}$ is **prefix-free** if no $h', h \in S$ satisfy $h' \prec h$.

A **deterministic continuation strategy** from $I \in \mathcal{I}$ (using no further signals) is a map $\sigma : \mathrm{Sub}(I) \to \bigcup_{I' \in \mathrm{Sub}(I)} A(I')$ with $\sigma(I') \in A(I')$ for all $I' \in \mathrm{Sub}(I)$. Let $\Sigma(I)$ be the finite set of such continuations.
- Under a **single-history deviation** at $h = (I, r) \in \mathcal{H}$ with continuation $\sigma \in \Sigma(I)$, the receiver obeys $\varphi$ everywhere except upon observing $(I, r)$, where the receiver stops following recommendations and executes $\sigma$. Its expected receiver payoff under $q \in \mathcal{P}$ is
  $$U_{I, r, \sigma}(\varphi; q) := U(\varphi; q) + G_{I, r, \sigma}(\varphi; q),$$
  where the deviation gain is
  Here $z \succeq w$ denotes that terminal $z$ is a descendant of $w$, including $z=w$. Thus a recommendation that immediately reaches a terminal contributes to the obedience term.
  $$G_{I, r, \sigma}(\varphi; q) := \sum_{v \in I} x_\varphi(\mathrm{child}(v, r)) \sum_{\substack{z \succ v:\\ \forall (v', a') \in \mathrm{path}_R(z) \setminus \mathrm{path}_R(v),\\ a' = \sigma(I(v'))}} q(z) u(z) \;-\; \sum_{v \in I} \sum_{z \succeq \mathrm{child}(v, r)} q(z) x_\varphi(z) u(z).$$
  Deviating at the empty history $\emptyset$ (never following recommendations) using $\sigma_\emptyset \in \prod_{I_0 \in \mathcal{I}_{\mathrm{init}}} \Sigma(I_0)$ yields payoff $U_{\emptyset, \sigma_\emptyset}(\varphi; q) = U(\varphi; q) + \sum_{I_0 \in \mathcal{I}_{\mathrm{init}}} \sum_{r_0 \in A(I_0)} G_{I_0, r_0, \sigma_\emptyset|_{I_0}}(\varphi; q)$.
- More generally, a **(deterministic) stopping-and-deviating policy** is a pair $\pi = (S, (\sigma_h)_{h \in S})$ where $S \subseteq \mathcal{H}$ is prefix-free and $\sigma_h \in \Sigma(I)$ for each $h = (I, r) \in S$. Let $\Pi$ be the finite set of all such policies (note $S = \emptyset$ represents full obedience). Because the events of reaching $h \in S$ under $(\varphi, \text{obey})$ are pairwise disjoint, the expected receiver payoff of $\pi$ against $\varphi$ under $q \in \mathcal{P}$ is
  $$U(\pi; \varphi, q) = U(\varphi; q) + \sum_{h \in S} G_{h, \sigma_h}(\varphi; q) = \sum_{z \in Z} q(z) x_{\varphi, \pi}(z) u(z),$$
  where $x_{\varphi, \pi}(w)$ is defined explicitly in Lemma 1 below.

Define the single-trigger and multi-trigger optimal deviation payoffs:
$$D_{\mathrm{single}}(\varphi; q) := \max\Bigl\{U(\varphi; q),\ \max_{(I, r) \in \mathcal{H},\ \sigma \in \Sigma(I)} U_{I, r, \sigma}(\varphi; q)\Bigr\}, \qquad D_{\mathrm{multi}}(\varphi; q) := \max_{\pi \in \Pi} U(\pi; \varphi, q).$$
Let $D(\varphi; q)$ denote the receiver's optimal deviation payoff in the problem statement (whether read as selecting a single recommendation history or as allowing a stopping rule across several recommendation histories). The single-trigger maximum uses obedience and deviations triggered after a recommendation. The upper bound also covers ignoring the first recommendation and stopping before a recommendation whenever those options are available. By Lemma 0, we have:
1. $U(\varphi; q) \le D_{\mathrm{single}}(\varphi; q) \le D(\varphi; q) \le D_{\mathrm{multi}}(\varphi; q)$ for all $\varphi \in \Phi, q \in \mathcal{P}$;
2. **Persuasiveness is identical under both recommendation-history readings:** $D_{\mathrm{single}}(\varphi; q) = U(\varphi; q) \iff D(\varphi; q) = U(\varphi; q) \iff D_{\mathrm{multi}}(\varphi; q) = U(\varphi; q) \iff \forall (I, r) \in \mathcal{H},\ \forall \sigma \in \Sigma(I),\ G_{I, r, \sigma}(\varphi; q) \le 0$.

Let $\Phi_{\mathrm{pers}}(q) := \{\varphi \in \Phi : D_{\mathrm{multi}}(\varphi; q) = U(\varphi; q)\}$. The benchmark sender value is
$$F^*(q) := \max_{\varphi \in \Phi_{\mathrm{pers}}(q)} F(\varphi; q).$$

### Online Learning Protocol and Main Theorems
Over rounds $t = 1, \dots, T$:
1. Before round $t$, using only past observations $(z_1, \dots, z_{t-1})$ (and possibly internal randomness), the learner commits to a direct signaling scheme $\psi_t \in \Phi$.
2. A fresh independent realization from $p$ is drawn, the receiver follows $\psi_t$'s recommendations, and a terminal node $z_t \in Z$ is reached with $\Pr(z_t = z \mid \mathcal{F}_{t-1}) = p(z) x_{\psi_t}(z)$.
3. The learner observes $z_t$ (hence the unique path from $v_{\mathrm{root}}$ to $z_t$ and the outcomes of chance nodes along that path, with no observation of off-path chance outcomes).

The cumulative **sender regret** and **receiver persuasiveness violation** are
$$R_S(T; p) := \sum_{t=1}^T \bigl(F^*(p) - F(\psi_t; p)\bigr), \qquad R_R(T; p) := \sum_{t=1}^T \bigl(D(\psi_t; p) - U(\psi_t; p)\bigr).$$

**Theorem 1 (Achievability for all $\alpha \in [1/2, 1]$).**
Fix any finite single-receiver perfect-recall decision tree $\mathcal{T}$ with payoffs in $[0, 1]$, any $\alpha \in [1/2, 1]$, any horizon $T \ge 1$, and any confidence parameter $\delta \in (0, 1)$. There exists a deterministic online learner (OP-RP, parameterized by $\mathcal{T}, \alpha, T, \delta$) such that for **every** unknown chance law $p \in \mathcal{P}$, with probability at least $1 - \delta$:
- If $|C| = 0$ or $|V_R| = 0$, then $R_S(T; p) = 0$ and $R_R(T; p) = 0$ with probability $1$.
- If $|C| \ge 1$ and $|V_R| \ge 1$, letting $B_{\mathrm{conf}} := \sqrt{\frac{1}{2}\ln\bigl(\frac{16 T W_C}{\delta}\bigr)} > 1$ and $L := 2\ln\bigl(\frac{3|C|}{\delta}\bigr) > 0$, we have simultaneously:
  $$R_S(T; p) \le \sum_{t=1}^T \bigl[F^*(p) - F(\psi_t; p)\bigr]_+ \le 256 W_C^2 B_{\mathrm{conf}}^2 T^\alpha + 16 W_C B_{\mathrm{conf}} (L + 1) T^{\alpha/2} + 8 W_C B_{\mathrm{conf}} T^{1/2} + 4 W_C B_{\mathrm{conf}} (L + 1),$$
  $$R_R(T; p) \le \sum_{t=1}^T \bigl(D_{\mathrm{multi}}(\psi_t; p) - U(\psi_t; p)\bigr) \le T^{1 - \alpha/2} + 8 W_C B_{\mathrm{conf}} T^{1/2} + 4 W_C B_{\mathrm{conf}} (L + 1).$$
In particular, for every fixed $2/3 < \alpha \le 1$, simultaneously $R_S(T; p) = O\bigl(W_C^2 T^\alpha \log^{3/2}(16 T W_C / \delta)\bigr)$ and $R_R(T; p) = O\bigl(W_C T^{1 - \alpha/2} \log^{3/2}(16 T W_C / \delta)\bigr)$ uniformly over $p \in \mathcal{P}$. (An unknown-$T$ anytime variant with the same rates via doubling epochs is verified in Adversarial checks.)

## Argument

### Part I: Structural Lemmas for Extensive-Form Persuasion

#### Lemma 0 (Equivalence of Persuasiveness, Well-Definedness of $F^*$, and Dominance of $D_{\mathrm{multi}}$)
1. For every $\varphi \in \Phi$ and $q \in \mathcal{P}$, $U(\varphi; q) \le D_{\mathrm{single}}(\varphi; q) \le D(\varphi; q) \le D_{\mathrm{multi}}(\varphi; q)$, and $D_{\mathrm{multi}}(\varphi; q) = U(\varphi; q) \iff \forall (I, r) \in \mathcal{H},\ \forall \sigma \in \Sigma(I),\ G_{I, r, \sigma}(\varphi; q) \le 0$.
2. For every compact nonempty subset $Q \subseteq \mathcal{P}$, the set $\{(\varphi, q) \in \Phi \times Q : D_{\mathrm{multi}}(\varphi; q) = U(\varphi; q)\}$ is nonempty and compact. In particular, $F^*(q)$ is well-defined and attained for every $q \in \mathcal{P}$.

*Proof.*
(1) Any deterministic single-history deviation at $h = (I, r)$ with continuation $\sigma$ is the policy $\pi = (\{h\}, \sigma) \in \Pi$. Any empty-history deviation $\sigma_\emptyset$ has the exact same terminal distribution as $\pi = (S_0, (\sigma_\emptyset|_{I_0})) \in \Pi$ where $S_0 = \{(I_0, r_0) : I_0 \in \mathcal{I}_{\mathrm{init}}, r_0 \in A(I_0)\}$ (which is prefix-free since $\mathrm{seq}(I_0) = \emptyset$). Stopping at an info set $I$ *before* observing $r \in A(I)$ with continuation $\sigma \in \Sigma(I)$ has the exact same terminal distribution as stopping at $\{(I, r) : r \in A(I)\}$ with $\sigma$ on each branch. Any randomized stopping rule or randomized continuation yields an expected payoff that is a convex combination of deterministic policies in $\Pi$ (by linearity of expectation and Kuhn's equivalence for the finite single-agent perfect-recall continuation tree), hence $\le D_{\mathrm{multi}}(\varphi; q)$. Finally, since $U(\pi; \varphi, q) - U(\varphi; q) = \sum_{h \in S} G_{h, \sigma_h}(\varphi; q)$ for every $\pi = (S, (\sigma_h)) \in \Pi$, $D_{\mathrm{multi}}(\varphi; q) = U(\varphi; q)$ holds iff $G_{h, \sigma}(\varphi; q) \le 0$ for all $h \in \mathcal{H}$ and $\sigma \in \Sigma(I(h))$.

(2) Fix any $q \in Q$. Let $\varphi_{\mathrm{full}}(q) \in \Phi$ be a deterministic full-information receiver-optimal scheme computed by backward induction on $\mathcal{T}$ under $q$ (at each $v \in V_R$, recommend an action maximizing the receiver's continuation payoff from $v$ under $q$). Since at every node $v \in V_R$ the recommended action already attains the maximum receiver payoff achievable even with full knowledge of $v$, no deviation at any $(I, r)$ can improve upon it, so $G_{I, r, \sigma}(\varphi_{\mathrm{full}}(q); q) \le 0$ for all $(I, r, \sigma)$; thus $(\varphi_{\mathrm{full}}(q), q)$ is feasible, proving nonemptiness. Since $\Phi$ and $Q$ are compact and each $G_{I, r, \sigma}(\varphi; q)$ is a polynomial (hence continuous) function on $\Phi \times Q$, the intersection $\{(\varphi, q) \in \Phi \times Q : \forall (I, r, \sigma),\ G_{I, r, \sigma}(\varphi; q) \le 0\}$ is closed in the compact set $\Phi \times Q$, hence compact. Since $F(\varphi; q)$ is continuous, its maximum is attained. $\square$

---

#### Lemma 1 (Exact Sequence-Form Realization and Revelation-Principle Projection $\mathrm{RP}(\varphi, \pi)$)
Fix any direct signaling scheme $\varphi \in \Phi$ and any stopping-and-deviating policy $\pi = (S, (\sigma_h)_{h \in S}) \in \Pi$. For every node $w \in V$ with $\mathrm{path}_R(w) = ((v_1, a_1), \dots, (v_m, a_m))$ and $I_j := I(v_j)$, define
$$x_{\varphi, \pi}(w) := \mathbf{1}\bigl(\forall j \le m,\ (I_j, a_j) \notin S\bigr)\prod_{j=1}^m \varphi(a_j \mid v_j) \;+\; \sum_{k=1}^m \mathbf{1}\bigl(\forall j < k,\ (I_j, a_j) \notin S\bigr)\Bigl(\prod_{j=1}^{k-1}\varphi(a_j \mid v_j)\Bigr) \sum_{\substack{r_k \in A(I_k):\\ (I_k, r_k) \in S}} \varphi(r_k \mid v_k)\,\mathbf{1}\bigl(\forall j \in \{k,\dots,m\},\ \sigma_{(I_k, r_k)}(I_j) = a_j\bigr),$$
with empty products equal to $1$ and empty sums equal to $0$ (so $x_{\varphi,\pi}(w) = 1$ when $m = 0$). Then:
1. $x_{\varphi, \pi}(w) \ge 0$ for all $w \in V$, $x_{\varphi, \pi}(v_{\mathrm{root}}) = 1$, $x_{\varphi, \pi}(\mathrm{child}(c, o)) = x_{\varphi, \pi}(c)$ for all $c \in C, o \in O(c)$, and for every $v \in V_R$,
   $$\sum_{a \in A(I(v))} x_{\varphi, \pi}(\mathrm{child}(v, a)) = x_{\varphi, \pi}(v).$$
2. Defining the direct signaling scheme $\psi = \mathrm{RP}(\varphi, \pi) \in \Phi$ by
   $$\psi(a \mid v) := \begin{cases} \dfrac{x_{\varphi, \pi}(\mathrm{child}(v, a))}{x_{\varphi, \pi}(v)} & \text{if } x_{\varphi, \pi}(v) > 0, \\[6pt] \dfrac{1}{|A(I(v))|} & \text{if } x_{\varphi, \pi}(v) = 0, \end{cases}$$
   we have $x_\psi(w) = x_{\varphi, \pi}(w)$ for **every** $w \in V$.
3. Consequently, for **every** chance law $q \in \mathcal{P}$,
   $$U(\mathrm{RP}(\varphi, \pi); q) = \sum_{z \in Z} q(z) x_{\varphi, \pi}(z) u(z) = U(\pi; \varphi, q).$$

*Proof.*
(1) Nonnegativity, $x_{\varphi, \pi}(v_{\mathrm{root}}) = 1$, and invariance across chance edges are immediate from the definition. Fix $v \in V_R$ with $\mathrm{path}_R(v) = ((v_1, a_1), \dots, (v_{m-1}, a_{m-1}))$ ($m \ge 1$), and write $v_m := v$, $I_m := I(v)$. For any $a_m \in A(I_m)$, $\mathrm{path}_R(\mathrm{child}(v, a_m)) = ((v_1, a_1), \dots, (v_m, a_m))$. Summing $x_{\varphi, \pi}(\mathrm{child}(v, a_m))$ over $a_m \in A(I_m)$:
- For each $k \in \{1, \dots, m - 1\}$ and each $(I_k, r_k) \in S$, since $\sigma_{(I_k, r_k)}(I_m)$ is a unique element of $A(I_m)$, $\sum_{a_m \in A(I_m)} \mathbf{1}(\sigma_{(I_k, r_k)}(I_m) = a_m) = 1$. Thus the $k \in \{1, \dots, m - 1\}$ terms sum exactly to the $k \in \{1, \dots, m - 1\}$ terms of $x_{\varphi, \pi}(v)$.
- Combining the $k = m$ term and the "never hit $S$" term gives
  $$\mathbf{1}\bigl(\forall j < m,\ (I_j, a_j) \notin S\bigr)\Bigl(\prod_{j=1}^{m-1} \varphi(a_j \mid v_j)\Bigr) \left[ \sum_{\substack{r_m \in A(I_m):\\ (I_m, r_m) \notin S}} \varphi(r_m \mid v_m) + \sum_{\substack{r_m \in A(I_m):\\ (I_m, r_m) \in S}} \varphi(r_m \mid v_m)\sum_{a_m \in A(I_m)} \mathbf{1}\bigl(\sigma_{(I_m, r_m)}(I_m) = a_m\bigr) \right].$$
  The inner sum over $a_m$ equals $1$, so the bracket equals $\sum_{r_m \in A(I_m)} \varphi(r_m \mid v_m) = 1$, yielding the "never hit $S$" term of $x_{\varphi, \pi}(v)$. Hence $\sum_{a_m \in A(I_m)} x_{\varphi, \pi}(\mathrm{child}(v, a_m)) = x_{\varphi, \pi}(v)$.

(2) By (1), $\psi(\cdot \mid v) \in \Delta(A(I(v)))$ for every $v \in V_R$. We prove $x_\psi(w) = x_{\varphi, \pi}(w)$ by induction on the depth of $w$. At $v_{\mathrm{root}}$, $x_\psi(v_{\mathrm{root}}) = 1 = x_{\varphi, \pi}(v_{\mathrm{root}})$. Across any chance edge $(c, o)$, $x_\psi(\mathrm{child}(c, o)) = x_\psi(c) = x_{\varphi, \pi}(c) = x_{\varphi, \pi}(\mathrm{child}(c, o))$. Across any receiver edge $(v, a)$: if $x_{\varphi, \pi}(v) > 0$, then $x_\psi(\mathrm{child}(v, a)) = x_\psi(v)\psi(a \mid v) = x_{\varphi, \pi}(v) \cdot \frac{x_{\varphi, \pi}(\mathrm{child}(v, a))}{x_{\varphi, \pi}(v)} = x_{\varphi, \pi}(\mathrm{child}(v, a))$; if $x_{\varphi, \pi}(v) = 0$, then by (1) and nonnegativity we also have $x_{\varphi, \pi}(\mathrm{child}(v, a)) = 0 = 0 \cdot \psi(a \mid v) = x_\psi(\mathrm{child}(v, a))$.

(3) Under $(\varphi, \pi)$ with chance law $q$, the disjoint partition of plays reaching terminal node $z$ according to whether $S$ is never hit or first hit at receiver step $k \in \{1, \dots, m\}$ gives reaching probability $q(z) x_{\varphi, \pi}(z)$. By (2), this equals $q(z) x_\psi(z)$ for every $z \in Z$, hence $U(\psi; q) = U(\pi; \varphi, q)$. $\square$

---

#### Lemma 2 (Exact Composition and Contraction of $D_{\mathrm{multi}}$ under $\mathrm{RP}$)
For every direct signaling scheme $\varphi \in \Phi$, every stopping-and-deviating policy $\pi = (S, (\sigma_h)_{h \in S}) \in \Pi$ with $\psi := \mathrm{RP}(\varphi, \pi)$, and every stopping-and-deviating policy $\tau = (T, (\rho_g)_{g \in T}) \in \Pi$, there exists a stopping-and-deviating policy $\tilde{\tau} = (\tilde{S}, (\tilde{\sigma}_h)_{h \in \tilde{S}}) \in \Pi$ such that
$$x_{\psi, \tau}(z) = x_{\varphi, \tilde{\tau}}(z) \qquad \text{for every terminal node } z \in Z.$$
Consequently, for **every** chance law $q \in \mathcal{P}$, $U(\tau; \mathrm{RP}(\varphi, \pi), q) = U(\tilde{\tau}; \varphi, q)$, and therefore
$$D_{\mathrm{multi}}(\mathrm{RP}(\varphi, \pi); q) \le D_{\mathrm{multi}}(\varphi; q).$$

*Proof.*
Construct $\tilde{\tau} = (\tilde{S}, (\tilde{\sigma}_h)_{h \in \tilde{S}}) \in \Pi$ explicitly as follows:
1. Let $\tilde{S} := \{h \in S \cup T : \nexists h' \in S \cup T \text{ with } h' \prec h\}$ be the set of prefix-minimal elements of $S \cup T$. By construction $\tilde{S}$ is prefix-free.
2. For each $h \in \tilde{S} \setminus S$ (so $h \in T \setminus S$), set $\tilde{\sigma}_h := \rho_h$.
3. For each $h = (I_0, r_0) \in \tilde{S} \cap S$ and every $I' \in \mathrm{Sub}(I_0)$, let $((I_0, a_0), \dots, (I_{d-1}, a_{d-1}))$ be the unique suffix of $\mathrm{seq}(I')$ starting at $I_0$ (empty if $d = 0$, i.e., $I' = I_0$), and write $I_d := I'$. Check whether there exists an index $j \in \{0, \dots, d\}$ such that:
   $$\forall i < j,\ \bigl(a_i = \sigma_h(I_i) \text{ and } (I_i, a_i) \notin T\bigr), \qquad \text{and} \qquad (I_j, \sigma_h(I_j)) \in T.$$
   Note that if such a $j$ exists, it is unique (for any $j' > j$, the first condition at $i = j$ would contradict $(I_j, \sigma_h(I_j)) \in T$). If such a $j$ exists, set $g := (I_j, \sigma_h(I_j)) \in T$ and define $\tilde{\sigma}_h(I') := \rho_g(I')$ (valid since $I' \in \mathrm{Sub}(I_j)$). Otherwise, define $\tilde{\sigma}_h(I') := \sigma_h(I')$.

Now fix any terminal node $z \in Z$ with $\mathrm{path}_R(z) = ((v_1, a_1), \dots, (v_m, a_m))$ and $I_j := I(v_j)$. If $m = 0$, both sides equal $1$. Assume $m \ge 1$. Using Lemma 1(2) ($x_\psi = x_{\varphi, \pi}$) and the definition of $x_{\psi, \tau}(z)$, write
$$x_{\psi, \tau}(z) = \underbrace{\mathbf{1}\bigl(\forall j \le m,\ (I_j, a_j) \notin T\bigr)\, x_{\varphi, \pi}(z)}_{\text{Term (I)}} \;+\; \underbrace{\sum_{\ell=1}^m \mathbf{1}\bigl(\forall j < \ell,\ (I_j, a_j) \notin T\bigr) \sum_{\substack{b_\ell \in A(I_\ell):\\ (I_\ell, b_\ell) \in T}} x_{\varphi, \pi}(\mathrm{child}(v_\ell, b_\ell))\,\mathbf{1}\bigl(\forall j \in \{\ell,\dots,m\},\ \rho_{(I_\ell, b_\ell)}(I_j) = a_j\bigr)}_{\text{Term (II)}}.$$
Substitute the explicit formula for $x_{\varphi, \pi}$ into both Term (I) and Term (II), splitting each into its "never hit $S$" part and its "hit $S$ at step $k$" part:

- **Group 1 ("never hit $T$" and "never hit $S$"):** From Term (I), we obtain
  $$\mathbf{1}\bigl(\forall j \le m,\ (I_j, a_j) \notin S \cup T\bigr) \prod_{j=1}^m \varphi(a_j \mid v_j).$$
  Because $\tilde{S}$ consists of the minimal elements of $S \cup T$, the condition $\forall j \le m,\ (I_j, a_j) \notin S \cup T$ is equivalent to $\forall j \le m,\ (I_j, a_j) \notin \tilde{S}$. Thus Group 1 equals the "never hit $\tilde{S}$" term of $x_{\varphi, \tilde{\tau}}(z)$.

- **Group 2 ("hit $T$ at step $\ell$" and "never hit $S$ along $(I_1, a_1), \dots, (I_{\ell-1}, a_{\ell-1}), (I_\ell, b_\ell)$"):** From Term (II), we obtain
  $$\sum_{\ell=1}^m \mathbf{1}\bigl(\forall j < \ell,\ (I_j, a_j) \notin S \cup T\bigr)\Bigl(\prod_{j=1}^{\ell-1}\varphi(a_j \mid v_j)\Bigr) \sum_{\substack{b_\ell \in A(I_\ell):\\ (I_\ell, b_\ell) \in T \setminus S}} \varphi(b_\ell \mid v_\ell)\,\mathbf{1}\bigl(\forall j \in \{\ell,\dots,m\},\ \rho_{(I_\ell, b_\ell)}(I_j) = a_j\bigr).$$
  Since $(I_1, a_1), \dots, (I_{\ell-1}, a_{\ell-1})$ are precisely the strict prefixes of $(I_\ell, b_\ell)$, the pair of conditions $\forall j < \ell,\, (I_j, a_j) \notin S \cup T$ and $(I_\ell, b_\ell) \in T \setminus S$ is equivalent to $\forall j < \ell,\, (I_j, a_j) \notin \tilde{S}$ and $(I_\ell, b_\ell) \in \tilde{S} \setminus S$. Since $\tilde{\sigma}_{(I_\ell, b_\ell)} = \rho_{(I_\ell, b_\ell)}$, Group 2 equals the sum over $k \in \{1, \dots, m\}$ and $r_k$ with $(I_k, r_k) \in \tilde{S} \setminus S$ in $x_{\varphi, \tilde{\tau}}(z)$.

- **Group 3 ("hit $S$ at step $k \in \{1, \dots, m\}$" before hitting $T$):** Combining the $k$-th part of Term (I) with the $k$-th part (for $\ell \in \{k, \dots, m\}$) of Term (II), note that $\forall j < k,\, (I_j, a_j) \notin S \cup T$ and $(I_k, r_k) \in S$ is equivalent to $\forall j < k,\, (I_j, a_j) \notin \tilde{S}$ and $(I_k, r_k) \in \tilde{S} \cap S$. Fix $k \in \{1, \dots, m\}$ and $h = (I_k, r_k) \in \tilde{S} \cap S$. Its coefficient multiplying $\mathbf{1}(\forall j < k,\, (I_j, a_j) \notin \tilde{S}) (\prod_{j=1}^{k-1}\varphi(a_j \mid v_j)) \varphi(r_k \mid v_k)$ is $A_0 + \sum_{\ell=k}^m A_\ell$, where
  $$A_0 := \mathbf{1}\bigl(\forall j \in \{k,\dots,m\},\ \sigma_h(I_j) = a_j \text{ and } (I_j, a_j) \notin T\bigr),$$
  $$A_\ell := \sum_{\substack{b_\ell \in A(I_\ell):\\ (I_\ell, b_\ell) \in T}} \mathbf{1}\bigl(\forall j \in \{k,\dots,\ell-1\},\ \sigma_h(I_j) = a_j \text{ and } (I_j, a_j) \notin T\bigr)\,\mathbf{1}\bigl(\sigma_h(I_\ell) = b_\ell\bigr)\,\mathbf{1}\bigl(\forall j \in \{\ell,\dots,m\},\ \rho_{(I_\ell, b_\ell)}(I_j) = a_j\bigr).$$
  In $A_\ell$, at most one $b_\ell$ equals $\sigma_h(I_\ell)$, so $A_\ell \in \{0, 1\}$, and $A_\ell = 1$ iff $(\forall j \in \{k,\dots,\ell-1\},\ \sigma_h(I_j) = a_j \text{ and } (I_j, a_j) \notin T)$, $(I_\ell, \sigma_h(I_\ell)) \in T$, and $(\forall j \in \{\ell,\dots,m\},\ \rho_{(I_\ell, \sigma_h(I_\ell))}(I_j) = a_j)$. The indicators $A_0, A_k, \dots, A_m$ are pairwise disjoint (if $A_0 = 1$ then $(I_\ell, \sigma_h(I_\ell)) \notin T$ for all $\ell \ge k$; if $A_{\ell_1} = A_{\ell_2} = 1$ with $\ell_1 < \ell_2$, then $A_{\ell_2} = 1$ forces $(I_{\ell_1}, \sigma_h(I_{\ell_1})) \notin T$, contradicting $A_{\ell_1} = 1$). By the definition of $\tilde{\sigma}_h$:
  - If $\forall j \in \{k, \dots, m\},\ \tilde{\sigma}_h(I_j) = a_j$, let $\ell \in \{k, \dots, m\}$ be the smallest index with $(I_\ell, \sigma_h(I_\ell)) \in T$ if one exists; then inductively $\sigma_h(I_j) = \tilde{\sigma}_h(I_j) = a_j$ and $(I_j, a_j) \notin T$ for $k \le j < \ell$, and $\rho_{(I_\ell, \sigma_h(I_\ell))}(I_j) = \tilde{\sigma}_h(I_j) = a_j$ for $\ell \le j \le m$, so $A_\ell = 1$. If no such $\ell$ exists, then $\sigma_h(I_j) = \tilde{\sigma}_h(I_j) = a_j$ and $(I_j, a_j) \notin T$ for all $j \in \{k, \dots, m\}$, so $A_0 = 1$.
  - Conversely, if $A_0 = 1$ or $A_\ell = 1$ for some $\ell \in \{k, \dots, m\}$, direct evaluation of the defining rule of $\tilde{\sigma}_h$ yields $\tilde{\sigma}_h(I_j) = a_j$ for all $j \in \{k, \dots, m\}$.
  Hence $A_0 + \sum_{\ell=k}^m A_\ell = \mathbf{1}(\forall j \in \{k,\dots,m\},\ \tilde{\sigma}_h(I_j) = a_j)$, so Group 3 equals the sum over $k \in \{1, \dots, m\}$ and $r_k$ with $(I_k, r_k) \in \tilde{S} \cap S$ in $x_{\varphi, \tilde{\tau}}(z)$.

Summing Groups 1, 2, and 3 yields $x_{\psi, \tau}(z) = x_{\varphi, \tilde{\tau}}(z)$ for all $z \in Z$. Multiplying by $q(z) u(z)$ and summing over $z \in Z$ gives $U(\tau; \psi, q) = U(\tilde{\tau}; \varphi, q) \le D_{\mathrm{multi}}(\varphi; q)$; maximizing over $\tau \in \Pi$ yields $D_{\mathrm{multi}}(\psi; q) \le D_{\mathrm{multi}}(\varphi; q)$. $\square$

---

#### Lemma 3 (Exact On-Path Telescoping Identity)
For any direct signaling scheme $\psi \in \Phi$ and any two chance laws $p, q \in \mathcal{P}$, let $P_{\psi, p}(c) := p(c) x_\psi(c)$ be the probability of visiting chance node $c \in C$ under $(\psi, p)$. Then
$$\bigl|U(\psi; q) - U(\psi; p)\bigr| \le \sum_{c \in C} P_{\psi, p}(c)\,\|q_c - p_c\|_1, \qquad \bigl|F(\psi; q) - F(\psi; p)\bigr| \le \sum_{c \in C} P_{\psi, p}(c)\,\|q_c - p_c\|_1.$$

*Proof.*
Define $V_{\psi, q}(w)$ recursively from the leaves up by $V_{\psi, q}(z) = u(z)$ for $z \in Z$, $V_{\psi, q}(v) = \sum_{a \in A(I(v))} \psi(a \mid v) V_{\psi, q}(\mathrm{child}(v, a))$ for $v \in V_R$, and $V_{\psi, q}(c) = \sum_{o \in O(c)} q_c(o) V_{\psi, q}(\mathrm{child}(c, o))$ for $c \in C$. Clearly $V_{\psi, q}(w) \in [0, 1]$ for all $w \in V$ (as convex combinations of terminal payoffs in $[0, 1]$), and $V_{\psi, q}(v_{\mathrm{root}}) = U(\psi; q)$. Let $C(w)$ be the set of chance nodes in the subtree rooted at $w$, and let $P_{\psi, p}(c \mid w)$ be the probability of reaching $c \in C(w)$ starting from $w$ under $(\psi, p)$. We show by induction on the height of $w$ that
$$V_{\psi, q}(w) - V_{\psi, p}(w) = \sum_{c \in C(w)} P_{\psi, p}(c \mid w) \sum_{o \in O(c)} \bigl(q_c(o) - p_c(o)\bigr)\,V_{\psi, q}(\mathrm{child}(c, o)).$$
- If $w \in Z$, both sides are $0$.
- If $w \in V_R$, $V_{\psi, q}(w) - V_{\psi, p}(w) = \sum_a \psi(a \mid w)[V_{\psi, q}(\mathrm{child}(w, a)) - V_{\psi, p}(\mathrm{child}(w, a))]$, and $P_{\psi, p}(c \mid w) = \psi(a \mid w) P_{\psi, p}(c \mid \mathrm{child}(w, a))$ for $c \in C(\mathrm{child}(w, a))$, closing the induction.
- If $w = c_0 \in C$,
  $$V_{\psi, q}(c_0) - V_{\psi, p}(c_0) = \sum_{o \in O(c_0)} \bigl(q_{c_0}(o) - p_{c_0}(o)\bigr)\,V_{\psi, q}(\mathrm{child}(c_0, o)) + \sum_{o \in O(c_0)} p_{c_0}(o)\,\bigl[V_{\psi, q}(\mathrm{child}(c_0, o)) - V_{\psi, p}(\mathrm{child}(c_0, o))\bigr],$$
  which closes the induction since $P_{\psi, p}(c_0 \mid c_0) = 1$ and $P_{\psi, p}(c \mid c_0) = p_{c_0}(o) P_{\psi, p}(c \mid \mathrm{child}(c_0, o))$ for $c \in C(\mathrm{child}(c_0, o))$.

Setting $w = v_{\mathrm{root}}$ and using $|V_{\psi, q}(\mathrm{child}(c, o))| \le 1$ yields $|U(\psi; q) - U(\psi; p)| \le \sum_{c \in C} P_{\psi, p}(c) \sum_{o \in O(c)} |q_c(o) - p_c(o)| = \sum_{c \in C} P_{\psi, p}(c) \|q_c - p_c\|_1$. Replacing $u$ by $f$ gives the identical bound for $F$. Notice that no division by $p(c)$ or $q(c)$ occurs anywhere, so the bound holds even when $p(c) = 0$ or $q(c) = 0$. $\square$

---

### Part II: The OP-RP Learner and Proof of Theorem 1

If $|C|=0$, the unique chance law is known, so the learner plays a fixed sender-optimal persuasive scheme. If $|V_R|=0$, there is a unique empty scheme, and both regrets vanish for every law. These cases achieve $R_S=R_R=0$ with probability $1$. Assume henceforth $|C| \ge 1$ and $|V_R| \ge 1$ (so $W_C \ge 1$).

#### Algorithm OP-RP (Optimistic Persuasion with One-Step Revelation-Principle Projection)
**Inputs:** Decision tree $\mathcal{T}$, exponent $\alpha \in [1/2, 1]$, horizon $T \ge 1$, confidence $\delta \in (0, 1)$.
**Parameters:**
$$\varepsilon := T^{-\alpha/2} \in (0, 1], \qquad B_{\mathrm{conf}} := \sqrt{\frac{1}{2}\ln\Bigl(\frac{16 T W_C}{\delta}\Bigr)} > 1, \qquad r(k) := \begin{cases} 1 & \text{if } k = 0, \\ B_{\mathrm{conf}} / \sqrt{k} & \text{if } k \ge 1. \end{cases}$$
(Note that $\frac{16 T W_C}{\delta} > 16 > e^2$, so $B_{\mathrm{conf}} > 1$ and therefore $r(k) \le B_{\mathrm{conf}} / \sqrt{\max(1, k)}$ for **all** $k \ge 0$.)

Initialize visit counts $N_1(c) := 0$ and outcome counts $N_1(c, o) := 0$ for all $c \in C, o \in O(c)$.

For each round $t = 1, \dots, T$:
1. **Local confidence set:** For each $c \in C$, set $\hat{p}_{t, c}(o) := N_t(c, o) / N_t(c)$ if $N_t(c) \ge 1$, and $\hat{p}_{t, c}(o) := 1 / |O(c)|$ if $N_t(c) = 0$. Define the nonempty compact product polytope
   $$\mathcal{P}_t := \prod_{c \in C} \bigl\{q_c \in \Delta(O(c)) : \forall o \in O(c),\ |q_c(o) - \hat{p}_{t, c}(o)| \le r(N_t(c))\bigr\}.$$
   (Nonempty since $\hat{p}_t \in \mathcal{P}_t$.)
2. **Optimistic persuasive scheme:** Choose (by a fixed deterministic tie-breaking rule on the finite history space $Z^{t-1}$)
   $$(\varphi_t, \tilde{p}_t) \in \arg\max\bigl\{F(\varphi; q) : (\varphi, q) \in \Phi \times \mathcal{P}_t,\ D_{\mathrm{multi}}(\varphi; q) = U(\varphi; q)\bigr\}.$$
   (Attained by Lemma 0(2).)
3. **Worst-case plausible deviation:** Choose
   $$(\bar{p}_t, \pi_t^*) \in \arg\max\bigl\{U(\pi; \varphi_t, q) : q \in \mathcal{P}_t,\ \pi \in \Pi\bigr\},$$
   so $U(\pi_t^*; \varphi_t, \bar{p}_t) = \max_{q \in \mathcal{P}_t} D_{\mathrm{multi}}(\varphi_t; q) = D_{\mathrm{multi}}(\varphi_t; \bar{p}_t)$. (Attained since $\Pi$ is finite, $\mathcal{P}_t$ is compact, and $q \mapsto U(\pi; \varphi_t, q)$ is continuous.)
4. **Exploit or One-Step Project-to-Explore:**
   - If $D_{\mathrm{multi}}(\varphi_t; \bar{p}_t) \le U(\varphi_t; \tilde{p}_t) + \varepsilon$, set $\psi_t := \varphi_t$ (**exploit round**, $t \notin E$).
   - Otherwise ($D_{\mathrm{multi}}(\varphi_t; \bar{p}_t) > U(\varphi_t; \tilde{p}_t) + \varepsilon$), set $\psi_t := \mathrm{RP}(\varphi_t, \pi_t^*)$ (**explore round**, $t \in E$).
5. **Play and update:** Commit to $\psi_t$ and observe terminal node $z_t$. Because $\mathcal{T}$ is a tree, $z_t$ uniquely determines the root-to-$z_t$ path; for each chance node $c$ on this path with realized outcome $o$, set $N_{t+1}(c) = N_t(c) + 1$ and $N_{t+1}(c, o) = N_t(c, o) + 1$ (leaving all off-path counts unchanged).

Notice that $\psi_t$ and the indicator $I_t := \mathbf{1}(t \in E)$ are deterministic functions of $(z_1, \dots, z_{t-1}) \in Z^{t-1}$, hence $\mathcal{F}_{t-1}$-measurable (predictable).

---

#### Lemma 4 (Confidence Validity and Predictable Martingale Sum Bound)
Let $L := 2\ln(3 |C| / \delta)$. Define three events:
- $\mathcal{G}_{\mathrm{conf}} := \{\forall t \in \{1, \dots, T\},\ p \in \mathcal{P}_t\}$.
- $\mathcal{G}_{\mathrm{all}} := \bigl\{\forall c \in C,\ \sum_{t=1}^T \frac{P_{\psi_t, p}(c)}{\sqrt{\max(1, N_t(c))}} \le 4\sqrt{T} + 2L + 2\bigr\}$.
- $\mathcal{G}_{\mathrm{exp}} := \bigl\{\forall c \in C,\ \sum_{t \in E} \frac{P_{\psi_t, p}(c)}{\sqrt{\max(1, N_t(c))}} \le 4\sqrt{|E|} + 2L + 2\bigr\}$.

Then $\Pr(\mathcal{G}_{\mathrm{conf}} \cap \mathcal{G}_{\mathrm{all}} \cap \mathcal{G}_{\mathrm{exp}}) \ge 1 - \delta$.

*Proof.*
**Step 1 ($\Pr(\mathcal{G}_{\mathrm{conf}}^c) \le \delta / 3$).** Couple the online process to an independent tape of i.i.d. random variables $\{O_{c, k} : c \in C,\ k \in \{1, \dots, T\}\}$ with $O_{c, k} \sim p_c$, plus independent recommendation draws for $\psi_t$. Each time chance node $c$ is visited (at most once per round since $\mathcal{T}$ is a tree), its realized outcome is read from the next unused tape entry $O_{c, N_t(c)+1}$. Because $\psi_t$ depends only on previously read entries, this coupling produces the exact joint distribution of $(z_1, \dots, z_T)$, and whenever $N_t(c) = k \ge 1$, $\hat{p}_{t, c}(o) = \frac{1}{k}\sum_{j=1}^k \mathbf{1}(O_{c, j} = o)$. By **Hoeffding's inequality** (verified hypotheses: $\mathbf{1}(O_{c, j} = o) \in [0, 1]$ are i.i.d. with mean $p_c(o)$), for every $c \in C$, $o \in O(c)$, and $k \in \{1, \dots, T\}$,
$$\Pr\Bigl(\Bigl|\frac{1}{k}\sum_{j=1}^k \mathbf{1}(O_{c, j} = o) - p_c(o)\Bigr| > r(k)\Bigr) \le 2\exp\bigl(-2 k r(k)^2\bigr) = 2 \cdot \frac{\delta}{16 T W_C} = \frac{\delta}{8 T W_C} < \frac{\delta}{3 T W_C}.$$
When $N_t(c) = 0$, $|p_c(o) - \hat{p}_{t, c}(o)| \le 1 = r(0)$ holds trivially. Union bounding over all $W_C$ pairs $(c, o)$ and all $k \in \{1, \dots, T\}$ yields $\Pr(\mathcal{G}_{\mathrm{conf}}^c) \le \delta / 3$.

**Step 2 (Predictable martingale sum bound; $\Pr(\mathcal{G}_{\mathrm{all}}^c) \le \delta/3$ and $\Pr(\mathcal{G}_{\mathrm{exp}}^c) \le \delta/3$).** Fix any predictable indicator sequence $(I_t)_{t=1}^T$ (either $I_t \equiv 1$ or $I_t = \mathbf{1}(t \in E)$) and any chance node $c \in C$. Set $\mu_t := I_t P_{\psi_t, p}(c) \in [0, 1]$ ($\mathcal{F}_{t-1}$-measurable), $Y_t := I_t \mathbf{1}(c \text{ visited in round } t) \in \{0, 1\}$ (so $\mathbb{E}[Y_t \mid \mathcal{F}_{t-1}] = \mu_t$), $M_t := \sum_{s=1}^t \mu_s$ ($M_0 = 0$), and $N_t^S(c) := \sum_{s=1}^{t-1} Y_s \le N_t(c)$.

Define $Z_t := \exp\bigl(\frac{1}{2} M_t - (\ln 2) N_{t+1}^S(c)\bigr)$ for $t = 0, \dots, T$ ($Z_0 = 1$). Since $Y_t \mid \mathcal{F}_{t-1} \sim \mathrm{Bernoulli}(\mu_t)$ and $1 - x \le e^{-x}$ for all $x \in \mathbb{R}$,
$$\mathbb{E}\bigl[\exp(-(\ln 2) Y_t) \mid \mathcal{F}_{t-1}\bigr] = 1 - \mu_t + \frac{1}{2}\mu_t = 1 - \frac{1}{2}\mu_t \le \exp\Bigl(-\frac{1}{2}\mu_t\Bigr),$$
so $\mathbb{E}[Z_t \mid \mathcal{F}_{t-1}] \le Z_{t-1}$: $(Z_t)_{t=0}^T$ is a positive supermartingale. Setting $\delta' := \delta / (3|C|)$ and the bounded stopping time $\tau := \min\bigl(\{t \in \{1, \dots, T\} : Z_t \ge 1/\delta'\} \cup \{T\}\bigr)$, discrete optional stopping gives $\mathbb{E}[Z_\tau] \le Z_0 = 1$, and Markov's inequality gives
$$\Pr\Bigl(\max_{1 \le t \le T} Z_t \ge \frac{1}{\delta'}\Bigr) = \Pr\Bigl(Z_\tau \ge \frac{1}{\delta'}\Bigr) \le \delta' \mathbb{E}[Z_\tau] \le \delta'.$$
Taking logarithms (and recalling $L = 2\ln(1/\delta')$ and $2\ln 2 < 2$), with probability at least $1 - \delta'$, for all $t \in \{1, \dots, T\}$,
$$M_{t-1} \le (2\ln 2) N_t^S(c) + L \le 2 N_t(c) + L.$$

On this event, let $t_0 := \min(\{t \in \{1, \dots, T\} : M_t > 2L + 2\} \cup \{T + 1\})$.
- For $t < t_0$, $\sum_{t=1}^{t_0 - 1} \frac{\mu_t}{\sqrt{\max(1, N_t(c))}} \le \sum_{t=1}^{t_0 - 1} \mu_t = M_{t_0 - 1} \le 2L + 2$.
- For $t \ge t_0$, since $M_t > 2L + 2$ and $\mu_t \le 1$, we have $2 N_t(c) \ge M_{t-1} - L = M_t - \mu_t - L \ge M_t - (L + 1) > \frac{1}{2} M_t$, so $N_t(c) > \frac{1}{4} M_t > \frac{1}{2}$. Because $N_t(c)$ is an integer, $N_t(c) \ge 1$ and $\max(1, N_t(c)) = N_t(c) > \frac{1}{4} M_t$. Using the elementary inequality $\frac{b - a}{\sqrt{b}} = (\sqrt{b} - \sqrt{a})\bigl(1 + \frac{\sqrt{a}}{\sqrt{b}}\bigr) \le 2(\sqrt{b} - \sqrt{a})$ for $0 \le a \le b$, $b > 0$:
  $$\sum_{t=t_0}^T \frac{\mu_t}{\sqrt{\max(1, N_t(c))}} \le \sum_{t=t_0}^T \frac{2(M_t - M_{t-1})}{\sqrt{M_t}} \le 4\sum_{t=t_0}^T \bigl(\sqrt{M_t} - \sqrt{M_{t-1}}\bigr) = 4\bigl(\sqrt{M_T} - \sqrt{M_{t_0 - 1}}\bigr) \le 4\sqrt{M_T}.$$
Since $M_T = \sum_{t=1}^T I_t P_{\psi_t, p}(c) \le \sum_{t=1}^T I_t$, combining the two parts gives $\sum_{t=1}^T \frac{\mu_t}{\sqrt{\max(1, N_t(c))}} \le 4\sqrt{\sum_{t=1}^T I_t} + 2L + 2$. Union bounding over $c \in C$ yields $\Pr(\mathcal{G}_{\mathrm{all}}^c) \le \delta/3$ (for $I_t \equiv 1$) and $\Pr(\mathcal{G}_{\mathrm{exp}}^c) \le \delta/3$ (for $I_t = \mathbf{1}(t \in E)$). A final union bound gives $\Pr(\mathcal{G}_{\mathrm{conf}} \cap \mathcal{G}_{\mathrm{all}} \cap \mathcal{G}_{\mathrm{exp}}) \ge 1 - \delta$. $\square$

---

#### Completion of the Proof of Theorem 1
Work on the event $\mathcal{G} := \mathcal{G}_{\mathrm{conf}} \cap \mathcal{G}_{\mathrm{all}} \cap \mathcal{G}_{\mathrm{exp}}$, which has probability at least $1 - \delta$. For every $t \in \{1, \dots, T\}$ and every $q \in \mathcal{P}_t$, since $p \in \mathcal{P}_t$ and $r(k) \le B_{\mathrm{conf}} / \sqrt{\max(1, k)}$ for all $k \ge 0$, we have $\|q_c - p_c\|_1 \le \sum_{o \in O(c)} (|q_c(o) - \hat{p}_{t,c}(o)| + |\hat{p}_{t,c}(o) - p_c(o)|) \le 2 |O(c)| B_{\mathrm{conf}} / \sqrt{\max(1, N_t(c))}$. Hence by Lemma 3, for all $q, q' \in \mathcal{P}_t$:
$$|U(\psi_t; q) - U(\psi_t; p)| \le 2 B_{\mathrm{conf}} \sum_{c \in C} \frac{|O(c)| P_{\psi_t, p}(c)}{\sqrt{\max(1, N_t(c))}}, \qquad |F(\psi_t; q) - F(\psi_t; p)| \le 2 B_{\mathrm{conf}} \sum_{c \in C} \frac{|O(c)| P_{\psi_t, p}(c)}{\sqrt{\max(1, N_t(c))}},$$
and by the triangle inequality,
$$|U(\psi_t; q) - U(\psi_t; q')| \le 4 B_{\mathrm{conf}} \sum_{c \in C} \frac{|O(c)| P_{\psi_t, p}(c)}{\sqrt{\max(1, N_t(c))}}.$$

**Step A: Bounding the number of explore rounds $|E|$.**
Fix any explore round $t \in E$, where $\psi_t = \mathrm{RP}(\varphi_t, \pi_t^*)$ and $D_{\mathrm{multi}}(\varphi_t; \bar{p}_t) > U(\varphi_t; \tilde{p}_t) + \varepsilon$. By Lemma 1(3):
1. $U(\psi_t; \bar{p}_t) = U(\pi_t^*; \varphi_t, \bar{p}_t) = D_{\mathrm{multi}}(\varphi_t; \bar{p}_t) > U(\varphi_t; \tilde{p}_t) + \varepsilon$.
2. Because $\varphi_t \in \Phi_{\mathrm{pers}}(\tilde{p}_t)$, we have $U(\psi_t; \tilde{p}_t) = U(\pi_t^*; \varphi_t, \tilde{p}_t) \le D_{\mathrm{multi}}(\varphi_t; \tilde{p}_t) = U(\varphi_t; \tilde{p}_t)$.

Subtracting (2) from (1) gives $U(\psi_t; \bar{p}_t) - U(\psi_t; \tilde{p}_t) > \varepsilon$. Summing over $t \in E$ and applying $\mathcal{G}_{\mathrm{exp}}$:
$$\varepsilon |E| \le \sum_{t \in E} \bigl|U(\psi_t; \bar{p}_t) - U(\psi_t; \tilde{p}_t)\bigr| \le 4 B_{\mathrm{conf}} \sum_{c \in C} |O(c)| \sum_{t \in E} \frac{P_{\psi_t, p}(c)}{\sqrt{\max(1, N_t(c))}} \le 4 W_C B_{\mathrm{conf}} \bigl(4\sqrt{|E|} + 2L + 2\bigr).$$
Let $A_1 := 16 W_C B_{\mathrm{conf}}$ and $A_2 := 8 W_C B_{\mathrm{conf}} (L + 1)$, so $\varepsilon |E| \le A_1 \sqrt{|E|} + A_2$. By AM-GM, $A_1 \sqrt{|E|} \le \frac{\varepsilon}{2} |E| + \frac{A_1^2}{2\varepsilon}$. Subtracting $\frac{\varepsilon}{2}|E|$ and multiplying by $2/\varepsilon$ yields
$$|E| \le \frac{A_1^2}{\varepsilon^2} + \frac{2 A_2}{\varepsilon} = \frac{256 W_C^2 B_{\mathrm{conf}}^2}{\varepsilon^2} + \frac{16 W_C B_{\mathrm{conf}} (L + 1)}{\varepsilon}.$$

**Step B: Bounding cumulative sender regret $R_S(T; p)$.**
- On each exploit round $t \notin E$ ($\psi_t = \varphi_t$), since $p \in \mathcal{P}_t$ and $\varphi^*(p) \in \Phi_{\mathrm{pers}}(p)$, the pair $(\varphi^*(p), p)$ is feasible in Step 2 of OP-RP, so $F(\varphi_t; \tilde{p}_t) \ge F^*(p)$. Thus
  $$\bigl[F^*(p) - F(\psi_t; p)\bigr]_+ \le \bigl|F(\psi_t; \tilde{p}_t) - F(\psi_t; p)\bigr| \le 2 B_{\mathrm{conf}} \sum_{c \in C} \frac{|O(c)| P_{\psi_t, p}(c)}{\sqrt{\max(1, N_t(c))}}.$$
- On each explore round $t \in E$, since $f(z) \in [0, 1]$, $[F^*(p) - F(\psi_t; p)]_+ \le 1$.

Summing over all $t = 1, \dots, T$ (upper bounding the exploit-round sum by the full sum over $t = 1, \dots, T$ and applying $\mathcal{G}_{\mathrm{all}}$) gives:
$$R_S(T; p) \le \sum_{t=1}^T \bigl[F^*(p) - F(\psi_t; p)\bigr]_+ \le |E| + 2 W_C B_{\mathrm{conf}}\bigl(4\sqrt{T} + 2L + 2\bigr).$$
Substituting $\varepsilon = T^{-\alpha/2}$ (so $\varepsilon^{-2} = T^\alpha$ and $\varepsilon^{-1} = T^{\alpha/2}$) yields the stated bound on $R_S(T; p)$.

**Step C: Bounding cumulative receiver persuasiveness violation $R_R(T; p)$.**
- On each exploit round $t \notin E$ ($\psi_t = \varphi_t$), since $p \in \mathcal{P}_t$ and $\bar{p}_t$ maximizes $D_{\mathrm{multi}}(\varphi_t; q)$ over $\mathcal{P}_t$,
  $$D_{\mathrm{multi}}(\psi_t; p) - U(\psi_t; p) \le D_{\mathrm{multi}}(\varphi_t; \bar{p}_t) - U(\varphi_t; p) \le \varepsilon + \bigl(U(\psi_t; \tilde{p}_t) - U(\psi_t; p)\bigr).$$
- On each explore round $t \in E$ ($\psi_t = \mathrm{RP}(\varphi_t, \pi_t^*)$), by **Lemma 2** (Contraction), since $p \in \mathcal{P}_t$,
  $$D_{\mathrm{multi}}(\psi_t; p) \le D_{\mathrm{multi}}(\varphi_t; p) \le D_{\mathrm{multi}}(\varphi_t; \bar{p}_t) = U(\psi_t; \bar{p}_t),$$
  where the equality is Lemma 1(3). Subtracting $U(\psi_t; p)$ yields
  $$D_{\mathrm{multi}}(\psi_t; p) - U(\psi_t; p) \le U(\psi_t; \bar{p}_t) - U(\psi_t; p).$$

Thus on **every** round $t \in \{1, \dots, T\}$, letting $p_t^{\mathrm{ref}} := \tilde{p}_t \in \mathcal{P}_t$ for $t \notin E$ and $p_t^{\mathrm{ref}} := \bar{p}_t \in \mathcal{P}_t$ for $t \in E$, we have
$$D(\psi_t; p) - U(\psi_t; p) \le D_{\mathrm{multi}}(\psi_t; p) - U(\psi_t; p) \le \varepsilon \cdot \mathbf{1}(t \notin E) + \bigl|U(\psi_t; p_t^{\mathrm{ref}}) - U(\psi_t; p)\bigr|.$$
Summing over $t = 1, \dots, T$ and applying Lemma 3 and $\mathcal{G}_{\mathrm{all}}$ yields
$$R_R(T; p) \le \varepsilon T + 2 W_C B_{\mathrm{conf}} \bigl(4\sqrt{T} + 2L + 2\bigr) = T^{1 - \alpha/2} + 8 W_C B_{\mathrm{conf}} T^{1/2} + 4 W_C B_{\mathrm{conf}} (L + 1).$$
Finally, since $\alpha \in [1/2, 1]$, we have $T^{1/2} \le T^\alpha$, $T^{\alpha/2} \le T^\alpha$, and $T^{1/2} \le T^{1 - \alpha/2}$; since $B_{\mathrm{conf}} = O(\sqrt{\log(16 T W_C / \delta)})$ and $L = O(\log(16 T W_C/\delta))$, this yields $R_S(T; p) = O(W_C^2 T^\alpha \log^{3/2}(16 T W_C / \delta))$ and $R_R(T; p) = O(W_C T^{1 - \alpha/2} \log^{3/2}(16 T W_C / \delta))$ uniformly over $p \in \mathcal{P}$. $\square$

---
