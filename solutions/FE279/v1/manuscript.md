## Verdict

`proof`

**Answer: Yes.** For every finite state set $\Theta$ with $|\Theta| \ge 3$ (and *only* for $|\Theta| \ge 3$), there exists a cost $C : R \to [0, \infty)$ that is finite on every law, zero on $T$, positive somewhere, satisfies $\Psi(C) = C$ pointwise on all of $R$, and satisfies identical-support prior invariance for all Polish-signal experiments, yet admits no single $\lambda > 0$ with $C(\pi) = \lambda M(\pi)$ for all $\pi \in R$.

A flagship concrete witness for $\Theta = \{1, 2, 3\}$ is
$$C^*(\pi) := \begin{cases} 2 M(\pi) & \text{if } |\mathrm{supp}(b(\pi))| = 3, \\ M(\pi) & \text{if } |\mathrm{supp}(b(\pi))| \le 2. \end{cases}$$
Beyond satisfying every stated axiom, $C^*$ is strictly positive on $R \setminus T$, symmetric under permutations of $\Theta$, uniformly bounded in $[0, 2]$, posterior-separable, continuous on each face stratum, and weakly lower semicontinuous on all of $R$. At the full-revelation laws $\pi_3 = \frac{1}{3}(\delta_{e_1} + \delta_{e_2} + \delta_{e_3})$ and $\pi_2 = \frac{1}{2}(\delta_{e_1} + \delta_{e_2})$, we have $M(\pi_3) = M(\pi_2) = 1$ while $C^*(\pi_3) = 2 \neq 1 = C^*(\pi_2)$, ruling out any single scalar $\lambda > 0$.

More generally, we prove the **Complete Classification Theorem**: for every finite $\Theta$ with $|\Theta| \ge 2$, a cost $C : R \to [0, \infty)$ satisfies all required axioms if and only if there exists a family of nonnegative real numbers $\{\lambda_F \in [0, \infty) : F \subseteq \Theta,\ |F| \ge 2\}$, not all zero, such that
$$C(\pi) = \lambda_{\mathrm{supp}(b(\pi))} M(\pi) \qquad \text{for every } \pi \in R$$
(with the convention $\lambda_F = 0$ when $|F| = 1$, where $M(\pi) = 0$ identically). In particular, dropping continuity and separability produces *no* non-$M$ costs within any single face (so single-$\lambda$ uniqueness holds unconditionally when $|\Theta| = 2$), whereas the full-domain inclusion of all faces completely decouples the face-scale constants $\lambda_F$ whenever $|\Theta| \ge 3$.

## Statement

Let $\Theta$ be a finite state set with $|\Theta| \ge 2$. Write:
- $P := \Delta(\Theta) = \{p \in [0, 1]^\Theta : \sum_{\theta \in \Theta} p(\theta) = 1\}$ for the probability simplex with the relative Euclidean topology, and $e_\theta \in P$ for the vertex putting mass $1$ on $\theta$.
- $R := \Delta(P)$ for the set of Borel probability measures on $P$ endowed with the weak topology, and $T := \{\delta_p : p \in P\} \subset R$ for the closed subset of Dirac point masses.
- $b : R \to P$, $b(\pi) := \int_P q\,d\pi(q)$, for the continuous barycenter (mean belief) map.
- $\mathrm{supp}(\cdot)$ for closed topological support. For $p \in P$ (a probability law on discrete $\Theta$), $\mathrm{supp}(p) = \{\theta \in \Theta : p(\theta) > 0\}$. For each nonempty $F \subseteq \Theta$, define the closed face $P_F := \{p \in P : \mathrm{supp}(p) \subseteq F\}$, its relative interior $P_F^\circ := \{p \in P : \mathrm{supp}(p) = F\}$, and the Borel stratum $R_F := b^{-1}(P_F^\circ) = \{\pi \in R : \mathrm{supp}(b(\pi)) = F\}$.

For a binary relation $\pi \preceq_{\mathrm{MPS}} \beta$ on $R$, we say that $\beta$ is a **mean-preserving spread** of $\pi$ if $b(\beta) = b(\pi)$ and $\int_P \phi\,d\beta \ge \int_P \phi\,d\pi$ for every continuous convex function $\phi : P \to \mathbb{R}$.

Given any function $D : R \to [0, \infty)$ vanishing on $T$, define $\Psi(D) : R \to [0, \infty)$ pointwise by
$$\Psi(D)(\pi) := \inf_{\Lambda \in \mathcal{A}(\pi)} \left( D(\alpha_\Lambda) + \int_R D(\rho)\,d\Lambda(\rho) \right),$$
where $\mathcal{A}(\pi)$ consists of all Borel probability laws $\Lambda$ on $R$ such that:
1. $\mathrm{supp}(\Lambda) \setminus T$ is finite;
2. the first-round law $\alpha_\Lambda := b_\# \Lambda \in R$ is the pushforward of $\Lambda$ under $b$;
3. the terminal mixture $\beta_\Lambda := \int_R \rho\,d\Lambda(\rho) \in R$ (uniquely characterized by $\int_P f\,d\beta_\Lambda = \int_R (\int_P f\,d\rho)\,d\Lambda(\rho)$ for all $f \in C(P)$) satisfies $\pi \preceq_{\mathrm{MPS}} \beta_\Lambda$.

An **experiment** $\sigma = (S, (\sigma_\theta)_{\theta \in \Theta})$ consists of a Polish signal space $S$ and a Borel probability measure $\sigma_\theta$ on $S$ for each $\theta \in \Theta$. For a prior $p \in P$, let $H(\sigma, p) \in R$ denote the law of the Bayesian posterior induced by drawing $\theta \sim p$ and $s \mid \theta \sim \sigma_\theta$.

Define $M : R \to [0, 1]$ by
$$M(\pi) := \int_P h_{b(\pi)}(q)\,d\pi(q), \qquad h_p(q) := 1 - \min_{\theta \in \mathrm{supp}(p)} \frac{q(\theta)}{p(\theta)}.$$

Call a function $C : R \to [0, \infty)$ **admissible** if:
- **(A1) Finiteness, normalization, and nontriviality:** $C(\pi) \in [0, \infty)$ for all $\pi \in R$, $C(\delta_p) = 0$ for all $\delta_p \in T$, and $C(\pi_0) > 0$ for some $\pi_0 \in R$.
- **(A2) Sequential fixed point:** $\Psi(C)(\pi) = C(\pi)$ for every $\pi \in R$ (across all faces of $P$, with no continuity or separability assumed).
- **(A3) Identical-support prior invariance:** $C(H(\sigma, p)) = C(H(\sigma, p'))$ for every Polish-signal experiment $\sigma$ and every pair $p, p' \in P$ with $\mathrm{supp}(p) = \mathrm{supp}(p')$.

**Theorem 1 (Affirmative Resolution of FE-279).**
*For every finite state set $\Theta$ with $|\Theta| \ge 3$ and every choice of constants $\{\lambda_F \in [0, \infty) : F \subseteq \Theta,\ |F| \ge 2\}$ that are not all equal (and not all zero), the face-scaled cost*
$$C_\lambda(\pi) := \lambda_{\mathrm{supp}(b(\pi))} M(\pi) \qquad (\text{with } \lambda_{\{\theta\}} := 0)$$
*is admissible (satisfies (A1)–(A3)) and admits no single $\lambda > 0$ with $C_\lambda(\pi) = \lambda M(\pi)$ for all $\pi \in R$. In particular, on $\Theta = \{1, 2, 3\}$, the cost $C^*$ with $\lambda_{\{1,2,3\}} = 2$ and $\lambda_F = 1$ for $|F| = 2$ resolves FE-279 affirmatively while additionally being strictly positive on $R \setminus T$, permutation-symmetric, posterior-separable, and weakly lower semicontinuous on $R$.*

**Theorem 2 (Complete Classification).**
*For every finite state set $\Theta$ with $|\Theta| \ge 2$, a function $C : R \to [0, \infty)$ is admissible (satisfies (A1)–(A3)) if and only if $C = C_\lambda$ for a unique family of nonnegative real numbers $\{\lambda_F \in [0, \infty) : F \subseteq \Theta,\ |F| \ge 2\}$ not all zero. Consequently:*
1. *If $|\Theta| = 2$, every admissible $C$ is of the form $C = \lambda M$ for a unique $\lambda > 0$ (even without continuity or separability).*
2. *If $|\Theta| \ge 3$, the space of admissible costs is the punctured nonnegative orthant $[0, \infty)^{2^{|\Theta|} - |\Theta| - 1} \setminus \{0\}$, with completely decoupled scales across all $2^{|\Theta|} - |\Theta| - 1 \ge 4$ faces of dimension at least $1$.*
3. *An admissible cost $C_\lambda$ is weakly lower semicontinuous on $R$ if and only if $\lambda_G \le \lambda_F$ whenever $G \subseteq F$ with $|G| \ge 2$; no admissible cost is weakly continuous on $R$.*

## Argument

### 1. Measure-theoretic and convex-analytic preliminaries

We first establish five elementary lemmas handling the full simplex $P$, infinite-support laws $\pi \in R$, arbitrary Borel measures $\Lambda$ with $\mathrm{supp}(\Lambda) \setminus T$ finite, and arbitrary Polish-signal experiments $\sigma$.

**Lemma 1.1 (Properties of $h_p$ and $M$).**
*Fix $p \in P$ and let $F := \mathrm{supp}(p) \neq \emptyset$. Then:*
1. *For every $q \in P$, $\min_{\theta \in F} \frac{q(\theta)}{p(\theta)} \in [0, 1]$, so $h_p(q) \in [0, 1]$.*
2. *$h_p : P \to [0, 1]$ is continuous and convex on all of $P$.*
3. *For every $\pi \in R$, $M(\pi) \in [0, 1]$, with $M(\pi) = 0$ if and only if $\pi \in T$.*

*Proof.*
(1) For every $q \in P$, $q(\theta) \ge 0$ gives $\min_{\theta \in F} \frac{q(\theta)}{p(\theta)} \ge 0$. If $\frac{q(\theta)}{p(\theta)} > 1$ held for all $\theta \in F$, then $\sum_{\theta \in F} q(\theta) > \sum_{\theta \in F} p(\theta) = 1$, contradicting $q \in P$. Hence $\min_{\theta \in F} \frac{q(\theta)}{p(\theta)} \le 1$, so $h_p(q) \in [0, 1]$.

(2) Since $F$ is finite and nonempty with $p(\theta) > 0$ for each $\theta \in F$, each map $q \mapsto q(\theta)/p(\theta)$ is continuous and affine on $P$. Their pointwise minimum $m_p(q) := \min_{\theta \in F} q(\theta)/p(\theta)$ is therefore continuous and concave on $P$, so $h_p = 1 - m_p$ is continuous and convex on $P$.

(3) Since $h_p \in C(P)$ takes values in $[0, 1]$, $M(\pi) = \int_P h_{b(\pi)}\,d\pi \in [0, 1]$ for all $\pi \in R$. If $\pi = \delta_p \in T$, then $b(\pi) = p$ and $h_p(p) = 1 - 1 = 0$, so $M(\delta_p) = 0$. Conversely, if $M(\pi) = 0$ with $p = b(\pi)$ and $F = \mathrm{supp}(p)$, then $h_p \ge 0$ implies $h_p(q) = 0$ for $\pi$-a.e. $q$. Whenever $h_p(q) = 0$, we have $q(\theta) \ge p(\theta)$ for all $\theta \in F$; since $\sum_{\theta \in F} q(\theta) \le 1 = \sum_{\theta \in F} p(\theta)$, this forces $q(\theta) = p(\theta)$ for all $\theta \in F$ and $q(\theta) = 0 = p(\theta)$ for all $\theta \notin F$, i.e., $q = p$. Thus $\pi(\{p\}) = 1$, meaning $\pi = \delta_p \in T$. $\square$

**Lemma 1.2 (Well-definedness of $\int_R D\,d\Lambda$ and Borel measurability of $C_\lambda$).**
1. *Because $P$ is compact metrizable, $R$ with the weak topology is compact metrizable (hence second-countable and Hausdorff), and $T$ is compact (homeomorphic to $P$ via $p \mapsto \delta_p$), hence closed in $R$. For any Borel probability law $\Lambda$ on $R$ with $S_\Lambda := \mathrm{supp}(\Lambda) \setminus T$ finite, $T \cup S_\Lambda$ is closed with $\Lambda(T \cup S_\Lambda) = 1$. Thus for any function $D : R \to [0, \infty)$ vanishing on $T$ (with no measurability assumption), $D$ agrees $\Lambda$-a.e. with the finite-support Borel simple function $\sum_{\rho \in S_\Lambda} D(\rho) \mathbf{1}_{\{\rho\}}$, and*
$$\int_R D(\rho)\,d\Lambda(\rho) = \sum_{\rho \in \mathrm{supp}(\Lambda) \setminus T} \Lambda(\{\rho\})\,D(\rho) \in [0, \infty).$$
2. *For any nonnegative family $\{\lambda_F\}$, the cost $C_\lambda(\pi) = \lambda_{\mathrm{supp}(b(\pi))} M(\pi)$ is continuous on each Borel stratum $R_F = b^{-1}(P_F^\circ)$, hence globally Borel measurable and bounded on $R$.*

*Proof.*
(1) Since $R$ is second-countable, $R \setminus \mathrm{supp}(\Lambda)$ is a countable union of open $\Lambda$-null sets, so $\Lambda(\mathrm{supp}(\Lambda)) = 1$. As $\mathrm{supp}(\Lambda) \subseteq T \cup S_\Lambda$, $\Lambda(R \setminus (T \cup S_\Lambda)) = 0$. Each singleton $\{\rho\}$ is closed in Hausdorff $R$, hence Borel. Since $D|_T = 0$, the integral identity follows immediately.

(2) Each $P_F^\circ = \bigcap_{\theta \in F} \{p : p(\theta) > 0\} \cap \bigcap_{\theta \notin F} \{p : p(\theta) = 0\}$ is Borel in $P$, and $b : R \to P$ is continuous, so $R_F = b^{-1}(P_F^\circ)$ is Borel in $R$. If $\pi_n \to \pi$ weakly in $R_F$, then $p_n := b(\pi_n) \to p := b(\pi)$ in $P_F^\circ$. Because $p(\theta) > 0$ for all $\theta \in F$ and $q(\theta) \in [0, 1]$,
$$\sup_{q \in P} |h_{p_n}(q) - h_p(q)| \le \max_{\theta \in F} \left|\frac{1}{p_n(\theta)} - \frac{1}{p(\theta)}\right| \xrightarrow{n \to \infty} 0.$$
Hence $\left|\int h_{p_n}\,d\pi_n - \int h_p\,d\pi\right| \le \sup_{q \in P} |h_{p_n}(q) - h_p(q)| + \left|\int h_p\,d\pi_n - \int h_p\,d\pi\right| \to 0$. Thus $M$ and $C_\lambda = \lambda_F M$ are continuous on each $R_F$, so $C_\lambda = \sum_{\emptyset \neq F \subseteq \Theta} \lambda_F \mathbf{1}_{R_F} M$ is Borel measurable and bounded by $\max_F \lambda_F$. $\square$

**Lemma 1.3 (Face confinement under barycenters and mixtures).**
*Let $\pi \in R$ with $p := b(\pi)$ and $F := \mathrm{supp}(p)$. Then:*
1. *$\pi(P_F) = 1$. In particular, if $|F| = 1$ (say $F = \{\theta\}$), then $\pi = \delta_{e_\theta} \in T$.*
2. *For any Borel probability law $\Lambda$ on $R$ with $\alpha = b_\# \Lambda$ and $\beta = \int_R \rho\,d\Lambda(\rho)$, we have $b(\alpha) = b(\beta)$. If $b(\beta) = p$, then the closed set $E_F := \{\rho \in R : \mathrm{supp}(b(\rho)) \subseteq F\}$ satisfies $\Lambda(E_F) = 1$.*

*Proof.*
(1) For each $\theta \notin F$, $0 = p(\theta) = \int_P q(\theta)\,d\pi(q)$ and $q(\theta) \ge 0$ on $P$, so $\pi(\{q \in P : q(\theta) > 0\}) = 0$. Taking the finite union over $\theta \notin F$ gives $\pi(P_F) = 1$. When $F = \{\theta\}$, $P_F = \{e_\theta\}$, so $\pi = \delta_{e_\theta}$.

(2) Applying the defining mixture identity to the continuous coordinate functions $q \mapsto q(\theta)$ yields
$$b(\beta)(\theta) = \int_P q(\theta)\,d\beta(q) = \int_R \left(\int_P q(\theta)\,d\rho(q)\right) d\Lambda(\rho) = \int_R b(\rho)(\theta)\,d\Lambda(\rho) = \int_P r(\theta)\,d\alpha(r) = b(\alpha)(\theta).$$
If $b(\beta) = p$, then for every $\theta \notin F$, $0 = p(\theta) = \int_R b(\rho)(\theta)\,d\Lambda(\rho)$ with $b(\rho)(\theta) \ge 0$, so $\Lambda(\{\rho : b(\rho)(\theta) > 0\}) = 0$. Intersecting the complements over the finite set $\Theta \setminus F$ gives $\Lambda(E_F) = 1$ (and $E_F$ is closed because $b$ is continuous). $\square$

**Lemma 1.4 (Bayesian posteriors and meet-deficit identity for Polish-signal experiments).**
*Let $\sigma = (S, (\sigma_\theta)_{\theta \in \Theta})$ be any Polish-signal experiment, and let $p \in P$ with $F := \mathrm{supp}(p)$. Set $\nu_F := \sum_{\theta \in F} \sigma_\theta$, a finite Borel measure on $S$, and let $g_\theta := \frac{d\sigma_\theta}{d\nu_F}$ ($\theta \in F$) be Borel Radon–Nikodym densities normalized everywhere on $S$ so that $g_\theta(s) \ge 0$ and $\sum_{\theta \in F} g_\theta(s) = 1$. Then:*
1. *The marginal signal law $\mu_p := \sum_{\theta \in F} p(\theta)\sigma_\theta$ satisfies $d\mu_p = Z_p\,d\nu_F$ where $Z_p(s) := \sum_{\theta \in F} p(\theta) g_\theta(s) \ge \min_{\theta \in F} p(\theta) > 0$ for all $s \in S$.*
2. *The Borel map $q_p : S \to P$ defined by $q_p(s)(\theta) := p(\theta)g_\theta(s)/Z_p(s)$ for $\theta \in F$ and $q_p(s)(\theta) := 0$ for $\theta \notin F$ is the ($\mu_p$-a.e. unique) Bayesian posterior, so $H(\sigma, p) = (q_p)_\# \mu_p$.*
3. *$b(H(\sigma, p)) = p$, and*
$$M(H(\sigma, p)) = 1 - \int_S \min_{\theta \in F} g_\theta(s)\,d\nu_F(s).$$

*Proof.*
Since $0 \le \sigma_\theta \le \nu_F$ for every $\theta \in F$, $\sigma_\theta \ll \nu_F$, so Borel Radon–Nikodym densities $g_\theta \ge 0$ exist by the Radon–Nikodym theorem. Because $\int_B (\sum_{\theta \in F} g_\theta)\,d\nu_F = \sum_{\theta \in F} \sigma_\theta(B) = \nu_F(B)$ for all $B \in \mathcal{B}(S)$, the Borel set $N := \{s \in S : \sum_{\theta \in F} g_\theta(s) \neq 1\}$ has $\nu_F(N) = 0$; redefining $g_\theta(s) := 1/|F|$ on $N$ preserves $d\sigma_\theta = g_\theta\,d\nu_F$ while ensuring $\sum_{\theta \in F} g_\theta(s) = 1$ for every $s \in S$.

Then $Z_p(s) = \sum_{\theta \in F} p(\theta) g_\theta(s) \ge (\min_{\theta \in F} p(\theta)) \sum_{\theta \in F} g_\theta(s) = \min_{\theta \in F} p(\theta) > 0$ everywhere on $S$, and $d\mu_p = Z_p\,d\nu_F$. For every $B \in \mathcal{B}(S)$ and $\theta \in F$,
$$\int_B q_p(s)(\theta)\,d\mu_p(s) = \int_B \frac{p(\theta)g_\theta(s)}{Z_p(s)} Z_p(s)\,d\nu_F(s) = p(\theta)\sigma_\theta(B),$$
while for $\theta \notin F$ both sides equal $0$. Any other regular conditional distribution $\tilde{q}_p$ satisfies the same identity for all $B \in \mathcal{B}(S)$ and $\theta \in \Theta$, hence agrees with $q_p$ $\mu_p$-a.e. (as $\Theta$ is finite), so $H(\sigma, p) = (q_p)_\# \mu_p$ is uniquely determined. Setting $B = S$ gives $b(H(\sigma, p))(\theta) = p(\theta)\sigma_\theta(S) = p(\theta)$, so $b(H(\sigma, p)) = p$. Finally, by change of variables and strict positivity $Z_p(s) > 0$,
$$M(H(\sigma, p)) = \int_S \left(1 - \min_{\theta \in F} \frac{q_p(s)(\theta)}{p(\theta)}\right) d\mu_p(s) = 1 - \int_S \left(\min_{\theta \in F} \frac{g_\theta(s)}{Z_p(s)}\right) Z_p(s)\,d\nu_F(s) = 1 - \int_S \min_{\theta \in F} g_\theta(s)\,d\nu_F(s). \quad \square$$

**Lemma 1.5 (Finite-dimensional Jensen inequality on $P$).**
*For every Borel probability measure $\mu \in R$ and every continuous convex function $\phi : P \to \mathbb{R}$,*
$$\phi(b(\mu)) \le \int_P \phi(q)\,d\mu(q).$$

*Proof.*
Let $r := b(\mu)$ and $K := \mathrm{conv}(\mathrm{supp}(\mu)) \subseteq P$. Since $\mathrm{supp}(\mu)$ is compact in finite-dimensional $\mathbb{R}^\Theta$, $K$ is compact and convex with $\mu(K) = 1$. Let $A := \mathrm{aff}(K)$ be its affine hull. We claim $r \in \mathrm{relint}(K)$: if not, the finite-dimensional separating hyperplane theorem in $A$ yields an affine functional $\ell : A \to \mathbb{R}$, non-constant on $K$, with $\ell(q) \ge \ell(r)$ for all $q \in K$. Since $\int_K (\ell(q) - \ell(r))\,d\mu(q) = \ell(r) - \ell(r) = 0$ and $\ell(q) - \ell(r) \ge 0$ on $K$, continuity of $\ell$ forces $\ell(q) = \ell(r)$ on $\mathrm{supp}(\mu)$, hence on $K = \mathrm{conv}(\mathrm{supp}(\mu))$, contradiction. Because $\phi|_K$ is finite and convex on $K$ and $r \in \mathrm{relint}(K)$, $\phi|_K$ admits a supporting affine functional $a : A \to \mathbb{R}$ with $a(r) = \phi(r)$ and $a(q) \le \phi(q)$ for all $q \in K$. Integrating against $\mu$ gives $\phi(r) = a(r) = \int_K a\,d\mu \le \int_K \phi\,d\mu = \int_P \phi\,d\mu$. $\square$

---

### 2. Sufficiency: Every face-scaled cost $C_\lambda$ is admissible (Proof of Theorem 1)

Fix any finite $\Theta$ with $|\Theta| \ge 2$ and any family of nonnegative real numbers $\{\lambda_F \in [0, \infty) : F \subseteq \Theta,\ |F| \ge 2\}$, not all zero, setting $\lambda_{\{\theta\}} := 0$ for singletons. Define $C_\lambda(\pi) := \lambda_{\mathrm{supp}(b(\pi))} M(\pi)$.

**Verification of (A1).** By Lemma 1.1(3), $0 \le C_\lambda(\pi) \le \max_F \lambda_F < \infty$ for every $\pi \in R$, and $C_\lambda(\delta_p) = 0$ for every $\delta_p \in T$. Picking any $F_0 \subseteq \Theta$ with $|F_0| \ge 2$ and $\lambda_{F_0} > 0$, let $u_{F_0} \in P_{F_0}^\circ$ be the uniform distribution on $F_0$ and $\pi_0 := \sum_{\theta \in F_0} \frac{1}{|F_0|} \delta_{e_\theta}$. Then $b(\pi_0) = u_{F_0} \in P_{F_0}^\circ$, and for every $\theta \in F_0$ the vertex $e_\theta$ vanishes on the nonempty set $F_0 \setminus \{\theta\}$, so $h_{u_{F_0}}(e_\theta) = 1$. Hence $M(\pi_0) = 1$ and $C_\lambda(\pi_0) = \lambda_{F_0} > 0$.

**Verification of (A3) (Prior invariance).** Let $\sigma = (S, (\sigma_\theta)_{\theta \in \Theta})$ be any Polish-signal experiment, and let $p, p' \in P$ satisfy $\mathrm{supp}(p) = \mathrm{supp}(p') =: F$. By Lemma 1.4(3), $b(H(\sigma, p)) = p \in P_F^\circ$ and $b(H(\sigma, p')) = p' \in P_F^\circ$, and using the same dominating measure $\nu_F = \sum_{\theta \in F} \sigma_\theta$ and densities $(g_\theta)_{\theta \in F}$ (which depend only on $\sigma$ and $F$),
$$C_\lambda(H(\sigma, p)) = \lambda_F M(H(\sigma, p)) = \lambda_F \left(1 - \int_S \min_{\theta \in F} g_\theta\,d\nu_F\right) = \lambda_F M(H(\sigma, p')) = C_\lambda(H(\sigma, p')).$$

**Verification of (A2) ($\Psi(C_\lambda) = C_\lambda$ pointwise on $R$).** Fix any $\pi \in R$, and set $p := b(\pi)$ and $F := \mathrm{supp}(p)$.

*Upper inequality $\Psi(C_\lambda)(\pi) \le C_\lambda(\pi)$:* Take $\Lambda := \delta_\pi$. Then $\mathrm{supp}(\Lambda) \setminus T \subseteq \{\pi\}$ has cardinality at most $1$ (finite), $\alpha_\Lambda = b_\# \delta_\pi = \delta_p \in T$ (so $C_\lambda(\alpha_\Lambda) = 0$), and $\beta_\Lambda = \pi$ is trivially a mean-preserving spread of $\pi$. Thus $\Lambda \in \mathcal{A}(\pi)$, giving
$$\Psi(C_\lambda)(\pi) \le C_\lambda(\delta_p) + \int_R C_\lambda(\rho)\,d\delta_\pi(\rho) = 0 + C_\lambda(\pi) = C_\lambda(\pi).$$

*Lower inequality $\Psi(C_\lambda)(\pi) \ge C_\lambda(\pi)$:* Let $\Lambda \in \mathcal{A}(\pi)$ be arbitrary (in fact the argument holds for *every* Borel probability law $\Lambda$ on $R$ with $\pi \preceq_{\mathrm{MPS}} \beta_\Lambda$, without even needing finiteness of $\mathrm{supp}(\Lambda) \setminus T$). Write $\alpha := \alpha_\Lambda = b_\# \Lambda$ and $\beta := \beta_\Lambda = \int_R \rho\,d\Lambda(\rho)$. By Lemma 1.3(2), $b(\alpha) = b(\beta) = b(\pi) = p \in P_F^\circ$, and $\Lambda(E_F) = 1$ where $E_F = \{\rho \in R : \mathrm{supp}(b(\rho)) \subseteq F\}$.

We claim that for **every** $\rho \in E_F$, letting $r := b(\rho)$ and $G := \mathrm{supp}(r) \subseteq F$,
$$\lambda_F h_p(r) + \lambda_G M(\rho) \ge \lambda_F \int_P h_p(q)\,d\rho(q). \tag{$\star$}$$
There are two cases:
- *Case 1: $G = F$.* Then $\lambda_G = \lambda_F \ge 0$, and $r(\theta) > 0$ for all $\theta \in F$. Set $a := \min_{\theta \in F} \frac{r(\theta)}{p(\theta)} \in [0, 1]$, and for each $q \in P$ set $u(q) := \min_{\theta \in F} \frac{q(\theta)}{r(\theta)} \in [0, 1]$ (both lie in $[0, 1]$ by Lemma 1.1(1)). For every $\theta \in F$,
  $$\frac{q(\theta)}{p(\theta)} = \frac{r(\theta)}{p(\theta)} \cdot \frac{q(\theta)}{r(\theta)} \ge a \cdot u(q),$$
  so $\min_{\theta \in F} \frac{q(\theta)}{p(\theta)} \ge a u(q)$, i.e., $h_p(q) \le 1 - a u(q)$. Since $(1 - a)(1 - u(q)) \ge 0$,
  $$h_p(r) + h_r(q) = (1 - a) + (1 - u(q)) = 1 - a u(q) + (1 - a)(1 - u(q)) \ge 1 - a u(q) \ge h_p(q)$$
  holds pointwise for every $q \in P$. Integrating against $\rho(dq)$ and multiplying by $\lambda_F = \lambda_G \ge 0$ yields $(\star)$.
- *Case 2: $G \subsetneq F$.* Then there exists $\theta_0 \in F \setminus G$, so $r(\theta_0) = 0$ while $p(\theta_0) > 0$. Consequently $\min_{\theta \in F} \frac{r(\theta)}{p(\theta)} = 0$, whence $h_p(r) = 1$. By Lemma 1.1(1), $h_p(q) \le 1$ for every $q \in P$, so $\int_P h_p(q)\,d\rho(q) \le 1 = h_p(r)$. Since $\lambda_F \ge 0$, $\lambda_G \ge 0$, and $M(\rho) \ge 0$,
  $$\lambda_F h_p(r) + \lambda_G M(\rho) = \lambda_F + \lambda_G M(\rho) \ge \lambda_F \ge \lambda_F \int_P h_p(q)\,d\rho(q),$$
  proving $(\star)$ regardless of whether $\lambda_G < \lambda_F$, $\lambda_G = \lambda_F$, or $\lambda_G > \lambda_F$!

Now integrate $(\star)$ over $\rho \in E_F$ with respect to $\Lambda$ (using $\Lambda(E_F) = 1$, $b(\alpha) = p \in P_F^\circ$, and change of variables for $\alpha = b_\# \Lambda$):
$$C_\lambda(\alpha) + \int_R C_\lambda(\rho)\,d\Lambda(\rho) = \int_{E_F} \left( \lambda_F h_p(b(\rho)) + \lambda_{\mathrm{supp}(b(\rho))} M(\rho) \right) d\Lambda(\rho) \ge \lambda_F \int_{E_F} \left( \int_P h_p(q)\,d\rho(q) \right) d\Lambda(\rho) = \lambda_F \int_P h_p(q)\,d\beta(q) = \lambda_F M(\beta).$$
Finally, by Lemma 1.1(2), $h_p : P \to [0, 1]$ is continuous and convex on $P$. Since $\pi \preceq_{\mathrm{MPS}} \beta$ with $b(\beta) = b(\pi) = p$ and $\lambda_F \ge 0$,
$$\lambda_F M(\beta) = \lambda_F \int_P h_p(q)\,d\beta(q) \ge \lambda_F \int_P h_p(q)\,d\pi(q) = \lambda_F M(\pi) = C_\lambda(\pi).$$
Taking the infimum over all $\Lambda \in \mathcal{A}(\pi)$ gives $\Psi(C_\lambda)(\pi) \ge C_\lambda(\pi)$, hence $\Psi(C_\lambda)(\pi) = C_\lambda(\pi)$ for every $\pi \in R$.

**Non-proportionality to $M$ when $|\Theta| \ge 3$.** When $|\Theta| \ge 3$, there are $2^{|\Theta|} - |\Theta| - 1 \ge 4$ subsets $F \subseteq \Theta$ with $|F| \ge 2$. Choosing any non-constant family $\{\lambda_F\}$ (not all zero) gives two faces $F_1, F_2$ of size $\ge 2$ with $\lambda_{F_1} \neq \lambda_{F_2}$. At the full-revelation laws $\pi_{F_j} := \sum_{\theta \in F_j} \frac{1}{|F_j|} \delta_{e_\theta}$ ($j = 1, 2$), we have $M(\pi_{F_1}) = M(\pi_{F_2}) = 1$ and $C_\lambda(\pi_{F_1}) = \lambda_{F_1} \neq \lambda_{F_2} = C_\lambda(\pi_{F_2})$, so no single $\lambda > 0$ can satisfy $C_\lambda = \lambda M$ on $R$. In particular, for $\Theta = \{1, 2, 3\}$, the witness $C^*$ ($\lambda_{\{1,2,3\}} = 2$, $\lambda_{|F|=2} = 1$) satisfies $C^*(\pi_3) = 2 \neq 1 = C^*(\pi_2)$ while $M(\pi_3) = M(\pi_2) = 1$, proving Theorem 1.

**Characterization of weak lower semicontinuity (Theorem 2(3)).**
Suppose $C_\lambda$ satisfies $\lambda_G \le \lambda_F$ whenever $G \subseteq F$ with $|G| \ge 2$ (as does $C^*$). Let $\pi_n \to \pi$ weakly in $R$, with $p_n := b(\pi_n) \to p := b(\pi)$, $F_n := \mathrm{supp}(p_n)$, and $F := \mathrm{supp}(p)$. If $|F| = 1$, then $C_\lambda(\pi) = 0 \le \liminf_n C_\lambda(\pi_n)$. If $|F| \ge 2$, then for all sufficiently large $n$ we have $p_n(\theta) > 0$ for all $\theta \in F$, hence $F \subseteq F_n$, hence $\lambda_{F_n} \ge \lambda_F$ and $h_{p_n}(q) \ge \tilde{h}_n(q) := 1 - \min_{\theta \in F} \frac{q(\theta)}{p_n(\theta)}$ for all $q \in P$. Since $\sup_{q \in P} |\tilde{h}_n(q) - h_p(q)| \le \max_{\theta \in F} |p_n(\theta)^{-1} - p(\theta)^{-1}| \to 0$,
$$\liminf_{n \to \infty} C_\lambda(\pi_n) \ge \lambda_F \liminf_{n \to \infty} \int_P \tilde{h}_n\,d\pi_n = \lambda_F \int_P h_p\,d\pi = C_\lambda(\pi).$$
Conversely, if $G \subsetneq F$ with $|G| \ge 2$, let $u_G$ and $u_{F \setminus G}$ be uniform on $G$ and $F \setminus G$ respectively, and set $\pi_n := (1 - \frac{1}{n})\pi_{\mathrm{full}, u_G} + \frac{1}{n}\pi_{\mathrm{full}, u_{F \setminus G}} \to \pi_{\mathrm{full}, u_G}$ weakly (where $\pi_{\mathrm{full}, r} := \sum_{\theta \in \mathrm{supp}(r)} r(\theta)\delta_{e_\theta}$). Then $b(\pi_n) \in P_F^\circ$ and $M(\pi_n) = M(\pi_{\mathrm{full}, u_G}) = 1$, so weak lower semicontinuity requires $\lambda_F = \liminf_n C_\lambda(\pi_n) \ge C_\lambda(\pi_{\mathrm{full}, u_G}) = \lambda_G$. Finally, no admissible $C_\lambda$ is weakly continuous on $R$: pick $F$ with $|F| \ge 2$ and $\lambda_F > 0$, distinct $\theta_1, \theta_2 \in F$, and $\pi_n := (1 - \frac{1}{n})\delta_{e_{\theta_1}} + \frac{1}{n}\delta_{e_{\theta_2}} \to \delta_{e_{\theta_1}} \in T$ (if $|F| > 2$, replace $e_{\theta_2}$ by $\pi_{\mathrm{full}, u_{F \setminus \{\theta_1\}}}$); then $b(\pi_n) \in P_F^\circ$ and $C_\lambda(\pi_n) = \lambda_F > 0 = C_\lambda(\delta_{e_{\theta_1}})$.

---

### 3. Necessity: Complete Classification on all faces (Proof of Theorem 2)

Now suppose $C : R \to [0, \infty)$ is *any* admissible cost (satisfying (A1)–(A3)), with no continuity or separability assumed. We prove $C = C_\lambda$ via four lemmas.

**Lemma 3.1 (Blackwell monotonicity).**
*If $\pi, \beta \in R$ satisfy $\pi \preceq_{\mathrm{MPS}} \beta$, then $C(\pi) \le C(\beta)$.*

*Proof.* Take $\Lambda := \delta_\beta \in \mathcal{A}(\pi)$: $\mathrm{supp}(\Lambda) \setminus T \subseteq \{\beta\}$ is finite, $\alpha_\Lambda = \delta_{b(\beta)} \in T$ gives $C(\alpha_\Lambda) = 0$, and $\beta_\Lambda = \beta \succeq_{\mathrm{MPS}} \pi$. Thus $C(\pi) = \Psi(C)(\pi) \le 0 + C(\beta) = C(\beta)$. $\square$

**Lemma 3.2 (Face-scale constants $\lambda_F$).**
*For each nonempty $F \subseteq \Theta$, define the full-revelation law at prior $p \in P_F^\circ$ by $\pi_{\mathrm{full}, p} := \sum_{\theta \in F} p(\theta)\delta_{e_\theta}$. There exists a unique finite constant $\lambda_F \in [0, \infty)$ such that $C(\pi_{\mathrm{full}, p}) = \lambda_F$ for every $p \in P_F^\circ$, with $\lambda_{\{\theta\}} = 0$ for singletons.*

*Proof.* Let $\sigma^{\mathrm{full}}$ be the discrete-signal experiment with finite (hence Polish) signal space $S = \Theta$ and $\sigma^{\mathrm{full}}_\theta := \delta_\theta$. For any $p \in P_F^\circ$, $H(\sigma^{\mathrm{full}}, p) = \pi_{\mathrm{full}, p}$. By (A3), $C(\pi_{\mathrm{full}, p}) = C(\pi_{\mathrm{full}, p'})$ for all $p, p' \in P_F^\circ$, defining $\lambda_F \in [0, \infty)$. When $F = \{\theta\}$, $\pi_{\mathrm{full}, e_\theta} = \delta_{e_\theta} \in T$, so $\lambda_{\{\theta\}} = 0$. $\square$

**Lemma 3.3 (Global upper bound $C(\pi) \le \lambda_F M(\pi)$).**
*For every nonempty $F \subseteq \Theta$ and every $\pi \in R_F$ (finite or infinite support), $C(\pi) \le \lambda_F M(\pi)$.*

*Proof.* Let $p := b(\pi) \in P_F^\circ$. If $|F| = 1$, then $\pi \in T$ by Lemma 1.3(1), so $C(\pi) = 0 = \lambda_F M(\pi)$. Suppose $|F| \ge 2$, set $t := M(\pi) \in [0, 1]$, and define
$$\beta := (1 - t)\delta_p + t \pi_{\mathrm{full}, p} \in R.$$
We show $\pi \preceq_{\mathrm{MPS}} \beta$. Clearly $b(\beta) = (1 - t)p + t p = p = b(\pi)$. For every $q \in P_F$, set $m(q) := \min_{\theta \in F} \frac{q(\theta)}{p(\theta)} \in [0, 1]$ and $w_\theta(q) := q(\theta) - m(q)p(\theta) \ge 0$ ($\theta \in F$). Then
$$m(q) + \sum_{\theta \in F} w_\theta(q) = m(q) + \sum_{\theta \in F} q(\theta) - m(q) \sum_{\theta \in F} p(\theta) = 1, \qquad m(q)p + \sum_{\theta \in F} w_\theta(q) e_\theta = q.$$
Thus $q$ is a convex combination of $p$ and $\{e_\theta : \theta \in F\}$. For any continuous convex $\phi : P \to \mathbb{R}$,
$$\phi(q) \le m(q)\phi(p) + \sum_{\theta \in F} (q(\theta) - m(q)p(\theta))\phi(e_\theta) \qquad \forall q \in P_F.$$
Integrating with respect to $\pi$ (using $\pi(P_F) = 1$ from Lemma 1.3(1), $\int_P m(q)\,d\pi(q) = 1 - t$, and $\int_P q(\theta)\,d\pi(q) = p(\theta)$) yields
$$\int_P \phi(q)\,d\pi(q) \le (1 - t)\phi(p) + \sum_{\theta \in F} (p(\theta) - (1 - t)p(\theta))\phi(e_\theta) = (1 - t)\phi(p) + t \sum_{\theta \in F} p(\theta)\phi(e_\theta) = \int_P \phi(q)\,d\beta(q).$$
Hence $\pi \preceq_{\mathrm{MPS}} \beta$. Now take $\Lambda := (1 - t)\delta_{\delta_p} + t \delta_{\pi_{\mathrm{full}, p}}$. We have $\mathrm{supp}(\Lambda) \setminus T \subseteq \{\pi_{\mathrm{full}, p}\}$ (cardinality $\le 1$), $\alpha_\Lambda = \delta_p \in T$, and $\beta_\Lambda = \beta \succeq_{\mathrm{MPS}} \pi$. Therefore $\Lambda \in \mathcal{A}(\pi)$, and (A2) yields
$$C(\pi) = \Psi(C)(\pi) \le C(\delta_p) + (1 - t)C(\delta_p) + t C(\pi_{\mathrm{full}, p}) = t \lambda_F = \lambda_F M(\pi). \quad \square$$

**Lemma 3.4 (Global lower bound $C(\pi) \ge \lambda_F M(\pi)$).**
*For every nonempty $F \subseteq \Theta$ and every $\pi \in R_F$ (finite or infinite support), $C(\pi) \ge \lambda_F M(\pi)$.*

*Proof.* If $|F| = 1$, then $\lambda_F = 0$ and the inequality is trivial. Fix $F = \{\theta_1, \dots, \theta_k\}$ with $k := |F| \ge 2$ and any $\pi \in R_F$ with $p := b(\pi) \in P_F^\circ$.

*Step 1: Borel coarsening to $k$ signals.* For $i \in \{1, \dots, k\}$, define the Borel subset of $P_F$
$$R_i := \left\{ q \in P_F : \frac{q(\theta_i)}{p(\theta_i)} \le \frac{q(\theta_j)}{p(\theta_j)}\ \forall j \in \{1, \dots, k\},\ \text{and } \frac{q(\theta_i)}{p(\theta_i)} < \frac{q(\theta_j)}{p(\theta_j)}\ \forall j < i \right\}.$$
Then $\{R_1, \dots, R_k\}$ is a pairwise disjoint Borel partition of $P_F$, and on each $R_i$ we have $\min_{\theta \in F} \frac{q(\theta)}{p(\theta)} = \frac{q(\theta_i)}{p(\theta_i)}$. Define a finite-signal experiment $\bar{\sigma}$ on the finite (hence Polish) signal space $S := \{1, \dots, k\}$ by
$$\bar{\sigma}_\theta(\{i\}) := \frac{1}{p(\theta)} \int_{R_i} q(\theta)\,d\pi(q) \quad (\theta \in F,\ 1 \le i \le k),$$
and $\bar{\sigma}_\theta(\{1\}) := 1$ for $\theta \notin F$. Since $\pi(P_F) = 1$, each $\bar{\sigma}_\theta$ is a probability distribution on $S$: $\sum_{i=1}^k \bar{\sigma}_\theta(\{i\}) = \frac{1}{p(\theta)} \int_{P_F} q(\theta)\,d\pi(q) = 1$. Moreover, two crucial identities hold:
1. *Minimum-ratio property:* For every $i \in \{1, \dots, k\}$ and every $\theta \in F$, integrating $\frac{q(\theta_i)}{p(\theta_i)} \le \frac{q(\theta)}{p(\theta)}$ over $R_i$ yields
   $$\bar{\sigma}_{\theta_i}(\{i\}) \le \bar{\sigma}_\theta(\{i\}). \tag{1}$$
2. *Preservation of $M$:* Summing over $i = 1, \dots, k$ yields
   $$\sum_{i=1}^k \bar{\sigma}_{\theta_i}(\{i\}) = \sum_{i=1}^k \int_{R_i} \frac{q(\theta_i)}{p(\theta_i)}\,d\pi(q) = \int_{P_F} \min_{\theta \in F} \frac{q(\theta)}{p(\theta)}\,d\pi(q) = 1 - M(\pi). \tag{2}$$

Let $\bar{\pi} := H(\bar{\sigma}, p)$. Under prior $p$, signal $i$ has marginal probability $\sum_{\theta \in F} p(\theta)\bar{\sigma}_\theta(\{i\}) = \int_{R_i} \sum_{\theta \in F} q(\theta)\,d\pi(q) = \pi(R_i)$, and whenever $\pi(R_i) > 0$, its Bayesian posterior is the conditional barycenter $q^{(i)} := \frac{1}{\pi(R_i)} \int_{R_i} q\,d\pi(q) \in P_F$. Hence $\bar{\pi} = \sum_{i : \pi(R_i) > 0} \pi(R_i)\delta_{q^{(i)}}$ has $b(\bar{\pi}) = p$. For every continuous convex $\phi : P \to \mathbb{R}$, applying Lemma 1.5 to each conditional law $\pi_i := \frac{1}{\pi(R_i)}\pi|_{R_i}$ gives $\phi(q^{(i)}) \le \frac{1}{\pi(R_i)} \int_{R_i} \phi\,d\pi$, and summing over $i$ shows $\bar{\pi} \preceq_{\mathrm{MPS}} \pi$. By Lemma 3.1,
$$C(\bar{\pi}) \le C(\pi). \tag{3}$$

*Step 2: Telescoping sequence of finite-signal experiments.* For each $m \in \{0, 1, \dots, k\}$, define a finite-signal experiment $\tau^{(m)}$ on the finite (hence Polish) disjoint-union signal space $S_m := \{e_\theta : \theta \in \Theta\} \sqcup \{m+1, \dots, k\}$ by setting, for each $\theta \in F$:
$$\tau^{(m)}_\theta(\{j\}) := \bar{\sigma}_\theta(\{j\}) \quad (m+1 \le j \le k), \qquad \tau^{(m)}_\theta(\{e_\theta\}) := \sum_{i=1}^m \bar{\sigma}_\theta(\{i\}), \qquad \tau^{(m)}_\theta(\{e_{\theta'}\}) := 0 \quad (\theta' \neq \theta),$$
and $\tau^{(m)}_\theta(\{e_\theta\}) := 1$ for $\theta \notin F$. Each $\tau^{(m)}_\theta$ is a probability distribution on $S_m$. Note that $H(\tau^{(0)}, p) = H(\bar{\sigma}, p) = \bar{\pi}$ and $H(\tau^{(k)}, p) = \pi_{\mathrm{full}, p}$. By prior invariance (A3), for each $m \in \{0, \dots, k\}$ the finite real number
$$c_m := C(H(\tau^{(m)}, p'))$$
is independent of $p' \in P_F^\circ$, with $c_0 = C(\bar{\pi})$ and $c_k = \lambda_F$.

*Step 3: One-step sequential inequality and boundary-prior limit.* Fix $m \in \{1, \dots, k\}$ and any prior $p' \in P_F^\circ$. Under $\tau^{(m-1)}$ at prior $p'$, each signal $s \in S_{m-1}$ occurs with probability $w_s(p') := \sum_{\theta \in F} p'(\theta)\tau^{(m-1)}_\theta(\{s\})$, and whenever $w_s(p') > 0$ it induces the posterior $r_s \in P_F$ with $r_s(\theta) = p'(\theta)\tau^{(m-1)}_\theta(\{s\}) / w_s(p')$ for $\theta \in F$ (and $0$ for $\theta \notin F$). Notice that $w_m(p') = \sum_{\theta \in F} p'(\theta)\bar{\sigma}_\theta(\{m\})$.
- If $w_m(p') = 0$, then since $p'(\theta) > 0$ for all $\theta \in F$, we have $\bar{\sigma}_\theta(\{m\}) = 0$ for all $\theta \in F$, so $H(\tau^{(m)}, p') = H(\tau^{(m-1)}, p')$, giving $c_m = c_{m-1} = c_{m-1} + \bar{\sigma}_{\theta_m}(\{m\})\lambda_F$.
- If $w_m(p') > 0$, define the finite-support Borel probability law on $R$:
  $$\Lambda_m := w_m(p')\,\delta_{\pi_{\mathrm{full}, r_m}} + \sum_{s \in S_{m-1} \setminus \{m\} : w_s(p') > 0} w_s(p')\,\delta_{\delta_{r_s}}.$$
  Then $\mathrm{supp}(\Lambda_m) \setminus T \subseteq \{\pi_{\mathrm{full}, r_m}\}$ has cardinality at most $1$ (finite). By linearity of pushforward and mixture (which remains valid even if distinct signals $s, s' \in S_{m-1}$ happen to induce identical posteriors $r_s = r_{s'}$):
  $$\alpha_{\Lambda_m} = b_\# \Lambda_m = \sum_{s \in S_{m-1} : w_s(p') > 0} w_s(p')\,\delta_{r_s} = H(\tau^{(m-1)}, p'),$$
  and since $w_m(p') r_m(\theta) = p'(\theta)\bar{\sigma}_\theta(\{m\})$ and $w_{e_\theta}(p') = p'(\theta)\sum_{i=1}^{m-1} \bar{\sigma}_\theta(\{i\})$ (with $r_{e_\theta} = e_\theta$ whenever $w_{e_\theta}(p') > 0$),
  $$\beta_{\Lambda_m} = w_m(p')\pi_{\mathrm{full}, r_m} + \sum_{s \in S_{m-1} \setminus \{m\} : w_s(p') > 0} w_s(p')\,\delta_{r_s} = \sum_{\theta \in F} p'(\theta)\!\left(\sum_{i=1}^m \bar{\sigma}_\theta(\{i\})\right)\delta_{e_\theta} + \sum_{j = m+1}^k w_j(p')\,\delta_{r_j} = H(\tau^{(m)}, p').$$
  Hence $\Lambda_m \in \mathcal{A}(H(\tau^{(m)}, p'))$. Note that $G_m := \mathrm{supp}(r_m) = \{\theta \in F : \bar{\sigma}_\theta(\{m\}) > 0\}$ is nonempty and **independent of $p' \in P_F^\circ$**. Since $C$ vanishes on $T$ and $C(\pi_{\mathrm{full}, r_m}) = \lambda_{G_m}$ by Lemma 3.2 (including when $|G_m| = 1$, where $\pi_{\mathrm{full}, r_m} \in T$ and $\lambda_{G_m} = 0$), applying (A2) gives
  $$c_m = C(H(\tau^{(m)}, p')) = \Psi(C)(H(\tau^{(m)}, p')) \le C(H(\tau^{(m-1)}, p')) + w_m(p')\,\lambda_{G_m} = c_{m-1} + w_m(p')\,\lambda_{G_m}. \tag{4}$$

Now choose the sequence of priors $p'_\varepsilon \in P_F^\circ$ (for $0 < \varepsilon < 1/k$) with $p'_\varepsilon(\theta_m) := 1 - (k - 1)\varepsilon$ and $p'_\varepsilon(\theta) := \varepsilon$ for $\theta \in F \setminus \{\theta_m\}$. As $\varepsilon \to 0^+$, $w_m(p'_\varepsilon) \to \bar{\sigma}_{\theta_m}(\{m\})$. There are two cases:
- *Subcase A: $\bar{\sigma}_{\theta_m}(\{m\}) > 0$.* By the minimum-ratio inequality $(1)$, $\bar{\sigma}_\theta(\{m\}) \ge \bar{\sigma}_{\theta_m}(\{m\}) > 0$ for every $\theta \in F$, so $G_m = F$ and therefore $\lambda_{G_m} = \lambda_F$. Letting $\varepsilon \to 0^+$ in $(4)$ gives $c_m \le c_{m-1} + \bar{\sigma}_{\theta_m}(\{m\})\lambda_F$.
- *Subcase B: $\bar{\sigma}_{\theta_m}(\{m\}) = 0$.* Then $w_m(p'_\varepsilon) = \varepsilon \sum_{\theta \in F \setminus \{\theta_m\}} \bar{\sigma}_\theta(\{m\}) \to 0$ as $\varepsilon \to 0^+$. Because $\lambda_{G_m} \in [0, \infty)$ is a fixed **finite** constant independent of $\varepsilon$ (using (A1)), letting $\varepsilon \to 0^+$ in $(4)$ gives $c_m \le c_{m-1} + 0 = c_{m-1} + \bar{\sigma}_{\theta_m}(\{m\})\lambda_F$.

Thus $c_m \le c_{m-1} + \bar{\sigma}_{\theta_m}(\{m\})\lambda_F$ holds for every $m \in \{1, \dots, k\}$. Summing over $m = 1, \dots, k$ and applying $(2)$ and $(3)$ yields
$$\lambda_F = c_k \le c_0 + \left(\sum_{m=1}^k \bar{\sigma}_{\theta_m}(\{m\})\right)\lambda_F = C(\bar{\pi}) + (1 - M(\pi))\lambda_F \le C(\pi) + (1 - M(\pi))\lambda_F.$$
Subtracting the finite quantity $(1 - M(\pi))\lambda_F$ yields $C(\pi) \ge \lambda_F M(\pi)$. $\square$

**Completion of Proof of Theorem 2.** Combining Lemmas 3.3 and 3.4 gives $C(\pi) = \lambda_F M(\pi)$ for every $\pi \in R_F$ and every nonempty $F \subseteq \Theta$, i.e., $C = C_\lambda$ on $R$. By (A1), $C$ is positive somewhere, so $\lambda_F > 0$ for at least one $F$ with $|F| \ge 2$. Uniqueness of $\{\lambda_F : |F| \ge 2\}$ follows immediately from evaluating $C(\pi_{\mathrm{full}, u_F}) = \lambda_F$. When $|\Theta| = 2$, $F = \Theta$ is the sole subset of size $\ge 2$, forcing $C = \lambda_\Theta M$ with $\lambda_\Theta > 0$ globally on $R$. When $|\Theta| \ge 3$, there are $2^{|\Theta|} - |\Theta| - 1 \ge 4$ subsets of size $\ge 2$, and Section 2 shows every nonzero choice in $[0, \infty)^{2^{|\Theta|} - |\Theta| - 1}$ is admissible. $\square$

## Adversarial checks

1. **Why identical-support prior invariance cannot be strengthened to cross-support invariance.**
   Even the benchmark cost $M$ itself fails prior invariance across priors with different supports: on $\Theta = \{1, 2, 3\}$, let $\sigma$ have binary signal space $\{0, 1\}$ with $\sigma_1 = \sigma_2 = \delta_0$ and $\sigma_3 = \delta_1$. At $p = (\frac{1}{2}, \frac{1}{2}, 0)$, $H(\sigma, p) = \delta_p \in T$ so $M(H(\sigma, p)) = 0$; at $p' = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$, $H(\sigma, p') = \frac{2}{3}\delta_{(1/2, 1/2, 0)} + \frac{1}{3}\delta_{(0, 0, 1)}$ so $M(H(\sigma, p')) = 1 \neq 0$. Thus restricting prior invariance to identical-support pairs is unavoidable, and it is precisely this face-by-face scope—combined with the boundary saturation $h_p(r) = 1$ in Case 2 of $(\star)$—that permits arbitrary independent face scales $\lambda_F$ when $|\Theta| \ge 3$.

2. **Continuity vs. lower semicontinuity across faces.**
   One might ask whether imposing continuity or lower semicontinuity eliminates the counterexample. As proved in Section 2, *no* admissible cost—not even $M$ itself on $|\Theta| = 2$—is weakly continuous on $R$, because $\pi_n = (1 - \frac{1}{n})\delta_{e_1} + \frac{1}{n}\delta_{e_2} \to \delta_{e_1} \in T$ satisfies $M(\pi_n) = 1 \not\to 0 = M(\delta_{e_1})$. On the other hand, weak lower semicontinuity holds for $C_\lambda$ if and only if $G \subseteq F \implies \lambda_G \le \lambda_F$ on $\{|F| \ge 2\}$. Thus our flagship witness $C^*$ ($\lambda_{\{1,2,3\}} = 2$, $\lambda_{|F|=2} = 1$) survives *every* standard regularity strengthening simultaneously (strict positivity on $R \setminus T$, symmetry, boundedness, posterior separability, stratum continuity, and global weak lower semicontinuity), while non-monotone costs such as $\lambda_{\{1,2,3\}} = 1, \lambda_{\{1,2\}} = 5$ still satisfy $\Psi(C) = C$ pointwise despite failing lower semicontinuity.

3. **Why non-continuous / non-separable alternatives fail on a single face ($|\Theta| = 2$).**
   Theorem 2 shows that on $|\Theta| = 2$, no exotic non-$M$ cost exists. Checking concrete naive candidates illustrates the exact mechanism:
   - *Indicator cost $D_{\mathrm{ind}}(\pi) = \mathbf{1}_{\pi \notin T}$:* Prior-invariant and vanishes on $T$, but fails $\Psi(D_{\mathrm{ind}}) = D_{\mathrm{ind}}$. For $\pi = \frac{1}{2}\delta_{(2/5, 3/5)} + \frac{1}{2}\delta_{(3/5, 2/5)}$ ($M(\pi) = \frac{1}{5}$), $\Lambda = \frac{4}{5}\delta_{\delta_{(1/2,1/2)}} + \frac{1}{5}\delta_{\pi_{\mathrm{full}, (1/2,1/2)}}$ gives $\alpha = \delta_{(1/2,1/2)} \in T$, $\beta \succeq_{\mathrm{MPS}} \pi$, and two-round cost $0 + \frac{1}{5} < 1 = D_{\mathrm{ind}}(\pi)$.
   - *Nonlinear compositions $f(M(\pi))$:* Mixing $\delta_p$ with $\pi_{\mathrm{full}, p}$ gives $f(s) \le s f(1)$, while revealing $\pi_{\mathrm{full}, p}$ in two rounds via $\alpha = (1 - s)\delta_p + s\pi_{\mathrm{full}, p}$ and $\rho = \pi_{\mathrm{full}, p}$ at $p$ gives $f(1) \le f(s) + (1 - s)f(1)$, forcing $f(s) = s f(1)$.
   - *Singular-part boundary-atom costs $A(\pi) = \frac{1}{2}(\frac{\pi(\{e_1\})}{p(1)} + \frac{\pi(\{e_2\})}{p(2)})$ and $B(\pi) = \max(\frac{\pi(\{e_1\})}{p(1)}, \frac{\pi(\{e_2\})}{p(2)})$:* Both are prior-invariant and Blackwell-monotone on $|\Theta| = 2$, yet both fail $\Psi(D) = D$ because interior first-round moves can amplify boundary weight cheaply: taking $\rho_L = \frac{1}{2}\delta_{e_1} + \frac{1}{2}\delta_{(1/2, 1/2)}$ (mean $(\frac{3}{4}, \frac{1}{4})$) and $\rho_R = \frac{1}{2}\delta_{(1/2, 1/2)} + \frac{1}{2}\delta_{e_2}$ (mean $(\frac{1}{4}, \frac{3}{4})$), $\Lambda_A = \frac{1}{2}\delta_{\rho_L} + \frac{1}{2}\delta_{\rho_R}$ gives $A(\alpha) + \int A\,d\Lambda_A = 0 + \frac{1}{3} < \frac{1}{2} = A(\beta)$, and $\Lambda_B = \frac{1}{2}\delta_{\rho_L} + \frac{1}{2}\delta_{\delta_{(1/4, 3/4)}}$ gives $B(\alpha) + \int B\,d\Lambda_B = 0 + \frac{1}{3} < \frac{1}{2} = B(\beta)$.

4. **Infinite-support laws $\pi \in R$ and diffuse $\Lambda|_T$.**
   Both Theorem 1 and Theorem 2 cover arbitrary Borel probability laws $\pi \in R$ (finite or continuous/singular infinite support) and arbitrary admissible $\Lambda$ whose restriction $\Lambda|_T$ may have uncountable diffuse support. On continuous examples: for $\mathrm{Unif}([0, 1])$ on $|\Theta| = 2$, $M(\mathrm{Unif}([0, 1])) = \frac{1}{2}$ and the Lemma 3.4 coarsening gives $\bar{\pi} = \frac{1}{2}\delta_{(1/4, 3/4)} + \frac{1}{2}\delta_{(3/4, 1/4)}$ with exact equality $M(\bar{\pi}) = \frac{1}{2}$; for $\mathrm{Unif}(\Delta_2)$ on $|\Theta| = 3$, $\mathbb{E}[\min(q_1, q_2, q_3)] = \int_0^{1/3} (1 - 3t)^2\,dt = \frac{1}{9}$, so $M(\mathrm{Unif}(\Delta_2)) = \frac{2}{3}$, matched identically by the 3-triangle centroid coarsening $\bar{\pi} = \frac{1}{3}\delta_{(1/9, 4/9, 4/9)} + \frac{1}{3}\delta_{(4/9, 1/9, 4/9)} + \frac{1}{3}\delta_{(4/9, 4/9, 1/9)}$, giving $C^*(\mathrm{Unif}(\Delta_2)) = \frac{4}{3}$ vs. $C^*(\mathrm{Unif}(P_{\{1,2\}})) = \frac{1}{2}$. Notice also that our necessity proof requires only two-round choices $\Lambda$ with $|\mathrm{supp}(\Lambda) \setminus T| \le 1$ and finite-signal experiments with at most $2|\Theta|$ signals, while our sufficiency proof holds for all Polish-signal experiments and all Borel laws $\Lambda$ on $R$ (even without restricting $\mathrm{supp}(\Lambda) \setminus T$ to be finite).

5. **Role of finiteness and boundary-subface edge cases in Lemma 3.4.**
   In Step 3 of Lemma 3.4, if a coarse signal $m$ induces a posterior $r_m$ on a proper subface $G_m \subsetneq F$, the face scale $\lambda_{G_m}$ can be arbitrarily larger than $\lambda_F$ (as in $C_{\mathrm{nonmon}}$ with $\lambda_F = 1, \lambda_{G_m} = 1000$). Subcase B handles this cleanly: the minimum-ratio inequality $(1)$ forces $\bar{\sigma}_{\theta_m}(\{m\}) = 0$, so $w_m(p'_\varepsilon) = O(\varepsilon) \to 0$, and finiteness $\lambda_{G_m} < \infty$ ensures $w_m(p'_\varepsilon)\lambda_{G_m} \to 0$. Empty partition cells ($\pi(R_m) = 0$) give $w_m = 0$ and $\tau^{(m)} = \tau^{(m-1)}$ identically, and signal collisions ($r_s = r_{s'}$ for distinct signals in $\tau^{(m-1)}$) are absorbed automatically by linearity of $b_\#$ and mixture integration.

6. **Exact-arithmetic verification.**
   The pure-Python `fractions.Fraction` verification suite verify.py executes 8 independent exact-arithmetic test suites (0 floating-point operations, exit code 0), checking: (1) $C^*$ and four structural variants on $|\Theta| = 3, 4$; (2) 90 deterministic + 100 fuzzed exact prior-invariance checks plus the different-support contrast; (3) 108 pointwise branch checks and 200 fuzzed two-round Bellman checks across interior, face-drop, non-monotone, and MPS cases; (4) Lemma 3.3 exact barycentric decompositions and convex-function MPS checks; (5) Lemma 3.4 coarse-graining and exact telescoping equalities $b_\# \Lambda_m = H(\tau^{(m-1)}, p'_\varepsilon)$ and $\int \rho\,d\Lambda_m = H(\tau^{(m)}, p'_\varepsilon)$ with verified coverage of Case 1, Case 2 ($\lambda_{G_m} = 1000 \gg \lambda_F = 1$), empty regions, and duplicate-posterior collisions, plus 39 fuzzed classification trials; (6) exact refutations of $D_{\mathrm{ind}}, A, B$, discontinuity of $M$, and the LSC characterization; (7) closed-form continuous laws $\mathrm{Unif}([0, 1])$ and $\mathrm{Unif}(\Delta_2)$.

## Lean plan

Formalizing FE-279 in Lean 4 + Mathlib naturally splits into **Track A** (complete formal proof of the existential question, Theorem 1, ~300 LoC) and **Track B** (the converse classification, Theorem 2, ~550 LoC).

### Track A: Formal proof of Theorem 1 (answering FE-279)

1. **`FE279/Defs.lean`** (~80 LoC)
   - Fix finite state type `Θ` with `[Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]`; define `P Θ := stdSimplex ℝ Θ` (subtype of `Θ → ℝ` with induced Euclidean topology) and `R Θ := MeasureTheory.ProbabilityMeasure (P Θ)` (weak topology in Mathlib).
   - Define `T Θ := Set.range (fun p : P Θ => ProbabilityMeasure.dirac p)`, barycenter `bary (π : R Θ) : P Θ` via Bochner integral `∫ q, (q : Θ → ℝ) ∂π`, and finite support `suppP (p : P Θ) : Finset Θ := Finset.univ.filter (fun θ => 0 < p.1 θ)`.
   - Define `h_p (p q : P Θ) : ℝ := 1 - (suppP p).inf' (suppP_nonempty p) (fun θ => q.1 θ / p.1 θ)` and `M (π : R Θ) : ℝ := ∫ q, h_p (bary π) q ∂π`.
   - Define `MPS (π β : R Θ) : Prop`, the admissible set `Adm (π : R Θ)` of probability measures `Λ : ProbabilityMeasure (R Θ)` with `(support Λ \ T Θ).Finite`, first-round pushforward `alpha Λ := Λ.map bary_aemeasurable`, terminal mixture `beta Λ := Measure.bind (Λ : Measure (R Θ)) (fun ρ => (ρ : Measure (P Θ)))`, and `Psi (D : R Θ → ℝ) (π : R Θ) : ℝ := sInf ...`.
   - Define Polish-signal experiment structure `Experiment Θ` (a `Type*` `S` with `[TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]` and `σ : Θ → ProbabilityMeasure S`), Bayesian posterior law `H (e : Experiment Θ) (p : P Θ) : R Θ`, and `PriorInvariant (C : R Θ → ℝ) : Prop`.

2. **`FE279/Prelims.lean`** (~100 LoC)
   - Prove `h_p_mem_Icc`, `h_p_continuous`, and `h_p_convexOn` (`ConvexOn ℝ (Set.univ) (h_p p)` via `Finset.le_inf'` and `ConvexOn.sub` / `ConcaveOn.finset_inf'`).
   - Prove `face_confinement` (Lemma 1.3): `bary (alpha Λ) = bary (beta Λ)` via `Measure.integral_bind` and `Measure.integral_map`, and `∀ᵐ ρ ∂Λ, suppP (bary ρ) ⊆ suppP (bary π)` via `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`.
   - Prove `H_bary` and `M_H_eq_meet_deficit` (Lemma 1.4): form `ν := ∑ θ ∈ suppP p, (e.σ θ : Measure S)`, extract densities `g θ := Measure.rnDeriv (e.σ θ) ν` using Mathlib's `Measure.rnDeriv_le_one_of_le` / `Measure.withDensity_rnDeriv_eq`, and cancel `Z_p` inside `∫ s, (1 - inf' ...) ∂μ_p` via `MeasureTheory.integral_withDensity_eq_integral_smul`.

3. **`FE279/Witness.lean`** (~120 LoC)
   - Define `C_face (lam : Finset Θ → ℝ) (π : R Θ) : ℝ := lam (suppP (bary π)) * M π`, and specialize to `Θ = Fin 3`, `C_star` with `lam F := if F.card = 3 then 2 else if F.card = 2 then 1 else 0`.
   - Prove `C_face_priorInvariant` directly from `H_bary` and `M_H_eq_meet_deficit`.
   - Prove `pointwise_branch_ineq` (`(⋆)`): split on `suppP r = suppP p` vs `suppP r ⊂ suppP p`; in Case 1 use algebraic lemma `(1 - a) + (1 - u) = 1 - a * u + (1 - a) * (1 - u) ≥ 1 - a * u`; in Case 2 obtain `θ₀ ∈ F \ G`, deduce `h_p p r = 1`, and use `h_p q ≤ 1` and `0 ≤ lam G * M ρ`.
   - Integrate `(⋆)` with `MeasureTheory.integral_mono_ae`, apply `Measure.integral_bind` and `MPS` applied to `h_p_continuous` + `h_p_convexOn`, and combine with the `Λ = dirac π` upper bound to prove `Psi C_star = C_star`.
   - Exhibit `π3` and `π2` on `Fin 3`, prove `M π3 = 1`, `M π2 = 1`, `C_star π3 = 2`, `C_star π2 = 1`, and conclude `¬ ∃ λ > 0, ∀ π, C_star π = λ * M π`.

### Track B: Formal proof of Theorem 2 (Complete Classification)

4. **`FE279/Classification.lean`** (~550 LoC)
   - **Lemma 3.1 (`blackwell_mono`):** Instantiate `Adm` with `Λ = ProbabilityMeasure.dirac β`.
   - **Lemma 3.2 (`face_scale`):** Define `σ_full` on `S = Θ` (finite discrete space, automatically `PolishSpace`) and apply `PriorInvariant`.
   - **Lemma 3.3 (`upper_bound`):** Formalize the barycentric identity `q = m(q) • p + ∑ θ ∈ F, (q θ - m(q) * p θ) • e θ` using `ConvexOn.map_sum_le`, integrate against `π` to obtain `MPS π ((1 - t)δ_p + t π_full)`, and apply `Psi C = C` with the 2-atom measure `Λ = (1 - t)δ_{δ_p} + t δ_{π_full}`.
   - **Lemma 3.4 (`lower_bound`):**
     - Formalize the finite-dimensional Jensen inequality (Lemma 1.5) via Mathlib's `ConvexOn.map_integral_le` (or supporting hyperplane on `affineSpan ℝ (closure ...)`).
     - Define the Borel partition `R_i` via `Finset.min'` on `Fin k` (measurable since each `{q | q θ_i / p θ_i ≤ q θ_j / p θ_j}` is closed and strict inequalities are open), construct `σ_bar : Experiment Θ` on `Fin k`, prove `bar_pi ≤_MPS π` and `1 - ∑ i, σ_bar (θ_i) i = M π`.
     - Construct the telescoping family `τ m : Experiment Θ` on `Θ ⊕ Fin (k - m)`, build `Λ_m` as a finite convex combination of Diracs in `R Θ` (with at most one atom outside `T Θ`), prove exact measure equalities `alpha Λ_m = H (τ (m - 1)) p'` and `beta Λ_m = H (τ m) p'`, and pass to the limit `Filter.Tendsto` along `p'_ε` (`ε → 0⁺`) splitting on `σ_bar (θ_m) m > 0` vs `= 0` to conclude `C π ≥ lam F * M π`.

### Anticipated formalization friction & mitigations
- **Weak-topology `ProbabilityMeasure` integration & `Measure.bind`:** Mathlib's `ProbabilityMeasure` wraps `Measure` with `[IsProbabilityMeasure]`. Keep `beta` and `integral` proofs at the underlying `Measure` level (coercing `(Λ : Measure (R Θ))`) and lift back via `ProbabilityMeasure.toMeasure_injective`, avoiding boilerplate around `ProbabilityMeasure.bind`.
- **Measurability of `ρ ↦ C_face ρ` inside `∫ C_face dΛ`:** Even though `C_face` is globally Borel measurable, proving `∫ C_face dΛ = ∑ ρ ∈ S_Λ, Λ {ρ} * C_face ρ` directly from `(support Λ \ T Θ).Finite` and `C_face|_T = 0` avoids needing measurability of an arbitrary `C` in Track B while remaining compatible with Track A.
- **Regular conditional probability for `H(σ, p)`:** Avoid invoking general Polish disintegration (`ProbabilityTheory.condDistrib`) when `Θ` is finite! Defining `H(σ, p)` directly via Radon–Nikodym densities against `ν_F = ∑ θ ∈ F, σ θ` (Lemma 1.4) gives a 20-line proof of existence, uniqueness, barycenter, and meet-deficit identity using only `Measure.rnDeriv`.
