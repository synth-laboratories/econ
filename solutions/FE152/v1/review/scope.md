ACCEPT

The supplied `resolution` faithfully answers the stated pilot question, including the requirement that **every recurring position** achieve a rate strictly above two. It also resolves consequential ambiguities in the meaning of “rate.”

### 1. Economic conclusion and quantifiers

| Interpretation | Result | Declaration |
|---|---|---|
| Lower asymptotic rate, fixed cohort size, time-varying observation sets | **Yes** | `economic_298`, `directed_600` |
| Asymmetry at every transition | **Yes** | `economic_299` |
| Exactly two observed predecessors per agent | **Yes**, with sufficiently large fixed cohorts | `economic_two_observations` |
| Ordinary limiting rates above two at every position | **No** | `convergent_position_bound` |
| Fixed observation lists | **No** | `fixed_lists_limsup` |
| Periodic observation lists | **No** | `periodic_lower_obstruction` |
| Sustained improvement above two over every sufficiently late fixed-length window | **No** | `fixed_window_frequent` |

The principal affirmative witness has 298 positions and satisfies

$$
\forall t\ge1,\quad\forall i,\qquad
\frac{r_{t,i}}{t+1}\ge2.00005.
$$

The 600-position witness improves this guarantee to $2.25$.

These are simultaneous guarantees over all positions and all economic generations after initialization. The schedule is selected before quantifying over admissible priors and signal noise. There is no selection of favorable positions, realizations, or subsequences.

### 2. Economic model and identification

The geometric representation survives scrutiny.

- `Parameters`, `privateLaw`, `signalLaw_probability`, and `signalLaw_independent` establish nondegenerate binary-state, conditionally independent Gaussian private signals.
- `observations` and `profileView` restrict each agent to its own signal and the selected preceding-generation actions. Generation one has no social observations.
- `IsBayesRule.balance` imposes the integrated posterior identity against every nonnegative measurable observation test. This is a substantive Bayesian restriction.
- `historyAction_bayesian` establishes that identity under the primitive signal laws. `hiddenShift_view` and `hiddenShift_density` supply the critical likelihood argument.
- `optimal_reply_iff` and `optimal_profile_iff` establish the connection to conditional quadratic-loss minimization.
- `PosteriorProfile.actions` establishes almost-sure uniqueness under both states, including for arbitrary feasible Bayesian profiles.
- `EffectiveCount`, `countLaw_unique`, and `economic_counts_iff` identify the effective count independently through the distribution of reported evidence.

In particular, conditional on state $\theta\in\{-1,1\}$, net reported log odds have the Gaussian law

$$
N\left(\frac{2\theta r}{\sigma^2},
       \frac{4r}{\sigma^2}\right).
$$

`private_log_likelihood` and `independent_evidence_law` connect this parameterization to independent private signals.

The apparent weakness of `EconomicCounts` allowing a separate profile at each finite horizon is addressed by `prefixSample_law`, `historyAction_prefix`, `horizon_independent_strategy`, and profile uniqueness. The finite-horizon formulation suffices for the deterministic asymptotic count claims.

### 3. Reconstruction of the affirmative argument

`IsPool` represents orthogonal projection of the state-loading vector onto the available information span. A calibrated statistic has effective count equal to its squared norm. `rowCount_step` establishes the exact Bayesian recursion

$$
r_{t+1,i}=1+P_t(S_{t,i}),
$$

where $P_t(A)$ denotes pooled effective information from positions in $A$.

The construction in `Teams.lists` divides a fixed cohort into two teams of size $n$. At powers of two in economic time, the next cohort observes the entire preceding cohort. Between these dates, one team follows a permutation of individual predecessors while the other observes its entire team.

Suppose a block starts with pooled count $R$. After $j$ steps, let $a$ denote the first team's average statistic and $p$ the second team's pooled statistic.

`SplitInfo` and `SignalFrame.split_block` establish, among other invariants,

$$
\begin{aligned}
\langle u,a\rangle&=R+j,\\
R+(2-1/n)j&\le\|p\|^2\le R+2j,\\
\langle a,p\rangle^2&\le R\|p\|^2,\\
\|a-cp\|^2&\le 2j/n
\end{aligned}
$$

for an appropriate $c\in[0,1]$.

The essential mechanism is that a signed contrast of the two summaries removes much of their common inherited evidence while retaining useful state loading. `SplitInfo.pooled` and `split_bonus` convert this into

$$
\frac{P_{\mathrm{end}}}{j}
\ge y+1-\frac1n+\frac{n}{8y^2},
\qquad y=1+\frac Rj.
$$

For $n=149$, `block_149` bounds this expression strictly above $6.0002$. Since endpoint dates double, `Teams.at_resets` renews a pooled rate of at least $3.0001$.

Finally, `Teams.individual` ensures every intervening agent retains at least the initial pooled count plus the elapsed number of private signals. For block starting generation $g$ and $1\le j\le g$,

$$
\frac{r_{g+j,i}}{g+j}
\ge \frac{3.0001g+j}{g+j}
\ge 2.00005.
$$

`Teams.uniform` and `geometric_298` formalize this last step. This closes the potentially serious gap between exceptional pooled information at reset dates and individual information throughout the block.

### 4. Adversarial checks

**Asymmetry.** `AsymmetricAt` means the position-indexed observation matrix has a nonreciprocal edge. `asymmetric_matching` establishes this through an explicit three-cycle. Full-observation reset transitions are symmetric. `economic_299` handles the stricter interpretation by adding a permanent one-way listener, whose own lower rate is established by `addListener_lower`.

The listener is economically peripheral, so this result does not establish that directedness itself causes the efficiency gain. The question asks whether asymmetric networks can achieve it, which the witness establishes.

**Nonvacuity.** The concrete cohort types have the claimed positive cardinalities. `Parameters` is inhabited, for example by prior $1/2$ and standard deviation $1$. `history_frame` and `exists_row_pool` construct the required geometric objects. `every_schedule_bayesian` and `economic_laws` discharge the economic obligations without imposing favorable equilibrium selection.

**Quantifier integrity.** `every_position_iff_minimum` and `minimum_liminf_eq` correctly exploit finite cohort size. A rotating weakest position cannot evade the guarantee. `rowRate_le_card` supplies genuine boundedness for real-valued liminf calculations.

**Stronger two-parent claim.** `economic_two_observations` has the correct order of quantifiers. The cohort threshold may depend on the requested rate, while cohort size remains fixed thereafter. `BinaryForest.schedule_of_chain` constructs a single infinite schedule with stable prefixes. `BinaryForest.Next.rate` includes inactive and auxiliary positions. There is no growing-cohort shortcut.

**Negative results.** `convergent_position_bound` assumes convergence at every position, explicitly. The minimum limiting-rate group eventually becomes predecessor-closed by `minimum_group_closed`. `pooled_drift`, `choose_drift`, and `no_persistent_deficit` then rule out a minimum limiting rate exceeding $2-1/K$. The affirmative construction necessarily exploits nonconvergence.

`fixed_window_frequent` supplies a separate obstruction for persistent marginal growth. Its frequent-window formulation also avoids relying exclusively on conventions for real-valued liminf of potentially unbounded increments.

**Integrity.** I found no visible `sorry`, added axioms, circular substantive assumptions, shadowed rate operators, or replacement of the economic conclusion by an assumed count recursion. The final theorem explicitly packages `EconomicLaws` for arbitrary nonempty finite cohorts and schedules. I reviewed the supplied source as untrusted evidence. I did not independently rerun Lean or inspect the output of `#print axioms resolution`.

### 5. Scope and remaining ambiguity

The decisive ambiguity is whether “per generation” means an asymptotic cumulative lower rate, an ordinary limiting rate, or persistent incremental growth. The formalization distinguishes all three and obtains different answers.

The result concerns deterministic one-step networks with Gaussian private signals, exact real-valued posterior actions, quadratic loss, and fixed finite cohorts. It does not establish analogous conclusions for discrete actions, arbitrary signal distributions, noisy observation of actions, or endogenous network formation. It also does not establish that asymmetry is necessary.

Those are legitimate scope boundaries. None defeats the stated pilot.

**Final assessment:** The affirmative lower-rate construction and the corresponding impossibility results cover the working question. The economic identification is substantial, the existential witnesses are nonvacuous, and the universal position requirement is preserved. No statement-level revision is required.