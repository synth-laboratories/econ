# FE-247 · Learning bounded contracts from outcomes alone

*Lean checked · Human review pending*

## 1. The question and the result

Consider a principal who repeatedly contracts with the same agent. The principal knows the value of each possible outcome but does not know which actions the agent can take, how costly they are, or which outcome distributions they generate. After posting a contract, the principal observes only the realized outcome. Can experimentation eventually deliver a uniformly good contract when the number of actions is polynomial in the number of outcomes?

Every exploratory payment is capped at one. The result does not cover policies allowed to exceed the cap during exploration. The working formulation is motivated by Paul Dütting, Michal Feldman and Inbal Talgam-Cohen, [*Algorithmic Contract Theory: A Survey* (2024)](https://arxiv.org/pdf/2412.16384#page=83), §7.2, immediately following Theorem 7.5, PDF p. 83.

**The answer to the stated pilot question is negative for every fixed positive integer $k$.** The impossibility holds even with three actions. It also holds when the number of actions is exactly the prescribed polynomial $m^k$, with every action strictly inducible.

The central finite-horizon result is the following.

**Theorem 1 (Finite lower bound).** For every positive integer $h$ and every integer $n\geq 3$, set
$$
m=512h+1,\qquad T=2^h.
$$
There exists a public reward vector $r\in[0,1]^m$ such that, for every fixed final tie-breaking order and every admissible randomized policy, there is a single fixed agent with $n$ actions for which expected regret satisfies
$$
\boxed{\operatorname{Reg}_T\geq \frac{T-1}{12}.}
$$
Every action of this agent is uniquely optimal for the agent under some feasible contract.

The key economic difficulty is that a highly profitable action may respond only to contracts that discriminate among outcomes in a particular hidden pattern. The principal can observe arbitrarily many detailed outcomes from other actions while receiving little guidance about which pattern to reward.

The construction makes this difficulty quantitative. A principal who knows the hidden pattern can earn $7/12$ per round. Every contract that fails to induce the special action earns at most $1/2$. Yet each feasible contract induces the special action for only an exponentially small fraction of possible hidden patterns.

*Declaration trace.* The finite theorem is `FE247.Hard.indexed_lower_bound`. The asymptotic conclusion is `resolution`, through `FE247.hard_scales` and `FE247.both_counts`. Declaration names below omit the common `FE247` namespace where convenient.

## 2. Economic primitives and the uniform guarantee

There are $m$ outcomes and $n$ actions. The public reward vector is $r\in[0,1]^m$. The agent has a fixed collection
$$
A=((q_i,c_i))_{i=1}^n,
$$
where $q_i$ is a probability distribution over outcomes and $c_i\in[0,1]$ is the cost of action $i$.

A contract specifies payments $t\in[0,1]^m$. If action $i$ is taken, expected agent utility and expected principal payoff are
$$
u_i(t)=q_i\cdot t-c_i,
\qquad
v_i(t)=q_i\cdot(r-t).
$$

The agent is myopic. It first maximizes $u_i(t)$, then maximizes $v_i(t)$ among utility maximizers, and finally resolves any remaining tie according to a fixed action order $\rho$. Write $i_A(t)$ for the resulting action and
$$
U_A(t)=v_{i_A(t)}(t)
$$
for the principal's expected payoff.

The principal posts contracts sequentially. Conditional on the selected action, each outcome is freshly sampled from its law. The history contains previous contracts and realized outcomes. The selected actions remain hidden.

Define the full-information benchmark
$$
V_A=\sup_{t\in[0,1]^m}U_A(t).
$$
Expected regret is
$$
\operatorname{Reg}_T(A,\pi)
=
TV_A-\mathbb E_\pi\!\left[\sum_{\tau=1}^{T}U_A(t_\tau)\right].
$$
The expectation includes outcome randomness and the principal's private randomization.

The proposed uniform guarantee asks whether, for each fixed $k\geq1$, there exist a real bivariate polynomial $P$, constants $\varepsilon>0$ and $L\in\mathbb R$, and a uniform horizon cutoff $N$, such that whenever $n\leq m^k$ and $T\geq N$, the principal can guarantee
$$
\operatorname{Reg}_T
\leq
P(m,n)T^{1-\varepsilon}
\bigl[\log(2+m+n+T)\bigr]^L.
\tag{1}
$$

The quantifier order matters. These growth parameters must be chosen independently of the dimensions, horizon and rewards. The principal may then choose a fresh randomized policy for each public instance. That policy must work against every hidden agent.

A policy can depend on a private random seed drawn from an arbitrary probability space. Conditional on the seed, it specifies a deterministic contract at every finite history. This permits adaptive randomization and unrestricted computation.

*Declaration trace.* `Box`, `Law` and `Agent` encode the primitives. `Best`, `Best.unique` and `Agent.act` implement the choice rule. `History`, `Plan`, `Agent.earn`, `Agent.benchmark` and `Agent.regret` describe the repeated interaction. `Achievable` and `UniformGuarantee` specify the quantifiers.

## 3. A family of hidden technologies

Fix a positive integer $d$. There is one failure outcome $F$ and $d$ pairs of success outcomes,
$$
(j,-),\ (j,+),\qquad j=1,\ldots,d.
$$
Thus $m=2d+1$. Failure has reward zero and every success has reward one.

A hidden vector
$$
\sigma\in\{-1,+1\}^d
$$
selects one member of each pair. Its associated support is
$$
S_\sigma=\{(j,\sigma_j):1\leq j\leq d\}.
$$
There are $2^d$ possible hidden supports.

### Common actions

For $n\geq3$, introduce $n-1$ common actions indexed by the equally spaced grid
$$
\mathcal Z=
\left\{\frac12+\frac{i}{2(n-2)}
  :i=0,\ldots,n-2\right\}.
$$

Action $z\in\mathcal Z$ succeeds with probability $z$. Conditional on success, its outcome is uniform over all $2d$ success labels. Its cost is
$$
c(z)=\frac{z(z-1/2)}2.
$$

These technologies are identical across hidden agents. In particular, the grid includes a costless action with success probability $1/2$ and a sure-success action costing $1/4$.

### The special action

The remaining action succeeds with certainty and generates a uniform outcome on $S_\sigma$. Its cost is $5/16$.

The special action therefore shares its gross expected reward with the common action $z=1$. Its distinctive feature is the concentration of its outcome distribution on a hidden subset. This allows a sufficiently informed principal to target incentives more precisely.

All costs and probabilities satisfy the stipulated bounds.

For any feasible contract, define
$$
f=t_F,\qquad
a=\frac1{2d}\sum_{j=1}^d(t_{j,+}+t_{j,-}),
\qquad
b=\frac1d\sum_{j=1}^d t_{j,\sigma_j}.
$$

Here $a$ is the mean payment under uniform success, while $b$ is the expected payment under the special action. Nonnegative payments imply
$$
a\geq \frac b2.
\tag{2}
$$

Expected utilities and principal payoffs reduce to four scalar expressions.

| Action | Agent utility | Principal payoff |
|---|---|---|
| Common $z$ | $f+z(a-f)-z(z-1/2)/2$ | $z(1-a+f)-f$ |
| Special | $b-5/16$ | $1-b$ |

Write these as $u_z,v_z,u_*,v_*$, respectively.

*Declaration trace.* `Hard.Out`, `Hard.Act`, `Hard.Signs`, `Hard.grid`, `Hard.actionCost`, `Hard.commonLaw`, `Hard.support` and `Hard.family` define the construction. The scalar reductions are `Hard.utility_common`, `Hard.utility_special`, `Hard.payoff_common` and `Hard.payoff_special`. Inequality (2) is `Hard.half_b_le_a`.

## 4. The full-information contracting problem

The next step establishes the exact value of knowing the hidden support.

### 4.1. Every selected common action earns at most $1/2$

For any common action,
$$
u_z-u_{1/2}
=
\left(z-\frac12\right)
\left(a-f-\frac z2\right).
\tag{3}
$$

Suppose $z>1/2$ is selected. Its incentive constraint against the costless action implies
$$
a-f\geq \frac z2.
$$
Consequently,
$$
\begin{aligned}
v_z
&=z(1-a+f)-f\\
&\leq z(1-z/2)-f\\
&=\frac12-\frac{(1-z)^2}{2}-f\\
&\leq\frac12.
\end{aligned}
$$

For $z=1/2$, the same conclusion follows directly from
$$
v_{1/2}=\frac12-\frac{a+f}{2}.
$$

Thus the principal cannot earn more than $1/2$ whenever a common action is chosen. The economic constraint is the compensation necessary to move the agent away from its costless technology.

### 4.2. The special action earns at most $7/12$

If the special action is selected, its incentive constraint against $z=1/2$ gives
$$
b-\frac5{16}\geq\frac{a+f}{2}.
$$
Using (2) and $f\geq0$,
$$
b-\frac5{16}\geq\frac b4.
$$
Hence
$$
b\geq\frac5{12},
\qquad
v_*=1-b\leq\frac7{12}.
\tag{4}
$$

This bound incorporates the unavoidable spillover of targeted payments to the common technologies. Every dollar of expected special-action compensation contributes at least half a dollar to the conditional success payment under the common actions.

### 4.3. An optimal contract

Suppose the principal knows $\sigma$. Pay $5/12$ on every outcome in $S_\sigma$, and zero elsewhere. Then
$$
f=0,\qquad a=\frac5{24},\qquad b=\frac5{12}.
$$

The special action and the costless common action both yield agent utility $5/48$. Equation (3) shows that every other common action yields weakly lower utility, since $a<1/4\leq z/2$.

The special action gives the principal $7/12$, strictly exceeding the payoff available from any tied common action. Favorable tie-breaking therefore selects the special action.

Combining attainment with the upper bounds proves
$$
V_\sigma=\frac7{12}.
\tag{5}
$$

Call a contract a **hit** for $\sigma$ if it induces the special action, and a **miss** otherwise. Every miss incurs expected instantaneous regret of at least
$$
\frac7{12}-\frac12=\frac1{12}.
\tag{6}
$$

*Declaration trace.* `common_comparison`, `common_cap`, `special_cap`, `optimal_probe`, `Hard.cap_common`, `Hard.payoff_upper`, `Hard.optimal_contract`, `Hard.benchmark_eq` and `Hard.gap_if_miss`.

### 4.4. Every action is economically genuine

The construction accommodates arbitrarily many distinct actions without adding actions that can never be chosen.

To induce a particular common action $z$, pay zero on failure and $z-1/4$ uniformly on every success. For any other common action $w$,
$$
u_z-u_w=\frac{(w-z)^2}{2}>0.
$$
A uniform success payment also makes the special action strictly inferior to the common action $z=1$, because their expected payments coincide and the special action costs $1/16$ more.

To induce the special action strictly, pay $7/16$ on its hidden support and zero elsewhere. Its utility is $1/8$, whereas the highest common utility is $7/64$.

Every action is therefore a unique utility maximizer under some feasible contract. This property will matter when imposing $n=m^k$ exactly.

*Declaration trace.* `common_strict`, `uniform_excludes_special`, `special_strict` and `Hard.strictly_inducible`.

## 5. An illustrative five-outcome economy

Consider $d=2$ and $n=3$. There are four successes, one failure, and two common actions with success probabilities $1/2$ and $1$.

Suppose the hidden support is
$$
S_\sigma=\{(1,+),(2,-)\}.
$$

The optimal contract pays $5/12$ precisely on these two labels. Now consider a principal who identifies the first label correctly but mistakenly rewards $(2,+)$.

The uniform success mean remains $a=5/24$, while the special-action mean falls to $b=5/24$. The special action consequently yields utility
$$
\frac5{24}-\frac5{16}=-\frac5{48}.
$$
The costless action yields $5/48$, so it is chosen. The principal earns $19/48$, compared with the benchmark $28/48$.

The observed outcome is drawn from the common technology. Conditional on success, each of the four success labels is equally likely, including labels outside the hidden support.

This small example illustrates the incentive mechanism. The exponential quantitative lower bound requires the larger dimensions developed next.

## 6. A single contract reaches very few hidden agents

The special action must compete with the common sure-success action. If it is selected, then
$$
b-\frac5{16}\geq a-\frac14,
$$
which requires
$$
b-a\geq\frac1{16}.
\tag{7}
$$

Define the within-pair payment contrasts
$$
x_j=t_{j,+}-t_{j,-}\in[-1,1].
$$
Direct expansion gives
$$
2d(b-a)=\sum_{j=1}^d\sigma_jx_j.
$$
Thus every hit satisfies
$$
\sum_{j=1}^d\sigma_jx_j\geq\frac d8.
\tag{8}
$$

This is the principal informational restriction. A successful contract must exhibit substantial positive alignment with the hidden signs.

**Lemma 2 (Single-contract bound).** If $d=256h$, then for every feasible contract $t\in[0,1]^m$,
$$
\frac1{2^d}\sum_\sigma
\mathbf 1\{t\text{ hits }\sigma\}
\leq4^{-h}.
\tag{9}
$$

**Proof.** The supplied argument uses an elementary exponential estimate so that all constants can be tracked explicitly. For $-1\leq y\leq1$,
$$
e^{y/8}\leq \frac{101}{100}+\frac y8.
\tag{10}
$$

To verify it, start with $u=y/64$. The inequality $e^{-u}\geq1-u$ gives $e^u(1-u)\leq1$. Since
$$
(1+u+1/4000)(1-u)\geq1
$$
throughout this interval, $e^u\leq1+u+1/4000$.

Whenever $e^u\leq1+u+c$ and $|u|\leq M$, squaring gives
$$
e^{2u}\leq1+2u+2c+(M+c)^2.
$$
Applying this three times, the successive error bounds can be taken as $1/1300$, $13/5000$ and $1/100$. This proves (10).

For each hidden sign vector introduce the nonnegative weight
$$
W_\sigma=\prod_{j=1}^d
\left(\frac{101}{100}+\frac{\sigma_jx_j}{8}\right).
$$

Whenever the contract hits, equations (8) and (10) imply
$$
W_\sigma
\geq \exp\left(\frac18\sum_j\sigma_jx_j\right)
\geq e^{d/64}
\geq\left(\frac{65}{64}\right)^d.
$$

On the other hand, summing over all sign vectors factorizes coordinate by coordinate. The positive and negative linear terms cancel, giving
$$
\sum_\sigma W_\sigma
=2^d\left(\frac{101}{100}\right)^d.
$$

It follows that the fraction of hits is at most
$$
\left(\frac{101/100}{65/64}\right)^d.
$$

Finally, the rational inequality
$$
4\left(\frac{101}{100}\right)^{256}
\leq\left(\frac{65}{64}\right)^{256}
$$
implies (9) upon raising both sides to the power $h$. For example, the inequality follows by retaining the first five terms of the binomial expansion of $(1+9/1616)^{256}$. $\square$

The bound applies to the entire continuous contract space. The principal is free to choose arbitrary real payments and need not use contracts resembling the optimal targeted contract.

*Declaration trace.* `special_separation`, `Hard.contrast`, `Hard.threshold`, `Tail.exp_double`, `Tail.exp_affine`, `Tail.product_lower`, `Tail.ratio`, `Hard.sum_weight` and `Hard.hit_bound`.

## 7. Why adaptive experimentation cannot escape the bound

A single-contract counting argument is insufficient on its own. An adaptive principal may choose future contracts using observations correlated with the hidden vector. The proof handles this dependence by introducing a reference process.

Fix a deterministic plan $\pi$, which may depend on the full observation history.

At each contract $t$, compute the agent's choice among the common actions alone, applying the same three-stage choice rule. Let $Q^0(t)$ denote the resulting outcome law.

This law is independent of $\sigma$. Moreover, whenever $t$ misses $\sigma$, the actual choice is exactly the reference choice. Indeed, the selected common action maximizes all three successive criteria among the common actions, and the final order makes the resulting choice unique.

Consequently,
$$
Q_\sigma(t)=Q^0(t)
\quad\text{on every miss.}
\tag{11}
$$

The reference process always draws outcomes from $Q^0(t)$, even when the posted contract would have induced a special action for some hidden vector.

### 7.1. Counting hits in the reference process

Let $H$ denote a history, and let $H+(t,j)$ denote its extension by a posted contract and outcome. Write $I_\sigma(t)$ for the hit indicator.

Define $C_\sigma(\ell,H)$ as the expected number of hits for $\sigma$ over the next $\ell$ rounds of the reference process. Its recursion is
$$
C_\sigma(0,H)=0,
$$
$$
C_\sigma(\ell+1,H)
=
I_\sigma(t)+
\mathbb E_{j\sim Q^0(t)}
 C_\sigma(\ell,H+(t,j)),
\qquad t=\pi(H).
$$

Because the reference continuation law is common to all signs, summing this recursion over $\sigma$ and applying Lemma 2 yields, by induction,
$$
\frac1{2^d}\sum_\sigma C_\sigma(\ell,H)
\leq\frac{\ell}{4^h}.
\tag{12}
$$

### 7.2. Comparing reference hits with actual regret

Let $D_\sigma(\ell,H)$ be expected regret over the next $\ell$ rounds under the actual agent. The crucial comparison is
$$
\ell\leq
12D_\sigma(\ell,H)+\ell C_\sigma(\ell,H).
\tag{13}
$$

We prove it by induction on $\ell$. The zero-round case is immediate.

Suppose there are $\ell+1$ rounds remaining. If the current contract hits, then $C_\sigma(\ell+1,H)\geq1$. Actual regret is nonnegative because the benchmark dominates every feasible contract. Equation (13) follows immediately.

If the current contract misses, its instantaneous regret is at least $1/12$ by (6). Equation (11) makes the actual and reference continuation laws identical for this step. Averaging the induction hypothesis under that common law gives
$$
12D_\sigma(\ell+1,H)
+\ell C_\sigma(\ell+1,H)
\geq1+\ell.
$$
Increasing the coefficient of the nonnegative tally from $\ell$ to $\ell+1$ completes the induction.

This comparison deliberately permits arbitrary changes in the actual transcript after a hit. It captures precisely the information needed before the special technology is first reached.

### 7.3. Average deterministic regret

Set $T=2^h$, so $4^h=T^2$. From (12),
$$
\frac1{2^d}\sum_\sigma C_\sigma(T,\varnothing)
\leq\frac1T.
$$

Average (13) over hidden vectors at the empty history. Then
$$
T\leq
12\frac1{2^d}\sum_\sigma D_\sigma(T,\varnothing)+1.
$$
Therefore every deterministic plan satisfies
$$
\frac1{2^d}\sum_\sigma D_\sigma(T,\varnothing)
\geq\frac{T-1}{12}.
\tag{14}
$$

*Declaration trace.* `Hard.reference`, `Hard.reference_if_miss`, `Hard.law_if_miss`, `Agent.loss_succ`, `Agent.loss_nonneg`, `Hard.tally`, `Hard.tally_bound`, `Hard.loss_plus_tally` and `Hard.total_loss`.

## 8. Randomization and a single fixed agent

Let $\omega$ be the policy's private seed, distributed according to $\mu$, and let $\pi_\omega$ be its conditional deterministic plan.

Equation (14) holds for every seed realization. Integrating and interchanging a finite sum with the integral gives
$$
\frac1{2^d}\sum_\sigma
\int D_\sigma(T,\varnothing;\pi_\omega)\,d\mu(\omega)
\geq\frac{T-1}{12}.
$$

At least one sign vector $\sigma^*$ must consequently satisfy
$$
\operatorname{Reg}_T(A_{\sigma^*},\pi)
\geq\frac{T-1}{12}.
$$

The selection of $\sigma^*$ occurs **after averaging over private randomness**. It can depend on the policy, but it is independent of its realized seed and all realized outcomes. The same agent remains in place throughout the interaction.

The integrability assumption in the formal model ensures these expectations are well-defined. Ordinary measurable randomized policies satisfy it because per-round payoffs lie in $[-1,1]$.

Finally, $d=256h$ gives $m=512h+1$. Bijections transport the constructed outcome and action sets to ordinary indexed sets while preserving utilities, payoffs, final priorities, histories, earnings and strict inducibility. This completes Theorem 1.

*Declaration trace.* `Seed.finite_integral`, `Seed.exists_large_integral`, `Agent.regret_eq_integral`, `Hard.fixed_sign`, `Hard.lower_bound`, `Relabel.earn`, `Relabel.forces` and `Hard.indexed_lower_bound`.

## 9. Refuting every proposed polynomial guarantee

Fix any $k\geq1$ and proposed parameters $P,\varepsilon,L,N$ from (1).

Along the hard instances,
$$
m=512h+1,\qquad n\leq m^k,\qquad T=2^h.
$$
Both dimensions grow at most polynomially in $h$. The logarithmic term also grows at most polynomially in $h$.

More explicitly, let $S=2+m+n$. The polynomial admits an upper bound $P(m,n)\leq CS^D$ for some $C\geq0$ and integer $D$. For $h\geq1$, the supplied growth argument bounds both $S$ and $\log(S+T)$ above by
$$
(516+513^k)h^{k+1}.
$$

Since $\log(S+T)\geq1$, a fixed real logarithmic exponent can be bounded above by a larger nonnegative integer exponent whenever $P(m,n)\geq0$. Negative polynomial values already give an insufficient upper bound.

Thus, for appropriate constants $C'$ and $D'$, the proposed rate divided by $T$ is at most
$$
C'h^{D'}2^{-\varepsilon h}.
$$
This tends to zero. In particular, one can choose $h$ arbitrarily large, with $T\geq N$, so that the proposed rate is strictly below
$$
\frac T{24}\leq\frac{T-1}{12}.
$$

The same choice of $h$ works for every $3\leq n\leq m^k$. Theorem 1 contradicts the proposed guarantee at all these action counts simultaneously.

In particular, it contradicts the guarantee at both $n=3$ and $n=m^k$. Hence, for every positive integer $k$ and every prescribed family of final tie orders,
$$
\boxed{\neg\operatorname{UniformGuarantee}(k,\rho).}
$$

*Declaration trace.* `Growth.polynomial_upper`, `Growth.scale_bounds`, `Growth.exponential_wins`, `Growth.rate_small`, `Growth.rateReal_small`, `Forces.excludes`, `hard_scales`, `both_counts` and `resolution`.

## 10. Scope, interpretation and limitations

The phrase “the number of actions grows polynomially” admits two natural readings. It may describe an upper bound $n\leq m^k$, or require actual growth such as $n=m^k$. The proof covers both. Strict inducibility ensures that the second interpretation is addressed with genuinely available technologies.

The result concerns **uniform regret across dimensions**. It establishes a linear lower bound along horizons exponential in the number of outcomes, with
$$
T=2^{(m-1)/512}.
$$
It leaves open what rates are attainable when the dimensions remain fixed and the horizon grows indefinitely. It also leaves open guarantees with sufficiently large dimension-dependent prefactors or dimension-dependent starting horizons.

The logarithmic qualification covers fixed powers, including real powers, of the combined logarithm in (1). The proof uses the specified bounded payment space, a fixed myopic agent, outcome-only observations and the stated favorable tie-breaking convention. Other information structures or contracting environments require separate analysis.

The private-seed formulation accommodates standard measurable adaptive randomization. A separate formal equivalence theorem covering policies presented as stochastic kernels is outside the supplied development.

### Prior work and verification

This is the strict payment-cap formulation motivated by [Paul Dütting, Michal Feldman and Inbal Talgam-Cohen, §7.2](https://arxiv.org/pdf/2412.16384#page=83). The distinction matters even for three actions.

[Bacchiocchi et al., Algorithms 1 and 5](https://arxiv.org/html/2309.09801v4) allow larger exploratory payments while comparing against bounded contracts. Their positive result stands. The polynomial-action question with that extra freedom remains outside this proof.

The paired perturbations are related to [Paninski’s uniformity-testing construction](https://www.columbia.edu/cu/neurotheory/pdfs/Paninski_2008.pdf). Here the principal observes a sample from the hidden distribution only when a contract induces the corresponding action.

The [journal version of Bacchiocchi et al.](https://doi.org/10.1016/j.artint.2025.104334) also permits larger exploratory payments. Related lower bounds hide the follower’s best response in a small region of the leader’s strategy space. See [Peng, Shen, Tang and Zuo, Theorem 7](https://www.weiran-shen.info/page_files/learning_optimal_strategies_to_commit_to.pdf#page=5) and [Zhao, Zhu, Jiao and Jordan, Theorem 3.1](https://proceedings.mlr.press/v202/zhao23o/zhao23o.pdf#page=4). The three-action construction here enforces the contract’s payoff and payment restrictions.

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.
