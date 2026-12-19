# Polynomial menus for nearly optimal selling

### Setting and result

A monopolist sells $n$ heterogeneous goods to a single additive, risk-neutral buyer. The buyer privately observes nonnegative values $V_1,\ldots,V_n$, drawn independently from arbitrary distributions known to the seller. Each menu entry specifies allocation probabilities $x\in[0,1]^n$ and a payment $p\geq0$. The buyer selects one offer maximizing
$$
u(v;x,p)=v\cdot x-p,
$$
breaking ties in favor of higher payments. The outside option $(0,0)$ is always available.

Let $\operatorname{OPT}(\mu)$ denote the supremum of expected revenue over all menus admitting such choices at every nonnegative type with measurable payments.

**Theorem.** For every fixed $\varepsilon\in(0,1)$, there exist natural numbers $C(\varepsilon),d(\varepsilon)$ such that every independent valuation distribution $\mu$ with $0<\operatorname{OPT}(\mu)<\infty$ admits a finite menu $S$ satisfying
$$
\boxed{
\begin{aligned}
|S|&\leq C(\varepsilon)n^{d(\varepsilon)},\\
\operatorname{Rev}_{\mu}(S)&\geq(1-\varepsilon)\operatorname{OPT}(\mu).
\end{aligned}}
$$

The outside option counts toward menu size. Both polynomial constants are uniform across dimensions and distributions.

### The compression problem

Even selling goods separately can require $2^n$ menu entries to represent every purchasable subset. Two obstacles complicate approximation. Rare, extremely high values can generate substantial revenue, while numerous small values can produce exponentially many distinct preferences.

The central insight is to reserve allocation capacity for extreme values and represent ordinary purchases through sparse patterns of large values, averaging over the remaining small values.

### Preserving tail revenue

Normalize optimal revenue to one and set $\tau=\varepsilon/10$. A proportional price discount, finite approximation by dense subsets, and Fatou’s lemma establish that finite menus attain the unrestricted revenue supremum arbitrarily closely.

Start with a finite menu earning at least $1-\tau$. Choose widely separated thresholds $L<H$ such that realizations with maximum value in $[L,H)$ contribute at most $\tau$ revenue. Delete offers priced above $2L$, and let $c_i$ be the maximum surviving allocation probability for good $i$.

Define
$$
r_i(H)=\sup_{s\geq H}s\Pr(V_i\geq s).
$$
Separate selling implies $\sum_i r_i(H)\leq1$. A one-dimensional incentive argument, holding other values fixed, bounds the remaining tail revenue by
$$
\mathcal R(c,H)+\tau,\qquad
\mathcal R(c,H)=\sum_i(1-c_i)r_i(H).
$$

The factor $1-c_i$ measures the additional allocation available to monetize an exceptionally valuable good. Independence controls interference from other goods. After compressing the bounded problem while respecting these caps, at most $n$ additional single-good offers recover the reserved revenue within $3\tau$.

### Compressing the bounded problem

After truncation and discretization, individual values, total expected value and prices are bounded by a constant $R$. Erase a narrow valuation band $[a,b)$ carrying little expected value. Retain smaller values $W_i$ and round values above $b$ into a finite set $T$ of large-value magnitudes called marks.

The expected number of marks is at most $R/b$. Consequently, ignoring profiles with more than $K$ marks costs at most $R^2/(bK)$ revenue. The remaining profiles require at most
$$
(|T|+1)^Kn^K
$$
offers.

Group goods by their mark frequencies relative to their small-value means. For each retained profile $Q$, independently resample small values and relocate marks within groups. Average the selected payments. Each unmarked regular good in group $G$ receives allocation probability
$$
\bar x_{Q,i}
=\frac{\sum_{j\in G}\mathbb E[W_jx_j^Q]}
{\sum_{j\in G}\mathbb E[W_j]}.
$$

This preserves the group’s expected allocation-weighted contribution. Independence bounds aggregate fluctuations uniformly across competing offers. Resampling arguments establish approximate utility maximization for the matching profile.

If its utility shortfall is $e$, discounting prices by $\gamma$ gives the actual winning payment
$$
p_{\mathrm{win}}\geq(1-\gamma)\bar p_Q-e/\gamma.
$$

### Conclusion and scope

Finite families of threshold bands make $K$ and $|T|$ depend only on $\varepsilon$. Combining all approximation losses yields normalized revenue at least $1-9\tau\geq1-\varepsilon$.

The result permits heterogeneous, atomic and unbounded distributions, even with infinite expected welfare. It is existential and allows randomized allocations. It establishes neither computational efficiency nor comparable guarantees for correlated values or deterministic menus. Independent Lean verification remains unconfirmed.