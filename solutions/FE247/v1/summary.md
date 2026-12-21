# FE-247 · Learning bounded contracts from outcomes alone
*An exponential barrier to uniform sublinear regret*

## Setting and result

A principal repeatedly offers contracts to a fixed agent with $n$ hidden actions and $m$ observable outcomes. The principal knows the reward vector $r\in[0,1]^m$. Each action $i$ has an unknown outcome distribution $q_i$ and cost $c_i\in[0,1]$. Given payments $t\in[0,1]^m$, the agent maximizes $q_i\cdot t-c_i$, breaking ties in the principal’s favor and then by a fixed order. The principal observes only the realized outcome.

Writing $U_A(t)=q_{i_A(t)}\cdot(r-t)$ for expected principal payoff, regret relative to the best full-information contract is
$$
\operatorname{Reg}_T=T\sup_t U_A(t)
-\mathbb E\sum_{\tau=1}^T U_A(t_\tau).
$$

**Theorem.** For every integer $h\ge1$ and $n\ge3$, set $m=512h+1$ and $T=2^h$. There exists a public reward vector such that, for every fixed final tie-breaking order and every randomized adaptive policy, some single fixed agent forces
$$
\boxed{\operatorname{Reg}_T\ge\frac{T-1}{12}.}
$$
Every action is uniquely optimal for the agent under some feasible contract.

## The hidden incentive pattern

The crux is that inducing a profitable action requires substantial alignment with a hidden pattern of payments. Until the principal achieves that alignment, observed outcomes follow technologies common to every hidden agent.

Set $d=256h$. There is one failure worth zero and $d$ pairs of successes worth one. A hidden vector $\sigma\in\{-1,+1\}^d$ selects one label from each pair.

The $n-1$ common actions have equally spaced success probabilities $z\in[1/2,1]$, uniform conditional success distributions and costs $z(z-1/2)/2$. The special action succeeds uniformly over the $d$ selected labels and costs $5/16$.

Let $f$ denote failure payment, $a$ the mean payment across all successes and $b$ the mean across selected labels. Nonnegative payments imply $a\ge b/2$.

A selected common action $z>1/2$ must outperform the costless action, requiring $a-f\ge z/2$. Its principal payoff therefore satisfies
$$
v_z=z(1-a+f)-f\le z(1-z/2)\le1/2.
$$
The costless action satisfies the same cap directly. Selecting the special action requires
$$
b-5/16\ge(a+f)/2\ge b/4,
$$
so $b\ge5/12$. Paying exactly $5/12$ on selected labels and zero elsewhere attains this bound through favorable tie-breaking. Thus the benchmark is $7/12$, and every failure to induce the special action costs at least $1/12$.

Every common action $z$ is strictly induced by paying $z-1/4$ uniformly on successes and zero on failure. Paying $7/16$ exclusively on selected labels strictly induces the special action.

## Why adaptive experimentation fails

Against the common sure-success action, inducing the special action requires $b-a\ge1/16$. Defining payment contrasts $x_j=t_{j,+}-t_{j,-}\in[-1,1]$, this implies
$$
\sum_{j=1}^d\sigma_jx_j=2d(b-a)\ge d/8.
$$
For uniformly independent hidden signs, Hoeffding’s inequality bounds the probability that any fixed contract succeeds by
$$
\exp(-d/128)=e^{-2h}\le4^{-h}=T^{-2}.
$$

Run the policy against a reference agent containing only common actions. Its entire transcript is independent of $\sigma$. The actual and reference processes can share identical outcomes until the first special-action selection. Consequently, a union bound over the reference contracts gives probability at most $T/T^2=1/T$ of ever reaching that action.

Otherwise every round loses at least $1/12$. Averaging over hidden signs, outcomes and private randomness yields
$$
\mathbb E_\sigma[\operatorname{Reg}_T]
\ge\frac{T}{12}(1-1/T)=\frac{T-1}{12}.
$$
Hence one fixed agent forces the stated bound.

## Scope

For every fixed integer $k\ge1$, this rules out uniform guarantees of the form
$$
P(m,n)T^{1-\varepsilon}\log^L(2+m+n+T)
$$
for any polynomial $P$, fixed $\varepsilon>0$, real $L$ and dimension-independent horizon cutoff. Along the constructed sequence, dividing this rate by $T$ gives at most $\operatorname{poly}(h)2^{-\varepsilon h}\to0$.

The impossibility holds both with three actions and with exactly $m^k$ strictly inducible actions. It leaves open sublinear regret at fixed dimensions and guarantees with sufficiently large dimension-dependent prefactors or starting horizons.

## Prior work

This is the strict payment-cap formulation motivated by [Paul Dütting, Michal Feldman and Inbal Talgam-Cohen, §7.2](https://arxiv.org/pdf/2412.16384#page=83). The distinction matters even for three actions.

[Bacchiocchi et al., Algorithms 1 and 5](https://arxiv.org/html/2309.09801v4) allow larger exploratory payments while comparing against bounded contracts. Their positive result stands. The polynomial-action question with that extra freedom remains outside this proof.

The paired perturbations are related to [Paninski’s uniformity-testing construction](https://www.columbia.edu/cu/neurotheory/pdfs/Paninski_2008.pdf). Here the principal observes a sample from the hidden distribution only when a contract induces the corresponding action.
