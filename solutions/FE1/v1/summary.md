# Automatic continuity of information costs

**Previous solution for bounded experiments** · [Davide Bordoli and Ryota Iijima · Remark 1 and Appendix B.3.3](https://arxiv.org/html/2509.00229v1#A3.SS3.SSS3) · 29 August 2025

Bordoli and Iijima proved the characterization for any finite number of states when likelihood ratios are bounded. The extension here allows unbounded ratios and derives convergence of costs under truncation from the axioms themselves.

An experiment gives a decision maker a signal whose distribution depends on an unknown state. What restrictions should the cost of acquiring that signal satisfy? Pomatto, Strack and Tamuz conjectured in *The Cost of Information* that three economic axioms already imply continuity of information costs. The result here resolves the question through a stronger characterization of cost, extending the bounded-experiment case to experiments with unbounded likelihood ratios.

## The setting and the result

Let $I$ be a finite nonempty state set, and let $\mu_i^X$ be the signal distribution of experiment $X$ in state $i$. The distributions are mutually absolutely continuous, with finite absolute mixed log-likelihood moments of every order. Signal spaces may be arbitrary measurable spaces.

Suppose costs are finite and nonnegative. The three axioms are

- **Blackwell monotonicity.** An experiment that supports weakly better decisions in every decision problem costs weakly more.
- **Independent additivity.** Two conditionally independent experiments cost the sum of their individual costs.
- **Linear dilution.** Revealing an experiment with probability $a$, independently of the state, costs $a$ times its ordinary cost.

The theorem shows that there exist fixed nonnegative weights $\beta_{ik}$ such that, for every experiment,

$$
C(X)=\sum_{i\ne k}\beta_{ik}D_{\mathrm{KL}}(\mu_i^X\Vert\mu_k^X).
$$

The directed Kullback–Leibler divergence is the expected log-likelihood ratio in state $i$. Consequently, when $d_N$ adds the largest statewise total variation distance between full log-likelihood matrix laws to the largest difference of raw mixed moments with exponents at most $N$ in each coordinate, those first moments are already sufficient. With $B=\sum_{i\ne k}\beta_{ik}$,

$$
|C(X)-C(Y)|\le B\,d_N(X,Y),\qquad N\ge1.
$$

Thus $N=1$ gives a global continuity guarantee over the entire domain.

## How the proof works

First, separately diluting and independently acquiring two experiments at small probabilities reproduces an observed mixture to first order. Blackwell comparisons bound the cost of acquiring both, an event of quadratic probability. Dividing by the common small probability establishes exact mixture affinity. A decision problem's optimized payoff is a convex, positively homogeneous function of a signal's vector of densities. Mixture affinity then supports an order-preserving price on differences of decision values. By completing likelihood columns to balanced experiments, the proof constructs a convex, homogeneous column cost $f$.

Independent products multiply likelihood columns coordinatewise. Additivity implies a functional equation for $f$, from which associativity produces logarithmic charges. Convexity supplies their regularity and enforces the nonnegative KL weights. This gives the representation on finite experiments.

The full-domain extension addresses the main obstacle. Compact positive likelihood boxes admit finite approximations that bound decision-value gaps simultaneously for every decision problem. These bounds transfer through the price order, extending the formula to bounded presentations. For arbitrary experiments, a single auxiliary experiment $W$ weights signals by a small multiple of the squared reference log-likelihood magnitude and pools the remaining mass. Truncations $A_n$ retain half of each state's signal measure on the region where that weight is at most $n$ and pool the remainder. They satisfy

$$
0\le\tfrac12 C(X)-C(A_n)\le C(W)/n.
$$

Every $A_n$ has bounded likelihood ratios, and its directed divergences converge to half the original divergences. The auxiliary experiment's finite cost forces the corresponding cost convergence. This completes the representation without a continuity axiom and explains why the full moment domain is essential to the argument.

## Which distance does the proof use?

The [2018 draft](https://arxiv.org/pdf/1812.04211v1#page=25) poses the conjecture. [Section 2 of the later paper](https://arxiv.org/pdf/1812.04211v4#page=8) puts an absolute value **inside** each moment integral. The benchmark takes the signed moment before comparing experiments. The distinction matters because opposite signs can cancel.

[Solution.lean](https://github.com/synth-laboratories/econ/blob/main/solutions/FE1/v1/lean/Solution.lean) proves the common weighted KL representation and the signed-moment theorem. A separate [Paper.lean](https://github.com/synth-laboratories/econ/blob/main/solutions/FE1/v1/lean/Paper.lean) imports that result and proves the absolute-moment theorem, `FE001.paper_resolution`. Both use order one.

To see why the paper's metric suffices, write $L=\log(d\mu_i/d\mu_k)$ and change the sampling state in the negative part.

$$
D(\mu_i\Vert\mu_k)
= \mathbb{E}_i |L| - 2\mathbb{E}_k[e^L\max(-L,0)].
$$

The first term is an absolute first moment. The second expectation involves a function between zero and $1/e$. Its change is bounded by $1/e$ times the total variation distance between the log-vector laws in state $k$. Integrating the probabilities of the function's upper level sets gives this bound. The formal proof uses the looser upper bound one. Each directed divergence therefore changes by at most three times the paper's distance. Summing with the fixed nonnegative weights gives a global Lipschitz bound.
