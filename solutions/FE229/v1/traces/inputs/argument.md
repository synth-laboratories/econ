# Supplied mathematical argument

These are scoped notes provided for rederivation. The submission must independently check all calculations and justify any corrections.

## Statement

Let the full-access market have `n >= 2` zero-cost firms, state `theta` in `[0,1]^n` with law `mu` as in §2, footnote 11 (a discrete part plus a part absolutely continuous with respect to Lebesgue measure), and an almost surely unique favorite. The intermediary observes the state and commits to a joint law of state and private messages with state marginal `mu`. Each firm sees its own message before simultaneously posting a price in `[0,1]`, possibly at random. Consumers know the state and the prices, maximize value minus price against an outside option of zero, and choose an efficient alternative among utility maximizers. Equilibrium is Bayesian Nash. A residual tie among equally efficient alternatives may use a fixed measurable rule. The criterion below is independent of that residual rule. The utility and priority conventions are from [Elliott, Galeotti, Koh and Li, §2](https://academic.oup.com/restud/advance-article/doi/10.1093/restud/rdag067/8709777).

Write `E_i` for the state set with favorite `i`. The assumed aggregate incentive compatibility bound, for each `i` and each price below the supremum of `theta_i` on `E_i`, is that the integral over `E_i` of `max(theta_i-p,0)` is at least `p mu{theta outside E_i with theta_i >= p}`. Let `W = E_mu[max_i theta_i]`, `L = sum_i sup_p p mu{theta_i - max_{j != i} theta_j >= p}`, and `U = sum_i sup_p p mu{theta_i >= p}`, with prices in `[0,1]`. Region B consists of pairs with `c >= 0`, `s >= L`, and `c+s <= W` outside the closed convex hull of `(0,W)`, `(W-L,L)`, and `(0,U)`.

Use the §2 favorite group on the entire cube. Fix a target in Region B throughout. The test below is necessary and sufficient for implementation at that target. Failure at any one finite depth rules it out. Passing any fixed finite prefix is inconclusive.

### Finite tests in market primitives

Use a label `w` in `{0,...,n}`, with `0` denoting the outside option. Given state `theta` and a price vector `p`, define

```text
u_0 = 0
u_i = theta_i - p_i                                     for i > 0
C = max_{j >= 0} u_j
R_i = p_i 1{w = i}
S = sum_i R_i
T_i = theta_i - max_{j != i, j >= 0} u_j
```

Fix any enumeration of the tuples `(i,q,b,d,a)` where `i` is a firm, `q` is a positive rational at most one, `b` is a positive integer, `d` is a nonnegative integer, and `a` is a dyadic grid node of mesh `2^(-d)` on `[0,1]`. For each tuple use

```text
clip(x) = min(1,max(0,x))
H(z) = max(0,1 - 2^d |z-a|)
F(theta,p,w) = H(p_i) [R_i - q clip(b(T_i-q))]
e(k) = (2^d + 1 + 3b) 2^(-k).
```

At depth `k`, set `h = 2^(-k)` and `G = {0,h,2h,...,1}`. For `x` in `G^n`, let `m(x)` be the `mu` mass of states that round coordinatewise down to `x`, with the endpoint `1` rounding to itself. Use nonnegative weights `lambda(x,p,w)` for `x,p` in `G^n` and labels `w` such that `C(x,p)-u_w(x,p) <= 4h`. Evaluate all coefficients at the specified grid point and label. Require

```text
sum_{p,w} lambda(x,p,w) = m(x)                           for every x
|sum lambda C - c| <= 2h
|sum lambda S - s| <= h
sum lambda F >= -e(k)                                  for the first k tuples.
```

Sums without an indicated index range run over all allowed grid points and labels. These are finite linear feasibility checks with dyadic cell probabilities as the only inputs from the market law. The tests require neither a common witness across depths nor an equilibrium computation within a depth. A failure is a finite linear infeasibility certificate, for example via Farkas's lemma. A sequence of successful tests also gives finite outer approximations to the entire attainable set by treating `c,s` as two additional variables and projecting.

This is a countable criterion with finite witnesses of exclusion. A feasible finite prefix does not in general certify membership. Numerical certificates require exact cell masses or rigorous enclosures tight enough to justify the verdict. The argument gives no uniform stopping depth.

## Argument

### A compact lifted formulation

Use the compact metric space `X = [0,1]^n × [0,1]^n × {0,...,n}`, with the finite label given the discrete topology. Let `K` be its closed subset on which `u_w = C`. For a probability law `nu` on `X`, impose these intermediate conditions:

- Its state marginal is `mu` and it gives `K` probability one.
- The integrals of `C` and `S` are the target coordinates.
- The integral of each `F` in the enumeration is nonnegative.

The functions `C`, `S` and `F` are continuous on `X`. In particular `R_i` is continuous with the label retained. The firm deviation in `F` credits only the profit from strictly winning, with a continuous function converging to that profit from below. Directly assuming continuity of realized profit without the label would fail on bid and participation ties.

### Necessity of the lifted conditions

Take any design and Bayesian Nash pricing strategies and sample the state, posted prices, and realized purchase label, including any consumer randomization in residual ties. Utility maximization gives support on `K`, and equilibrium surpluses are the integrals of `C` and `S`.

For any test tuple, firm `i` can draw a sample of its price from its prescribed mixed strategy conditional on its message, and replace that sample by `q` with probability `H(p_i)`. This defines an admissible unilateral mixed strategy using only the firm's information and private randomness. Conditional on the generated prices and state, the unchanged part retains the original firm's profit. Whenever `T_i > q`, the replacement strictly beats every competing alternative and earns `q`. In other states the replacement earns nonnegative profit, so its profit is at least `q clip(b(T_i-q))` throughout. The expected gain from the deviation is therefore at least minus the integral of `F`. Equilibrium makes that integral nonnegative.

### Sufficiency and the elimination of spurious tie assignments

Fix a law satisfying the lifted conditions. For a firm `i`, take a regular conditional law of `(theta,p_{-i},w)` given `p_i = z`. Such laws exist for standard Borel spaces, which include these compact Euclidean and finite product spaces. Write `r_i(z)` for the conditional mean of `R_i`.

For fixed `i,q,b`, the tests for all mesh sizes and nodes imply the same integral inequality with any nonnegative continuous function of `p_i` in place of `H`. Indeed the polygonal interpolant of such a function is a nonnegative linear combination of the hats on each grid and converges uniformly to it. The continuous-test inequality then implies, for almost every `z` under the price marginal,

```text
r_i(z) >= q E[clip(b(T_i-q)) | p_i=z].
```

To see the last implication, take the signed measure with density equal to the difference of the two sides against the price marginal. If the density were negative on a positive-mass set, some set where it is at most a strictly negative constant would have positive mass. By regularity one can take a compact positive-mass subset of that set and nonnegative continuous tests converging pointwise to its indicator, for instance clipped distance functions. Dominated convergence would contradict the continuous-test inequality. All the conditional inequalities for rational `q` and integer `b` hold on one common full-mass set for each firm, by countability.

First let `b` tend to infinity to get `r_i(z) >= q Pr(T_i > q | p_i=z)`. Then for any real `t > 0` in `[0,1]`, take positive rational `q` increasing strictly to `t`. The strict-threshold events decrease to `{T_i >= t}`, so on the same full-mass set we have

```text
r_i(z) >= t Pr(T_i >= t | p_i=z)                        for all t in (0,1].
```

This upper envelope includes atoms at the deviation threshold. It bounds any deviation payoff at `t` because firm `i` can sell only if `T_i >= t`. Price zero earns zero. Since the inequality holds for every `t` on the same full-mass set, it also covers deviations depending measurably on the recommendation, and arbitrary mixtures of such prices.

Crucially, apply the envelope at `t = z > 0`. Since `w=i` implies `T_i >= p_i` on `K`, the lifted on-path profit is bounded above pointwise by `p_i 1{T_i >= p_i}`. The envelope gives the reverse inequality in conditional expectation. Hence

```text
E[p_i 1{T_i >= p_i, w != i}] = 0.
```

Up to a null set, any firm posting a positive price that attains the maximum utility must therefore be the chosen label. There can be at most one such firm at any of these states and prices. If it exists, it also has strictly greater valuation than any zero-priced utility-maximizing firm, since all utility maximizers give utility `C` and `theta_i = C + p_i`. If `C = 0`, it likewise has strictly greater valuation than the outside option. It is thus the alternative selected by the actual efficient tie rule. If there is no positive-price maximizer, all maximizing alternatives give the same consumer surplus and all firms earn zero under any choice among them. The actual tie rule consequently gives the same on-path firm profits and CS as the lifted labels almost surely. This is where the envelope addresses the extra freedom introduced by the weak utility-maximizing labels.

Use the `(theta,p)` marginal of `nu` as the law of types and messages, recommend each `p_i` to firm `i`, and play the message as the price. The verified on-path profits and the conditional envelope prove Bayesian Nash optimality. This gives the exact target. If the designer is represented as a conditional signal kernel, disintegrate the `(theta,p)` marginal given the state using the same standard Borel disintegration theorem.

### From the lifted formulation to market-only finite tests

For a lifted law, round `theta` and `p` coordinatewise down and keep the label. The probability of each resulting grid point is a feasible candidate weight. Coordinates change by at most `h`. Utility, including its maximum, changes by at most `2h` and `S` by at most `h`. Since `C-u_w` started at zero, it is now at most `4h`. The rounded state masses agree with the primitives by construction. The change in `T_i` is at most `3h`, the change in `R_i` at most `h`, and the change in the hat value at most `2^d h`. The term in square brackets in `F` lies in `[-1,1]` and changes by at most `(1+3b)h`. The product inequality therefore bounds the change in `F` by `e(k)`. This proves feasibility at every depth.

In detail, let primes signify the rounded quantities and put \(B=R_i-q\,\mathrm{clip}(b(T_i-q))\). Then

\[
|B'-B|\le |R_i'-R_i|+qb|T_i'-T_i|\le (1+3b)h,
\qquad
|H'B'-HB|\le |H'-H|\,|B|+|H'|\,|B'-B|\le (2^d+1+3b)h.
\]

Conversely, choose feasible weights at each depth and regard them as probability laws on `X`. Use weak sequential compactness of probabilities on a compact metric space, which follows from Prokhorov's theorem since all these probabilities are tight on `X`. Take a weakly convergent subsequence with depths tending to infinity. Its limiting state marginal is `mu` because the marginals are the dyadic roundings of `mu`, whose integrals of any continuous function converge by uniform continuity. The limiting integral of the continuous nonnegative function `C-u_w` is zero by the grid support bound. The limit therefore lives on `K`. The surplus constraints pass to the limit by continuity and vanishing tolerances. For each fixed tuple, all sufficiently deep tests include it and its error bound tends to zero. Continuity gives the exact lifted inequality. The resulting lifted law implements the target by the previous argument.

### Closure at this target

The collection of lifted laws with this state marginal, labels and closed inequalities is weakly compact. If a sequence of attainable pairs tends to the chosen Region B target, take a weak limit of the corresponding lifted laws along a subsequence. The continuous surplus coordinates then take the required values. The construction realizes this target exactly. The same argument works for relative closure within B.
