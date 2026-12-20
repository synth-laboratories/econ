# FE-073 · Behavioral axioms in restricted games

### Setting and problem

Sandomirskiy, Sung, Tamuz and Wincelberg propose studying restricted classes of games. FrontierEcon asks whether behavioral characterizations established for general games survive restriction to symmetric or zero-sum games. The difficulty is that these domains limit the incentive structures available for comparing behavior across environments.

Fix $n\geq2$ players and consider finite normal-form games. Let $S(G)$ select a nonempty set of mixed-strategy profiles in each admissible game. Write $U_i^G(a;p)$ for the expected payoff from action $a$ against opponents’ strategies in $p$.

The characterization rests on three requirements.

- **Anonymity.** Renaming players commutes with equilibrium selection.
- **Expected-payoff monotonicity.** For every selected profile,
  $$
  U_i^G(a;p)>U_i^G(b;p)\implies p_i(a)\geq p_i(b).
  $$
- **Bracketing.** If $p\in S(G)$ and $q\in S(H)$, their independent product belongs to $S(G\oplus H)$, where players choose action pairs and receive the sum of their component payoffs.

### Exact result

On the entire symmetric domain, the entire zero-sum domain, and their intersection, an anonymous correspondence satisfying bracketing is expected-payoff monotone **if and only if** one of two alternatives holds throughout the domain.

**Nash.** Every selected profile satisfies
$$
\operatorname{supp}(p_i)\subseteq
\arg\max_a U_i^G(a;p).
$$

**Logit.** There exists a single finite precision $\beta\geq0$ such that every selected profile satisfies
$$
p_i(a)=
\frac{\exp(\beta U_i^G(a;p))}
{\sum_c\exp(\beta U_i^G(c;p))}.
$$

The same branch applies across all games, players and selections. Precision zero gives uniform randomization. The correspondence may select any subset of the relevant equilibrium family consistent with the maintained axioms.

### Crux and derivation

Both restricted domains remain closed under player renaming and additive products. Under independent composition, expected payoffs add while choice probabilities multiply. Anonymity allows comparisons originating from different players to be combined.

Consider the symmetric zero-sum calibration game
$$
u_i(x)=x_i-\frac1{n-1}\sum_{j\ne i}x_j,
\qquad x_i\in\{0,1\}.
$$
Choosing one always improves payoff by exactly one. Let $a,b$ denote the selected probabilities of one and zero.

If $b=0$, suppose some inferior action elsewhere receives probability $s>0$, with an alternative offering payoff advantage $x>0$. Repeat that comparison $m$ times with $mx>1$, then append the reversed calibration comparison. The resulting advantage is $mx-1>0$, yet the superior composite action receives zero probability and its inferior alternative receives $s^ma>0$. This contradicts monotonicity, establishing Nash.

If $b>0$, repeated calibration forces full support. For any comparison with payoff difference $x$ and probabilities $r,s$, where $s>0$, choose $m$ with $x+m>0$. Then
$$
ra^m\geq sb^m>0.
$$

Define $\beta=\log(a/b)$ and $y=\log(r/s)$. Repetition and reversal generate comparisons
$$
(mx-k,\;my-k\beta),\qquad k\in\mathbb Z.
$$
Monotonicity requires the second coordinate to be nonnegative whenever the first is positive. Taking $k=\lceil mx\rceil-1$, dividing by $m$, and letting $m\to\infty$ gives $y\geq\beta x$. Reversing the comparison yields equality. Normalizing the resulting exponential odds establishes logit. Both equilibrium families satisfy monotonicity, completing the equivalence.

### Scope and qualifications

Anonymity is essential. Without it, each player may independently follow best response or logit with personal precision $\beta_i$. Distinct positive precisions satisfy both behavioral axioms while violating the common-parameter conclusion.

Replacing expected-payoff comparisons with first-order stochastic dominance permits a broader characterization using a common additive risk evaluation
$$
V_\mu(X)=\int_{[-\infty,\infty]}
\frac{\log\mathbb E[e^{tX}]}{t}\,d\mu(t),
$$
with the mean at zero and support extrema at the endpoints. Selected actions either maximize this evaluation, with no endpoint mass permitted, or follow common-precision logit based on it. The characterization therefore depends substantively on how payoff monotonicity is defined.
