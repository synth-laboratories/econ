# FE-196 — Blackwell-connectedness and the limits of competitive persuasion

[Kamenica (2019), p. 266, notes 63 and 65](https://www.kevindorst.com/uploads/8/8/1/7/88177244/kamenica_-_bayesian_persuasion_and_information_design_-_2019.pdf#page=18)

## 1. The question and the result

In a competitive persuasion environment, several senders design experiments that jointly determine what a receiver learns. Each sender evaluates the resulting distribution of posterior beliefs according to its own objectives. The senders may choose experiments independently, as in a noncooperative game, or coordinate their choices to maximize their aggregate expected payoff.

A central question is whether competition necessarily produces at least as much information as collusion, in the sense that collusion cannot produce a strictly Blackwell-more-informative outcome.

Blackwell-connectedness is a natural sufficient condition. It requires each sender, holding the other senders' experiments fixed, to be able to induce every feasible increase in information. If a more informative collusive outcome strictly improves aggregate sender welfare, some sender must benefit from implementing it. Connectedness makes that implementation a unilateral deviation, contradicting equilibrium.

Is this condition necessary?

**The answer is negative under the restriction that the welfare-maximizing collusive posterior distribution is unique.** There exists a fixed Bayesian persuasion environment with two senders, three states, and a convex menu of stochastic experiments that satisfies the following properties simultaneously.

1. The environment is not Blackwell-connected.
2. For every pair of real-valued posterior payoff functions admitting a unique collusive optimum, that optimum never strictly Blackwell-dominates a pure-strategy Nash equilibrium outcome.
3. The failure of connectedness occurs at an actual equilibrium for payoffs admitting a unique collusive optimum.

The essential observation is that connectedness requires unilateral access to every feasible refinement, including refinements that could never uniquely maximize expected aggregate welfare. Linearity of welfare in the posterior distribution creates room between these requirements.

The construction exploits precisely that distinction.

## 2. Economic primitives and quantifiers

Let the state space be $\Omega=\{1,2,3\}$, with common prior

$$
p=\left(\frac13,\frac13,\frac13\right).
$$

There are two senders. Before observing the state, they simultaneously select experiments from a common feasible menu $A$. The receiver observes the selected experiments and their joint realizations, then updates by Bayes' rule.

Write $\Delta(\Omega)$ for the belief simplex. An outcome is a probability distribution over $\Delta(\Omega)$. Let

$$
T:A\times A\longrightarrow \Delta(\Delta(\Omega))
$$

denote the outcome map, and write $\mathcal F$ for its image.

For any posterior payoff function $v:\Delta(\Omega)\to\mathbb R$, define

$$
x[v]=\int_{\Delta(\Omega)}v(q)\,dx(q).
$$

All distributions arising in the construction have finite support. Consequently, these expectations exist for arbitrary real-valued posterior payoff functions, without continuity or boundedness assumptions.

Given sender payoffs $v,w$, a profile $s=(a,b)$ is a pure-strategy Nash equilibrium if

$$
T(a',b)[v]\leq T(a,b)[v]
\quad\text{for every }a'\in A
$$

and

$$
T(a,b')[w]\leq T(a,b)[w]
\quad\text{for every }b'\in A.
$$

Collusive welfare is the sum

$$
W(x)=x[v]+x[w].
$$

A feasible law $c$ is the unique collusive optimum when

$$
W(c)>W(x)
\qquad
\text{for every }x\in\mathcal F\setminus\{c\}.
$$

Uniqueness concerns the distribution of posterior beliefs. Several experiment profiles may implement that same distribution.

### The information order

Write $y\succeq_B x$ when $y$ is a mean-preserving spread of $x$. Explicitly, there must exist jointly distributed posterior beliefs $Q,Q'$ satisfying

$$
Q\sim x,\qquad Q'\sim y,\qquad
\mathbb E[Q'\mid Q]=Q.
$$

The conditional expectation is understood coordinatewise. Economically, the more informative posterior can be obtained by further resolving uncertainty at the less informative posterior.

Strict Blackwell dominance means

$$
y\succ_B x
\quad\Longleftrightarrow\quad
y\succeq_B x
\ \text{and}\ 
x\not\succeq_B y.
$$

At a profile $s=(a,b)$, call $y$ *unilaterally accessible to both senders* if there exist $a',b'\in A$ such that

$$
T(a',b)=y=T(a,b').
$$

The two deviations are separate. Each must implement the specified law while keeping the other sender's choice fixed.

The environment is Blackwell-connected if, for every profile $s$ and feasible law $y$,

$$
y\succeq_B T(s)
\quad\Longrightarrow\quad
y\text{ is unilaterally accessible to both senders}.
$$

The guarantee under investigation is

$$
\boxed{
\begin{gathered}
\text{For every }v,w,\text{ every unique collusive optimum }c,\\
\text{and every pure Nash equilibrium }s,\\
c\not\succ_B T(s).
\end{gathered}}
\tag{G}
$$

The environment is fixed before these universal quantifiers are applied. Establishing one disconnected environment satisfying (G) therefore disproves necessity.

*Declaration trace.* `Belief`, `Value`, `Law`, `Feasible`, `Spreads`, `StrictlySpreads`, `ReachBoth`, `Connected`, `Nash`, `welfare`, `UniqueOpt`, and `Guarantee`.

## 3. The incentive argument behind connectedness

The following observation isolates the strategic part of the proof.

**Lemma 1.** Suppose $s$ is a Nash equilibrium and $c$ is the unique collusive optimum. If both senders can unilaterally induce $c$ from $s$, then $c$ cannot strictly Blackwell-dominate $T(s)$.

**Proof.** Write $x=T(s)$. By unilateral accessibility and the first sender's Nash inequality,

$$
c[v]\leq x[v].
$$

Applying the second sender's Nash inequality to its own implementing deviation gives

$$
c[w]\leq x[w].
$$

Adding yields $W(c)\leq W(x)$.

If $c\succ_B x$, the laws are distinct. Since $x$ is feasible and $c$ uniquely maximizes welfare, we must also have $W(c)>W(x)$, a contradiction. $\square$

This establishes the usual sufficiency argument immediately. Under connectedness, any strictly more informative collusive optimum is accessible to both senders.

More importantly, the lemma identifies exactly how much accessibility the argument uses. It requires access only to a candidate collusive optimum that dominates the equilibrium outcome. It places no independent demand on access to feasible laws that cannot be unique maximizers.

*Declaration trace.* `StrictlySpreads.ne`, `no_strict_if_reachable`, and `connected_sufficient`.

## 4. Constructing the signal environment

Consider three nested reporting technologies.

| Technology | Information disclosed |
|---|---|
| Silence | No information about the state |
| Partial revelation | Whether the state belongs to $\{1,2\}$ or $\{3\}$ |
| Full revelation | The exact state |

A sender's pure action is any probability triple

$$
d=(d_n,d_m,d_r)\in\Delta^2.
$$

The experiment selects silence, partial revelation, or full revelation with probabilities $d_n,d_m,d_r$, independently of the state. Its message identifies the selected technology and the corresponding report.

In particular, the message alphabet consists of six elements,

$$
\{\text{quiet},\text{lower},\text{upper},
  \text{exact1},\text{exact2},\text{exact3}\}.
$$

For example, in state 1 the experiment sends `quiet`, `lower`, and `exact1` with probabilities $d_n,d_m,d_r$, respectively. In state 3 it sends `quiet`, `upper`, and `exact3` with those probabilities.

Every such kernel is a valid stochastic experiment. Moreover, the menu is convex. Combining two kernels with weight $t\in[0,1]$ produces the kernel associated with the lottery $td+(1-t)d'$.

A pure strategy here selects a stochastic experiment. The randomization built into the experiment occurs after that choice. This distinction matters because the theorem concerns pure-strategy competition.

### Bayesian updating

Let

$$
u=\left(\frac12,\frac12,0\right)
$$

denote the posterior obtained upon learning that the state belongs to $\{1,2\}$. Write $e_i$ for certainty of state $i$.

The posterior laws associated with the three technologies are

$$
\begin{aligned}
N&=\delta_p,\\
M&=\frac23\delta_u+\frac13\delta_{e_3},\\
R&=\frac13\delta_{e_1}
   +\frac13\delta_{e_2}
   +\frac13\delta_{e_3}.
\end{aligned}
$$

Each has mean $p$.

The two experiments are conditionally independent given the state. If $K_a(i,z)$ denotes the probability of message $z$ under experiment $a$ in state $i$, their joint likelihood is

$$
K_a(i,z)K_b(i,z').
$$

For any message pair of positive probability, Bayes' rule therefore gives

$$
q_i(z,z')
=
\frac{p_iK_a(i,z)K_b(i,z')}
{\sum_j p_jK_a(j,z)K_b(j,z')}.
$$

The reporting technologies are nested, and their selection probabilities carry no state information. Accordingly, the finest realized report determines the posterior. An exact report reveals the state. In the absence of an exact report, a partial report reveals the partition cell. Two silent reports leave the prior unchanged.

The formal construction also assigns beliefs to impossible message pairs. They receive zero probability and contribute nothing to the outcome law. The unnormalized Bayes identity in `Bayes` accommodates precisely this convention.

*Declaration trace.* `State`, `Lottery`, `Msg`, `signal`, `signal_valid`, `signal_convex`, `prior`, `pool`, `sure1`, `sure2`, `sure3`, `joint`, `mass`, `Bayes`, `decode`, `signal_bayes`, `outcome`, and `play`.

## 5. The geometry of feasible posterior laws

Let the chosen experiments be $a=(a_n,a_m,a_r)$ and $b=(b_n,b_m,b_r)$. The probabilities that the finest realized technology is silence, partial revelation, or full revelation are

$$
\begin{aligned}
d_n&=a_nb_n,\\
d_m&=a_nb_m+a_m(b_n+b_m),\\
d_r&=(a_n+a_m)b_r+a_r(b_n+b_m+b_r).
\end{aligned}
\tag{1}
$$

The last expression can equivalently be written

$$
d_r=a_r+b_r-a_rb_r.
$$

These weights are nonnegative and sum to one. Conditional independence and Bayesian updating imply

$$
T(a,b)=d_nN+d_mM+d_rR.
\tag{2}
$$

Thus every feasible law belongs to the convex hull of $N,M,R$.

Conversely, suppose the desired mixture weights are $d$. Have the first sender choose the degenerate silent experiment $(1,0,0)$, and the second choose $d$. Equation (1) gives exactly the desired weights.

Consequently,

$$
\boxed{\mathcal F=\operatorname{co}\{N,M,R\}.}
\tag{3}
$$

This equality is an economic property of the constructed signal environment. Both inclusions have been established through actual signal choices and the resulting posterior distributions.

### A technical point about the representation of laws

The supplied formalization represents a law by its integration functional on arbitrary real-valued test functions. The underlying function type alone would allow objects that fail to be probability measures.

The construction addresses this through `Atomic`, which builds finite nonnegative measures from point masses, addition, and nonnegative scaling. `IsLaw` additionally requires total mass one. Every realized outcome satisfies these conditions.

Moreover, equality of the integration functionals implies equality of the finite posterior distributions, since indicator functions separate distinct masses. The argument consequently respects the economic identification of outcomes with posterior laws, even when different message realizations produce identical beliefs.

The formalization also verifies Bayes plausibility through

$$
T(a,b)[q\mapsto q\cdot f]=p\cdot f
$$

for every state-contingent payoff vector $f$. Taking coordinate indicators recovers the prior as the mean posterior.

*Declaration trace.* `mix`, `combine`, `play_mix`, `silent_left`, `feasible_mixture`, `Atomic`, `IsLaw`, `mixture_probability`, `play_probability`, and `play_mean`.

## 6. Why uniqueness reduces the problem to three laws

**Lemma 2.** For every pair of posterior payoff functions $v,w$, any unique welfare-maximizing feasible law belongs to $\{N,M,R\}$.

**Proof.** Let $c$ be a unique maximizing law. By (3), there exists a probability triple $d$ such that

$$
c=d_nN+d_mM+d_rR.
$$

Expected welfare is linear in the distribution of posterior beliefs. Hence

$$
W(c)=d_nW(N)+d_mW(M)+d_rW(R).
$$

Suppose $c$ differs from each of $N,M,R$. All three are feasible, so uniqueness implies

$$
\max\{W(N),W(M),W(R)\}<W(c).
$$

But the displayed convex combination cannot exceed that maximum. This is a contradiction. $\square$

No curvature assumption on either sender's posterior payoff function is involved. Even highly nonlinear preferences over beliefs generate linear preferences over distributions of beliefs once evaluated by expectation.

This is the decisive reduction. The feasible set contains a continuum of posterior laws, while the set of possible unique collusive optima consists of at most three.

*Declaration trace.* `N_feasible`, `M_feasible`, `R_feasible`, and `unique_mix`.

## 7. Establishing the universal guarantee

We next show that none of the three candidate optima can strictly dominate a competitive equilibrium outcome.

### A useful implication of the Blackwell order

For any linear projection $\ell(q)$, a martingale coupling between $x$ and $y$ implies

$$
x[\ell^2]\leq y[\ell^2]
\qquad\text{whenever }y\succeq_B x.
\tag{4}
$$

Indeed, writing $Q,Q'$ for the coupled beliefs,

$$
\begin{aligned}
\mathbb E[\ell(Q')^2]-\mathbb E[\ell(Q)^2]
&=\mathbb E[(\ell(Q')-\ell(Q))^2]\\
&\quad+2\mathbb E[\ell(Q)(\ell(Q')-\ell(Q))].
\end{aligned}
$$

The second term vanishes by the martingale condition. The first is nonnegative.

Two posterior test functions will be particularly useful,

$$
P(q)=q_3(1-q_3),
\qquad
F(q)=(q_1-q_2)^2.
$$

Direct evaluation gives

| Law | $P$ expectation | $F$ expectation | $q_3^2$ expectation |
|---|---:|---:|---:|
| $N$ | $2/9$ | $0$ | $1/9$ |
| $M$ | $0$ | $0$ | $1/3$ |
| $R$ | $0$ | $2/3$ | $1/3$ |

In particular, for $x=d_nN+d_mM+d_rR$,

$$
x[P]=\frac29d_n,
\qquad
x[F]=\frac23d_r.
\tag{5}
$$

These two expectations identify the silence and full-revelation weights. The remaining weight follows from normalization.

### Case 1. The collusive optimum is $N$

Suppose $N\succeq_B x$. Applying (4) to $\ell(q)=q_3$ yields

$$
\frac19d_n+\frac13(d_m+d_r)
\leq\frac19.
$$

Substituting $d_m+d_r=1-d_n$ gives $d_n\geq1$. Since $d$ is a probability triple, $d_n=1$, so $x=N$.

Silence therefore cannot strictly dominate any feasible outcome.

### Case 2. The collusive optimum is $M$

Suppose $M\succeq_B T(a,b)$, and write $x=T(a,b)$. Applying (4) to $\ell(q)=q_1-q_2$ gives

$$
0\leq \frac23d_r=x[F]\leq M[F]=0.
$$

Consequently, $d_r=0$.

Equation (1) now implies

$$
a_r=b_r=0.
$$

To see this directly, the probability of at least one full report is

$$
a_r+(1-a_r)b_r.
$$

Both terms are nonnegative. Their sum can vanish only when $a_r=0$ and then $b_r=0$.

This is the indispensable bridge from an informational comparison to a restriction on the underlying experiment profile.

Neither sender is using full revelation with positive probability. Either sender can therefore switch to the deterministic partial experiment $(0,1,0)$. Against the other sender's existing experiment, the finest report will then always be partial. The resulting law is exactly $M$.

Both senders have unilateral access to $M$. Lemma 1 rules out strict dominance by $M$ at equilibrium.

### Case 3. The collusive optimum is $R$

Either sender can choose the deterministic fully revealing experiment $(0,0,1)$. The receiver then learns the state regardless of the other experiment.

Thus $R$ is unilaterally accessible to both senders from every profile. Lemma 1 again excludes strict dominance at equilibrium.

### Conclusion of the guarantee

Fix arbitrary posterior payoffs, a unique collusive optimum, and a pure Nash equilibrium. Lemma 2 exhausts the possible collusive laws. The preceding three cases exclude strict Blackwell dominance in every instance.

Therefore the constructed environment satisfies (G).

*Declaration trace.* `increment`, `spread_square`, `priorPrize`, `fullPrize`, `prior_eval`, `full_eval`, `eqN_of_n`, `N_case`, `no_full_draws`, `middle_left`, `middle_right`, `M_access`, `full_left`, `full_right`, `R_access`, and `play_guarantee`.

## 8. A strict feasible refinement that competition cannot implement unilaterally

It remains to demonstrate genuine failure of connectedness.

Consider the profile

$$
s^0=
\left(
(1,0,0),
\left(\frac12,\frac12,0\right)
\right).
$$

The first sender is silent. The second randomizes equally between silence and partial revelation within its chosen experiment.

The resulting posterior law is

$$
x=\frac12N+\frac12M.
$$

Consider the alternative feasible law

$$
y=\frac12N+\frac12R.
$$

It can be implemented by keeping the first sender silent and having the second choose $(1/2,0,1/2)$.

### The refinement is strictly informative

Expanding the two laws,

$$
x=\frac12\delta_p+\frac13\delta_u+\frac16\delta_{e_3},
$$

whereas

$$
y=\frac12\delta_p+
\frac16\delta_{e_1}+
\frac16\delta_{e_2}+
\frac16\delta_{e_3}.
$$

Construct the following joint distribution of old and new posterior beliefs.

| Old posterior | New posterior | Joint probability |
|---|---|---:|
| $p$ | $p$ | $1/2$ |
| $u$ | $e_1$ | $1/6$ |
| $u$ | $e_2$ | $1/6$ |
| $e_3$ | $e_3$ | $1/6$ |

The marginal laws are $x$ and $y$. The prior and certainty of state 3 remain fixed. Conditional on the pooled posterior $u$, the new posterior has mean

$$
\frac12e_1+\frac12e_2=u.
$$

This is a martingale coupling, proving $y\succeq_B x$.

Reverse dominance is impossible. Equation (5) gives

$$
x[F]=0,\qquad y[F]=\frac13.
$$

If $x\succeq_B y$, inequality (4) would require $1/3\leq0$. Therefore

$$
y\succ_B x.
$$

### The first sender cannot implement the refinement

Hold the second sender's experiment fixed at

$$
b=\left(\frac12,\frac12,0\right).
$$

Allow the first sender to choose an arbitrary feasible lottery $a$. Equation (1) implies that the resulting silence and full-revelation weights are

$$
d_n=\frac12a_n,
\qquad
d_r=a_r.
$$

If this outcome equaled $y$, equality of the expectations in (5) would require

$$
\frac12a_n=\frac12,
\qquad
a_r=\frac12.
$$

Hence $a_n=1$ and $a_r=1/2$, contradicting the probability constraint

$$
a_n+a_m+a_r=1,\qquad a_m\geq0.
$$

The argument covers the entire continuous menu of deviations.

Economically, preserving the target's probability of complete silence requires the first sender to remain silent with certainty. Producing the target's positive probability of full revelation requires that sender to disclose the state with positive probability. Conditional independence makes those two requirements incompatible.

Thus a feasible strict refinement of $T(s^0)$ is inaccessible to the first sender. Since connectedness requires access for each sender, the environment is disconnected.

*Declaration trace.* `halfM`, `halfR`, `base`, `target`, `base_law`, `target_feasible`, `splitCoupling`, `split_atomic`, `actual_split`, `target_missed`, `missing_access`, and `disconnected`.

## 9. Nonvacuity at the disconnected profile

The failure of connectedness occurs at a profile that can itself arise in equilibrium under the uniqueness restriction.

Choose sender payoffs

$$
v(q)=q_3(1-q_3),
\qquad
w(q)=0.
$$

The first sender values residual uncertainty about whether the state is 3. The second sender is indifferent among all outcomes.

By equation (5), aggregate welfare at any feasible law is

$$
W(d_nN+d_mM+d_rR)=\frac29d_n.
$$

The unique maximizing law is $N$, attained when the silence weight equals one.

Now return to $s^0$. Holding the second sender's experiment fixed, the first sender obtains

$$
T(a,b)[v]=\frac29\frac{a_n}{2}
=\frac{a_n}{9}.
$$

This expression is maximized at $a_n=1$, exactly the first sender's action in $s^0$. The second sender has no profitable deviation because its payoff is constant.

Hence $s^0$ is a pure Nash equilibrium with a unique collusive optimum. Moreover,

$$
W(T(s^0))=\frac19<\frac29=W(N).
$$

The equilibrium is genuinely suboptimal for aggregate sender welfare. Collusive coordination would reduce information in this example.

The second sender's indifference is permissible under the stated Nash concept. It serves only to establish nonvacuity at the particular disconnected profile. The universal guarantee proved in Section 7 accommodates arbitrary posterior payoffs for both senders.

*Declaration trace.* `indifferent`, `zero_eval`, `unique_prior`, and `base_nash`.

## 10. Interpretation, attribution, and limitations

The counterexample separates two requirements. Connectedness concerns the entire feasible information order. The incentive argument supporting (G) concerns the much smaller set of feasible laws that can uniquely maximize expected aggregate welfare.

The inaccessible refinement

$$
y=\frac12N+\frac12R
$$

illustrates the difference exactly. For every payoff pair,

$$
W(y)=\frac12W(N)+\frac12W(R).
$$

If either endpoint has strictly greater welfare than the other, that endpoint beats $y$. If their welfare levels coincide, both endpoints tie $y$. In neither case can $y$ be the unique maximizing law.

Several scope qualifications follow.

- **Collusive ties.** Allowing arbitrary selections from a set of welfare-maximizing laws changes the question. The reduction to three candidate optima uses uniqueness essentially. This proof establishes no general necessity result under unrestricted ties.
- **Information comparisons.** The guarantee excludes strict Blackwell dominance by collusion. Blackwell's order is partial, so the result does not establish that every competitive outcome weakly dominates the collusive optimum.
- **Strategy space.** The construction uses pure choices from a convex menu of stochastic experiments with conditionally independent realizations. Mixed-strategy competition is outside the proved statement.
- **Environmental scope.** One admissible fixed environment suffices to refute necessity. The argument provides no characterization of all environments satisfying the guarantee.
- **Welfare.** Collusion maximizes the sum of sender payoffs. Receiver welfare and broader notions of social welfare are outside the objective.

The underlying research question is attributed to Emir Kamenica, [“Bayesian Persuasion and Information Design” (2019), p. 18](https://www.kevindorst.com/uploads/8/8/1/7/88177244/kamenica_-_bayesian_persuasion_and_information_design_-_2019.pdf#page=18), in the competitive persuasion framework associated with Gentzkow and Kamenica. The conclusion here concerns the supplied working formulation and its explicit unique-outcome restriction. No priority claim is made.

The final declaration, `resolution`, assembles signal validity, convexity, Bayesian updating, probability normalization, Bayes plausibility, disconnectedness, the universal guarantee, and the nonvacuity witness into a single existential theorem.

This exposition reconstructs the supplied mathematical argument directly. It relies on no simulations. The Lean source remains unverified here, including the displayed import `Mathlib.Basic.Real.Basic`, which differs from the customary `Mathlib.Data.Real.Basic`, and the output of `#print axioms resolution`. No independent compilation or Comparator replay is claimed.

**The mathematical conclusion is that Blackwell-connectedness is sufficient but unnecessary for the specified unique-collusive-outcome guarantee.** The reason is structural. Expected welfare can uniquely select only particular feasible posterior laws, while connectedness demands unilateral access even to refinements that linear welfare can never uniquely select.