# FE-196 · Is Blackwell-connectedness necessary for competitive persuasion?

*Research note · Graduate microeconomics*

**Attribution.** The question is attributed to Emir Kamenica (2019), [*Bayesian Persuasion and Information Design*](https://www.kevindorst.com/uploads/8/8/1/7/88177244/kamenica_-_bayesian_persuasion_and_information_design_-_2019.pdf#page=18). This note addresses the specified pilot formulation of the question using the feasible signal environments of Gentzkow and Kamenica. It reconstructs the mathematical argument in the supplied Lean source. The appendix describes the correspondence with that source and its verification status.

## 1. The question and the result

Can a uniquely welfare-maximizing collusive outcome be strictly more informative than a pure-strategy equilibrium outcome?

One familiar sufficient condition for ruling out this possibility is **Blackwell-connectedness**. Roughly, this condition requires that whenever the senders can collectively produce a more informative outcome, each sender can produce that very outcome unilaterally.

The question is whether this condition is necessary when the comparison must hold uniformly over sender preferences.

**Theorem.** Under the stated pilot formulation, Blackwell-connectedness is sufficient but not necessary for the guarantee that a uniquely optimal collusive outcome cannot strictly Blackwell-dominate a pure-strategy equilibrium outcome. This conclusion holds even when sender payoffs range over all expected functions of posterior beliefs.

The distinction between two possible information comparisons matters. Writing $X_{\mathrm{eq}}$ and $X_{\mathrm{coll}}$ for the competitive and collusive outcomes, respectively, the guarantee studied here is
$$
\neg\bigl(X_{\mathrm{coll}}\succ_B X_{\mathrm{eq}}\bigr).
$$

The stronger assertion
$$
X_{\mathrm{eq}}\succeq_B X_{\mathrm{coll}}
$$
would also rule out Blackwell-incomparable outcomes. The pilot asks for the first comparison. Within the counterexample constructed below, the two comparisons coincide because all feasible outcomes are Blackwell-ordered.

The proof constructs a finite environment with two senders and a binary state. Each sender has three available experiments. The environment fails connectedness, yet satisfies the guarantee for every pair of admissible payoff functions and every pure-strategy equilibrium. There are also preferences for which an equilibrium and a unique collusive optimum coexist at the very profile witnessing the failure of connectedness.

The central economic observation is that connectedness imposes an exact implementation requirement, whereas equilibrium imposes payoff inequalities. In the example, an unavailable unilateral outcome is a convex combination of two available outcomes. An incentive constraint against one available deviation therefore controls the payoff from the unavailable outcome as well.

This reasoning survives unrestricted variation in posterior-dependent preferences because expected utility is linear in the distribution of posteriors.

## 2. Economic primitives and the necessity claim

The pilot permits a common finite-state prior and feasible signal choices for each sender. A counterexample to necessity requires only one admissible environment. We specialize to two senders and a binary state
$$
\omega\in\{0,1\}.
$$

Before observing the state, the senders simultaneously choose experiments $a\in A$ and $b\in B$. The signal technology specifies the joint distribution of their messages conditional on the state and the chosen profile. The receiver observes both experiment choices and both realized messages, then updates by Bayes’ rule.

Write
$$
p=\Pr(\omega=1\mid\text{observations})
$$
for the receiver’s posterior probability of state $1$.

An outcome is the ex ante probability distribution of $p$. Let
$$
X:A\times B\longrightarrow\mathcal P([0,1])
$$
denote the outcome map induced by the prior and signal technology.

For any posterior payoff function $f$, write
$$
\mu(f)=\int f(p)\,d\mu(p).
$$

The two senders have payoff functions $u$ and $v$, respectively. At profile $(a,b)$, their expected utilities are
$$
X(a,b)(u)
\quad\text{and}\quad
X(a,b)(v).
$$

The construction below has finite posterior support. Consequently, every real-valued function on that support has a well-defined expectation. No continuity, monotonicity, concavity, or convexity restriction is needed.

### Competition and collusion

A pure-strategy equilibrium is a profile $(a,b)$ satisfying
$$
X(a',b)(u)\leq X(a,b)(u)
\qquad\forall a'\in A
$$
and
$$
X(a,b')(v)\leq X(a,b)(v)
\qquad\forall b'\in B.
$$

Collusion maximizes aggregate sender welfare,
$$
W_{u,v}(\mu)=\mu(u)+\mu(v),
$$
over feasible profiles.

A collusive profile $(c,d)$ is **uniquely optimal in outcome** if it maximizes welfare and every profile attaining the same welfare induces exactly the same posterior distribution. Formally,
$$
W_{u,v}(X(a,b))\leq W_{u,v}(X(c,d))
\qquad\forall(a,b)\in A\times B,
$$
and
$$
W_{u,v}(X(a,b))=W_{u,v}(X(c,d))
\quad\Longrightarrow\quad
X(a,b)=X(c,d).
$$

Several profiles may therefore implement the unique maximizing outcome.

### Informativeness and connectedness

Write $\nu\succeq_B\mu$ if $\nu$ is a mean-preserving spread of $\mu$. Equivalently, there exists a coupling of posterior random variables $P,Q$ satisfying
$$
P\sim\mu,\qquad Q\sim\nu,\qquad
\mathbb E[Q\mid P]=P.
$$

The conditional-mean direction is important. The less informative posterior is the conditional expectation of the more informative posterior.

Strict Blackwell dominance means
$$
\nu\succ_B\mu
\quad\Longleftrightarrow\quad
\nu\succeq_B\mu
\ \text{and}\
\mu\not\succeq_B\nu.
$$

An environment is **Blackwell-connected** if, for every pair of profiles $(a,b)$ and $(c,d)$,
$$
X(c,d)\succeq_B X(a,b)
$$
implies both
$$
\exists a'\in A:\quad X(a',b)=X(c,d)
$$
and
$$
\exists b'\in B:\quad X(a,b')=X(c,d).
$$

Each sender must be able to implement the specified posterior law while holding the other sender’s experiment fixed. The ability to induce some still more informative law does not satisfy this requirement.

This is the property `Connected` in the supplied Lean source.

### The logical target

Let $G(X)$ denote the following property. For every pair of payoff functions $u,v$, every pure equilibrium $(a,b)$, and every uniquely optimal collusive outcome implemented by $(c,d)$,
$$
X(c,d)\not\succ_B X(a,b).
$$

This is `Guarantee` in Lean.

Necessity would require
$$
\forall X,\qquad
G(X)\Longrightarrow\operatorname{Connected}(X),
$$
where $X$ ranges over admissible environments.

Its negation requires a single admissible environment satisfying
$$
G(X)\land\neg\operatorname{Connected}(X).
$$

The environment may be small. The universal quantification over preferences and equilibria within that environment must nevertheless be preserved.

## 3. Why connectedness is sufficient

It is useful first to isolate a welfare inequality that underlies the sufficiency argument.

Suppose $(a,b)$ is an equilibrium and let $(c,d)$ be any feasible profile satisfying
$$
X(c,d)\succeq_B X(a,b).
$$

Connectedness supplies a unilateral deviation for each sender implementing $X(c,d)$. Applying their respective equilibrium inequalities gives
$$
X(c,d)(u)\leq X(a,b)(u)
$$
and
$$
X(c,d)(v)\leq X(a,b)(v).
$$

Adding yields
$$
\boxed{
W_{u,v}(X(c,d))\leq W_{u,v}(X(a,b)).
}
\tag{1}
$$

Call this the **welfare bound**. The property `WelfareBound` requires (1) for every preference pair, every equilibrium, and every feasible weakly more informative outcome.

Now suppose $(c,d)$ implements a uniquely optimal collusive outcome. Optimality implies the reverse welfare inequality. Hence equality holds in (1), and uniqueness of the maximizing law implies
$$
X(c,d)=X(a,b).
$$

Equal laws cannot stand in a relation of strict Blackwell dominance. This proves the guarantee.

The economic argument extends directly to any finite number of senders and any finite state space for which the relevant expected payoffs are defined. Each sender’s equilibrium inequality can be applied separately and the resulting inequalities summed. The supplied Lean development states the argument for two senders and scalar binary-state posteriors.

The logical structure is
$$
\operatorname{Connected}(X)
\quad\Longrightarrow\quad
\operatorname{WelfareBound}(X)
\quad\Longrightarrow\quad
G(X).
$$

This separation identifies the route to a counterexample. It suffices to construct a disconnected environment in which equilibrium incentives imply (1) by another argument.

## 4. A finite erasure technology

Take the fair prior
$$
\Pr(\omega=0)=\Pr(\omega=1)=\frac12.
$$

Each sender chooses one of three experiments, denoted **quiet**, **toss**, and **reveal**. Associate with each experiment a revelation probability $r_i$.

| Experiment | Revelation probability | Conditional behavior |
|---|---:|---|
| Quiet | $0$ | Always sends an erasure |
| Toss | $1/2$ | Reveals the state with probability $1/2$ |
| Reveal | $1$ | Always reveals the state |

The message alphabet is
$$
\{\varnothing,0,1\}.
$$

Conditional on state $\omega$, an experiment with revelation rate $r_i$ sends
$$
\Pr(m_i=\omega\mid\omega)=r_i,
$$
$$
\Pr(m_i=\varnothing\mid\omega)=1-r_i,
$$
and assigns probability zero to an incorrect state report.

All conditional probabilities are nonnegative and sum to one.

### Realization as a feasible signal environment

To specify the joint signal technology explicitly, introduce two independent fair coins $Z_1,Z_2$, independent of the state. On the common probability space carrying $(\omega,Z_1,Z_2)$, define sender $i$’s three feasible signals by
$$
S_i^Q=\varnothing,
$$
$$
S_i^T=
\begin{cases}
\omega,&Z_i=1,\\
\varnothing,&Z_i=0,
\end{cases}
$$
and
$$
S_i^R=\omega.
$$

The feasible signal menu of sender $i$ is
$$
\mathcal S_i=\{S_i^Q,S_i^T,S_i^R\}.
$$

For each chosen profile, the receiver observes the corresponding pair of signal realizations. The receiver does not separately observe the auxiliary coins.

This construction specifies all available signals on a common probability space and fixes their joint distribution at every profile. It realizes the experiment menus as a feasible signal environment under the pilot formulation of the Gentzkow–Kamenica framework.

In particular, the two toss signals use separate randomization. Conditional on the state, the selected messages are independent. Identical individual conditional kernels would not by themselves establish this property.

Choosing toss is a pure strategy. Its stochastic message realization is part of the chosen experiment. Each sender commits to an experiment before learning the state.

### Deriving the posterior distribution

The receiver learns the state whenever at least one message reveals it. Conditional independence implies that the probability of joint erasure is
$$
(1-r_1)(1-r_2).
$$

Thus the probability of revelation is
$$
r=1-(1-r_1)(1-r_2).
\tag{2}
$$

Joint erasure is equally likely under either state. Whenever it occurs with positive probability, Bayes’ rule therefore leaves the receiver at the prior $1/2$.

A truthful state report identifies the state perfectly. Since the prior is fair and the revelation probability is state-independent, posterior $0$ and posterior $1$ each occur with probability $r/2$.

The resulting law is
$$
\boxed{
\mu_r=(1-r)\delta_{1/2}
+\frac r2\delta_0+\frac r2\delta_1.
}
\tag{3}
$$

These are genuine probability distributions. Their masses are nonnegative and sum to one, and their posterior means satisfy Bayes plausibility:
$$
\int p\,d\mu_r(p)
=(1-r)\frac12+\frac r2
=\frac12.
$$

Observations having zero ex ante probability contribute nothing to expected payoffs, so the posterior assigned at such observations is immaterial.

The complete outcome table can be displayed using revelation probabilities alone.

| Sender 1 \ Sender 2 | Quiet | Toss | Reveal |
|---|---:|---:|---:|
| **Quiet** | $0$ | $1/2$ | $1$ |
| **Toss** | $1/2$ | $3/4$ | $1$ |
| **Reveal** | $1$ | $1$ | $1$ |

An entry $r$ represents the law $\mu_r$. In particular, two independent toss experiments reveal the state with probability
$$
1-\left(1-\frac12\right)^2=\frac34.
$$

The feasible set consists of four distinct outcomes,
$$
\mu_0,\qquad\mu_{1/2},\qquad\mu_{3/4},\qquad\mu_1.
$$

### A short proof of the guarantee

The outcome table already reveals the main economic argument.

For any posterior payoff function $f$, define
$$
\Delta_f=\frac{f(0)+f(1)}2-f(1/2).
$$

By (3),
$$
\begin{aligned}
U_f(r)
&=\mu_r(f)\\
&=(1-r)f(1/2)+\frac r2f(0)+\frac r2f(1)\\
&=f(1/2)+r\Delta_f.
\end{aligned}
\tag{4}
$$

Every sender’s expected payoff is affine in the revelation probability.

For a pair of payoff functions $u,v$, let
$$
D=\Delta_u+\Delta_v.
$$

Aggregate welfare is therefore
$$
W(r)=W(0)+rD.
$$

There are only three possibilities.

| Condition | Collusive optimum | Implication for the guarantee |
|---|---|---|
| $D<0$ | Unique law $\mu_0$ | Complete silence cannot strictly dominate any feasible equilibrium outcome. |
| $D=0$ | All four laws maximize welfare | The uniqueness hypothesis fails. |
| $D>0$ | Unique law $\mu_1$ | At least one sender has positive slope and can force full revelation, so every equilibrium has $r=1$. |

In the last case, suppose an equilibrium had $r<1$. A sender with positive slope could switch to reveal and obtain a strictly higher payoff. This contradicts equilibrium.

The guarantee follows in all three cases. The argument uses only the fact that complete silence is Blackwell-minimal, full revelation is available to either sender, and expected posterior payoffs are affine along the feasible line.

The remaining sections establish disconnectedness and prove the stronger welfare bound used in the supplied Lean development.

## 5. Blackwell comparisons along the feasible line

For $a,b\in[0,1]$, we claim that
$$
\boxed{
\mu_b\succeq_B\mu_a
\quad\Longleftrightarrow\quad
b\geq a.
}
\tag{5}
$$

Both directions matter. One provides a witness to disconnectedness. The other converts any proposed information improvement into an inequality between revelation probabilities.

### Increasing revelation produces a mean-preserving spread

Suppose $0\leq a\leq b\leq1$. Consider the following joint distribution of an old posterior $P$ and a new posterior $Q$.

| $P$ | $Q$ | Joint mass |
|---:|---:|---:|
| $0$ | $0$ | $a/2$ |
| $1$ | $1$ | $a/2$ |
| $1/2$ | $0$ | $(b-a)/2$ |
| $1/2$ | $1$ | $(b-a)/2$ |
| $1/2$ | $1/2$ | $1-b$ |

The masses are nonnegative and sum to one. The first marginal is $\mu_a$, and the second is $\mu_b$.

Existing extreme posteriors remain fixed. At the prior posterior, the additional revelation mass is split equally between the two extremes. Therefore
$$
\mathbb E[Q\mid P]=P
$$
on every positive-probability conditioning event.

This proves
$$
\mu_b\succeq_B\mu_a.
$$

### Dominance requires a weakly higher revelation probability

Consider the strictly convex quadratic function
$$
s(p)=(2p-1)^2.
$$

It equals zero at the prior and one at either extreme posterior. Hence
$$
\mu_r(s)=r.
\tag{6}
$$

Under a martingale coupling, conditional Jensen’s inequality gives
$$
\mathbb E[s(Q)\mid P]
\geq s(\mathbb E[Q\mid P])
=s(P).
$$

Taking expectations yields
$$
\mathbb E[s(Q)]\geq\mathbb E[s(P)].
$$

If $\mu_b\succeq_B\mu_a$, equation (6) therefore implies $b\geq a$.

The supplied Lean argument verifies the same inequality through the exact quadratic expansion
$$
s(q)=s(p)+4(2p-1)(q-p)+4(q-p)^2.
$$

The martingale condition makes the expected linear term vanish:
$$
\mathbb E[4(2P-1)(Q-P)]=0.
$$

Consequently,
$$
\boxed{
\mathbb E[s(Q)]-\mathbb E[s(P)]
=4\mathbb E[(Q-P)^2]\geq0.
}
\tag{7}
$$

This identity will also establish the equality case needed in the discussion of tied collusive optima.

Together, the two directions prove (5). They immediately imply
$$
\mu_b\succ_B\mu_a
\quad\Longleftrightarrow\quad
b>a.
\tag{8}
$$

The quadratic function serves as a mathematical test for information. Its use imposes no restriction on the senders’ preferences.

## 6. Failure of connectedness

Consider the profile (quiet, quiet). Its outcome is
$$
\mu_0=\delta_{1/2}.
$$

The profile (toss, toss) produces
$$
\mu_{3/4}
=\frac14\delta_{1/2}
+\frac38\delta_0+\frac38\delta_1.
$$

By (8),
$$
\mu_{3/4}\succ_B\mu_0.
$$

Holding sender 2 at quiet, however, sender 1 can induce only
$$
\mu_0,\qquad\mu_{1/2},\qquad\mu_1.
$$

None equals $\mu_{3/4}$, as can be verified by evaluating the quadratic test $s$. The same restriction applies symmetrically to sender 2.

Thus a feasible strictly more informative outcome is unavailable through either unilateral deviation. Connectedness fails.

The disproof requires only one sender’s inability to implement the target because connectedness requires both senders to be able to do so.

The important feature of the missing outcome is that
$$
\boxed{
\mu_{3/4}=\frac14\mu_0+\frac34\mu_1.
}
\tag{9}
$$

Both endpoint laws are available to a sender facing a quiet opponent. Their indicated convex combination is absent from that sender’s menu.

Consequently, the missing outcome matters for exact implementation even though its expected payoff is completely determined by the payoffs from available outcomes.

## 7. The universal welfare-bound argument

The short proof in Section 4 establishes the desired guarantee by classifying collusive optima. We now prove a stronger statement that follows the supplied Lean argument more closely.

For every pair of posterior payoff functions and every pure equilibrium, **every feasible weakly more informative outcome gives aggregate sender welfare no greater than equilibrium welfare**.

This statement imposes no uniqueness requirement.

### An implication of equilibrium

Recall from (4) that
$$
U_f(r)=f(1/2)+r\Delta_f,
$$
where
$$
\Delta_f=\frac{f(0)+f(1)}2-f(1/2).
$$

The quantity $\Delta_f$ is the sender’s expected payoff difference between full revelation and complete silence.

Every posterior payoff function induces an affine function of the revelation probability. This follows from the geometry of the posterior laws and the expectation operator. The function $f$ itself may have arbitrary shape.

Fix arbitrary sender preferences $u,v$ and any pure equilibrium $(a,b)$. Let its revelation probability be
$$
r=1-(1-r_a)(1-r_b),
$$
where $r_a,r_b$ are the individual revelation rates of the chosen experiments.

Either sender can switch unilaterally to reveal, independently of the other sender’s choice. Such a deviation induces $\mu_1$. Equilibrium therefore requires
$$
U_u(1)\leq U_u(r),
\qquad
U_v(1)\leq U_v(r).
\tag{10}
$$

Suppose first that $r<1$. Using (4), the first inequality becomes
$$
(1-r)\Delta_u\leq0.
$$

Since $1-r>0$, it follows that $\Delta_u\leq0$. Likewise,
$$
\Delta_v\leq0.
\tag{11}
$$

Now take any feasible outcome $\mu_t$ satisfying
$$
\mu_t\succeq_B\mu_r.
$$

By (5),
$$
r\leq t\leq1.
$$

Equations (4) and (11) imply
$$
U_u(t)-U_u(r)=(t-r)\Delta_u\leq0,
$$
$$
U_v(t)-U_v(r)=(t-r)\Delta_v\leq0.
$$

Adding yields
$$
\boxed{
W_{u,v}(\mu_t)\leq W_{u,v}(\mu_r).
}
\tag{12}
$$

If $r=1$, any weakly dominating feasible law must have $t=1$, so (12) holds with equality. This boundary case requires no inference about the signs of the slopes.

The welfare bound has therefore been established for every preference pair and every pure equilibrium.

### Why the missing deviation does not matter

At (quiet, quiet), equation (9) implies that, for every payoff function $f$,
$$
\mu_{3/4}(f)
=\frac14\mu_0(f)+\frac34\mu_1(f).
$$

Whenever full revelation is unprofitable relative to silence, the same must therefore hold for the unavailable three-quarter revelation outcome.

More generally, whenever $r<1$ and $r\leq t\leq1$,
$$
\mu_t
=\frac{1-t}{1-r}\mu_r
+\frac{t-r}{1-r}\mu_1.
\tag{13}
$$

Both coefficients are nonnegative and sum to one.

Taking expectations against any $f$ gives
$$
\mu_t(f)
=\frac{1-t}{1-r}\mu_r(f)
+\frac{t-r}{1-r}\mu_1(f).
$$

Thus
$$
\mu_1(f)\leq\mu_r(f)
\quad\Longrightarrow\quad
\mu_t(f)\leq\mu_r(f).
$$

This identity explains the economic mechanism behind the proof. An equilibrium payoff comparison with the accessible endpoint controls every intervening outcome along the line, including those a sender cannot implement.

The mixture representation is an identity between posterior laws. It does not require the sender to have an available randomization implementing that mixture.

### Completing the guarantee

Suppose a uniquely optimal collusive outcome $\mu_t$ strictly dominates the equilibrium outcome $\mu_r$.

The welfare bound gives
$$
W_{u,v}(\mu_t)\leq W_{u,v}(\mu_r).
$$

Collusive optimality gives the reverse inequality. Thus the equilibrium law also maximizes welfare. Uniqueness forces
$$
\mu_r=\mu_t,
$$
contradicting strict dominance.

We have established
$$
\operatorname{WelfareBound}(X)
\land
\neg\operatorname{Connected}(X),
$$
and consequently
$$
\boxed{
G(X)\land\neg\operatorname{Connected}(X).
}
$$

This refutes necessity under the pilot formulation.

## 8. Nonvacuity

To verify that the guarantee has substantive content, give both senders the payoff function
$$
u(p)=v(p)=-(2p-1)^2.
$$

By (6), each sender’s expected payoff is
$$
U_u(r)=U_v(r)=-r.
$$

At (quiet, quiet), both obtain zero. Switching to toss yields $-1/2$, and switching to reveal yields $-1$. The profile is therefore a pure equilibrium.

Aggregate welfare is
$$
W_{u,v}(\mu_r)=-2r.
$$

Its unique maximizing law is $\mu_0$.

Hence the very profile from which the strictly more informative toss–toss outcome is unavailable through unilateral deviations supports both an equilibrium and a uniquely optimal collusive outcome.

The final theorem `resolution` in the supplied Lean source asserts the existence of an environment satisfying the guarantee, failing connectedness, and admitting some payoff pair and profile for which equilibrium and unique collusive optimality coexist.

The theorem statement does not require that this profile also be the origin of a failed connectedness comparison. The explicit witnesses used in its proof establish that stronger coincidence. The proof chooses quiet–quiet for the nonvacuity witness, and the disconnectedness argument uses quiet–quiet as its starting profile.

## 9. Ambiguities and limitations

### 9.1 Uniqueness of the collusive outcome

The qualification concerning uniqueness is consequential. Suppose instead that the guarantee compares every equilibrium with every welfare-maximizing outcome, including tied maximizers.

Write $G_{\mathrm{all}}(X)$ for this strengthened requirement.

Set both payoff functions identically equal to zero. Every profile is then an equilibrium, and every feasible outcome maximizes aggregate welfare. The strengthened guarantee would therefore require the absence of any pair of feasible outcomes related by strict Blackwell dominance.

Conversely, if no such pair exists, the strengthened guarantee holds immediately.

Thus, for the Bayesian environments considered here,
$$
\boxed{
G_{\mathrm{all}}(X)
\quad\Longleftrightarrow\quad
\forall a,b,c,d,\quad
X(c,d)\not\succ_B X(a,b).
}
\tag{14}
$$

Furthermore, under the finite martingale formulation, mutual dominance implies equality of posterior laws.

Indeed, suppose
$$
\nu\succeq_B\mu
\quad\text{and}\quad
\mu\succeq_B\nu.
$$

Applying the quadratic moment inequality in both directions gives
$$
\mu(s)=\nu(s).
$$

Take a martingale coupling $P\sim\mu$, $Q\sim\nu$ witnessing the first dominance relation. Equation (7) yields
$$
4\mathbb E[(Q-P)^2]=0.
$$

Thus $Q=P$ almost surely, and the marginal laws coincide.

It follows that any environment satisfying $G_{\mathrm{all}}(X)$ is connected. Whenever one feasible outcome weakly dominates another, the absence of strict dominance implies reverse dominance. The two laws must therefore be equal. Each sender can implement the target law simply by retaining the current action.

Consequently,
$$
G_{\mathrm{all}}(X)
\quad\Longrightarrow\quad
\operatorname{Connected}(X).
$$

The erasure example fails this strengthened guarantee. Under zero payoffs, quiet–quiet is an equilibrium and toss–toss is a welfare maximizer, yet
$$
\mu_{3/4}\succ_B\mu_0.
$$

Accordingly, **the answer to the necessity question changes if every tied collusive maximizer is included in the comparison**.

Under that interpretation, connectedness is necessary. It is generally insufficient because even a connected environment may contain strictly ordered feasible outcomes.

### 9.2 Feasible experiments and randomization

The counterexample uses finite experiment menus. It relies on the absence of an experiment with revelation probability $3/4$ from the unilateral menu.

At quiet–quiet, the missing law satisfies
$$
\mu_{3/4}=\frac14\mu_0+\frac34\mu_1.
$$

This identity has two consequences.

First, expected posterior payoffs cannot make the missing outcome profitable relative to silence when full revelation is already unprofitable.

Second, a menu closed under appropriate independent mixtures of quiet and reveal would permit a sender to obtain that law directly.

For example, suppose a sender could choose an experiment that reveals the state with probability $3/4$ and otherwise sends an erasure, using randomization independent of the state and the other sender’s signal. Facing a quiet opponent, this experiment would implement $\mu_{3/4}$.

Indeed, if both senders could choose any independent erasure rate in $[0,1]$, the resulting environment would be connected. Holding an opponent’s rate $r_j<1$ fixed, a sender could implement any desired joint revelation rate $t$ weakly above the current rate by choosing
$$
r_i'=\frac{t-r_j}{1-r_j}.
$$

Since $r_j\leq t\leq1$, this choice lies in $[0,1]$. If $r_j=1$, every feasible outcome against that opponent already gives full revelation.

The counterexample therefore depends on the feasible signal restrictions permitted by the pilot. Imposing additional mixture-closure requirements changes the class of admissible environments.

The proof concerns pure choices from the stated menus. It does not establish a result for unrestricted mixed-strategy competition or for every alternative closure requirement.

### 9.3 Scope of the information comparison

The guarantee rules out strict Blackwell dominance by the collusive outcome. In general environments, this permits incomparability between competitive and collusive outcomes.

The constructed environment has a totally ordered feasible set. Consequently, within this example, the guarantee also implies that the equilibrium outcome weakly Blackwell-dominates the uniquely optimal collusive outcome.

This additional conclusion follows from the ordering of the particular feasible set. It is unnecessary for the general sufficiency argument.

### 9.4 Scope of the formalization

The supplied Lean development specializes to two senders and a binary state. It represents a posterior by a real number and a posterior law through its expectations against arbitrary real-valued tests.

The abstract type `Law` permits functionals more general than probability distributions. In the constructed witness, however, equation (3) explicitly identifies every feasible law as a genuine finite probability distribution over valid posteriors.

The source defines dominance through finite martingale couplings. This is sufficient for the witness because every coupling of its finite-support marginal distributions is supported on the finite product of those supports.

The source also specifies a prior, normalized conditional experiments, a conditionally independent joint signal technology, Bayesian updating, strategic inequalities, and the universal payoff argument.

The identification of this technology as an admissible instance of the broader Gentzkow–Kamenica feasible signal framework is an economic interpretation under the stated pilot scope. Section 4 supplies an explicit common-probability-space realization supporting that interpretation.

No simulation or numerical approximation is needed for the result.

## 10. Conclusion

Blackwell-connectedness guarantees that every feasible information improvement can be tested directly through each sender’s unilateral incentives.

The erasure construction shows that this exact implementation property can be stronger than necessary. From quiet–quiet, neither sender can unilaterally implement the outcome generated by two independent toss experiments. Yet that missing outcome is a convex combination of complete silence and full revelation, both of which are individually accessible.

More generally, the incentive constraint against full revelation bounds each sender’s payoff from every more informative feasible outcome. The resulting welfare inequality holds uniformly over unrestricted expected posterior payoffs and requires no uniqueness assumption.

Uniqueness of the collusive maximizing law then converts that welfare inequality into the required information comparison.

**Under the stated pilot formulation, Blackwell-connectedness is sufficient but not necessary.**

---

## Appendix A. Correspondence with the supplied Lean development

### A.1 Definitions and mathematical results

The following table identifies the declarations corresponding to the main parts of the argument.

| Mathematical content | Lean declarations |
|---|---|
| Posterior payoffs and laws represented by expectations | `Payoff`, `Law`, `tally` |
| Valid posterior probabilities and finite coupling atoms | `unitProb`, `Atom`, `pairMean` |
| Martingale dominance and strict dominance | `Dominates`, `StrictlyDominates`, `strict_ne` |
| Strategic definitions | `Connected`, `Equilibrium`, `welfare`, `Maximizes`, `UniqueOptimal` |
| Universal guarantee and welfare bound | `Guarantee`, `WelfareBound` |
| Sufficiency of connectedness | `connected_bound`, `bound_guarantee`, `connected_suffices` |
| Common prior, experiment menus, and Bayesian updating | `Prior`, `Menu`, `bayes`, `play` |
| Bayesian updating identities | `bayes_only_zero`, `bayes_only_one`, `bayes_equal` |
| Erasure experiments and fair prior | `Move`, `rate`, `rate_valid`, `chance`, `erasureMenu`, `fair` |
| Affine posterior payoff representation | `slope`, `line` |
| Joint revelation probabilities and outcome table | `level`, `table`, `level_valid`, `play_table` |
| Explicit posterior masses and Bayes plausibility | `erasure_formula`, `erasure_plausible` |
| Quadratic test and information monotonicity | `score`, `tangent`, `quadratic_bound`, `moment_mono`, `line_score`, `line_dominance_le` |
| Five-atom martingale coupling | `line_spread` |
| Strict improvement and failure of connectedness | `toss_strict`, `table_disconnected` |
| Unilateral access to full revelation | `level_left`, `level_right` |
| Affine payoff inequality and universal welfare bound | `line_payoff_bound`, `table_bound` |
| Counterexample to necessity | `erasure_counterexample` |
| Nonvacuity at quiet–quiet | `silencePayoff`, `quiet_example` |
| Equality in the quadratic bound and antisymmetry | `tight_quadratic`, `dominance_antisymm` |
| Alternative treatment of tied maximizers | `EveryOptimum`, `tally_zero`, `play_zero`, `every_optimum_iff`, `every_optimum_connected`, `erasure_fails_every_optimum` |
| Final existential statement | `resolution` |

The three-case argument in Section 4 and the explicit mixture calculations in Sections 7 and 9 provide additional economic explanations. The supplied source establishes the main guarantee through the welfare-bound argument.

### A.2 Representation of posterior laws and dominance

The source uses the abbreviations
```lean
abbrev Payoff := ℝ → ℝ
abbrev Law := Payoff → ℝ
```

For a genuine finite posterior distribution, the functional associated with a law evaluates the expectation of each test function. Equality of such functionals implies equality of the corresponding posterior distributions because indicator functions recover individual posterior masses.

The finite martingale condition in `Dominates` requires
$$
\mathbb E[f(P)(Q-P)]=0
\qquad\text{for every }f:\mathbb R\to\mathbb R.
$$

For finite-support marginals, choosing indicators of the possible values of $P$ recovers
$$
\mathbb E[Q\mid P]=P.
$$

The formal definition also requires nonnegative coupling masses, total mass one, valid posterior coordinates, and the specified marginal expectations.

The definition `play` uses products of the two conditional message probabilities. Thus conditional independence is built into the joint signal technology represented by this definition.

### A.3 Exact content of the final theorem

In mathematical notation, the conclusion of `resolution` is the existence of action types $A,B$, message types $M,N$, a binary prior $\pi$, and experiment menus $L,R$ such that, writing $X=\operatorname{play}(\pi,L,R)$,
$$
\begin{aligned}
&G(X)
\land \neg\operatorname{Connected}(X)\\
&\qquad{}\land
\exists u,v,a,b,\quad
\operatorname{Equilibrium}(X,u,v,a,b)
\land
\operatorname{UniqueOptimal}(X,u,v,a,b).
\end{aligned}
$$

The explicit witnesses are the three-action erasure menus, the fair binary prior, and the three-message alphabets. For the final existential conjunct, both senders receive the negative quadratic payoff and both choose quiet.

The theorem therefore supplies a nonvacuous counterexample to necessity within the represented class of Bayesian environments. The coincidence between the nonvacuity profile and the origin of the disconnectedness comparison follows from the explicit proof witnesses.

### A.4 Import correction and verification status

The supplied source begins with
```lean
import Mathlib.Basic.Real.Basic
```

The standard Mathlib module path for the basic real-number development is `Mathlib.Data.Real.Basic`. The corrected import block is
```lean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
```

The original first import should therefore be replaced when preparing the file for compilation.

The supplied source ends with
```lean
#print axioms resolution
```

This command requests the axioms on which the final theorem depends. Its presence in the source does not establish that elaboration succeeded or determine the resulting axiom list.

**Verification status.** The mathematical argument and its correspondence with the supplied declarations have been reviewed statically. A Lean execution environment was unavailable for this revision. Compilation of the corrected file and inspection of the output of `#print axioms resolution` remain outstanding. Accordingly, this manuscript presents an analytical proof and a reconstruction of the supplied formal argument, without claiming independently confirmed machine verification.