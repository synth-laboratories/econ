# Can almost surely terminating negotiation replace mediation?

*FE-188 · Private research exposition*

## 1. The economic question and the result

Consider a sender who possesses information relevant to a decision and a receiver who has the authority to make that decision. Both players would benefit from the receiver acquiring information, but they disagree systematically about how the information should be used. An impartial mediator can exploit randomization to reconcile their incentives. Can sufficiently elaborate bilateral communication reproduce the benefits of mediation?

The question is attributed to Maria Goltsman, Johannes Hörner, Gregory Pavlov and Francesco Squintani (2009), *Mediation, Arbitration and Negotiation*, Journal of Economic Theory, 144, 1397–1420, particularly the discussion in the [source paper](https://warwick.ac.uk/fac/soc/economics/staff/fsquintani/research/goltsman_horner_pavlov_squintani_jet.pdf#page=14).

This exposition reconstructs the supplied FE-188 Lean argument for the uniform-quadratic model. Its conclusion is stronger than the impossibility of exact implementation.

**Theorem.** Fix a bias $b\in(1/8,1/2)$. The minimum expected losses attainable through truthful and obedient mediation are

$$
L_R^*=\frac{b(1-b)}3,
\qquad
L_S^*=\frac{b(1-b)}3+b^2.
$$

An optimal direct recommendation rule exists. The constructed rule is truthful pointwise against every real report.

Every feasible mediated rule satisfies

$$
L_S=L_R+b^2,
\qquad
L_R\ge L_R^*,
\qquad
L_S\ge L_S^*.
$$

Consider now the unmediated conversations defined in Section 3, with independent private information, simultaneous public messages, almost-sure public termination and the formalized reached-history incentive conditions `Conversation.Incentives`.

There exists a number $\varepsilon(b)>0$ such that every such conversation satisfies

$$
L_S=L_R+b^2
$$

and

$$
\boxed{
L_R>L_R^*+\varepsilon(b),
\qquad
L_S>L_S^*+\varepsilon(b).
}
$$

The same positive constant works for all eligible conversations at the given bias, independently of their probability spaces, private randomization and stopping distributions. Conversation lengths may be unbounded, and no finite expected-duration assumption is required.

The conversation class is nonempty.

Consequently, **almost surely terminating negotiation cannot attain or approximate optimal mediation within this model.** At any fixed admissible bias, even a sequence of eligible conversations cannot converge in expected payoffs to the mediated optimum.

### 1.1. Scope of the result

The principal ambiguity in the economic question concerns the meaning of unrestricted negotiation and its associated equilibrium requirements.

The source question asks for equilibrium incentives at every reached history. With continuous messages, individual histories may have probability zero. The formalization interprets the requirement through conditional laws. At every round, the incentive tests apply for almost every indexing play under the equilibrium law. Sender comparisons then apply for almost every actual type under the corresponding public posterior, with exceptional sets permitted to depend on the alternative.

This formulation requires particular care when comparing the theorem with equilibrium concepts imposing pointwise conditions at individual histories.

The formal sender deviations are probability lotteries over complete plays. They preserve the receiver's private-information distribution and satisfy conditional message-transition tests. Receiver deviations are measurable transformations of the supplied play space, accompanied by alternative terminal responses.

The welfare proof uses a smaller collection of consequences of these incentive conditions. On the sender's side, it uses continuation imitation and a particular private redraw of a tentative message. On the receiver's side, it uses optimality of the terminal action against alternative observable responses.

Applying the conclusion to an independently specified extensive-form game requires establishing that its equilibrium strategies admit the relevant probabilistic representation and imply the necessary incentive comparisons. The supplied argument does not establish a general representation theorem for every formulation of bilateral cheap talk.

### 1.2. The economic mechanism

A mediator can conceal the source of its randomization. In the optimal rule constructed below, a low recommendation can arise either because the sender reported a low state or because the mediator randomized following a high report. The receiver observes the recommendation and acts on the resulting posterior.

Public negotiation faces an additional constraint because the parties generate their own messages.

Two sender deviations are particularly important.

- **Imitation.** At a reached public history, a sender can privately simulate the continuation behavior associated with another eligible state. The incentive comparisons against such simulations order expected terminal actions across states.
- **Private redraw.** A sender can consider a tentative message, privately discard it on a specified event and draw one replacement before transmitting anything. Incentives against this deviation restrict how the sender's own message can change the forecast of the terminal action conditional on the state and preceding transcript.

Together with independent private information and simultaneous public communication, these restrictions imply a public separation property.

For every state cutoff, the conversation generates a publicly observable variable that lies above the terminal actions of lower states and below those of upper states, almost surely. Its conditional expectation is constant across almost all states.

This property survives arbitrarily many rounds. Two appropriately chosen cutoffs then yield incompatible requirements on a conversation whose welfare is sufficiently close to the mediated optimum.

### 1.3. Proof roadmap and prerequisites

The argument proceeds in four stages.

1. Construct a truthful and obedient binary mediator attaining the claimed losses.
2. Derive a common sender-envelope identity for mediation and negotiation. This establishes the mediator's global optimality and quantifies the welfare consequences of departures from its benchmark.
3. Establish the public separation property for negotiation, deriving the required forecast restrictions from unilateral deviations.
4. Use two separators to prove a strictly positive welfare gap, uniform over the specified conversation class at each admissible bias.

Section 2 presents the economic primitives and the optimal mediator. Section 3 specifies the conversation model. Sections 4–6 contain the proof. Section 7 establishes nonemptiness and gives a numerical example. Section 8 discusses interpretation and limitations.

Appendix A records the correspondence with the supplied Lean declarations. Appendix B develops the conditional-law and transition arguments needed to implement the sender deviations.

The complete proof assumes graduate-level measure-theoretic probability, including conditional expectations, measurable kernels, disintegration and almost-everywhere arguments. Readers interested primarily in the economic mechanism can begin with Sections 1, 2 and 4, read the statement of public separation at the beginning of Section 5, and then proceed to Section 6. Section 5 and Appendix B establish why that separation property follows from the conversation model.

## 2. Economic primitives and optimal mediation

The state $T$ is uniformly distributed on $[0,1]$. The sender observes its realization $t$, while the receiver initially knows only the prior.

The receiver ultimately selects an action $a\in\mathbb R$. The respective losses are

$$
\ell_R(t,a)=(a-t)^2,
\qquad
\ell_S(t,a)=(a-t-b)^2.
$$

The receiver's ideal action is the state itself. The sender prefers an action higher by the constant $b$. There are no transfers or communication costs.

Throughout, $L_R$ and $L_S$ denote the players' ex ante expected losses under the outcome being considered.

The uniform prior is the restriction of Lebesgue measure to $[0,1]$, with total mass one. Statements holding for almost every type refer to this prior unless another distribution is specified.

### 2.1. Feasible mediation

A direct mediator receives a report $r$ from the sender and privately recommends an action to the receiver according to a measurable probability kernel

$$
K(da\mid r).
$$

The kernel is defined for every real report and produces real-valued recommendations. The formal incentive tests for general mediated rules concern alternative reports in $[0,1]$.

A feasible rule satisfies two requirements.

**Truthfulness.** For every fixed alternative report $r\in[0,1]$, and for almost every true type $t$,

$$
\int (a-t-b)^2K(da\mid t)
\le
\int (a-t-b)^2K(da\mid r)
$$

whenever the alternative loss is integrable under $K(\cdot\mid r)$.

The exceptional set of true types may depend on $r$.

**Obedience.** Given truthful reporting, the receiver minimizes expected loss by following the recommendation. In particular,

$$
\int_0^1\int(a-t)^2K(da\mid t)\,dt
\le
\int_0^1\int(f(a)-t)^2K(da\mid t)\,dt
$$

for every admissible response $f:\mathbb R\to\mathbb R$.

Admissibility requires that $f$ be measurable, that its conditional loss be integrable under the recommendation law for almost every truthful type, and that the resulting conditional expected loss be integrable over the prior. Obedience includes admissibility of the identity response.

These conditions ensure that the relevant comparisons represent finite expected-loss calculations. The truthful sender's expected loss is also finite, as established in Section 4.

An optimal mediated rule is a feasible rule minimizing both players' ex ante expected losses among all feasible rules.

### 2.2. The binary recommendation rule

Define

$$
c=\frac{1-2b}{3},
\qquad
H=\frac{1+c}{2},
\qquad
p=\frac{3}{4(1-c)}.
$$

The bias restriction implies

$$
0<c<\frac14,
\qquad
0<p<1.
$$

Consider the following recommendation rule.

| Sender report | Recommendation $b$ | Recommendation $H$ |
|---|---:|---:|
| $r<c$ | $1$ | $0$ |
| $r\ge c$ | $1-p$ | $p$ |

The high recommendation is available only through reports in the upper cell. Some upper-cell reports nevertheless generate the low recommendation.

Equivalently,

$$
K^*(da\mid r)
=(1-p_r)\delta_b(da)+p_r\delta_H(da),
$$

where

$$
p_r=
\begin{cases}
0,&r<c,\\
p,&r\ge c.
\end{cases}
$$

This is a measurable probability kernel on every real report because the recommendation law is constant within each of two Borel report cells.

### 2.3. Truthfulness

Since $H-b=2c$, the sender's loss difference between the high and low actions is

$$
\begin{aligned}
(H-t-b)^2-(b-t-b)^2
&=(2c-t)^2-t^2\\
&=4c(c-t).
\end{aligned}
$$

Consequently, the expected loss from report $r$ is

$$
t^2+4p_rc(c-t).
$$

Types below $c$ prefer the smallest available probability of the high recommendation, namely zero. Types above $c$ prefer the largest available probability, namely $p$. The cutoff type is indifferent.

Truthful reporting is therefore optimal.

In fact, the construction satisfies the incentive inequality pointwise for every real true type and every real report,

$$
\int\ell_S(t,a)K^*(da\mid t)
\le
\int\ell_S(t,a)K^*(da\mid r)
\qquad(t,r\in\mathbb R).
$$

This is stronger than the general truthfulness requirement.

### 2.4. Obedience

The unconditional probability of the high recommendation is

$$
(1-c)p=\frac34.
$$

Conditional on this recommendation, the state is uniform on $[c,1]$, with mean $H$. The receiver optimally follows it.

The low recommendation occurs with probability $1/4$. By the law of total expectation, its posterior mean satisfies

$$
\frac14 E[T\mid A=b]+\frac34H=\frac12.
$$

Substituting for $H$ yields

$$
E[T\mid A=b]=b.
$$

The low recommendation is therefore obedient as well.

More explicitly, suppose the receiver substitutes responses $y$ and $z$ for the low and high recommendations, respectively. Its expected loss is

$$
\begin{aligned}
&\int_0^c(y-t)^2\,dt\\
&\quad +(1-p)\int_c^1(y-t)^2\,dt
+p\int_c^1(z-t)^2\,dt.
\end{aligned}
$$

Evaluating these integrals and completing the squares gives

$$
\boxed{
\frac{b(1-b)}3
+\frac14(y-b)^2
+\frac34(z-H)^2.
}
$$

The last two terms are nonnegative and vanish when $y=b$ and $z=H$.

This establishes obedience against every admissible real-valued response. Only the response values at the two recommendations affect expected loss.

### 2.5. Expected losses

Following the two recommendations gives the receiver expected loss

$$
L_R=\frac{b(1-b)}3.
$$

The recommendation has unconditional mean $1/2$, so

$$
E[A-T]=0.
$$

Expanding the sender's loss,

$$
(A-T-b)^2=(A-T)^2+b^2-2b(A-T),
$$

gives

$$
L_S=\frac{b(1-b)}3+b^2.
$$

Thus the binary rule attains the claimed benchmark.

Global optimality among arbitrary truthful and obedient recommendation kernels requires a separate argument, given in Section 4.

## 3. Unmediated conversation and equilibrium requirements

The conversation model permits an unbounded number of simultaneous public-message rounds. The receiver retains authority over the final action. Both players may use private randomization.

The model specifies a probability space of complete plays, conditional laws associated with particular observations, a public stopping arrangement and unilateral incentive comparisons at reached public histories.

The following notation will be used throughout.

| Symbol | Meaning |
|---|---|
| $\Omega,\mu$ | Space of complete plays and equilibrium probability law |
| $T,A^0$ | State and original terminal action |
| $A$ | Publicly measurable version of the terminal action constructed in Section 5 |
| $P_t$ | Supplied play law conditional on state $t$ |
| $\mathcal L,\mathcal R$ | Sender's and receiver's private information fields |
| $\mathcal H_n$ | Public information at the opening of round $n$ |
| $C_n$ | Real code for the opening transcript |
| $I_n,J_n$ | Sender's and receiver's simultaneous messages |
| $\mathcal H_n^+$ | Public information after additionally disclosing $I_n$ for conditioning |
| $\mathcal F_n,\mathcal F_n^+$ | Corresponding information fields with the state added |
| $\mathcal V_n$ | Opening information with the state and receiver tape added |
| $S_n,\tau$ | Stopped event and supplied terminally observable index |
| $G$ | Set of legal plays |
| $M_n,N_n$ | Action forecasts before and after the sender disclosure, conditional on the state |
| $\ell,u$ | Lower and upper endpoints of a separating interval |
| $Z_n,Z$ | Finite-round and terminal public separators |

An information field means a sub-$\sigma$-algebra of the measurable space of plays. The symbol $\vee$ denotes the join of information fields.

### 3.1. Complete plays and private information

The conversation is represented on a measurable space $\Omega$ of complete plays with probability law $\mu$. Singletons are measurable.

The state is a measurable real variable $T$. Write $A^0$ for the receiver's original equilibrium terminal action.

The state disintegration supplies a family of measures $P_t$, indexed by real $t$, satisfying

$$
E[F]=\int_0^1E_t[F]\,dt
$$

for every integrable real payoff $F$, where $E_t$ denotes integration under $P_t$.

More precisely, for every such $F$,

- $F$ is integrable under $P_t$ for almost every $t$;
- the function $t\mapsto E_t[F]$ is integrable under the prior;
- the displayed mixture identity holds.

For almost every $t$, $P_t$ is a probability law concentrated on plays satisfying $T=t$.

These are the integral and state-pinning properties required by `StateLaw`. The definition does not separately require the family $t\mapsto P_t$ to be a measurable probability kernel at every real label.

Let $\mathcal L$ and $\mathcal R$ denote the sender's and receiver's private information fields. The sender's field contains the state,

$$
\sigma(T)\subseteq\mathcal L.
$$

Each player's private randomization may be understood as a tape drawn in advance. A tape can encode random choices used at arbitrarily many subsequent rounds.

The two private information fields are independent under $\mu$. Thus

$$
\mu(D\cap E)=\mu(D)\mu(E)
\qquad
(D\in\mathcal L,\ E\in\mathcal R).
$$

In particular, the receiver's entire tape is initially independent of the state and the sender's other private data.

Each private information field admits a countable family of events belonging to that field and determining the restrictions of finite measures to it. Any two finite measures on the ambient play space that agree on the determining events agree on every event of the corresponding private information field.

This countability condition allows conditional probability statements to hold simultaneously for all relevant private events.

### 3.2. Communication and public information

Let $\mathcal H_n$ denote public information at the opening of round $n$, with $\mathcal H_0$ trivial.

Each opening transcript admits a real-valued code $C_n$ satisfying

$$
\mathcal H_n=\sigma(C_n).
$$

The sender and receiver simultaneously transmit real-coded public messages $I_n$ and $J_n$.

Their equilibrium message rules satisfy

$$
I_n\text{ is measurable with respect to }
\mathcal H_n\vee\mathcal L,
$$

$$
J_n\text{ is measurable with respect to }
\mathcal H_n\vee\mathcal R.
$$

The next public information field is

$$
\mathcal H_{n+1}
=
\mathcal H_n\vee\sigma(I_n)\vee\sigma(J_n).
$$

For analysis, introduce the intermediate and augmented information fields

$$
\begin{aligned}
\mathcal H_n^+
&=\mathcal H_n\vee\sigma(I_n),\\
\mathcal F_n
&=\mathcal H_n\vee\sigma(T),\\
\mathcal F_n^+
&=\mathcal H_n^+\vee\sigma(T),\\
\mathcal V_n
&=\mathcal F_n\vee\mathcal R.
\end{aligned}
$$

The relationship between the public and state-augmented observations is

$$
\begin{array}{ccccc}
\mathcal H_n&\longrightarrow&\mathcal H_n^+
&\longrightarrow&\mathcal H_{n+1}\\
\downarrow&&\downarrow&&\downarrow\\
\mathcal F_n&\longrightarrow&\mathcal F_n^+
&\longrightarrow&\mathcal F_{n+1}.
\end{array}
$$

Horizontal arrows represent additional public disclosures. Vertical arrows add the state to the conditioning information.

The intermediate disclosure of $I_n$ is a device for conditioning. Both players choose their messages using the opening public history. The receiver cannot respond to the sender's current message within the round.

The auxiliary field $\mathcal V_n$ includes the receiver's entire private tape. It is used to verify that sender deviations respect the receiver's actual private randomization. The sender has no access to that tape.

### 3.3. Conditional laws

The conversation specification supplies conditional probability families associated with the five observations

$$
\mathcal H_n,\quad
\mathcal H_n^+,\quad
\mathcal F_n,\quad
\mathcal F_n^+,\quad
\mathcal V_n.
$$

Write $\Pi_{\mathcal D}(v)$ for the supplied posterior on complete plays at observation $\mathcal D$ and indexing play $v$. The notation refers to the particular supplied version at that observation.

These views belong to a common posterior family satisfying the following properties.

**Measurability.** For every measurable event $E\subseteq\Omega$,

$$
v\longmapsto\Pi_{\mathcal D}(v)(E)
$$

is $\mathcal D$-measurable.

**Probability versions.** The chosen kernels are probability measures at every play, including exceptional histories.

**Mixture consistency.** The original law is the mixture of its conditional laws. For every integrable $F$,

$$
\int F\,d\mu
=
\int\left(\int F\,d\Pi_{\mathcal D}(v)\right)\mu(dv),
$$

with integrability under almost every component and integrability of the resulting conditional expectation.

**Observation fixing.** For every $\mathcal D$-measurable real variable $F$, for $\mu$-almost every $v$,

$$
F(w)=F(v)
\quad\text{for }\Pi_{\mathcal D}(v)\text{-almost every }w.
$$

**Tower consistency.** Whenever $\mathcal D\subseteq\mathcal E$ are observations in the supplied family, the posterior at $\mathcal D$ is itself a mixture of the posteriors at $\mathcal E$.

In particular, for almost every $v$,

$$
\int F\,d\Pi_{\mathcal D}(v)
=
\int
\left(\int F\,d\Pi_{\mathcal E}(w)\right)
\Pi_{\mathcal D}(v)(dw)
$$

for every $F$ integrable under the earlier posterior, with the corresponding conditional integrability properties.

At the root, the public posterior agrees almost surely with $\mu$, and conditioning additionally on the state agrees almost surely with the supplied state disintegration,

$$
\Pi_{\mathcal H_0}(v)=\mu,
\qquad
\Pi_{\mathcal F_0}(v)=P_{T(v)}.
$$

These conditional laws are part of the probabilistic representation assumed by the theorem. The forecast invariance and separation restrictions established below are derived from that representation and the incentive tests.

### 3.4. Public stopping

Let $S_n\in\mathcal H_n$ be the event that the conversation has already stopped by the opening of round $n$. These events are increasing.

The terminal public information is

$$
\mathcal H_\infty=\bigvee_{n\ge0}\mathcal H_n.
$$

The formal representation supplies an $\mathcal H_\infty$-measurable natural-number-valued index $\tau$ satisfying

$$
\boxed{
w\in S_{\tau(w)}
\quad\text{for }\mu\text{-almost every }w.
}
$$

This implies equilibrium termination almost surely,

$$
\mu\left(\bigcup_{n=0}^{\infty}S_n\right)=1.
$$

The index $\tau$ need not be the first stopping date. Its required properties are terminal public measurability and the displayed almost-sure membership condition.

The first stopping date, with an arbitrary default on perpetual paths, is one possible choice.

After stopping, both message coordinates are padded with dummy symbols. More precisely, for each $n$ there are real numbers $i_n^0,j_n^0$ such that

$$
I_n(w)=i_n^0,\qquad J_n(w)=j_n^0
\qquad(w\in S_n).
$$

Their values may depend on the date.

The receiver observes the terminal information field

$$
\mathcal I_R=\mathcal H_\infty\vee\mathcal R
$$

when choosing the final action.

A set $G\subseteq\Omega$ of legal plays is also specified, with $w\in G$ for $\mu$-almost every $w$. It may encode restrictions on the messages available at particular public histories.

#### The supplied index on deviation paths

The formal deviation tests use the particular index $\tau$ supplied with the conversation. They require membership in $S_{\tau(w)}$ on the resulting plays.

This condition deserves attention because equilibrium-almost-sure termination leaves the behavior of $\tau$ on some counterfactual paths undetermined.

For example, suppose

$$
S_0=\varnothing,\qquad S_1=\Omega,
$$

and let $\tau=1$ everywhere except on a publicly distinguishable equilibrium-null path $w_0$, where $\tau(w_0)=0$.

Every path eventually stops. Nevertheless,

$$
w_0\notin S_{\tau(w_0)}.
$$

A deviation concentrated on that path would fail the formal termination requirement.

If $\tau$ selects a valid stopping date on every eventually terminating path, as does the first stopping date with a default on perpetual paths, the membership requirement is equivalent to eventual termination.

For a general supplied index, the precise membership condition must be retained. The imitation and redraw constructions used in the proof inherit it from equilibrium play.

### 3.5. Sender continuation alternatives

Fix the opening of round $k$ and a play $v$ indexing a public history. Write

$$
\rho_v=\Pi_{\mathcal H_k}(v)
$$

for its public posterior, and write

$$
\Gamma_k(w)=\Pi_{\mathcal F_k}(w)
$$

for the continuation law conditional on the public history and state of $w$.

A sender alternative is represented by a probability lottery over complete plays. The formal representation permits two successive random draws.

Specifically, let $\nu_0$ be a probability measure on $\Omega$ and let $Q_\xi$ be a measurable family of measures on $\Omega$, with $Q_\xi$ a probability measure for $\nu_0$-almost every $\xi$.

Denote the resulting lottery by $\nu$. Its expectation of a payoff $F$ is

$$
E_\nu[F]
=
\int\left(\int F(w)\,Q_\xi(dw)\right)\nu_0(d\xi).
$$

A property holds almost surely under the lottery when it holds for $\nu_0$-almost every first draw and then for $Q_\xi$-almost every second draw.

This representation accommodates ordinary continuation laws and the private redraw construction used in Section 5.

An admissible sender alternative must satisfy five conditions.

1. **Opening history.** It preserves the opening public transcript,

   $$
   C_k(w)=C_k(v)
   \quad \nu\text{-almost surely}.
   $$

2. **Simulated type.** There exists a fixed $s\in[0,1]$ such that

   $$
   T(w)=s
   \quad \nu\text{-almost surely}.
   $$

3. **Receiver private information.** It preserves the distribution of the receiver's entire private tape under the public posterior,

   $$
   E_\nu[\mathbf1_E]=\rho_v(E)
   \qquad(E\in\mathcal R).
   $$

4. **Path admissibility.** The resulting paths satisfy

   $$
   \boxed{
   w\in G,\qquad
   w\in S_{\tau(w)},\qquad
   0\le A^0(w)\le1
   }
   \quad \nu\text{-almost surely}.
   $$

5. **Behavioral transitions.** There exists a sequence of private proposal rules whose prescribed transmission probabilities satisfy the transition tests against the fixed receiver strategy.

For the last condition, each proposal rule specifies a probability kernel over private tokens, represented in the formalization by elements of $\Omega$. The kernel depends measurably only on the simulated state and preceding public transcript.

A proposal rule also specifies a measurable rejection set of tokens. The sender privately draws a token, retains it if it is accepted, and otherwise draws one replacement from the same kernel. The replacement is used without a further rejection. Only the selected token's sender-message coordinate is transmitted.

More explicitly, let $\Lambda_n(w,\cdot)$ be the token kernel at round $n$, and let $D_n$ be its rejection set. For a Borel message event $B$, put

$$
E_{n,B}=\{u:I_n(u)\in B\}.
$$

The probability prescribed for the transmitted message is

$$
\begin{aligned}
\pi_n(B)(w)
={}&\Lambda_n(w,E_{n,B}\cap D_n^c)\\
&+\Lambda_n(w,D_n)\Lambda_n(w,E_{n,B}).
\end{aligned}
$$

The transition test requires

$$
E_\nu[\mathbf1_E\mathbf1_{\{I_n\in B\}}]
=
E_\nu[\mathbf1_E\pi_n(B)]
$$

for every $n\ge k$, every Borel set $B\subseteq\mathbb R$, and every conditioning event

$$
E\in\mathcal F_n\vee\mathcal R.
$$

Thus the proposal kernel uses only the simulated state and public past, while its prescribed transmission probabilities remain valid even conditional on the receiver's entire tape.

The receiver's messages and terminal action remain the prescribed functions of the resulting transcript and its private information.

The general proposal definition permits measurable tests of private tokens. The particular redraw used later has a rejection event determined by the simulated state, preceding public transcript and tentative sender message.

The auxiliary posterior $\Pi_{\mathcal V_n}$ is used to verify the transition tests. Their definition itself uses only the information field $\mathcal F_n\vee\mathcal R$, the path lottery and the proposed policy.

### 3.6. Sender optimality

Sender optimality requires that for every round $k$, for $\mu$-almost every indexing play $v$, and for every admissible alternative $\nu$ at that history,

$$
\int\ell_S(T(w),A^0(u))\,\Gamma_k(w)(du)
\le
E_\nu[\ell_S(T(w),A^0)]
$$

for $\rho_v$-almost every $w$.

The loss on both sides is evaluated at the actual type $T(w)$. The simulated label $s$ indexes the alternative strategy.

The quantifier order is

$$
\forall k,\quad
\mu\text{-a.e. }v,\quad
\forall \nu\text{ admissible at }(k,v),\quad
\rho_v\text{-a.e. }w.
$$

The exceptional set of actual types may depend on the alternative. This distinction is important in both the imitation and redraw arguments.

### 3.7. Receiver alternatives and optimality

A receiver alternative is represented by a measurable transformation

$$
f:\Omega\to\Omega
$$

of the original play space, together with a real-valued terminal response $R_f$.

Conditional on the public history, the transformation must preserve the opening transcript,

$$
C_k(f(w))=C_k(w)
\quad\text{for }\rho_v\text{-almost every }w.
$$

It must also preserve the sender's entire private information, including the state. Formally, for $\rho_v$-almost every $w$,

$$
\forall E\in\mathcal L,\qquad
f(w)\in E\iff w\in E.
$$

This is a simultaneous preservation condition on all events of the sender's private information field.

Subsequent receiver messages may depend only on the resulting public past and the receiver's original private tape. Formally, $J_n\circ f$ in round $n\ge k$ is measurable with respect to

$$
f^{-1}\mathcal H_n\vee\mathcal R.
$$

The terminal response $R_f$ is measurable with respect to

$$
f^{-1}\mathcal H_\infty\vee\mathcal R.
$$

The transformed plays must satisfy the legality and stopping requirements

$$
\boxed{
f(w)\in G,\qquad
f(w)\in S_{\tau(f(w))}
}
\quad\text{for }\rho_v\text{-almost every }w.
$$

The proposed response must have integrable conditional loss,

$$
\int(R_f(w)-T(w))^2\,\rho_v(dw)<\infty.
$$

Receiver optimality requires that for every round $k$, for $\mu$-almost every indexing play $v$, and for every such alternative $(f,R_f)$,

$$
\int(A^0(w)-T(w))^2\,\rho_v(dw)
\le
\int(R_f(w)-T(w))^2\,\rho_v(dw).
$$

The equilibrium action must itself be measurable with respect to $\mathcal I_R$ and have finite ex ante expected loss.

In particular, the receiver may choose the identity transformation and change only its terminal action.

### 3.8. Which incentive comparisons drive the proof?

The full conversation class satisfies the sender and receiver tests jointly. Stronger equilibrium requirements preserve the conclusion whenever they imply the relevant tests under the stated representation.

The welfare proof uses the following consequences.

| Player | Incentive implication used |
|---|---|
| Sender | No gain from copying an eligible continuation at a reached public history |
| Sender | No gain from copying a root type and privately redrawing one tentative message |
| Receiver | Optimality against every terminally observable response of finite expected loss |

The last implication follows from the receiver comparisons at the empty history using the identity transformation. The proof requires no analysis of profitable changes to the receiver's communication strategy.

This distinction is useful when considering applications to other equilibrium concepts.

A receiver deviation in the full formal definition must be representable as a measurable transformation of the original play space. An independently specified extensive-form game might contain counterfactual histories for which that play space has no corresponding elements. The narrower terminal-action comparisons used in the welfare proof avoid this particular difficulty.

The sender comparisons require separate care. Their formal implementation uses a path lottery, preservation of a private-information marginal and conditional transmission tests. Relating these objects to the strategy spaces of another game requires a representation or implementation argument.

The formalization also leaves open the treatment of deviations producing perpetual play.

## 4. Receiver calibration, the sender's envelope and welfare

This section derives the identity underlying the mediated benchmark and the quantitative welfare comparison.

The argument applies to any outcome with receiver calibration and the appropriate sender imitation inequalities. For mediation, these properties follow from feasibility. For conversations, Section 5 derives the imitation inequalities for a publicly measurable version of the terminal action.

We use $A$ generically for the action entering the calculations. Receiver calibration is first established for the original conversation action $A^0$. When applying the envelope argument to conversations, we construct the menu and envelope using the public version $A$ established in Lemma 1.

### 4.1. Receiver calibration

At the empty history, the receiver can retain all equilibrium messages and change only the terminal response.

Indeed, the identity transformation preserves the original transcript and private data. Equilibrium play satisfies legality and the supplied stopping-index condition almost surely. Every terminally observable response of finite expected loss is therefore available through this transformation.

Consequently, $A^0$ minimizes expected quadratic loss over all $\mathcal I_R$-measurable responses having finite expected loss.

The standard conditional-expectation characterization gives

$$
A^0=E[T\mid\mathcal I_R]
\quad\text{almost surely}.
$$

The same characterization holds for any terminally observable, almost-surely equal version $A$. Equivalently, for every bounded terminally observable variable $Y$,

$$
\boxed{E[(A-T)Y]=0.}
\tag{1}
$$

To see the orthogonality directly, the receiver can replace $A$ by $A+hY$ for any real $h$. The change in expected loss is

$$
2hE[(A-T)Y]+h^2E[Y^2].
$$

Optimality for every $h$ requires the linear coefficient to vanish.

The supplied formal argument establishes the test for observable variables taking values in $[0,1]$ almost surely. That form suffices for the proof. The bounded signed version follows by rescaling and taking differences.

Since the state lies in $[0,1]$, optimality also implies

$$
0\le A\le1
\quad\text{almost surely}.
$$

For example, projecting any real action onto $[0,1]$ weakly reduces the receiver's loss and strictly reduces it whenever the action lies outside that interval.

Taking $Y=1$ and $Y=A$ in (1) gives

$$
E[A]=\frac12,
\qquad
E[TA]=E[A^2].
\tag{2}
$$

It follows that

$$
\boxed{
L_R=\frac13-E[A^2],
\qquad
L_S=L_R+b^2.
}
\tag{3}
$$

The first equality uses $E[T^2]=1/3$. The second follows by expanding

$$
(A-T-b)^2
=
(A-T)^2+b^2-2b(A-T).
$$

#### Calibration under mediation

The same unconditional identities hold under truthful and obedient mediation.

First, let

$$
\operatorname{clip}(a)=\max\{0,\min\{a,1\}\}.
$$

For $t\in[0,1]$,

$$
(a-\operatorname{clip}(a))^2+
(\operatorname{clip}(a)-t)^2
\le(a-t)^2.
$$

The clipped response is admissible. Obedience and the displayed inequality imply that the recommendations lie in $[0,1]$ almost surely under truthful play.

More precisely,

$$
K([0,1]\mid t)=1
\quad\text{for almost every }t.
$$

Boundedness on the truthful path gives integrability of the conditional first and second moments and of the truthful sender's expected loss.

Obedience against every affine response

$$
f(a)=ka+c_0
$$

then gives (2), by considering shifts and rescalings of the recommendation. Equation (3) follows as before.

Thus the players agree on the ex ante ranking of obedient outcomes, despite their disagreement at each state.

### 4.2. Conditional moments and sender scores

For a truthful mediated outcome or an equilibrium conversation, write

$$
m(t)=E[A\mid T=t],
\qquad
q(t)=E[A^2\mid T=t].
$$

In the mediated environment these are the moments of the recommendation under truthful reporting and obedience. In a conversation they are the corresponding moments under $P_t$.

A lottery with moments $(m,q)$ gives a sender of type $t$ expected loss

$$
(t+b)^2-\bigl[2(t+b)m-q\bigr].
$$

Define its sender score by

$$
\mathcal S(t;m,q)=2(t+b)m-q.
$$

Maximizing this score is equivalent to minimizing expected loss.

The advantage of working with scores is that the score of every fixed lottery is affine in the true type. Its slope is twice the lottery's mean action.

### 4.3. Constructing a common menu

The envelope argument uses a nonempty menu $\mathcal M$ of eligible moment pairs. Every element $(m,q)\in\mathcal M$ satisfies

$$
0\le m\le1,
\qquad
m^2\le q.
$$

The second inequality is the elementary second-moment inequality.

The menu is constructed separately in the two environments.

#### Mediation

Include the moment pairs generated by reports $r\in[0,1]$ satisfying

$$
K([0,1]\mid r)=1.
$$

Obedience ensures that almost every truthful report is eligible. Truthfulness supplies the no-gain inequality against each fixed eligible report.

The restriction to eligible reports is substantive. Obedience controls the recommendation distribution under truthful play almost surely. It need not constrain the support of the lottery following every individual report.

For example, consider

$$
K(\cdot\mid r)=
\begin{cases}
\delta_{-1},&r=1/2,\\
\delta_{1/2},&r\ne1/2.
\end{cases}
$$

This kernel satisfies the stated obedience and truthfulness tests for the biases under consideration.

The exceptional truthful type has measure zero. For every other truthful type in the state interval, reporting $1/2$ induces action $-1$, which is less attractive to the sender than action $1/2$. All ordinary reports induce the same lottery.

Nevertheless, the exceptional report generates a lottery with mean $-1$. It is excluded from the restricted menu.

#### Conversation

For a fixed measurable action version $A$, the formal construction in `StateLaw.copy_menu` defines an eligible set of **real labels** by

$$
\begin{aligned}
G_A=\bigl\{s\in\mathbb R:\;&
P_s\text{ is a probability measure},\\
&0\le A\le1\quad P_s\text{-almost surely},\\
&E_t[\ell_S(t,A)]
\le E_s[\ell_S(t,A)]
\quad\text{for almost every }t
\bigr\}.
\end{aligned}
$$

The corresponding menu is

$$
\mathcal M_A
=
\left\{
\left(E_s[A],E_s[A^2]\right):s\in G_A
\right\}.
$$

The definition imposes no additional requirement that $s\in[0,1]$, that $P_s$ be concentrated on $T=s$, or that $P_s$ itself constitute an admissible `SenderPlay`.

Those additional conditions enter the proof of implementability for almost every simulated root type. The menu construction uses the resulting incentive inequalities and moment restrictions alone.

In particular, Section 5 establishes

$$
\text{for almost every }s,\quad
\text{for almost every }t,\qquad
E_t[\ell_S(t,A)]
\le E_s[\ell_S(t,A)].
$$

Together with the state disintegration and action bounds, this implies that $G_A$ contains almost every label under the uniform prior.

The distinction between a menu label and an implementable deviation matters at exceptional labels. The envelope argument requires only that each included plan satisfy its no-gain comparison and that almost every equilibrium plan be included.

#### Common properties

In either environment, the resulting menu is nonempty and contains the equilibrium moment pair $(m(t),q(t))$ for almost every $t$.

The integrability of $m$, $q$ and $t\mapsto tm(t)$ follows from the conditional-law assumptions and almost-sure action bounds. In the mediated case, one may first average clipped measurable actions and then use their almost-sure agreement with the truthful recommendations.

### 4.4. Simultaneous optimality almost everywhere

Define the envelope on the entire real line by

$$
U:\mathbb R\longrightarrow\mathbb R,
\qquad
U(t)=
\sup_{(\alpha,\beta)\in\mathcal M}
\{2(t+b)\alpha-\beta\}.
$$

For every eligible pair, completing the square gives

$$
\begin{aligned}
2(t+b)\alpha-\beta
&\le 2(t+b)\alpha-\alpha^2\\
&=(t+b)^2-(\alpha-t-b)^2.
\end{aligned}
$$

Hence

$$
\boxed{U(t)\le(t+b)^2\qquad(t\in\mathbb R).}
\tag{4}
$$

The envelope is finite because the menu is nonempty and all scores satisfy this upper bound.

As a supremum of affine functions, $U$ is convex. All menu scores have slopes in $[0,2]$, so for $s\le t$,

$$
0\le U(t)-U(s)\le2(t-s).
$$

In particular, $U$ is globally $2$-Lipschitz.

The incentive inequalities initially give only

$$
\forall(\alpha,\beta)\in\mathcal M,
\quad
\text{for almost every }t,
\quad
\mathcal S(t;\alpha,\beta)
\le\mathcal S(t;m(t),q(t)).
$$

The exceptional set may depend on the alternative. We need simultaneous optimality against the entire menu on a single full-measure set.

Consider every rational pair $(r,h)$ for which

$$
h<U(r).
$$

For each such pair, select one eligible plan with score at $r$ strictly greater than $h$. Its score is nondecreasing in type, so the corresponding incentive inequality implies that the equilibrium score exceeds $h$ for almost every $t\ge r$.

There are only countably many rational pairs. Intersecting these full-measure conditions, together with equilibrium menu membership, produces a common full-measure set.

Suppose that at a type $t$ in this set the equilibrium score were strictly below $U(t)$. Choose a rational level $h$ strictly between them. By continuity, there is a rational $r<t$ sufficiently close to $t$ with $h<U(r)$.

The selected comparison for $(r,h)$ then implies that the equilibrium score exceeds $h$, a contradiction.

Thus equilibrium selects a maximizing plan almost everywhere.

### 4.5. Supporting slopes and monotonicity

At every type where the equilibrium plan maximizes the envelope,

$$
U(t)=2(t+b)m(t)-q(t),
$$

and its affine score supplies the supporting line

$$
U(s)\ge U(t)+2(s-t)m(t)
\qquad(s\in\mathbb R).
$$

It is convenient to express supporting slopes in units of mean action. A number $a\in[0,1]$ represents a supporting slope at $t$ when

$$
U(s)\ge U(t)+2(s-t)a
\qquad(s\in\mathbb R).
$$

The actual slope of the supporting line is $2a$.

Such a slope exists at every real $t$. For example, the supremum of the normalized left secant slopes,

$$
\sup_{s<t}\frac{U(t)-U(s)}{2(t-s)},
$$

belongs to $[0,1]$ and gives a supporting line by convexity.

Supporting slopes of a convex function are ordered. If $s<t$, every supporting slope at $s$ is weakly below every supporting slope at $t$.

Moreover, the supporting slope is unique almost everywhere. A rational number strictly between two distinct supporting half-slopes can witness nonuniqueness at at most one type. If it witnessed nonuniqueness at two distinct types, the ordering of supporting slopes would fail. There are only countably many rational numbers.

Consequently,

$$
U(t)=2(t+b)m(t)-q(t),
\qquad
U'(t)=2m(t)
\quad\text{a.e.}
\tag{5}
$$

On a common full-measure set, $m(t)$ is nondecreasing in $t$. Equivalently, adding the two imitation inequalities for any two types $s,t$ in that set gives

$$
(t-s)(m(t)-m(s))\ge0.
$$

No monotonicity assertion is required at arbitrarily assigned exceptional types.

### 4.6. Integrating the envelope

The global Lipschitz bound makes $U$ absolutely continuous on $[0,1]$. Integration by parts gives

$$
\begin{aligned}
U(0)
&=\int_0^1
\left[U(t)-(1-t)U'(t)\right]dt\\
&=\int_0^1
\left[U(t)-2(1-t)m(t)\right]dt.
\end{aligned}
$$

Substituting (5),

$$
U(0)=
4\int_0^1tm(t)\,dt
+(2b-2)\int_0^1m(t)\,dt
-\int_0^1q(t)\,dt.
$$

Receiver calibration implies

$$
\int_0^1m(t)\,dt=\frac12,
\qquad
\int_0^1tm(t)\,dt
=
\int_0^1q(t)\,dt.
$$

Writing

$$
Q=E[A^2],
$$

we obtain

$$
U(0)=3Q+b-1.
$$

Combining this equality with (3) yields the central welfare identity

$$
\boxed{
L_R
=
\frac{b-U(0)}3
=
\frac{b(1-b)+b^2-U(0)}3.
}
\tag{6}
$$

The identity has a direct economic interpretation. By the definition of the envelope,

$$
\boxed{
b^2-U(0)
=
\inf_{(m,q)\in\mathcal M}
\left(q-2bm+b^2\right).
}
$$

For a lottery with action $A$ and moments $(m,q)$,

$$
q-2bm+b^2=E[(A-b)^2].
$$

The lowest sender type's ideal action is $b$. Thus the receiver's excess loss above the mediated benchmark is one-third of the infimum expected squared distance from that ideal action among the eligible lotteries.

This observation explains why near-optimal welfare places strong restrictions on the action distributions of low types. It also motivates the conditional squared-error variable used in Section 6.

The supplied Lean argument establishes the integration identity through dyadic subdivision and supporting-slope estimates, avoiding the need for a differentiability theorem.

By (4),

$$
U(0)\le b^2.
$$

Every feasible mediated rule consequently satisfies

$$
L_R\ge\frac{b(1-b)}3,
\qquad
L_S\ge\frac{b(1-b)}3+b^2.
$$

The binary construction in Section 2 attains both bounds. This proves its global optimality.

Every optimal mediated rule has the same expected losses, although uniqueness of the recommendation kernel is neither required nor asserted.

The value $U(0)$ is a supremum. The argument requires no optimizing equilibrium strategy at the probability-zero type $0$.

## 5. The additional restriction imposed by public negotiation

The envelope argument applies to both mediation and negotiation. The distinction arises from how randomization is generated and revealed.

The main logical dependencies of the conversation argument are

$$
\begin{array}{c}
\text{Independent private data and simultaneous messages}\\
\downarrow\\
\text{Conditional independence and a public action version}\\
\downarrow\\
\text{Continuation imitation and complementary redraws}\\
\downarrow\\
\text{Ordered and invariant sender forecasts}\\
\downarrow\\
\text{Public separators}\\
\downarrow\\
\text{Two-cutoff welfare contradiction}.
\end{array}
$$

Receiver terminal optimality enters the construction of the public action and the final welfare contradiction. Almost-sure termination permits the passage from finite-round separators to their terminal counterpart.

The crucial implication of the conversation model is the following property.

**Public separation property.** For every real cutoff $x$, there exist an $\mathcal H_\infty$-measurable random variable $Z$, taking values in $[0,1]$ almost surely, and a constant $z$ such that

$$
\boxed{
E[Z\mid T=t]=z
\quad\text{for almost every }t,
}
\tag{7}
$$

and

$$
\boxed{
\begin{aligned}
T<x&\implies A^0\le Z,\\
T\ge x&\implies Z\le A^0
\end{aligned}
\quad\text{almost surely}.
}
\tag{8}
$$

The variable $Z$ can differ across terminal histories. Its conditional expectation is constant across almost all states. The property requires no independence between $Z$ and $T$ beyond this conditional mean restriction.

The separator and its constant may depend on the cutoff. Their existence is established separately for each cutoff.

### An illustration of separation

Consider the binary mediator at $b=1/4$. Its recommendations are $1/4$ and $7/12$, with report cutoff $1/6$. The high recommendation is selected with probability $9/10$ following an upper-cell report.

Take the state cutoff $x=1/3$ and suppose that the recommendation itself is the only publicly observable quantity.

Both recommendations occur with positive probability among states below $x$ and among states at or above $x$.

For either recommendation $a$, the lower group would require $a\le Z(a)$, while the upper group would require $Z(a)\le a$. Hence any separator measurable solely with respect to the recommendation must satisfy

$$
Z(1/4)=1/4,
\qquad
Z(7/12)=7/12.
$$

Thus $Z=A$ almost surely. But the conditional mean of the recommendation is

$$
E[A\mid T=t]=
\begin{cases}
1/4,&t<1/6,\$$2mm]
11/20,&t\ge1/6.
\end{cases}
$$

This violates (7).

The example illustrates the force of separation for the recommendation-only information structure. A conversation can generate a richer public transcript, allowing a separator to vary even among histories with the same terminal action. The general impossibility argument must accommodate that possibility.

### 5.1. Conditional independence and public terminal actions

**Lemma 1.** For each round $n$, the two private information fields are independent under the opening public posterior for $\mu$-almost every indexing play. The corresponding independence holds under the intermediate public posterior after the sender disclosure.

Moreover, there exists an $\mathcal H_\infty$-measurable action $A$ satisfying

$$
A=A^0\quad\text{almost surely},
$$

such that

$$
\mathbf1_{S_n}A
\quad\text{is }\mathcal H_n\text{-measurable}
$$

for every $n$.

#### Conditional independence

At the initial history, the private information fields $\mathcal L$ and $\mathcal R$ are independent.

Suppose they remain independent under the posterior at the opening of round $n$. Conditional on the public history, the sender's next message uses only the sender's private data. Observing that message preserves conditional independence.

The receiver's simultaneous message admits the corresponding argument with the roles reversed. Its rule uses the opening transcript and the receiver's private data, so the argument remains valid after the sender's message has been disclosed for conditioning.

Induction establishes conditional independence at every finite opening history, almost surely, together with the corresponding product structure under intermediate public posteriors.

There are two technical issues. The supplied conditional kernels must remain valid under the earlier posterior being considered, and factorization must hold simultaneously for all relevant private events. Countable coding and the determining families resolve these issues, as shown in Appendices B.1–B.2.

#### Three consequences

The following implications of conditional independence will be used repeatedly.

**Receiver tape preservation.** Conditioning additionally on the sender's state leaves the receiver's conditional tape distribution unchanged. Almost surely,

$$
\Pi_{\mathcal F_n}(v)(E)
=
\Pi_{\mathcal H_n}(v)(E)
\qquad\text{for every }E\in\mathcal R.
$$

**Sender proposal preservation.** Given the opening transcript and state, conditioning additionally on the receiver's entire tape leaves all probabilities of sender proposal events unchanged. Almost surely,

$$
\Pi_{\mathcal V_n}(v)(D)
=
\Pi_{\mathcal F_n}(v)(D)
\qquad\text{for every }D\in\mathcal F_n^+.
$$

**Receiver disclosure.** After the sender message has been disclosed for conditioning, observing the receiver's simultaneous reply leaves the state distribution unchanged.

In particular, for every Borel state event $C$,

$$
P(T\in C\mid\mathcal H_{n+1})
=
P(T\in C\mid\mathcal H_n^+)
\quad\text{almost surely}.
$$

The conditional-law version of this third assertion, needed for endpoint averaging, is given in Appendix B.3.

#### The terminal action has a public version

The receiver's original terminal action may depend on its private tape.

Fix $n$ and let

$$
X_n=\mathbf1_{S_n}A^0.
$$

Padding implies that $X_n$ is measurable with respect to $\mathcal H_n\vee\mathcal R$.

Indeed, once stopping has occurred, subsequent dummy messages supply no further information. The restriction of every later public information field to $S_n$ is contained in the restriction of $\mathcal H_n$ to $S_n$. The same is true of their countable join. Adding the receiver's private information gives the claimed measurability.

Conditional independence therefore gives

$$
E[X_n\mid\mathcal H_n,T]
=
E[X_n\mid\mathcal H_n].
$$

Write

$$
B_n=E[X_n\mid\mathcal H_n],
$$

using a publicly measurable version. The variable $B_n$ vanishes almost surely outside $S_n$.

Using receiver calibration, conditional independence and the defining property of conditional expectations,

$$
\begin{aligned}
E[X_n^2]
&=E[A^0X_n]\\
&=E[TX_n]\\
&=E[TB_n]\\
&=E[A^0B_n]\\
&=E[X_nB_n]\\
&=E[B_n^2].
\end{aligned}
$$

Since $E[X_nB_n]=E[B_n^2]$, it follows that

$$
E[(X_n-B_n)^2]=0.
$$

Hence $X_n=B_n$ almost surely.

There are only countably many stopping dates. On a path that eventually stops, select the public version $B_n$ at its first stopping date. Assign zero on paths that never stop.

This produces a single $\mathcal H_\infty$-measurable action $A$ agreeing almost surely with $A^0$. At any finite date $n$, its restriction to $S_n$ is constructed from the finitely many first-stopping events through that date and their corresponding public variables. Therefore,

$$
\mathbf1_{S_n}A
\quad\text{is }\mathcal H_n\text{-measurable}.
$$

Using the first stopping date in this construction ensures exact finite-date measurability. It does not require the supplied index $\tau$ to be the first stopping date.

This proves Lemma 1. $\square$

#### Using the public version in payoff comparisons

Replacing $A^0$ by $A$ preserves the receiver's terminal optimality, since they agree almost surely and $A$ is terminally observable.

For sender comparisons, equality under the equilibrium law alone would be insufficient. A deviation might concentrate on plays where the two versions differ.

The particular imitation and redraw lotteries used below inherit the equality $A=A^0$ from the original conditional laws. Consequently, their formal admissibility can be checked using $A^0$, and their expected losses can then be evaluated using $A$.

**The conversation envelope will be constructed using this public version $A$.** Once the root imitation comparisons have been established, we apply Section 4.3 directly to $A$, obtaining its eligible set $G_A$, menu $\mathcal M_A$ and envelope $U$.

This avoids any need to identify the menus associated with $A^0$ and $A$ at exceptional labels. Those menus could differ even though the two actions agree almost surely under equilibrium play.

For the remainder of the proof, $A$ denotes the public version.

### 5.2. Continuation imitation and ordered forecasts

Define the opening forecast

$$
M_n=E[A\mid\mathcal H_n,T].
$$

This is the expected terminal action conditional on the public history and the sender's state, averaging over any remaining private randomization.

A measurable version can be constructed directly from the supplied conditional kernel. Since the action is bounded almost surely, one may average its clipped version and approximate that average through finite binary expansions. The resulting forecast agrees almost surely with the conditional action mean.

In particular,

$$
0\le M_n\le1
\quad\text{almost surely}.
$$

**Lemma 2.** For every round $n$, the opening and intermediate public posteriors satisfy the following ordering conclusions.

1. For $\mu$-almost every opening indexing play, its public posterior $\rho$ admits a common full-measure set $B_\rho$ such that

   $$
   T(v)\le T(w)\Longrightarrow M_n(v)\le M_n(w)
   \qquad(v,w\in B_\rho).
   $$

2. For $\mu$-almost every intermediate indexing play, its public posterior $\rho$ satisfies

   $$
   \text{for }\rho\text{-a.e. }v,\quad
   \text{for }\rho\text{-a.e. }w,
   $$

   $$
   \begin{aligned}
   T(v)\le T(w)&\Longrightarrow M_n(v)\le M_n(w),\\
   T(w)\le T(v)&\Longrightarrow M_n(w)\le M_n(v).
   \end{aligned}
   $$

The first conclusion is `StrongOrder` in the supplied source. The second is `OrderedBy`, which expresses nested almost-everywhere pairwise ordering. The latter suffices for endpoint averaging.

#### Implementing imitation

Fix a round $k$ and a public posterior

$$
\rho_v=\Pi_{\mathcal H_k}(v)
$$

for which the conditional-law and independence results apply.

For $\rho_v$-almost every $w$, consider the simulated label

$$
s=T(w)
$$

and its continuation law

$$
\Gamma_k(w)=\Pi_{\mathcal F_k}(w).
$$

Use the ordinary proposal rule at every subsequent opening history. Its token kernel is $\Pi_{\mathcal F_n}$, with an empty rejection set.

The conditional law fixes the opening transcript and simulated state. Receiver tape preservation gives

$$
\Gamma_k(w)(E)=\rho_v(E)
\qquad\text{for every }E\in\mathcal R.
$$

The equilibrium-almost-sure path requirements

$$
u\in G,\qquad
u\in S_{\tau(u)},\qquad
0\le A^0(u)\le1
$$

are inherited by almost every such conditional continuation law. The equality $A=A^0$ is inherited as well.

The remaining issue is whether the continuation law satisfies the prescribed sender transitions even conditional on the receiver's entire tape. Appendix B.4 verifies this using localization and sender proposal preservation.

Thus almost every continuation selected in this way supplies an admissible fixed sender alternative. Sampling $w$ under the public posterior identifies which alternatives are available for the proof. Each selected continuation is compared separately with the prescribed behavior of actual types.

#### Ordering continuation means

At the given reached history, write $m_h(t)$ and $q_h(t)$ for the first two action moments of the continuation conditional on type $t$, using the chosen conditional versions.

The imitation inequalities are

$$
\mathcal S(t;m_h(s),q_h(s))
\le
\mathcal S(t;m_h(t),q_h(t))
$$

for almost every simulated type $s$ and then almost every actual type $t$ under the public posterior.

More precisely, the comparisons are indexed by plays in that posterior, with their states providing these type labels.

As in Section 4.4, countably many rational score and type comparisons give a common full-measure set on which all eligible continuation plans are dominated by the prescribed plan.

This argument works for an arbitrary posterior state distribution. It uses the monotonicity and bounded slopes of the affine scores and requires no density of types within the posterior.

For two distinct types $s,t$ in the common set, adding the two imitation inequalities gives

$$
(t-s)(m_h(t)-m_h(s))\ge0.
$$

Equal types at the same public history have the same continuation law. Indeed, the kernel $\Pi_{\mathcal F_n}$ is measurable with respect to the information generated by the transcript code and state. Its probability assigned to every measurable event is therefore identical on plays having the same code and state.

Their continuation means consequently agree on the common set where the forecasts equal the corresponding conditional means.

This establishes the opening-posterior conclusion.

#### Ordering after the sender disclosure

A full-measure set under an opening posterior remains a full-measure set under almost every component of its decomposition into intermediate public posteriors.

Returning to an assertion under the original play law requires some care. The existence of a common full-measure set need not itself be expressed as a measurable event of histories.

The formal argument transfers measurable endpoint comparisons at every rational state cutoff. Countability gives these comparisons simultaneously almost surely. A rational cutoff between two distinct states then recovers the ordering of their means. Equality at equal states follows separately from the common transcript code and conditional-kernel property.

This yields the nested almost-everywhere ordering in the second conclusion of Lemma 2. No differentiability of a posterior envelope is needed.

This proves Lemma 2. $\square$

#### Root imitation and the conversation envelope

At the root, the same imitation argument gives

$$
\text{for almost every }s,\quad
\text{for almost every }t,\qquad
E_t[\ell_S(t,A)]
\le E_s[\ell_S(t,A)].
$$

The identification of the opening state posterior with $P_{T(v)}$, together with state pinning, transfers the comparison from plays to the uniform type space.

Alternatively, the same root comparison follows from the redraw comparison in Section 5.3 by using the empty rejection event.

We can therefore construct the conversation menu $\mathcal M_A$ of Section 4.3 and its envelope $U$, using the public action $A$. Equations (4)–(6) apply to this envelope. Since $A=A^0$ almost surely, the resulting welfare identity concerns the original conversation's expected losses.

### 5.3. Feasibility of a private redraw

Define the forecast after additionally observing the current sender message,

$$
N_n=E[A\mid\mathcal H_n,T,I_n].
$$

The objective of the next two lemmas is to prove

$$
N_n=M_n
\quad\text{almost surely}.
$$

The first lemma verifies the deviation that generates this restriction.

#### A two-message example

Suppose that, conditional on an opening transcript and simulated state, a tentative sender message is binary. Message $1$ occurs with probability $p$.

Consider a sender who rejects message $0$ once and privately draws one replacement. The probability of transmitting $1$ becomes

$$
p+(1-p)p=2p-p^2.
$$

The complementary deviation rejects message $1$ once. Its probability of transmitting $1$ is

$$
p^2.
$$

The equal mixture of these two altered transmission laws restores the original probability,

$$
\frac{(2p-p^2)+p^2}{2}=p.
$$

The sender has two ways to change the message distribution in opposite directions. If the prescribed behavior is optimal and both alternatives are available, their relationship to the original lottery imposes a strong restriction.

The general proof applies this observation to arbitrary measurable rejection events and complete continuation lotteries.

**Lemma 3.** Fix a round $n$ and a rejection event

$$
D\in\mathcal F_n^+
=
\mathcal H_n\vee\sigma(T,I_n).
$$

For almost every simulated root type $s$, there exists an admissible root alternative that copies type $s$'s ordinary message behavior except for one private rejection and redraw at round $n$.

For a bounded measurable payoff $F$, the resulting expectation satisfies

$$
E_s^D[F]
=
E_s[\mathbf1_{D^c}F]
+
E_s\!\left[
\mathbf1_D E_s[F\mid\mathcal F_n]
\right].
$$

In particular,

$$
E_s^D[A]-E_s[A]
=
E_s[\mathbf1_D(M_n-A)].
$$

The same formulas apply to payoffs that are bounded almost surely under the relevant original law.

#### The deviation

The event $D$ may depend on the simulated state, preceding public transcript and tentative sender message. It cannot use the receiver's private tape or simultaneous reply.

For a fixed eligible simulated type $s$, consider the following policy.

1. Follow type $s$'s ordinary proposal rules until round $n$.
2. Privately draw a tentative proposal at that round.
3. Keep the proposal if $D$ does not occur.
4. If $D$ occurs, discard the proposal and draw one replacement from the original proposal distribution.
5. Transmit the selected message and subsequently follow the ordinary continuation rules.

The replacement is used even if it would itself satisfy the rejection criterion.

Only the final message is transmitted. The rejection decision occurs before the sender learns the receiver's simultaneous message.

For each fixed $D$, the incentive comparison against this policy will hold for almost every simulated type $s$, and then for almost every actual type $t$. The relevant quantifier order is

$$
\forall D\in\mathcal F_n^+,
\quad
\text{a.e. }s,
\quad
\text{a.e. }t.
$$

The exceptional sets need not be uniform over all rejection events.

#### Constructing the associated path lottery

The main implementation issue is preserving the receiver's actual private randomization.

For verification, draw an original play $\xi$ from $P_s$. If $\xi\notin D$, retain it. If $\xi\in D$, draw a replacement continuation from the auxiliary posterior

$$
\Pi_{\mathcal V_n}(\xi),
$$

which fixes the opening history, simulated state and receiver tape in the relevant conditional sense.

The second-draw kernel is therefore

$$
\xi\longmapsto
\begin{cases}
\Pi_{\mathcal V_n}(\xi),&\xi\in D,\\
\delta_\xi,&\xi\notin D.
\end{cases}
$$

The use of this auxiliary posterior constructs a path lottery satisfying the unilateral transition tests. The proposal policy itself uses only the opening transcript, simulated state and private proposal.

Appendix B.5 verifies that the lottery preserves the receiver's tape distribution, satisfies all earlier, current and later transmission tests and inherits the required path restrictions.

#### Evaluating the altered lottery

Under the simulated type's original law, the altered expectation is

$$
E_s^D[F]
=
E_s[\mathbf1_{D^c}F]
+
E_s\!\left[
\mathbf1_D E_s[F\mid\mathcal V_n]
\right].
$$

Using conditional expectations, this becomes

$$
E_s^D[F]
=
E_s[\mathbf1_{D^c}F]
+
E_s\!\left[P_s(D\mid\mathcal V_n)F\right].
$$

Sender proposal preservation gives

$$
P_s(D\mid\mathcal V_n)
=
P_s(D\mid\mathcal F_n)
\quad P_s\text{-almost surely}.
$$

Consequently,

$$
\begin{aligned}
E_s^D[F]
&=
E_s[\mathbf1_{D^c}F]
+
E_s\!\left[P_s(D\mid\mathcal F_n)F\right]\\
&=
E_s[\mathbf1_{D^c}F]
+
E_s\!\left[
\mathbf1_D E_s[F\mid\mathcal F_n]
\right].
\end{aligned}
$$

This is the desired redraw payoff formula based on the sender's opening information.

Taking $F=A$, using consistency of the opening forecasts under the original conditional root laws, gives

$$
\boxed{
E_s^D[A]-E_s[A]
=
E_s[\mathbf1_D(M_n-A)].
}
$$

The same calculation applies to $A^2$.

Since quadratic sender losses depend only on these two moments, the implementation preserving the receiver tape and the ordinary redraw formula give the same expected sender loss at every actual type $t$.

The simulated type determines the altered lottery, while the actual type determines the loss assigned to each terminal action.

This proves Lemma 3. $\square$

### 5.4. Sender forecast invariance

**Lemma 4.** For every round $n$,

$$
\boxed{
N_n=M_n
\quad\text{almost surely}.
}
\tag{9}
$$

The proof combines complementary redraw deviations with almost-everywhere uniqueness of supporting slopes of the root envelope.

#### Complementary redraws restore the original lottery

Fix $D\in\mathcal F_n^+$. Consider also the complementary policy that rejects on $D^c$.

The redraw formulas imply that, for every bounded measurable $F$,

$$
E_s^D[F]+E_s^{D^c}[F]=2E_s[F]
$$

for almost every eligible simulated type $s$.

Indeed, the two retained-play terms sum to $E_s[F]$, and the two replacement terms also sum to $E_s[F]$ by the mixture identity.

Let

$$
(m_1,q_1)
=
(E_s^D[A],E_s^D[A^2])
$$

and

$$
(m_2,q_2)
=
(E_s^{D^c}[A],E_s^{D^c}[A^2]).
$$

Then

$$
m_1+m_2=2m(s),
\qquad
q_1+q_2=2q(s).
$$

Both altered mean actions lie in $[0,1]$.

#### Why each redraw preserves the mean action

For almost every simulated type $s$, both redraws satisfy the root sender incentive comparison for almost every actual type $t$.

Using the equilibrium envelope representation gives

$$
\mathcal S(t;m_i,q_i)\le U(t)
\quad\text{for almost every }t,
\qquad i=1,2.
$$

The altered lotteries need not belong to the original imitation menu. The displayed domination inequalities suffice.

Directly substituting $t=s$ into the incentive comparisons would be invalid. The exceptional set of actual types can depend on the simulated alternative.

Instead, consider the two affine functions

$$
g_i(t)=\mathcal S(t;m_i,q_i).
$$

Both $g_i$ and $U$ are continuous. If $g_i(r)>U(r)$ at an interior type $r\in(0,1)$, the inequality would persist on a nondegenerate interval of true types. That would contradict almost-everywhere domination under the uniform prior.

Therefore, for each fixed altered lottery satisfying the domination condition,

$$
g_i(r)\le U(r)
\qquad(r\in(0,1)).
$$

In particular, this inequality holds at the interior simulated type $s$.

For almost every simulated type $s$, its original plan maximizes the envelope. The complementary moment identities give

$$
\begin{aligned}
\frac{g_1(s)+g_2(s)}2
&=\mathcal S(s;m(s),q(s))\\
&=U(s).
\end{aligned}
$$

Both terms being averaged are weakly below $U(s)$. Hence both equal $U(s)$.

Each tying affine function supplies a global supporting line of $U$ at $s$.

To verify the global assertion, suppose a tying line $g_i$ exceeded $U$ somewhere outside $[0,1]$. Convexity of $U$, together with equality at $s$, would then imply $g_i>U$ at points between that location and $s$ arbitrarily close to $s$. This contradicts domination on the interior of the state interval.

It follows that $2m_1$, $2m_2$ and $2m(s)$ are supporting slopes of the same convex function at $s$.

The supporting slope of the root envelope is unique for almost every $s$ under the uniform prior. Thus

$$
m_1=m_2=m(s)
$$

for almost every simulated type $s$.

The use of the root envelope is important. Conditional state distributions later in the conversation can have atoms. The argument requires no almost-everywhere differentiability under those posterior laws.

#### Identifying the forecast

We have established that for the fixed rejection event $D$,

$$
E_s^D[A]=E_s[A]
$$

for almost every simulated type $s$.

Combining this with the redraw payoff formula and integrating over $s$ gives

$$
E[\mathbf1_D(M_n-A)]=0.
$$

Since $D\in\mathcal F_n^+$,

$$
E[\mathbf1_D A]
=
E[\mathbf1_D N_n].
$$

Consequently,

$$
E[\mathbf1_D(M_n-N_n)]=0.
$$

This reasoning applies separately to every event $D\in\mathcal F_n^+$. Both $M_n$ and $N_n$ are measurable with respect to that information field.

Testing the events

$$
\{M_n>N_n\},
\qquad
\{M_n<N_n\}
$$

therefore yields

$$
N_n=M_n
\quad\text{almost surely}.
$$

This proves Lemma 4. $\square$

The economic implication is subtle. A sender message may reveal information about the state to the receiver. Conditional on the state and preceding public transcript, however, the particular sender message drawn cannot change the forecast of the terminal action.

### 5.5. Endpoint averaging and the terminal separator

**Lemma 5.** For every real cutoff $x$, there exists a sequence of $\mathcal H_n$-measurable public variables $Z_n$ satisfying

$$
0\le Z_n\le1
\quad\text{almost surely},
$$

$$
\begin{aligned}
T<x&\implies M_n\le Z_n,\\
T\ge x&\implies Z_n\le M_n
\end{aligned}
\quad\text{almost surely},
$$

and

$$
E[Z_n\mid T]=z
$$

for a constant $z$ independent of $n$.

The variables may be chosen to satisfy the exact freezing condition

$$
Z_{n+1}(w)=Z_n(w)
\qquad(w\in S_n).
$$

The terminal selection $Z(w)=Z_{\tau(w)}(w)$ then satisfies the public separation property (7)–(8).

#### Separating intervals

Fix a cutoff $x$.

At a public posterior $\rho$ under which a continuation mean $M$ is ordered by the state, define

$$
\ell=
\operatorname*{ess\,sup}_{T<x}M,
\qquad
u=
\operatorname*{ess\,inf}_{T\ge x}M.
$$

For an absent lower group, use $\ell=0$. For an absent upper group, use $u=1$.

The ordering established in Lemma 2 implies

$$
0\le\ell\le u\le1.
$$

The nested almost-everywhere form of ordering suffices. For almost every lower-state play, its mean action is weakly below the mean action of almost every upper-state play. Taking the two essential extrema gives the interval inequality.

The endpoints are measurable functions of the public observation. For example, for a unit-valued version of $M$, an upper-bound comparison defining $\ell$ can be expressed through a posterior probability,

$$
\ell\le a
\quad\Longleftrightarrow\quad
\rho(T<x,\ M>a)=0
\qquad(a\in[0,1]).
$$

The formal endpoint definitions use clipping and reflection to keep these constructions well defined even at exceptional histories.

More precisely, the upper endpoint of a variable $Y$ on a group $D$ is constructed as

$$
\inf\left\{
a\ge0:
\min\{Y,1\}\le a
\quad \rho\text{-a.s. on }D
\right\}.
$$

The lower endpoint is obtained by applying the upper-endpoint construction to $1-Y$ and subtracting the result from one.

For unit-valued variables under the relevant posterior, these definitions agree with the stated essential extrema and empty-group conventions.

A publicly measurable variable that lies in $[\ell,u]$ almost surely separates the corresponding lower and upper continuation means.

Conversely, a publicly measurable variable taking values in $[0,1]$ almost surely and satisfying the separation inequalities lies in $[\ell,u]$ almost surely. This follows by conditioning the inequalities on the public observation and using the fact that the posterior fixes the public variable.

The unit bounds in this converse matter when a group is absent. For example, if $M=1/2$ almost surely and the upper group has zero probability, then $Z=2$ satisfies both separation inequalities almost surely. It lies outside the interval $[1/2,1]$.

The separator constructed below satisfies the unit bounds throughout.

#### Initialization and sender disclosure

At the root, take

$$
z=\operatorname*{ess\,sup}_{T<x}M_0
$$

with the same empty-group convention, and initialize

$$
Z_0=z.
$$

Then $Z_0$ separates the two groups' opening forecasts and has constant conditional mean given the state.

Suppose inductively that $Z_n$ is $\mathcal H_n$-measurable, takes values in $[0,1]$ almost surely, and satisfies

$$
\begin{aligned}
T<x&\implies M_n\le Z_n,\\
T\ge x&\implies Z_n\le M_n,
\end{aligned}
$$

together with

$$
E[Z_n\mid T]=z.
$$

Disclose the sender's message for conditioning. By (9), $M_n$ remains the conditional forecast of the action after this disclosure.

The existing separator therefore remains valid under the intermediate public posterior. In particular, if $\ell,u$ now denote its endpoints formed from $M_n$,

$$
\ell\le Z_n\le u
\quad\text{almost surely}.
$$

#### Receiver disclosure and endpoint averaging

Next disclose the receiver's simultaneous reply.

The intermediate public information is $\mathcal H_n^+$, and the resulting public information is $\mathcal H_{n+1}$.

Let $\ell',u'$ denote the new endpoints formed from $M_{n+1}$. The required identities are

$$
\boxed{
\begin{aligned}
E[\ell'\mid\mathcal H_n^+]&=\ell,\\
E[u'\mid\mathcal H_n^+]&=u.
\end{aligned}
}
\tag{10}
$$

Essential extrema generally do not commute with averaging. These identities depend on both the ordering of the continuation means and preservation of the state distribution during receiver disclosure.

#### A finite-state illustration

Consider an intermediate posterior with three equally likely state ranks and two equally likely receiver replies. Suppose the reply is independent of the state under this posterior.

The following ordered continuation means illustrate the averaging argument.

| State rank | Reply 1 | Reply 2 | Before reply |
|---|---:|---:|---:|
| Low | $1/3$ | $1/6$ | $1/4$ |
| Middle | $1/3$ | $2/3$ | $1/2$ |
| High | $5/6$ | $2/3$ | $3/4$ |

Each row's last entry is the average of its first two entries. Each column is nondecreasing in the state rank.

For a cutoff between the middle and high states, the lower-group endpoint after either reply is determined by the middle state. Its average is

$$
\frac12\left(\frac13+\frac23\right)=\frac12.
$$

This equals the lower-group endpoint before the reply.

The upper-group endpoint is determined by the high state, and

$$
\frac12\left(\frac56+\frac23\right)=\frac34.
$$

Again, this equals the corresponding endpoint before the reply.

The example illustrates the endpoint calculation alone. It makes no claim that these continuation means satisfy the complete sender incentive conditions.

With a continuous or mixed posterior, the extremal state rank of a group need not carry positive probability. The general proof replaces the extremal state by a common sequence of positive-probability state cells approaching that rank.

#### Conditional mixture and state-event identities

Fix an intermediate public posterior $\rho$ satisfying the relevant conditional laws. Write $\rho_v$ for the refined public posterior after receiver disclosure, indexed by the realized play $v$.

The conditional tower property gives the mixture representation

$$
\rho=\int\rho_v\,\rho(dv)
$$

in the sense of integrals.

Receiver disclosure preserves the state distribution. Thus, for every state event $C\in\sigma(T)$,

$$
\rho_v(C)=\rho(C)
\quad\text{for }\rho\text{-almost every }v.
$$

The two forecast identities also give

$$
\int_C M_{n+1}\,d\rho
=
\int_C A\,d\rho
=
\int_C M_n\,d\rho.
$$

The first equality uses the forecast at the next opening. The second uses forecast invariance after the sender disclosure.

The quantifier order in the last assertion is important. We need

$$
\begin{gathered}
\text{for almost every intermediate posterior }\rho,\\
\text{for every }C\in\sigma(T),\\
\int_C M_{n+1}\,d\rho=\int_C M_n\,d\rho.
\end{gathered}
$$

The cells used below will be selected after fixing $\rho$.

The simultaneous statement follows from state pinning. Consider either of the two refined observations

$$
\mathcal F_n^+,\qquad \mathcal F_{n+1},
$$

and let $M$ be the corresponding action forecast, respectively $M_n$ or $M_{n+1}$.

The refined posterior fixes the state and its own measurable forecast almost surely. On the same full-measure set, its expectation of $A$ equals the forecast.

Writing the refined posterior as $\Lambda_v$, for every Borel set $D\subseteq\mathbb R$, state pinning gives

$$
\begin{aligned}
\int\mathbf1_{\{T\in D\}}A\,d\Lambda_v
&=\mathbf1_{\{T(v)\in D\}}\int A\,d\Lambda_v\\
&=\mathbf1_{\{T(v)\in D\}}M(v)\\
&=\int\mathbf1_{\{T\in D\}}M\,d\Lambda_v.
\end{aligned}
$$

The same realization of state pinning works for every Borel $D$. Thus the full-measure set on which this identity holds is independent of the choice of state event.

Transfer this common property to almost every intermediate posterior and apply the corresponding tower law. Doing so for both refined observations yields the required simultaneous identity between $M_n$ and $M_{n+1}$.

#### Averaging over state cells

For any state event $C$ with positive posterior mass, define its cell average by

$$
\operatorname{Av}_{\rho,C}(Y)
=
\frac{1}{\rho(C)}\int_C Y\,d\rho.
$$

The preceding identities imply

$$
\begin{aligned}
&\int
\operatorname{Av}_{\rho_v,C}(M_{n+1})
\,\rho(dv)\\
&\quad=
\int
\frac{1}{\rho_v(C)}
\int_C M_{n+1}\,d\rho_v
\,\rho(dv)\\
&\quad=
\frac{1}{\rho(C)}
\int_C M_{n+1}\,d\rho\\
&\quad=
\frac{1}{\rho(C)}
\int_C M_n\,d\rho\\
&\quad=
\operatorname{Av}_{\rho,C}(M_n).
\end{aligned}
$$

The integrand in the first line may be given an arbitrary value at exceptional $v$ for which $\rho_v(C)=0$.

This linear averaging identity is the foundation of (10).

#### Recovering essential endpoints from ordered cell averages

Consider first the lower group

$$
D_-=\{T<x\}.
$$

If $\rho(D_-)=0$, its probability remains zero after almost every receiver disclosure. Both corresponding lower-group essential suprema are zero by convention.

Suppose instead that $\rho(D_-)>0$, and define

$$
r_*=\operatorname*{ess\,sup}_{D_-}T.
$$

Choose a sequence of positive-probability state events $C_j\subseteq D_-$ as follows.

- If the essential supremum $r_*$ is itself an atom of the group's state distribution, take

  $$
  C_j=D_-\cap\{T=r_*\}
  $$

  for every $j$.

- Otherwise, take the shrinking upper tails

  $$
  C_j=
  D_-\cap
  \left\{T>r_*-\frac1{j+1}\right\}.
  $$

The distinction is important. A posterior can possess a highest atom while still having a continuous component extending above that atom. The first construction requires an atom at the essential supremum of the group's state rank.

The selected cells have a common ordering property. For almost every member $w$ of $D_-$, every sufficiently late cell consists of states at least as high as that member,

$$
\exists N,\quad
\forall j\ge N,\quad
\forall w'\in C_j,\qquad
T(w)\le T(w').
$$

Consider any unit-valued continuation mean $Y$ ordered by $T$ under $\rho$ in the nested almost-everywhere sense of Lemma 2. Let

$$
a_*=\operatorname*{ess\,sup}_{D_-}Y.
$$

For every $\eta>0$, a positive-probability subset of $D_-$ satisfies

$$
Y>a_*-\eta.
$$

Choose a member $w$ of this subset for which the eventual rank-ordering property holds and for which the comparison with $Y(w')$ is valid for $\rho$-almost every $w'$.

All sufficiently late cells then have $Y\ge a_*-\eta$ almost surely, while $Y\le a_*$ almost surely throughout $D_-$.

Therefore,

$$
\operatorname{Av}_{\rho,C_j}(Y)
\longrightarrow a_*.
$$

The cells were selected using the state rank and group alone. They work for every such ordered continuation mean.

We must also establish that the same sequence works under almost every refined posterior.

Preservation of the state distribution gives

$$
\rho_v(C_j)=\rho(C_j)>0
$$

simultaneously for all $j$, for $\rho$-almost every $v$, because the sequence is countable.

In addition, the eventual rank-ordering property of the cells holds $\rho$-almost surely. The mixture representation transfers that full-measure property to almost every component $\rho_v$.

Thus the same sequence retains both its positive-mass and eventual rank-ordering properties under almost every refined posterior.

Accordingly,

$$
\operatorname{Av}_{\rho,C_j}(M_n)
\longrightarrow\ell,
$$

and

$$
\operatorname{Av}_{\rho_v,C_j}(M_{n+1})
\longrightarrow\ell'(v)
$$

for almost every $v$.

All these averages lie in $[0,1]$ almost surely. Bounded convergence applied to the cell-average identity gives

$$
\int\ell'(v)\,\rho(dv)=\ell.
$$

This proves the first identity in (10).

For the second identity, apply the same argument to the upper group $\{T\ge x\}$, using the reflected rank $1-T$ and reflected continuation mean $1-M$.

The essential supremum of the reflected mean determines the essential infimum of the original mean. The empty-group convention is preserved by reflection.

#### Measurable interpolation

Define the intermediate publicly measurable weight everywhere on the play space by

$$
\boxed{
\alpha=
\begin{cases}
\dfrac{Z_n-\ell}{u-\ell},&\ell<u,\\[6pt]
0,&\ell\ge u.
\end{cases}
}
$$

The second case includes exceptional histories at which the endpoint ordering may fail. It also covers the degenerate interval $\ell=u$.

Since

$$
\ell\le Z_n\le u
\quad\text{almost surely},
$$

we have

$$
0\le\alpha\le1,
\qquad
Z_n=(1-\alpha)\ell+\alpha u
\quad\text{almost surely}.
$$

The formal construction uses total real division in the definition of `fraction`. It gives the same weight on the full-measure set where $\ell\le Z_n\le u$, including the zero-weight convention when $\ell=u$.

After observing the receiver reply, form

$$
\widetilde Z_{n+1}
=
(1-\alpha)\ell'+\alpha u'.
$$

This variable is $\mathcal H_{n+1}$-measurable and belongs to the new interval $[\ell',u']$ almost surely. It therefore separates the next opening forecasts.

By (10),

$$
\begin{aligned}
E[\widetilde Z_{n+1}\mid\mathcal H_n^+]
&=(1-\alpha)\ell+\alpha u\\
&=Z_n.
\end{aligned}
$$

#### Preservation of the conditional mean across states

Preservation of the state distribution gives an additional identity. For every Borel set of states $C$,

$$
\begin{aligned}
&E[\mathbf1_{\{T\in C\}}\widetilde Z_{n+1}
\mid\mathcal H_n^+]\\
&\quad=
E\!\left[
P(T\in C\mid\mathcal H_{n+1})
\widetilde Z_{n+1}
\mid\mathcal H_n^+
\right]\\
&\quad=
P(T\in C\mid\mathcal H_n^+)
E[\widetilde Z_{n+1}\mid\mathcal H_n^+]\\
&\quad=
P(T\in C\mid\mathcal H_n^+)Z_n.
\end{aligned}
$$

Taking unconditional expectations yields

$$
E[\mathbf1_{\{T\in C\}}\widetilde Z_{n+1}]
=
E[\mathbf1_{\{T\in C\}}Z_n].
$$

Thus the update preserves the integral of the separator on every state event.

This additional property is essential. Preservation of the unconditional mean alone would be insufficient for the welfare comparison.

#### Freezing after stopping

On the public event $S_n$, the terminal action is already determined by the public transcript in the sense established in Lemma 1. Since the stopped events are increasing,

$$
M_n=M_{n+1}=A
\quad\text{almost surely on }S_n.
$$

Define the actual update by

$$
Z_{n+1}=
\begin{cases}
Z_n,&\text{on }S_n,\\
\widetilde Z_{n+1},&\text{otherwise}.
\end{cases}
$$

Because $S_n$ is publicly observable before the receiver disclosure, this modification preserves the separation inequalities and gives

$$
E[Z_{n+1}\mid\mathcal H_n^+]=Z_n.
$$

Applying the same state-event calculation to the frozen update gives

$$
E[\mathbf1_{\{T\in C\}}Z_{n+1}]
=
E[\mathbf1_{\{T\in C\}}Z_n]
$$

for every Borel state event $C$.

By disintegration and uniqueness of integrable functions from their integrals on all measurable events,

$$
E[Z_{n+1}\mid T=t]
=
E[Z_n\mid T=t]
\quad\text{for almost every }t.
$$

Inductively,

$$
E[Z_n\mid T]=z
$$

for every $n$.

The sequence remains in $[0,1]$ almost surely. The update also satisfies the exact freezing condition

$$
Z_{n+1}(w)=Z_n(w)
\qquad(w\in S_n).
$$

#### Passing to the terminal date

Define

$$
Z(w)=Z_{\tau(w)}(w).
$$

Public measurability of the supplied index and the finite-date variables makes $Z$ publicly observable. Indeed, for every Borel set $B$,

$$
\{Z\in B\}
=
\bigcup_{n\ge0}
\left(\{\tau=n\}\cap\{Z_n\in B\}\right)
\in\mathcal H_\infty.
$$

For almost every equilibrium play $w$, the supplied stopping condition gives

$$
w\in S_{\tau(w)}.
$$

Since the stopped events are increasing and the update freezes on each of them,

$$
Z_n(w)=Z_{\tau(w)}(w)
\qquad(n\ge\tau(w)).
$$

Thus $Z_n\to Z$ almost surely.

The state disintegration transfers this convergence and the unit bounds to almost every conditional state law. Countability permits the finite-date conditional mean identities to hold simultaneously under almost every such law.

Bounded convergence then gives

$$
E[Z\mid T=t]=z
\quad\text{for almost every }t.
$$

At the selected stopping date, the continuation forecast equals the realized public action almost surely. Consequently,

$$
T<x\implies A\le Z,
\qquad
T\ge x\implies Z\le A
$$

almost surely.

Since $A=A^0$ almost surely, the same inequalities hold for the original action.

This proves Lemma 5 and the public separation property (7)–(8). $\square$

The argument uses almost-sure termination and bounded convergence. It imposes no bound on expected duration.

## 6. Why public separation rules out near-optimal welfare

It remains to show that the separation property is incompatible with sufficiently small departures from the mediated optimum.

The proof uses two cutoffs. A lower cutoff forces approximate pooling of low types. An upper cutoff then produces a weighted integral whose required magnitude contradicts receiver calibration.

We first establish estimates shared by the exact and quantitative arguments. This allows the exact-attainment obstruction to be seen before introducing the tolerances needed for the uniform welfare gap.

Throughout this section, $A$ is the public action version constructed in Lemma 1, and $U$ is the envelope constructed from its conditional lotteries. All expected losses coincide with those of the original conversation.

### 6.1. Two general cutoff estimates

Define the conditional mean-square deviation from $b$ by

$$
e(t)=E[(A-b)^2\mid T=t]
=q(t)-2bm(t)+b^2.
$$

This is the expected squared distance from the lowest sender type's ideal action, conditional on state $t$.

#### The lower-cutoff estimate

Fix $y\in(0,b)$. Let $Z_y$ be a separator for cutoff $y$, with constant conditional mean $z_y$.

Separation gives

$$
m(t)\le z_y
\quad\text{for almost every }t<y.
$$

On the terminally observable event

$$
\{A<Z_y\},
$$

separation implies $T<y$ almost surely.

Since the receiver chooses the conditional expectation of the state, it follows that

$$
A\le y
\quad\text{almost surely on }\{A<Z_y\}.
$$

Equivalently, apply calibration to the observable event $\{A<Z_y,\ A>y\}$, on which the prediction error would have a strictly positive sign.

When $A<Z_y$, we consequently have

$$
(A-b)^2\ge(b-y)^2,
\qquad
Z_y-A\le1.
$$

When $A\ge Z_y$, the difference $Z_y-A$ is nonpositive.

Combining the two cases gives

$$
(b-y)^2(Z_y-A)\le(A-b)^2
\quad\text{almost surely}.
$$

Conditioning on the state yields

$$
\boxed{
\begin{aligned}
m(t)&\le z_y,\\
(b-y)^2(z_y-m(t))&\le e(t)
\end{aligned}
}
\quad\text{for almost every }t<y.
\tag{11}
$$

#### The upper-cutoff estimate

Fix any $x\in(0,1)$, and suppose a constant $z$ satisfies

$$
m(t)\le z
\quad\text{for almost every }t<x.
$$

In particular, this condition holds for the conditional mean of a separator for cutoff $x$.

Set

$$
r=\frac{1+x}{2}.
$$

Choose a supporting slope $2a_r$ of $U$ at $r$. At almost every equilibrium type $t$, the selected plan also supplies a supporting slope $2m(t)$.

Ordering of supporting slopes gives

$$
(t-r)(m(t)-a_r)\ge0.
$$

Consequently,

$$
\begin{aligned}
\int_x^1(t-r)m(t)\,dt
&\ge a_r\int_x^1(t-r)\,dt\\
&=0,
\end{aligned}
$$

because $r$ is the midpoint of $[x,1]$.

On the lower interval, $t-r\le0$ and $m(t)\le z$ almost everywhere. Hence

$$
\begin{aligned}
\int_0^x(t-r)m(t)\,dt
&\ge z\int_0^x(t-r)\,dt\\
&=-\frac{xz}{2}.
\end{aligned}
$$

Adding and using calibration gives

$$
Q-\frac{1+x}{4}\ge-\frac{xz}{2}.
$$

The envelope identity and its quadratic upper bound imply

$$
3Q\le1-b+b^2.
$$

Therefore,

$$
\begin{aligned}
x(z-b)
&\ge
\frac{1+x}{2}-2Q-bx\\
&\ge
\frac{1+x}{2}
-\frac{2(1-b+b^2)}3-bx\\
&=
\left(\frac12-b\right)(x-c).
\end{aligned}
$$

We have established

$$
\boxed{
x(z-b)\ge
\left(\frac12-b\right)(x-c).
}
\tag{12}
$$

Whenever $x>c$, the separating level must exceed $b$ by a quantitatively positive amount.

#### The weighted receiver identity

For a separator $Z$ at cutoff $x$, with constant conditional mean $z$, define

$$
I_x=\int_0^x(b-t)(z-m(t))\,dt.
$$

Use the observable weight

$$
Y_x=(Z-A)_+,
$$

where $v_+=\max\{v,0\}$.

Separation implies

$$
Y_x=
\begin{cases}
Z-A,&T<x,\\
0,&T\ge x
\end{cases}
\quad\text{almost surely}.
$$

Disintegrating over the state and using $E[Z\mid T=t]=z$ almost everywhere gives

$$
\begin{aligned}
E[(b-T)Y_x]
&=\int_0^x(b-t)E[Z-A\mid T=t]\,dt\\
&=\int_0^x(b-t)(z-m(t))\,dt\\
&=I_x.
\end{aligned}
$$

Receiver calibration then yields

$$
\boxed{
I_x=E[(b-T)Y_x]=E[(b-A)Y_x].
}
\tag{13}
$$

The two expressions for $I_x$ connect the sender's conditional action means to an observable receiver deviation.

### 6.2. Why exact attainment is impossible

Suppose first that a conversation attained the mediated optimum,

$$
L_R=L_R^*.
$$

By the welfare identity (6),

$$
U(0)=b^2.
$$

Let $2a$ be a supporting slope of $U$ at zero. The global supporting-line property gives

$$
U(s)\ge b^2+2as
\qquad(s\in\mathbb R).
$$

Evaluate this inequality and the quadratic upper bound (4) at $s=a-b$. We obtain

$$
b^2+2a(a-b)\le a^2,
$$

so

$$
(a-b)^2\le0.
$$

Thus $a=b$, and

$$
U(t)\ge b^2+2bt.
$$

At almost every equilibrium type,

$$
2(t+b)m(t)-q(t)\ge b^2+2bt.
$$

Using $q(t)\ge m(t)^2$ yields

$$
b\le m(t)\le b+2t.
$$

The same score inequality gives

$$
\boxed{
0\le e(t)\le2t(m(t)-b)\le4t^2.
}
\tag{14}
$$

#### Exact pooling below $b$

Fix any $y\in(0,b)$. Combining (11) and (14), for almost every $t<y$,

$$
(b-y)^2(z_y-m(t))\le4t^2.
$$

Since $m(t)\le b+2t$,

$$
z_y
\le
b+2t+\frac{4t^2}{(b-y)^2}.
$$

There are arbitrarily small positive types satisfying these almost-everywhere inequalities. Letting such types approach zero gives

$$
z_y\le b.
$$

But $m(t)\le z_y$ for almost every $t<y$, while $m(t)\ge b$ almost everywhere. Therefore,

$$
m(t)=b
\quad\text{for almost every }t<y.
$$

Choose a countable sequence $y_j\uparrow b$. Combining these conclusions gives

$$
m(t)=b
\quad\text{for almost every }t<b.
$$

Equation (14) now implies

$$
e(t)=0
\quad\text{for almost every }t<b.
$$

Since a nonnegative random variable with expectation zero vanishes almost surely, disintegration gives

$$
\boxed{
T<b\implies A=b
\quad\text{almost surely}.
}
\tag{15}
$$

#### Receiver optimality extends the lower action bound

Consider the observable event $\{A<b\}$. By (15), this event can occur only when $T\ge b$, up to a null set.

On that event,

$$
A<b\le T.
$$

Calibration against its indicator rules out a strictly negative prediction error on an event of positive probability. Hence

$$
\boxed{A\ge b\quad\text{almost surely}.}
\tag{16}
$$

#### The upper-cutoff contradiction

Choose

$$
x=\frac{1+4b}{6}.
$$

The bias restriction gives

$$
b<x<2b,
\qquad
c<x,
\qquad
0<x<1.
$$

Let $Z$ be the separator for cutoff $x$, with conditional mean $z$.

Equation (12) implies $z>b$.

Consider the weighted integral

$$
I_x=\int_0^x(b-t)(z-m(t))\,dt.
$$

For $t<b$, exact pooling gives $m(t)=b$ almost everywhere. For $t\ge b$, the inequality $m(t)\ge b$ and the nonpositive factor $b-t$ give

$$
(b-t)(z-m(t))
\ge
(b-t)(z-b).
$$

Consequently,

$$
\begin{aligned}
I_x
&\ge
\int_0^x(b-t)(z-b)\,dt\\
&=
x\left(b-\frac x2\right)(z-b)\\
&>0,
\end{aligned}
$$

because $x<2b$ and $z>b$.

On the other hand, (13) and (16) imply

$$
I_x=E[(b-A)(Z-A)_+]\le0.
$$

This is a contradiction.

Exact optimal mediation is therefore unattainable.

The supplied Lean source expresses this obstruction through a dichotomy concerning lower and upper cutoffs. The argument above presents its implications by imposing the separators successively. The quantitative proof will show that the contradiction survives sufficiently small welfare losses.

### 6.3. Choosing a uniform positive tolerance

Retain the cutoff

$$
x=\frac{1+4b}{6}
$$

and define

$$
\kappa=
\left(b-\frac x2\right)
\left(\frac12-b\right)(x-c).
$$

As before,

$$
b<x<2b,
\qquad
c<x,
$$

so $\kappa>0$.

Choose

$$
\delta=\min\left\{\frac b2,\frac{\kappa}{4}\right\},
\qquad
d=\frac{\delta^3}{9}.
$$

These choices ensure

$$
\begin{gathered}
0<\delta<b,
\qquad
0<d\le1,\\
3\delta<\kappa,\qquad
3d\le\delta,\qquad
4d\le\delta^2,\qquad
9d\le\delta^3.
\end{gathered}
\tag{17}
$$

Indeed, $\delta\le\kappa/4$ gives the strict margin $3\delta<\kappa$. The remaining smallness inequalities follow from $0<\delta<1$ and $d=\delta^3/9$.

Suppose, toward a contradiction, that a conversation satisfies

$$
L_R\le L_R^*+\frac{d^2}{3}.
$$

By the welfare identity (6),

$$
\boxed{U(0)\ge b^2-d^2.}
\tag{18}
$$

### 6.4. Near-optimality forces approximate pooling of low types

Let $2a$ be a supporting slope of $U$ at zero.

Such a supporting slope exists because $U$ is a finite convex function on $\mathbb R$. The menu slope bounds imply $a\in[0,1]$.

For every real $s$,

$$
U(s)\ge U(0)+2as.
$$

Evaluate the supporting line and the quadratic upper bound (4) at $s=a-b$. This argument may involve a negative value of $s$, which is why the envelope was defined globally.

Using (18),

$$
b^2-d^2+2a(a-b)
\le
U(a-b)
\le
a^2.
$$

Rearranging gives

$$
(a-b)^2\le d^2.
$$

In particular, $a\ge b-d$, so

$$
U(t)\ge b^2-d^2+2t(b-d)
\qquad(t\ge0).
$$

For almost every equilibrium type $t$,

$$
2(t+b)m(t)-q(t)
\ge
b^2-d^2+2t(b-d).
$$

Since $q(t)\ge m(t)^2$, it follows that

$$
(m(t)-b+d)(m(t)-b-2t-d)\le0.
$$

Therefore,

$$
\boxed{
b-d\le m(t)\le b+2t+d
}
\quad\text{a.e.}
\tag{19}
$$

Recall that

$$
e(t)=q(t)-2bm(t)+b^2.
$$

The same score inequality gives

$$
\boxed{
\begin{aligned}
e(t)
&\le d^2+2t(m(t)-b+d)\\
&\le(2t+d)^2
\end{aligned}
}
\quad\text{a.e.}
\tag{20}
$$

The second inequality uses the upper bound in (19).

#### Applying the lower separator

Set

$$
y=b-\delta.
$$

Let $Z_y$ be the separator for cutoff $y$, with constant conditional mean $z_y$.

Equation (11) gives

$$
\delta^2(z_y-m(t))\le e(t)
\quad\text{for almost every }t<y.
\tag{21}
$$

Choose a positive type

$$
0<t<\min\{y,d/2\}
$$

satisfying all the relevant almost-everywhere inequalities. Such a type exists because this interval has positive prior probability.

Equations (19)–(21) imply

$$
m(t)\le b+2d
$$

and

$$
\delta^2(z_y-m(t))
\le4d^2
\le\delta^2d,
$$

where the last inequality uses (17).

Thus

$$
z_y\le m(t)+d\le b+3d.
$$

Separation also gives

$$
m(t)\le z_y
\quad\text{for almost every }t<y.
$$

Consequently, below $y$,

$$
m(t)\le b+3d\le b+\delta
\quad\text{a.e.}
$$

Substituting the sharper bound $m(t)\le b+3d$ into the first inequality of (20) gives

$$
\begin{aligned}
e(t)
&\le d^2+2t(m(t)-b+d)\\
&\le d^2+8td\\
&\le9d\\
&\le\delta^3.
\end{aligned}
$$

Here $0\le t\le1$ and $d\le1$.

Collecting the estimates,

$$
\boxed{
\begin{aligned}
b-\delta\le m(t)&\le1
&&\text{a.e.},\\
m(t)&\le b+\delta
&&\text{for a.e. }t<b-\delta,\\
e(t)&\le\delta^3
&&\text{for a.e. }t<b-\delta.
\end{aligned}
}
\tag{22}
$$

Near-optimal negotiation would therefore have to concentrate the actions of almost all low types tightly around $b$.

### 6.5. The upper cutoff requires a substantial weighted difference

Use the separator $Z$ for the previously chosen cutoff $x$, with conditional mean $z$.

For almost every $t<x$, separation implies

$$
m(t)\le z.
$$

The upper-cutoff estimate (12) consequently gives

$$
x(z-b)\ge
\left(\frac12-b\right)(x-c).
\tag{23}
$$

Consider the weighted integral

$$
I_x=\int_0^x(b-t)(z-m(t))\,dt.
$$

The estimates in (22) imply

$$
(b-t)(m(t)-b)\le\delta
\quad\text{a.e.}
$$

There are three cases.

- If $t<b-\delta$, approximate pooling gives $m(t)-b\le\delta$, while $0\le b-t\le1$.
- If $b-\delta\le t\le b$, the factor $b-t$ is at most $\delta$, while $m(t)-b\le1$.
- If $t>b$, the lower bound $m(t)\ge b-\delta$ gives

  $$
  (b-t)(m(t)-b)
  =(t-b)(b-m(t))
  \le\delta.
  $$

Consequently,

$$
\begin{aligned}
I_x
&=
\int_0^x(b-t)(z-b)\,dt\\
&\qquad-
\int_0^x(b-t)(m(t)-b)\,dt\\
&\ge
x\left(b-\frac x2\right)(z-b)-x\delta\\
&\ge
x\left(b-\frac x2\right)(z-b)-\delta.
\end{aligned}
$$

Because $x<2b$, the coefficient $b-x/2$ is positive. Applying (23) therefore gives

$$
\boxed{
\begin{aligned}
I_x
&\ge
\left(b-\frac x2\right)
\left(\frac12-b\right)(x-c)-\delta\\
&=\kappa-\delta\\
&>2\delta.
\end{aligned}
}
\tag{24}
$$

The final strict inequality follows from $3\delta<\kappa$.

### 6.6. Receiver optimality imposes the opposite bound

Define the observable action shortfall

$$
W=(b-\delta-A)_+.
$$

The elementary inequality

$$
\delta W\le(A-b)^2
$$

holds pointwise.

For almost every $t<b-\delta$, (22) therefore gives

$$
\delta E[W\mid T=t]\le\delta^3,
$$

and hence

$$
E[W\mid T=t]\le\delta^2.
$$

Integrating over the lower interval,

$$
E[\mathbf1_{\{T<b-\delta\}}W]\le\delta^2.
$$

We now extend this bound to the entire action distribution.

Apply receiver calibration (1) with the observable weight $W$. Since

$$
(b-\delta-A)W=W^2,
$$

we obtain

$$
\begin{aligned}
E[W^2]
&=E[(b-\delta-A)W]\\
&=E[(b-\delta-T)W]\\
&\le E[\mathbf1_{\{T<b-\delta\}}W]\\
&\le\delta^2.
\end{aligned}
$$

The inequality uses $W\ge0$, together with $b-\delta-T\le1$ on the lower group and $b-\delta-T\le0$ on its complement.

By the second-moment inequality,

$$
E[W]\le\sqrt{E[W^2]}\le\delta.
$$

Finally, recall the observable weight

$$
Y_x=(Z-A)_+\in[0,1]
\quad\text{almost surely}.
$$

By (13),

$$
I_x=E[(b-A)Y_x].
$$

The pointwise inequality

$$
b-A\le\delta+(b-\delta-A)_+
$$

and the bounds on $Y_x$ imply

$$
(b-A)Y_x\le\delta+W.
$$

Consequently,

$$
\begin{aligned}
I_x
&=E[(b-A)Y_x]\\
&\le E[\delta+W]\\
&\le2\delta.
\end{aligned}
$$

Thus

$$
\boxed{I_x\le2\delta.}
\tag{25}
$$

Equations (24) and (25) contradict one another.

### 6.7. The uniform welfare gap

The contradiction rules out

$$
L_R\le L_R^*+\frac{d^2}{3}.
$$

Every conversation satisfying the specified conditions consequently obeys

$$
L_R>L_R^*+\frac{d^2}{3}.
$$

Using (3),

$$
L_S>L_S^*+\frac{d^2}{3}
$$

as well.

The explicit positive constant obtained by the argument is

$$
\boxed{
\varepsilon(b)=\frac{d^2}{3}
=\frac{\delta^6}{243}>0,
}
$$

where

$$
\begin{aligned}
c&=\frac{1-2b}{3},\\
x&=\frac{1+4b}{6},\\
\kappa&=\left(b-\frac x2\right)
\left(\frac12-b\right)(x-c),\\
\delta&=\min\left\{\frac b2,\frac{\kappa}{4}\right\}.
\end{aligned}
$$

All these quantities depend exclusively on the bias. Their construction precedes the choice of probability space, private information, conversation protocol and stopping distribution.

Since all optimal mediated rules have the same expected losses, the comparison holds against every optimal mediated rule.

This establishes the welfare-gap assertion of the theorem. $\square$

## 7. An illustrative example and nonemptiness

Take $b=1/4$.

The optimal mediated rule has

$$
c=\frac16,
\qquad
H=\frac7{12},
\qquad
p=\frac9{10}.
$$

Reports below $1/6$ generate action $1/4$ with certainty. Reports at or above $1/6$ generate action $7/12$ with probability $9/10$ and action $1/4$ otherwise.

The resulting expected losses are

$$
L_R^*=\frac1{16},
\qquad
L_S^*=\frac18.
$$

### 7.1. A babbling conversation

For comparison, consider a conversation consisting of one uninformative simultaneous round.

The formal example takes $\Omega=\mathbb R$ with the uniform prior restricted to $[0,1]$, and sets

$$
T(w)=w.
$$

The sender's private information is generated by the state, and the receiver's private information field is trivial.

Both message coordinates and all public transcript codes are identically zero. The public information is therefore trivial at every round.

The stopping events and index are

$$
S_0=\varnothing,\qquad
S_n=\Omega\quad(n\ge1),
\qquad
\tau(w)=1.
$$

All plays are legal.

The public posterior is the prior at every history. The state-augmented posterior at $w$ is the point mass $\delta_w$.

These observations satisfy the required mixture, pinning and tower identities. Since the receiver's private information is trivial, the auxiliary tape observations coincide with the state-augmented observations.

The private information fields are independent. They have countable determining families, obtained from the real state observation and the trivial receiver observation.

The receiver chooses the unconditional mean,

$$
A^0=\frac12.
$$

Every admissible sender alternative produces the same terminal action. Thus the sender cannot reduce its expected loss.

Every receiver alternative in this representation has a constant terminal response. Indeed, the pullback of the trivial public information field remains trivial under every measurable transformation, and the receiver has no private information to add to it.

For any constant response $a$,

$$
\int_0^1(a-t)^2\,dt
=
\frac1{12}+\left(a-\frac12\right)^2.
$$

Consequently, no receiver alternative improves on $1/2$.

The construction satisfies the specified reached-history incentive tests for every real bias $b$. It establishes nonemptiness of the conversation class.

### 7.2. Comparing expected losses

At $b=1/4$, the babbling conversation has expected losses

$$
L_R=\frac1{12},
\qquad
L_S=\frac1{12}+\frac1{16}
=\frac7{48}.
$$

The comparison is summarized below.

| Outcome | Receiver loss | Sender loss |
|---|---:|---:|
| Optimal mediation | $1/16$ | $1/8$ |
| Babbling conversation | $1/12$ | $7/48$ |
| Difference | $1/48$ | $1/48$ |

For this bias, the quantitative proof chooses

$$
x=\frac13,
\qquad
\kappa=\frac1{288},
\qquad
\delta=\frac1{1152}.
$$

The resulting explicit gap is

$$
\varepsilon(1/4)
=
\frac{1}{243\cdot1152^6}.
$$

This bound is extremely conservative. Its significance is strict positivity uniformly across the entire specified conversation class. The proof does not establish that the bound is sharp.

All calculations in this example are analytical. No simulation is involved.

## 8. Interpretation, scope and limitations

The economic distinction concerns control over randomization.

A mediator can conceal whether a low recommendation arose from a low report or from randomization following a high report. The receiver observes the recommendation and responds to the posterior it induces.

In bilateral public negotiation, the players generate their own messages. The sender can privately reconsider a tentative message before transmitting it. Incentives against that deviation, combined with the geometry of the sender's root envelope, restrict how a sender message can change the forecast of the terminal action conditional on the state.

Independent private randomization and simultaneous public communication then allow the construction of a public separator. Its conditional mean remains constant across states even as its realized value changes with the public history.

The separator survives arbitrarily long negotiation because it is bounded and eventually frozen. Almost-sure termination suffices to pass its conditional mean property to the terminal date.

The quantitative contradiction shows that the economic consequences of these restrictions persist under approximation.

Several qualifications delimit the result.

### 8.1. Measurability and representation

The formal model uses real-coded public messages and transcripts, private information fields with countable determining families, measurable singletons and coherent regular conditional probability families.

The specified observations include auxiliary conditional laws incorporating the receiver's private tape. These laws allow the proof to verify the feasibility of simulated sender policies against the receiver's actual private randomization.

The argument takes this probabilistic representation as part of the conversation specification. A general representation theorem covering every conceivable extensive-form communication game is outside its scope.

### 8.2. Equilibrium interpretation

The reached-history conditions apply at every round and almost every indexing play under the equilibrium law. This distinction matters when individual histories have probability zero.

The sender comparisons allow alternative-dependent exceptional sets of true types. The proof obtains the simultaneous comparisons it needs through countable arguments and the geometry of the envelope.

An admissible sender deviation combines several substantive requirements.

- A lottery on the supplied space of complete plays.
- A fixed simulated state in $[0,1]$.
- Preservation of the receiver's private-information marginal.
- Conditional transmission tests against the receiver's entire tape.
- Legal termination under the supplied index and bounded terminal actions.

The proof establishes that the particular imitation and redraw lotteries satisfy these requirements.

Formal receiver deviations are measurable transformations preserving the sender's private information, together with admissible terminal responses.

In an independently specified extensive-form model, a receiver may have access to counterfactual histories that lack representatives in the original play space. A separate argument would be needed to establish full correspondence between those counterfactual strategies and the transformations tested here.

For the welfare bound, the receiver requirement is considerably narrower. The proof uses the ability to keep all messages unchanged and choose an alternative terminal response. Terminal optimality against observable finite-loss actions is sufficient for the receiver's part of the argument.

The connection between conventional sender strategies and the imitation and redraw comparisons remains important for applications beyond the formal model.

The theorem does not characterize the full equilibrium correspondence or prescribe utilities for perpetual deviation paths.

### 8.3. Termination

Equilibrium play satisfies

$$
w\in S_{\tau(w)}
\quad\mu\text{-almost surely}.
$$

The formal sender and receiver deviation tests use the same supplied index evaluated on the resulting plays.

For arbitrary off-equilibrium paths, eventual termination alone may fail to imply this membership condition. The two requirements coincide when the index selects a valid stopping date on every eventually terminating path.

The particular imitation and redraw alternatives needed in the proof inherit the formal membership condition from the corresponding equilibrium laws. Hence the welfare comparison requires no additional assumption that the index behaves correctly on every counterfactual path.

The proof imposes no deterministic horizon and no finite expected-duration condition.

### 8.4. Communication technology

The derivation uses initially independent private data, simultaneous public messages, publicly determined stopping and padding after termination.

Correlated private signals, additional communication channels or different stopping arrangements require separate analysis. The proof makes no general impossibility claim for those technologies.

### 8.5. Bias range and magnitude

The argument establishes a positive gap separately for each

$$
b\in(1/8,1/2).
$$

The lower endpoint enters the quantitative construction through the requirements

$$
c<x<2b.
$$

For the chosen cutoff,

$$
x-c=\frac{8b-1}{6},
\qquad
2b-x=\frac{8b-1}{6}.
$$

Both quantities are strictly positive precisely when $b>1/8$.

The upper bias restriction ensures, among other things, that

$$
\frac12-b>0
$$

and that the chosen upper cutoff exceeds $b$.

The argument supplies neither a bias-independent positive constant nor a sharp characterization of the best attainable negotiation payoff. The endpoint cases fall outside the theorem.

### 8.6. Answer to the economic question

Under the measurable, independently randomized public communication model and formalized reached-history incentive tests studied here, **almost surely terminating negotiation cannot attain or approximate optimal mediation** for any fixed bias

$$
b\in(1/8,1/2).
$$

In particular, permitting arbitrarily long conversations, without imposing a finite expected duration, does not eliminate the strictly positive welfare gap.

Applying this conclusion to a broader formulation of bilateral cheap talk requires showing that the proposed equilibrium concept and strategy representation imply the probabilistic and incentive conditions used in the theorem.

---

## Appendix A. Correspondence with the supplied Lean source

The following declarations identify the principal formal dependencies of the exposition. Except for the final theorem `resolution`, the declarations are within the namespace `FE188`.

The appendix records the correspondence with the supplied source text. Some mathematical arguments in the exposition use standard analytical equivalents of the more elementary constructions in that source.

### A.1. Economic primitives and mediated feasibility

| Mathematical content | Lean declarations |
|---|---|
| Bias interval and uniform prior | `Bias`, `prior` |
| Quadratic losses and sender score | `receiverLoss`, `senderLoss`, `senderScore`, `senderLoss_score` |
| Direct recommendation kernel | `Recommendation` |
| Conditional and ex ante costs | `Recommendation.response`, `Recommendation.report`, `Recommendation.receiverCost`, `Recommendation.senderCost` |
| Admissible receiver responses | `Recommendation.Admissible` |
| Truthfulness and obedience | `Recommendation.Truthful`, `Recommendation.Obedient`, `Recommendation.Feasible` |
| Optimality among feasible kernels | `Recommendation.Optimal` |
| Projection and almost-sure support | `clip_saving`, `Recommendation.Obedient.support` |
| Conditional moment integrability | `Recommendation.averaged_integrable`, `Recommendation.Obedient.moments` |
| Affine calibration and sender cost | `Recommendation.Obedient.affine`, `affine_calibration`, `Recommendation.Obedient.sender_cost` |

### A.2. Binary mediation and global optimality

| Mathematical content | Lean declarations |
|---|---|
| Cutoff, high action and randomization probability | `cut`, `high`, `weight`, `prHigh` |
| Parameter bounds and high-recommendation mass | `cut_range`, `weight_range`, `high_mass` |
| Sender's report-loss calculation | `reportLoss_formula`, `truthful_binary` |
| Uniform quadratic integration | `cellCost`, `integral_cellCost`, `prior_split`, `integral_binaryCost` |
| Receiver's quadratic decomposition | `binaryCost_decomposition`, `mediated_obedience` |
| Binary recommendation kernel | `Recommendation.twoPointLaw`, `Recommendation.twoPoint`, `Recommendation.twoPoint_integral` |
| Pointwise truthfulness | `Recommendation.twoPoint_pointwise` |
| Obedience and feasibility | `Recommendation.twoPoint_obedient`, `Recommendation.twoPoint_feasible` |
| Expected losses | `Recommendation.twoPoint_costs` |
| Restricted recommendation menu | `Recommendation.menu` |
| Global benchmark | `Recommendation.benchmark` |
| Optimality and common optimal losses | `Recommendation.twoPoint_optimal`, `Recommendation.optimal_costs` |

The binary mediator's posterior means provide an economic interpretation of obedience. The formal expected-loss proof evaluates the two cells directly and completes the squares.

### A.3. Conversation specification and reached-history incentives

| Mathematical content | Lean declarations |
|---|---|
| Mixtures and state disintegration | `Mixes`, `StateLaw` |
| Regular conditional observations | `PublicView`, `PosteriorFamily`, `ConditionalOn` |
| Public communication protocol | `PublicTalk`, `PublicTalk.publicInfo`, `PublicTalk.finalInfo` |
| Public stopping index and equilibrium membership | `PublicTalk.time`, `PublicTalk.time_visible`, `PublicTalk.terminates` |
| Padding after stopping | `PublicTalk.Padded` |
| Countable determining events | `EventTests`, `real_event_tests`, `EventTests.join` |
| Independent private randomization | `PrivateProduct`, `PrivateCoins` |
| Auxiliary observations including the receiver tape | `TapeViews` |
| Path lotteries and nested almost-sure conditions | `PathLottery`, `PathLottery.expect`, `PathLottery.Almost` |
| Proposal rules and transmission probabilities | `ProposalRule`, `ProposalRule.chance`, `redrawProb` |
| Sender transition constraints | `RunsAgainst`, `TapeViews.Follows`, `TapeViews.Follows.runs` |
| Exact path admissibility | `PublicTalk.Admissible`, `PublicTalk.admissible_ae` |
| Admissible sender alternatives | `SenderPlay`, `PathLottery.HasMarginal` |
| Sender optimality | `SenderOptimal` |
| Receiver alternatives and stopping requirement | `ReceiverChoice`, `ReceiverChoice.terminates` |
| Receiver optimality | `ReceiverBest` |
| Joint reached-history incentive tests | `ReachedBest`, `Conversation.Incentives` |
| Complete conversation specification | `Conversation` |

The final theorem uses the private-tape formulation of sender alternatives in `SenderPlay` and `SenderOptimal`. The source also develops a behavioral formulation through `Messages.Continuation` and `Messages.SenderBest`. These are distinct definitions with related proof constructions.

The reached-history quantifiers in `SenderOptimal` and `ReceiverBest.compares` begin with every round and almost every indexing play. Neither definition imposes its comparisons pointwise at every conceivable history.

### A.4. Receiver calibration and envelope

| Mathematical content | Lean declarations |
|---|---|
| Terminal optimality from receiver continuation tests | `ReceiverBest.terminal` |
| Orthogonality and action bounds | `TerminalOptimal.test`, `TerminalOptimal.unit` |
| Observable events with one-sided prediction errors | `TerminalOptimal.event`, `TerminalOptimal.lower`, `TerminalOptimal.upper_on` |
| Calibration and sender loss increment | `TerminalOptimal.calibration`, `TerminalOptimal.sender_loss` |
| Eligible conversation menu | `CopyOptimal`, `StateLaw.copy_menu` |
| Moment menu and envelope | `MomentMenu`, `MomentMenu.value`, `MomentMenu.ideal_bound` |
| Lipschitz bounds and convexity | `MomentMenu.increments`, `MomentMenu.chord` |
| Common full-measure optimality | `MomentMenu.ae_best_of_each` |
| Supporting slopes and uniqueness | `SlopeAt`, `SlopeAt.ordered`, `MomentMenu.has_slope`, `MomentMenu.at_best`, `slope_unique_ae` |
| Integration of the envelope | `envelope_cell`, `integrate_envelope`, `MomentMenu.moment_identity` |
| Welfare identity | `MomentMenu.loss_identity`, `MomentMenu.optimality_test` |

The exposition uses absolute continuity and integration by parts to derive the envelope identity. The supplied formal proof bounds the error on each interval using the increase in supporting slopes and drives that error to zero through dyadic subdivision.

The implication from receiver continuation incentives to terminal optimality in `ReceiverBest.terminal` uses the identity play transformation and arbitrary admissible terminal responses.

The eligible set inside `StateLaw.copy_menu` ranges over all real labels satisfying the probability, `UnitRV` and no-gain conditions. It contains no further interval, state-pinning or `SenderPlay` requirement. The separate deviation results establish that almost every simulated root type supplies the comparisons needed for this menu.

### A.5. Conditional independence, localization and continuation imitation

| Mathematical content | Lean declarations |
|---|---|
| Transfer of almost-sure properties to conditional components | `Mixes.to_components`, `Mixes.from_components` |
| Countable coding of observations | `PublicView.Coded`, `PublicView.coded_three`, `PublicView.coded_of_tests` |
| Simultaneous fixation of observable quantities | `PublicView.Coded.fiber` |
| Localization of conditional laws | `PublicView.Coded.localize` |
| Events with conditional versions | `lawInfo`, `frozen_le_lawInfo`, `PublicView.side_information` |
| Extension of factorization from countable tests | `EventTests.extend_factor`, `private_product_ae` |
| Conditional independence after a unilateral disclosure | `ConditionalOn.factor_after`, `PublicView.private_step` |
| Private product structure at finite histories | `PrivateCoins.product_at` |
| Behavioral simultaneity | `PrivateCoins.simultaneous`, `PrivateCoins.behavioral` |
| State posterior preservation under receiver disclosure | `reveal_of_response`, `reveal_of_simultaneous`, `PublicTalk.receiver_reveal` |
| Receiver tape preservation | `PrivateCoins.tape_at_opening`, `PrivateCoins.continuation_tape`, `PrivateCoins.type_tape` |
| Sender proposal preservation | `PrivateCoins.product_known`, `PrivateCoins.proposal_match` |
| Auxiliary countable codes | `PublicTalk.known_tests`, `PublicTalk.sent_tests`, `TapeViews.coded` |
| Localization of downstream tower laws | `TapeViews.localized_towers` |
| Simultaneous continuation consistency | `TapeViews.Aligned`, `PrivateCoins.aligned`, `PrivateCoins.aligned_at_type` |
| Ordinary posterior consistency under root-type laws | `PublicTalk.policies_bayesian`, `Messages.Bayesian.continuation`, `Messages.Bayesian.at_type` |
| Public version of the stopped action | `PublicTalk.padded_action`, `PrivateCoins.stopped_mean_public`, `TerminalOptimal.public_cell`, `PublicTalk.glue_stopped`, `PrivateCoins.public_action` |
| Legitimate replacement of action versions | `compare_action_versions`, `TerminalOptimal.replace_action` |
| Ordinary transmission tests | `TapeViews.Aligned.direct_follows` |
| Continuation imitation | `PrivateCoins.copy_with_tape` |
| Simultaneous continuation comparisons | `common_score_comparisons`, `CopyAt.strong` |
| Ordering under opening and intermediate posteriors | `StrongOrder`, `OrderedBy`, `StrongOrder.components`, `ordered_of_rational_intervals`, `RoundData.orders` |
| Root imitation | `StateLaw.transport`, `StateLaw.root_copy` |

The conditional-independence induction uses localization before applying the factorization calculation under a fixed earlier posterior. The supplied later kernel is thereby justified as a conditional kernel under the selected component law.

The coding condition in `PublicView.Coded` requires every code to be measurable with respect to the observation field itself. Appendix B.1 includes this hypothesis explicitly.

#### Public measurability of the action

The statement of `PrivateCoins.public_action` is parameterized by a terminal information field `info`. It returns an action measurable with respect to that field, together with exact public measurability of its restriction to each stopped event.

In the application through `PrivateCoins.gap_at_reached`, the terminal field includes receiver-private information.

The stronger public measurability asserted in Lemma 1 follows from the construction. First use `PrivateCoins.stopped_mean_public` and `TerminalOptimal.public_cell` with the receiver's actual terminal information to obtain public versions on the individual stopped events. Then apply `PublicTalk.glue_stopped` directly with

$$
\texttt{info}
=
\mathcal H_\infty
=
\texttt{PublicTalk.publicInfo}.
$$

Every finite public field is contained in this join. The gluing construction selects the public version at the first stopping date and assigns zero on perpetual paths. It consequently produces an $\mathcal H_\infty$-measurable action with the exact finite-date measurability asserted in Lemma 1.

This use of the first stopping date is separate from the use of the supplied index in the terminal separator construction.

#### The two ordering conclusions

`RoundData.orders` establishes differently quantified conclusions at the two observations.

| Observation | Formal ordering conclusion |
|---|---|
| Opening public posterior | `StrongOrder` |
| Intermediate public posterior | `OrderedBy` |

The first gives a common full-measure set with ordering for every pair in that set. The second gives both directions of the order implication for nested almost-everywhere pairs.

The endpoint-averaging calculation requires the latter form.

### A.6. Private redraw and forecast invariance

| Mathematical content | Lean declarations |
|---|---|
| Single rejection and redraw | `retry`, `redrawProb`, `PublicTalk.redrawAt` |
| Construction of the altered path lottery | `PathLottery.refresh`, `ConditionalOn.changed` |
| Preservation of almost-sure properties | `PathLottery.refresh_almost`, `ConditionalOn.changed_almost` |
| Earlier, current and later transition tests | `ConditionalOn.earlier_predicts`, `ConditionalOn.current_predicts`, `ConditionalOn.later_predicts` |
| Verification against the receiver tape | `TapeViews.Aligned.changed_follows`, `TapeViews.Aligned.changed_tape` |
| Redraw expectation formula | `ConditionalOn.retry_formula` |
| Removal of the receiver tape from the payoff calculation | `ConditionalOn.retry_equal`, `ConditionalOn.retry_sender_equal` |
| Implementable redraw incentive comparisons | `PrivateCoins.retry_with_tape`, `RetryOptimal` |
| Ordinary imitation as an empty rejection event | `RetryOptimal.copy` |
| Complementary redraws | `Mixes.retry_sum`, `Mixes.retry_bounds`, `Mixes.retry_loss` |
| Domination and supporting lines for external alternatives | `MomentMenu.alternative_support` |
| Mean preservation by paired alternatives | `MomentMenu.paired_alternatives`, `StateLaw.retry_action` |
| Equality of conditional forecasts | `Forecast.retry_event`, `Forecast.unchanged_of_retry` |

The density calculation in Appendix B.5 is an analytical description of the altered law. The supplied Lean source verifies the corresponding transition and payoff identities through conditional integrals.

The proof of forecast invariance uses complementary redraws and the root envelope. In particular, `MomentMenu.alternative_support` handles alternatives outside the original imitation menu and avoids an invalid substitution on the diagonal of an almost-everywhere incentive comparison.

The quantitative proof first selects an almost-surely equal action version through `PrivateCoins.public_action`. It derives the relevant imitation and redraw comparisons for that version using `PrivateCoins.copy_with_tape` and `PrivateCoins.retry_with_tape`. The subsequent menu constructions use the selected version. No equality of eligible-label sets for two different action versions is required.

### A.7. Public separator construction

| Mathematical content | Lean declarations |
|---|---|
| Separation inequalities | `Separates` |
| Almost-sure unit bounds with measurability | `UnitRV` |
| Essential endpoints and empty-group conventions | `topEdge`, `baseEdge`, `topEdge_null`, `OrderedBy.interval` |
| Measurability of public endpoints | `measurable_topEdge`, `measurable_baseEdge`, `PublicView.left_visible`, `PublicView.right_visible` |
| From separation to interval membership | `PublicView.within` |
| From interval membership to separation | `PublicView.separates` |
| Positive-mass cells approaching the extreme state rank | `RankProbe`, `rankProbe_exists` |
| Transfer of positivity and eventual rank ordering | `RankProbe.components` |
| Convergence of ordered cell averages | `RankProbe.limit` |
| Intermediate cell-average identity | `Mixes.cellMean_average` |
| Averaging of the two essential endpoints | `Mixes.topEdge_average`, `Mixes.baseEdge_average` |
| Measurable interpolation | `fraction`, `fraction_spec`, `blend_inside` |
| Preservation of state-event integrals | `ReceiverReveal.preserve`, `StateLaw.same_means` |
| One-round update and freezing | `ReceiverReveal.advance`, `ReceiverReveal.advance_frozen` |
| Construction of measurable action forecasts | `PublicView.readout`, `PublicView.readout_forecast` |
| Simultaneous state-event forecast identities | `Forecast.state_integrals`, `RoundData.match_forecasts` |
| Agreement of forecasts with stopped actions | `Forecast.on_stop`, `RoundData.forecast_stopped` |
| Measurable selection at the supplied index | `measurable_selection_nat` |
| Bounded convergence under state laws | `unit_expectation_limit`, `StateLaw.stopped_mean` |
| Recursive construction and stopping | `RoundData.separator`, `StateLaw.stop_separator` |

Three details concerning the precise formal correspondence deserve emphasis.

First, `PublicView.within` requires both public measurability and `UnitRV μ Z`. The formal separation predicate alone contains only the two almost-sure inequalities. The unit bounds are a separate hypothesis for the implication from separation to interval membership.

Second, Lean defines

$$
\operatorname{fraction}(\ell,u,z)
=
\frac{z-\ell}{u-\ell}
$$

using total real division. In particular, division by zero returns zero. The construction in Section 5.5 sets the weight to zero throughout the case $\ell\ge u$. The two conventions agree wherever $\ell\le z\le u$, which holds almost surely in the application.

Third, `RoundData.separator` is parameterized by an information field containing every finite public observation and making the supplied index measurable. Its conclusion states measurability with respect to that field.

In the application through `PrivateCoins.quantitative_gap`, the chosen field can include receiver-private information. The stronger public measurability asserted in the exposition follows from the recursive construction and can also be obtained by instantiating `RoundData.separator` with

$$
\mathcal H_\infty=\texttt{PublicTalk.publicInfo}.
$$

Every finite public field is contained in this join, the supplied index is measurable in it, and the stopped-action measurability required by the separator theorem has already been established. The resulting separator is consequently public and is also observable by the receiver.

### A.8. Exact-attainment obstruction

| Mathematical content | Lean declarations |
|---|---|
| Supporting slope at exact optimality | `MomentMenu.ideal_slope` |
| Exact moment bounds | `MomentMenu.ideal_bounds` |
| Calibrated upper-cutoff level | `MomentMenu.calibrated_level` |
| Required rise in continuation means | `MomentMenu.early_rise`, `MomentMenu.dominates_rise` |
| Small-type test | `MomentMenu.small_type_test` |
| Positive weighted integral under exact pooling | `MomentMenu.positive_weighted_test` |
| Exact cutoff dichotomy | `MomentMenu.cutoff_obstruction` |
| From conditional second moments to pooling | `StateLaw.pooling` |
| Lower action bound from pooling | `TerminalOptimal.lower_of_pooling` |
| Weighted receiver comparison | `TerminalOptimal.weighted_nonpos`, `TerminalOptimal.weighted_difference`, `StateLaw.weighted_estimate` |
| Terminal obstruction to separation | `StateLaw.terminal_obstruction` |
| Strict comparison from redraw incentives | `RoundData.strict_of_retry` |
| Strict comparison with independent private tapes | `PrivateCoins.strict_private`, `PrivateCoins.strict_vs_optimal` |

The source's exact-attainment argument constructs an obstructing cutoff through a dichotomy. Section 6.2 applies the available separators successively, first deriving exact low-type pooling and then producing the upper-cutoff contradiction.

### A.9. Quantitative contradiction and final theorem

| Mathematical content | Lean declarations |
|---|---|
| Choice of bias-dependent constants | `gap_parameters`, `GapScales`, `gap_scales` |
| Near-optimal moment bounds | `moment_control`, `MomentMenu.near_bounds` |
| Lower-cutoff action estimate | `TerminalOptimal.cutoff_upper`, `TerminalOptimal.small_error`, `StateLaw.small_estimate` |
| Domination by separator means | `StateLaw.dominates` |
| Low-type pooling | `MomentMenu.low_cutoff_bound`, `MomentMenu.low_pooling` |
| Upper-cutoff rise | `MomentMenu.calibrated_level`, `MomentMenu.high_cutoff_bound` |
| Weighted lower bound | `quantitative_weighted_lower` |
| Action shortfall | `shortfall`, `shortfall_penalty`, `StateLaw.low_shortfall`, `TerminalOptimal.shortfall_bound` |
| Weighted upper bound | `TerminalOptimal.weighted_ceiling`, `StateLaw.weighted_identity`, `StateLaw.weighted_upper` |
| Contradiction from the two separators | `StateLaw.separated_gap` |
| Quantitative comparison from redraw incentives | `RoundData.gap_of_retry` |
| Quantitative comparison with private tapes | `PrivateCoins.quantitative_gap`, `PrivateCoins.gap_at_reached` |
| Conversation welfare gap | `Conversation.gap`, `Conversation.cost_difference` |
| Nonemptiness of the conversation class | `Babbling.play`, `Babbling.constant_response`, `Babbling.incentives` |
| Final resolution | `resolution` |

The proof of `StateLaw.separated_gap` invokes the separator hypothesis at two cutoffs, $b-\delta$ and $x$. The general separator construction produces a separator for every real cutoff.

### A.10. Quantifier structure of the final result

The supplied statement of `resolution` has four principal conclusions for every $b$ satisfying `Bias b`.

1. There exists an optimal recommendation kernel that is truthful pointwise for every real true type against every real report and attains the stated mediated losses.

2. Every feasible recommendation kernel satisfies the common cost-difference identity and both mediated lower bounds,

   $$
   K.\mathrm{senderCost}(b)
   =
   K.\mathrm{receiverCost}+b^2,
   $$

   $$
   K.\mathrm{receiverCost}\ge\frac{b(1-b)}3,
   $$

   $$
   K.\mathrm{senderCost}(b)\ge\frac{b(1-b)}3+b^2.
   $$

3. There exists a conversation on the real play space satisfying the specified reached-history incentive tests.

4. There exists a strictly positive $\varepsilon$ such that, for every measurable play space with measurable singletons and every conversation $C$ satisfying the specified tests,

   $$
   C.\mathrm{senderCost}(b)
   =
   C.\mathrm{receiverCost}+b^2,
   $$

   and, for every optimal recommendation kernel $K$,

   $$
   K.\mathrm{receiverCost}+\varepsilon
   <
   C.\mathrm{receiverCost},
   $$

   $$
   K.\mathrm{senderCost}(b)+\varepsilon
   <
   C.\mathrm{senderCost}(b).
   $$

The crucial quantifier order in the fourth conclusion is

$$
\forall b\in(1/8,1/2),\quad
\exists\varepsilon>0,\quad
\forall\Omega,\quad
\forall C,\quad
\forall K_{\mathrm{opt}},
$$

subject to the stated representation, incentive and mediated-optimality conditions.

In particular, the gap is chosen independently of the conversation and its probability space.

The explicit choice

$$
\boxed{
\varepsilon(b)
=
\frac{1}{243}
\left[
\min\left\{
\frac b2,
\frac14
\left(b-\frac x2\right)
\left(\frac12-b\right)(x-c)
\right\}
\right]^6
}
$$

with

$$
x=\frac{1+4b}{6},
\qquad
c=\frac{1-2b}{3},
$$

is recovered from the witnesses constructed in `gap_parameters` and the final choice $d^2/3$ in `resolution`.

---

## Appendix B. Conditional laws and implementation of sender deviations

This appendix supplies the technical verification of the conditional-independence induction, localization of posterior kernels and implementation of the sender's imitation and redraw alternatives.

The principal issue is the order of the almost-everywhere and universal quantifiers. A comparison holding almost surely for each fixed test need not immediately hold on a common full-measure set for every test.

### B.1. Countable coding and localization

An observation field $\mathcal D$ is countably coded in the sense used here if there exists a sequence of real-valued functions

$$
c_1,c_2,\ldots:\Omega\to\mathbb R
$$

satisfying both of the following conditions.

1. **Observability of the codes.** Every $c_j$ is $\mathcal D$-measurable.

2. **Determination of observable variables.** Whenever

   $$
   c_j(w)=c_j(v)
   \quad\text{for every }j,
   $$

   we have

   $$
   F(w)=F(v)
   \quad\text{for every }\mathcal D\text{-measurable real }F.
   $$

Both conditions are necessary for the coding argument. Agreement on arbitrary functions could determine all observable variables without those functions themselves being observable. For instance, the identity function distinguishes all points of $[0,1]$, but conditioning on the trivial information field need not fix that function.

The transcript and state observations admit observable codes directly. For example, $\mathcal F_n^+$ is determined by $C_n,I_n,T$, each of which is measurable with respect to $\mathcal F_n^+$.

For the auxiliary field $\mathcal V_n$, use the countable determining families for the opening transcript, state and receiver tape, together with their finite joins.

To see why determining events provide codes, take their indicators. These indicators are measurable with respect to the field they determine. If two plays have identical values for all the indicators, their Dirac measures agree on every determining event. They therefore agree on every event of the observation field.

No observable real variable can distinguish the two plays.

Since every code is observable, the posterior fixes each code almost surely. Countability yields

$$
\text{for }\mu\text{-a.e. }v,\quad
\text{for }\Pi_{\mathcal D}(v)\text{-a.e. }w,\quad
c_j(w)=c_j(v)\quad\forall j.
$$

The determination property now gives simultaneous fixation of every observable real variable on this common set.

#### Transfer to conditional components

Suppose a probability law $\mu$ is represented as a mixture of component laws $P_i$ under an indexing law $\nu$.

A property holding almost surely under $\mu$ holds almost surely under almost every component. For a measurable exceptional event $E$, this follows from

$$
0=\mu(E)=\int P_i(E)\,\nu(di)
$$

and nonnegativity.

An arbitrary exceptional subset of a null set can be handled using a measurable null cover.

In the reverse direction, a measurable property holding under almost every component holds under the mixture.

Now let $\mathcal D$ be a coded observation, and suppose that for almost every $i$, the component law $P_i$ itself satisfies the mixture identity with the supplied kernel $\Pi_{\mathcal D}$.

Transfer the common full-measure code-fixing property to almost every $P_i$. Combined with the component mixture identity, it establishes that $\Pi_{\mathcal D}$ remains a valid conditional kernel under almost every $P_i$.

In particular, for almost every $i$, the following properties hold.

- $P_i$ is the mixture of $\Pi_{\mathcal D}(w)$ under $w\sim P_i$, with the corresponding integrability properties.
- Every $\mathcal D$-measurable real variable is fixed almost surely under the corresponding posteriors, with $P_i$ as the initial law.

This is the localization principle used throughout Section 5.

Applied to nested public observations, it justifies conditioning first on an opening history and then using the supplied refined kernel under that opening posterior. It applies equally to the auxiliary observations containing the receiver's private tape.

#### Conditional integral tests

Suppose $\Pi_{\mathcal D}$ has been localized to a probability law $\rho$.

For a measurable event $E$, write

$$
p_E(w)=\Pi_{\mathcal D}(w)(E).
$$

For every $B\in\mathcal D$, observation fixing and the mixture property give

$$
\begin{aligned}
\int_Bp_E(w)\,\rho(dw)
&=
\int\left(
\int\mathbf1_B(u)\mathbf1_E(u)
\,\Pi_{\mathcal D}(w)(du)
\right)\rho(dw)\\
&=\rho(B\cap E).
\end{aligned}
$$

Thus the conditional probability calculated from the supplied kernel satisfies the ordinary integral characterization of conditional expectation under $\rho$.

These tests can be applied to arbitrary measurable events after fixing a law on which localization holds.

### B.2. Simultaneous factorization of private information

The conditional-independence calculation in Lemma 1 initially establishes factorization almost surely for each fixed pair of private events.

An uncountable intersection of those full-measure sets would be unjustified.

The countable determining families resolve the problem.

First impose the factorization identities simultaneously for every pair of determining events, one from each private field. These are countably many tests.

For a fixed receiver event $E$, factorization across sender events amounts to equality of the two finite measures

$$
\rho(\,\cdot\,\cap E)
\quad\text{and}\quad
\rho(E)\rho(\,\cdot\,)
$$

on the sender's private information field.

Agreement on a determining family implies agreement throughout that field. Applying the same argument to the other coordinate extends factorization to all pairs of private events.

Thus there is a common full-measure set of histories on which

$$
\rho(D\cap E)=\rho(D)\rho(E)
$$

for every $D\in\mathcal L$ and $E\in\mathcal R$.

#### Determining families for observations and joins

Real-valued observations admit countable determining families constructed from rational sublevel sets and the whole space.

For a real observation $X$, the events

$$
\{X\le q\},
\qquad q\in\mathbb Q,
$$

generate $\sigma(X)$. They form a $\pi$-system, and adjoining the whole space records total mass. Equality of finite measures on these tests determines their restrictions to $\sigma(X)$.

Finite joins of information fields with countable determining families also admit such families.

If $(D_i)$ and $(E_j)$ determine two fields, use the countable collection

$$
D_i\cap E_j,
\qquad i,j\in\mathbb N.
$$

Agreement on these intersections first extends to intersections of a fixed $D_i$ with every event of the second field. Applying the determining property of the first field then extends agreement to every measurable rectangle.

Those rectangles form a generating $\pi$-system of the joined field, so the finite measures agree throughout the join.

These arguments accommodate continuous messages whose individual realizations have probability zero.

#### Removing already fixed observations

For a fixed posterior $\rho$, consider the collection of events that agree $\rho$-almost surely with events of $\mathcal L$. This collection is a $\sigma$-algebra.

If the public history is fixed under $\rho$, every event of that public history agrees almost surely with either the whole space or the empty set.

Consequently, events measurable with respect to the join of that fixed history and $\mathcal L$ have versions in $\mathcal L$ under $\rho$.

This observation lets us use private factorization for public disclosure events after conditioning on the preceding public history.

#### The conditional-independence induction

Suppose the private fields are independent under an opening posterior $\rho$. Localize the intermediate public kernel to this posterior using Appendix B.1.

Fix $D\in\mathcal L$, $E\in\mathcal R$, and $B\in\mathcal H_n^+$. Because the opening history is fixed under $\rho$ and the sender message uses only that history and the sender's private data, $B\cap D$ has a version in $\mathcal L$ under $\rho$.

Hence

$$
\rho(B\cap D\cap E)
=
\rho(B\cap D)\rho(E).
$$

The same argument with $D=\Omega$ gives

$$
\rho(B\cap E)=\rho(B)\rho(E).
$$

Testing on every $B\in\mathcal H_n^+$ identifies the conditional probabilities,

$$
P_\rho(E\mid\mathcal H_n^+)=\rho(E)
\quad\text{almost surely},
$$

and

$$
P_\rho(D\cap E\mid\mathcal H_n^+)
=
P_\rho(D\mid\mathcal H_n^+)\rho(E)
\quad\text{almost surely}.
$$

Combining these identities gives conditional factorization for the fixed pair $D,E$.

For each fixed pair, the factorization assertion is measurable as an equality of functions of the intermediate posterior. It therefore transfers from the opening components to the original play law. The determining-family argument then gives simultaneous factorization for all private event pairs.

The receiver disclosure admits the same argument with the roles reversed. Once $\mathcal H_n^+$ is fixed, the receiver message is determined by the receiver's private information and the already fixed public past. Its disclosure preserves the conditional product structure.

Starting from independence at the root and iterating these two disclosures proves Lemma 1's independence assertion.

### B.3. Preservation of tape, proposal and state distributions

At an opening history, the private information fields are independent under almost every public posterior.

Conditioning on an additional observation determined by the sender's private information and the already fixed public history leaves the probability of each receiver-private event unchanged.

Applying this observation to $T$ gives

$$
\Pi_{\mathcal F_n}(v)(E)
=
\Pi_{\mathcal H_n}(v)(E)
$$

almost surely for every receiver event $E\in\mathcal R$.

The countable determining family for $\mathcal R$ gives simultaneous agreement for all those events.

Moreover, the opening posterior fixes every opening-observable probability function simultaneously, by countable coding. Thus for $\mu$-almost every $v$, for $\Pi_{\mathcal H_n}(v)$-almost every $w$,

$$
\Pi_{\mathcal F_n}(w)(E)
=
\Pi_{\mathcal H_n}(v)(E)
\qquad(E\in\mathcal R).
$$

This is the receiver-marginal identity used for continuation imitation.

At the root, it also gives

$$
P_s(E)=\mu(E)
\qquad(E\in\mathcal R)
$$

simultaneously for every receiver-private event, for almost every simulated type $s$.

#### Preserving sender proposal probabilities

The unilateral conditioning argument also shows that private independence is preserved under the state-augmented opening posterior.

Starting from that posterior and conditioning further on the receiver's tape therefore leaves sender proposal probabilities unchanged,

$$
\Pi_{\mathcal V_n}(v)(D)
=
\Pi_{\mathcal F_n}(v)(D)
$$

almost surely for every $D\in\mathcal F_n^+$.

Here the countable determining family for $\mathcal F_n^+$ is obtained from the transcript, state and sender-message codes.

That family gives simultaneous agreement on all proposal events. This includes a rejection event, an individual message event and their intersections.

#### The receiver's simultaneous reply

The receiver's reply is measurable with respect to $\mathcal H_n\vee\mathcal R$.

The additional information in $\mathcal F_n^+$ beyond $\mathcal H_n$ comes from the sender's private side. Conditional independence therefore gives

$$
\Pi_{\mathcal F_n^+}(v)(J_n\in B)
=
\Pi_{\mathcal H_n}(v)(J_n\in B)
$$

almost surely, simultaneously for all Borel $B$.

Define the opening behavioral reply law by

$$
q_n(v,B)=\Pi_{\mathcal H_n}(v)(J_n\in B).
$$

This law is measurable with respect to the opening public history.

Fix an intermediate posterior

$$
\rho=\Pi_{\mathcal H_n^+}(v)
$$

for which the relevant localization and observation-fixing properties hold.

Under $\rho$, the opening public history is fixed, so $q_n(\cdot,B)$ is almost surely constant. The localized state-augmented posterior consequently assigns a constant conditional probability to $J_n\in B$.

For a state event $C\in\sigma(T)$, testing this conditional probability gives

$$
\rho(C\cap\{J_n\in B\})
=
\rho(C)\rho(J_n\in B).
$$

Every event of $\mathcal H_{n+1}$ has, under $\rho$, a version determined by $J_n$ alone, because $\mathcal H_n^+$ is already fixed.

The localized posterior at $\mathcal H_{n+1}$ therefore satisfies

$$
\Pi_{\mathcal H_{n+1}}(w)(C)=\rho(C)
\quad\text{for }\rho\text{-almost every }w.
$$

The resulting quantifier order is

$$
\begin{gathered}
\text{for }\mu\text{-almost every }v,\quad
\forall C\in\sigma(T),\\
\text{for }\Pi_{\mathcal H_n^+}(v)\text{-almost every }w,\quad
\Pi_{\mathcal H_{n+1}}(w)(C)
=
\Pi_{\mathcal H_n^+}(v)(C).
\end{gathered}
$$

This is the distribution-preservation property needed for endpoint averaging.

Importantly, the formal argument derives this property from the simultaneous reply law and the supplied conditional-law identities. It is not an additional equilibrium hypothesis.

### B.4. Localization under simulated continuations

Fix a round $k$. For $\mu$-almost every play $v$, consider the conditional continuation law

$$
\rho=\Pi_{\mathcal F_k}(v).
$$

Under this law, the following properties hold simultaneously.

- At every round $n\ge k$, the auxiliary posterior $\Pi_{\mathcal V_n}$ remains a valid conditional kernel under $\rho$, with its mixture and observation-fixing properties.
- At every such round, for $\rho$-almost every continuation play $w$,

  $$
  \Pi_{\mathcal V_n}(w)(D)
  =
  \Pi_{\mathcal F_n}(w)(D)
  \qquad\text{for every }D\in\mathcal F_n^+.
  $$

- The downstream tower identities between auxiliary observations hold under $\rho$ for every pair of rounds $i<j$.

To prove the first assertion, observe that

$$
\mathcal F_k\subseteq\mathcal V_n
\qquad(n\ge k).
$$

The supplied tower law gives the appropriate component mixture identity. Countable coding and Appendix B.1 then supply the conditional observation-fixing property under almost every component.

For the second assertion, first establish simultaneous proposal agreement under the original play law using the determining family for $\mathcal F_n^+$. Transfer the resulting common full-measure property to almost every conditional component.

The downstream tower assertions follow by transferring the corresponding almost-sure properties of the original play law.

Finally, there are only countably many rounds and countably many pairs of rounds. Intersect the resulting full-measure sets to obtain the assertions for the whole continuation.

#### Ordinary transmission tests

Let $\rho=\Gamma_k(w)$ be a continuation law satisfying these localized properties.

For any $n\ge k$, Borel message event $B$, and conditioning event $E\in\mathcal V_n$, the conditional integral test gives

$$
\begin{aligned}
&E_\rho[\mathbf1_E\mathbf1_{\{I_n\in B\}}]\\
&\quad=
E_\rho\!\left[
\mathbf1_E
\Pi_{\mathcal V_n}(\cdot)(I_n\in B)
\right]\\
&\quad=
E_\rho\!\left[
\mathbf1_E
\Pi_{\mathcal F_n}(\cdot)(I_n\in B)
\right].
\end{aligned}
$$

The second equality follows from simultaneous proposal preservation under the localized law.

This is precisely the transition test for the ordinary proposal rule with token kernel $\Pi_{\mathcal F_n}$ and empty rejection set.

The direct path lottery associated with $\rho$ therefore satisfies every subsequent sender transmission test against the receiver's tape.

Combining this with the opening-history, simulated-label, receiver-marginal and path-admissibility conclusions of Section 5.2 establishes the desired `SenderPlay` comparison.

#### Localization at root types

The corresponding conditional-law properties hold under $P_s$ for almost every simulated root type $s$.

Indeed, the identity

$$
\Pi_{\mathcal F_0}(v)=P_{T(v)}
\quad\text{almost surely}
$$

and the state-pinning property of the disintegration transfer the conclusions to almost every simulated type.

To see the underlying transfer argument, suppose a property $p(T(v))$ holds for $\mu$-almost every $v$. Then it holds for $P_s$-almost every $v$, for almost every $s$. On the same component, $T(v)=s$ almost surely. Since $P_s$ is a probability measure, $p(s)$ follows for almost every $s$.

This argument also localizes the ordinary state-augmented opening observations $\Pi_{\mathcal F_n}$ under almost every root-type law.

It is therefore possible to evaluate a redraw either using the auxiliary posterior that fixes the receiver tape or using the ordinary posterior that conditions on the preceding public transcript and simulated state.

The significance of localization is that it permits the transition tests to be verified after selecting a conditional continuation law. Once a law has the localized mixture and observation-fixing properties, its conditional integral identities can be applied to arbitrary measurable test events.

There is no need to intersect uncountably many alternative-dependent full-measure sets of simulated types.

### B.5. Verification of the private-redraw transmission tests

Fix a round $n$, a rejection event $D\in\mathcal F_n^+$, and a simulated root type $s$ for which the preceding localization results hold.

Let

$$
K_n(\xi)=\Pi_{\mathcal V_n}(\xi)
$$

be the auxiliary posterior used to verify the deviation.

The altered lottery retains the original play on $D^c$ and uses $K_n(\xi)$ as the replacement law on $D$.

For bounded measurable $F$,

$$
E_s^D[F]
=
E_s[\mathbf1_{D^c}F]
+
E_s[\mathbf1_D E_s[F\mid\mathcal V_n]].
$$

Equivalently,

$$
E_s^D[F]=E_s[r_DF],
$$

where

$$
r_D=\mathbf1_{D^c}+P_s(D\mid\mathcal V_n).
$$

To obtain this expression, use the defining property of conditional expectation twice,

$$
\begin{aligned}
E_s[\mathbf1_D E_s[F\mid\mathcal V_n]]
&=
E_s[P_s(D\mid\mathcal V_n)E_s[F\mid\mathcal V_n]]\\
&=
E_s[P_s(D\mid\mathcal V_n)F].
\end{aligned}
$$

The multiplier satisfies

$$
0\le r_D\le2,
\qquad
E_s[r_D\mid\mathcal V_n]=1.
$$

In particular, it integrates to one. On measurable events, the altered lottery has a probability law absolutely continuous with respect to $P_s$, with density $r_D$.

The earlier, current and later transmission tests can now be verified separately.

#### Earlier rounds

If $j<n$, the conditioning event for a round-$j$ sender transition, its transmitted message event and its ordinary predicted probability are all measurable with respect to $\mathcal V_n$.

The altered law preserves the distribution on $\mathcal V_n$. Hence all earlier transition tests continue to hold.

This also confirms preservation of the simulated root label, the opening transcript and the receiver's private-information marginal.

#### The selected round

For a current sender-message event

$$
E=\{I_n\in B\},
$$

the altered conditional probability given $\mathcal V_n$ is

$$
P_s(E\cap D^c\mid\mathcal V_n)
+
P_s(D\mid\mathcal V_n)P_s(E\mid\mathcal V_n).
$$

Indeed, for every conditioning event $F\in\mathcal V_n$,

$$
\begin{aligned}
E_s^D[\mathbf1_F\mathbf1_E]
&=E_s[\mathbf1_F\mathbf1_{E\cap D^c}]\\
&\quad+
E_s[\mathbf1_FP_s(D\mid\mathcal V_n)\mathbf1_E]\\
&=E_s\!\left[
\mathbf1_F P_s(E\cap D^c\mid\mathcal V_n)
\right]\\
&\quad+
E_s\!\left[
\mathbf1_F P_s(D\mid\mathcal V_n)
P_s(E\mid\mathcal V_n)
\right].
\end{aligned}
$$

The altered and original laws agree on $\mathcal V_n$, so this identifies the altered transition probability.

Because

$$
E,\ D,\ E\cap D^c\in\mathcal F_n^+,
$$

sender proposal preservation allows all three conditional probabilities to be computed using $\mathcal F_n$ alone.

The resulting expression is

$$
P_s(E\cap D^c\mid\mathcal F_n)
+
P_s(D\mid\mathcal F_n)P_s(E\mid\mathcal F_n).
$$

This is exactly the probability prescribed by privately retaining an accepted proposal or drawing one replacement after rejection.

The resulting transmission law depends only on the simulated state and opening public transcript, even though its correctness has been verified conditionally on the receiver's entire tape.

#### Later rounds

If $j>n$, both $D$ and the conditional rejection probability $P_s(D\mid\mathcal V_n)$ are measurable with respect to $\mathcal V_j$.

Consequently, the density $r_D$ is measurable with respect to the information used to test the round-$j$ transition.

Let $E=\{I_j\in B\}$, and write

$$
p_j=P_s(E\mid\mathcal V_j).
$$

For every conditioning event $F\in\mathcal V_j$,

$$
\begin{aligned}
E_s^D[\mathbf1_F\mathbf1_E]
&=E_s[r_D\mathbf1_F\mathbf1_E]\\
&=E_s[r_D\mathbf1_Fp_j]\\
&=E_s^D[\mathbf1_Fp_j].
\end{aligned}
$$

Proposal preservation identifies $p_j$ with the ordinary sender proposal probability conditional on $\mathcal F_j$, almost surely under $P_s$ and therefore under the altered lottery.

This establishes every later transition test.

Equivalently, one can apply the localized downstream tower laws to the retained and redrawn parts of the lottery separately. The supplied Lean argument follows that integral approach.

The simultaneous receiver reply continues to be its prescribed function of the opening transcript and receiver tape. The receiver's terminal action remains its prescribed response on the resulting play.

#### Path restrictions and action versions

The altered law preserves measurable almost-sure properties of $P_s$ by absolute continuity.

For the formal nested almost-sure interpretation of the two-stage lottery, the corresponding statement follows directly. An almost-sure property under $P_s$ holds under almost every replacement kernel $K_n(\xi)$ by the mixture identity. It also holds on almost every retained play. Measurable singletons justify the retained-play Dirac representation for these assertions.

In particular, the altered lottery satisfies

$$
w\in G,
\qquad
w\in S_{\tau(w)},
\qquad
0\le A^0(w)\le1
$$

in the formal nested almost-sure sense.

It also preserves the almost-sure equality $A=A^0$.

The altered lottery is therefore an admissible sender alternative under the original action $A^0$. Its expected sender losses can be evaluated using $A$, because the two actions agree under the relevant original and alternative laws.

#### Removing the receiver tape from expected losses

The equality

$$
P_s(D\mid\mathcal V_n)
=
P_s(D\mid\mathcal F_n)
\quad P_s\text{-almost surely}
$$

implies, for $F=A$ and $F=A^2$,

$$
\begin{aligned}
E_s^D[F]
&=E_s[\mathbf1_{D^c}F]
+E_s[P_s(D\mid\mathcal F_n)F]\\
&=E_s[\mathbf1_{D^c}F]
+E_s[\mathbf1_DE_s[F\mid\mathcal F_n]].
\end{aligned}
$$

The first and second action moments consequently agree with those obtained by calculating the redraw using the ordinary opening kernel $\Pi_{\mathcal F_n}$.

For every actual type $t$,

$$
E_s^D[\ell_S(t,A)]
=
(t+b)^2-
\left(2(t+b)E_s^D[A]-E_s^D[A^2]\right).
$$

Equality of the altered action moments is therefore sufficient to identify the expected loss at every actual type.

Applying sender optimality at the root to the constructed path lottery, transferring the comparison to the uniform type space and using these expected-loss identities gives

$$
E_t[\ell_S(t,A)]
\le
E_s\!\left[
\mathbf1_{D^c}\ell_S(t,A)
+
\mathbf1_D
E_s[\ell_S(t,A)\mid\mathcal F_n]
\right]
$$

for almost every simulated type $s$ and then almost every actual type $t$.

This is the redraw comparison used in Lemma 4. The rejection event $D$ was arbitrary within $\mathcal F_n^+$, so the conclusion has precisely the alternative-dependent quantifier structure required by the forecast-invariance argument.

This completes the verification of the redraw construction.

---

### Provenance and verification status

This exposition reconstructs the mathematical argument and declaration dependencies in the supplied FE-188 Lean source. It distinguishes the formal hypotheses from their derived consequences, including conditional independence, public action measurability, continuation ordering, forecast invariance and public separation.

The economic question is attributed to Goltsman, Hörner, Pavlov and Squintani (2009). No claim of historical priority is made. The arguments and numerical examples are analytical and use no simulation.

The supplied Lean text has been treated as untrusted documentary evidence. The exposition has been checked against its definitions, theorem statements and displayed proof constructions. The Lean file has not been independently compiled, the actual output of `#print axioms resolution` has not been inspected, and a Comparator verification has not been replayed. The presence of that command in the supplied source does not establish its output.